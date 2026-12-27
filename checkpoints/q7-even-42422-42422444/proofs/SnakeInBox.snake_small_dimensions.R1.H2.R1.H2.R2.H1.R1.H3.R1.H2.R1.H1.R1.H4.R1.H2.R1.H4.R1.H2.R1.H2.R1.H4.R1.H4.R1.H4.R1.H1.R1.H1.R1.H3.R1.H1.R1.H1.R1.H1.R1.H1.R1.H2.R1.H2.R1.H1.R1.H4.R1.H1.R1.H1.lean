import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38832 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436144742) (lf 1071938082557460500) (lf 90117)) (node (lf 3422871587) (lf 9150593965840568942644) (lf 3422871587) (lf 3422871587)) (node (lf 14564270217) (lf 1130500272620437512) (lf 14564270217) (lf 14564270217)) (node (lf 2023635) (lf 1130514570432561222) (lf 2023635) (lf 2023635))) (node (node (lf 106507) (lf 125351439925259) (lf 1071939182069088278) (lf 106507)) (node (lf 1351106279510458380) (lf 15301689444) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933972369429) (lf 1103490770289606676) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211535) (lf 828747002958528520) (lf 3211535) (lf 3211535))) (node (node (lf 3422773267) (lf 85769021194268) (lf 909828290939273254) (lf 3422773267)) (node (lf 12550824099) (lf 8855464081656258527296) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195679) (lf 1103486373048336416) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457357) (lf 972852293282758664) (lf 3457357) (lf 3457357))) (node (node (lf 1286173) (lf 1026915280154820652) (lf 122058139566174) (lf 1286173)) (node (lf 4765294659) (lf 1035951066443415636) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 134704670638122) (lf 66528037642343) (lf 66528037642343)) (node (lf 3383707) (lf 1071933684510949388) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597573) (lf 102263910383674) (lf 7305649325995941199894) (lf 1597573)) (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (node (lf 112163810721930) (lf 1103512759717183496) (lf 112163810721930) (lf 112163810721930)) (node (lf 16712130791) (lf 1103503968992739416) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293082253) (lf 7527046286976412385308) (lf 8191327230915257237530) (lf 95118293082253)) (node (lf 7449485359) (lf 8043681238323460374586) (lf 7449485359) (lf 7449485359)) (node (lf 5973385289) (lf 1103473178237517846) (lf 5973385289) (lf 5973385289)) (node (lf 3195173) (lf 738665108498317320) (lf 3195173) (lf 3195173))) (node (node (lf 5704687637) (lf 8264952087519248678956) (lf 1071947978162110502) (lf 5704687637)) (node (lf 1098979476296204436) (lf 109958277005384) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1859683) (lf 1130494776941264932) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 8191020978444014092300) (lf 3375457) (lf 3375457))) (node (node (lf 86321998758028) (lf 126455917625396) (lf 8781650082664010203198) (lf 86321998758028)) (node (lf 55530505150531) (lf 1008926170412744794) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630361895557480490) (lf 1130514568956166192) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 810742500255236140) (lf 6125012668180596998164) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 4630585349) (lf 1035937874518523976) (lf 8191147084731138834454) (lf 4630585349)) (node (lf 11745419427) (lf 119860189937736) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 138001058463756) (lf 15906480269) (lf 15906480269)) (node (lf 16779215084) (lf 6493884492663606050824) (lf 16779215084) (lf 16779215084))) (node (node (lf 81605370723245044590002182) (lf 9150395794262824747036) (lf 7305793446681575456800) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 8855419042361449857082) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288969) (lf 1130522263792844822) (lf 6510288969) (lf 6510288969)) (node (lf 3260721) (lf 855758700152176648) (lf 3260721) (lf 3260721))) (node (node (lf 1543675913) (lf 7084387488397454164012) (lf 1071965570347876394) (lf 1543675913)) (node (lf 137451705688242) (lf 9150620998433449492552) (lf 137451705688242) (lf 137451705688242)) (node (lf 13134604255219359170596) (lf 134701181108260) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391851) (lf 720652909012058124) (lf 3391851) (lf 3391851))) (node (node (lf 14966595743) (lf 7527172400960118521908) (lf 999907975907491910) (lf 14966595743)) (node (lf 1026930679425286276) (lf 8855473108646722584676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960527) (lf 138003206307928) (lf 7449960527) (lf 7449960527)) (node (lf 864790093830291508) (lf 8191075026037589147668) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 13221798021) (lf 131950724382804) (lf 7453367393773962166294) (lf 13221798021)) (node (lf 101166211170440) (lf 15435874388) (lf 101166211170440) (lf 101166211170440)) (node (lf 15101141137) (lf 1130488178797658132) (lf 15101141137) (lf 15101141137)) (node (lf 3416479) (lf 666607518621007880) (lf 3416479) (lf 3416479))) (node (node (lf 3288473609) (lf 864776895999770652) (lf 792723701350400036) (lf 3288473609)) (node (lf 106114751766673) (lf 918839884214009920) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224209946) (lf 1130514567479771162) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440961) (lf 7305766411889671651336) (lf 3440961) (lf 3440961))) (node (node (lf 85232590831888008332066826) (lf 8486421102795223040044) (lf 972881985465417790) (lf 85232590831888008332066826)) (node (lf 105015844126878) (lf 1008918473831350348) (lf 105015844126878) (lf 105015844126878)) (node (lf 13208364209916567371846) (lf 1130525563401519142) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3408249) (lf 792710507210866700) (lf 3408249) (lf 3408249))) (node (node (lf 106113677910173) (lf 9150503893848021368884) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745223) (lf 1103458883646619656) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194289) (lf 134702925938750) (lf 16175194289) (lf 16175194289)) (node (lf 1116991672963498036) (lf 891813891221798932) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 286727) (lf 16107233392) (lf 8191048005539336503318) (lf 286727)) (node (lf 12013838499) (lf 9150611980239078457396) (lf 12013838499) (lf 12013838499)) (node (lf 58829174317131) (lf 1130507969201946632) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056371) (lf 134703462809670) (lf 2056371) (lf 2056371))) (node (node (lf 1155211) (lf 1080989264223535204) (lf 7305631313796454940698) (lf 1155211)) (node (lf 130304007577765) (lf 131956831289446) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974708232082422267924) (lf 1103500665894404116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326223) (lf 6125039683181291503624) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 8486511165991677591580) (lf 7231979452087373643814) (lf 12013707411)) (node (lf 29140480991253) (lf 9150620994035402981440) (lf 29140480991253) (lf 29140480991253)) (node (lf 15034212510) (lf 1103490771094913056) (lf 15034212510) (lf 15034212510)) (node (lf 3424597) (lf 5682263784414951669772) (lf 3424597) (lf 3424597))) (node (node (lf 18143888187405) (lf 9150620983040286703660) (lf 8191237178713918963774) (lf 18143888187405)) (node (lf 6644392003) (lf 1035953265466703956) (lf 6644392003) (lf 6644392003)) (node (lf 62129454227529) (lf 16845176874) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506559) (lf 675621310784782356) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597575) (lf 105562176651328) (lf 7305658333195195957270) (lf 1597575)) (node (lf 12148056197) (lf 109964048269376) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 1130485979237498892) (lf 1679437) (lf 1679437)) (node (lf 206716307144808) (lf 1130534362850115672) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 112711552966797) (lf 8412490002516081475612) (lf 8191102054232423186464) (lf 112711552966797)) (node (lf 4228243495) (lf 9150485882748046737466) (lf 4228243495) (lf 4228243495)) (node (lf 8120967257) (lf 1130500273559961622) (lf 8120967257) (lf 8120967257)) (node (lf 3227943) (lf 8191093033839028895752) (lf 3227943) (lf 3227943))) (node (node (lf 810733704834072708) (lf 9150395803058917769260) (lf 96764002959402) (lf 810733704834072708)) (node (lf 16711688377) (lf 8486484168583169130568) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 1130500274499485732) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 5903633720499123699724) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 7379535397975390371892) (lf 8191327254005001420868) (lf 2214846487)) (node (lf 55531042086981) (lf 9150612001129799385178) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 1130525564072607792) (lf 15906676941) (lf 15906676941)) (node (lf 94567328809004) (lf 7010456383720266088468) (lf 94567328809004) (lf 94567328809004)))) (node (node (node (lf 2483200005) (lf 112159246417996) (lf 909828289865531414) (lf 2483200005)) (node (lf 11879637157) (lf 131954818023496) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 1103490769752735756) (lf 6375989323) (lf 6375989323)) (node (lf 25636356158) (lf 7969624018563054534664) (lf 25636356158) (lf 25636356158))) (node (node (lf 1433745) (lf 10469670940) (lf 7453376406470775062560) (lf 1433745)) (node (lf 11216124826914795126800) (lf 8855473085556978401338) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354476007624) (lf 1130534358420930582) (lf 136354476007624) (lf 136354476007624)) (node (lf 3424565) (lf 7305703361494888349704) (lf 3424565) (lf 3424565))) (node (node (lf 5972877321) (lf 9150422824656682041388) (lf 855785096081817648) (lf 5972877321)) (node (lf 1564735) (lf 981896874993287244) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 137999849701414) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342703) (lf 7453205258689818394636) (lf 3342703) (lf 3342703))) (node (node (lf 12819095703) (lf 8412616116499787612212) (lf 8781623067663315697738) (lf 12819095703)) (node (lf 6912811079) (lf 9150666049822886068324) (lf 6912811079) (lf 6912811079)) (node (lf 16108085478) (lf 16845832296) (lf 16108085478) (lf 16108085478)) (node (lf 98961684070411) (lf 6493992585651732906004) (lf 98961684070411) (lf 98961684070411)))) (node (node (node (lf 319495) (lf 1026940571136852058) (lf 7453376400973216923670) (lf 319495)) (node (lf 58827831877675) (lf 123159932829786) (lf 58827831877675) (lf 58827831877675)) (node (lf 123158994157712) (lf 1130493676355878932) (lf 123158994157712) (lf 123158994157712)) (node (lf 3383707) (lf 6124994647185017716744) (lf 3383707) (lf 3383707))) (node (node (lf 11879456909) (lf 864776897476165660) (lf 7969849213937586257956) (lf 11879456909)) (node (lf 16174686353) (lf 105560230494272) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331868874) (lf 134700510019610) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3547567) (lf 7969876220142187741192) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 1008900880974118956) (lf 891820490707484740) (lf 102815008792731)) (node (lf 175926223028256) (lf 1026932872340865100) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941351) (lf 1130534359494672422) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506553) (lf 999900281742016524) (lf 3506553) (lf 3506553))) (node (node (lf 123705863938193) (lf 1035926877187506228) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 1103464381204840456) (lf 48933166948361) (lf 48933166948361)) (node (lf 958547) (lf 1130534361105285182) (lf 958547) (lf 958547)) (node (lf 12886040640) (lf 7969849205141493235732) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 7231844335302459260950) (lf 286739)) (node (lf 1017911383462019235) (lf 1116991671688314932) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 58829979639883) (lf 1130512367248523272) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 1103500669518282826) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 24740957921293) (lf 1117019160485757030) (lf 972862187813290010) (lf 24740957921293)) (node (lf 129754184655012) (lf 136355548954736) (lf 129754184655012) (lf 129754184655012)) (node (lf 6376071191) (lf 137998642249748) (lf 6376071191) (lf 6376071191)) (node (lf 3244315) (lf 7010483398720960593928) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 1035913683316555804) (lf 8191246172719034187814) (lf 14161207443)) (node (lf 1387172460461588500) (lf 918844280784126024) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401457315872) (lf 1103500666699710496) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424599) (lf 666609713483513868) (lf 3424599) (lf 3424599))) (node (node (lf 1279039888305586188) (lf 102266661453876) (lf 7969885257028256448574) (lf 1279039888305586188)) (node (lf 15235326147) (lf 126450951569492) (lf 15235326147) (lf 15235326147)) (node (lf 13282196226605860044872) (lf 138001058758704) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 810733704162213916) (lf 7305586274501646270484) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1335443) (lf 105560230330375) (lf 747680008495218710) (lf 1335443)) (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 1130493675819008012) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905708437688) (lf 130849736343656) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7527046286980976582794) (lf 98966515908636) (lf 891813892027105312) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 981886979388637242) (lf 12819243183) (lf 12819243183)) (node (lf 991321) (lf 1130507970141470742) (lf 991321) (lf 991321)) (node (lf 3195179) (lf 7231871349203642138632) (lf 3195179) (lf 3195179))) (node (node (lf 810733704834072708) (lf 112161729380396) (lf 12348882986) (lf 810733704834072708)) (node (lf 34638576115739) (lf 1008916274808094792) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007363) (lf 1130507971080994852) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 828744804203675660) (lf 3457381) (lf 3457381))) (node (node (lf 4228112411) (lf 7379562419573154644020) (lf 1071964470836527172) (lf 4228112411)) (node (lf 125907571876035) (lf 1117012562409242714) (lf 125907571876035) (lf 125907571876035)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999)) (node (lf 94565113888779) (lf 720657307058569236) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 10000343173) (lf 112157300195339) (lf 1071957876451164182) (lf 10000343173)) (node (lf 11879637129) (lf 123158993305676) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 1103500665357533196) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 5903624711100845686792) (lf 3195139) (lf 3195139))) (node (node (lf 1433735) (lf 136349911810076) (lf 8191327234213792120864) (lf 1433735)) (node (lf 11879702701) (lf 8043681241621995257920) (lf 11879702701) (lf 11879702701)) (node (lf 136354476007624) (lf 84670247419930) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391803) (lf 882806691161735176) (lf 3391803) (lf 3391803))) (node (node (lf 5972959241) (lf 864785693569187884) (lf 7969849220534656024624) (lf 5972959241)) (node (lf 11732417495893935505438) (lf 1080976068271833164) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9003074083391570215076) (lf 138001058676774) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3482023) (lf 738667311682322444) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 9150485879449511854132) (lf 8781650096957661364312) (lf 1318945)) (node (lf 1035937878814244998) (lf 1117024657037197418) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040902830) (lf 1130511271360757822) (lf 16040902830) (lf 16040902830)) (node (lf 1026919680147488820) (lf 8191102047635353419796) (lf 1026919680147488820) (lf 1026919680147488820)))) (node (node (node (lf 1368199) (lf 119856096428122) (lf 8781541974282720559126) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 131956025983066) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 137998641741844) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 7010438362724686807048) (lf 3260681) (lf 3260681))) (node (node (lf 1187977) (lf 9150485866255372320796) (lf 8781623046772594769956) (lf 1187977)) (node (lf 3959857203) (lf 8855419045659984740416) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956382669815962) (lf 1103473178908606496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227975) (lf 7453376393276635529224) (lf 3227975) (lf 3227975))) (node (node (lf 120409073885339) (lf 1116987273641623596) (lf 107764488405060) (lf 120409073885339)) (node (lf 106115691323553) (lf 1117004865827848268) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 16845832234) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375485) (lf 7969849200743446724620) (lf 3375485) (lf 3375485))) (node (node (lf 1008894837821505680) (lf 8265123228703135580212) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502125765) (lf 1130491476527284232) (lf 119310502125765) (lf 119310502125765)) (node (lf 1666395640378834994) (lf 1130514570298343492) (lf 1666395640378834994) (lf 1666395640378834994)) (node (lf 13691347020) (lf 7969885233938512265236) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 1106053) (lf 102263910203450) (lf 720658410730946582) (lf 1106053)) (node (lf 10773348923200854310916) (lf 112162668904506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 1130522262853320712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958517) (lf 138002266128458) (lf 958517) (lf 958517))) (node (node (lf 80999653353768227677749252) (lf 1117024658312331376) (lf 972878684917268506) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8486367067296275890234) (lf 1433647) (lf 1433647)) (node (lf 1540282755513466950) (lf 1103469879702585366) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3522845) (lf 7969714090555602108424) (lf 3522845) (lf 3522845))) (node (node (lf 1220629) (lf 7379508371979579588652) (lf 972868785957175334) (lf 1220629)) (node (lf 101716973625493) (lf 9150503904843137646664) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025179297) (lf 134700912672800) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440987) (lf 7231790286609372577804) (lf 3440987) (lf 3440987))) (node (node (lf 88521223348365) (lf 12080283700) (lf 8191327250706466537534) (lf 88521223348365)) (node (lf 14161633475) (lf 136347495776340) (lf 14161633475) (lf 14161633475)) (node (lf 58830516477995) (lf 1130511270421233712) (lf 58830516477995) (lf 58830516477995)) (node (lf 85771235786780) (lf 675621314945531924) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 1089541) (lf 1116998270033264704) (lf 972859988790034454) (lf 1089541)) (node (lf 1324083581831888902) (lf 131954281152576) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 112713566560397) (lf 1103478675124649996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056379) (lf 5534653800828964536328) (lf 2056379) (lf 2056379))) (node (node (lf 647185) (lf 8412526031313100505116) (lf 1071957877122252832) (lf 647185)) (node (lf 16040583343) (lf 8265123232001670463546) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 1130512368188047382) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522861) (lf 8191102041038283653128) (lf 3522861) (lf 3522861))) (node (node (lf 86871553228934) (lf 125355869110316) (lf 104460584468522) (lf 86871553228934)) (node (lf 1414164371814629402) (lf 8855464086054305038408) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139264581) (lf 1103492970386636836) (lf 57731139264581) (lf 57731139264581)) (node (lf 3228009) (lf 693631311247785996) (lf 3228009) (lf 3228009))) (node (node (lf 6375858207) (lf 8265006135112823734324) (lf 8781560015069509140550) (lf 6375858207)) (node (lf 125907840311429) (lf 9150621011627589025888) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929839) (lf 138001998348358) (lf 62129856929839) (lf 62129856929839)) (node (lf 12080701492) (lf 7231844334202947633172) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 11074117765) (lf 1117004867103031372) (lf 7969849206241004863510) (lf 11074117765)) (node (lf 12416491657) (lf 136353133035596) (lf 12416491657) (lf 12416491657)) (node (lf 16175079629) (lf 1103512759985618956) (lf 16175079629) (lf 16175079629)) (node (lf 3260675) (lf 7010429355525432049672) (lf 3260675) (lf 3260675))) (node (node (lf 1140957193) (lf 8043618171436002656284) (lf 855774093314965540) (lf 1140957193)) (node (lf 132504104607919) (lf 8043699256020504772672) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 1130507970409906202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 999900281473581064) (lf 3277119) (lf 3277119))) (node (node (lf 50029725442067) (lf 8412616112101741101100) (lf 7969903263730184568880) (lf 50029725442067)) (node (lf 105565935583406) (lf 981896876067078220) (lf 105565935583406) (lf 105565935583406)) (node (lf 61029942616103) (lf 1103490771497566246) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424627) (lf 909804095509184524) (lf 3424627) (lf 3424627))) (node (node (lf 53330676293661) (lf 8412634130898297126964) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 138000521404464) (lf 1646665) (lf 1646665)) (node (lf 1657386792662138928) (lf 1103500668712976446) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 98965375500340) (lf 7010555462912068419604) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 13490004101) (lf 123154362876000) (lf 8781559988681230073878) (lf 13490004101)) (node (lf 26941055131661) (lf 15033253984) (lf 26941055131661) (lf 26941055131661)) (node (lf 745555) (lf 138001058529300) (lf 745555) (lf 745555)) (node (lf 3195149) (lf 7969669054559328321544) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 9150503880653881835548) (lf 828759099599880230) (lf 1204243)) (node (lf 3959840787) (lf 1008911876761583680) (lf 3959840787) (lf 3959840787)) (node (lf 794719) (lf 1130500274231050272) (lf 794719) (lf 794719)) (node (lf 3244363) (lf 8781541966586139164680) (lf 3244363) (lf 3244363))) (node (node (lf 8043492070650799079562) (lf 9150566939844758159404) (lf 972888582535184458) (lf 8043492070650799079562)) (node (lf 106115624206496) (lf 119853881704532) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870067985174806694) (lf 138001863180330) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473789) (lf 8781541968785162420236) (lf 3473789) (lf 3473789))) (node (node (lf 1335331) (lf 8412724202890844700724) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 1130494775062216712) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007251) (lf 134703328591940) (lf 2007251) (lf 2007251)) (node (lf 14630871130) (lf 8191327227616722354196) (lf 14630871130) (lf 14630871130)))))) (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 5903651740395191353366) (lf 155653)) (node (lf 3422904355) (lf 8486529193584326639668) (lf 3422904355) (lf 3422904355)) (node (lf 972888033719779464) (lf 134702523547656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 1103500669249847366) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 125353654567012) (lf 720660605593452570) (lf 221195)) (node (lf 1351104630041640972) (lf 131956697071716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972254741) (lf 1130512368053829652) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7305604282303086018568) (lf 3244303) (lf 3244303))) (node (node (lf 5570256915) (lf 1080949679992766492) (lf 972878685722574886) (lf 5570256915)) (node (lf 12550824083) (lf 9150611986836148224064) (lf 12550824083) (lf 12550824083)) (node (lf 15034212570) (lf 1130507970812559392) (lf 15034212570) (lf 15034212570)) (node (lf 3490125) (lf 999873891047030792) (lf 3490125) (lf 3490125))) (node (node (lf 18143888236565) (lf 9150611975841031946284) (lf 130854232637544) (lf 18143888236565)) (node (lf 5033730115) (lf 123152416637012) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243913) (lf 138003205521450) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408255) (lf 5682272796012252938260) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1138823) (lf 1116994970222804999) (lf 7453223278585886048278) (lf 1138823)) (node (lf 12148121765) (lf 126456320278586) (lf 12148121765) (lf 12148121765)) (node (lf 119860459298954) (lf 1130534357481406472) (lf 119860459298954) (lf 119860459298954)) (node (lf 16645021926) (lf 1130525566756962392) (lf 16645021926) (lf 16645021926))) (node (node (lf 112711552868493) (lf 774704903452196892) (lf 7969732118148251156512) (lf 112711552868493)) (node (lf 3154468903) (lf 8265042167208377647162) (lf 3154468903) (lf 3154468903)) (node (lf 8120901717) (lf 1130494776001740822) (lf 8120901717) (lf 8120901717)) (node (lf 3227941) (lf 6493992579054663139336) (lf 3227941) (lf 3227941))) (node (node (lf 46732801187861) (lf 8412526040109193527340) (lf 101166881308714) (lf 46732801187861)) (node (lf 12953526453) (lf 1080973869248577608) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 134701180600356) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 666609717644263436) (lf 3408225) (lf 3408225))) (node (node (lf 87971467526284) (lf 12080463924) (lf 1071961172301643838) (lf 87971467526284)) (node (lf 46734412161093) (lf 8855446081551400173658) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177957) (lf 1103500667773452336) (lf 16175177957) (lf 16175177957)) (node (lf 11543863340) (lf 693635709294297108) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1409392645) (lf 109960223342664) (lf 855785094336987158) (lf 1409392645)) (node (lf 15503515811) (lf 125357748158536) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 1130507969470382092) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449862207) (lf 7010393326728413020168) (lf 7449862207) (lf 7449862207))) (node (node (lf 1187979) (lf 102265050841116) (lf 8191237162221244547104) (lf 1187979)) (node (lf 62125695672337) (lf 8855464078357723643962) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120967257) (lf 1130525562327777302) (lf 8120967257) (lf 8120967257)) (node (lf 3309873) (lf 891787497708011528) (lf 3309873) (lf 3309873))) (node (node (lf 5972877333) (lf 7379535393577343860780) (lf 972888576092618794) (lf 5972877333)) (node (lf 137451705688218) (lf 1080973869248757832) (lf 137451705688218) (lf 137451705688218)) (node (lf 13134604253569890156580) (lf 137999715991588) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457387) (lf 828750301761896460) (lf 3457387) (lf 3457387))) (node (node (lf 10671579287) (lf 900818887158333492) (lf 8781650087062056714310) (lf 10671579287)) (node (lf 1026932878448541828) (lf 9150621013826612281444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960495) (lf 134705074077790) (lf 7449960495) (lf 7449960495)) (node (lf 900818890580885556) (lf 720657311219318804) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 1105927) (lf 136348502523988) (lf 8191237156723686408214) (lf 1105927)) (node (lf 101166882275464) (lf 868436) (lf 101166882275464) (lf 101166882275464)) (node (lf 16174882961) (lf 1103469879568367636) (lf 16174882961) (lf 16174882961)) (node (lf 3449251) (lf 5682272789415183171592) (lf 3449251) (lf 3449251))) (node (node (lf 3288604689) (lf 8043645193033766928412) (lf 972878685588357156) (lf 3288604689)) (node (lf 132504104607917) (lf 9150503900445091135552) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558295504352788506) (lf 1130522264061280282) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473729) (lf 7969849198544423469064) (lf 3473729) (lf 3473729))) (node (node (lf 85232590957989897477251082) (lf 918828889097732140) (lf 999903583229689918) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 8855446073854818779212) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 134701315325990) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424633) (lf 855785093665898508) (lf 3424633) (lf 3424633))) (node (node (lf 123705863954589) (lf 981883680853753908) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964745) (lf 1130480481410842632) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177905) (lf 138001460822078) (lf 16175177905) (lf 16175177905)) (node (lf 12483354682) (lf 972878684514615316) (lf 12483354682) (lf 12483354682))))) (node (node (node (node (lf 548871) (lf 16107266160) (lf 6051252714582900473878) (lf 548871)) (node (lf 15235063971) (lf 8855473082258443518004) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 1103489669972656136) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 138001997692998) (lf 1859795) (lf 1859795))) (node (node (lf 1269899) (lf 1117018061242564708) (lf 828753601236353050) (lf 1269899)) (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308434414017740820) (lf 1130522263658627092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3490073) (lf 720650709988802568) (lf 3490073) (lf 3490073))) (node (node (lf 14161191059) (lf 9150593952646429409308) (lf 7969849215037097885734) (lf 14161191059)) (node (lf 1387172460461703204) (lf 1080969471202246720) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967062686) (lf 1130512368859136032) (lf 14967062686) (lf 14967062686)) (node (lf 3473749) (lf 5903624713299868942348) (lf 3473749) (lf 3473749))) (node (node (lf 1279039888305635348) (lf 1080958476085968940) (lf 882809987549134910) (lf 1279039888305635348)) (node (lf 13356277955) (lf 125351439925332) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 134706147213354) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539327) (lf 6493929535256949604372) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1204363) (lf 105562445086784) (lf 7453232285785140805654) (lf 1204363)) (node (lf 15369412773) (lf 112163071557696) (lf 15369412773) (lf 15369412773)) (node (lf 42336231399437) (lf 1130488178260787212) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307144792) (lf 134705073422430) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 6346382602072256233604) (lf 774704904928591900) (lf 747685506053357600) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 8043699252721969889338) (lf 7449468967) (lf 7449468967)) (node (lf 794713) (lf 134702523662358) (lf 794713) (lf 794713)) (node (lf 3309863) (lf 747672307753074696) (lf 3309863) (lf 3309863))) (node (node (lf 85771907383428) (lf 102266124582956) (lf 104465953177642) (lf 85771907383428)) (node (lf 136352328261812) (lf 981894677043822664) (lf 136352328261812) (lf 136352328261812)) (node (lf 15504023779) (lf 134702523777060) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 6051207673089068548108) (lf 3375461) (lf 3375461))) (node (node (lf 4228128799) (lf 7527109350565335220276) (lf 972885278631592004) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 1035947768177016922) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676909) (lf 134701986414640) (lf 15906676909) (lf 15906676909)) (node (lf 981879282806915079) (lf 7305604288900155785236) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 4630683653) (lf 1008918475777507404) (lf 972878684648833046) (lf 4630683653)) (node (lf 12416508069) (lf 136352864600136) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 1130512367516958732) (lf 7449731147) (lf 7449731147)) (node (lf 210014103650366) (lf 8190984947447971807240) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1302667) (lf 123155772080156) (lf 7969885240535582031904) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 9150666026733141884986) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15034163400) (lf 1130491477735243802) (lf 15034163400) (lf 15034163400)) (node (lf 3473717) (lf 7453277314084833198088) (lf 3473717) (lf 3473717))) (node (node (lf 2214764553) (lf 864785692092792876) (lf 891813893100847152) (lf 2214764553)) (node (lf 35738356244511) (lf 1008918473160163404) (lf 35738356244511) (lf 35738356244511)) (node (lf 1099008066820260036) (lf 1103478676869480486) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375473) (lf 7969714092754625363980) (lf 3375473) (lf 3375473))) (node (node (lf 14966579351) (lf 8486403092794760036404) (lf 999910174930747466) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1080990361923174502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436235950) (lf 134706147819630) (lf 131957436235950) (lf 131957436235950)) (node (lf 98965375320116) (lf 828752501322055700) (lf 98965375320116) (lf 98965375320116)))) (node (node (node (lf 581639) (lf 1035947770123173978) (lf 7969885235038023893014) (lf 581639)) (node (lf 58827831894059) (lf 125358956118106) (lf 58827831894059) (lf 58827831894059)) (node (lf 131955087179920) (lf 1103473178103300116) (lf 131955087179920) (lf 131955087179920)) (node (lf 3178761) (lf 675614713715015688) (lf 3178761) (lf 3178761))) (node (node (lf 1187981) (lf 9150449837458353291292) (lf 855774096133701668) (lf 1187981)) (node (lf 132504104607889) (lf 1116998268757901376) (lf 132504104607889) (lf 132504104607889)) (node (lf 1126021967331868826) (lf 137999044902938) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195205) (lf 8191237149027105013768) (lf 3195205) (lf 3195205))) (node (node (lf 120407194837147) (lf 1026915279752036396) (lf 909834889216999492) (lf 120407194837147)) (node (lf 175926222913568) (lf 9150611993433217990732) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143297191) (lf 134701985955882) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539321) (lf 101164465848332) (lf 3539321) (lf 3539321))) (node (node (lf 123708011454621) (lf 98963160727604) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 1130485978969063432) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 1103490773510832196) (lf 811091) (lf 811091)) (node (lf 13422878792) (lf 855765300040679444) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 548883) (lf 16644137080) (lf 7305631311597431685142) (lf 548883)) (node (lf 1351717) (lf 9150666023434607001652) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 1103492968507588616) (lf 58829979607107) (lf 58829979607107)) (node (lf 991349) (lf 999910175803162698) (lf 991349) (lf 991349))) (node (node (lf 24740957888517) (lf 1117019160754192486) (lf 7231916395095520575514) (lf 24740957888517)) (node (lf 129754184654988) (lf 7379562422871689527354) (lf 129754184654988) (lf 129754184654988)) (node (lf 5973270551) (lf 1130534358286712852) (lf 5973270551) (lf 5973270551)) (node (lf 3277083) (lf 7231844327605877866504) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 1116978477548781596) (lf 909818391173873702) (lf 12013756563)) (node (lf 101716973740197) (lf 8043699260418551283784) (lf 101716973740197) (lf 101716973740197)) (node (lf 193520556818464) (lf 1130522264463933472) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490135) (lf 6493920523659648335884) (lf 3490135) (lf 3490135))) (node (node (lf 88521223397525) (lf 105565196386356) (lf 8191246185913173721150) (lf 88521223397525)) (node (lf 13624729795) (lf 1080990361923141716) (lf 13624729795) (lf 13624729795)) (node (lf 13282196226605860028488) (lf 1103486374122078256) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 10470121500) (lf 7453160227091591118868) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1597587) (lf 1080969471201902599) (lf 792716001010860054) (lf 1597587)) (node (lf 125906229436549) (lf 125357211287616) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980293) (lf 1130494775330652172) (lf 13758980293) (lf 13758980293)) (node (lf 1121531563521802424) (lf 134706147213416) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046286980775231620) (lf 7527082315773431414812) (lf 972878685319921696) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 1008908577555513402) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 1103489670912180246) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 7305658325498614562824) (lf 3244331) (lf 3244331))) (node (node (lf 98966516703364) (lf 11543412780) (lf 882809985133166634) (lf 98966516703364)) (node (lf 34638576050203) (lf 9150593976835685220424) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 1103489671851704356) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 7305586270103599759372) (lf 3506533) (lf 3506533))) (node (node (lf 6375596059) (lf 7527136372163099492404) (lf 7969903275824812474438) (lf 6375596059)) (node (lf 125907840311491) (lf 9150666044325327929434) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 138001461477438) (lf 62129856929895) (lf 62129856929895)) (node (lf 94567328989228) (lf 6493974571253223391252) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 11074084997) (lf 1080976068271767563) (lf 7231979443291280621590) (lf 11074084997)) (node (lf 12416508041) (lf 125358016593996) (lf 12416508041) (lf 12416508041)) (node (lf 15101173961) (lf 1130525561656688652) (lf 15101173961) (lf 15101173961)) (node (lf 3219847) (lf 6124985639985762959368) (lf 3219847) (lf 3219847))) (node (node (lf 1433759) (lf 7084387479601361141788) (lf 972865487422292000) (lf 1433759)) (node (lf 132503030849709) (lf 8265042170506912530496) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354476007624) (lf 137999044395034) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522875) (lf 891813890416492552) (lf 3522875) (lf 3522875))) (node (node (lf 1261056276323008520) (lf 9150449846254446313516) (lf 7969885249331675054128) (lf 1261056276323008520)) (node (lf 106115691405487) (lf 1117004865827668044) (lf 106115691405487) (lf 106115691405487)) (node (lf 1099008066820014244) (lf 1130507971215212582) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539313) (lf 828753600296828940) (lf 3539313) (lf 3539313))) (node (node (lf 4362346527) (lf 918833285667848244) (lf 1071975465952804952) (lf 4362346527)) (node (lf 1035937878814244998) (lf 137997837049864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974385) (lf 1103490773108179006) (lf 1974385) (lf 1974385)) (node (lf 1026919677798285323) (lf 747678908983590932) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 1630343) (lf 1080983766665396314) (lf 7969903249436533407766) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 136354072559706) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 696403) (lf 1103478675661520916) (lf 696403) (lf 696403)) (node (lf 3293449) (lf 7231799291609604079624) (lf 3293449) (lf 3293449))) (node (node (lf 11879587985) (lf 8412634117704157593628) (lf 1071946878650482724) (lf 11879587985)) (node (lf 3557187619) (lf 9150566950839874437184) (lf 3557187619) (lf 3557187619)) (node (lf 1826911) (lf 1130494776672829472) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 7969885227341442498568) (lf 3293511) (lf 3293511))) (node (node (lf 120409073901723) (lf 8412697176895033917484) (lf 972886383511928902) (lf 120409073901723)) (node (lf 106115288670369) (lf 9150666036628746534988) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 104461456883754) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391869) (lf 8191210129628363997196) (lf 3391869) (lf 3391869))) (node (node (lf 1008911880453079196) (lf 981883681927544884) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 110514274869385) (lf 1103472077786349576) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 1103500669115629636) (lf 2023669) (lf 2023669)) (node (lf 1106004) (lf 8191246162823429537812) (lf 1106004) (lf 1106004))))) (node (node (node (node (lf 1138821) (lf 981886982408585274) (lf 8781370837496880168982) (lf 1138821)) (node (lf 12148056227) (lf 12482936890) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 1071967769841221706) (lf 2040053) (lf 2040053))) (node (node (lf 81000833945388945089052676) (lf 6641602571436743295004) (lf 999900282681540634) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 864793390150582330) (lf 3288719403) (lf 3288719403)) (node (lf 1540282755513466902) (lf 1130491477466808342) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3178785) (lf 8191075019440519381000) (lf 3178785) (lf 3178785))) (node (node (lf 29139004465171) (lf 7527082324569524437036) (lf 8781623047872106397734) (lf 29139004465171)) (node (lf 1098979476296319140) (lf 981894675970031688) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101321377) (lf 137999447556128) (lf 15101321377) (lf 15101321377)) (node (lf 3473755) (lf 7305577262904345001996) (lf 3473755) (lf 3473755))) (node (node (lf 720662262378037388) (lf 119858847760436) (lf 972881980096708670) (lf 720662262378037388)) (node (lf 15235375299) (lf 1117024657037197396) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 1103490772168654896) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1026906486276390940) (lf 8781325800401094754324) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 872488965) (lf 109960223162440) (lf 7305703369191469744150) (lf 872488965)) (node (lf 10847144907794593103878) (lf 136352327729216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871693) (lf 1130500272888872972) (lf 130305886871693) (lf 130305886871693)) (node (lf 3113076) (lf 5903588682303826657288) (lf 3113076) (lf 3113076))) (node (node (lf 647175) (lf 8486313007608072929308) (lf 7231979448788838760480) (lf 647175)) (node (lf 1071961176731410598) (lf 8412697184591615311930) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5973385289) (lf 1103492969447112726) (lf 5973385289) (lf 5973385289)) (node (lf 3178801) (lf 747672311913824264) (lf 3178801) (lf 3178801))) (node (node (lf 10134634630) (lf 126455380754476) (lf 1071961172301299754) (lf 10134634630)) (node (lf 1414164371814563866) (lf 9150611991234194735176) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 57731139264549) (lf 1130514568150859812) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309929) (lf 828747003226963980) (lf 3309929) (lf 3309929))) (node (node (lf 10805829787) (lf 8412580087702768582708) (lf 8191327255104513048646) (lf 10805829787)) (node (lf 1026932878649893058) (lf 1117015860944126048) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584211047) (lf 134703731900490) (lf 7584211047) (lf 7584211047)) (node (lf 12080734260) (lf 7305631310497920057364) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 13221601413) (lf 119855827861588) (lf 8191210135125922136086) (lf 13221601413)) (node (lf 12416589961) (lf 14630469716) (lf 12416589961) (lf 12416589961)) (node (lf 15101173905) (lf 1130534357749841932) (lf 15101173905) (lf 15101173905)) (node (lf 3285391) (lf 7305577260705321746440) (lf 3285391) (lf 3285391))) (node (node (lf 2214731789) (lf 837755299711893532) (lf 972867685371428900) (lf 2214731789)) (node (lf 12953460909) (lf 8265060184905422045248) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 1103489671180615706) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309887) (lf 101164197412872) (lf 3309887) (lf 3309887))) (node (node (lf 50031738724379) (lf 9150485875051465343020) (lf 8191327243009885143088) (lf 50031738724379)) (node (lf 105565935583390) (lf 8855419052257054507084) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731273252903) (lf 1130512369261789222) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506547) (lf 972854491231895564) (lf 3506547) (lf 3506547))) (node (node (lf 4362346513) (lf 8486421107193269551156) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964805) (lf 138001460928574) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723713584) (lf 1130522266477199422) (lf 202317723713584) (lf 202317723713584)) (node (lf 1080962874132037643) (lf 7969786154746709934100) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 13490069641) (lf 1117015861950873696) (lf 8191327228716233981974) (lf 13490069641)) (node (lf 24741897609229) (lf 131956428636256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 1103486372243030036) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 8191029983444245594120) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 1008892084881096732) (lf 855785095410728998) (lf 1543675923)) (node (lf 12550840499) (lf 9150593972437638709312) (lf 12550840499) (lf 12550840499)) (node (lf 6510338127) (lf 134702523744288) (lf 6510338127) (lf 6510338127)) (node (lf 3260747) (lf 7969903241739952013320) (lf 3260747) (lf 3260747))) (node (node (lf 8043618172539944263818) (lf 8412724198492798189612) (lf 999917876880851032) (lf 8043618172539944263818)) (node (lf 869299194036617376) (lf 1080983764853276756) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243941) (lf 134703462531114) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506557) (lf 7969903243938975268876) (lf 3506557) (lf 3506557))) (node (node (lf 2617548835) (lf 8486511179185817124916) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 134699301552136) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 138001863475268) (lf 2007219) (lf 2007219)) (node (lf 15033491552) (lf 972858890352525332) (lf 15033491552) (lf 15033491552)))))) (node (node (node (node (node (lf 286725) (lf 15436177510) (lf 693636808805924886) (lf 286725)) (node (lf 6644129827) (lf 1026919678201331764) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 138001058430984) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 1103503967784779846) (lf 2056419) (lf 2056419))) (node (node (lf 352267) (lf 1080989263955099748) (lf 828750302701420570) (lf 352267)) (node (lf 1351106279510409228) (lf 136354743648356) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12544308436063486623812) (lf 1103492969312894996) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260687) (lf 8191047997842755108872) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 1116978477548601372) (lf 999900283486847014) (lf 10134659219)) (node (lf 837768498751226002) (lf 1035933474525855808) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123160269373598) (lf 1103489671583268896) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375445) (lf 1071931485487693832) (lf 3375445) (lf 3375445))) (node (node (lf 18143888236557) (lf 1035922479409578028) (lf 7305793463174249873470) (lf 18143888236557)) (node (lf 5033746499) (lf 1080987063388209236) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 138003608223786) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441023) (lf 5903633724897170210836) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1204359) (lf 1116994971498381370) (lf 7969732112650693017622) (lf 1204359)) (node (lf 11611185285) (lf 12483117114) (lf 11611185285) (lf 11611185285)) (node (lf 981896882577490058) (lf 1130484879725854732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2039929) (lf 134704670769240) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 8043555121041219354652) (lf 828753601639006240) (lf 95118293049477)) (node (lf 4228243499) (lf 8486403096093294919738) (lf 4228243499) (lf 4228243499)) (node (lf 729173) (lf 137998775959574) (lf 729173) (lf 729173)) (node (lf 3162407) (lf 7305649318299359805448) (lf 3162407) (lf 3162407))) (node (node (lf 99516339626131) (lf 8486313016404165951532) (lf 855780690384781354) (lf 99516339626131)) (node (lf 136902151184565) (lf 1117002666804412488) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181475939) (lf 137999715483684) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 8781316788803793485836) (lf 3440993) (lf 3440993))) (node (node (lf 1302559) (lf 131953475846196) (lf 7969885260326791331908) (lf 1302559)) (node (lf 55530505183301) (lf 9150593986731289870426) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177933) (lf 1130522265537675312) (lf 16175177933) (lf 16175177933)) (node (lf 837764092583575559) (lf 6493947549655459119124) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 2483134469) (lf 1080973870792310856) (lf 882806692101259286) (lf 2483134469)) (node (lf 15503581351) (lf 126457259802696) (lf 15503581351) (lf 15503581351)) (node (lf 1062962225558880396) (lf 1103489670241091596) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 25636487262) (lf 7305541231908302716936) (lf 25636487262) (lf 25636487262))) (node (node (lf 1187975) (lf 105563585773596) (lf 882793494874718240) (lf 1187975)) (node (lf 62126769446929) (lf 9150611983537613340730) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120901705) (lf 134700241584150) (lf 8120901705) (lf 8120901705)) (node (lf 3375413) (lf 999873890375516168) (lf 3375413) (lf 3375413))) (node (node (lf 2214780937) (lf 8043618180232095678508) (lf 999917870841004074) (lf 2214780937)) (node (lf 137451504287898) (lf 1117002666804592712) (lf 137451504287898) (lf 137451504287898)) (node (lf 13134604255219358924836) (lf 1103512761596231716) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3506539) (lf 7010483400919983849484) (lf 3506539) (lf 3506539))) (node (node (lf 12819095707) (lf 8043681235024925491252) (lf 1071965570348154950) (lf 12819095707)) (node (lf 1026932878649892996) (lf 1080989262411546724) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 110620845065368920025317422) (lf 138003608961118) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 918833285130780683) (lf 8781370836397368541204) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 73735) (lf 136348770959444) (lf 882787997316579350) (lf 73735)) (node (lf 101166882259080) (lf 16107044948) (lf 101166882259080) (lf 101166882259080)) (node (lf 16175079569) (lf 1130491477332590612) (lf 16175079569) (lf 16175079569)) (node (lf 3482023) (lf 5903633718300100444168) (lf 3482023) (lf 3482023))) (node (node (lf 9731940489) (lf 8412580074508629049372) (lf 101166076461092) (lf 9731940489)) (node (lf 12953460881) (lf 981890277923520576) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066907) (lf 999883787524096026) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506497) (lf 8191210127429340741640) (lf 3506497) (lf 3506497))) (node (node (lf 85232590957989897410068490) (lf 9150503889449974857772) (lf 104465953521726) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 9150593979034708475980) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 137999850209318) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 891813890684928012) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454623) (lf 1008905279020630068) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259986953) (lf 1103463281693196296) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507124990128) (lf 1071961172771455038) (lf 132507124990128) (lf 132507124990128)) (node (lf 12483387450) (lf 999900282278887444) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 286731) (lf 16643981319) (lf 6493974572352735019030) (lf 286731)) (node (lf 12013854883) (lf 9150620987438333214772) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1130511267736879112) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 1103512763877933126) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 126453166194790) (lf 7010510430214329516058) (lf 1663115)) (node (lf 130303739076749) (lf 16107044970) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486509076) (lf 1130525562193559572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162395) (lf 6493974564656153624584) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 1026906484061798428) (lf 8191210143922015158310) (lf 10403111059)) (node (lf 1387172460461703188) (lf 1116998268758081600) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 1103492970118201376) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 6051198665889813790732) (lf 3490133) (lf 3490133))) (node (node (lf 1279039888305635340) (lf 1116987273641803820) (lf 8781532989073698357310) (lf 1279039888305635340)) (node (lf 13624713411) (lf 1080989262411497556) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 138004682096682) (lf 66528037642313) (lf 66528037642313)) (node (lf 1138695) (lf 828744804740546580) (lf 1138695) (lf 1138695)))) (node (node (node (lf 1335435) (lf 1026926277217255488) (lf 7969741119849947774998) (lf 1335435)) (node (lf 15369281669) (lf 12885590080) (lf 15369281669) (lf 15369281669)) (node (lf 182524098199620) (lf 1130491476795719692) (lf 182524098199620) (lf 182524098199620)) (node (lf 136905775325369) (lf 138003608305758) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7526974222789667537028) (lf 8855211860285916020764) (lf 7969786161343779700768) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 918836585679126586) (lf 7449600047) (lf 7449600047)) (node (lf 8120901705) (lf 138001058545686) (lf 8120901705) (lf 8120901705)) (node (lf 3326247) (lf 828753600028393480) (lf 3326247) (lf 3326247))) (node (node (lf 98966516703378) (lf 105564659515436) (lf 108863999754282) (lf 98966516703378)) (node (lf 1531963) (lf 8855419050058031251528) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 138001058660388) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 675616912738271244) (lf 3391845) (lf 3391845))) (node (node (lf 6375612447) (lf 8486340042399976734772) (lf 8781623064364780814404) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 8855473103149164445786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906480301) (lf 138000521297968) (lf 15906480301) (lf 15906480301)) (node (lf 981879286095626284) (lf 8781343814799604269076) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 4630814725) (lf 1026932871938015243) (lf 999900282413105174) (lf 4630814725)) (node (lf 11208532105) (lf 13690896460) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 1103492968776024076) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 5534689829625983565832) (lf 3162371) (lf 3162371))) (node (node (lf 1433739) (lf 125354795368476) (lf 891800694129475616) (lf 1433739)) (node (lf 11216124835161333678096) (lf 7527172407557188288576) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16644833497) (lf 1130493676758532122) (lf 16644833497) (lf 16644833497)) (node (lf 3522869) (lf 7969786148149640167432) (lf 3522869) (lf 3522869))) (node (node (lf 5972959253) (lf 8043645201829859950636) (lf 972878686393663536) (lf 5972959253)) (node (lf 4362592315) (lf 1035940071327039564) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 1130500274633703462) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408241) (lf 8191075021639542636556) (lf 3408241) (lf 3408241))) (node (node (lf 14966841503) (lf 900818888634728500) (lf 1071967769371410506) (lf 14966841503)) (node (lf 127007083520195) (lf 1117019159479009382) (lf 127007083520195) (lf 127007083520195)) (node (lf 16108085422) (lf 138004682702958) (lf 16108085422) (lf 16108085422)) (node (lf 1008905281637974068) (lf 738671709728833556) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1122439) (lf 1035947770391609434) (lf 8191246163922941165590) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 126458467762266) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429389968) (lf 1130494775867523092) (lf 131956429389968) (lf 131956429389968)) (node (lf 3211529) (lf 6493929528659879837704) (lf 3211529) (lf 3211529))) (node (node (lf 10805715081) (lf 900805693018800156) (lf 8781541981979301953572) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 8412697187890150195264) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1126021967331803290) (lf 1130534358689366042) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162439) (lf 882780300735184904) (lf 3162439) (lf 3162439))) (node (node (lf 102814874558611) (lf 1035922479140995116) (lf 972885284000301124) (lf 102814874558611)) (node (lf 106115691389105) (lf 8855473095452583051340) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 138000520839210) (lf 135805189808295) (lf 135805189808295)) (node (lf 3187075) (lf 7231979437793722482700) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454609) (lf 1080962874132299828) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745161) (lf 1130488177992351752) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 1130512371275055172) (lf 811059) (lf 811059)) (node (lf 13422362635) (lf 882786897804951572) (lf 13422362635) (lf 13422362635))))) (node (node (node (node (lf 548899) (lf 864793387331960839) (lf 7969714098252183502870) (lf 548899)) (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1130514566271811592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 1130525565817438282) (lf 958565) (lf 958565))) (node (node (lf 42333143932933) (lf 131950724382826) (lf 855785094605422618) (lf 42333143932933)) (node (lf 129753983254668) (lf 7527136375461634375738) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376022039) (lf 1103466581167652886) (lf 6376022039) (lf 6376022039)) (node (lf 3293467) (lf 7305631303900850290696) (lf 3293467) (lf 3293467))) (node (node (lf 14161240211) (lf 9150666010240467468316) (lf 8781559997477323096102) (lf 14161240211)) (node (lf 101716973740181) (lf 8265060189303468556360) (lf 101716973740181) (lf 101716973740181)) (node (lf 193520556769312) (lf 1103503965234642976) (lf 193520556769312) (lf 193520556769312)) (node (lf 3359067) (lf 828743704692031500) (lf 3359067) (lf 3359067))) (node (node (lf 88521223397517) (lf 109963242962996) (lf 7969903271426765963326) (lf 88521223397517)) (node (lf 14161600707) (lf 1117019159478976596) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801099) (lf 1130507971886301232) (lf 61030076801099) (lf 61030076801099)) (node (lf 900805696441352220) (lf 7969669061156398088212) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 1597603) (lf 1080969472745799744) (lf 891795194289405974) (lf 1597603)) (node (lf 8412526040113556504708) (lf 126456722931776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906480331) (lf 134699569987596) (lf 15906480331) (lf 15906480331)) (node (lf 136905573990584) (lf 138004682096744) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 139271) (lf 810733700471226396) (lf 999900283084193824) (lf 139271)) (node (lf 12819226791) (lf 1026922976333430842) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 1130511268676403222) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 7453232278088559411208) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 119858310889516) (lf 891817184522125354) (lf 1237015)) (node (lf 32439015923739) (lf 8486529204579442917448) (lf 32439015923739) (lf 32439015923739)) (node (lf 1035953273856082082) (lf 1103490771363348516) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539301) (lf 7453160222693544607756) (lf 3539301) (lf 3539301))) (node (node (lf 4228112407) (lf 864790090139303988) (lf 8191264204709729747014) (lf 4228112407)) (node (lf 125907840344261) (lf 8855464099248444571744) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584211051) (lf 134703329247300) (lf 7584211051) (lf 7584211051)) (node (lf 1116987273641295879) (lf 828750302298767380) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 13221568645) (lf 1080976070084001868) (lf 7305766419586253045782) (lf 13221568645)) (node (lf 12416589989) (lf 126457528238156) (lf 12416589989) (lf 12416589989)) (node (lf 16174915785) (lf 134699570495500) (lf 16174915785) (lf 16174915785)) (node (lf 3227907) (lf 6493920521460625080328) (lf 3227907) (lf 3227907))) (node (node (lf 783713206245867654) (lf 7379535384781250838556) (lf 1071944679627227168) (lf 783713206245867654)) (node (lf 12953460911) (lf 9150485886046581620800) (lf 12953460911) (lf 12953460911)) (node (lf 1794139) (lf 1130500273828397082) (lf 1794139) (lf 1794139)) (node (lf 3211583) (lf 909828288926007304) (lf 3211583) (lf 3211583))) (node (node (lf 1269787) (lf 900814489111822380) (lf 8191246178216592326704) (lf 1269787)) (node (lf 106115691405471) (lf 8265123241897275113548) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 1103489671985922086) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 101164465340428) (lf 3359091) (lf 3359091))) (node (node (lf 4362346525) (lf 8043699249423435006004) (lf 1071978764487688286) (lf 4362346525)) (node (lf 126457260597382) (lf 137998776573974) (lf 126457260597382) (lf 126457260597382)) (node (lf 62129856913457) (lf 1130512370872401982) (lf 62129856913457) (lf 62129856913457)) (node (lf 1026919680415924276) (lf 792714901499232276) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 1122313) (lf 1117012563415990362) (lf 8191264178321450680342) (lf 1122313)) (node (lf 1417261) (lf 125359358771296) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1130500273425743892) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 7305586267904576503816) (lf 3326217) (lf 3326217))) (node (node (lf 1319057) (lf 8486421093999130017820) (lf 891803990382428198) (lf 1319057)) (node (lf 3557187603) (lf 8412724209487914467392) (lf 3557187603) (lf 3557187603)) (node (lf 6510338139) (lf 137999447048224) (lf 6510338139) (lf 6510338139)) (node (lf 3162443) (lf 8191246156226359771144) (lf 3162443) (lf 3162443))) (node (node (lf 120409073868947) (lf 8486484153190006341676) (lf 108864000032838) (lf 120409073868947)) (node (lf 106115624272048) (lf 1008926169741606996) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108012517094375590) (lf 138001460477994) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3416479) (lf 855760901994168332) (lf 3416479) (lf 3416479))) (node (node (lf 1008911880453079184) (lf 8855419039062914973748) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564270279) (lf 1130493675550572552) (lf 14564270279) (lf 14564270279)) (node (lf 2056437) (lf 1103503967650562116) (lf 2056437) (lf 2056437)) (node (lf 1138772) (lf 891794097059708948) (lf 1138772) (lf 1138772))))) (node (node (node (node (lf 1204357) (lf 981886982677020730) (lf 738672805079711766) (lf 1204357)) (node (lf 15369281699) (lf 119859250413626) (lf 15369281699) (lf 15369281699)) (node (lf 120410282221763) (lf 134699302060040) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 1130534361910591562) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017446539126980612) (lf 94568469331996) (lf 7305766421785276301338) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8855301948771138011194) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 1103472078725873686) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 720650714149552136) (lf 3277089) (lf 3277089))) (node (node (lf 3557007381) (lf 810742496564248620) (lf 999890383721447462) (lf 3557007381)) (node (lf 1098979476296319124) (lf 1008916274136907848) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272225) (lf 1071944680097038368) (lf 15101272225) (lf 15101272225)) (node (lf 3490139) (lf 7453151215494289850380) (lf 3490139) (lf 3490139))) (node (node (lf 87971467575444) (lf 123157382692916) (lf 8781623061066245931070) (lf 87971467575444)) (node (lf 8338874188302428700867) (lf 8412724223781565628506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098538) (lf 1130512369932877872) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1116978478555529244) (lf 5903651739295679725588) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1409359877) (lf 1008916276754251848) (lf 7453277321781414592534) (lf 1409359877)) (node (lf 1324114368627269638) (lf 112163608428616) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15906480325) (lf 101164465954828) (lf 15906480325) (lf 15906480325)) (node (lf 2056429) (lf 6051162634893771505672) (lf 2056429) (lf 2056429))) (node (node (lf 647199) (lf 810733701947621404) (lf 7969849211738563002400) (lf 647199)) (node (lf 1450033) (lf 8486484160886587736122) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 1130514567211335702) (lf 8120901717) (lf 8120901717)) (node (lf 3211569) (lf 8781397851398063046664) (lf 3211569) (lf 3211569))) (node (node (lf 10604437638) (lf 11543593004) (lf 972885277557686314) (lf 10604437638)) (node (lf 1414162721943142426) (lf 1035937872572366920) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 1103500666968145956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342697) (lf 7010456379322219577356) (lf 3342697) (lf 3342697))) (node (node (lf 10805829783) (lf 864790091615698996) (lf 972886378143219782) (lf 10805829783)) (node (lf 918844288368394372) (lf 9150666047623862812768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584211023) (lf 138002266783818) (lf 7584211023) (lf 7584211023)) (node (lf 837768496066019380) (lf 7453205263087864905748) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 11074183301) (lf 123154362794068) (lf 855766399552307222) (lf 11074183301)) (node (lf 101166882275492) (lf 15033172052) (lf 101166882275492) (lf 101166882275492)) (node (lf 16174915729) (lf 1103464382010146836) (lf 16174915729) (lf 16174915729)) (node (lf 3293443) (lf 7969660047360073564168) (lf 3293443) (lf 3293443))) (node (node (lf 3288473613) (lf 9150422815860589019164) (lf 90166933143588) (lf 3288473613)) (node (lf 11879686289) (lf 8412634137495366893632) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275530) (lf 1130511268944838682) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 1071957875511640072) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 8265060173910305767468) (lf 8781623053369664536624) (lf 50031738740763)) (node (lf 864796144299262110) (lf 9150566957436944203852) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 56631493189671) (lf 1130514568285077542) (lf 56631493189671) (lf 56631493189671)) (node (lf 3252619) (lf 76972793610252) (lf 3252619) (lf 3252619))) (node (node (lf 6510092321) (lf 918833287144243252) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 138003608412254) (lf 57729259987013) (lf 57729259987013)) (node (lf 202317723664432) (lf 1103503967247908926) (lf 202317723664432) (lf 202317723664432)) (node (lf 1080962875944468532) (lf 855785094202769428) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 900799099506311300) (lf 1117015862219309152) (lf 972859989864153110) (lf 900799099506311300)) (node (lf 26941055082509) (lf 136354475212896) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1130507970007253012) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 675614717875765256) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 1026906483659014172) (lf 882806693175001126) (lf 1812111379)) (node (lf 12148170915) (lf 8486529200181396406336) (lf 12148170915) (lf 12148170915)) (node (lf 778331) (lf 138001058627616) (lf 778331) (lf 778331)) (node (lf 3293515) (lf 8191264170624869285896) (lf 3293515) (lf 3293515))) (node (node (lf 8043618171440365453450) (lf 9150593961442522431532) (lf 118759604682840) (lf 8043618171440365453450)) (node (lf 106115221553312) (lf 1117012562409111636) (lf 106115221553312) (lf 106115221553312)) (node (lf 66527500755045) (lf 138001997414442) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539325) (lf 8191327223218675843084) (lf 3539325) (lf 3539325))) (node (node (lf 2885984291) (lf 1008905279691817012) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 137997836435464) (lf 13490495625) (lf 13490495625)) (node (lf 2056439) (lf 1103512763743715396) (lf 2056439) (lf 2056439)) (node (lf 15033524320) (lf 8781623037976501747732) (lf 15033524320) (lf 15033524320)))))) (node (node (node (node (node (lf 548869) (lf 1138794) (lf 7010456384819777716246) (lf 548869)) (node (lf 11208532131) (lf 8855464075059188760628) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 1103486371437723656) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056403) (lf 1130525565549002822) (lf 2056403) (lf 2056403))) (node (node (lf 614411) (lf 1080989262411497483) (lf 7010483408616565243930) (lf 614411)) (node (lf 97318390243469) (lf 15435907174) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623764) (lf 1130514567077117972) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293455) (lf 6051252706886319079432) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 8412724189696705167388) (lf 1071957877524906022) (lf 10403094675)) (node (lf 1482805) (lf 8855473088855513284672) (lf 1482805) (lf 1482805)) (node (lf 123160269373598) (lf 1130511269347491872) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391829) (lf 5534689831825006821388) (lf 3391829) (lf 3391829))) (node (node (lf 15944730714125) (lf 8855473077860397006892) (lf 7969876249829001691198) (lf 15944730714125)) (node (lf 5570650179) (lf 1117015860944044116) (lf 5570650179) (lf 5570650179)) (node (lf 66528037642341) (lf 16442523690) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473791) (lf 6124994653782087483412) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1335431) (lf 900825487650652224) (lf 828753600967917590) (lf 1335431)) (node (lf 15369347237) (lf 136351925076026) (lf 15369347237) (lf 15369347237)) (node (lf 119860392116362) (lf 1103464381473275916) (lf 119860392116362) (lf 119860392116362)) (node (lf 1693419988130267224) (lf 1103512765085892696) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 112710479093893) (lf 8264916049926136627228) (lf 7969741125347505913888) (lf 112710479093893)) (node (lf 7449468971) (lf 900822187169611834) (lf 7449468971) (lf 7449468971)) (node (lf 6510288969) (lf 1103478675795738646) (lf 6510288969) (lf 6510288969)) (node (lf 3211559) (lf 7969732104954111623176) (lf 3211559) (lf 3211559))) (node (node (lf 99516339626117) (lf 810742498040643628) (lf 972874282441244714) (lf 99516339626117)) (node (lf 16711622837) (lf 8265123239698251857992) (lf 16711622837) (lf 16711622837)) (node (lf 6778806339) (lf 1103478676735262756) (lf 6778806339) (lf 6778806339)) (node (lf 3490145) (lf 5682272791614206427148) (lf 3490145) (lf 3490145))) (node (node (lf 2214846491) (lf 136351522422836) (lf 891820485338775620) (lf 2214846491)) (node (lf 55531042054213) (lf 1026940568922259546) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177901) (lf 1103503966308384816) (lf 16175177901) (lf 16175177901)) (node (lf 837764098019508268) (lf 828747003763834900) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 4630618117) (lf 1117002667811340360) (lf 891813891356016662) (lf 4630618117)) (node (lf 1035923583015338118) (lf 13422641224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1130511268005314572) (lf 5302214727) (lf 5302214727)) (node (lf 25636487230) (lf 7453115184498247565320) (lf 25636487230) (lf 25636487230))) (node (node (lf 1302673) (lf 109961632350236) (lf 8781532972581023940640) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1035930175990972474) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930377) (lf 137998776467478) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391797) (lf 7010555456314998652936) (lf 3391797) (lf 3391797))) (node (node (lf 5972959255) (lf 837764095804915756) (lf 1071975465952673834) (lf 5972959255)) (node (lf 1126004372998078618) (lf 9150666034429723279432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 125909316706469) (lf 1130534359360454692) (lf 125909316706469) (lf 125909316706469)) (node (lf 3285391) (lf 7305631306099873546252) (lf 3285391) (lf 3285391))) (node (node (lf 14966579355) (lf 8265042163909842763828) (lf 8191327257303536304202) (lf 14966579355)) (node (lf 1630279) (lf 1117018059967381604) (lf 1630279) (lf 1630279)) (node (lf 132507192058031) (lf 16443179112) (lf 132507192058031) (lf 132507192058031)) (node (lf 98965106884660) (lf 738671705568083988) (lf 98965106884660) (lf 98965106884660)))) (node (node (node (lf 188423) (lf 1008926172358901850) (lf 8781532967083465801750) (lf 188423)) (node (lf 32438747504683) (lf 16643981396) (lf 32438747504683) (lf 32438747504683)) (node (lf 131956429390024) (lf 1103472078591655956) (lf 131956429390024) (lf 131956429390024)) (node (lf 3514795) (lf 6051207670890045292552) (lf 3514795) (lf 3514795))) (node (node (lf 10805715085) (lf 8486367050803601473564) (lf 7231979450987862016036) (lf 10805715085)) (node (lf 16174817457) (lf 1008911876090396736) (lf 16174817457) (lf 16174817457)) (node (lf 122610245001371) (lf 1130525562596212762) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522881) (lf 7305793433487435923464) (lf 3522881) (lf 3522881))) (node (node (lf 87421711769747) (lf 981879282807242796) (lf 1071961177267748926) (lf 87421711769747)) (node (lf 175926223028272) (lf 8486529206778466173004) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 1103512761730449446) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473785) (lf 972878683977744396) (lf 3473785) (lf 3473785))) (node (node (lf 106113677893777) (lf 1026919677798547508) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745221) (lf 1130484879457419272) (lf 57730333745221) (lf 57730333745221)) (node (lf 958563) (lf 1103512763341062206) (lf 958563) (lf 958563)) (node (lf 12886007872) (lf 101165002719252) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548875) (lf 16644104312) (lf 828750302432985110) (lf 548875)) (node (lf 15235080355) (lf 1080962874132480052) (lf 15235080355) (lf 15235080355)) (node (lf 58829174300739) (lf 1103490769484300296) (lf 58829174300739) (lf 58829174300739)) (node (lf 1728691) (lf 1130534361642156102) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 1080990363466727526) (lf 101165404864538) (lf 1155085)) (node (lf 96768634421388) (lf 16643981418) (lf 96768634421388) (lf 96768634421388)) (node (lf 6376071239) (lf 134700107366420) (lf 6376071239) (lf 6376071239)) (node (lf 3195163) (lf 828750301493461000) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 9150611967044938924060) (lf 7453376409769309945894) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 9150666030031676768320) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818520) (lf 1130514567882424352) (lf 193520556818520) (lf 193520556818520)) (node (lf 3539285) (lf 6124985642184786214924) (lf 3539285) (lf 3539285))) (node (node (lf 1279038238836817932) (lf 9150666019036560490540) (lf 7453376422963449479230) (lf 1279038238836817932)) (node (lf 14161584323) (lf 1117018059967332436) (lf 14161584323) (lf 14161584323)) (node (lf 13282196222757368004680) (lf 134702523875376) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 810733703893778460) (lf 7010438369321756573716) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 1597579) (lf 1035933476472012864) (lf 8191102048734865047574) (lf 1597579)) (node (lf 125906229502117) (lf 119859653066816) (lf 125906229502117) (lf 125906229502117)) (node (lf 182524098199564) (lf 1103472078054785036) (lf 182524098199564) (lf 182524098199564)) (node (lf 136905708437720) (lf 1130534363252768862) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7527046280383705464964) (lf 9150359765465805717532) (lf 855785095008075808) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 9150503897146556252218) (lf 11879702695) (lf 11879702695)) (node (lf 729161) (lf 1103486372377247766) (lf 729161) (lf 729161)) (node (lf 3162411) (lf 7010510420318724866056) (lf 3162411) (lf 3162411))) (node (node (lf 98966046916740) (lf 109962706092076) (lf 118759604551722) (lf 98966046916740)) (node (lf 34638576115755) (lf 9150566955237920948296) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 1103486373316771876) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 6493929530858903093260) (lf 3424613) (lf 3424613))) (node (node (lf 2080595991) (lf 9150422829054728552500) (lf 999906876395864132) (lf 2080595991)) (node (lf 112713432342723) (lf 1080983764853407834) (lf 112713432342723) (lf 112713432342723)) (node (lf 1080994217999302828) (lf 1103512762401538096) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1026915282369413164) (lf 6125039689778361270292) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 9463472261) (lf 1026932874555457612) (lf 101165136936982) (lf 9463472261)) (node (lf 12416589991) (lf 119860458373196) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 5682263782215928414216) (lf 3187075) (lf 3187075))) (node (node (lf 1302663) (lf 131951865233436) (lf 7969903254934091546656) (lf 1302663)) (node (lf 11216124835161333661712) (lf 900825484228100160) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16644776136) (lf 1130494776270176282) (lf 16644776136) (lf 16644776136)) (node (lf 3359035) (lf 855785093397463048) (lf 3359035) (lf 3359035))) (node (node (lf 5972860937) (lf 8412580083304722071596) (lf 101166881767472) (lf 5972860937)) (node (lf 4362592303) (lf 112157300260940) (lf 4362592303) (lf 4362592303)) (node (lf 1099004218327990436) (lf 134702523793446) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457393) (lf 7969732107153134878732) (lf 3457393) (lf 3457393))) (node (node (lf 8191210140627843104918) (lf 8855337974269622157364) (lf 999917871512141912) (lf 8191210140627843104918)) (node (lf 109964519030918) (lf 9150666050922397696102) (lf 109964519030918) (lf 109964519030918)) (node (lf 131957436235950) (lf 1103489673596534846) (lf 131957436235950) (lf 131957436235950)) (node (lf 1008905281906409524) (lf 828753600833699860) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 1237127) (lf 119855827992666) (lf 891795196571336726) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 14630600794) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429357200) (lf 134700106858516) (lf 131956429357200) (lf 131956429357200)) (node (lf 3227913) (lf 828744803935240200) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 900805694495195164) (lf 7969903257133114802212) (lf 11879456905)) (node (lf 1466419) (lf 981890278997311552) (lf 1466419) (lf 1466419)) (node (lf 1126020317460381850) (lf 1130493677161185312) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211591) (lf 8781532959386884407304) (lf 3211591) (lf 3211591))) (node (node (lf 120407060603027) (lf 94565114216492) (lf 999906881764573252) (lf 120407060603027)) (node (lf 106115691389089) (lf 9150621000632472748108) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846534) (lf 16443179050) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3219847) (lf 7305766414088694906892) (lf 3219847) (lf 3219847))) (node (node (lf 864779649745649808) (lf 1116991671688134708) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13490512069) (lf 1103469878763061256) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 1103492972534120516) (lf 679987) (lf 679987)) (node (lf 13691314252) (lf 7453376399873705295892) (lf 13691314252) (lf 13691314252))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793392365174842) (lf 8191075027137100775446) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 109963645616186) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 1103500665089097736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958549) (lf 134703731245130) (lf 958549) (lf 958549))) (node (node (lf 42334217805837) (lf 136348770959466) (lf 882806692369694746) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 8043645209526441345082) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375923735) (lf 1130488178931875862) (lf 6375923735) (lf 6375923735)) (node (lf 3490077) (lf 7453205256490795139080) (lf 3490077) (lf 3490077))) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 8191327237512327004198) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8412634141893413404744) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321433) (lf 1130525562998865952) (lf 15101321433) (lf 15101321433)) (node (lf 3391835) (lf 7010429357724455305228) (lf 3391835) (lf 3391835))) (node (node (lf 86322065875085) (lf 112162266251316) (lf 909831585313407038) (lf 86322065875085)) (node (lf 15235342531) (lf 131948912394324) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 1103489672657010736) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770967351324) (lf 8191029990041315360788) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 7158066364012550996100) (lf 1116998269764829248) (lf 909809593067323414) (lf 7158066364012550996100)) (node (lf 1368103) (lf 12885770304) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 137998104870924) (lf 13758980237) (lf 13758980237)) (node (lf 2056411) (lf 5460866824533992112136) (lf 2056411) (lf 2056411))) (node (node (lf 385041) (lf 8264952078723155656732) (lf 101165808025632) (lf 385041)) (node (lf 16040452263) (lf 1116994970223018042) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 1103490770423824406) (lf 6510288981) (lf 6510288981)) (node (lf 3457325) (lf 7969741112153366380552) (lf 3457325) (lf 3457325))) (node (node (lf 86871553228934) (lf 123156845821996) (lf 972881979022753834) (lf 86871553228934)) (node (lf 1414164371814629418) (lf 1026930673317609544) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069)) (node (lf 3408231) (lf 7969669056758351577100) (lf 3408231) (lf 3408231))) (node (node (lf 6375596055) (lf 8043645206227906461748) (lf 909835983359918150) (lf 6375596055)) (node (lf 125907571875973) (lf 9150612004428334268512) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856929871) (lf 134703463465030) (lf 62129856929871) (lf 62129856929871)) (node (lf 1116987274916986924) (lf 7010483405318030360596) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 10000375941) (lf 1117004866834595916) (lf 7453340372176197894166) (lf 10000375941)) (node (lf 11879620745) (lf 13691076684) (lf 11879620745) (lf 11879620745)) (node (lf 13758963857) (lf 137998105378828) (lf 13758963857) (lf 13758963857)) (node (lf 3252619) (lf 828743704423596040) (lf 3252619) (lf 3252619))) (node (node (lf 1187857) (lf 7527109337371195686940) (lf 101166075953188) (lf 1187857)) (node (lf 16174686383) (lf 918839882737614912) (lf 16174686383) (lf 16174686383)) (node (lf 52232909905995) (lf 138001058578458) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244351) (lf 972878683709308936) (lf 3244351) (lf 3244351))) (node (node (lf 32437539397651) (lf 8043681230626878980140) (lf 8781541988576371720240) (lf 32437539397651)) (node (lf 864796144299262110) (lf 8486484170782192386124) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616135) (lf 1130511269750145062) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391859) (lf 855760899175432204) (lf 3391859) (lf 3391859))) (node (node (lf 6509830173) (lf 8265060178308352278580) (lf 6509830173) (lf 6509830173)) (node (lf 126457193447558) (lf 16845283370) (lf 126457193447558) (lf 126457193447558)) (node (lf 202317723713640) (lf 1130514569895690302) (lf 202317723713640) (lf 202317723713640)) (node (lf 98963160465419) (lf 972858889278406676) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 9740205138888510980100) (lf 1117012563684425818) (lf 909809595080851478) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 126458870415456) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 134702523645972) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 7453160220494521352200) (lf 3178765) (lf 3178765))) (node (node (lf 1450129) (lf 918820093004709916) (lf 1071947978161602598) (lf 1450129)) (node (lf 3959840803) (lf 8486511185782886891584) (lf 3959840803) (lf 3959840803)) (node (lf 6510338139) (lf 1103478676466827296) (lf 6510338139) (lf 6510338139)) (node (lf 3195211) (lf 891787499989942280) (lf 3195211) (lf 3195211))) (node (node (lf 6862900449933387776138) (lf 981879283881033772) (lf 1071965575314260038) (lf 6862900449933387776138)) (node (lf 106115624272032) (lf 1035947767908483156) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720617126) (lf 134703328297002) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3441021) (lf 7969885229540465754124) (lf 3441021) (lf 3441021))) (node (node (lf 1008911880453062800) (lf 9150566944242804670516) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512009) (lf 1103473177297993736) (lf 13490512009) (lf 13490512009)) (node (lf 2007267) (lf 1130525565414785092) (lf 2007267) (lf 2007267)) (node (lf 14630838362) (lf 7969903248337021779988) (lf 14630838362) (lf 14630838362))))) (node (node (node (node (lf 1335429) (lf 102263641948218) (lf 6493992586751244533782) (lf 1335429)) (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 981896882577490058) (lf 137997836943368) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 999917872384557144) (lf 2007221) (lf 2007221))) (node (node (lf 81000834017453136196747268) (lf 7379472334386467536924) (lf 8191210137324945391642) (lf 81000834017453136196747268)) (node (lf 4228259887) (lf 900822185693216826) (lf 4228259887) (lf 4228259887)) (node (lf 6510288981) (lf 1130493676490096662) (lf 6510288981) (lf 6510288981)) (node (lf 3178789) (lf 8781370829800298774536) (lf 3178789) (lf 3178789))) (node (node (lf 5704491029) (lf 8043591158634331406380) (lf 8781650069469870669862) (lf 5704491029)) (node (lf 1098977826827436180) (lf 1026930672914825288) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709958062240) (lf 1130534359092019232) (lf 123709958062240) (lf 123709958062240)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575436) (lf 125356405981236) (lf 999903577860980798) (lf 87971467575436)) (node (lf 1613893) (lf 8486511200076538052698) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 1103492971191943216) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1116978478823964700) (lf 6051225691885624573972) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 2483101701) (lf 1026930675263766600) (lf 7969786155846221561878) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 13422461000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931085) (lf 134702523580428) (lf 13758931085) (lf 13758931085)) (node (lf 2007277) (lf 630578717441228808) (lf 2007277) (lf 2007277))) (node (node (lf 647215) (lf 8855247889082935050268) (lf 855771897110446112) (lf 647215)) (node (lf 35737416622125) (lf 981886980462428218) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769417) (lf 1103500666028621846) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244337) (lf 792708304429465608) (lf 3244337) (lf 3244337))) (node (node (lf 2214780949) (lf 136350985551916) (lf 972886377069330474) (lf 2214780949)) (node (lf 105015911276699) (lf 8855473093253559795784) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134604255219359170628) (lf 1130525563267301412) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3359083) (lf 7305604284502109274124) (lf 3359083) (lf 3359083))) (node (node (lf 12819112095) (lf 9150449850652492824628) (lf 8781623065464292442182) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 1035953265735155812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960551) (lf 134704671424600) (lf 7449960551) (lf 7449960551)) (node (lf 864790093561856052) (lf 7969714097152671875092) (lf 864790093561856052) (lf 864790093561856052)))) (node (node (node (lf 13221666949) (lf 123154631229524) (lf 7305793441184017317910) (lf 13221666949)) (node (lf 96768164659336) (lf 15301640276) (lf 96768164659336) (lf 96768164659336)) (node (lf 16175079625) (lf 1130485979774369812) (lf 16175079625) (lf 16175079625)) (node (lf 3318163) (lf 8191020976244990836744) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 7379562406379015110684) (lf 7969786163542802956324) (lf 2214731785)) (node (lf 16174686381) (lf 8486421113790339317824) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224275482) (lf 1130512368456482842) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408193) (lf 7231979435594699227144) (lf 3408193) (lf 3408193))) (node (node (lf 85231410240267290920763402) (lf 8412634126500250615852) (lf 1071953475720249392) (lf 85231410240267290920763402)) (node (lf 105565935485086) (lf 8412724216084984234060) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808136231) (lf 1103500667102363686) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 7969786150348663422988) (lf 3375481) (lf 3375481))) (node (node (lf 87046201075363972919820304) (lf 8855355988668131672116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 138004682154094) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194349) (lf 1130525565012131902) (lf 16175194349) (lf 16175194349)) (node (lf 1116991672695062580) (lf 882806691967041556) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1138699) (lf 1035953267681312868) (lf 8781623039076013375510) (lf 1138699)) (node (lf 1351106279510458404) (lf 126459138850916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119860928987282) (lf 1103489670777962516) (lf 119860928987282) (lf 119860928987282)) (node (lf 3162383) (lf 8781325793804024987656) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 1035913683047972892) (lf 891813892429758502) (lf 1812127763)) (node (lf 12148170899) (lf 1026926275271098432) (lf 12148170899) (lf 12148170899)) (node (lf 6376087631) (lf 855771897982861344) (lf 6376087631) (lf 6376087631)) (node (lf 3342667) (lf 8191327221019652587528) (lf 3342667) (lf 3342667))) (node (node (lf 8043618172539877081226) (lf 8486529189186280128556) (lf 1071975470918910040) (lf 8043618172539877081226)) (node (lf 1597507) (lf 1026943867054456916) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 138002265882666) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359103) (lf 8781623033578455236620) (lf 3359103) (lf 3359103))) (node (node (lf 2886000675) (lf 8855446060660679245876) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 1103478674856214536) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023651) (lf 1130534361507938372) (lf 2023651) (lf 2023651)) (node (lf 15301927012) (lf 999880488116797460) (lf 15301927012) (lf 15301927012)))))))
set_option maxRecDepth 524288 in
private def p38832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ac02b8c68801706fc0e4800b19f232a40a28c0104a63642005c7ab056a002c96481fd054e02140df81c5039207340d2863d052201c431c86370c0a17f413b80b506b2091c1b182c70ade1aec91a864f0d5e09bc2cb8cbd00ce4b0a05ac0890c6e02d407192c52542343a964c1bf038a07240e681a51ada334c6528d8519ea0a84041806708a2038c060867f0c9e1aec150863906b20d8c16692c78baa3622349c7470d254b1615380850c6e112c2cb897704de1ac432986810182038c66584d91a2d002e01892ab006a007c31e82b501120a443d586390c6e090c1ac927106c20d8c05780ab034a07340e481bf08520604213837d04a6179400592c51952327c64b8cbd198609dc2cb84d912ed4b1603392c30b2e4b144c585bb13094b162cb8637258a09dc6668d3f1a8613642ea8baea58b33e40a28c008017002c65252c3854e02146d08d3b1a1e385413b80e308a24a0a005ccf51ada334c6c28d7f01c60a8404180ff08a2136400552b383fa021421f84371bfe38740268383002d4a8e31c92b2a51f48ac16347ab8f5636c431c92a306b11eae94787ab0c7a0af414852bd853a01a431c92c125054a3e94781a5257a1eac6c68085050e36c414d81cd1c5e49dc0e48cc900ce06fc68f80e3018219fc32786bb04ea0b1c31c92c186c60d62452c8a50d494a5e0ca92a4a51f4a3c94b92c118454a5e94e80d1252d4b0612c8dcca57f1db435252bd8f564ae49578d1f0c7a0a5495e81c91992051495f52bd8f564ae4158863925794afe12b8c22a57b4a8c1ae52bb8ede1a3a95cc63d05254ade3b686eca56b0584060865b8d1e1dbc340400b82c21a3c34986530cb61a0437d80c100161052957c1bf0c720ac41b8835c8f571eac6e652a58c7218dc045817aa4f749ec0c2808918b51eae3d5806d01a2308c95892af1a3d1eae31c92a525621eac6d892b386da0d62958c639037e0dbc1ae47ab9b1a1eac13b8d47254a347c12c8c23255f4a740e492ad828a3322955c1c524cd4a963d58d8d0c72034c1588db104ee351c1ac836f1a3e4a5c12c8c22a52f052c0a28c9319924a260828136914b1db433547ab8c724a5c45287ab06b1229631b87ad2512031c0e681c9038a06fc7178cc919da03fc45292a4a4fb10a420a47ab8c720d841b18d8d0c6e18e494b894512ee09ac3d687ab2512021406482b11b6249f468f836f1b994aa63c08754a54f1364952ce1d246a125c70752a386da3732950c43708454a5e94b863709fa4a7e2858e2ea53b18e41b0529b8cbe1aaa94cc5250b36496e92d873ea52f073427e8e2ea52b1e0c3a0c7750e814a4e35580c10cbe1a1a948c63906b14a1631c863725094a26944928f9a3e3734946c63925170dbc1ac5289834a18e431b81a7035233b4664808b25094a1e0ff8238a50b04340bf5283858e4a06060927f8d761db433f527d8c7218dc07182c70d761b04327865b0cfe1a7406092771c5e141c28681df030249ec0bd8cec914b33b468f927b24ee020c31b84d9114a05840cf819d0d26015c057865b08521bec20a8383087e37fa93dc181030606146498c5b24f3015c05552778c6e113422492759c1e48d470e52738c72033c0688360a4e318e4937c0c724db03241b0474f8bb21996332874ea4d749743235269845648ca933c6390c6e4996045817e86b718142fe857086b30d6c0698358a4c70ae42e8524ba4961b3a107c20d041e1842930d2570a1d40a683890290ab241ba92fc61b065218c2333c6670ed149460eb8510a3ef497432446618cc21dcc8fb46c78eea1b1a289c63b0a2649443b9525d8efe496e33492598ee218ea92bd2470e45495630d86308e4b144430b84730e4a1a2c24346e58e4e199c37283688e13185c331c7090cc61dde3bb863aa4a7143c38392518eea1c8a927c47909bd49363bf924b8f021b12910c30d0d9318ec91086c8a4930da436f92478cc21dcc31d47598eb217c2345c7650e11054e0a986670d15491638292438f021c52920c7150f021d7a91fc61b0c5d0d0e31c834285d71d9436442d985d60b6406a523d806200cc29a523b8c0a17dc32052398c2e12842398484a46f007401983bc841308241a25235811a0e4c21352338c3e0c8c18d5231820a04a2917d22f0af6161c5b7522f96e615f45b6522d859248ae35292298eda1aea1a2c6390689489e03680ed00f9489617d831aa44718ec39792218eca1dda105c209041618421e7c073079d487e18c8128a43b01b407a840100f9486e085847ea4330704282521781da48560de81f0a42703b403683ff00f9484626a9205241107de082812a83e707dc06381f28c6b131c31a520f8c3618d2906c51b08dd482e15985cea413305426c8c1aa40f187c1158552883f02341c6841e87a301cc1f7838b07a148160e0851b0a0d480e03683f707a1480603680f107fa01f220fc433083d47fe1fb83cea3fb18ec1b387730eea1b7a8fdc233044200da315c7730cc21d8431551f9898618aa8fbc6130c7547d620684dd23e718ec38a91f18f021dc28f7c6130c5215043b0872d8eea1cb28f6c63b0d6e1d443bc51eb8b5a19028f4c40d09c5479e23080d4a3cb1d7c8f1c7810efd478630984b10c5505e608a8178a3bf12a42518b84a3bb184c31551db85821772886d1a12326157c88651d989ea11e426e51d7858209fa313c6130c4d) (ReplayFast.packedGroup 6 0x4af628e81f4a51b038406e92a117c5195e31c83590cae193c00587ab0c6e18142fe8d7f246a15e46a48637246a35f42af8a869797125c6c246578c9e195c6de92f90cae4b8c9a380cd06c61eac9428637084e00cc9558637246a4a8490292d717964a2c703845125852f2e22792c31881195e042864f25f24a1400587ab0c7a18dc30285fd06de17942b88bcb269e4c1494681a91c32038c32b9235089e382a945c637011a48d4211843718952f2e31b8d5d1aca48d42ea8d5b0aae2f2a329c0e301c22fc2327d28500161eac94592bd0ca6165c32780e325220dbc946464f8f56194c2cb9355257a4a2c2258087250a0a840058657034a06a40d7864f04f24a341b7863d0c0a17f42f2857125820b045e5855918ae4a5c67552c1960a16ec583464f83fe18e413786af0c9e1aec96082c6a51b18f430285fd0bca15c49828d1a8caf01a41508639018219fc341864f0cae1aec354930306b20d8c2dd82cc8ca74d5495e928b00d21eac2258087250a0a849ab92c70ca633d40d480c10d06195c354814517fa09646c48d250ab207ec11d46538f564a1497c808708964a2c95e935526ae4b1c94692eb00d20a840df92b106de03240f781810ca64a5c0c98c3718e209f46928259259b05045fe4653810e18dc9668cd301821a04329868f02c213642858d84a58f035c07180e101ba33d45fe8c37037e0dbc036804f00fa0224057845303e94a3696381a9251a33d2963c06905424b1c9405357a6aa4af494580690f56112c04392f9250a0a8431e827525720a4412c8d8917fa17540709281034a06a4966929719e94d5694587ab25f24a140058ca50b2e4d3a9a9c6b126a34b94164534f8c7a18142fe85e50ae2331c982c5d50ab22f2a95ed2f9195a4b8c0df863906b24af40d781b70c6e335c9828dc4a57b4be49719347019a18e41ac8363037e49c494587ab0896021c94282a10c6e35c49618c41252e335c07f92051b8a136495e80e1180a013c90e84911b814af603492bd018209d413b86811a5a194c02c868f015606040b0534d84ee30c29a5c051244d4a2e005928b1aa14d2631b81af036e333c6b09305a60a4a92945c00b0c724d249458cf2a6931eac005928525f2352465180670896021c15080e3035235942ea928104ee348412c814517f14d1e31c92f0a68b35742af8e00a6871dbc33c5281a5020b229a0c0dd267f4a84619533d8abe156470551f18c6e333c670855f246a337a3bfc5f10c7647c43aa46698cd21dfc324533ba3c61caa954c5f125521caa99cd2230a814cde075933580b202aa999c08500d207fc981826f0d4e4cc63b786b0a65f15c45d5532d809e4cae1fb807ca5bf4b7c354532983d60df2993c06926054c0631c930117954c966ae8c15260603849164985930a16d405d5323834e0614990c0c101364c7e33f876d0ced4c76044804f01552b1e31c85b5158d4c6e037807d2633013c02881a08ddb00ec98a8077047619ac00a864f0dda0f2a98bc44b089e380298ac6a50d56193c32f866b0de64b52989c65726231a0c060530f818219fc341864f0cae19ac37892d5a5aa01da986c75d0de14c2e0e4929ca6131aac38f86f2a60f345c9468dc4a60707fc11d52f983924b3e037813ca543022431b92a0a50b4a1497c8c0101be4b3c67c52ff833207ba97cc00b0f564be494280d71b22013c6a68d6d011218f430285fd0bea09642b88dad1a521534148855925fe02ba980c26915914bfe21f84371b32368429e8597177d4b8e31c92e2a5f7125c6ce52858f564bdc0058d4d055601a494281a5038a335404192faa50b4be40058d4d0f564c0c6b692ff250a4c0297fc1ff055601a497f92f319aa4bdc15580690d52195c34180c103664b246d45303810a35b2980d2f7055601a497dc0c10d06195c3548d6d03fe4bfa967c63925f60d62942c089250a4b3c97ed29719f14be63d592f70016353415580690c7218dc61d80811ada0d6497e930125f203041b080cd250a33e49818ca9259e06dc9528da9260b07ac2835285834e06a466a928519514c0e31b92f319aa06cc2858da8a60307fc15580690d06195c35492ff847615646d652fd8c720d6461d80db19f24bee1b78d90a5f302040d281bf0182036c67c52f78c6e112c2278da1246a367297ac597070a136420d52f381164a12964c6370a15002e31c82b50016261e0d283608177261c2df898a80171eac964800b056a18e405d92f1837e0d8205dc63925c60ad431c824b04a60d641b08363039a072405d92f1258630b4614814517c54bc667c8c01028a32a2961c08504f2037400440bb8c6e02ec2258451089e4b0c977d2351c0d4b2615a87ab0c724b241b052ed8c6e11449028d84a5d703e407f92ab19a54ba666f923519c14b6e96d80c0a5cf0264163867925cb1dbc35e52dd811a0352005c00b049618e496e81bf25c70df41ac4b07961616fc58352e18c7a179296fc75d0d054b7615a929ca5b71a1c16592d98cbe1b0a96bd2d719ce06dc64b52d7835e06cc66152d5800e0f2a004c2a10c6e0b1c94186bb0012019c035864f194a32e4357923504de4b4e2cb8cbca5a3020c0428cd280170ad431c800b06c14b3e66a81af19514b3666981af19494b169628d2ca59702240cc9278a58b09dc6b8400b839206fc0058c9f19de0514696825317e902d604481810306)) (q (ReplayFast.packedGroup 6 0x25429bac63d127a0a441258cd6a6e718f404482930f654dc606b80d4a6df33b43218ce6a6db01a49438cd2a6d74c2c54d498b8c62099c942823719a918c6133898b250a099c318898ba6d6262c9b7930b869a28da4c5d36d057a2f6c6f191fd0c0a17d412a863d0a9a262c12785fd12a22bfc16f82d1161615ec9858b0493170b6c19482e7131626042c3898ca6db4db49b7c2db12794db651b936b069a36ca985c5cd0ae118c666b92af19964d3c12d930b0c61099e133936b8c7228929b4c1eb06f14d9e13986b326cb1d7435492868c6318c464b51f985e20c2e30c830a8d9f13e4324426784ce47e4367534d9b66092c1278d3104ee36528fcd2851aea4bcc6588db3269a09dc13d8d951886096c8fc8c08a6c706ec9ae5361a516375a9aec1451a054d566eb844b1bd14d366d98d3104b209546048d95269a310c13c8d74a69b4bcc65891f9a6ae4d7238ac1c506c11b3e133863919b24d3c1b08cd3039206fc64b8ccb19ae4d8c318c14517d9099e13387150d9e1e043628631069a35c42fa86050c7a28dc9a686190616084c9b2463184ce0d243184715a6aa0d24133833d0c630bc4669834d0c624d3451b4631811617d431b86090c7228dc4d18377063a06ec083817e84cf09d41338631069a1c5466b9363049609545f68ccf19d6335403280e1250e09e43558c2b0e3e022402c867301d602bc21f8cdd0ed70fac02080768e2b333466b85f50c0a18f42a68a37150208549a6463181160cbc1a486370c720d3438a82130c62095451b934d06520de430c8a8f03760c2c0bd86cd03d61ba453c876b23f118c604585f50c6e17f431c8a3706ee06ec318817b151e07ac3098a790ee3130c315c62b0c751c5604585f50c6e182431c93610636268c5378a370c320ddc0dd817b03d629e427b863b0ee21e0438a84df08ea298a9b0c60926c248cc51b53618bea181431e89a3146e0ca4547936126cb08542a68a80a6c3186418586cd0dd21dac8f0535586720cec178935526c24a145f68cd726c7096c12c8cd504ee33329b0c27519b230249798cb126c2310c072931d26ae065463e813f1a054d8613d82791a62095c6ca53558c6e18e49aa8cd901164bcc658935ba6b6340c0dd935f82fe041c9aec14118f94d6e9799359828a32c2979c1c325e54d5e04586370c72041c0cb817ca6ab18e49a7928526aa0d740e481bf192e0514665535599ae4d3619189a2a50b4d3c31c81c5269a4a141ae534f85720ac40045285838a18e494282d506c14a160e2928505724a729a6c1c50c720af400482b906c14b2e07392caa64b334c2cb8ce0a41348245f64237846e4c929a4c6050bfa4d062ba85d0a67b0a6c14e8d48a64b0af400482b90c724a44978837c846f0af411b800905724ac4985929d034a07140e685d10b9a4b442e9932504a615ac3299341194a2fac64d8cc30536019499e9280a683194c033934119ea345c685829b089a4a029a0c067267e0a6c940933d028a306a99fc14517f94cf6226844918224b3470053258c6e18142fe8ca31a9233cc6b0857500ce0a6c0719235250211246ae464f889a112432752eb820e4aaa93cc0c7019649e2630d2eb18c230940c18c2a98c306240c28c60a5d7319466581871859261e0718c2c846f4c94036898725c60ae495882370c0a17f494e92eb018e037407185d1185a4cb6996857498d331a409f8c9ea64b261c97182b92562194c975c2b9053a08dc03486050bfa4a740e685d10b9a174c0e2857525a20f1c9759281258611246c2530180de072409b52eb85720a7403485d10b9a15542e9922d2605261e97182b90c72261a971c2bd00114a36178928ca5af1db43574985930a4d3461b52cd8c6e48d4963c14519714b0e31b8d7f246a35f2938c63708464a2c214803b013508fe0ff855f047d35963ae86a89a4b32949668c709883038406e8be2930b09f413c8d248ddb1d74337465f8c6e305491a8c108caf165c6ae464f9aba48d46ad40bb8c6e02ea004c63900120d6205dc4970a163582004c0bb0016193c6ae87ab250a4be432f8d49010a18dc91a8d5b089e17f430285792682328c32b863d0c720d8c1b78cf3035200242f28d6504d217542ab8ac88cbf18dc91a8d5b089e328c31c92e306b206fc1b193491a924b0c99f40bba5f21eac94282a10c7218dc03480bb24e64b8c1ac9271268e03343769235084e0084019837f071a4aac4c28cb9196a3294227855f26061aac32f86f307960f641ef807d17d5261631b923506c635c46dc8cd7089e06bc96192a118811bb605d864f1b7902ee03486570c9e4be43d592850542002c31e86050bfa02ec12c85e50ae21bb470c85d50ab235fc98093248ddb096431b9235267a1bb44c292a125714a36185924b0671350e3c086ce8ddb18dc91a933d251a0a8437685d5158e09a46c446ed80d24c042e08bfd1afa32946c4814502820f9467a8c710dda06fc958836f186e032497f40bb8cae193c942800b0f5618f430285fd0bca15c405d8d430baa15641488d252602261205dc6050bea18f42a6825f25ae4b1c14880bb0baa16cc6c48277130902ee04680bb04ee09f46be8c371b12157c072804f178202bc29e84391af14b1e31e9345258e0a444c252d780da18dc91a8e19258e17542ac80bb17824ae429e80e5009e37c41f9807ca58f09dc6bf52c181ea) (q (ReplayFast.packedGroup 6 0x36a41b993d514294f960a293350d2a1dd49b6806501c24f9c6608083055218dc31c8d85066628749f28a24a7cf019415480e1047a344c9f38643275508f606985d10b9a15542e993eb04794db61548d1301a64f849b686a50eda1aec3218ced0b9a174c9f88cd501c20b329f8c0d326a14f9e31b863927bf13f450e47759a261dd466c81451a06034c9f493e727bd4fbe2cb8d74a7db0a7406985d10b9a15542e9823b27d748ac166477581a6051434a9335268e4a443ba82a319e91dd6069806519fa0db467c80e10eea347c2e885cd0aaa174c16686bf0eba1aa49818cf48eeb16c40044695828a344c069869527d21dd466c934719954fa60e081cd1a051dd606981450d2a4f7c1b1929127ce340a3abc7750eae17c29f3c6370292125c6ed8dd5246a375c26c84f90a3a29a29efcddf268e345a34ac363266a0514689930b27be4f846608694a7cb0694069863727ca08f4355871f0d0e030420885c11c2a38bc91a9348a7cb034c9f24695869204d468981cf05520694069806527aa1a5438f86ab047a4f962aa85bf0ba238ba34ac0ff01061a540af81490302388c28e81f2a7ab0ccc6c24cc1826a01d40e093d519814f8e13a826ca7ab18dc9ea53e199ce070466553df89fa4eea99ac1451a26034c31b8ccf19e64d1c0e08d531ac24cd49dd84d91aba48d424b8d5aa66b4cd46a453dd8c6e28ba99ac14519e607046b080d3268e354c6898ccf0c6e18e4199933509fa2a5a99ac0d3028a33cc9a38d53054a4f746b485cd0ba607046b0864f03c24cd46a683731aa14cd66898ccf0106069406380cb00ca038496d827504f209dc61993351a414f760a28cf30382358406993470c86354a90fc05d243d4f6e1998350a7b31bb435f53d783fe35d29eac5170a054f4e21f80aca7a317446d852d5854a0a6c6ca4c65985a4d5c6324d13a5aa06ec0e38d1327814f3e06984470896381c71793cd8ad617429e5ce2f276b165c70a4d13a5aa344c0dd93b5028a33ca327c6370c9d4f261568d8ca78f0d9416653c5892e4b0a9c2c6371bae48d49c253b5a76a4b540dd8637028a343c91a84971a154ed696a815502f606ec9da8597028a33d29decd47049637329dad2d50376034c9da85d1092e15ac0a28d0aa76b051468f52d59a2605540bd81bb038e071497981a500ca328c64d8cb11986037c9d98ca5010a0a94060867f0d061db43ae866b0de24ed465e859725aa33229dac0d3019e032c0328637246a109c65c803506fe0e341238cb50aaa4e461ef83caa5ab034c03285d10ad6155465c8cc707ca4b52689c1bb038e071497981a500ca344c64d8cb11986037c15493b3276a0304341875d0d524d8e9438ca49a2706ec03a93bd1a26037c3298cf89a2706ec0e392f3034a032c03286370c724d8c1548d13028a319468b9357020e30b40be808103024f0c355871f27214f0e9438cf4a77b06ec0e393bd2783051468b53bf88a249da9dec4fd27794b7e96f823ca77b4d8c0dd80d30c6e4eec3218a2f028a0b9c2e68d1ea6c707149b153bb8c6e18e41a68a1ca773343c91a8d0aa6ff4bcc0dd8c9b038a32c41b281c719864ecc0d280d3018219fc3b686bb059a174c9bf53b7a6a233229dac08519494ece31b8449089a32f491a8cb8a76318e49d7c2b10e294eb6343826d0d6b1c7c35a53ab99da0ccc6c653a9884e36829d2c1b101064e929d3c10526014e961a8815f0db61c7c34a531fa63e03029d1c6810181196e19980c10cb6057a9c7cd6d066636528fdc3b123f5344e0a0938e9983344c66053a18666057a9cfc6ed0cf54e76199826ca73711e49ccc4f509bd4e5e042826c8c53184c3145395a4ce041c0d15393869a0d9a9c8c6870cfa0304224844d24e2343a368c7750da14e3e0a58c9aa71b0224074828726694e2e3b186e0a7071ad400b93818e3e19729bfd2f3038e17349bcccc30c8633223b9c63b0ec21dd43b95375803a013c0d1817c9a27344c64d815117d5344e0a4814717e133066608d13028a30629a8c5e10b99199e333870ca51b186494652b98f061c5e3ba87168ec71d943b1498b8d0e0302383ccd925e632c2357d2af257118c63ba870684cf0bc4186417b84ce18c44c5937525e64de46ca8cb100ce1abc68181a902f6034c0e38ddf26a235d29b9d37f1bd14d46071808505364d446f485cd0ba2174c2aa9281266611346a9856b1ba94d46228938082f74bcc9bc8cb10d5e340c0d4806726e618dc31c817f02f60094019810703464d449c15389884e375a9c0c29b010a038c9c053879bbe4e1624b8dd4a70703ac06a53519b2a35d414d808501c64dcc31b84271bae4e0c15b8d53266607fc2aa826f0b921ac42e99350a70736546ba829b010a038c6f4844b27034a049bfc5d51bc51abe9b993791b2a18dc31c81bb02fe05ec94b81070302310c63e808101ba010c04c86770eda1abc62180811b2a35d414d826f03fe07f46a98d3126fb092c6d9537b9b2a18dc31c836306f206ec0bf817b252e041c0c08c4318fa020406e8043013219e43b786bd058e0a6c6ba53798c7a4c2c49e936b06f206ec94b8292a6170d8c31c930aa6eb262c31c8cd926ea0d8c985d30b14494dd6133898b19b224f43188cd5053e18f49b5837519a64b449ba8291199e09640ff8bed04de0384914c6af24520b1a9b5c63926d54dde31c8947069a) (ReplayFast.packedGroup 6 0x136420d838702ca0e2419a877e8b7b35d468992d10196019431b803f03fa005c137837f0b2e4e22165c64f01a60b2c2e6800b115a16f41b293728b7b0b2c32780d30b9a002c0e88379115a2c2c8f88d1325a2069403286370c7a18e499f85bd19da36349d5927f152e2a6c149928308224a8470e45bd9a264b440d280650b794cfe68992d1034a01946f485bd8b7a4a0a585c0d30b9a4dcc160936b01a6173432785b51b1a09dc9de48ad83a2193c06982cb0b9a002c1bc8639115a4cfc54e8b0b04d236346ba866f8c8619ba9a6c1cb0d294cfe1b2934d1ae922b632780d30596173400591f103a20de468981a500ca18f49b08365267e33640478185033e0a4c4565361a5a218e496d8a9d161617049d58de8a67f0d946f4933f0896113c9b0533f9a264b440d2806525010b2e31e82cb0bc94c5e98b8e0f088e387236bcddf039632c2165c6d705964cfc13b937ca7cb19fc060537d8c9e4df40e58d3f049637129dcd2a11bad4df60a28c9f049632b299fc6d70cdf01d46c281cb267e3292165c63d0c9e034c2e8856b0dae174c68992d1034a01949be829325420b2c6c28d7d1afe073422391f125010b2e31e864f26fa0a4c95080d30ba215ac36b85d31a264b440d28065053619bc0e6929105960d9466f8ce1088e4b6a337c64f01a617442b58d1325a206940328e071c2a111c94042cb853618f4327937d05264a8406985d10ad61b5c2e981d11a264b440d280650c6e18e41bc929106ca0ccc96d82cb152e2a6c35f86bd08221d743b78e191c0219bc35883e504da001403b537d8dae074411b837925220d9449652919bbe072c9ac527f86ca0ccc4a046d783a2193c68980d3019618dc31e86d708a2112422692e924ee4b0c2e8856b1c02382c21192a1083e4a2c22a819f052637b40c2827907d6227a36bc5d31a26193c96881a500ca1b5c8f880c10eea19fc3b686bb278e4df28f8d2d5053e35d23bac0c1250219fc3b686bb278e35d413b8d308daf344c96881a500ca4a441b186d7053649fc06046d783921a560a28ca48c9f344c0d280d300ca1b5c3ba81c9037a47c42e685d327ca1a546678cf31aa63584327808301be030433f876d0d764ee49e38d4ca773034c9a891f08d2b47c43ba81bd0dae019434a93b91a2e037c9f88da906ca4fb40ff8d84a7734f9406991f10ba215543ba81bd1a26069403293b91996037c97493f9a5a2334c0ff8cc0a5d318dc224844d25d14ee69f280d323e217442aa85cd0eea06f40d280650c6e020c9fc93fb27fa3304224844d27714ff607085e119f14fee0ff8cf4a7f3020c34a93e501a647c42e885550b9a069403286370c0a17f406f8575078e48d49fc81ff2586112496fd2df01814fe62e98cc104761124352876d0bc21aec9e38da0a7af03041b2927fa4fe0b3234ad3e501a647c42e885550eea06f40e486d70d2a069403287071a064f5c6ef808301be33049fbc637089211346eb93e7a46a37529f2c77503924f9415482a31ae94f963ba81c91aa60a946a451f18eea07248f89347a68e0aac1568d52a68f35a41548de8a3e34d1c3ba81bd03921b5c8f88d691a3e37a47178d8d1a2633b404181a500ca49dc06086810ede1ac434780c7019618dc19981ff04da09d493d815f02c6000c26c8e1d084610a499192a118b547c69a3877503921b5c689863723e235846ef8ce71b0a0ccc9f2844b089e4bbe9778e14a7cb36140ff8d1319ce020c0d280cb00ca18dc06086810d061dbc3ae86b10de209cc2cb8e15246a109c703837f071a157c9c8d3911bed49c626c8da0a3e311449a38d13034a032c032863724e205ec9688cd3264a03042cb9235084e1a0c8f88cdf06fe0e343ae8cdd0de24e42938d2710eea07249d953b78ae20f529d9c6431ae949c62289347034a019404180c10d061d7435486f10d021dbc37b867f0eda19dc3ba81bd0392032c31b93b3246a108c213842906fe0e3495093b727ce4f94625818524e14f9e0418d57186601040c2809aa7cb019411f53b780ca33cc6858d070abe4e429d9c08308a218dc31c864317b6375c26c936d8b2e2afc20d833525994a4e31b86392526340a9b1c597157d4d1e3ba81bd03921b5c68986370c72037c06c8ccb1a06345c68f8c2d254233d4949cd0f0666165c26c8abe8eeb1a543ba8ca499834a4c11d47758d2a1b5c66193b319461dd46898c970106069406980650546330466485d10b9a155411d86ab0e3e1a1c060933581c217846544cc18d2a328c15186d719864ecc6898c9701062f540d280d300ca18dc31c8cc1197a13642cb8abf0c860cd465893471936037c06086810ede1bdc20d92cd870e0e243bf4cc18eea344c64b8083034a032c0328637246a109c65c803300420dfc1c6855f196a01041ef83cb0dde1bc43b7875d0ca21a0c00b80c101fa037c06c8c5f193630a40cc812a8daf1a540e58ca3039a32c40e08c9b01a61b5c1b2930b277632a49db87751a26325c04182a901be06940328cc10d561c7c34380c10822113c9668cbc99830aa411d8559198d1dd60ff8ca48daf019434a81cb039a32c46898c9719460aa40d293630d521d7436b83510666329234ac145266a1a543ba936d27ca33041a481351a26073c9f993e6a7eb190c6c653f38c6e13e427e93dd03ca29a29f5c6370896113c9dc53e78692344c31c81cf1b8a)))) (q (q (ReplayFast.packedGroup 6 0x30a464f927903f307f49f140b5a54e19bc95392ef2712344c96892ed034a019498580c10d021dbc358833303f209b413a80b483f34a9c689864f25a24bb40d280652616030433f876d0cd60b2c002820507ca01da05ac1f9254e4bbc9c483330c9e0b2c05a83e5040b093c6e440b59a26193c96892ed034a0194953930b01821a043b7868f0cfe1db433582cb018e092403b8003007600fc0af8cef016a30c20fcd2a725de4e241998d1325a24bb40d2806526160304340876f0dee1ac434780c7019606f40e081f9278a37dc6618e2f1c2a0e0c07f859702be09c420b818104ea10a404b80b118a507e60e081bd254e4bbc9c483331a264b4497681a500ca4c2c06086810ede1a3c32881f90072017c030805b040a190c70e8cc91a8e0e1407f81fd002d08166618c8d18a603fc0c3815e83f3070495392ef27120ccc68992d125da0694032930b01821a043b786f70d621a3c10281f904e64f2c9c2838526e508160e092a725de4e2419982051a264b4497681a500ca4c2c06086810ede1a3c06780cb006e03e40b2937d254e4bbc9c48333034a344c96892ed00ca4c2c06086810ede1a3c0678205019600dc07c815f03024e1c37b86b1255a385462983852791081695392ef2712344c96892ed034a019498580c10d021dbc37b86b10d1e0f1c302860700420dfc1ce930f06664e14956841f037a07046618bdd1c2a03fc2cb820502c9107e1998d1325a2069403280c10d021dbc35886370c722f540e58bdd083e38525eac3331a264b440d2806501821a043b786b10c6e18e49e88cbd17aa107a9e8c3331a264b440d2806501821a043b786f70d621a3c07f815f03024e1c0a28c2d1a1e4f262cb8271012e105a9c2d385037a4f1632193a9892e33229c8c49719794e26689932582f64c946765385869206949c28181270e4e240c292931a3d4e266278c5b09b2106e2cb841aa70f031c06593d2a70b0ccc0b1937d89b24dce3218e1ca61f4a9c337cd8d261e19ba9b0c6431b094cfe198877e8cdf19bc67a530f837a07045e5cbcb19494c2e15293c8a5df4bb49538d1325a2069406580650c6e108c2138433254210a49778d8d1af20ab497d80c0a5df008401992ed1a264b440d28065054a030497792fb19ba311c01d930b264606f4683530b892e32d297dc67f0eda19ac03292f6a5df344c96892ed034a019415280c10cfe1db433592ef038237dc97bc04107be01da977cd1325a24bb40d28065054a030433f876d0cee067c9778d07185a010404d812b18c14bbe15292ed1a264b4403292f70396339c6fb92ef18a54bde15292ed1a264b440328145196a30a464b92ef80824c8a976d2a7089e1134956ce2f0382072c9568d1ea54f4fc41655277884e35fa5ecc4971961250e9f48ddf037e345a46ad2a31b890e1e9518cac8597193c06982cb070e36540e481cd001632a46d493cd25f50e1e32782cb1ada344c66a80d3019618dc31c8333070e4bdc6d885cd279a36b46ce83e5089a111c6d48da10382108c9508cf908aa067c61d818511a90e1e32782cb1ada0a946898cd506662f6496881a501a6019431b863901821a043b786b1070e367491a8da1279a36c420fc597157e081613984db04070814101877e87130a941998013002a05942098272870f344c96882cb1ada0a940d2806501821a0c3ae86f1019618dc6d683e5070e0f2c1bf838527510e1e06985550aae4f42165cd130c9e4b440d280d305960e1c2e885cd0aaa15ac2e98389053e4a9c0de81c1083e250c24a8e2d092e331a24ac3e50929250e68992d1053e069403280c10d021dbc3478cdf1c0e35f465c833301fe059494084d904f24a2c700441f8c7a344c06586370c7249dc66f8e071afa382c22483331c02108c94592a1083e115413c82931bda0fac4a152778c7a344c06586370c72113422393e11b0a38b470a833307ca108c950845518a60a4c93b52a787120a7c06983870b9a18f432785d10ad615541658d1325a2069406586370c72332c67a8d1b1a160ccc1f28495088e343c21192a108aa0a4c616927784f2250a24ac065261d0e261c3864f01a617442b582cb27d20e246818d0b1a2e072424b8c9a87130b2c9f483870c9e034c2e8856b037a06fc9c38cb0870f0b2c689864f25a20694032800b23e20e1c1c4864f001647c41658d1325a20694032863924ee2c2c06084950d06332c67a83790eba0ccc54d86f10b2e4bb2585c44b161512560e082cb0c9e002c8f8838924ee344c96881a500ca030433f876d0d76190c6c28dc50496125469f52779a26193c96881a500ca347c6c681c11c5e49dc060867f0eda1aec9de849584ee0b1a1c4c64f001647c41658d1325a206940328637071212546768d1f275606f40e08cc91c5e03fc93b80c10d021dbc34792a702c912560328d130c9e0b2c00591f107124b440d2930b092a165c58580c10d061d7437892ed9616032c03286370c8616fc97681c11a1e48d42138d0b06fe0e341e583df1a0d4bb606580650c6e385491a84271c0e0dfc1c69390961718dc9f584511615125696881a519ea334c5eb92ed037a07040608ca51b0a1a043b7868f278a03fc26c859502ca0cc424a877e9617113c0e092ee915b48d470a4389a5a206941c3d3e91a0633645ed8de91aea377c0de93f71962030407f86810ede1a3c37b93850b2e) (q (ReplayFast.packedGroup 6 0x1364204d2a11afd101e05f81c1037a02d407080d30b9a4cd42f084971b510b2e2f08c3b1b524a8493842058bc235b205fc0b501c2037c67c80bf254633f205fc0b501be036461692a11a1e33d405f8d1f0b2e18dc31c8d03040a0ccc1c18abf1a0e102c21f8aac840b02d406f80d9185a4a84687864f19ea02fc68f859701c233e405b8d1325a2340c94983331a2e072c64d80ff03f2092467741f980ca00fc0fe938304e502fe05a80df01a64ff42e640b58c9e344c0698637016a02fc66f9235279a4e2205fc0b50596344c32792d1034a034c03280bf03f206f40df81c1040a250c06086810ede1a3c35886f7080e4f3431b8407246a34dc138929101fe0594199833517b6375c966841a84e333241388de8880f32e46be8dd504e303fc199816483f302fc05a8d130c9e4b440d280d300ca18dc31c8cad039a072c102927903f2101c91a827108121a3c3b7868101821a549aa8333157e05142e08d1e881305840b180ff066632c20fcd279195a072c0e680bf016a344c32792d1034a019431b863924f607e46e492350d2a4d5407f8333157e05942e086911a3e16f43ae81850812195462d8aab25664ef26e4cd0b262e061494541f9a4f649e4069864f016a32b40e68205039602fc1658d1325a2069406380650c6e0304340876f0d1e1ac437b8dc903f248d494880ff02ca0ccc9ae5291996232f41c4841a83f3375419981f8a4f709c4656527981a6193c65693cd080d32b63278cad254e034c05a82050f560a9c16592a31ae132b6953864f059602d44a180bf1a264b440d28065018249e495181c919fa051465652798d021dbc37b86b10d1e4b440d2863724f2058c0b080131a6e0ccc6ea8de9246a106c6eb5279834a031c0658637030234dc6e492791baa340c91a8183030a375c63e8c430b2e015c20c8429015949e631b8639066607e455f923524eb190c9da4dc99a3e37a493d833304ea0594008826c9a6f35d4344d3f51b09056634480c0817f02d41658d130c9e4b440d280d300ca18dc05f81bf03820e1c102815712860304340876f0d624a9c0ac92350c0e080c585c6431c29080e199859709b2136c1398bdd04051b5e66184d91979181e71784d90b7905661278db8817f02d432780d30c6e181c0e681cb040a02fc2039235279a1a540a281588d2b33242258cbc880f072c6e44205840a0a941538dd5279a37a2102cd751afa4f3498540bf817e181c0e581cd016a344c32792d1034a034c032863701821a043b7868f0d62081491a93cd04e2101c0af801101fe09cc9698cc8880f181c13881cd09e60ccc9488d0284e34d3467a4205997235f46ea80ff274102fe30381cb040a1b5c05f81599616347a05fc0b50d2a0b2c68992d1018e01940c280bf08964a2c93a40bf830a02fc0ac815b0c7216f493d8c5b0822101c13a8287155a09c46a392b30d661d7432a4695a586112c6c642058c0e072c0e686d7040a105e98592f4840b181c0e586d702b6060405a82cb1a264b440d280c70196019431b80c10d021dbc34786b10dee1a540fc9235040a347c9f48d0f0712165c20b82710852025c13a80b1185908160ad818103960b2c68992d1030606140a28c5f18524e3410241f98302342c0c181851906312c9c6927903f234da34ac69519e91b5e05a864f01a64f3436b46078c0e4ab49e08cc2a55b181c31b84d91b9248d46879275828a32f26e4c0b50daf4b1c68546078c9e0b2c05a894302ae344c96881a500ca18dc0e4838706660a9406086d70d021dbc34786b1254e057c00882730c0e381c71792352769181e05a86069287034c31b9351277e381c9e788ac8daf060405a815703920e1c15283331a264b440d280650c6e0304340876f0d624a9c36b8e071c5e345c91a8183030a38546468c530b2e49e413a82708daf0e1c303c4d90c8616f631b9274870f18dc6ea8ddf246a13646eb4157a58613646c240b59a264b440d28065254e4bb405a8ced19a6181c15380c0816b02d495386370c720e1c0ab8943157e1b5c0e68d751bd216f465ac5971bad1b5e31b838702ae18e44a18abf0dae4a9c1e38d130c0a17f40e787ab0b7e15bc55e49438dae02d44a181cd26b24fa24a1c3870dae4bb49538d1325a20694032894325de03024a1ccb5070f1b5c05a81d11285055e0ab86d7016a4bb49538d1325a206940328dc9070e030497d92ac870f1b5c05a82cb1a264b440d286810ede1a3c0b080ff070e32c26e4c6d7016a4bb49538d1325a206940328dc901824bbc97dc1cd25eb35d41538de8a5df344c956c1cf255a1eaa6e4c0b5196a13cc0e6929127d132d636b82cb1a26073c9518cfd028a1b5c06586371986136465e842725f60e3465a46d7816a4bb49538d1325a20694032813503921b5c6ba8de9054e0304340876f0dee16f497a8dd68b7b344c96892ed034a019405a92a71bd235d415380c1019618dc21392fb071a37420abc0b502ae16f40e881bd128706fc5ec89428b7b16f40e68dc8a55b0a9c5e54dc98b7a072416592a3195a125c6e245bd830202d497692a70596344c96881a500ca35d46f48d03054e060c0c280c118fa310c340938d24f21dbc69882750ca21ac42de4bd5a5a22f540b280ff26f12f561998bca8cdf030433f876d0cd601da303d2a71a26032c31b9389084e4bec1c68cdc883f10a42114205994a) (ReplayFast.packedGroup 6 0x35843218d689bef381c3218e0e8d870ae43614ded8c6e37b26f8c6050bfa0a649a04deda40a340a6f4c639034e0d846814dc98c6e48126cec6371af302342134ac9a4e60352563c639158e2b226adc59714491bc603886f09aaf18dc9028cf89a6f18dc9028cf4928718142fe89429a270adc9e64d0b869218dc31c8d9d240a342c1bc8cb586ca2a6a0fcc06503f1250e159934091bf023431b8427071a02d42838423080a0d240aa92c31af2113c1ef8d8d2542193c9028453186e067c1598cf506f206146b6836511bd002e05b800a91ab35f4101c4471afd02fe14f82a91a9902de31b80b50a15002e31b80bf09fa02dc91a8e070406235440f8ddf0016069c983400b9c5e002c153844f010601940ff855f1981207e46a80830362207a46ac0d91285207e71782a70c6e48d4703844f011a0194060867f0eda19dc40f8da925420814629481f8c6e48d47178e07089e0a9c03280c10d061d74354881f016a0abc658481f9c5e0a9c7038065047e3582101c4fd1b0902de05f84fd1c5e020c05a86391c2a080c06b80df01c2036468b8da918a64abc0448ddf1b0a165c199881f016e1bc615780d4816f361405b8e2f1ac207fc13986b30eba1aa437885591c591bc605b80652605080e27e8e1504061bc46ef400b9ac2235400546f1817e13f400480b50c720ac4378835c840702fc27e8e2f0896020c03281b1055a0304340876f0d62080c6c2441f8b2a1dfa102c279083e0812658c08d0c6e03dc303c607084d32b62ad8e3497971eac6f4438780ca383c97b8dfe840b00ec04e40bf810602d40328637017e08141c3808d246a109c7038d85071a37dc02083df2542314c06c864f05320acc15b8da91ac209e40ff826d00ee2ae637686b28c9f023431b84270052193c2e64387840a02fc04180651c2a0e1c14c82b3056e0ae46d48d611bbe361407081ff03622ae47038bcb08224d9a5e5c0650182330433f85550eda0f443358df70ed638b255cc4471982156c7164387840a385405f8083016a18e42e685e11b5238b46c28387053603842e8855500ca2aac70393cd1ac207fc9818cc10d5210443ae86b304e52aae070844709290e1e0d88386954f0b3491592868de30db46e246c3816a4a72102c205056e0acc14c80cd09b206cc05f80830c6e2ae491a8423254210cc213837f0d862c2c378845908aa2aac5538ded07d6382a553c3e507be37ea378c0650b9215543788aa71ab51bc6032844d26261bc2585c0e101b230ea378c0650de21aa41e583df2606355a361c4d90366020c032840b258635e406c803b089a1b0a55cc2b705660a640328d7f1b42357407081ff154e171c70c8aad1c020f446f8804107d601dc335876d0d4a08e2556c0e1089a156c24a4aa783fe17242aa84ff19811b0e1ef866e840b13640d98083016a019431c82050b9a17442e985e10aaa2a9c6eb8d7f1b420d74070829b06c60b3435f86c30eba1c7c3548687260603046ae844d279a3802553c637154d2aae31c84f71545081626c80bf016a18dc2e685d10aaa08143d38aa7811a109c014864e8f4f02d42e685e1154e1e9c06a807100e64d223d3cda10c7a18e43d3420589b206cc04192c3081608146c4844d01b20a7c24a47a78112313c14982790f4d2a9e6d08d7f069218f431c80f501d6343c1bc8695989e0a4c32ac27924fd193e31b808d02ae108a05fc0bf0c9e0ae49ea8dde8c9f02d431c93d5070f0d846ef40bf82b605740418065017e0e1c14c82b305721a546ba93f71b2a036401d8279263e02621c3c0b50c6e17341c3808d0846109c22e8607805203521c3c0bf09b202d431c83611bad02fe26c8637066602fc011802924ed055e22e80d4817f0ccc05f815683f3155466040bf866613640ad815d010602d40328637089a02fc07a8d7f0816023421180d900760354214809b05324c7a05fc44d09b2020c03286371afe33d4205808d0846037c01d842926460a6414f82050b9902d60698d13016a038406c80bf19aa30ac9509351271102fe05a80d901c2193c06986370c7202fc0df81c103f24a2c1c384070c0e19546ef8e151c5e0ccc9b146558c0e0e1c05a80d903f24a2c05f81bf0c6e18e432a8abf154e190c65a4aa7870e18e431b865501a6193c05a80e103f2101c05f81bd1992124427c8e290a3a2ae232ac607017e06fc0de8333196219542488dda8cab02fc0df80d30c9e02d407081f9080e181c1998de901b24a2c6eb8597188637541c380c70c6e0fd428e8b2b08d210fc6e883eb1bc5181e069864f016a03840fc8407017e07040df8d36880f17349e685e11b390e1e0fc80bf0382034c05a80e101b2101c30381bf070e4a2c58581f9017e070406980b501c20364203860702ae06fc1c38333037a195426c85971c0e2a9c0a48e22954f02d40e080d918a6031c31c83f50a3a2a9c234843f1bee0fac7164407859617320fcc0bf038206fc0de80b501b218dc31c840703f22f2c5568333157e2f642cb86430dae2aac6614bd9a75238ba556cbd91bbd07e620380bf038206f40df80b501b2038432a869515561b5c26c81f91b512aae24b8943a542314a36bcb0b1c3907e632780b501b202fc0e0840b037e1a5419981bd0caa03fc20380b71a264b441c284d91c5e165c0fc82491a7d1a566ef8c4309b24ee232ac6d7254230a2205cd85186e))) (q (ReplayFast.packedGroup 6 0x2de31c8637001649e405b427184f22512102d3bb27b9080e1b293dc816f004c6ba82032586112405b8d848407113410188df1b09004e080801300121b0c009c4070202002c04180b500ca18dc1c491f101821a043b7868f0d621bdc1ad8271040a0e1c5e58dd5246a375c169859708361064009801508520584137818104ea09e462180eb01610e1e8f88389010618dc31c8333103a05940b1801101fa0604136827504f209dc1c3864317bd0816138835b0712020c0328407020247c406086810ede1bdc33f876d0cee002c31b864f179616f46eb808d25420814621464f84e20d6c1c4808300ca101c08091f101821a043b786f70d621a3c00580b50c6e18e4199881d02ca058c00880fd030209b413a827904ee0e1c321881e870f324c62d8d4700ba37c2138c35b001602d431b8d8d1aea22b41388d7506b60e240418065080e04048f880c10d021dbc34780710016055405a863727764f741bc9205027a2f521adc38901060194203810104e247c406086810ede1ac434782b706b60e1c2e88d130aaa375424a8de2870f0adc038800b010602d431b8639066620740b2801104da09e432785d101aa1e9c2aa80eb18ae344c5558c4a86b70adc2e88d130aaa35f424a8d8884e30e24203800b0106019431b876b268e030433f86810d061db43b7875d0d761a3c35886f70d520e1c1ad82711baa354c5e592351bae4c0c20d855507060f446e8427180164d1c1c480830c6e18e41998abf02ca00441368279251609c432b8d6884e30e24041800b0666059407c86390c6e206c05a8065260649cc138435b870e0e2404180650ed64d1c060867f0eda19ac6588dd500e60d6c1e88dd1008248aa939c6370c7216fc2dd9277157d48ae03b83d907a932c61c3876b0016363405b922a870f0e2404180650ed64d1c06086830eba1aa4340876f0d621a3c33f876d0cd6101c1e38cb1070e0ccc6a9823f17950e1e2fe86050af2002c04186370c722afc40e816502c62af400880fd030216fc1368c93070e09d413c805f18b637c607580aa996335d43b58cb11ad202dc690c6431ac132c6005876b0712020c0329347018219fc3b686bb080e49d42fe8605078e15e400586371962157c93984169963020c20380b71c5e2ab471a476b8712040404180651be232c496a80c10cfe1db43358d211baa354c0ff81f907a237443b58de29a43020c03280c10d021dbc358868f080e002c31b8639066620740b2816300220604136827504f209dc6908ded80ca03049b28682996335d41c48df1080e020c05a8065053e030433f876d0d764b0c6a48cb107b237b42e982cd278e36241b18cf507da03d495e8d829bdb020c03280c10d021dbc37b800b0b9a172406481f908d6005493e43898362069c6f683889be337c408092d5080e002c04180650c6e18e406086810ede1a3c358927b1aa60ccc40e816502c600440c0826d04ea09e413b8d2198664cdc690527b8d061d74354867f0eda1aec03293030aaa156c2e485d3059a4eec6f14df1878e37c46ba81b119620f946c444078202101c00486c3080f04046ca81b1080e35b293cc333143922b632188aca4ef0d3416652758ba64eec16652738b6a2eaa6fbcd951bd336c43218da8880f020c032810125aa0304340876f0d1e002c05a86370c724e3c40d816501f203fc2034cb18106019406086830eba1aa433f876d0cd6352403b80050471105e31b8baf0b7e2eb2203c1391951040600580b50c6e0af40808071055e105c65884071bd22f2c07b80d50b8221c26f4d3bf1bed32c615783c71962388c98b441782020abc05a8417036237a49578dc90711105e08082af016a18e41b0841702020abc03882bd001602d42038e291bee49cc93a4e29979603dc6588e2901a949ce31b863924e549d69d98d8ca457190c436441782020abc05a863906c2105a435c0c11c021a0220bc101055e002c04180b500ca388c20b80c10d021dbc37b922b10d604041578e2300e2002c05a86370c724fd4939c333103a49c607b80d4a45735d45e58cb10b7a375a714c2d31bad37de00580b517bf18dc456c50b10db18dc31c8e071b0a38bc91a833326c63852435c6810ede1bdc05a8637103f142c00580831c5e361440f8e150b7b0e1420d4389836206cc6ef435d816a0ac431c835d06da4abc67e410385464a1a080c101016a0ac494e4101801602d431b810101ee0e24711935502064f9a1c4c101016a18dc1c4855d8a16377a1c4c10101ee2f6c0058083016a019431b86390366388c9a38bcb01821a043b786f70206375491a8dd726da35d2169c63727de21c2081cbcb1aa618dc30285fd0c720f1c2af857910d621b45d58abd01aa16d45d68d7505a609a44ba4101816a18dc080850b0c6e388c9df8e2f089e112c4568df6820302dc7118dfb0362020c0328e23268e030400586370c7204041e3923502064d841999275157d040e0d8808300ca0304340876f0dee1ac4347800b0c6e18e46c685bd01ee0ccc0ff8389082a20740b1826d0852025c0c082750162316a080c00b0c6e18142fe86390af237dc080855f157a0ccc9b041018d021dbc34781b10016020c31b863917be36341998165157a040c080855d0efd388e15993509c171bbc700c76f0ded108e046842284e304e41384dff80ca030433f876d0cd601dc0028cc09bf7) (q (ReplayFast.packedGroup 6 0x2bc22a85c88007002c5fe806d0c6e48146c280f5010630dc06e80c10cfe1a043b6876f0cee1a3c00181f10a3a360c248848f194a35f409c803323fd000e06e80830302058412c8003130a026205bc4d7017e06c4041800b0c6e18e41bc80b717f235246a68cf300da03c4199836501c6205454d8a97081a104426c8a950182358433f85070eda1434229869b03be060c0c28c6d1866015c03e40b78c6e142c05b4abb801618e45f8865517c502de03484d706f202fc0d880830c7202dc5648b0b06662f5455d84d91a2e0d940718a9b08220304340876f0d1e1ac405a82771a7e09646e24abb809e0de42fa86370c0a18f431c886f152e0d9490082590aa2341c6778abb1a352f5602785f50c6e181431e86391b521364437920104b236642a88d291b5a2aee29e8aba9617023c1bc8d6d19ea102c1014ac98c7a18e4149819f15920ccc5858bd509b2345c32a8c5297ab18dc31c8a97128a0d9413c8c2c961718dc31c8cf9187636a40c284d911b12b2631b8d6d186e33d46c2818506ca136447140b7801618dc31c8bfd18022fc49048333016d2b062ba85c8957f09d498e92cb0302323455ec0fd02bd2a9e31e82930c6e18e461d8c5309b225144c2825910df0dd410244d789ae388c992455d85be11aa26bc86f09ae002c60a825b1b79135e2ae85fd1c46135c06786050d860fdc9db4943830a230a46fc6370c720ccc9ef48ad8c6e18e45128a1d081a286226bc4d710df002c34144d78bfa250c30285790c72135c70e934510dd135e4a184d70bfa18142bc86391ad2383c71a855b2756288a437ca2310db0ccc6bf44d78c72135c40fc3331ab51b0e0058bfd06661b0a40dc595267d1dae0058c230c86306a37bd31f013915760058e23264a157434186370dee1d4e70e86430a16385237bc3330c6e18e450e8a2509b2165c94f46838d063022361c00b0c72356c611455d9c4618dc6ba8d8d0a164d8226bcd8d17ae18dc30285fd0c7235f42bc855d144629b454383318662136c20f432f865e135a341c25b1b65195e00586370c72302490492788c9f0b5406a442785ae03521c4c389054a0a8c6a94389871235d220dc4d91b890e1e26c8204816b09b400881ff02ca357426c8d608017002c9a78639016a0d8400540bb85620d82005c00b01761c1c66c86370c72022c9ad40bb81760e1c0388637246a023400580b50c72207c31b808d016a18e420d8427001602d431b8c97092e142c673441b816a36740198138870f106c1c380ba884f05fc0198426870f02fc31b9235001602d40328d9d00660e349338cdd19aa337c6678cd300820f7c07080770cd61db43528387260502ee05d876b0c6e18e404580b502fe041c979865701761dac31b8639011602d40bf810725e6206c361435d8dee33220fccda11ada165c6d840bb801602d431b8639017607e403882b71a26337c04592a502fe035408388ac83f321bc05a86370a16106c436808b25e602d431b863902fe041c0fc8ca3028231b20fcc41b017621b404592f3016a1a0c31b863902fe00940838033017e1d4c1ae83d70cae07fc04281f90892193a436c0bf001602d431b8ce1199e142c0058cd3010e3354070801319ce4ba46f644d789ae1dfa05dc0b50c6e18e4436808b254a05fc012810701760adc06a88ad81ea03ac0d140bb90da4bcc437841b0d0618dc31c808b016a05fc08380bb0cad21be00580b50c6e142c0094683816a037c07092fd161502ee2238087017e02d4979806501821a0c3ae86a910de22b405d8ca2915b0194943486f8c6e18e404580b502fe041c979875290db106c005863719aa338414f808710da0adc2e8855519d62aac0d58013240a332a436c41b0016335405a86370a16002c6678087053e004c6738aad19d51e9e96a91f11ad9106e00580b50c6e18e420d8cd90e0e022c9af441b801602d431b863908361e9c0469235103f109c66f803302fd1e9e711876b0c6e18e404580b502fe041c97987a70cae206e31b8639011602d40bf810725e6002c0bd85970ea51e9e31b8639011602d40bf810725e61b0a20dc0b50c6e142c711800b016a18dc20d808d084e00cc933936e8837388c005817b08364bcc34487a70b2e4e4470a47a7a5e62f623b5c00b26490d761ae8cb88ea701d469246f78b2e3292361ccc90282324a32bccbd0282321a327ccc3028232322aecd8d0abe352220dc00b26dd0e261548d48870f156c675435d8282320a080d2b70cd5004e0da81b919864bcc673400b816a004c06b800b02022c2c044800906b70ae456441018016004c06f835c8017004c07080df02020e1c05a800b02020e2403882af1c5202d4005801307120d6c06b86370c720ccc40e86f087130d6c05a800b0026036408080d70c6e18142fe838918862f2c04492a11bae165c43780d505ae2ebc2dd932e87130d6c00580130202037c31b863906662afc1c483c7246a106c321859710da4814687441b8c6e02d400980d70c72002c1ad8333103a206c06f80e101aa0b5c16a8ac1152e176c3a984078dd21b9c1b543898c7218dc005835b0666040455f86050bfa15e455e85bf1ad232b470743879aae37da1adcd750026037c69b86890203388c00980e10c7218dc0058d6d24f23652009c10100260024361801285a7019455340b786ca2a5a009c013016a18dc05b93f70ab9) (ReplayFast.packedGroup 6 0xadc2e682cb049a0a4205ac01306f2000c31e8639016a02dc101824d052207e41c38d1f1a8e09dc93f420383620de43d392d10c7a35b46c68cf50896038c1b2824d0bca36242ea88330ee902de001801306f202d40d887a725a218f415b8d130b9a174c05b8203066608f4129824d040a0a4420584d705960b1426d8cf901ba30b226dc0e301b630ea26bc4470822342a205c06b1b710b2e0788637011202bc22c8502858b030433f876d0cee0b1467c8d2918760614022827b01310b164c29280847b18dc31e863900a2013c98c805518c2111446c88db081a235a101cd6d19ea23546be80e300d64f5a05bc2b70b9a174c0788d1303620de43d392d100e218e4564808f011203540e7820509b2102c1658d171c0e4f3c199836501c601ac54d92db081a09d454a931d08aa4c6a05ac00b0c6e18e45fe8c0117e202d4199823d06ca0adc6898a9b152e1734608840d152a307c22a843f15260f7460640138006002c05b80030016004c711800304a21b0a05bc2511811004e1288c14800718dc10192050406000c670808709ae336467380130c8633b2009ccd909b6335c6678cd519ce4ba4009800b17da03b403680bf0bea181431e825904023334675854d19ba14f405b82c501ba30ac027807d0d1e0fdc0699348858b01a4940827719a502de66a863d0ba602dc16282c30522253a26dcccf19aa339c9748cd90026002c5f680ed00d201b405f836306ea096466684ff1856013c90e807d19c60fdc2478cde8407000c67084d719b202fc66a83791996136c9928cd9199e05ec2a8841104051546043865701c606ac03493d689b7135c0018cd9199e02fc66a8ccb01c6338404381ab00d2339c97480c10cfe1db435d93c70ba602dc67685d519d502de03485c90aaa4fe2001c4d70006375c05b8dc91bbe13646d9800b181217d4302863d04b208046e885511a62365431b863d1aea0a4413b89730a7a378a100c055240102de00184d71bae340c05b93551796365407181a71aa60a740348bdb010618142fe863d0bca15c46f186850ab24c1426d8cc10b2a08043bf46859796365430285fd0c7a17942b88de30baa105a32bc6370ba61734069850a816f16c45ed926a800718dc05b9205000519561a688ac870f18e440f433189b61dfa001c0030dae0cc400184d7070e37a43218d610c0a17f431e85e50ae238b42ea8559160e0d345634387870e38ba198c0030dae135c1ba8003066234841988de90c0a17f431e85e50ae2190c71685d50ab22a2227fc27d01ba4a0a198c00b0bea18dc30285fd0c7a308c717825909b217942b8854d1c6a29b4538857b14d509b613b8944816f135c31c8379016e3684687836510da285205bc0b709ae000c13681cb06f202fc31c81f9066233d440f8d1e8663081426d81b1010618e41b280e326d610441ae806701821a143a386d909fe165c2ca8bd7066113fe0d893db1b1907e631c81f9271e2892136c4d7000609b46f440b7800618dc05b875286634cfc50a426d89ae000c136876b09fe0cc46fd44ff9a3e190c68b433181ca013c1bc863706ca0cc427f8aef0b6a4b8457844ff86f2190c1b2806d2656136c5ee86050bfa18e42bc8e070abe2a6440d8b04866338bc26c820284db0de40cf826d06f20e1c68b426d8c6e18e41b283310c862f741368c52866318dc7178c5b09b20614471427180d208ea136c18511c6234c19888e8847b002c31c8c2317fa2fc42cb83331969000e26b8003047a35746bf826d0382237c70a426d9afe07fc0348da11a1e0d9407193ec847b000c06985d1018e033c30285fd047a07041368271265a195a138c1c11b0a13649dd93f284db135c1368271102909b631e8293001618dc5fe8d6d1b0a1364437893504b2261211ec00301a6174406380cf09ae18142fe837904da08f4199932d001618e46008bf106ca2852136c4d706f2000c06985d1040a155405f81b1010618f431c8293033e08f419984ff04da33cc32a8c3284db01a498181ff00d21aac354871f0eba1a1c359827304da104413c8987018113fe31c8cf9128630ea11ec0bf1ada352467a806906ca038c11e40b58c7a0a4c0058bfd15763002001c4d7017e06c40418637000635746bf806903fe0ccc4a384ff240a002c60a804f066602fc0d880b50ede1b54553868f81da01b403e87a503e902d60058c1501da020c34786b1016a09d498e92cb03022af464344ff9afe368431b863d0c720a4c627827901ba251413686b10ede1a0406084ff240a38524a3cd7f0666368431b83791a1e0d94285869a8f4b18142fe83f708be2b0234dc6370c722a5c27e8e148d2b35fc6d0863d0c721a52001c4d70c6e18142fe863d016e481407a8003102a09c404487a500da013c4a3869b10dd251e19980f50c6e481405f81b109b2358403489470ede1a9c9434aa783620d8c9ed494781061a3c3588abf01691e9631b92050cad09c619984d7017e06c404186370c7a18e41498271154e09e406e89450f4a251c26c84111ac203040ff93ac84e3002c31b8639241209c45f14815866618dc902800b0c7a18e46008da909b221bc12c82911a52251413d8c3b009e4b2c900921d18ea36646d284831561000e07a8637240a02fc0d8800b0c0a17f431e8bfd1ada35246c2806d00d2112426c886f00060224027869b80fa09641fb82910aea))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce04480b2815f0224057454d8c3a153218fc61f063d10860468420884b0234212424780e2091a275c63709d513b631b84ec89df18dc27744e98c6e13a203ec06d00f902b604480ac8157022405540b1811202c209cc06f0271152e30e854a8aa718742a9454f8c3a153a18ec61f06390c8630f83208637187c18d46338c3618ca1a3c639068d0d0631c834082f3022c0bc4177811605da0bec08b02f913c631b84f087a701cc1e943d580e60f52024c4050091197e005865e8d57188491f46a98c3e4892352c393079d1a6e02a92128d2b002c611468f8016306a346c00b18311a260058c148d0f002c608468580163032341c00b18011a060058bf08cff002c5f5467d80162f9a33cc00b17c519de0058bec8caf002c60446558016307a207c199081d18be15c80d48beb48a413745998b5219022a8c1bd09ff01bc94444db820a04ee037813a88371d4435b441788821902208c6410b520c8c11a440f81ce022405691eb015504de037813687af16b41484389871206140c18f1c87133d240c38fbc86bb0a7c0718365058d04f603781bd02790cbe97286b084db47cc8ec423d829e41ca11dc51d08dd08160e0851903e105fe28c81f282f701cc1eb40fb8a3203060e08508817f1c7c36d404980064ec400182b10c720d6431b86050bfa012406082e70b9a2ebc2b880bf0f55030602480c102f5012600192a319ae000c158863906b218142fe80c105ce173402440c180060ac431c8361039a4a8c20d40bf8b762eaa05ac6dd0dfd01262b887ab0b6a105a021c76d0d19000e02180031b79004e9438269251d000e00180431b65000e0018155008605ec0098375009213fc0dd92970c7a03ec11e4049808636cc001801300860b14043815502f60dd41028411009209343d380b50f4e364467e81b500ce038c1b292c5250502d604392f3193632a42a8836506b90126001815525e6010c0bd801306ea081420882c5010e02dc05f823d016a01240d280c11b2205fc67e863901c60d949418a1504d204fc638417f800618f49ab80fb84021112060d2f3193632a4071937e809305540bd823d04da01b404585f50c6e1824302863d0c724a940bf8031020e068c18e80e5015208d42a583b500f9010e009800325e6002c0218c151bae368465e825304b202fc0338d5d1a7607ec11c86ab0e3e19f402481bb252e4a946278181013f020406e827d008a0262024c0030026010c0058c1504a6357412c8d3b03f6375c05f92f3197a019c11c86a50eda1aec6d0815502f618e41bc8d0f01c60d9450a82c704d235fa021c15502f64bcc04585f50c6e182431e8639010e0cbc036825304b202dc06081bb252e03b4952817f052e06040c9801d063e01f41c480430092261404f836326f6021c31b81b501f64a0c208893481f718142fa863d0a9a037462b8c31040224e429e8c46813f17d42fe81f50656131c3174049871218f414b80b7010e18dc6a68c75187634a46b6804904f607ec11c89350d56103438f867d013d010e05b8ca31952331c64f8c2918be26140fd80dd0086026433d86790eba1dbc35186a90d7a086411d857b0591030697980b7065e021c0aa80b50e0e354c6818d951bc634c40d4829d01c607ec060926701a6071c6ef93f7198215542ac85d1179503060fd829d010e05540bd803301f2041c63e80490182330411d840f0ca903062aa855b2406375205ac37925e602dc043815502f602fc1028411082610342a881b509b633e46798cef27f64f0c355871f0d0e197406080dd18ca03ec05a44db836a02fc97980b709b64d5c2cc44db89b6195c1b289852505195e61d8d291ada09ec02286f68cab005c9c086aa8b3316640718365250604fc634827718e1166609f8c748aa34bcc64d8ca9193e06ac0718365250609dc652432f8016302427f8379065d13fe04381bb254a064c0c0929725e6002c31b8c0117d631045f18be7053e019c0da804309ae026433c876f0d02030422492051835135e005827917f90d7603588311972344c1ae432fa5e6002c6008beb17e20d94197813f17cd0cbe0058bfd18022f4c31b863d0c724d5c0838be30526499c13c9377129a071c4a08599065e306a205c03307850e1e04581c724e102d602480168027000c00580b50d06022c31b8639037605fc94b815502f617d4302863d00260b1412b854d070e388c902840b088a08f436b440b806600741fe83c0870f06ec04586370c7205fc01280f30c9d004e12d8012858b002c60240b580161a0c00180b504b6388c1bb80b504b603bc136806d02aa05ec03e8dbd0c6e08f422985030d12165c6e6426d80a2022c31b863926e908f6102840d0caa28aa05bc06700d2328a05ac15502f6004e0058c151c46308c2cb8bfc8007002c001801317da094c66b40138006002c05a8013000618dc31e80b7047a09b4129824d052236f490283330c6e18e46c88dc509b2251413b8d2c84db08f419980b70026000c00582c504da092c602426d8016300431b863d0c722fd4148826c859701c409bc1bd026d0b160059210847b000c0058bfd04a635c205bc00304a202da101c1bd01a907e601a83c2816f002c1278c048027004c001800b016b30241298db28027004c1bc8003001618f431c80b5182a36846878d7f0d2a0d941998a9b0d3602dc70e85b50bca2a7205bc04f0c7a) (ReplayFast.packedGroup 6 0x3526b4c1c101a9358628e84ca8dc33044370405380a601f26aec58b0b0e2cfa59cc5810b0a15f459c4d5ba3a644642af91bc9aaf14942a14d5381160d126a6c2c123f935262ec87678cca1d9a6a3c61923ed08f611e8d470282053c83f85972071351e6a381491f12165c7cd4d479fae165c7fe4d3f9e3e05247834d3ba572137a69bc277272d34c626c84149a5b0174097415f8ad6091a07fc1af01fe057a04cd39f013134a673f85971ced349613c82c89a4307f413d9396865f0a6c163832f272d09be14d81fd04ee09ba68fc44f0aae0f2a68dc1c3021a04e268bc3490681343e38e87891a1716d4322428b8516341e07480ae9a070bac3704cfd84d216d489d4cf98152068a67ac98706f933ce8f18644982b0d2460a4cef8a461502676c473093e121a670c47319c1339e27c8ce38d9e144438f878899c3127c36784870d161e1266fc2db06f93376194920e8267088c18d412d826600740964cd98b6a191a66bc3490d9d335639181dd0a2130a63838c2899a703ac2364ccf87260f4a666c699031d332e30b86c29993185c663c663090d330e30b866324713306331848c878b186436143bb877600841e24cbd8c0a190265cc0eb015d32d61c683bc996348fc2ff854c995b1b341854c478cc21d84623475b8eb610c2654c2fb06893296318872d0a7e17ac242433b869a0cea651c22f063d327e17385e4993712d48ee4c9784560c82649c6c30e0e1682646c60b0a9a152c030838f077931b62518c6d090d167e2da859e990f07ac1bb4c838e46143a63ec17109d531d6297803698e313dc2704c6d8e1a1da48ee4c698e321a2c2434c6585ce0df2630c1dd0a29317e297852d006d316e3ad842e98af177c3204c5383d2078c06a4c4f8ec64782625c123031d311e25191dc9887128c3154c4184560c6a61dc47909c530ce30e864098631a6431d47738ee6189a616c2f1067930ae30a86d4981b021c0428c0c985318543614c238952307e309862a98370b6c1ba4c1983a20de260ac1d106ed30463b191dc981b14942d04c0988ea138a602c0690de64c3494d9311001a09c2600c08901ce03525fec38b07e20f3a5fcc05b01592fd65fc81af17e92fe65fc9007036e427a5fcc1b5036206e48044bf5836606c482d4bf1870a0f94080c3cb020201da5f6c1c117d703d406a4be7808203841f5807686a30a7c1b2898b017e0d425f1cbe31d2e03647a44be381be036c7234bdf809e02b25eec2b30bc2172a272c5ad088905e6272817897b703242e64bd982260bec0bb420b8c22082c01b852d04692f5e08381bb032605da419c27703fa20ca5eac5f30c812f4e01f8076979713542824b0b80660424085817b160f158c2b386108d6707fc151833304e61acc6b28102960b4b2c0cc8057050e253a11ecb05028208f2582cf9302923fda564c2b105d92b1e1cb83950c212b0621e86408cb70214152865a957f22941384abd8eea0ef255dc40108dd2ae61fa83d490df0a2c4374aad8e5e1c6426e4aab8bfe4952553c3f900f92a7628d81f4840701bc1014a9b81a607ba54cc5230a852a562f18640952716943204a25866606c40af4a1586aa03524c3c2b1039a49c24c2c1cd0c5d253e095813302120c6a4a3c1c900de18ba4a2d1c908a2471a4a1c2f1066d25066a1925891d30e2c1e748e38c36190246fc29d0ab21754916827091b70ae42e748d9806208d246bc6c90615235628c923e91a701dc4528102915b187c30d832a90df1104057486d8a4647ba419c29b26a609ba418c2b906bd207e9118542903700c4087831d046920561da85a90f5748ec2a547a781d610fc05747a587160f022fac279053602143aa80050be91e06042827703fa17d23bec0f503e11dee55c80768ef31b9c1b4477587220e3c308476f851a1902351c2170d461aca3b6c71f0a1d1dae06e804504fa1d523b2c0f508d11d76216875b8e061b52207c057081d1d6698483ca802701a400945f5853617d23aac08125cd1bde04086f68ea701a4660475180d24b7a3a4c051025d1d1e0438aaa8e870a7455642d3853a0b4a39fc06b26291cf6042939c8e770a7c9e345bd810e16f21adc1bf06b508fe035823e8e7301cc938473185464cca31ac61b0c6901de03280768a8718542a1415f8106057a11cc06904710276040809c84df02141374161810605820b2c08302c90f2e03583ca8133020404c41638106058a20ac0870829106604384188137020404d430f8c320c3a186c61906190c4630c83108913185c244448d8c2e1232245c6170915121e30b848684e7021413944858c2e12122a2c6150a8914fe30a853e8a8318542a0472f8eca1d62388c7650e211ca63b2872e8e4f1d7439c46a38eba1a8a37ac76d27c919363b6864c8dd31db437a46e78dd21b9a369c6e90da51b3637486cc8d731ba435c46998dd21a6238fc7290e4d1c76394871c8e271ca4389470d8e521c32381c7290e051a5e39486968e0f1d443a147018ea21c0237fc7510e6119763c0865c8dd71e0439f46dd8dba1d2236dc6dd0e791b6638f873a8d3b1d1c34e46518ede194236bc76f0dd51a863b786a08c771df431d46d58ef618ea361c7790c7517c63ad85f08cbb1d542f840178cba005a32cc659002d194632880168c9b193400b46b7866606c41528350820701a408142678c32099a358c0f52419)) (q (ReplayFast.packedGroup 6 0x19b28ffc5230a7d47c6171837ca15301bc03690a8a3ab16ac32051c98242123288fc145219543462398484a14f4f6416447e7a0f61f9a75bc07100de01b475b902d028a429a41ec4ab095e20f283dc0cf0a111f9e88f83290fce4724037907b2276033c06281f5028a43428e4c7e72392475489d806f019e03140fa8151202d4756194911ea3931f9c0a4913b80e601bc0368eff1cf6124c77a511f8fce033c037911f22760524284904ca277033c284917aa23f033c03685091db1447676b81471cdd42a67e890a91cae01bc0369111827e39ba854c06f1fa201b47474fd19fa205140a58f8c9fa33ed40a0900e9f833a6c3204eb9828a42d274dc0c508de169423447e7819e03142848eb90fce3a6c7cbc32903e91f9e0678509004a00647cb812f064a1f9a7cbc06f00da3e5c73d813f1cbd3e5e0378fc102963e5a74dc06f00da3a6c7e090169d733f4406785091d7201cc038806d031a20048e485e104c53f46067850922223f440c68800a05f10d43204fd18c5a033c2849111093a44ea7e0c0cf018a009400c8141028a0ca40fa8fc1064e04ba75cc0cf018a01c4037806d004a006475c902f028205148828fd1215204bc19281f4a223034403980710aaa173c8e4911d2222155c88f51c9a39247042ac91c2a393156c2af91d4a27701cc03887fb100215dc28785b1223333cc39050eb8eda192284fc71727351db63b68788a12b0d9c847c6e70f15421e30c92608fcf1fec0ee87e6a1071b1c1865009907a0774413500782823eea802c07300de01b48238ed3028a42c27fec5ab0aa53fde03980711f7b14ac2ba473f8e7e09c27dbc2ab04e13ec602780e500f93ea606485d082c303f40c381609f4f13640b24fa587361842398c55f0587021c2cb81ff0ea609c439886ad05861b742e24fa3833e068c08392649f3f0e6c210471b8e0e1c6a3cbc6eb0d891e3e7cf878f02421e5a7cfc11f023a1f1a7cdc7610e5a14fa7aac6390c813d060bd84029e7b0e9c793c5250a7d3a5e27b8e970bd6166c94a86449d2f13dc6878ce49b8b067c0ce8057015d35f6295854a996b15342a580611969339627b84dc995b0ec41db8036881700742054abf86ea0af42ec485f8c323d0239accad0e691ff63fe8092845f02242d5822f05291ff604482db0ff3088c14747f184460c823eecabf00ed1f5630984bf0c551e368988f6b04f2453a049c0930fc91c4e08f8e068b731f84091879e893309f47aa44138a4618543bf418d8c424952049c411011a022c04987fd031a1fe43fa841309e613b2209c6170daa1c34044808b093e11cc17b81d1090e04640cd87930306371219ec61905ef495c288418d831a1e4c3fe808901161fd430b81a1023206de3318cec831b056c3fe84d50196022c282939b09ea1c7467286d48127024c40987a308220634637879302b63a5c3d1418d98de1e4c20880cb011a00ac00d808b0ff213b427786010c6635f40958f3c812736cc046808b0c261f54611885f0f261ff43fa80930ff213b427784f308e2180430584a30fba4964923871323c61d8424c86450c4e0f1c2ab85b10ade2012049c7f50c260224045815b08ea18ec92c869924861bac60484df01261fc404b8f27031e04fc0c640938892056c3c6808900fe022c22c880b100e09a42098f39200a0cf40488093036e17b417c82f70b3a19442dc93a29d2f022c74b908e9f27478c32345f18be23e26386848490bf31bc623885e9eeb168c3204da1881a4762444d25924864e6a430d1dd1b1a1d823eec6130da91f667da8fa7030a3c523eacc470f511046194881308221f943d182db1bee0224149828f0b5a16ac10987d51112225442a852506461f748fc86cb0dfe150c1d488608fab084c19191e10ec21cb436391f90fb236843ea4f638dfe1b2a7a4c227051d37de04482e31bed391e08e830c9c6b022404581a0882310443f24c6f8112022c71a441188220c8c3ddc01b011200ac045812f034110461918e470056006c0948f6306e60dbc3c984110f761e647a447bb8056006c094808906661e6478b82791fb110461b9802b003604a413a8089005a1eec08e8c6f1e223f5404b827d0fe210447e34f638f260c8c015801b02523cf27a4c08901163c2413c827b1f4a09547cf4f459eea09ec8754ccd999a18ea7a0c6c923f1150629285409e7b37b474bc269100d37b66f68e97030a061c7d84e979bda022478881831e81391e06680cb011a0d840014e3583d6067a717c6131c5312d43154e1d881a137270ac4b71c1f11d424347998f32047c08e87ca8f331e4409087989c0f11cc25284868e1f0c34366870e9bf70224045819e99a311e48f449418d8619942eb433d81160cf466889409bef169c149474f8e9e1b0a6f8c6c30dfe14fa6f6c08901163ce484181891f4537a6383859c9bc700ec5f8c44717e1377e92d859c9baf1b0c6e6c6650bb5368629285870a8136566ca90949b3336846cc8fb7030e3d126d0cda1210d37268f984de9b8b022404590851e7606247d34dbd8c3e19026dcc2f1244136ce01580cb027136c633286c29b53198c2424da58c261dca6d0cfa903123cf26ccc183030a3c5a6cacf63030a42ba6c8c05b015d363630c92469b0b16fc9354d8384d249646a183369aff13d438b87230a2135f628c85089aeb03dc2364d7181ba038c71d4d6d837e) (q (ReplayFast.packedGroup 6 0xf7c2f1883d0a2e3a6a781c83d035a0f647818ff19fe21342781c5e3107a06b40368517092e3bac1ee8f029f2f11d424245e38bc63e5c1ec90c307b241ec8028640a00f13ac6bc500580da469c3404ff1892e1f9a7cbc13f00c53ba632291e523b93b9e35382709da7495c28a4bcb8a2e2f2a758c61b09913a6e24b91ae907b20f40a08062907b20f424981ac907b01b460b868d0bc606b403183d9019e031409f8e991d3620f40fa4e9b9d623f0241ec51b092e3bfa2f1c06300da178c41e814102863b5a41ec5e3035a01bc0368e6f07c6412a2f1c063023242a403682c507b201bc2f18cab1d35178e03680630282300c08c90a9058a0f6474d41ad8bc6018c0d6814100e601bc91645e387b220f483d85e300e601b43438e9a8887110c320483d8bc606b4039806d0d0e0f6441e8e9b1ff53b46160836a9d6307ac191878e9d374304320483d87b201cc83d8e090def0fac6f545e380c6178c08c90070359178e0d6814b00c50b0e04281ff0ca106b6161806d00e601bc73a8063035a01b4039806f1cea146c28e8ef509223bca161c06d00e6018c769806d00e601bc73a83d9019e031441e8ef309a204fc7cb8e94835b04fc74a406387b201cc0368ff1200a417c0318e9b245648248e04063a0be4014774807300da018c0d6851d1d2906b603681ad0a3a3a4a0d6c06d07ba147474e4063a0be4014039806d00c63b4476940639d62417c8028ff100e601b4915920d1dce3bdc039806d0d0e0f640318e4524f21902031c06d00e61a1c0d683d901b6011c320807300da018c2f185df24263b2477c8ef1053a3b0c22885590585018e062807300da018c2358429086a3bc4761844905461bdc13c827b1d9209547525279818a110493c846aa50f01bc0369281892e19fa915c06d004a006430f812f17c948367f8900520be482624b91a580de01b473983dd1cf93ac682f900500e601c40368eb31d620f7475d506f828a411a82fd06f20be0fac8d2800b00e63824320506fa0be0fac8d28ee907b201cc037906f2182482204ec27d0139430628e8e9aa0bf01cc80291a51bd6002c1ec8fc100e640148d28ee900de417c28e90c0a37b168c6be5065828a41928d2c3e507be3fc4802806f092e4192802d00507b200a40128019234a430c1e0812f0632153430291bca34b01b48d28ff100de125c72683e51f31447e72d911f1f2146961ec907b21864a0288fc1451f7540161ec907b1dd20314038806d058a447c802914b08dd401628e9004a23f01b47f8806f223e125c737511f87b201b416291bd24553ba61ec8ee9001646941ef83e507c6483488f51a59dd201cc03791a5245b41ac1f6906ea34b3ba47f8849100160f640398e030c82430c7fd4ee980e601b49168ef3182e1a341ec8f0107ba4694774522d87b201b4916907b21864a1c1f086550c814a1e1ec922d20f64a06039806d23831a1c32051ab87c20f9c77351a781a200a46ce92b10005469686186409ff73fec8d283ed234d3fee1f48ffa9fff3fcc70183e91bd53fce1ef83e507c646aa7f8cfff1fe63fc48e0527f83fe1d4a93ec14520f949ee1518d208a8b08541888f630a8947061ec83df07c64704906d07b1be547061f183e507be002c1ec911f8c82430c8d54ff39fe63fc47ff91c100e601bc28d920d223e41aa914c2a3264d48367ff83ed1fe63fc48e0851b00e643340378073028a41ba8e0c07323760fb48e04fff9fe63fc47ff851b00e601bc0369229241a49ec1f08e75028e3a5293dd20d00e601b477b806f00da124c73e52259dee0f6c776520d818a0f64235920d00da305c0398ef307b21904780922507ba3ba293cc019197249c62d38640a4533fc4039806d245249c493acef31dd20f747805271a45248b6039806d245a3b9c1f38ef6a4cf0d5c770522d80da0f6c1f08eeca4533fc47ff920d07b210f483d8640a41b033c9644e879cce3a9c0a38e86a0f700a400c861d07813ffe039806d1dfe3bd41f08f029fe33fcc7f883d900e601b401480191ffe145c3478ef51e060f7483d8eeaa37b430c93a513b804a006430f812e9fff3fcc7ff83df07d601cc28b91c09fff3ffc7f950c3805200641e085a9077941ee1e083bd0b5249d27ffc00b07b200a400c8fff07820ef4831c61d0b313ffe03785170a3a418c0a290c29fe748a47f94ed19db60f747684ff39fe63ffc1f2907a9fff033c284913a9ff70fac8de4ff3a41a1f9c43d83d910ba12e49384ff19ff601b40398e5b1fe6033c7fa83ed1fe2145c2844ffb80da19f41ec926707be0f941f1922d1ff63ffc28b8fc0a4cf01b472f83d924ce1f9c41e84d11cb9499e036806f1c9a124c28b8e5ca41b1434253926707b248343f384d107b201b460b8fc0a4ef14ac2a65275804a00646de812ea4e73804353476d8eda1912933d273245241ec2539266a0f70f8c83d91cea4e70f643f383ed07ca49c62689267819e01cc28491ba8aef1b1c18845738aee17fc2b9522d8052006430e83c118fd48ae1f28fe6a2972a541315089a25a09e48a54f3f9e7e42240c38f469e7f06240c18f3ea1830514860500780e601bc8039012a4530f643f384c8a44b00a400c85a50b460efa705ce0b0829484e0148100a4230e1420a520d819e01b431b85070d1d04062d28420800b00540028100a413051486652018b46152a1d6c3ad0dae) (ReplayFast.packedGroup 6 0x122e973848a924f1b0c38393548917249c992848b12be048c9ae8097199a0554996535d8c2e1b0c38386d50e1a18ec366840526aa25745b3cb6b1ff62d9a4afc1230c2e1b0c38386d50e1a18ec366840512be4d244c193551ff625fa9a4c6172691257e3618707265e10144af896525324d542d8896116bf3e7c964448b8916048c30b86d50e1a256404b8ccd02aa13ac2388b178946121a4acc6170c761b34091895910c20c4425c821508be2c5a4aec215062125660918e2f062208545af448b8c2e491c3b086d50e1a18ec366812312ba4d7430b86d50e1a18ec3668861061a12e42f7848b08be0ea44ac535d92be25ee3148311061a14f49ae495d92f638bc4ae497b8c2e1b54386863b0d9a048c717830d12f64d72493c92725cf4b9c21053558a5216fc2cd40958c2e02546494927a65e4c94196840526ca3d5449385f70be602549aa53678b62327a9aac61726aa4a642d8856e924f185c49346a3812e316a04ac3a90c2e1b543bb92990e061ca4153843120f6025c04a81fd0d4634829b2c6171926249e36a89d912461c0c217c097085d1d6e30b8927140a27741d480970eb54d8e02c80aca6c316c415e85e4861f3d8c187535b897218aa992d325253e4d6a9afc6d50d920c34386935d8bde122a9adc2df26b30a44149822501d602b29abc70d09194d564ec89db26a716fc94c4ffb8d5612747fd4fad9f5a3f140c28f24a6a311f40ba84ea831730c40c5534d91c62f1a9a4c3a90eb9178e1d485e2a68f12b42548b2108be2e0a392c4f90e494d161d492d388e64b4a9a0c619267f11cc6635337893e2eda99ac3a921a14cce2c58772a65f0e4c210532d89d60e64210529f82e24a7a3bcc7790f154cae23c877ea64f14943bf5325886e0b7c14953238a4a4ce22bbc57723b94c7e27e91f6a63b075c769531b83ae239298cc5870b122d1298bc6130c2a2822423c063108d209e03188269087018c4215315806635e2989c7171905115e22b80d4a61f18e44718a8ea6171864136530982aa3022983c2df052d4c160198021025d4c0e0fa819ea5ff03d40cf524ba496250a6dcc6191b714bf63868732a5f735e4973c39b25cd4b1e4f192c713d5490625a9240a5ef0bbc97252f5896a12e4598524da49a191a977c3b51af94bb607a846ea5d318e461952e7871a152a972c155068d4b8629592c8a5bf496492192d589fa1372969c66309154af68f992bca5a316ec32252c793da35744f24b97a58e2e5a966c61b1ea94b2e265920ea59318842b752c78b762e4259fc5b50b7e2cfa962c5b50b7e2e4a961c5b50b7e282a2bbc5770ec14af623a8ce4a48b11d49228c08a567478c3675245a48a1212920c47523ba49046724c6d88e631b2958d2430e410b861708296a55b034c0fa4c2d985a492c8fc52a7874e48e2952cb3d16854a8e30b86d50e1a1f12636c12318d906de30b81b6a53f13ac2fc929d8c6e1902370c4a90dc14a5e38392938f0e191a948c91502462e6a947c6130c2e27ba945c5bb0c8d4a260dd80d4a50f185c091925aa4f3018c3e1525b8d920c4292bc2270aa548b625984b5168948ae1d38d56a427018c41d520d8b123cf2904c3f50ae547b60ec8b0ea3cb11cc6d451c1899648fa8d7c2dd052d469e30a8c929ff7121c2f7830c992714946494ccd8c2e048c6664ff3896612d44e84fa783b23b4a74bc6870c811cc614d87308cb706c432d481b820a206a3aac0dd0ea9178e2be85e28beb03742fa42d381c20b4a317c0890c5d0276022809c858701a41614d719fe63fea6aec5b51d2d33be0d98fa6992f15f46ae473d854a1cf239dc0e30e7516f622385bc86b703d41ad423f854e08fa614c0e11ae130362bd8cee82bf0adc0af4831839a20c2443c323192d21be075886e8d0f033c03680730d0e18dc943850b0d1d220617d834082f3071c0bc485380b208d2428c55f0009213601084208fb705c43e4c4eb0e8b183c1a2459f8e8a167c0438081078b10bc38083c48507085414147b18f8a199c8f0459f8c32021c04287b10b4616a4428885324b6167a140d1ed05011ec63d88619109a1694443888124b6469a3d8c6190fb61ec42d687c88fb70214040821505061f5e35c87d38c3218ea3d8c6190f611f160908e068f631f143d847c98f8a21423a2c74518521f4a3e2d25b18191d1604380810b521f5c3e287c90e8a1c0c21747c98f921f6c8d3c087010a167a3e4c7d70b461f4c60687450e06021c04085a50f8a1f242184c298fae30a460651a58c42497a3e4c3a90f91430e30685748ecf17743b38626a1830384002507d85f60d1a39fc27706b90016002873ea0f70ea46ab505f8b12160c2c68bc2967b16ec2da8b3c96df2e541d48b6e967315ec2c4858716812cd659d8b39166918be03680e50c5d2f7e0728bdea00b228445483a9114525ee4bd83a912d13fc629980369f830d141b04fb7837a039c97f4f9b821a4c02781c207048d3a6e25284ab09622e1a2f1c5230bc520f625184a910b9178e7cd8628835b157c7db406380de06b42f18063107a0f8c1f2907c907b01bc0368e7907c239f2031c0630bc606b41ec883d07be3c0c037806d0cfe3f02031c5e3035a018c74d883c9e0701bc83d8cb29d370f9428e806f0296406241ec06f00da178c33f81ad17d219041ec90c32349178e0d6883d07b23fc478181ad07ca)))) (q (q (ReplayFast.packedGroup 6 0x3cf4399cf890e6525662d192fa9297169447149318c2e491a491d2231e4d0c2604a83090b4a108a48dc6030add0c2696688f706120254202891b08ea185c96f491b8c2e2ec47148ba092030ea43ae4309a59a0c2447bc09511e7116421148ed80c20f02184c09525f60c2245ec7890fa122ae49389fa8fa316fc322472987461a8e259848188ea1d72184c095080a23b418484750c2e1ec435188aa861329cc30b88bd0a4a1f443bb886109021ca439784830612355a45ec8bd173923b6476861711e64af450048f388ea185c92089f90d47149492c877f24860bbc35148ed8c2e27c471489f6917b12d443048ab8c2e2edc95e8ba88fa3185c3e848a1812a108a3adc5f30bee15ba351d3090689122e177834482af180c306856e812b1f6c04a815711910f1624b8f2082af0f1430c8157012a101424586a30b4a2932245c5a712650f160ab85a70b4a1f6c04a891d13a622d404b85a313ce18542d2848b13a502560ab85a50b46169c20287db012a0f1448688bd1156228447b43c58b4a168c2d38617078a1d6c0918ccd0246258a1e2c61716d21a8c4c04095880a0f1404a895f02ae168c3ed88cd012a0f1404b86170917101462d4095878a02540ab87db0916168c2d288a711e5122e04a83c502ae16942d1896d0246185c20286c30daa1ddc383870d05d64d544ac8b66878b0f142458405269122a69ab873291470ea444ec61726bd122e0ab85a70b4a24c21e2c1570b4e1f6c04a83c50b4622a430b877705d61b54386812318da3fec4c143c58b4e10141e2848b113a0ea444dc1230c2e4b4a245c6170b4a169c9a98960878b185c2d185a7124e25fa04ac09502ae16942d18405132e257c4cf40958fb6055c2d38405065a168c2d2889b1246025448d420b89f219120abd2e9078a116431c88e30916055c105890117062e640b884eb0c1e4d1c1a391dd06924acc3af420ba64a122c0ab83c50416228c3ed88fd120a085429291ef0b16115447648a38fb6228a105c7db1169055e0ab848b011a4c941e2935108aa484c30e841d0c721c0c219854b0c1618342ff822d04151c0e2a9854d077231d20abc3c508b218e44719325078a122c5af81570c320234202870312ba3e9c4a58b989f4f4d1c30c8da9042a4c8c2c58455147d36a62548b7e92bb18644ae8b8b17321dcc4b7c58b08aa2c824aec619011a1014430894b971e218c4ae8aea8f8f0b9c1ba470392d625bc381894a82af4c941e2848b16be02343e389b51eaa17e42fd84eb068205cc1a9815696bf36a45af4f639ec60c426d4cda91f4e4d1c5cc4fa78c3236a47d386c30dfe47245c782152646355c1f384551649472630c87770ec618a422a84a9200b2dfc2c58b1c9f4f25c425489689b5318644308fa7170d2d7e4f289ef251e07642548ed292f712cc4bd49bb83ba3b4a4bdc6d50e3e23e627c850e91df18341a2479d8c2e4cfa245d2e9078a1164245475d8c2e36a2245cc4709160f14992875d11f21e7494f88ee8f3b1f6c47c92cd0c2e0234202879d11d625767aa85f9253213ac2d889ba91f34a7c966890e8ebb311c2458617078a4c9431c875d12ba23bc0b888e309d625ec5dd48ef917a22ac489821511f20e9c22a88ee8ebb311c24583c5264a2d7c3ed8405200a1d74453c2150c2e18ec366812106211d7630b88a70daa1c343ae83a709664722802c617116e4a6431d85b10dce179415e8c9383ba0daa5afc6170c7223340b888e309d62edc4bdc60f09f20d1c44fc34923ed1d7622a889e89170f14245875d18da4c3a4b6c215250d257631c934c8ebb4c941e2848b0246185c202875d12f61ddc36182eb0d161c1c4ae812312da11544979355074e24ec47a848c92f7048c30b84050eee1b0c175868b0e0e2a149aa8ffb14fd25b622a895b074e1234259845912f91f463bb82eb0ec61a2c4bd475d878a31b4245c48b140a1d749668a108ebb1d7422a89cc8ebb185c25c9332891710143ae87d10c2e18e4046840509164a643bb85b10d1611544b688e30f921f7c4ddc17305b217924b6d2a71361122e30b87770ec6477425a845909151f46202875d0c2e02343e889bb1eaa17e42fd84eb02e6491c16c87830bca16c445ccd170c8d1d764cf86172532116430b863b0dce16c42f282bd06d607644ce442785d2109a245c48b0b1611544e3448b8c2e128c3b9442f898e48fa1e2c7db09162324992848b085e25bc5a7809713d610141e2442fa5ce122c99284050eba10bc45c4703a6ce4a62217c619080a1b0c383935512da1b543818a5f253216c4217932f169a2d7c5a9496da65e10144b5897112da4a6431085b11f3e15ba45cc91d13a6279c04b861518b51d7649986130daa1c0c2178a4c89171f6c992848b11721d7447b88ab11424b9c48648a1842a0ea4450891311f3185c36a87770e1a1ca42a185eb0a46121448888f5893a1aaa450c6170daa1ddc38687290a8617ac25184848ebb4b9c99287db0916311c3ae8617080a22844af88cc91431b0c383932f080a23e4479929926aa10842d888f507364b223aec617080a2284802875c9173226c9738405117222f252bc60324bd22e645988b912bf0ea430b86d50eee324c3818729086209ec83d448ba5ce4c94245895f0246185c20289630d46295a7d2c3991f49258e30b8963268a2602666c21524b5257e20292e70eb5) (q (ReplayFast.packedGroup 6 0x29c1a0835f01a233ca9e0c619248e1b543c1871d09ee4e643e88a60a75b029c2d493ad27814fa63b8863926894f9e030852b077a0e2c9f2c24b0ae94f8e30c86d50e3a491c3c193b114da13e43e853b78c0649529d8d30927324e862068a4c9ff72d8c3b88ffb0c321b5438e862114c64edc0aa8a6f257b18643bb868b08ea13dc91f849d090e4af417b52ef8ee2188429585a9014e4bbc2a593bd2761470631091c09ff74e8430c92470f063fea9bed37d04114f8627c87e6a743186436a93a10e3a05549dbca63273229ba45ec71d11793fee5378a8d1ff62a1a999c1210f39421e696854e9743295c1a24b63a10e2e8430c8a792742491c36a92590f061c743758b630fb613cc6858a7a96c74e849db8b6314a24ccc5344b63a74218645d18b6308ea4f7e27e91f4a76f2d2c5c2933316e9101e203878aa74323bc30c85a3068a1534177821311ad4df606780d106be0d0a996c5bb0bb108262d4932d076a0ee49de820899a304847934ba182e2055430c90870daa1c745d092a316ea33445a54ba18c321b5438e8b83174211d49d050878ee218e42d488e299e74edc9be47c999e61d2a3b8c26d12c64a3c3b889ef0f9228023b8c963251e1dc44b189e5251e310a4b1d2b304da4f7c3ed84f312c64f8430c93e3093e421a9f1cb9927ba2e6a9f0c61917764f745de496384da1f6c27992b327be258c717861914c6491c3c18d0b23be21824b1c7b104da186495993df17062e144b187da8f93127c923872302e2143c27987c8a7bf05c41a2860f16be13ba9edc11903394dd621084ee92c716d4279934c84db09b4947896313ee310c4f1496384da258c4f792b313c22804947847526ea28426d0c39f0901258e959826d251e258c6d09387096a4f6c30684f709020e7c9008a0f27bb16d49a653dba56609b4947938727b31b5438e93cea7a705548f9d1f327314e1e9b389d29b4338a44f54963988627923e6c9fd0f9a275c3e786d524b21c748f186eb270e4ccc0aa89ff0603168c1a2932d06020c0c656426da566258c53993d304da127c53e426da7a6186436a8481073e496437591e30e3a4f5c1368da114b109b65b2840d266609b48de8bbca7af1b5438f8bbb09ee143a9e9c6190daa1c745c38b991b422d4a5abd3d316ad258e3d88962a7ab168c93b53d39a2e36129d0c4fd09bd320e2d1855292c7258c52e442d88ea0e8c2168f97081a18c49d08c82a7a313dc9898ce4885b0e8c242842d0e031c0438553cfa7324f360aa8344a7970e8c24053c9833a068407380aea78f11d48f453c5803e00d41de539988ea4e629e1c22d0aa54f062a593bf8a5e14b49be53b596b20e8c59553b187664ec2104c8ef0b52152c2a683b304124df29d8cff7276a1532053c5a90042029c1dc937295cf12dc9d84acf959e2b9a7f9cff313a2280425989ee9fe74efc7f984bf13854efe4e384b913c92b3e25f8acea77b030c23753bb88e61d729b2c03108fe4d929dcd37906814ede10e8702a76b08749be53b3a0963b5c0a08fe2a763128459953ad818a11ba9d5c61326cd47668ec840d13454ea69cd84f526254ac628792b109c14e8627a89f2a73b15d42b782450b994bee20692fa941f277c4fa9367141d4e462588da4a71f0314236538986ee09541bc538793e2275c8f489fca70b06fc0ce5383815e068a9c0c08b06854dfe06180cb03ea37ea9bed379006e05b41a2537b8c3249229bcc301060600da9bbc19d0342039c0fa537589ea47d29b9cd7908894dbe16083669eeb18747ba536d8b6a1db29b5c38d08414d9e2069308a6cb187431c83010a5e18429afc40d1ab94d761259254a3b313d498991d8a6af13044dd451383ba144a45cc5bf11714d562da935389f24d329a8c6391ee94d3692e8644a6934b9426f534785de0c2a9a2c5a311c5425684a8646a67f49648f192d4a66716d42068cd90b360d242f5834302aa47a2996c8ef0a954c9692c91e31a930d041a48cd88c53352431452e98b464ba2987c3cf0ae94c2e0e68342a5df16a4977420b8b6a082a984d259248613dc6388155177247da97dc47909fa343c26e52df849a15ca96ac4fd0c89138e0aa84e2a5a711e496a52bd823207440ce4773897e16343b952b38c3a16a47aa52a79862064294fc2130a9d4a5e30c92958daa1c7c24f88f88e4b127c39252518582176a910c52b0a9d47be27c9250a39309f41885005871a10927fdc4f725a12d0e92c85bb23c6082a388c7110e312cde5a185870b1a2cda5a1cbc50b162d0a7d3c5a90a953e262d38f54986318646184f278c324882666c4f70fa103a602b80e9015531d603e82649237246c1a24c6d893a307a62dc603068d313e0aa8bb986920d0a5b4c5a51ea92d9e297821d0a992d7e2d192e6843f14bc10f854c92df12744dd48a19ec6355a184c613189e1dda136d3551771025604a895911421694966830904da2e2c4f58b99114218643bb876312de18a2136c8a10b4a4b3413649fb8b7e4a5c9aa498193c627944c089e884db02544ac826c930313dc4af48f789522e02136c8f704d925861af834084db0c244b080951302108c30c840513f62df41368b8693f714942d2840513f6115421b930b200a47bc1098215260e25a24fdc96316e926061848961171e2dfc4b1c4a910c12586184899892bf4d5494a87d08e671ccc793495d874e) (ReplayFast.packedGroup 6 0x27744f584b723b108863b882210ec627c43908ba48ec70884053876304da25e45be88750ee60c045d947738c2e0bec2da84a724d22bca3b1c7710e42278c3a7c6172529143e39188f8890b13e425b876c84434acc11080a7090a09b443d830105f62e1c30b93251779121605387710e42279430b84750f9908869598221090a09b417d9268890b08843b884850c72143c9a289a48a1f35742068996890b0bec192831d068a064c0aa8377069213dc32487830e2e143c9d08c7084434acc053822104da12145a98863081a35741808b9a890b088413684f7014e185c23a84850e9e0c048fa8856890b185c11084f71aba103424f84848e9f11d430b91f516e5088627b87710e421d3c4e98221270e10344ac85031c251d3e30b874f0c0618343b18a0f247e480424e8da08ec713dc9ee474f8c2e4f62390c2fb0e9d0c0617d8d5304664efc2d1830124021c842a6474f864e3102390c16d23f510b6115854e814f029c13682fb24d24acc21646a389ee12d460887190f0a4e643248155069241f2216c0a704da0bec21686a3170e2e0c5ba8b4b0c26103492c9243068a055461d46a3885a029c39086a317762d8459892f527951c8630b8b2726b62e92351c0a704da0bec21686a30c2e0d140aa872126b62d92390c40d07463a6c92246a38c2e2c5492c8345248605549e3450f8e2e4f3a242c9cb15c510b6053826d05f60d140aa842d0a1e121427b8b211732184c25f92608a1f2df457286130fed1216242850f0faa2d4a287c4f7081a3a6c958448596224eac592442d814e09b417d834502aa10b42d1850f245a121459593b519e5121623a848512c61c12242c2fb0466354c242839f0a96210c9df450f8a1e029c30b86a309661c843158b5c8e43029c2878ff70d47185c7148b2e8a1f029c13682fb068a10b40aa85a309ee4e6438c871d0e2e1d8c3c487230fa21a8c259850e8d471a8c64d8b188d4713dc20686a30a5632d424f85030992471a351d241168110b630b82fb068a055421686a317622cac3b98bae8d4748b44c0442d85f60d140aa88f50c2e10b43518b5d0ee62d6a351c61705f60d140aa88f51fee10b64ab8ad10d462cb2110c9d313c627ac20692c684130b043a740a78ee218e445e842d014e4d149de93ad0766088410489fd1372279449089ff0c2e1a8a104c8bd085a029c31c9345277a4eb41d982210ee2082448e89eb13da278c4da85b5058213dc3e485da841322f421680a70c724d149de93ad076608841cf87710c2e08244f9891f13ea26dc351c5b5094f0b046eb42098c724d1435186170ee21f0c9e98208844316a417d8881068a07140b682210e06009c4554221844222aa216c42d0ee2129c4eb8b4b16aa0bec30b8475068a49640aa84fd2486137a253c42d117a1c845a48b1115ae13dc25385030996077470f82f68e4310b430b872112f62c4a390c42d0ee2265c45e842d0e420bec1a28155138d272e0ee82f6938f12cc4c0c4f726264e62390c617159a13dc923849f19a910b628184cb085a1c845c18b75163a13f423c84af1c3e47d2390c721164e0e8c66147218c2e11d439083a309421d72390d3df166110b63b8842d05f60d140aa86390e4226044e384a72751271e590840d1aba4d1459149818ee210b417d834502aa1c8447ac61723e522ae17d8d53006e03441af88808e431dc445e842d05f622ac5728b791636077426085150e42478c45c91c116ed22ae45e8ff7115508ce0938233063d22ae30b8ad1096e26ea216c42d138e27f44f289f10746103430b848111ea22aa216c9cb085210b44f5840d270e26042f488f527a110b62168b6d1399272e4f189c50c2e25ea45ec7712566316c45e89c713ae27944f883a3094227f4206924502aa2e8245ec9cb138227544e989dd09ee12cc45e936d13bd22f627b89dd13a62e845ab815513b622f49cc49cb9ff6272c21689eb081a4b1c5ab8980885b12cc21649cb939a13dc2068d5d12be273c5ab89ca9ff7278c4e28ff7874633ce25984f924a648e262dc32525952db6206861726111dc618392b30ee205c45ac834496c7007c018812e96b305c4307830309de1084010812f27912d3e1d184b324a63e5a3b8c30716c61dc494b8a6292c7490c9cc4771860e258c31c93450ee1295e1948c648ee31864183877124b2478c5b19297041633323b8c30712c61dc45b192b314ae2d3c5ac84f70c3247dc92c834924864e640aa8c5b2579295e9598a570c3249648f191a504162db252bd2b31742168c045815502da295c6be927716ae188403083b11fee4d9401b4b578b4618848de8b4da4ee4f9c92a4a578c322d3452b8b56969b186436a871d248e1e0c5a64ccda6ce2dea5b6cb5b199a2db252ad3c911df016c0d047f7a6ae2c6a3b8c7710c721fdc0b887db268a23bc27987e704120d14307830309de1084010838d210e4f223fbcb630ee23fec9f487f70c424bbc30c92470e9a295453885b5145e494449a4a558c321b5438e92470f064ec498484f702aa103495e8d0b16a11fde7fd8b630fee1864923878314aa29b42df864706920d0c0aa93e294ab4c2427b840d0fa229525a6d30909ee4e6420687d116991fde9f48ffb16c616a4053937d011605a43fb83b50a9618349df834101a20d7a3fbc0a726fa055404593ad27820ecc0b6816919e61fdc9bc4cf38b52))) (q (ReplayFast.packedGroup 6 0x16543758bad165a11cc3b146eb8dd625d44ab84730af62572375c5b50b661bac2c483290c6a2ca22cac96716f616cc8d28b76894f1a8c25386210b2a29ba44fd25d2515165630a92470f0622e453644a78d4629bc04a863912961a8c46b889f0b2a24d453882150b6a129a2cac61513361b54239870d0b29235e5788aef129a16d43758589247e131c568489f8d46296a444c3a716311d8e1d3857f0e6516ce2bd85b30dd5107e22d80d4812b025420f8762861f08541878d5690bb0bbc30a88568fa313f43e848498a623fc23e8c4790daa4c7c38e834926911e160b88346812b1e1425880948f0b18ac04a47358c62143a388c7351aad199610d8229006d107e611809486630d7c053c2b9056a15ca04ac095014e19945db8b8f178e185c198860f05de17ec30692470f061c445d484752612107c46b4711978e05c463e84ef09e61f44685864517862f242d88b69265e246a198c665012a029c5db8b8f0c2e2f1c92387830e222ea4984833111ad1c460b888888ccb025453e8665012a24fa332c84910ba227c2fd82ef0c1e185442b80950c2a2844292866513ee11d427b872f0e321e1426e8711081a284c5b489e0913f1a8c04a8615113e29ca47ac61508ea4c9a444ccd7068d217642e809514f9217604a86e30c2a2a3c4448a729093025453347218e3a30aa375c615248e4964991874d0dd6176413b87208fef05549ed47db97621f6c5ae47d58c2a310a315c6150c55137e2d7864089371fdc6ab442588f2126c26f4095884a02543b1c0a714e91d2e7c9874a884b109404a8a788c0f103442e45c389761202253c615094e4a622cac327063a1f5431944258ec602542128a690c2a2122212c0950ec6181c2ca8639129629a4196818106c6149430a92592486478c23c84fd263e1dfc212864509be0bd42e193a48b2b18e44a587630c0e025417d832519520c740aa811903260ddc1a4859511b311e427e8d3b0c9116562ca8b750f0618c47034607812a18543b1860714d2212692c924314a21e1e20692d28c0f02543b18639129628c449b8a7b058229a42da92d51b9a1e1a2caccd9174513d60468606884b342c4ff4095814e025454080a7012a13d43b1899f0c3213e45359309248e1e0c32283318b2a0cc204ac0950ec61094537861524b2490c923878311e9109630a852510921854923878309f2342c2128a7091131494424c3312611144e27991f689eb025405382fb064a32a418e815502e2064c1bb834914d613e4324909f0f0510961948a5705ce07441ba920f06921274671439980ba2362180c49f266902563b180a70602144c2818a6b073213e452984250c322814206935f1c2602545034425a6ce2a021ccc0a70ec60c04289850314d60bec27c8a5309ea2a0430d8639081a257c709842507320e6c308862114fd13d605387630602144c281884909ea29aa424caff15ba2bb420684f926ce108c7094513860221244bb851311110cc692c9243248e1e0c367939b12f60cc2444c615111226049b38950930318549b392470c7649644de87830d9a490c10a86cf27360d240aa9347068d222627b861515c2149423c91f711121dfc4bdc34925ed25de42483010ec6247430a89b715b22bbc4a682150d861bfc83d8ae48a27185427ac4f50a252126424891d8c2a2472424ca3712ee0c0417d8a2b109228b24bbc763145d227e27b889f068123d69cd8c4f0d9d212625b884891af13dc30b934c8e2313dc68546b984260c6a2f4c3270c65129e30a863b0d72475c2cb84a6880f491c36f8ed0860318e44a580a711ea2a0c47a80a70ec61c440aa84f911ae101c4bb83010bd2137c38e87890c8a25ce2da8a80880f13e44b98ba7058207742da84070c89235e27c88d715d925de27c897727361c743c486450b6a24f24bbc4f912ee077425585b52232144247ac6150e2205543b1891d11e9258e3bc86ce923b13e428948f58c72252c51c84f90c2a491c3c188d71a162bba46bd39b0e3a1e2432285b5146d22f630a92468e230d1417d8603060648fc38887cd037e0d0a390c5250b3919960b8872118f90d9e16091db0cca0d9a455c61724c121e636185251bd121d6681830c8e234b043e6449b8e22126a433c49f27752176604871b8e36166a42dc07301a9215e10a88d690970e9c4e04849881a0ea49e6924490870ea49dd47f7a4861caa3edc617244641ea3eac119093a121a3b8c771247d1c3e090870e8f9b06743e4c19f00ae04ba3b8c3fb2401029e05387638fb605c4390d30b0a111b8e17d86a382e20d12260c4c11649199633286e286030b0492386df192509b6088813a844303d423640a7a5661a8c110862504da0bec053872106020d1442e884b10ce21e40aa93c70e3220f460847218d4608843908c4717051c8635182210c4a09b417d86130e424c945c24721988e0882351d2b304421894136872105f61a8c5bc84b50ee649a457746a385f6184c27b86a324d2144c57447218442189413682fb014e1c84180834502aa22041a487631c5e216a3b1c4f70d4619244248783081a1c5c63847218442189413687210ee21d8a3b9c61313751dc617d86130b6a38bc4b384a724d22b923b1ce2f16f51c86110862504da1a8c27b861327ba33345a84221844229e495982210e422e6430b8bb1093e4f5a390c7210e9e2de2390c7710e42) (q (ReplayFast.packedGroup 6 0x21415281b50c220f3c2e3856922e6440c06a844d03fe035c3a94b2b8c3a2ca619586231b8218424b3c03715e2022c04480c30196259a32dc4490cb5294e3008603022d0ee62d183b927850d6e2d1861d193e48ec320854b087e10cc52980030f760d6a593c3870c3a2da2590c0cb019a0d7c9c043878b4618741c38227163732f42a640e581ca02ba58ac1eb18c92c4e1a691f6959f154c2a6852d0779293e0a5813f1cd927569578002938f0cac03e826091af12c446b43878b460e1c3d54729819614221c3c7290b460e1c3d385e525d22d7c91b8c8d0c3a2bc410089b706b20cac001826304ca081c15b8547060a17442b48610936f07ac0d1438785d2364416b8729246e168c4e3822d0a8e095c1248255077a32d40178029071626dc24e8af118a6147c1c3819a936f3644267917d22e644bc7b38ed722f2440c22383e50ab6036415180048e53168c64692e90c3a293c5898359162a084c1168547077a32d41c58e9b136e13244ea8acf0e5216c42b9824b141d26de2d18a4f25d22c542a38cb5191a18745898359000648dc10e8305136d2c5630e85a316261534302860d0bfe2af402a832b04c92c4e23480c703ce03ac5514a4fa46e4ba430e89c7045a087412b824904aa0ef418282c507161dd431185e10ae5271e17382d70b46187493b854d0c0a18342ff852f157a091c02a8b128e530e7c517872923ba293c4e34b1386560982588c0c925592bfe0dd926495f7068c0cf81071a592bc602f812e95df00dc0b6834295c3068c0cf812515c12bb61a6924d23f12ba6177831c867709a419d427f84d209fa3cbcfd11d1e444472b46798f2e167226bc68309ae19e2573c42300052b86045803695b3168c2a64499a246126486b4ad3a25e453413c8f66897f023425f4ad1839a0d1a567c5a3191a2d7c2744acd959a449c7af827b21bd2b36566827704fa3d6a566cf4f04f2436a495c34d12552ace8d4864323592ac6300930e92af05bc4ab4aa38c824e540cf4aa18a1213b254fd2ad0ba12a5e063846895033ea42f24a79a1c63d9c13e914c94e301842a544d789ae08da537c2fb063929b60e2926494a71a1c0cf81a30116294c08392eb00be000c25fc38d006d12d625a8aa309722aca25ac4b5097d29ae5348fbf1cba05147ca4a6994ae39e40a5901494af04fc0a08e98949f1b245274a53806a00c49558a519b3a000a527d1f9144d290627e84f9174928be30c928e943b116465c4a15a1a649f47804a1182ce06740de811686d30d341b44a0fa2c245ec321917e941711f40b79374940b108427449ff88f211cc5be49fd82d613aa4bbc26912ed26c64d88a3a93b70d3450b49cd93b60d344e644bf897e2a7a4fad15121d209dc89b49f38a9a1834296852f063e27ae092803693c70bf417f80368f4f016c3d349df895a13024eec6410bca498c00149db89f22b4a4eac50309de273e0b585088e531d843af86c70c62478c4e78729145a47e47cb8a9693a30adc12349bd89f226f2260cae709822e1a4a6c4b11299273e32389cf0c89271e4f08a0113de27dc4e889c7169d273e1a68a1f09ee28724e6c4fd154112ce4e68ad515d612cc57d49cd959e12e425a8ad292f70d344bd49c789fa27da4e2d161229a0d948594337869a0cda4dec4fd16e926e60a08ee2936f188c30849b1869a289a4c0c16b09dd25ee27e8ab08213042408586108e4b04843924977a3f20d34925497585e2287a4b3c1f503351ca64dc89b1136e26cc39489b492bb314c06a80a11f45255e23e84ea92ab07341af495186a628524a6c4a515d524de00c802900da01cc1e1840291eb129447a4935894a2e6a256c4a3095a2552491c4a3095a2c8248dc3a71245235618784a511aa12bc51f48d7894a235a47ac4af1641235e2578b2491ab114c04a4889894a25c242ec57d0b0e282a42bc1930689212e825917b092e45ca24dc49b23d11f4606480c706bd1cae1c583d28c5714942cd45f184c6014c12e45618afe2f3a253c32318c90c3e315830e89030ea4444430f894e0c3c17784810ac2149454745618c2a4cac539448185f60c0c307809502e231f428d87cc861f0c3c04a863911c616bc48d830f012a15842f8872b0c0610bc24088d68be30bec18185f102aa1f3404a860303c64b0491f45f18e561f4452d456185f60c3c2b089dd108627aa2b0c095061e180c217872b05f60bbc30a85250ac2235c23a85f10752212a395c2fb16b1158617d82ef10ad150600d812f1c690c3e18780950c0610bc53184730ac10c3e2fd809516d20bec177854111aa23d4187448190ba1202187c72b08a60c3c49a472b88a61caa240c481074e24ba187ca41074e0484187472b8a4a18544fa89c508e64aa490645418bf602545b482fb0c060bbc49b893314b626642a0923f098e28fc2c48a648a83085429286150a821cac23c865c90af24cc30a8857133124de04a88d58c72238c301860f02e231f4277843b11aa067a2b0c75d074e291a253c4a70ac1246e0f58a568ac30d140b8856111af296c2398901149d1f4630a847909fa3722253c4a70c2a1a8c3e88a728ec70b0484a4737864a0dda399d08f0c8d1bae310842e894f15842534595874e162439945618c2a1f42253c639012a252c25386a324be1884229859516562de45d78bab074e16241e485230b76329439b85608b2b) (ReplayFast.packedGroup 6 0x33062768cc110ed3eae066802d0ba2091c7d1cef90ab23aca7d0c0cd0d561742381c5a90e053e4e01a803306093e462d388e29f17088c1484733869a1ccc1b44f8385ea046c1864f4f9e9e27ba7afc0ed00a5281e95f92289407186c267485d90ba280c2c08a069eb7187c3f981210f713d3e1d489e09e87139c90c4f3b8de215c2780c5ed06153bfe21b80eb08d53bd60f5851e9dcf4aa429f4ed787d237e2768c1fb053a09c221cc43907853ae62018bf981d610fc5fc4ea787de37e273cc5231be139b631f85e49ccf186c74d4e5d8c3a1e9272ac61d0c362e3c5cd85891649393e30e861b1725393625e861d1712117c47b857d1b5138be482812111812e4e5c78b9b0af62e525c4c61d172616042c38b88972718745c6857d172516e608c861b0c3e38d42dc88649c0b124c2488e049c530c8c3e34e1d821200da6ebc2270b561532568c1c715a133ce0d781a70366405a66bc06519ad0bce179830c99af019c0358e748ed70d9414f876a81cb013c072487580b232e2293c4791c390e862d58874802b375c66b8cf2800f09f400a80070d4e4d0c350809d0432149c1d08df09c3f16a42a94e13886e015c65c4de9820e042c2754dd7831233ca6e4c4a51729370620e839c90a3113c42843ad80820e0c21583ad1b43036403b45e7a5261c1c2cd8cd90bce49726cec0f50a3d35766ab9113236e157c8e64d579aae443c2ab91149aaf156c2ac91b89a7734ec78d4d0b9a163c3a69dcfbb030a3eaa685cfa1030a3eba679cf4303063cea66bc1872109222e44587b7042a1f8266ac2b90b991b060ef869d0d813336666911c99a7334c0a88145207d334e66a8e6c9693334c0a88b4899ab051c7664cd39d4e051c7334ccd82a205148254cc7856a097a661c43326d5330677a84d91de132f60a38e4c996b09e414d82c6994b393424b8e5e993705147cc4c938c8210f454a80f708d53236192920e98fb156c0024c7587de23a2638c385088e0f2a62dc0c708d5313e0a28f909887071c0bb4b4f83964b3a527cb4f149e395261dd2d90e7530ae7c181451c9d0cbe0fe8277065d2ec61518bb08f033c4c78687811e21242601a8033060a1dd22fac5970be9239e48481dd11cd308e0de81f498234ddc0de819c981303b40fa4c05a59e04ec063801d00f91d4e1c9817a801f30141e5800f002a1d4a3e9c6cd0fa52e165c284ef26d6153a5d8c2c31dcd2ebe2d38290975b04848414bab81c2429c03b4ba9856e3c0a5d3c32704564edc18d4ba58ae60fdc1314ba18b0e36925c2c60b1f3e13ba5c1c971096e25f24b4c4c3097a25a2444c4b111112afe2dd8abe96fb06fc07681f08efb31940df877c96f70b9c9ea85e50aa617447d482b704be01541fe807c957f30345bc872d06921d3455f48fb894623ea5bcd28b267630325bac56b08052db6171837896d310dc66948798c2a21e25b0c55f0ab245d25adc29d21812d660dd808b17d52d560dd81768cb30e0c02686588cdf01943374b51880203c428b8468969f052c0a28f8a969305148124b4180e201b41304b3181c201da596c815271d20f661188368fbf2cb43fd87df0ff64f8441e4b2d98461fea595d04d1d723b620d6c44f03f606b2593c7fb18462c9a19cc2f106711f7e9f087de907b1fec27c80cf0a1220f44318025003204bc26681211ff12ca63f384f90ff52c9e3fd93e1101d2c6e0918f26954b050409f8e9c941f0bc432e49df8b7641c24e6c5a705c6179243dc07300e215ca41ec83d10c6127c43d44e5815213924e3c5ab24ad18be0e6862e813b037404e421f8b56087a3acc619262d0d4691a800284d706ac1a8401384d6004a0d6c55f0eb206b21b5d2470eee1b7c17591c906d5259e30b8cc08e1f1f14178870e92b3047c663492380be48dc0954875844e49da425c4cf1b7d1ace028807c8cb70c2454745478a962d9c65644b380be0ef21dcc87506d10e1e27b864885c30284170435b80b6017c0cd416f81a61732086c61d0b4604341158b1a821b168c1c3810d0152089c983410d870e1164086416781120234222410d870e0d6c1dc84d3021a0094036806f018a033c09781f52426211c2518a6a821b134c1c38b2706b60ee42d18b67021a46f42a5860b0a5a0f4c2598e9b098200dc4ab816f0a12034c2e8832b06b245b48be912f22e645841ee90990666059c55285bf22fd1306045808d09dd12ce2d18387021a152c2968b2709a60d6c9b98fb11d3612ca25acd7124e912ce281832b06b245b48be91611dae45ec1f589cc821b0e1c1ad83b90b462d9c086852b0a8e0cac25980c905ae31d2259c32b048e271c174825c821b04341c385a316ce0ee41ad83b312ce11f40b7843309dd04568e791bb07ca3bfa086c5a30a9a084c1c38b2706b6045459385a316ce04342a6838707720d6c1d9896701f2134c0c084b30aaa140c1958359213244bc8bd9161144a1a446b29229220609241268959229a3b5c8bc806501c2196a259c5a316ce0e1c1dc835b0766259c269861d09660e1c1d983d30a060d6c269832b109512ce088810f1651059e1958359048e426489791610d66440a086c5a30a9a084c1c38b2706b6043408acff3096613044ef892312ee12d2086cb270b462d9c1c383b906b60ecc4b38115022604340b3802b09a6140c30e8b2b0aaa0cac1ac912f22c2412c8bd8dc1141e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334065836100fd004606580c300561e4c008887d099a1ef401181f1077e1502011c865096e0224045802303361e440eb879e8047008c044802f0056006c01687ac8f7b21f443284b70196008c0618089005e00ac00d802d107207d40ee87910f5b04ac570812e8f230224045819b1f7e047c3cf40939952024a38dc40d0e3613720dbc0cb011a022c5504011802200bc0db817a866b088c17641b7a34a1fa459087930f5a032c06181f5003600ac09780890116066c3cc81b70f7a0bc43e7879103b237b419a8f9c8f7b1ef495188188f5b1f04415870f102d06de06580c303ea0224045801b005604bc0cd87991e4e1f3c0db87ca8f4709ec13c8fc88f2700440178813079e1bac0bd46fd8b4e0b7c2f243578c2a4a62048c6171a99004604883bf103a004403a8356877f32a43fe4357900a204c06680cb19520d5c0168247011a022c19382610f46088c3c99255077e142c2e88d5d0dfa443426c87290f592016402881d8122204c3f4c32703191e8e3d187e8900f00ec2c98da10fcb1b6c33a4091802202444094389a15e0514821423d82823f72048c091071208f4065802b0272030c00d808b025207bc03a87e50282052c80147e598563e723d1c34d0fc91e4e84e855b21190e261c4823d9bf60244065802b02721e4c91f862104790ee617883b8847b006c015812f019a1744046823d100d1e4e06592c08713024406580c303de0e22048c0cd0196022c92f809100fd0e263cc801b005604a4046808901161e4c42a83890f461fa40668089005a075478580d900762fc42aa855b048e3eba3d1c0cb00560ca409c8fd08e53207413488708dfb1bf42ac855721e91bf68a0855b21ed03fe2ad8ef88023004407f87a3102503fe00886fd01fe1ca46eb825b11051ca612b825b0e522e9c4094729819a030c39482ed0b461534441c5ff24aa204a39ec61923f91ca60458e4505ce024c1a48345276e1f8444988990c32227a37ec011019a032c045873d06921ca437e8ca911063f04301925f112e1f8444986191b09220e06680cb06bd21ce306854e90d342247b248559e7e34ea37ec0891e921bf2394c73d0022187406680cb011614ac39486fd1f82180c9a8939c909f33044278e3d04ee3902427c27904f63a8a39ec81300221cf43d180ff81fe2012405c5a30bc903fe06685d1005a091c07f8fa28f47033497087a10b46173207fc55b01fd1e8629586210aea4d7493b473d90261cf43d1834d0f42022440382691eae449413e90d904b244aa3d0cba70e521e8495187a88f474e043f2473d8e7a1fa23cdc2530ae91cf604493811e92024a394c0891e9101fe71f8e448023004403f88128dfb0334065809306ad1bee30190c280ff030c00d807d00fe0c9c37c407f8036030c03e807f0df31004907407f805601fc3a48e3480ff0ca4129807f0036030c03e83d90ba6032c0f78799003600ac09487930112022c6f68d0b1a76156c91485910db61ab2377c2771e251046786853d1e310efe046808b0c0213ba03fc08d01161bbc300807f09de3a0a03fc0cb0dde03340168621048e172404586031f820d1c30080c3011a006c278807f241e1044193807d0df2114c4028d5d077e1bec20688690af621ca37dc8830af6225237cc08b019618842e48089005630243a4819b0f32201440580890116066c2bd85bb1f5a1e6a03fc0c3003618b403f863500f91bbe91f80c300361056200807c877f213c2bd885480ff10049de4011802201fc3d142a5819a174207fc0cd0ba203340168247011a3ad407f8ebd0aae22320b1cd291cd501fe40380cd005a091c2e8807f01fe156c40240ff9d56165c75e407f819a00b4123808d1aae2012008c0cd0196022c008807f0123180c7e0407f80220334065808b00fe02442b7407f80fe03342e640918c1a3f0203fc0911d0601fc00887a3019a032c00d802d06620d846fb8ca9234a222c11a84971d51024600880cd0196023404584ef0c1e3f0203fc0110aaa1e8c065808d011200bc00d808b00fe36cc71c8e771d06135428484ef0c02182c2b780911ce60f0422f8cd481230e1422383dd0856382c1e5407f9b6615543d1808d005e006c0458e631cf639dc26c844d070a01fc20a86f9261a0f2c1ec83dd078239ca03fc08d1cee022471c802f003610a421583c31ce500463d1806b011a022403f802f0036022c4098db31ce21ca45fa80ff1cc638e47358e7b1cee13642268385002216f420a8e7f085210ac7d08e7307f60efa008c2a509b20ccc37e86fb016a1ad4349815919de058c04880110e7903fe0c68db31ce21554044802b0116125c7258e851d8a0ccc1528ea10dde4cc495d8d2101fe3aa40c08187243e397a750c08d1dfa0e14223802f00360f2c1ec83dd07823baa738c7291ce2125c77247298c421ca428b923e9c8b4e0460d80929c7f022c1a184109953022c6544cc19c7e3a8413e8ebe8f473eac3d18cc11c8a1304741c0cb0a15391606680cb0116183c7e0808b1d063b0c77083471c8933060458e83011a3302722c33310491e8e31092550c42469419387a30aaa022c7418ec3019a032c00d802d1d6615d40ff92290c1a1a9c9988e451d4a08d413a83450e7a499a722cec303fe022c74180891c8a0334065827b24f61cf419692668f473b0c044824f04963b241478ea504ee1e8a7d5cfab1009) (ReplayFast.packedGroup 6 0x6a407d8f0a80cf05fc79080bf1e1200cc033808702073c742738d7880cf02d47878bc31e0e019c17493111aca040c78840b582fe3c840b28f11056e3c9404282e9055e3c4c6c28bc31e0e019c15a8f17036a056405a823f001e142a11fc0bf1e12342c78d84d509ce16f478e41af8aaa091a05fc1af017e3c4a0d7c23f1e4a2f0c78380250056003c15982a682ff342c78d8bc3092e3c1a05fc0bf02cb2f0c78380250056003c69d40bf9b0a08fc792817f1e1e2f0c78381af1a163c6c17480f900660ae478b8f1106661a4405f8165088e13546bc8f1c847f08fc7898d85092908fe35b8d0b1e3605fc7878bc31e0e06bc07c800f05623c4478b8333092e124c11f8f211e3e1a9c95d8bcb02c91ade61284959a163c6c2278bc31e0e06bc174808302fe3c3c2af875082ff00c4694817f1b0a3c4c135c2af048d05fe694817f17863c1c0d780831a163c6c174826b1e4a3c541298f231c6e155c24a426b9a5200c44e8417f9a163c6c018844f13a23c9205fcd0b1e362f0c7838083035e03e417484931e3e125c7908067131602fc9d192bb144a0ccc35b818104d60d8c0bf8f0a9a5305546858bc31e0e0094015800f1a520adc69dc41101a934a652981570ade182c08b469b8d363c3a685c033079e08665e18f07043238dc1fa8d3e800300043a84219801a0fe410c8f0a998336a478746918d2235940ff8238984b0094015800f26e12f0e00792ce96a315942b68610882303d407883c59e16051471b42e9878a0ba479282a11bd90ba61e28299004a00ac00780d51e220a6c78982e91a76342a174c2e90b950f166128f0e854f330406a8e3701e637fa138c2b301a908660a38f1e801f003c78982a7178638da007cf23054e38dc0068f0b1bf63c3c0d2829d01c608641ec840107ee3c7c78d855b001e113479081cb09263c1a10cc0c71bf63c3c14e8f23054e38dc100807d00a6104401080391e1a07ec1e282710d4e1a8410c881984ee3c421e2c5550ab6480c78d42a79e460f1406f8f0b037a3c1c0e08f21092e3c6c0708f13018e0a9c40c8f2507ea14742f0846e878b2d446fd8f0f034a34a478d855b07ca003c15483c51e2d34a66fd8f0f16a206947028f1d010e382c6948e411e2d392e1e78e45806604ea720c2a90ea238f62aa83d49c170fd440c4b5196a23c842268f1b08923c74702ce0d10312d460e581c116a137ee0d28e051e1600340de81bb038206fc71b8d3f1e123c8478b82a701063c9478a824f04963c8c7898f0d01c20a7c6fd4e059c0a06940a282a71032037c7838f251e2a07240e181cb0496093c78b8f091e423c8c7868f13053e020c6fdc03f1bf63c6c1f2844d0cdd37ee2b58ab89b0b038c0708f0b001a38da1e2c1c9039a0f1478348199e3e34fc0a881bd1e150a9e40c82a71e4520662288e391e42072c69f42a7854e3c3c40c8f07028a3c2c0e081bf1e42190c78b4819855606940de8f0b01be382c40c42a780ca06946fd82a71a523c1c78b81c3037a3c24785808301be1bd478a86bb1b0938e6227844b1e363c74706c3f50d49382e1ec83e507d63c6c4748f189bf737ec0df8f0b028a381634d8e369bf71a6c6fd4dff828a3c2a6fdce371e2e051478581c10c863c826f6cf131b53093c78a4d85849e3c4c1b285d5059934a60df8d28854f0a9c7884d2983922d466948f0a8de70adc2e5400d8d360032377c2b704051a6e1298f14801b3c8c0768f0f001a3c7c34d86f31e360fe491380531e22008401c8f0d082207fc37746f3801a3c7c5a88f210d363c647878f230ab60f741c0844d07961bcc94d92291e2100367918d851e360044076806d1b52034c249800c9b0b0fdc6c24da997da080c78384911e4136167878f1103fe3c8c10080ed00a601f47868411004200e4377c3d30aaa48a435386a11e2a086412d86ee9acf0f641f583d307163c626acc021079d34ee69d80f11c6d34ee0fe82130ad63c6c791855501ae00fc1f2807717e219b478e80f70d423c4c13b821919861042694c1451e0d25a60a289689a173c541258f0c998301b407780d498d306ac14f86f4984b0a8c7884b51984a03b428c8b51080211bc4a584d09857156c7914bf59e262f0e12d8f149707156c13842c984ee0b225b7c6a51e352c5e042927e9033156400088188fbb096478a400da59e3c1a000c001001a1f72510c1c10a3614224b4c1391e0d24ae1258f148d830694967435d86ba0d940d586c0917716946e2489f897a36a23ecc5a705be3e2a00ac0150fb12256519834d1441224e51a834d14452236495892c91173c0c1324883a1663a3c0a4900e90fb05240a781511f0921c6438827b04ee3cba438cf2b04f2407a432c969170521561c08d1e90732dbc5e1482b9c6638242af8d62904301841e1443980b6187421c481d80be04c221cc38d087107e630e801f03f120661558dfe902f32dc7028e029027204c2ac855b1c19204e6b385571ab1201621b932e8ffb016c72e47cf868a07141a047cb91fe048445d47c187ca201a26ec47518d213723dec8bd0e45141e1a68a1e836f141c0db80d48227044c0bb47ad81e21aca19ec1d706791e4e077879180aa01f2330c2e704c90cd619a82628a8311cc58b415b84d20234044808b012e3d6479c840d02b620820cdc22b27a901fe6fb8094802301fc3b091e1002101fe33080108047)) (q (ReplayFast.packedGroup 6 0x16de11585b684730aa411c4ca381ba32d254ec1c115392dee2d18b7a8e63182c39848d58a6e2352187c537061d325e223921093930fd44e445858bee1612615c56b0de502fe07b80be80ff31bc03f4b899712393a558c03b1b411ade0cc86b68e5310043d644f58bfa18142e485750c6e48d466a8002846f06fc07a8637057213d43438165002238640458ceb240a38b426c8639255e36b411b87291b110d466ea863706a11cc623d8ab0889f113c3984c2581c22fc240dc01d1035295e0a18a569117222c1314bfd87ee1eb242ac3dd10a916162ff860d0c0a1612370c6e106d12fd627c90ea979f2c7404a4bcb8b7625025e1c2e503ce0df25d8c4f721d52e8e310927704963ef25b7c2b70b992d1e67a8c8686cf16241b34b398c4214ac93b935d261d2cd6498874c963b16b47aa4b178c3a4752553c47312b3185c4ac4663823e198c7034a9b8c2a139a512c4c5183d171610e85c494430adc13146a7a7160da2350cd9d08d519464b4834087130e245e785bf17a10e262da85bb17990bd61c48ece823742e482881451db901a62d4841d07661112003c1fb00d209f402280810d4e001c9a186a10ca2027c10b82f502363c9a3a5c4cd08be133a2ebc74b0bad27b625584a5095e2c724e4c51d0ec921c602f83c0909b21344388f2c938703cc0fa49c180be48dc097498ba14a409c0a28eac92d30ad4123492b838a0d7a0ffc1ff176118ce192831b0c0618ca481c2490bc923de24f8ce68d9f0d3436748e185b20de246fc2e506f922fe0cf81cd0572142c0b88360917705140a38e489107047409088e090e70ed470f417782ee05f40e384e890b7017c98283c0909b023c438901d04fa40ca424cac7079d20ce00f8031025520660648a9a900700c401a93c50e060f023eec9c90f9727041d489c28f03049c09288488ea30c6469647478e92041c0cf47438f96047c08e89e88de3039c05846dd889234c2360c05d00b2068235bc0e7015b015c05646ada76e0c7234dc2ff0275161656383d28ac3187c92a83130c21003e007905f0ac2162c2c28bc08ac3417c2b08bc88a0314044fe45618a6e417c2b046918b4e22ea2e2cc5f0a9d16f6093800c8a8f151c5b38c5f195a4f0a2dbc87324d114162a7860d063d139e0ea924889c316b414b44bd823e048445b4495892a047c09088be892b240c08e89ec883312f447b4411811a35a207dc0fb1ec23d4413b8f5c878b13e45cf434b89f22e8a197d3b3065e3e340a78e6e865f05240a18e56865b09a41e4912c85d30b8c1ba42c98b4e16b423542a7881a343c27042a385462c5a139cccd110509c617f8125194508fe0e68508847703ac0554219948219120b2c2b91ad90576096879682b3014455340fb81f644a413d90e081f709f413c90dc817f0acc2f082ec80cf10dc4268cb8801f2cd464b8b39168d003617d831e80032f0c7838411000100161ec86a4800308ec0028f1b00020594787829d001a38dc6c280651e463c44042800f26222c5c376855517ce0f4478c400f80ce001478d8073001e3c8c00880d5057203ea033c219000a3c6c71e80bf1e3a3c940078219047e3c442cb81651e1e07fc11d8001053a019c91486a70d5a4cc470086dd04e6171419685d308d610a420c84d502ba056211fc0bf1e3a021c11f80051e36086471e423f847600040b28f0f053a36143a840fb81f63c5a10cc00504323c6a05fc0051e361d4c0b2800f001a38dc033823f241202fa11fc00516dd08ee0068e37178634fc5e18f07000a3c6c039800d1c6e003c71c8f25047e3c842248f1d07ea4b7466781450b8e08ec785423f97863c1c0068a2107890016033800f000a02f409c823e800b003471b80011b0a0594787829d18560014791423f80020594787829d001a38dc6c28f07047e155479180050e8e113478e8f21078a146c2498f431e3e0684102423f9e0e00040b28f0f053a003471b8f230ab6200c3a387431e3a3c841e2851b1e2248a495f866b17ce34fc78c83fb086611a20bfc08500ca00fc13b81fd00ee19ac33992d725b209bc9cb8013058e0d2c2db86f482cb059478882b71e4a00046c2800d1c6e3c8c2ea892b1e1a20cc00985970d7e3c743768cc317ce3c620b2c0711e46003c00880d480270a6c16440019e263c8c66080010022003c2ac855b1e4a3c6c159885a800300040068e3700de019c0078d3f12d23c547858373258100060098f250022003471b800f02fe08fc7878573055603540b282b11e2e09c45e18f071a7e06d471c800084e3003471b83eb07da3c645fe8f1e847f004400786f082ff33040098f25001a38dc1558f1102ca48a495f866b02fe3c6c227800482ff003471b8d67001a38dc03b804117863c6469f838b07e20f4a002c3e50009004e008800f016900365fa87dd001a3c94786869b1e4636140fd881911bd0036791801100da03c400780d51b0a0af40068f0b056e0ae47878f111e2e0d943ee8f0d0f02004c19741659c6e2f0c06f8f0b1b0a3c4c0078f1506e64b0469f4159a4ca3c22081c3e51a3d03ee0da86c11e0d02fe09c8d3e816b03dc13840678066342c78d80bf1e12019c226844702063c82033c0b51e1e05fc7908d0b1e362f0c783800f09263c7c0338d85184a3c4c28b82b30a0a3c94788855f245249cc11f40679a163c6c5e18f0709263c7c0bf8f2100ce) (q (ReplayFast.packedGroup 6 0x33c013849d19b9009e0138019005201b41e1868700de44ec5604071899a09ca036c0cf00320094037812f064601c403687e280df033c2a0828d05b6031400c8073270601cc03780270a821a1c22181a280e701bc3af80cf0a8207ac0398887099a178a039c0cf00e61502037c541019e187c037807383d61f7a037c06d00de199c7ad8c62804f1d7c067828d05ce01cc036802704aa100c24e85b7271e387c3b0406f80de01b464c8c5d02962fa22dbc75f051a009c00c8025019e0c8c097854105b6031422980af136d009e039875f00da009c201849d019e16dc3b0c28d019e0b9c15e880f0ffe20242c38766804f0064012812f0ebe150414680cf05b60b9c038806d004e098411a90a903d62cb23afc28d019e0b9c6b28541108e1dcc06781eb0fd5150640785410f7212c44304541901e0a3406783230ebe0c840388073063a1bec10988870a821ffc436880085570aac428475f804a006409541ad870206b22f1c68700e601b42018ac1126d150611580cf05ce178c2a088270bc715f42c3888e8a83033c173822b11090a36407806d00e2097c3af87850f621f7c3f9875f08a600643c28025025e12740678687018a15044db80af051a19042f985e28a8347743b086310f1e15022f1c75f08a61a1c03980710c8217dc30e85750fde1ffc2f188008f631f7c039806d080601c412f80290032114c1e1861d0a923a5a3c2c0cf00e201b419182628ebf211c3af8773819e018c90983230f621f0a3afc07100da098a333c145027e2f92331d213019e0314039806f00da009400c812f24f21f7c854832f024207ac102875e8bbb129486844c3909e2b340a4884c81a34afc3358b30819f033c636880f0bba033c0688666876b127466443358c2e198a068c3270fcd033e067887b01a22002067c0d10cce0ed4067845f0bb9033e0688063019e0314039807100de1fec0fa8335108e333442084c30ae6405486585b1092e3ba219ac7fb01a201cc038802908aa1dcc2b984210bc2033c06281f50ff60344031833503ba12ac039806d1d6e3a6486590cf215a111c5ad4773866a22442618772876b018c355884108be0c9c3ef40d1905a0ed43ff80d10aaa173c3c2807100de1efc41784932062157c840482f80e601c4037806d1dee052481447858af620221dac30900e601b42ee8403076a218c30b839f094a47921dac5dd105a01b403880c501a201cc20183b508da10bc2ff8dd705da097c30e8784905b177422f8b26905337ec82d48278b0221fa270c0a909c11f8e11582608f0b1a1c039806d0052006420184530c8215241e1475f9f1a3f8424b8fe48ccf199c067806f00da009400c812f065e4b043cb46678cce1fca384c2fb0f09199e33390a902321a9e3848e068ccf1d7c40786a702321d7c3f98d670cce4772353c1d10ebe0cd4037806d065e29bc24e880f0d4e1f8a3f5c06f00da133c13946678cce15023f3c4c70fbd1f162918473074e3b9a3afc5dd0c5318d459445dd80c61faa19ac8270bba20f43af80d1018a01c403683350f8917763af85dd106e18d43ef45dd907a20d4314882f0b021d7c06880c500e201b43e2826304260af41768227105a3034396874d0bb918a641e88350ebe0344062807300e201b42b987c50b62098c15e82ed0742088c41687e70c5220da3f3c6eb0fbd18a62c386288f8b1d7c5a047bf80e601c46ad475f8fce1efc7208829106e47743af91e30f8a1efc7208829106e39244178e410ba621ee06885cd10f539262e980d100de15542dd85810b9e392424b90809c9301cc8e249df9bf641623e2d2d10f8a1912414c5d3104e034403980710dd6131c41785cf0b7646fc88d855b23a51efe72085d3104e0344039806f105220dc37587bf105e173c247849113bd20a625188288f8b16c443d882e8f7f390441386eb105e4b443c18631064e20a43e287be9c8320d441ec7e708be209a3f3c7fb09f21f9c41e48ef80be23ba71ec389234538e61da8fa69c6f48fc2ff854e9c5f468c8cb85972271387670e91809c5b46dc24b90769c3b45d424b904e966f2cdc5e3931917a1386604592888fbb1f744f383a313b127c627c84fd13e1382e74d8e249c0b16a493b4185a16a3da40c2909a8bcf16d42f34e018c2a185c5c74dff892612448aa4dfb9bf6125c24891909bf7464c24991989bdb0f340ab4dd59baa41a4224906c9bab1134223907495cb11e45724dad8c6e184423ec47d08f600da6d4c5b52339368686a90cd0abe42aa6ced1df177a127c5cd423d847a3b3a5c1c077156200f4000417582ea11f408b433f83f62e0a089c1c5067e044a6c4c0e1214e2f9a428c0d910a13616063846e9af301b40288e1c9adb085442f4d6980023f5c13c8fda9acf12942588a668f471e8c00049899312263c2bd89829acb03dc2374b33896212ac59942318b5608c410f8cac9a7f0c8c58a47798ef24a2a69dc48f09224152698c6030c1a15c2694c22705be320c5fc82969a1f39640a48f8e9a17022414742318462152a094c02b025125062da89408463317c11885529187230c1a688c499eb36740f7851e99d7243c2c4891499cf38bc08f811d13dd333e1a6899096033f0c5529018958716fc39946a78d4e4772370cb010dc22b0a666c06320110da65de91ed1229060e0c1836899830d3419c4cb581ea0592370c1dd0dc1) (ReplayFast.packedGroup 6 0x1c2c2ca84cf14223974389858915091c4e53388d10e262a12385c595099e0c8c5a48845131e21845654595864a1c2c2ca818d0b922cf48c18325031a2e9c4b5ca450af6290a2cac70b064a46945d3896b08e6165455388cc92d7172452f85890b6a460a389c11f0e2522a655a826912d51c2e3858a488e270e9c4548f3c8e17233c53287130e161bfc1928ba724aa180c18d821324562a0a592caa7170d177666c87830c621772478c8f1154e2c92727c26912e135966b292ed06f90d2e27e834a9237185448d41f786360c7402e81f697232a9c5cc4025972200945c54e0fa2ee441c2ad918294230e245084bcd968a2f4459b85831cba2f32488ce4f064117ae30b86c30dfe0e9c29f85eb0eb9243648680251221060e660818304cd12067078f97023212025a5c089052912a62548b4a9cc703f40ff46b985de1ae2572c47315c9397e2928ee69c0310742774af582761e5a508c5c922fd1e162d1920684e3168c118c2330f0908be1178271046122de0ea88b691cb04ec967810f14211ee647281d526362bd2015c02b0f71283e30c8a0e8fab00b43ea4dc98c163722381cac10e052a7607a8a9c941700cc5054ac18a5a2b02309c6131c0131f631e829486d718641b5417f853605fa634c3e518f91f5600f87d481c7038c634435d81c60d726e4c39b200d241e2588dc88cb3021c32c480389b6200a472c8e503ba241a45bc1dd116d23ee25488fa9cbb0c8c295822b085a221c727c05f129d33ce26d813b05fe0c725a4c2db0646088c6798b4886631f3c19840a38b5a028c8d74e49873a18042ba49618f9e2582720c05f0785387e331819c969309945ef87f8963f1f1c1738b49163d386642086a886630cc41a04e0584860842240c39f090133ce2d68cf29b8314c41e683af08f63702447c0c7111d36b619187de9ab7183417e82ff0dca10b26acc107025d34a64f98d07850e341a681c3fb1de933ce1118cd385b60a42666c4a9094627922beca830afa2a2265ac4a3171932b6300860b2739327e82181491d9d31b691e86230211224627c889098bf3b3c857814b1fb9314e1fb92de82e705cc62984ed0c1e2b42629c17309dd1ee6019801d0f71311e008822b0f090f1627e83c498034cbc6618402883310642be889e82eb0c0c0ba4bed85ce2fae13282631e060ad41ba4b5b974a08a410d8b5a974b0c6c19081270ec12d6e013876106392d661e6802696930b9c3e3837d037e0d842e38245174924ae06480c703ce0d843e148819d3629aa3f5c2fb110224ac1a2470185fa1faa218c70108612b3e2d58ace968f169c69447e38fc60a42567c4e1052e029456740e781ce0a4a5a0c1c70a112cee0b78360965b08ac7024b29825a0002593c7a7136d2c8e6ac807c963f0d8457fc0c9048a17c2577c1eb01292b86159826295830ecc7d34abf821204aa4f9c05900ba068a4f5c52b1f7a0e2c98749e38dca153a4eec2db26510876116821d006d261e6968af10a9d178e1bb85e30a3d2616064846c92bb075447347e3a6c60a4a227d0a12376471c88b915b228a4744679844e85d327343f182e888bb117406a4951a47a042249bc2df24e2169c31b88f313b9249e31c85b691c34bf42a1489189fa2e72447c1e102d637123e4d305025a282c0b587c8910b118c06a487f804e068a43dc20104bd21b62d8926a90c7073406a486184d244ba428c40d124d21268fc8d032725211e27c92531c0d07b60f688de908b0bec9198323108308a441fc34514de20f6083812a90770c245254765993e16943b248379c52129c41ac1bf24da07c2419c0a9033d033e0678a4a905f1e0c66c47df83d631bc3ef8ef4905b276c51446878d0e0a3a16ec2d105ba0352413cb491d0e428c0a4900a80c7018c0d0480f99a642b2404c261101209723c9c2610f260972404c0ef00f9200e68d8c1090033e4c42447ff856628823fdd0b71db6051482747f3838a06fc62d8441033d1fbe0e293848fd720cc18f464f85ca193a00cc0191c311f9e00c8dac88fb006423e4231803208c23f1c01919691f7e00c8b46884f00642134411803210423eac01910051e0600c87808f87006447040b5803202d20b2c01902c91efe00c8c5e836f00640db464f8032193a3dcc01927711ec600c8bea8f2b00645ac45478032151a3c7c01915dd1e1600c89f2897f006425f477380322b823b3c01912a11d8600c89e2883f006420f475f8032257222bc01908ad199600c86648e07006438146e5803232b2343c0191801198e00c8c528c6700645f64629803226122f1c019130d0b6600c82d881ab006406a45c58032479a01bc019006d16de938830e86af10341ab4541963a2352221c019015233e45ac81a0819f033c22187d51645033e067844289c710141ab444388862c7a240c0a909ca068420284e28887311c59d428d8c3e2a4a067c587272103162d680a9052901ce5928481167501be372851480db00642e2406395fe068a014c1990259009e00c812713d5006603180cf004e00a4192801906422c9c31984c7093a04643ce883a8053009c0678329004e033c66e80270fce198a00cc0cf004e0ca400c40258af62afa00cc0190c52009a00cc0290426033c01380250032198c5938063107611cc036873721520d24095818d10822c545d3884516f220fa036c83b019e07ac4ac87948053)))) (q (q (ReplayFast.packedGroup 6 0x24c10d88ab004e211c024831704520c8c30f81530c6e198423e88f117ae0dec47a823f0c463e942744153864633cc455812500e2088c049821b004e06044238049062e0464115802507b20d8c30f850305ee337474d862309ba0dd44b48a6d11b600245638fa5089e07440cc82ab02a617d68ad91c71efa47442fa914482a7290446f862702a61da2227c503089e237c8be44dd99ba3a6c281868c85ef0c8c45580710446024c10d8027108e012408c822b0426009424e84cd24aa23d45a483750c0217fc0e883ff07f20d241ce840505ee13745518b0089bb29dc26e42f78696284417b8a7a9603224467144dd96fe2e7444884dc9547338c5bc83c494ef2de45cf8b81078a1372508c6150c2e2e32478c50909d5211e191818d1d3604641848846915701c4114812b020e012418b8323068a2ad2447ca4122f51cde131856d08051a361a5917a8ab30ea45cd44f197020e1c5bb441182d213c2024c3bf00e2012401282d504ae08ac11183230c3e33cc2088cdd1d361a342ac82728cc311ec0b58e01111d15660f085da88230efc02482e505aa0c8c26692550c02104406a81e113fa073439b4411864601c40128049099a49542fe822304560b5467983bf0c3e19842ed832300e21334281822b031a095c0f084110ab1218621d839c8cc30c8c0388049099a49542fe8cf3077e0b5412b822b0446187c3308641094e0092330c32303c21fea208c8df165501260248661064610440c6817a882301c402483bf0cc2199419182230456206c17282d504ae187c2668e9b0d1a2c2c4308107021613bc6f4841104e5218674d84cd246a140c1848a8f14823a3a278c35520f901260388661045608a49c68257004a187c2788403078610cc21e80490c8113c603884f1018208fc9c4455986962caa278c32300e20efc33084cd031a127433281070216088c115881b2416401c2788e1d0ab2074443088df11e229d44558a5e91e318542bd8ed314ed237e46f84f914e9237e2bd83c490c30d2c541861524c229ea2acc24904ae2cac2ac83c48cc301c411480330255176e32084a788ae16ba10cc30907120862207c86111be176a038c3230d520c6c17e8071094e0b9c71481bf04ba2c7c4b440718cc20c8c1908071081e1384742440f86462842038c6610c3e0c8c190831b0c12180c30682fd077e01c46bc802500f6183c3548aa304ba103c478824712d2034c1bd850917ae13aa478c2451b82223c06a440f8646198418d860324aa3a6c266807111e20c8c354861f06420c6c30486030c1a0bf41df8d79004a49541e6815716760c241bd840f159a24fa551c3230cc228463548ab48433290410c87830f1222f438f8511176d19860128323063601c430f83210c12180c30682fd077e35e43309255099a3a6c1848a10908f299c4238a7c91e33a6c26685c90a0623c2465c5c9119523c6184838914824742465d1d31b4a0e22330c3cd1d0501c6191866106460994012832306360efc16a8071174a19fc3019255079a133420183af1ae901c601283230636180c92a83bf00e207446ad86131d360c247698b25119501c61918cf300e1237e3a688bd150921be029807d00a20c8211ec23d2085135e4c18589131d0126001868909ae0924024467f8636098417e82468cef18e49b4868316764b8a0d4c1a7035219dc979867e8ecb2c040a58c9a896b12d46b891ab11e1131625d84c5120912b625685df897625c2192d0c520ca3bb2144cf5f1ce100960128323051239ec190402586460a2401281272696237c03e4289804a323469f8325099607ac9948c87051229bc9d7819c851300942ef8c8d1a7e0c9426581270eca0c5c643932905620a240cb834524aa17f41b087f311c50a260128c8d1a7e0a2419284cb2652321c1588c6f03d6067c0e2841e8ecb0c94643932903d61aa418d860911c64ebc437819e8513009469f83250eca2a8c5d3828895474ca40f583211a5226da144c025024e34fc3b28325190e4ca40f585df0c3e3594683819f038a2a8c14485ae9acb0c94643932903d61aa418d860911c60a2c9d7819e9a7f133c64648bb9e6e22ec7a545058a9e1414297852d004d32360128dad0ecb177c1918d648bbf177c0128d3f0995177e0128c8d0646235c3468dbd0c3e1f7c54a85df0eca0df2747d1c723a2165c8a24aa5954a39f2743c53304210ba617491f090c321845954b5d89fa2d7221ac3d5086a0e72599c4af16653a161be86b7051d2cfe59f92a49d07094437d4e7b84ae3d7c1be4e738c020e72155ca8d1ce605248238f3105564142739cf6722e60aac8bf4a8da20605248134559951a15642ad9176951b43fc2ab910681ff03fc75985571d7923d6192837c804b009454688f5094e0c8c738d34b06412f3602f8abe951b009447a8259121b3d7c63248f5864623d40128e2905ce211413182b525e123d6253802485d337dc17440ff8ab203fa2cacb9907462dc2012c595064623d401284cf121900962ca832311ea49540c68ba70c060c6c1098024921b2f348be4025951a0094553890c979b0c245e6459586121652737c033004204aa735c94f0641397617d800d17670d1402f883c96770ae459d4b4984c62cf64b48374956b0df441a837491e335c4912486189fa2eca389c5b50bad1c2e306839c8b2b165424e8c8d11ad16562ca88f10646) (q (ReplayFast.packedGroup 6 0x1f6409986031f3e4e742e442f780460bdc18d831d04560464454920f0b621f9a454c5b106b212744438845110e49aa422c6151089221e3ce88468fcf184c1848886877f008401a808d0fce108a17bc0ab011a2d6c1c6861f0c120bdc1df8c570f6b11b403d8402877f02ac0468b5b05ee0e3401189ed077e11a407884b4877f0d641df476995a2142234fc573017e098a326c0f705d9189e2da8b9a8ac30944698453b801e38f226fc4c91d36140c5209198897322544d888470972162c1d3848d0e1a1da4313447782de02d210bc4df0ac22e3a0c2d0e9230e14f48cd4045861202044d88359060e0c6c87382ef0a76011413d81fd030a1ed410b869f0efe11dc326488f861218541c48887936249aa25cc9b10972211e516834d1435211630b8d7311522e2a135c26504d60982420c309151520fe5cc884316e120de52086488b2b461c89b859509be22a42b0c3a3074e2daa26fc3a5074e2d4a1bdc7b704d220920c2c56112e102ae26f837b015618d40c282230fe239ac03c802306b20c244d884db0452129e28e82f4830b0dec055845f0046061411584a70c260c2492387830bc622244a688359a9a24d22f1c5e319b22e4448945e397362a9c48a44a7918622544d884b1174220da207c309055f17242f14229993e45820c2c02306f639ac03c801b015609941308219055e1712055c835045202ac17d883e8157221c420837b106a1ab4111802306b208a40f9812b1cde136c41e810b094e483c23180ab030a100417a4185830a140c22a9374830b13ac461920f093a07cc0c288c3154e103a253c22b045204ac085883d0046084c25384eb09e60d6442291f703e6211a422c88f1156129453244a786b2140c2538845115612ac53d48df8c2a0d8402491f69157225444985230af60d82447c8c3112a224c29183610af620da443c7e91081211644a88c3117a1c8c4224841910e0bec4208834910f20d4111802306b208ac0f984cd064609cc74d8257138a28b455388c490c32e6c6708bbc906b0dec190831b106a39aa423c6150f7233fa422caa723de297241bcaa714c920d603c802303e6136c17b827290373a6c8b04411a15e051c821437b88220dea3bec597166d0dee26f837a8d3704ac08383448d2b034c10c888a8d1b098c57f865086f71a3418e837b0d360cba346c37b00460d643468ba7045624446419221061217244d8838911ae4672346ce6f06f621c4907883b1cde0dec330467fa32a44dc2cb919c8cc30f3c25a45619732360c55b44dda30e3b8c1f5919a86f70dec28e84dc86f70dec190831d0c1e1824301860d0ac2133a207c97b14590dee26787e909b62e9c0118359081e0d641bd45f59362178e1c4916689bb137426fc2fb1c31137626580230612483c74d8359136245821bdc2f506f61fea253d1650092458a227c62109a11046078886e881f20b417a43bf905a45821bdc8930afe22521b0c61526710c8e40d813a8433034c06382ec83ef346c9d383468227491c3c18cd923ee13e45dd41098b6a2f1a049cce1176d012646f834a8047008c012845f0091008e1918049004a187c01188870fe20c74304807188a6137a011c0230456088c191804903da009430f83bf01264ca416a825700e210442538f5480e30b140384093908a012419180230126095c1ba837d037e0d849a7822b004a18d4114812b0c3e31b402483230046024c12b837506fa07b41df816518a60092049c845004608a4095810706460c5c049837506fa06fc7e082b504c5024e02483bf0646009416a80930432178a049c0230452012411583230126009431a86230256187c184923d0b920e2434a81088127008c114804902560c8c18b81f701260dc405d81cd1bd20124012832304920af4115849d0c6a48242d8837a812714749c4402380920094191861f24661aa430486030c1a024c55f807900460c8c1324023804a012419186a90046044c20783710bc5103e16a802306ee08660f285c482270c8c02486a9004a187c919860d0c0618240498abf00f20b5415e821902260dc405d81cd0cfe0c8c67986a9246600940118d5b0c0649541fa849d0c1e055c2d884eb06f7307c20742198646012428e8376812707b499482db00e3321c99481eb0c8202ec0e2819f08823712024c025064601c4111822900920c74537860324aa024c22a82e718ca1f1c41b81e103ce0d2458f80af17da100474d830915a62fd44be4093804a0c8c024831d0c06495417f80710446024c11487610c1a18243078a6f0436187c6798219047e13744b4837b099a17d4131807b07ee113c274841d08d9113e53693c900c619041d7886086f70864191804914de01c46798835156a095c3cb4219864601246798025063a180c92a80710446024c11487610432133426e85c90bea0dec0f081e701aa0aec126832e84330c8c0248cf3004a0c74301925505fe01c4111809304521d843078a6f0456113c26e85f506f607445aa80c109d63a6c10c45f584ae0cba26ec60d0c060f349ce444f8646012418e82f78c06495426641538a06223a024c071062e088c10d802506460d8c30f8093009211541738c650f8e1adc0df81530302009c04a892b03260d8458f823f02ca4d3c5f6840119ba3a6c3118fa5154217d4155c3091481054e19180490efa1f1a024c071044622ac04a80710446) (ReplayFast.packedGroup 6 0x20b430b87c4847b03142e4802306120d642fa415f908e225441683a70911031e05780c724c9031605580230fd2031465482fb0d5229bc5ad84db10ae1fac064824502b215cc1e684cf00a609ca0acccd50681031601187e90156057c062802306b21fa430f8309136208f41e38395079a0d4446b84cf160e056211ec023008a1fa418480c5063604cc620832305120bdc4d88359047a0c5c4a68889126a0b048a44317a0b2146c6fd423d86b2104411e42898046031409980ab06360bdc02287e9063a3104191830913620a241ac861f0e520c5a190c79d17350c5e017865704c6091417a81e30bb50bde1248573051b2f6c2b4428986b2133c3d68228818b1fa40558023018a057e5ad80bf819a0c242e680be818b0bfc09d87e90046057c190822b018a0f3446b84cf065e095c144823c818b057c19087e90df60934062415f804200bc17f813b05fa183402287e90156008c18b828d07160f3421688d7099e20240af82450cc608f42b08272851b055c5b786fa847b0d644e2835922fa45844d888950b0e28e2024c5cd009105661ac830913622a3c6d48a90818b008c18489b105fe04ec1ac823c808b02ac02282fb02660252022c0ab004601140ac40bf802202341ac8897136238ba024c359112e1edc4128899136233f2022c0490fb20124062828d015602fc231802305ee01149079255093a1804301831b063a04641ac88450f3a00cc09d802f06b247dc27989bd13fa07d406a84270576093417a428d87621e12022c02306b202fc062804905ee0d2c1848463108a2a14022839f071a0e2c1d78d9124d62a2c29186c30dfe14fc2a18557231e44d47b7859704f62632022c023017e0124062830906b20bdc1a5846306fe008422a8359108a2a14057926b051a2a2c29186c30dfe29641d4853f2266150c7b6821300890d2e01983cd1bda15cc18d824d0276133411442f780460c244d8920f24aa127430187750639031602487d9004602ac02492cb021a20ec05f830913620d64062839f07160e4417b8613150a2a2c291857f1be10bde019857302ae15bc18d844f049a04ec11440c580460c241ac8785259620ec4d88a851d3613248c380c5226d0a365cc85bf172903161d384de809302fc011828d05ee2b04024839f075e0314298834b167e13c42c4857f151103164498895081e15fc4164049817e0a340558ac105ee008c2098049018a0d2e4b98a82818b008c14680ab018a2b041ac8413108a0bdc923878315821074281834b233e462429e853911bd0d2e1a5928b0789012656083592346107402485032341107620e847b09de273c274453186b2459a209c28d15820bdc20944f1967e10ec4f685ea89bf2e647278ab688774b145cb40c584460312207c8950c2a39e444942f7851a02fc298840f075e0f343da92c905ed103e1468b2d00460c241ac87e910760e5e4d88e9b09922a44542858923350a3601a802306b20a341c58397085a10ec233841309e2088c26f840e89e30a3421d8467004600bc1fb8695130a1ce444544df89be0c6a209c023108e129420944df8c0609ac1fc85e88827224c4238473112a221c209811915d110ee14683cd08cd0a3601a84670876137c14684f10266088c301826b07fe17a2278c4670876137c01183fd0c99122642384a509110a360198035005e1b94011828c89bf00cc01a8467005e10ec372839100460c2405f92c91362184c0898a90887710ec05f84df063608ac3da870b09e21cdc2f444f18876137c18d8023026602fc3da822b0e160c7408c8213093a221c2788aab073919364c2864d111513c61ac8035108a0084017847108fa491c3618cc90f061bfc2788a5f181a29923dac5311ce615ba39bc6010bfe0e72385c02306120e244d8835909be463418d883915222a141098b7889bf183c385443b817e0e6c21d92c908ce137c27ac07b08d9137e6ba8985111510ee1c6839b004602fc233842d051a0bde1c6839b0ae637b42b7831b099a09341248736851b0c244478a84817f02ac01180bf02b34dfc5ad40bf815602fc146803502be0bdc90792550c06188418e8fa90ba2056457042f780460c241ca839707160d6400185b10c3e26c417b83cd085a188c3f38a410c262a145638503106e467c27a82ef23121e0c29c84730ead0bde18489b1072a0d643f384de851b02341c98b5a817f008c1ac80bf05ee000c146843b0fd2172227ad2470f0626f4325443b80460d6418489b1099a206a17bc0bf05ee10ec4a585fd24a910ee01180bf061226c417b84550b4a0d642698e9b1bb636f217bc0ab004602345ad841d006617345ed816f056e0bdc27a8dbc85ef499421d9302817f008c1ac80ab05ee02fc5d3920f24aa127430086030bfe1884099831b063a0c8c109811909963ea43da839d073e0ffc2448a9f05e91f9e2748b4109dd122644a8847112611cc29188e109111ed61528b5a8eeb046444340bf817e1f6401180ab099a02fc0998e9b0fe20464111835908ce1ed41cf87750fce0a3c0cc89c506122c344d888610bba2baa3f3ce8324151dd66ba82648d3f14c472440bf804602fc1ac82f70006187c62b40bf899a119c05f83fd0f6915a615982ec817f008c1ac82f7000602ac30f84030fce1e9c05f846d0d3e099406180f50ad22d6c3ba831703451ffe4b38a668fcf1ffc2e742f785ee))) (q (ReplayFast.packedGroup 6 0x2a3a067c1f3110101260118045064e0c24003823906b226c4067804904a601c632b861f00e21332024c023008a0c9c11c80cf01d20c244d880490636001c1b3831f03de1e0412f83ff07f215cc2d886470422090c01384050d3d090e3c187410c562a3a067c0e9004601141938309047226c40248359000e033c121824f04a60c7418f82ff02760c8c444894d0156343c1608351829e3b1a18ec6570c3e009c1e6831d0805033e0118045064e03a41848239136201241ac831b0c2a001c1b381ef04be033c1a841ef863e1e04146821116b215ca074c0e9008a0c9c11c831b0046011419383091362127430a830924ba178a074c023008a0c9c1848239136201241ac831b0c2a001c074831506ce093c0f74367804634c437d8bdb079a15a43b0807980f2097a0f7c0cf1fd227d4457811f12e103a60118045064e0c2411c89b106b203a412783230636185444481ef129903a618f80230612011419382390636185407489b117fa21b42b94351840206120f7c0ab058207ba191c9f5127d03a618f8023008a0c9c184823913620d6418d8615000e15541ec825f057a03a419181ef861226c40f74323a2163b8c7b8913715622294914431b86122a1211cc02305f600340ac81f70ae60e545fe825e84530d1441e807903f70e5412f41f7848a25820f7d1fd129903468858fe922a23b8c89b803d01a248a2067c889129a12c441a40ab896224d2003c045064e008c067800f06121724055838905f6001c006900104b20d1418d8f04800f008c0678045064e02ac17d800706120e242e48181001e0c64093885703ee43cc86a9081028a3c147d8825b00fa3e048af87d10ed614ea003c045064e033c00780230612172405583891c6207bc7828fb104b609641298f8122be0034879912100a207ec003807d04721f4429d41ef8046033c022832701560bec1848a4b0712172400781ef236208a480083450637346c0a0908083df0c241c485c907be0f548e240cf863601140678fb104b2094c0f787ad03460c7c0f486030c1a01f4010930e83df008c0228327019e09641298309064600344d8835914963ec418f82ff1a6205bc5ed8bd903de04e46cc8ceb1fd6417409f90be86471eb4067431783c60b72067c32304460c5c067861f077616b40548c7d0c810c8e18b8045064e008c30f830906460c5c30f863906390c8e4d883590cae0c761918640862f0114193802306a2088c18b800d06b220ec184831c862f0114193802306120e44067804506a20c2418a8223064e187c31c8ca90dc61e047028027099e292c25a9235158e13942b68c5b062d0d46067831b008a0c9c011861f06120d441d78359107626c432b8367072e13721d7c309008a0c9c11ec8d704790e5e28e8641034611042d7435180460c24022832706a20e461ac883b063b26c418e4351819e011418a802306120c9c0fb885706a20e5446b8390872b03dc564834087230c3c4078bc916060b044c143518612127411e4323887a16ba18bc2dd04bd057e4268141109d033e1848045064e008c1a8832307762fe421e80cf04460a52067c0cf0722057c1ac84cf0c260c5c8cd432380460d441ac8045064e0c8c06743678bbe12ec5c78b9b06ce2baa18bc31709ad0e4626284bb15d62adc5cc81d50c4e1cca1a8c045064e008c17d8351068a346c26788d714d620643ca4317862e2f246a68b0286a3011419380cf1cde08a426786608697051476f43178b120c5a191c15f063b133c46b84dc821304245e4431b808a0c9c18d84d1001e2ccc465431b808a008c18d825904a60c747d887ad063e34c40d1816f18110c760118045064e0c6c12c834b03e620ec1ac8e9b09a6057c85e919b0f720c8c18e434b8f5a0032197c765154a3982191c58d0b161b845da431d8b120da218dc045064e008c18d835910760c241cb431b808a0c9c23380230c3e0bec5e7831b063207cc2698e9b068a346c535431b808a0c9c26984670c3e2f3c0068e6f0452198441d4317922a139c58742f7861226c217ac5e51442222a16bc46500a50abe7a2913885130ffc13540ab8b920c241ac80aa845339bc438404986120334024421b8066401a0afc8c3108e047c25c413394320d3451540c5958a09a44c140ab936214ea022c023008a02ac06287eb08be0bec35482d70192086c437868c818b01140558459008a02ac22f8023008a04cc115822304260c8c11480c524aa180c18e811902be483c1ac87ad094d03161ac8309018908a6099822b0446008c1ac83090fd203164d880c4818f031c0314133808a02ac011861f06120d6418d860915263dd43019255136249c422f80c5877620ec26788d70b2902ae055822905f604cc354822b008a031431a82738612359c11ec30f15090316062822905f61aa410d8a6f015607dc0118857068a1fac3518169019221bc2858b2b047a0bd4158868c847b1724321811a84530314022802306b20c242e482290c6a17d2114c0ab008a08f45ad8e35023200b400d80890ee636cc061802306120d64062886f05122e9c139851d04510a264d88359055d08f60118309008a08f431a89b106b203141574273912a224c416857f02be1ae4139423d847a1ab411e8ba700460d6406281190f5a0a24099831b0426057c32b88e30b5e495430085ff087a10d2144d3b7047909ce42388951126) (q (ReplayFast.packedGroup 6 0x36541858114fd001e00687d9000d00360118045064e0034003807104560c244d88ad90c1a168c0cd8359012203a451388d1151e2a2c0ea8ac2812308ac1188233188e022415787b680e3008c022800d00e20c9c17b40718122008c0068359000e01c42d380ac80e30114193800d061201c4048802306b2001c0528181015a169452c880d144e2044542893f151e185492481d303b609a430a91fd0c7621e46c191a7057e1b4c2e082f9081a4ad419d40ad8c3e36f494e88f3000502960388045064e0c245428a9b11a102460228327061229f40388023008a0c9c0068309136201e60ee896280e3008c022832701d1017e2838a30801b017c17d8ca9000e0034038822b04e101c6003800d0c3e18e404a8045064e0c6c2db806f88be235a006c007001a08ac72e8c82801b003417d8045064e0c2418d8615248e1e0c54588b9151d009e30a8e78801b18e4003861f24e2001c006809508be001c0068045064e066c184823c801b001c17d8023012201c4003819b08be01c401182fb03ee15cc1e68309008a009c6548327001a0c6433281751d3601ba006c02300e2001c17d81f7001a0bec65483450f9e20f4213807880e3008c17d800700e202462e3896080e3008c17d81f70ae60114013832700e2133c46b831904b2258440c8a6a80e3003473783ce80df2904542861524c229f2024c1dd00dd001e022832706122a440118049008a0c9c003830907120d644d885c900e1001e0038023008a0c9c184804913620e8407480910ec625c4049c61724d502462da898d01222e62024c309008a0c9c003822b0092024c0528873045e02b41c482fb06122a2c05f8349151e29643848a6714e6185c42840bf8c8e1e2c373936f131a25944fd840d068a05c44bc40ad800e08ac1178238814b01141938007045632a404980a50a0a0e7c18483890b92210405683490e12292c53385c314e502b611585bd1952003409282fb06120c9c38187d50966175c32886a3097e0e2c2c18d57168a2c642068b2e814b001c17d8045064e2cb41d08095068a1a8c0b484cf0a161a82049c093015a001c115800d05f61c0434d8651076e0292056c0070456003417d8023074207dc1144093800e08ac00682fb1766024c17d800704561c0432880a5800e08ac00682fb0046481c2d58345107a01440fd4093800e08ac0068b2d12464882024c023008a0bec003822b001a32a41848327161a16d40248b090a5202942de81250f7e2bac0498ad510e610b4571839f0bba0d241a3870902aa181c57940a580460c2402283270092001c115800d05f6029456a805f0e02194411440a580460c240228327161a012458480938b6a0bec2c18d170bad0126003822b074208e2003c023008a0c9c00383090b920e240248359136201c66f2926a8093008c0228327000e012402fc223001a0bec0118961068a032416883d7051e065c056404986122a4418d8309071218541848a8b0af60124104893e80932c342d98952804f346c1a24007804601141938071000e017c05f80490126184c18489b1004e0bf417f80a510da055a052c3cd006e02943fc831710fd009e0228327004601c400380490446024c229831f004e046424e8613061226c419080d10211009e02f804904460c7c0938045000e01c40118327017e024c2298027019e0f0c1c7838d0a0213bc0cb82dd0ff1033e0248223008a0c9c0118071061226c41ac8a851ace0612013c0cf0046001c022832700e2017c05f804904460c7c0498453004e080418484db0c2602fc4d883590226093c122828f0cc61d7c0cb8513039d044e2b9847704bd009e3c0840304a6108c7438cad073a009a084c3091362042493540cf8046001c022832700e2017c05f804904460c7c3c083cd1c0a009a049c045064e008c00380710092088c18489b106b2187c2668e9b1bb6466c87491eb01260c7c7f482ff027641640a084f51dc5024e74d83091362046453380930a7a1ffa02fc05f093a008c0228327000e01c40ac811280bf017c3068603273a011401183270612033c02f82ff02760c540038049044601c430989b106b205e4055926b0b6a2a3a0bcc18520b23fa41f989b880bf01140248223063e008c193800700e2044c02f849d02b3114c18480cf0c2626c40688a9080bf008c0228327000e012411180711cde044c18480cf13620d640ac805f030905660118045064e0c24309807113622534055926b249216d40ea891282270c2430989b106b207cc2668e9b217a044c1b440718092088c011800719520bec006815900e2009c1e6833082e716d4548407185f6008c038833080bf017c22983c282b314cc7024071800e0f340248223001a046402282fb0c72008c18483270c3e033c038824f048a30ac2b6856516a22f3455f84712436015c14b85ad265e05cc533834506be05e40ac83b519e905662668e9b030a29641d48ab281a349ac2da883e80e3001c024822305f600346548070819f2e3c19a890e80e30d143e7883d05ba01e2024c0230612001c02283270092033c1ac89b100460c9c1ec85550632096412a824b00e20342074c309147503460688889129a02ac16083511fb1033e02280490626092c12c83190426001c193802319520d140aa8d1b02b215cc1e6866502ea05b4904831b0612033c533845308e629643ed83a90936) (ReplayFast.packedGroup 6 0x3ab40328bf921fa0c7485281a5037607040df81bd2116441487d9027010605047e78b050d6e43e4214843701c20a7c8808383089221ac36e43f3863a42947d88bdf0802001c2299103025a485c7e78143204d06ce0d98b4f2209015e02b81991f6e0094918438f9a9e35443204351820a2bc2198d103151a053c2a88fce865704dc813431d863a3ab41959027028e04fc88187291f9d0cae18e8ead09b63f3c0a69103060a04ec00e84148647001c097431d80ea07440a58fcf09b6262a182c0f101ee098a168cc91191e1902115c5c92305087e00389e6841f1884267420d869a10420d4c1a90d0101a60348833011633e408382270e0501a605485ab0c3a001c1068033004201a43208639025e018a106c0a90b56187432086af14a1060e1f98f9082fb10342f341638c324964924863b1a8607440b1416b90be084c39e82bd175d058e366822a82bf060c31d413395ce190208bc6191bbe17b4793410189560c8a063c30919cd02ce1c789de80db13e43b640238c16183408b401f8202007c00389a1000e267c2bd89a4803f001c4d080070202092c168802310e61724106815f0022093c129816306b201b493581330166007c12340b390e6261406980c910e610bc26385ff1c6e4b3c6eb8d9106a101b630b88471bc9007e1258253049e057c0088023020208340b1800705a217244d18873003e00c401a8241043e01b4578813b018e2954059816b0c022e1480284c310a2103470d416b885e48fc198849d09ba1b52063c8730022031c0be816b0b8a0b44227417d85a221cc0598c43084213a4300842f06624d4c25f40c7818e05f20b1c1630ca2183418189e2841b001c18e4163848208344b04101800e092c011832b04a6093c22a84e708be057c2688baf09be1c3438f84f1134602540808c0102c612944cc416386b213d433f8895266a04ca080c0070496093c19584d1175e057c011825308aa117c008861b09ce137c38f84f1012a268c2f2863d10061c34231849d0c5a083c069824125821a4423f801d00420c1429a81010c2211c427a848702c627e448089d682c7145409f814b02c513d64da8c6113c911fe65c8d590345083e4428247003e00c401a820f025e11fc0b593c889e30adc2e844e79906168c1fd8cb089bf001c26f44d180460cac125800709a2127426383fb09ba320c26fc6d5064f185419344dd8e1a1c7c47c89e5097a381a268c0070656008c22a815f04a6092c91f85ff15b2117c0f9812d09a23d04722839089a3117c0f9812d081604ec1c8432b8656001c506802308be268c5178a010b7e4d4a011c0070046268400384c50afe267a262c0071329008e0af824b000e268c0118ffd0a9e320c306852f0b9219444b484c51349008e12587d5048e0adc127880b0496057c3ea824701a60324003824f04a6008c4d284d1159e2fe414744d18c1a1f544b48247056e268c1a084c5898a160c48c89a9105a33f2262c925112633f44d64023800e15346eb85a91b2248dc09c8af10046245a261c023123d0c4e1898a08897f0a3c01189208657001c312831d8656057e18484be8047057c18e8022897f001c19489a689730c242c844b78c5e22fa25ac629011222fa254c30915210c86190892883cf1f0c0f380d4894f492c13344a388f213f4556449b83ba1c92244c2690cf2099a23dc32905d1060e37386cd0da6060a23bc6371865044e47d8112889f26742428998888b11341d7443da40214b4210443580d6021c223931084231d1c0d141d791ce08440eb8af6885b3b5476c84d91d011076003832a8827051c0a48e9c882318642da85e7248e49643c18d430c961364660440f962e0fce3028dd6876308541d843d786b2000a1e6c21515310f1e40083ce878b186492d43b5a5021a3a1d8c007134d0ebe070829d18d10e7601e8bf0872f1dbc0ad43959bfe4104247903a872329ac43e839114ae0534732439190fa32f4728438f9a7620a21a8c4c31119066e31c83590006101432b819b0cbd06860d1835103410dee018801d04690da687f844d22090d9e24a85bb0e850d861bd8896867312743ef8e9a81cf039c3f1433183e60cc419c43518376270a19dc4f312ae27c219cc5c90c2e10ec68e43318c2e186445b89b4864f185c30c89e6864735fc9cd432192e2048c457431f89f23b4c60a91f6863b00043d1827d1fa90c5e5c381d712090c561d389d28627284c2bd8a0c85ff1a94474844485fb280425b89ee85f3128c25442d980ba08d2168d2c313450afe0448292855f0e9c1d28ad684e3006c01783c102cd090e06985d0847b1b1c368822a84734e7c5584233849e15c2118c5fd17a908be08287cc8457099c3fb833884534e9c7cd819c8447148c10a836080db007c036421186c62572036c02d00d9082630d8e0a82ff03840bf41fb8346041c53641f785b21d9c1ba41ef8282404a0edc473141d074e0f58dc4839f0b6c004419b905a0f244494185838e03520bcc4ab23dd05d605092fe82b71b049e4415980b2341a093cb65093e2d4a092c0f708d1044e485849f120904265c383a916c903a6160804480e7085c03940d18c2a207a067c55916e503160628bc6817f225c3cf88250f6e21640ad8876815b12945c740a592e22d4c04b89048123000471d81411e5101c699b8b8e808b293c7d98e8d02824032011c7a31f8d))))) (q (q (q (ReplayFast.packedGroup 6 0xdf43f78686825f2f7c147410b82160904016825104a60dd41be81bf01da0352085c25104a62cf202ec3b510ca3f8a028c25104a60df4028800700ba042c097405d84a60144126894f00ba07843ef8cdd06723374478830902a514be184898e895b03ec25645278ece0d1a203c13d169e147a136c26d080e1842291c0c908dd145673e815120310c8e19188c9024222c2289c60d1171141e4108f408a0b15ec2bf8a488a03001c15644f5a0ce3bbc0a290c689e3256c2bf898289cf001c137812109cd0d6e1ad8514801b00342c3857c89cf0c245c941938b0e2a2a02ec10717ae064c02e44dfa0223a4c0a08fb881a3185431d80d10d9a3c0226ec1211139130e184893e82f324c43918178897f001c4f444ad86121eda0fec29b03fa34da243d1a506b1120639e885f057a084c14841878a56061a225c49f0e690f367b183cc8837185472f44119aa61042203c10f02750ab61848a1280e3227c038428587b212b2141c121114509fe31c854120c6290a0c1ca4304fe29240c18b47050a291c1418a16850b168c18492cd1495060e02d810d050a060c04a4285942e291c2078283925e0bc430c885f1b06084c5bd882c84ff28fc5238619248e1e0c66c834919a20bbc1788341142d081630c8777113a0bac1cf929f062106260788204830f18844f5854e81bb1f5c10a82c1050a186436483110312101a025c2150a4a0bc413491f9185a1c4436586c50096106c3838d43050609fc2ce85a1128603740c3842b055a112c0d8932088ef1474976444f87a61cac296920087e3188492a86ab0b4646f45d183f107162ce21efcc1d077b38241ef8df88133036404c8b82876b24a40908970876316d4036423793ee08dc4f0436b86d606421d7c3b1127d0d6e6c687228663186436a42d7898e3372151c5b5134508de29389a2843b04f497c8378840b0804029855283df154c2a5852d043906ce8ca91511dc646448858447075d016e2d1847700b504ce099844908a246e2099d1b50896470a02dc45f090e08142d1805b15b212fc22f845903660d6c151848103de0b5c0998237000e27041988a4507ca3292198c55b06623ebc0a28e5286b7117c25f8459054607bc16b8133076a117c24384bf0b46016c227811908b20ef416b82370c3a0e443cb80070c5a3d5448442a3a46e04ea102c45916ad07be2d1848708b2117c1028459046e117c16b83d506b60a8c25f9237027607ba1adc4bf08be116400389c085470b5c22f83d508b212fc11b8e5b1f7648dc09d8c4e80b7116425f845f246e04ec25f848708b21874302860d08be17fc55e805b0a5a12cc29585850c4a0b5c0998237065e0a8c000911f194a14dc2e987c0854708dc16b852b08be161415181ef83de3a5409f8e7483df052c0f742a38a6e08dc22c845f05ae121c31284bf0a5a12cc30e86050c1a17fc55e805b065e174c151814b07ca201c04842a38986111c11b845908be0b5c297852b097e14b4259832f0546156c2ab835b027e3a244e88e9e86b739fc4e88e688547121c22f85ff24aa001c25f84590c3a18143068abd00b648dc29684b30a560b5c11b85a30e863d544db835b24ca29b40d282430bca093c4498eaf1d823a4472180db054513467a68f47092e3ca2261c48708be17fc25f84590c3a18143068abd00b648dc29684b30a561614802862505ae04cc11b85370276130c71691ca89872f8c2e984c309a20f945c187e50b251346864814520d1130e77e8ef1092e39da243c45f021a121a25fc5a30f55121e184800705ae04b4673867d1ee9120616b86551ee9113e538854c85af117c16b8201190504ce2d184590c3a142c0e68132846f168c22c92e70b461874320844f046e27542f2447f849627aa23ac37308390d86184836088e3320c1008264889f18742d1929d08b204ca20ac087088e026a208c76706810ec61d88a8487e73a6c7f1439789b609b4472438f8c2e18644cc436999ce2ca2198cf990ab63e1a195c3d51fe90c8e08f811d1331038e07580e2863b039410843139f620842182c35306850bf623a8480859300d4010823484df2174189426181c209bc01f877a840b18845a68d7c83673c0c15b890282b313347054037809e2d8470740238196071c0118036825703241598f3a81c711041648cb881371cec07186ba80bb04b4095805d0d51020e66682fc80af04140288322809f0c7485280571d5a0cc418e90a5060a147402781f1040a06f4882902701060fd424b90fe81070c7485283050a3a013c0f88d4f1aa236145498a96809f060418e90a50a3a013c7a980571d5a00ec06c8d4f1aa2452c04183d91562098c3369343013610a46ba4083860a11ba02bc31d214a015c2008d6080af0c7485280570a364414881808322060c7485283050f5a01f47e7801d02860caa041c3f7091e43fa02bd103241e3a6a027c04f08820e3a027c04f060a11a41cb805702b2098202bc31d214a015c0cc8fcf072e3ab40a7910313920f640a09027169e0da40ca908b036606f401e8083011243e4070866f05321ec21cbc04f063a429402b819503323f3c1828fb101ca10048818143204e3044174846c809f0c74852805703323f3c0ca8d4f1aa2147420b864122060e5c0a78ead009e0a2c12e4057863a429418283f31d5a10440f8851d22062a340a78fcf0d6e114c02b441187e6) (ReplayFast.packedGroup 6 0x189402d85370ba6498c12185d1259e0a64022806d145a29740ee832f01b60242036c5a30f420bd40a985530bca02cc194816704360f64207845510ea498c12192cf0ba20a64003812d008a016c24e85b10c4a14dc2e9832f01b6000403684bc808b001c096805b065202cc24e86250a6e174c0d58045065e30a42c987270db61afc33a82cd1706012472c81211339086e08a80b2835728b40248a5c82cf090c960415381660fec08ac05b099502ce2d185e5081e016c2e98cb10d56337491f920f04b217fc90087a707a2498c1218fa90ba2330c96781f5053204544f686250a6e0f6405981530b261c9c35f80db09a21cec1ca40db8b261c9c35f880701b63a2c7468c291a49036e35f81ab0e76036c76584351d9104562d186ab247e17fc90083d1241e32c412c85e504864b3c66b805b1f5233740fa8cc324c6103c3d3824b0c4a14dc2e988bb02ce285408a83d9100e3b3474c8efb082a3bca08ac5a30bca1aac12192cf00b63ea466e81f5241e32c4125926304b248fc2ff920119860f440b38007054a08b45b384690766086c3c7882d00be13e408a421b825a0e420d9cf731dca201c8cf41678366466a0b0c183132904e6194804a8137094c0c3405d80ba026a099c05d0cdd044602e86f4802f017400b40e380ba4b6a05ec05d250502e63e583a5062902d638b823680b34a8c52e4035938e0252005c00b04f609f46b5400b9a4609e46934005800a0164711800b006901fe1bc88ac80171134279844900fe002c3008d1b043604ea005c00b089a112403f8e0d04ea019c05a826d089a13cc224807f1a36372205acc491af609e46cd407f844a04ec0828fef027a052c86440438f9a04b201ac00b089209d401a8e1122b2010c7bd914304ee0582021c279228500d6226844904d202f401a8e251b4636fc13a923500ce330c0218c50806b1134224826909e61d4c2b5839300fe183c01a407fa65e158c2b3923500161844088873108aa05bc09c405988a2113400284f30892016413a806700fe38348a38f7f04f609e4878915d04aa45fa03fc00504ea13cc228844d0892016403391771ef2450413c827b04ba455a02cc945044a04ca01acd1b200d0016224844d08a2001483c907f1c1a41c2002c44909e6001482490731baa09d41fa807f207a32ec05a90770172032415c903720ae09e479a87a7006a016483085d30476038c1f5846f26d23d5441640b984ea0fd403f903d016a41dc81b82791e6a1e9c01a90610ba6344c5f385cb205619ac2aa8a06816b408c13b903680ff32ec005825519262f742b18166800b002c2268275011a00148358cb7208e01fc81d80b50bc209548178f9f18b60fec320854f0b5d00163a980b90aaa15ac196803d1c1a40b400280770cd64afc9149038865b09d47068f951c263cdc711903f04f240e218cc75106320e62174c4330965097612a90ec82cf408c830854f20ee0fac0b340358f4e41841fa887520ee09741e980351582001c429407fa06a09d413c82771e66408402c807e82c343bc20b88748087023c5668279227a2f9c335804302c235a4082875082c313540b08d1b212109a68d9915304d23ddc13c913e84d309d4033425d97ce0fac3398a490db209162e98555097108961fa8e4a832b337c122819505b60a3c66e82252439065692a86030bfa091460d82db037e186c7d8863516fa1dbc0ca825d056a3f02122c18d05b62faa0fbcebb1dee157c78241e1933a25d40f0416986aa05a41a141f1922a16d448941ed80e631fa094c0a9136d03166e68cca810f278446080971251021609680a915f50176184805d102102060908a5c80ff10dc65c405d810e0204042805d081230da02ec0070b3e238a025c04b00ba1f1c1aa835318ca03d40f8807f110a4ba422e84cb0776337474d916d00d70c24039405d80961f1c1aa8b1503da01740fb4051803604a2025c04b00d60b9c1ba805115fe0fdc053406b80960b9c131824500a30df4978837480972fb4173806b0096097420080508097012c0358841049a0fdc01b92630f8d01ae0258841121a3ec4174804b05ce0d8c238806b061213c424c80c50afe2aa41348b4480d7453c7b591310f1a328c35e934321ca0c244c1809d013e24a44ad8429030204741d28fe7124645c2025c2e7031a11ec5f683f307aa0cb41ea804b1f62288c543893b04d21264029c0f100a5012e7d8804b148e24f41e4886880973ec4025892f079216fc8ba91770afe3ea449c805308e1012e294878d10d201ac1e48557142e060c3f6804b09110cb64d1899513222684196891687e7063437c8bec87af16ec242430b8c720f5a0f0c30b1339059e29e8a4282a72854097c4130a29042e0f0837880bb04b400887991fcd014666e825300a209441be80ed06ea0ad40df805d049a0ba407280d5002212b202ec20104a60944028837d0b4a0dd40df82b502ce1172028c10b00a209441298007049a337409782450402488402e87df06fa031c7f18fcb1fbe3f9c0f2853d00220f9c22b8a4280bb0df466e815319ba110c71a81e108ae3ec474d8acd061201720a9c0c707e504be085805104a2094c003824d19ba091409781530fbe0c240728e9b1fc629e41da415382a60144129800719ba0ce6063824198ee31e43204153849a094412980510216091409785af04024882097c12f06ea)) (q (ReplayFast.packedGroup 6 0x7bc17f87fd079e00cc2fc81fb09ca006c16e85fb0f9e05dc14381df0042187c098837f07aa15542b58d6305a233a47318d8681fb065c006863f0d4a07bc17f87fd079e00cc2fc81fb09ca006c16e85fb0f9e05dc14381df0042187c098837f07aa155411b8d7718fe336c2b580fd03fe35520fdc197001a18fc0f782ff011e07ea11bc197001a18fc0f782ff0ffa1a946f7808f0c3a186c6fe8df903f635dc16f877c83df187400683bb03dd08be6da843f187d06ce006861b1095065e00680dd0c3606cc70483e3032d06ce00680dd0c360fb41f284cf1c0501d603a81c1077900be00680dd0c3a17dc2f9861f04ea00bc164825711da092498783d303b500be13a802f034e06cc63a81fb1816003406e861b183a08b61f384cf182d07ee0d98c7503dd07de1f68ed683df003406e861b11ae133c0f1cdf303c30fac71241df808200fc69941b3834e003406e81b30f4e076e1ef81c183821bdc60741c187ba0f9460541b398aa31241f28be0834f094412d81b30be617dc2ba800d0c3a186c0d38dc6836703dc0068b22832f133c712412b983a03ce12d8dc6805f023c00680dd0c3a17dc2f9861b0c7e04ac1dd82ff005e03cc1f2819704a215d40d3c00f06122a2c2f08812832f2fec13d8bf28257023c00680dd0c7e065c09582ff005e0f74079412b801a01ae30e806a81e7350413d8d86805f34d413d8d7a8037003430e861f005a006c0178089078203cc11a812b034e065c62241a7801a187431f827100d7186c03541979a6609ec6bb412b81e6003430e801101ba1ebc3d9891b0f5103ce006861d0c7e09c4061855c801b03cc00680111b8d03ce006863f0bf6354c008861b04aa361c5a5836081df217c50f404383660702006c3d90c36187c07980ef049e095412d8043001a04b40638c6718d6318c5f2803f01be05140a8807703c2322433592f9257e31ec154833f07ea3202006c0f301de096c021824f0c36065c5f7812b1a360032095c0ef04b6093c0cb80f317de010c30d819d025600365f48147182e13345fb861d0bee17cc30d83f508be0034607419781e603bc12d8043049e18742fb85f30c36065c67881a7025632640a48d11099a0fd422f8d09001b15d42ad800d1515069e631819d0282346c64c419781e605140a58197033a346c62e419781e603bc0a8814501be096c021825507b2186c30f9305025632fc64e84cd17a61434338869d034e041c0cb8af1184e114c659853d075a108465d41a781be060430d8c95034e077c0e1c363083904ae30f8d1b045d010e31f861f1a3230740fb814b198a0b4468d804281df03cc077812b0367300c67d863f0c3e06cc0a581c30482010e08280428257371c2fb85f304a2095c0278d2b07ee36dc2ad85750c3a186c54584b11b7e0ffc6da853d14fd03be07981c101de04aa0e0ccfb0c7e300c0d9814b09fe0902079c0f3045a0704095c3090bee17cc327842701aa04ac0ed41c18bf207040dd8dc309d607bc0f181fa845b186c23a41598c36056210dc63f0c3e307468c814b028a0b441a88cc483f7186c15541b3836632aa0fbc14504b630720a9c1f707d6054a0fbc4df1816052c63f41ef8c3618fc30f812d0671078630d861f018e31720edc5fb0c360ac4159834113620e246f341b39806051467d41898b7e06220d5cbbf0b6a2f020c4c5bb1789060e5fb8c0f0abe30820a9cbe90cce2fba06ec007107603740a991a5148903760c1883b01ba4b3450b4183835628a41a681891486060c5248a3f132a0bc45d6878319b2291a0c1c34d132a03740c1821503660b7c49741b3932a186406e886d0bc906ae0a98a44831320ec310925501ba49dc23f8d7c830721249b08aec82c30d34240415382a614dc003816082a7290c0a988bd0f06060c2df8a46830720ec06e8647259a276a0a9ca2902a600944ca4153945220ec01281390306292430c85051795049e24e933281bb13140c181271452062431e883b01ba29244a58a3c81bb054c49781891076186c10a82c101ba212451e8a1704fe231a0c4c153125e085430c86c30dfe291c83d8a3e82cf12741d841538b5a28f41418a3e824f20ec09391a502a629240b385a912d5059e0a9883b0652065401285af0a6e0582093c1271492054e01281391075049e2e9883b0652469459f822a824b3ec435981a2823f08f4417411588a609c207fc2c90a0d036e17c8126816707ec0cf409186f20ddc71f864e808b22cc08f89d28047001c022805b0a12024402281cb038e032c2d18b6700b611542a3850316be0074019847d130204b40118a530ee1024602281cd07e218740488ac114a21662048c05b0b4611a40928a8080bf03fc0fb40458b46011402f82551962154c1fd85a3008a017c12a8115196101b65788af480bf49542ff9201241e0fec08a920e808b168c059804508020622022c0b3008a0fd463a91bd089d01160598045022a11541fd843c808b02cc2d187a105ea0ca424e80070bca16c4207862500b6187429b85d302a6154c2a582130c161484296821b07b2115443a80451eaa2814152926303de0244036805f0366048419d405f890a017a048c847035501b6003805b00da02444ce81e1143e076c36240918c2e001c1e289f1139501b65728cc8808b001c059821b0b461e8417a812d081e054c2a9845510ea0f642f2832902ce) (q (ReplayFast.packedGroup 6 0x1b5c3a9817b1c2e00841bf80bd05a2120c1d58429085631541488cb8817b187c982402d8132006c2aa80430806003412f8969056a00b401881f908ae4c040df812e8133006c5018c1d1a82389402380f2811b145c2644043983a02640218555001a17dc2f980fb01fa0f641fa83fb0aea38243ad8df91b560adc1c080e117a619ac33992b725b20f2c638844d1c2e38ac0468633017a346207ec0990036003430d826501fa003403f40fd8a3a132207dc01b1a8103d61ec800d0c3e01dc0a880c319ee053c0148c7281e70374006861d0c3618fc1f483e31bd6366c1dd843f052e312413e828481b3189c5cc4099983a38940ac863f0132053c16840998132146c2a880cd9c5601d62488cc4808f037447481f68087006c0068047008630746d58d411bc238ac070829f007e06e4066845301ba01d471280d903ee0f44704407588a614741ea8d19183a006c6a0803f00e9033600d8043183a350401f8de1001a36ac066851d06f234641b280f300eb086c03a40f3945a18741e883f51bf203741d182af15b90336023801b1c5637840dc8c1d1a8200fc0068dab053e038471280d91c120f440fb85c9019903661f1844d0265035e00680e1091e366a066c00d183a36ac6a08de11c5638cc070803f053e06e42288132819708e404e40c3801a038406c8c38817f003412f4043808e172400d800d017e035c07a80eb183a36ac6f08e331c56346407d8065053e06e42288042817f172400d846f07b2003460e8dab1a8237846c3817f1c65011e00d800d0c3a17ec30d863f0c3e17e402380c3019603342608d0b1aa606dc08a87bb061202fa023c4f30036003402380611bf230746d58d411bc2038414f80f301ea1ac428d846d07b210a403b866b0cda1bb437493430dae027462a8b691c2e0e0c1d580fd093a0fd47048435192e06d40d8842481fb18fc30f8e25090600a416840f3801a36ac60e801b1a8203846f0804700c2346403a80f30ce64b6405e40f380ee0f641ea40bd801a36ac05e8de080eb00346d580e100ea01dc33992d9017b1cfc6c3406183be302c0268bf2808f006c0068c1d1b563504070803f04361ac4319851b07b2261403b8429087e19b462a93430139010e1b280bc8037006c023824b0be617dc03080430aea186c1848a8b0b92021204cc1511a310216409882a808f006c0798085008e084c2fb85f30c360264607824b0aea03f45fb4099813237ac10985f70be6186c12585751aaa03f607e80f98ab62a2a04cc2130c3a186c30f88ad0132092c273826f01fa2a2c08287510632041c13a80f902ea04b2082cc810ab631aa07ec61f0c3a186c13784e70aed03e61b18011001a17ec30d8a8b0a4e03e46cd855b1a9503e630e861b01c22f9c33992d9059e0b1c2bd829f0536129c5624085808e03cc042801b001a187430d83f5182e368c6f980e117ce19cc96c80fd1912092c18c8d5f04ea0a7407c40fd8c36187c0638397028232fa023c0f3003603f4605804717ca050c0a68be9027a2fba023c00d17fe187430d861f04961d4418c812d17ee041413a8181053a2fa40a38bef03322f8402381c30ea903f6006861d029204dc12587510632041413a8ca719420a7407e413782a2053c0a48c5d027a318a098c00d029e31ca07ec0fd0d7e1bb45f3812b829232ca07ec0e10c3603e60e182c681e7021400d863f01e60fd460e8e2501f20b443a881050292331207cc08501e60fd4712814f183903ce04283d90036003431f8c1d1b5637e47048041070203cc1688141198a092c07c866d166103e630d861f1ac6361c16180f9026e346c3e680c681e700346d5824b1ac61d4459880f90cda0b0c6c340998bee17cc9f2408581ba076c06e8085183a07dc0f1861b044a3314269851d028a3462042c09901ba0fac1f38c17044a037400d861d0c36187c269851d02a61d4418c812d010a041c0ba846a8133037430d8c0b03ee37cc1128cb309a6051428e8d04807318741c684330785006e00d8c031b6a018401c8dc7008636dc04c85550aae2ea46e540999b6a01840218db7001a363c070861d0c7e187c04c8821071a36ec1ce9305048102660068d8f01c236d4219822f1bc636ea021c61d07de1e9201cc00d04c500be30d83888037006c006861d0c7e187c6c78c031b960a8402082631b8e081c2ea8be707d62eac33580dd04ea4adc16c8855048236dc1fa814f1b7d006e006826300360adc01c8043005e172a021c39f1dfe2da4201851d008500e6103801b073e003430e861b0c7e187c079823505b200e46c78c03187e35bc120807504f2037404c84030302127460f832081e7003431f8292805f15546e3800d1b1e300c6db8dbb0082309200dc00d1856098a006c00d0c36006c0d380dd01fa00bc474822d181500be07980fd005e003430e85f70be6186c2ba85e1001d03ce00d80f281fb006c095402f803600bc079c251049e300a017c0fd001a0f5407e802f001a037430e861b01e6003c40982df1516162c4bf40f381e60c2407e801b001a186c54583d5030503f62fb85f30ae21d6c31f800d0036187430d82510492308460e8bf3061203f417f83bb00e6302a07ec309003600343528c130c3a186c3fe8c0b17f614f42cb8bc6803700342fb85f3032e0f5400d8233001a037407e83e90365006e00680dd01fa0fac0cb863f0d4a) (ReplayFast.packedGroup 6 0x2f9c33992d9059a1cec1b18c231a2901866d98946800b004c2e9804308c6117c006863f0bca01841f780051b9e364c6808de101c22f9c0de9215002219cc0fa81e725b20d8c14c82cc800b004c2e9804308c6117c006863f0bca018409a83d9037201bc02080711b46038414f8bab000a04ca038c013001a18fc2f2845f08c6010c2e9861f00e234646d581bd242a07d43dd8d8706c61bbc1698d6280e3010c0208013001a18fc2f2845508be118c1ec801100e233dc37781311ad6352c35b80c311a501c602081b90ba6038414f8be7026619cc36c82450c3a186c20c84fb0212164a037c3ef001a3a9c6cb8d05002206f437781f51aee35541b182d280c30fbc03081511be5018600681511b4638940088be7128e19cc61d8dd88087004c30d803b0e96305a01dc0130073186c0378e9a805f0c247a740218c3a0eec31f8020805b187c09640218ffa0bfa00dc3091311004e006861d0c36006c016802f017e00e40098bff182e02f412f802116ea30842ea8cb51791008600d800d005a00e40098bff017a097c30e861b06122f242ea86f31841004e017802d017e00e4201801b00c200340098da31a4e365c29e80f50ce61b6401d800d1a4e14f41ec861d0c3618fc3a9817b00e2367c010845308c20eb461c8291015d00ee1ec85550131004e00d800d04be004c05f83d9003600e403080e1005a01dc33986d9005e00ec2aa8b75008617546a28dfd0a7a0266258858e808715541ec84b88077004c05f83d9003600e4030802d0c3a186c30f826f17120c2401d85d505422f245d58215008500ee016801b0c3618745c4861f04de004c01c803b008734cc24183c4807f15ec0c9403b805a186c30e8b890c3e09bc009802f017e00e4201803b007e30ac6fe403f890636e201dc01b017e0f6401c806101c201dc33592d703fa1bcc6c54013817e0f6400d803900c2038401680770ce64b6401784031a7a010c00985d51856389a009c0131b0100e601780391986384405f83d9005e00e460b800d1b46006c69e803f166219ac95b83ef1c06010c0168385184a040c2aa86f31c4d00e600d802d017e0fbc02180990022003407d8039013a07e401d80cb01be33dc31980d71b4d00ee00d803b005a02fc1f7802f1d7203ac30e809d081600e407d80430132004404f803f01fa041408a881702a2080c6844115830a387c23641058c3e2bc204fc3ef0c3e34d407e803d15e2319a01dc09d03f200e407d801b005a02fc1f780c30196027c69a8c2f007603f204fc63f001a0a5c30e840b07b2186c30f803f166219b49a180fd189209f404f8181103a0c241908c8081fb30942aa84a51711032e00d802d008602640068d9b1a4e00fc0d78bf0813b00e407d801b005a02fc1f7804301320f64008800d0c3a186c2148453087e115c06181a5013a366c693803f17e236742bd8070813b030c04e8d35185e111c01d8133184a0a8414f85551a8a236c697409d807e2cc43369343013a312461285550aae172c62c403981f602fc1ec801b001a00e42148433087e34e46cf80cb189900e607d801b005a02fc1f78043013200bc008803901d63ae421c846d0cc6054468640398c3a102c07d801b005a02fc1f7804301320f6430f8039103a0c24661863f001a0a5c30d861f1a72367c6268c8504fa0c8201cc0c3001a060401c8d391b3e31345e9939f013d00e630e838d0072390408240fb803600b405f83ef0086026430e80fb18260e3421c84330072390407e810591de1e540d140998bee17cc15b856f013103ee07d802d001a2ffc05f802f07de004408280eb1d721e9c23680d5030209d4286866317de147c1ae81cd180d041600d8bf3001a2ffc30d863f052e2f8413e888881fb2fcc0068bff17c209f431f82970c3a102c30d861f103a0c241908be481f702fc1f78c0f070a006c5f9800d17fe010c1ec802d085210fc5f0809d0cf64c3468f8c711842155437940f387ce0fac60b40bf805a187430d801b001a099406e861f115a02fc1dd846b01e60c24063812d03d902fe00d800d005a186c30e825f001e099445680dd005e18fc30f80fb0ad6070442d843f017e0a5c46b821d018e29a459392ec81f700b430e861b001e0374017801b001a17dc2f9863f0ade0c2472a80fb09760a5c60b87fd03c503ee06e802f005a006c006861d0c36395426b84bb1a7a305c6d1827d03c610fc62840f38c3a186c31f80eb05c2002c18484d6805f00bc50140bf99020f945f240bd97e614f4605402f80862dbc017400b801a002c61c8c2f04ee30d2017c01b001a18fc148801b005a0fd42f985f70ade003430e861b005d026630d861d001a18fc148802f861226240178daf1a8a09dc6c54043803602fa016c09907b200b460e801b07f601840068dab166219ac95b80430c3602f428b84cc817b0fd470483fb1bf20e041ec861b0c7e38ac22683cb092e33140e484ff05a202f415c83090b72171426640bd839217ec04282b51a363f02016ce25183a026400d802d017a0f640068dab1a82100c70480e1007e01dc33592b718e2330c70b40bd805a307404c83d9003600341f78dab1a82018407080770cd619b495f93431da2358c6c38261185602f471985971c2d02f60068dab18022014214809d18a900b660e809907b2006c006863f0aaa00b41f78ea71b56018407080770cda)))) (q (q (ReplayFast.packedGroup 6 0x97c15a85c50fde046402087c90ece0d241948a270c9236e405a8782800300042008ef480032774129825908be07ac16d936904520ca40208cd5039a073c0f5820107b2001c63780010b8a0fdc053804f260a1d242108a0b00420c2401d8a8b071235740608da12102051c8e940c1807e48bc2068bd0809f07ac027400187b207ac1fc85730c460004027c30900762a2c1c4804f007e12a2027c04f1b4204fc840400180021d2205fc431091902f619285d509e902b625080dc8157075408e836a8077001c01d40858b4e021204fd16f22d6136484b406180c22bea04ec2150799015602a8020800300044a8409980020f1a046c001077d0216000929c80ff000449b407d8002249a03bc00124e101d60008a9280e300048f5406f80023e22035c0011ea901960008a9480c300043b7405d8002190202bc001179d0156000863723d5013e7f68fd31fea3f340d69000808f4e4c13b83368087289406e4041800207ac2d6812923d602a441992eb27120a5201ed0630bfa497a01cd25f0bfa252a010c007004100b62258300804300844cd40298b060372010d2a314b5004e1a6816a802300042a0400f842a0342006c3a508be0372005c3a701b9001658e8001801e001400083f70eb6003431f85e50016186c0558907010a094c6e58d8f0baa371a007c001000a187430d80130022003c02a87a50eb6094c18480851515003e0098001000a18742fb85f30c3600a4010800e8053004c00280dd001600042fb85f31bf20f6c70483d50043094c2b8401381ba002c0098db707c2371a009c0dd001600846da83e71b8d002e000800d0c7e17940058001000a18742fb85f30c36004c0148e2500ae36fc64482530ae2139a014c4010009004e30d84cf0002001430e85f70be6186c014400b8002001430e85f70be6186c0058013002200a6712800f0ae2094c6df401180020042009c00b000a0fdc71280011c4e186c701875b0aae2102005c00b00020014006863f0bca03c428b8aba8017001400584011405002e00280f1197e388403783f716450006002801304b200040028401001600b40148309001a187430d863f0c3e12944f78b8f1a82085414883b4805b3894014c30900260014014803904a600b201cc029002600142fb85f30f36002c30e861b0072139a014c00107ee0012005c0010612004c002800b04a600a41fb802d9abe38942fb85f30c36380c2ba80f88053001420080008017003430d863f00520a5c00588888053186c184861d008200b4021802918ce14f40564029893a186c30f812d005200f428f8e9a8087001431f861f05a200a402b8d19028e3312020c201000900b6002861f18fe00a402b8d05028e32ca000c0410612004c002800d0c36187c12c8fb10626339c016825310f60002020c30900260014006861b0c7e187c0768259269601f47d88055052e000400583b4800318fc00682970c3a186c1688c6718e631fc000853d04fa260a01ec013000a003425b807e8027186c00984cd1cce36fa009c0050bee17cc30d801308020fdc6e38dbf1b6e00f402785750ab63934545403d800a004c6e383fd1b6a10046df861d0c36187c1268d2b0a7a12c401dcb8f25462822009c005002608046da40138c36004c30e8dc7001e001407880dd001a0f746db856b0be1004e30e861b08be116406e83bb1b6a0c2410b4011801a39b2002c03b0026117c0028011001a17ec30d85090ed2030411f81cb06f200f46e98caf09261d2c6ec403d8c360bda008c0110076004c30d845f07ea3a6c60b4011807600f41fa83ef002204ac01e803b07ea0fbc008800d008205246534041808200ec1ec80e100ee19cc01e803b07ea0fbc00880430026003431f8d130bc9010e02181491941010e96c80e10026174c14e82cd06c605244568caa8023004c006863f0bca00ec23180050ba637cc6d18e2517ce038400886730c524b646ec829f0e760b346888363153900f600281cb0076004c22f8508807700ec02e803d00261164021403b8076011c01e405d9cce00ea01ec03b093a037401e8c0b01e6307201ec03b0026187430d83bb08b23a6a01dc03b007a305a01dc03b00ba00f44748df280bb0374009806b08b23ac40f0403b8076010e06e861d07763ffc01ec0050c36023201dc0050c3600ec0468e028077004c22c80dd07ca3ac471240058026187430d8043000a037401d803d1ffe0eec22c8e9b1c060f94104403d8076001406e804318ea07dc0f1403b94060016009861b0e96004c01c803b000a004c22a83d9008601942e9800d0c3a187c7108da31bb2380c070829f03721134088866b08063894205844500ee01746af803d092e344457882cb18b900ee002801308c6003431f803b0bca38247158061092e331201dc0050026118c006863f002217944a3803b197e3884037c4971c0500160218013000a01bc03880cd1c4901c6006863f0bca118c0088165007232fc0a28d1080df004c03780391bb101be00983ef00de00e46f9406f80260014037807100ea3892038c013000a01bc0068071194e12446d1407180860104009806f037217e422a845f07b2174c30e861f01c20a7c5f38d89026619cc13a84490db2091407f87531a7213a429e889080df00e471040058026003431f85e507de117c23180430ba601840028da71bea38ac6ee80e1053e) (q (ReplayFast.packedGroup 6 0xc32004c07119aa002200ac007007a007415e82db05ca0b54028801b002a01740608065016202fc0438c3d050218ec34c8191031e07440aa808b1b2a0d0c19980fe811704dc4314065800e04dc1728181038e193a02ec03d002a0b9c01fc61909e649648f180b30c89005600d803f002a01741bb835505aa17140324015807a001c637801480cb006c032403f800e00f40f28371007e193a032c03d000e00742678ef500c9006e17382d50b9a006c127837306da38fc327825b04aa014417282db05ce00f42b9808b0396145c63a922102a6209a045c51f241211aa044c00b06350146028801b00ba079417282e706aa0ddc0b7824f1a62104202ec03d003a0172032c12d099e235c7f1405d800e0172028c2db007a0194028803b01750146032836d06e20b54003803d083e00560458089026a014400a406585aa001c01e803f083d017607e804f81b63c9a01fc01d026e4e046dc80d0803700f4003884105b60b9c15e801d0cb6050c294801b007e03f424480d7018a037a01fc0f501821c3c070401b807a2104003801b145e00fc02780fb0cb614a40bb404f9082196c0038a2f003a03e492e8513040900fe01e82e70951006e01e82db05ce0af4003831b1082007402e804f003609bc01f809d08a6033a027c75900ca36c402740658636088c07a852f0b762cd42ec405d90820c6c0d7805d001603ec11180f480bb0c6c8ff872d0e9a013c2a2932d0a5d013e99682ac807b0b5c8d28329000e0074027925f0bfe02440968987178600f40838180809f019416b8329000e029c0f5800106260b1402e804f0b5d02be83790b0814f0b5c8d28329000e007409680919fce02447ef872b1fc2037472b80f10f2102460d583d51fc1019616b91a50652001c00e805b162a04b422c8fe707760f547ef81ab1fc1007600e8007018e0ca4025801d000e031c8d28743065201941b38495005208aa047c007018d0196003801d05ae031a00ec119136e07ac0ce801d25424a14001401d823226dc0f5806500020174220887501ca067468d801d038a1e5c02fcef518de0db419484cf198e171200ec119000226dc07281eb033a346c0328ef5190e0de4194824f099e07ac0328ef507ea0b5400e85cd2412210402f814b0282029c80d4065823207ac0ce81c7012204640f5819d250a346c00089b70692019407285170721019e072926f0e2a02bc15a89f304bd019608c8065000e00040a881eb033a0554831803b063603f410a8121251a035a032c51719b9007608c81eb033a00044db8a1d00ce007404780652556000a047c1eb023226dc000845901ca21d4232819d18de4da40e2808e836716d432d41b182aa23620d7c841016a0c6a0d6c4cf041e495206ec3e501b906ae1ee80dc835312bc06e41a7879203720d2c58901b9068e26a850a83331354211402189d600820cbc4ed0041064e277802082e305c401041898c6e00820c2c02301f1060e1c682e8830300040e94139800e04e2025c007009505fe30b933e811b0e6c046417788e6491c3bf878302eb0bbc6a44145822a082c32d410b86621a5c05540e7874a037206dc2f101b103560958215025d02169248128804b169c012800105c611649ac40258b4e035404280251d36134c2d380c7025a322c02e40858cb611544e6808505c6169c9318b6d01ce0356020805c810b103c18d85251bee0b8c22f89cd08aa118c2d885c701aa05d4042810b0692008415581450e36044406d8bb082eb169c171845526b105ce27c8b1282d716ac03540878612021a052c3090149056618481f082a70c241d7415186120ed20a7c30906d105261848316828f0c2494840cf8612033a0a2c30913fd050e1848388826f0c243f0413586121e7a099c309161d04c61848a58825f0c244b2412b86122782094c30915c504561848b7282230c245b241098612242a082c3091229040e18489be81ff0c244d740fd8612269a07dc30913dd03e61848a6681eb0c244b840f3861225f2076c3091779038e1848aae81c30c244a440df86122b2a06cc309144d035e1848ab681a30c2441240cd8612208a065c30911d5030e18488dc81830c2449440bf8612230205ec30911a102de184890480770c2446a92b3007502d62bf80dc81670c240b98a8e814f0c2400382e701460b6c05980d9014e229c01d40b38612263c2da898c814f0c2417380d9014e0e242958007040a028a053c2e7000e0484051c2a3055902864ab802080e706240d5406389c2028c16f846e80c31b3c4ce404f8b4a31bc64393290fe60ac420f404387460372020c0410c7a334a020c63d0082095c15f825906fa0dd45e18165039d01061628041000618dc21186370c7202a498a875100c5010631b863904ea0d8c1b780b306da092c11481a9014202a434180b7267a4b8c32984b50d1e33542e9842301c611243444001881e27740f582db0652001c020800100860eec18980730d0a01dc030828f014211aa000c1eb000e117c16d80010cee01849b4828f0142013c0e68c6f011f331c06a404f83d6001c22f82db000219dc030804113ba4da4114832918de3bd4681849d08c233543b3828f04be023c15a85c50e2a1fbc3e481190042013c184803b15222d7405383a9017a424c26c80be814f2adc6dc89ee809f0c2416d936908be31bc230800113ba07ac003867700c2) (ReplayFast.packedGroup 6 0x84c10a8b7b063500be0288121000e28bc254801700761b54386899d01f6020c70a848d03123dd403a802f063500ee00b801d000a013a00ec007025a001c063801d0952005c2668e9b191601d200ec017003a023c2668e9b1f7e1e740a4401d800212a401286f103a2001c00b8a2f007a001c00084a9004a005c063814f1d364d04052401780120002009c61708e61972000c013002e140401d801d0026005c0a38db90002037a01dc013003a005c08285010a5e042c099401781f200ec009801d01f200fc02886170cb618ec36992470f06011c2da86170c761b3409183110d861c1c34c8093069a0d3c0668b1b11363e0c17981170bda01342cd83830cb2005c34986b51a42312c677934c808f196c0618159069a330410685e70c9605542028066807f00fc07c400d8246003201fc65b0b6a004c0008047098500ee00e83350195007600984a9007e014407c865b007618642da801d008f0b04062401d8cb616d400e812925f649ac0b88bb8807f0bdc00980510c3200fc09981b324d500fe17b80d902c60142009c007145e01a402d8013133a491c3c18047007e1b3c07f4047933a28bc05f81d90079004e034800700b6017c009805d145e49646a18d8d0dbe0bc442f806f008e03d2037c85f145e1b5438692591a86363436f82f121a2011c432405f80ba017c01f84dd01ad017e02d805d01f2226c08993ba8027017426e806f002601a202dc069000e017c07d805b01ea01bc009c01301ad016e02f800701f6016c18d805d001d017e003805f01f901a60038103145a017e26e805d800e017408192a314590176003805d007e01a406b80fb002603d406b818500bd01a602e80690112001c01f80ff145e05cc22f899c8113002c086831a80d3017401f808b0b4e01a404b83a9081e0c6a034c06908aa022204bc16101c5022e02e9297007e025c045805b01dd022e18d808b01dd025e94b839f0426320c18d83a9042a04bc22c80f280bb017404b809f073e001c04e929701f9027e04b805b06360ea4005805d000e031c04f805b06360f1422c80d4813f1154095409d800e267408480f312da4a1c18d82131905025e02e8007145e03d405b80fb0c761a64055405d800e28bc03780fd00ba035c0af80b680bb01bc0038a2f01fa025c3bb868b013a0174676409d800e004c07e409780de001c07e85a702c2287c02d831b0117117c005403f8c723dd401f4087a54603e2042c421032501be0378001800e03f400086190eee0bac9238783017a196c25481751c8d00860b8802080cf13cc0cb402781ce009a02fcd6d0635010e021875c80bb030c09180d6807f0004139403d933a020c769403b8002130a00ec0010075006e68b873c802b05c41a34005812a00060028349000206c40b84005800205c423c800102e205540b5831b06820bbc002865b0c2a1494397871923d204c2000c343000207340d18014800318e40388349003600040b5831b0c2a00f40e8801d007e4924516403f803605ac000831b0c2a0ea4042401d8036000401e81e9007e0054590863900ee05ac18d834506be107417786030c1a059415a865b0332027c47783c3071611e42bc841b09ce007201ec03d033900fe3f7803d8232007600a847902d60c6c30a865b0a4a0d1417782fb0cba03f4362830c802b0d0c00d8001000a005200dc05700de00740b8801b0e8a064a00dc03f069200740b8803d060a196c202932f0b9a27ec420801b0c02182c2b7403f807a196c00e8171068e183c0c9802100361014279895f108100f600e81710686007400ac3490cb605c41a2860f0c0618340c98021080a4cbc00a883113f60ad42bc8840803b01bc32d8057007e00740768115081a05ac18d85250c2a00f42f782ef19ca0d1c38e83490f120e1a01fc057003a05ac18d865b0b6a00fc1ab8110807f196c0b5831b0a4a18549af85d308f205143c1848b0ead00760aa806f003a03b402b81110cb613f4153403d822a1034251401d82d60c6c390801d0f0e196a00ec4f700de055402b81452572493a00dc3050326008499785cd02ae1da200ac95506850036056879c8013007401e8015001a002401f800300ba006c1a4837903a2017a00dc05d0c3200f4006801d00360c440a9805b016649aa02fd2a70986025c0984009802a4da41a481eb007a196c04384a90012116c22981250cee418c18d81a50e250026004803d002a4da477a8c6f00be05a41a985c5099d017e04380091dea0054994936903d60034003926f030211ac0e2840100be019c57d4087802a4da463781eb001a001c22c845f08ca04940c087670e2a0ad412f806590ea2bea01fc03d01790036003803d01fa007400d8619004a003492c401b807a001c3e980fc801b478c186801b09520bbc6a4865a801300f400380fd007a0024012803e8013000c01e801d0012016c18d805d0cb6019410a88a1001a04c2032c03d0985017601e8051800e03f2004c03d000e28bc003803d001213cc0284009807a002400a800309e602f409884c3012e00746a38c31069230640c8400980060054003803d26d2196c1a48c6f03d613cc2548131001205f40b8876701d6067a004c01d26d20d2407e801b0cd21b12001c459007a005400380fd003a000c1e28f2702a64acc06d400380e2103c00480030636196c05984e280a3028c9a6401b81b6))) (q (ReplayFast.packedGroup 6 0x18c417e80548043008400386a7133100860108037011d008601b803f14ba2994027801b94c6299430c804d12660b04025806b060e01442d48a4d25f6006c0b8860f0c060c0c01080a30a321f32028c04b14be00442d7404d8c722c5c0268a5e809f02bc50d82670d8a478c66c8a62806b29940358051009e24cc160804b060e16a45268a6300364bec30680350f4e0192028c639162e013e0278a5e807f12ac01dc1dd06b500de2529340806b05c40cf4033800e0262018c0070b7e268c2df92a314c5000e02b8002805f0144001401f803e000a015c09f0005008e30480230181002692c91e32666002200bc05b0a3a005a00cd2a31339005e02d8017093a074400c800700b1008e0468a508033001c1938ed2802f00042958017014e38e41104017800211dc02d4003802e0064001813b027a136c5a780a50076001c011802b09fa02843a180bd1f6900ae011800302764be45a7803b22c600ac0584023800604ec018803b259e034c123803302f6174401b4019803200ec0008003000e3014967813b005e034c16f888a8033000c09d810f006600c496780d3027a4be426d8d1b0032017c04e82470b9e05ec1a380370162317a00cc003002e10046024003800617fc02f400380ba014c02f86011f4e001c011806d000200fc00b8213093a018c01a80030232261c9828107078a1e7404289a5132e268c057817c8007001c02e8001004601b4113803f00a63e9c01d85c900c600d4043815b00321e5c00181bb0172222a00cc07b04ae093418e82bb0031018e00b8007025a0204200879680a70174036854900c500fe01d805d00da089c000802300a6148c01f405380a601b602e803b010602445b3855304d601b43c940918106017401180010b52119a041c05d007600040118017000e21cc04185ab00be17fc2a783b707fe099413580b7051602e45b180c302b9020e02e803b002e2d9c1448552807f00fc445406d848e03243c8406194c204844d0405d8046001c02e8a5f00ce29d424d899e80bb008c003806d00ba016602c899c80bb008c01d805d000e0c9c4b7801680bb0184038805d07ae023a036c023000e01b402e808f00d2121445385b10dfa01ba036c05f0c06008c003806d133a26640ee817911ee22c41a48047068e00540aa810080db001c1938023002e12744dd805880c708c402f403f81ee020a012c0a915f6018a011c023000e005c012812d014a0c8c0484025802e031401f851d0a2e0294011872b000e1e5c03687fb0306041c0508025085900fe0118017014a031405d8007018e017c2ff803f00ca1e5c5b182d904d501967d380650a9d00fe00b8ab90a2e01dc58b80cb002e02942e4803f0235032e8229169092e45ba063c51d002d031600b80a51f62001c28e82108047005c05281ac8003008c000400380062c42061c00303410306001830a817f121c00040bd8006075a05dc003033502e600189c2816f000c10c40b38006220a058c003112502be0018846815710bc00040a78dd60002052c4c70001028e91f8000813f18b4000409d8c42000204dc0031189025e0018af68127000c51b408f800628b2045c00315b502260018ade810f000c1ac408380060bb2040c00303e501d60018af880e7000c57e4071800628d2037c003125901a6001899280cf000c5194061800628e202fd255000101760018a3080b71aac00040578002096404d40518002093c12a8186809f1864532804d809a2504531404d800206942bd86eb14c1001600288fc8097001446440478006333c4c94041800a22d201fc073001610ea004c003136601844d54005800a00fc52e84f9003a0cf2002c00713320004001800508be29943758a2d0c32075408e83b914c2286c3bc8349000210bc30192e503150016004803f000628b40ea811d0772286c31c800500ee24ca002c0010046297c22c8005149900fe00389988013001c4cc800314ca28b40ea811d000e04b40048a61034e00a419540098002001c0968621247e14740018a2d1f86069452f83a11266298c16085b51f660a347e2400380020ca4000800319ba1274999800914ba0104027803f000618640238b4311fd011e000800914ba000c30c8cdd093a4c72020c04b14ca00040048139008205e453d4041800204e4467803f800206540208aef007d0106000803f03d60744001861919ba12740208ed314b90106001870f000200fc0f580030c32337424e831f143d00fe01f8cdf00822f0c6e2403f86fa0b6c000804702da346c0c68041000e0c743cb803f1a5a09aa023c377275e0df2020c00106ee0df4158804705ae015c38a8001000e011c0208815031a33740ce87cd007e0dec200826a8007001c0268003132d0136000805b009a008c028404d800e269400080071346013416b899d02ce337202dc0071332000466e849d108500e605c87dc8007000466e8003000e00e44d28001000e0b5c4ce8815064e4d544d1403980720002020c04100e10146003899e809f4694000404d8002337400484ca808f000466e80038006132a01fc00716c500f6040899c80770634000402f80620dec135402581ba02ba00ec4ab094a297200bd20f0001003e0c48076800b039c00740018002001c0048087000a174c517899d248e13e43c180a30c89001600084a9004a005c00e800500a200bc07a80d710be) (q (ReplayFast.packedGroup 5 0x64530400d88be0012005c00700210016003801b0002002c002812700b50016005800500060274051849d0002002430c8a5f00262974007830f001a24ca007c00f09ee4982009c09d01461274001807d010e00344998459004601da006c215143625dc531400b80160044530400b8022002c53f4005800a012c005c00b003d00164668005001a0002004c01500220024038800101261494059809d0146127404780130bde256404d40098042005c0044013811e004c18640098006002400a808f00020094453806e804b116422a8024804300440384009800600540138029011e00440008009004202241d4802a8043023c02d849d01664d02004c027002a00a404780110012003c010802f011200b404b402f811e016c24e90d10e0a18c4921850f01161e1c03a4021804e0054014808f00020ea494b808a8013009c00a8029011e000430c80210752022c24f8095001100ae047801110ce025a014c011014e01c2013c015011e002c010c08f003f13740004015802201cc047809d002a4ccc000401380261b1200ac49d0145004600d80010022297c00e80ad00290076001801b00ce297c24d845f14e9005600d801100024ccc52f40118006000430c8015003a007c05a8031009649ac01380af0022293200fc08f0c3226ec22f8a5c803b000c0d4845f003900569518001802a000c000802e802b000c00080290352007c0208021007200ac00a80448057259c020401f8006116401481a90006000400f807d043e00544ec401f800600040148039077606a40238087231637448c3802b006a007c8848033230a156c9dd84be806b000c0438047000200a401c83bb006a005c85d8397063a0d2c8294035800611642d3807f00ee01ac04e80bf004500a600d8029005f01a44ce81dd003a13e428887bd133d00a622f800280431164001401b8002000a00ac473015a010a001c007000600840908a65002a000c0108121011e006c014802f03a2023c02580351436047c531402f8042000c090808f002a4dea014c03d13da012200dc01500060084090808f003601e401e401b802a000c0108121014e0294230808f0fea01840188779080e074409f814d0a3e4164314907e802b000c0108121011e02bc00d8121011e00f400e803a8007000c4cc89a5133a0a8c2424003934a0e3c00189411345000e01b80210646011c1cb8999134a0d2400180a701560184301803102fe0052001c069023200a40d28061133e005c00183a1005e03a448b4037806e245c4d2838f1a9a01a201bc999134600dc66c89a4806f129401087830c6200dc4d2899725f64cd40c48b17133d00de3c183230e2e) (ReplayFast.packedGroup 1 0x1b0002001c004891d0015000600280070002000c053805b093a4ccc52e400b800e001400e80008007002c00680028017002c530874f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38832 : (runProg 6 (evenMask 217) (s38832,get4 s38832 0) p38832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h43 h46 h54 h61 h63 h64 h76 h84 h85 h91 h94 h103 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38832 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4350 u27 27) u91 91),(R Z7172 u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z5401,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1862 104),Z5988,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2956 121),Z6632,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4679 u117 117),(R Z7292 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5495 u27 27) u91 91) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2140,Z6142,Z2140,Z2140⟩,⟨Z3384,(R Z6769 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5017 u106 106) u117 117),(R Z7591 u28 28),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),Z5640,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2431,Z6314,Z2431,Z2431⟩,⟨Z3675,(R Z6879 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z652,(R Z5299 u117 117),(R (R Z7766 u28 28) u116 116),Z652⟩,⟨(R u1 Z1663 1),(R Z5769 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,(R Z6478 u85 85),Z2671,Z2671⟩,⟨Z3881,(R Z7036 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4408 u117 117),Z7208,(R u65 Z23 65)⟩,⟨Z899,(R (R Z5425 u27 27) u91 91),Z899,Z899⟩,⟨(R (R Z1920 u103 103) u117 117),Z6026,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z3046 121),Z6690,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z287,Z4926,Z7392,Z287⟩,⟨(R u7 Z1139 7),Z5524,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2244 43),Z6182,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3489,(R Z6794 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z456 12),Z5201,(R Z7632 u116 116),(R u12 Z456 12)⟩,⟨(R Z1340 u94 94),(R (R Z5668 u106 106) u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2507,Z6352,Z2507,Z2507⟩,⟨Z3758,Z6898,Z3758,Z3758⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5322 u27 27) u91 91),Z7795,(R (R Z703 u94 94) u110 110)⟩,⟨Z1718,(R Z5819 u117 117),Z1718,Z1718⟩,⟨(R (R Z2744 u54 54) u61 61),Z6512,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4192,Z7055,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4494,Z7245,(R u1 Z39 1)⟩,⟨(R u84 Z944 84),(R (R Z5446 u27 27) u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z1966 104),(R Z6064 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6720,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4950,Z7461,(R u7 Z317 7)⟩,⟨Z1197,Z5563,Z1197,Z1197⟩,⟨(R u12 Z2260 12),Z6220,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3548,(R Z6820 u85 85),Z3548,Z3548⟩⟩,⟨⟨(R u12 Z548 12),Z5222,(R Z7672 u85 85),(R u12 Z548 12)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5700,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2582 u54 54),(R Z6394 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3803,(R Z6934 u85 85),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z740 71),Z5352,(R Z7830 u116 116),(R u71 Z740 71)⟩,⟨(R Z1762 u106 106),Z5854,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2839 63),(R Z6556 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4264,Z7079,Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4580 u106 106),Z7266,(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5468 u27 27) u91 91) u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z2074 104),Z6108,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3331,(R Z6746 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z340 7),(R Z4981 u106 106),(R Z7520 u116 116),(R u7 Z340 7)⟩,⟨Z1222,(R Z5604 u117 117),Z1222,Z1222⟩,⟨(R (R Z2319 u46 46) u61 61),Z6272,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3616,Z6849,Z3616,Z3616⟩⟩,⟨⟨Z621,Z5263,(R Z7737 u28 28),Z621⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5734 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2634 u59 59),Z6440,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3859,(R Z6990 u116 116),Z3859,Z3859⟩⟩,⟨⟨Z787,Z5371,Z787,Z787⟩,⟨Z1826,Z5954,Z1826,Z1826⟩,⟨(R u104 Z2914 104),(R Z6594 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨Z4308,(R Z7130 u28 28),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4358 u27 27) u91 91),Z7185,(R u1 Z10 1)⟩,⟨(R u65 Z845 65),Z5406,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1874,Z5996,Z1874,Z1874⟩,⟨(R u121 Z2960 121),(R Z6646 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4684,Z7300,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R Z5500 u27 27) u91 91),Z1115,Z1115⟩,⟨Z2160,Z6154,Z2160,Z2160⟩,⟨Z3390,Z6780,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),Z5037,Z7597,(R u65 Z421 65)⟩,⟨Z1296,Z5645,Z1296,Z1296⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6322,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3710,Z6885,Z3710,Z3710⟩⟩,⟨⟨Z663,Z5305,Z7773,Z663⟩,⟨(R u1 Z1678 1),(R Z5774 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2678,(R (R Z6488 u85 85) u116 116),Z2678,Z2678⟩,⟨Z3885,(R Z7041 u85 85),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4430 u106 106),Z7220,(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R (R Z5431 u27 27) u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z6700,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z293,Z4931,Z7420,Z293⟩,⟨(R u7 Z1146 7),Z5530,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2248 43),Z6192,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3501,Z6803,Z3501,Z3501⟩⟩,⟨⟨(R Z487 u76 76),Z5206,(R (R Z7641 u85 85) u116 116),(R Z487 u76 76)⟩,⟨(R u84 Z1438 84),Z5682,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2518 57),Z6360,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,Z6902,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z710 7),Z5328,Z7812,(R u7 Z710 7)⟩,⟨Z1729,Z5826,Z1729,Z1729⟩,⟨(R u126 Z2815 126),Z6524,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4216 u106 106),Z7059,(R Z4216 u106 106),(R Z4216 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4514 u106 106),(R Z7251 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R (R Z5451 u27 27) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z6074,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6727,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4956 u27 27) u91 91) u106 106),Z7468,(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),Z5578,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6232,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3566,Z6832,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z555 12),Z5233,(R Z7688 u28 28),(R u12 Z555 12)⟩,⟨Z1553,(R Z5709 u106 106),Z1553,Z1553⟩,⟨Z2605,(R Z6404 u85 85),Z2605,Z2605⟩,⟨Z3825,Z6940,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z748 71),Z5357,Z7839,(R u71 Z748 71)⟩,⟨(R u43 Z1773 43),Z5860,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z6564 u28 28) u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R Z4275 u106 106),Z7084,(R Z4275 u106 106),(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4628,Z7272,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R Z5481 u27 27) u91 91),Z1032,Z1032⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6116,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z3341,Z6751,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z363 71),(R Z4987 u117 117),Z7535,(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R (R Z5613 u106 106) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2342 u110 110),(R Z6286 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3620,Z6859,Z3620,Z3620⟩⟩,⟨⟨Z628,(R Z5270 u106 106),(R Z7741 u28 28),Z628⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5739 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6448,Z2657,Z2657⟩,⟨Z3863,(R Z6998 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z799,(R Z5377 u106 106),Z799,Z799⟩,⟨Z1833,Z5962,Z1833,Z1833⟩,⟨(R u57 Z2936 57),Z6600,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4320 u27 27) u91 91),Z7141,(R (R Z4320 u27 27) u91 91),(R (R Z4320 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4363 u27 27) u91 91),Z7194,(R u1 Z15 1)⟩,⟨(R Z859 u85 85),(R Z5413 u117 117),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1885,Z6004,Z1885,Z1885⟩,⟨(R u121 Z2964 121),Z6658,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z261,Z4702,(R Z7339 u85 85),Z261⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R Z5506 u27 27) u91 91),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u43 Z2196 43),(R Z6164 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3445,Z6784,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),(R Z5047 u117 117),Z7615,(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5653 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6334,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3719,(R Z6889 u85 85),Z3719,Z3719⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5313 u27 27) u91 91),Z7778,(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5779 u106 106) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2691 u20 20),(R Z6496 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4060,Z7046,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4453 u117 117),(R Z7225 u116 116),(R u65 Z31 65)⟩,⟨Z909,(R (R Z5436 u27 27) u91 91),Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),Z6048,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6709 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z297,(R (R Z4937 u27 27) u91 91),(R Z7446 u28 28),Z297⟩,⟨(R u71 Z1163 71),(R Z5543 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6200,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3519,Z6810,Z3519,Z3519⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z5211 u27 27) u91 91),(R (R (R Z7650 u28 28) u85 85) u116 116),(R Z491 u106 106)⟩,⟨Z1459,(R Z5689 u117 117),Z1459,Z1459⟩,⟨(R u121 Z2547 121),Z6368,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,(R Z6907 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z719 7),Z5340,(R Z7817 u116 116),(R u7 Z719 7)⟩,⟨Z1741,(R Z5833 u117 117),Z1741,Z1741⟩,⟨Z2825,Z6532,Z2825,Z2825⟩,⟨(R Z4239 u117 117),(R Z7070 u85 85),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4539 u117 117),(R Z7256 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R (R Z5457 u27 27) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z6086,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,Z6733,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4964 u27 27) u91 91),Z7483,(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),Z5590,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6245 u85 85),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3591,(R Z6840 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z564 12),(R Z5243 u117 117),Z7701,(R u12 Z564 12)⟩,⟨(R Z1574 u27 27),(R Z5714 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2611,(R Z6412 u28 28),Z2611,Z2611⟩,⟨Z3830,(R Z6957 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z758,Z5361,Z7850,Z758⟩,⟨(R Z1814 u103 103),(R Z5869 u117 117),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6572,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z4290,Z7104,Z4290,Z4290⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4636 u117 117),Z7277,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R (R Z5485 u27 27) u91 91),Z1047,Z1047⟩,⟨Z2083,(R Z6124 u85 85),Z2083,Z2083⟩,⟨Z3355,Z6755,Z3355,Z3355⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5000,Z7563,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1242 57),Z5629,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨Z3645,Z6863,Z3645,Z3645⟩⟩,⟨⟨Z635,(R Z5275 u106 106),(R (R Z7746 u28 28) u116 116),Z635⟩,⟨Z1640,(R Z5748 u117 117),Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R (R Z6456 u28 28) u85 85),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3873,Z7005,Z3873,Z3873⟩⟩,⟨⟨(R Z806 u76 76),Z5390,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1846,Z5972,Z1846,Z1846⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6608,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,⟨(R (R Z4328 u27 27) u91 91),Z7154,(R (R Z4328 u27 27) u91 91),(R (R Z4328 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4384 u106 106),(R Z7200 u116 116),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R (R Z5420 u27 27) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1895,Z6016,Z1895,Z1895⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6668 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z268,Z4724,(R Z7358 u28 28),Z268⟩,⟨Z1129,Z5516,Z1129,Z1129⟩,⟨(R (R u43 Z2210 43) u59 59),Z6174,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3458,Z6789,Z3458,Z3458⟩⟩,⟨⟨Z440,Z5196,(R Z7628 u116 116),Z440⟩,⟨Z1328,Z5661,Z1328,Z1328⟩,⟨Z2487,(R Z6342 u116 116),Z2487,Z2487⟩,⟨Z3737,Z6893,Z3737,Z3737⟩⟩,⟨⟨Z689,(R (R (R Z5317 u27 27) u91 91) u106 106),Z7791,Z689⟩,⟨(R u65 Z1703 65),(R (R Z5784 u106 106) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2738,Z6504,Z2738,Z2738⟩,⟨(R Z4084 u106 106),(R Z7051 u116 116),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨Z35,Z4464,(R Z7234 u85 85),Z35⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5440 u27 27) u91 91),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1957,Z6058,Z1957,Z1957⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6714,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4946,(R Z7452 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),Z5559,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,Z6208,Z2256,Z2256⟩,⟨Z3534,Z6815,Z3534,Z3534⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5216 u27 27) u91 91),(R (R Z7658 u85 85) u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5695,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2563,Z6378,Z2563,Z2563⟩,⟨Z3795,(R Z6920 u85 85),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z725 7),Z5345,Z7822,(R u7 Z725 7)⟩,⟨Z1757,Z5845,Z1757,Z1757⟩,⟨Z2829,(R Z6544 u28 28),Z2829,Z2829⟩,⟨(R (R Z4254 u27 27) u91 91),Z7074,(R (R Z4254 u27 27) u91 91),(R (R Z4254 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4548,Z7261,(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R (R Z5462 u27 27) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2070 104),Z6098,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3323,Z6739,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z335 7),Z4971,(R Z7503 u85 85),(R u7 Z335 7)⟩,⟨Z1217,Z5600,Z1217,Z1217⟩,⟨Z2310,Z6260,Z2310,Z2310⟩,⟨Z3610,(R Z6845 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z606,Z5252,Z7719,Z606⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5728 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2620,Z6422,Z2620,Z2620⟩,⟨Z3837,(R Z6976 u85 85),Z3837,Z3837⟩⟩,⟨⟨Z774,Z5367,Z774,Z774⟩,⟨Z1818,Z5910,Z1818,Z1818⟩,⟨(R (R Z2900 u54 54) u64 64),Z6586,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4300 u117 117),Z7119,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4658 u117 117),Z7282,(R u84 Z183 84)⟩,⟨Z1079,(R (R (R Z5490 u27 27) u91 91) u117 117),Z1079,Z1079⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6132 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3373,Z6760,Z3373,Z3373⟩⟩,⟨⟨Z387,Z5010,(R Z7578 u28 28),Z387⟩,⟨(R u57 Z1254 57),(R Z5634 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6308,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3665,Z6868,Z3665,Z3665⟩⟩,⟨⟨Z647,Z5290,(R Z7755 u28 28),Z647⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5764 u106 106) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2665,(R Z6464 u85 85),Z2665,Z2665⟩,⟨Z3877,Z7021,Z3877,Z3877⟩⟩,⟨⟨Z811,Z5397,Z811,Z811⟩,⟨Z1853,Z5980,Z1853,Z1853⟩,⟨(R u121 Z2952 121),(R Z6622 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4340 u27 27) u91 91),Z7167,(R (R Z4340 u27 27) u91 91),(R (R Z4340 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4351 u27 27) u91 91),Z7173,(R u1 Z5 1)⟩,⟨(R u1 Z828 1),Z5403,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1868 u116 116),(R Z5990 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2957 121),Z6638,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4680 u117 117),(R Z7295 u85 85),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5496 u27 27) u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2151,Z6144,Z2151,Z2151⟩,⟨Z3385,Z6772,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z405 1),(R Z5018 u106 106),(R Z7593 u28 28),(R u1 Z405 1)⟩,⟨(R u121 Z1280 121),Z5641,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6316,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3677,(R Z6881 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z653,Z5301,(R (R Z7768 u28 28) u116 116),Z653⟩,⟨(R u1 Z1666 1),(R (R Z5770 u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2672,(R Z6480 u85 85),Z2672,Z2672⟩,⟨Z3882,Z7037,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4413,Z7209,(R u65 Z24 65)⟩,⟨(R u84 Z901 84),(R (R Z5426 u27 27) u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1921 u103 103) u117 117),Z6028,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6692,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z289,(R Z4927 u106 106),Z7407,Z289⟩,⟨(R u7 Z1141 7),Z5525,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2245 43),Z6184,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3491,Z6795,Z3491,Z3491⟩⟩,⟨⟨Z459,Z5202,(R (R Z7633 u28 28) u85 85),Z459⟩,⟨(R u84 Z1431 84),(R Z5669 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2509 57),(R Z6354 u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,(R Z6899 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5323 u27 27) u91 91) u117 117),(R Z7796 u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨Z1723,Z5820,Z1723,Z1723⟩,⟨(R u126 Z2809 126),Z6518,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4196 u27 27) u91 91),(R Z7056 u85 85),(R (R Z4196 u27 27) u91 91),(R (R Z4196 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4498 u117 117),(R Z7248 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),(R (R Z5448 u27 27) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,Z6068,Z1969,Z1969⟩,⟨(R u63 Z3231 63),Z6722,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4952 u27 27) u91 91),Z7465,(R u71 Z318 71)⟩,⟨Z1198,Z5574,Z1198,Z1198⟩,⟨(R u12 Z2261 12),Z6224,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3550,(R Z6822 u85 85),Z3550,Z3550⟩⟩,⟨⟨(R u12 Z550 12),Z5223,(R Z7674 u85 85),(R u12 Z550 12)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5702 u117 117),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2585 u54 54),(R Z6396 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3806,(R Z6936 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z742 71),(R Z5353 u106 106),Z7831,(R u71 Z742 71)⟩,⟨(R Z1763 u106 106),Z5855,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2840 63),(R Z6558 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4266,(R Z7080 u116 116),Z4266,Z4266⟩⟩⟩,⟨⟨⟨Z88,(R Z4582 u106 106),Z7269,Z88⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z2075 104),Z6110,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3333,Z6748,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z342 7),Z4983,(R Z7527 u28 28),(R u7 Z342 7)⟩,⟨Z1223,Z5606,Z1223,Z1223⟩,⟨(R (R Z2320 u46 46) u61 61),Z6280,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3617,Z6852,Z3617,Z3617⟩⟩,⟨⟨Z623,(R Z5264 u117 117),(R Z7738 u28 28),Z623⟩,⟨Z1606,Z5735,Z1606,Z1606⟩,⟨Z2651,(R Z6442 u116 116),Z2651,Z2651⟩,⟨Z3860,(R Z6992 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z788,(R Z5374 u106 106),Z788,Z788⟩,⟨Z1827,Z5956,Z1827,Z1827⟩,⟨(R u104 Z2920 104),(R Z6596 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R Z4314 u27 27) u91 91),(R Z7133 u28 28),(R (R Z4314 u27 27) u91 91),(R (R Z4314 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4360 u27 27) u91 91),Z7188,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z5409,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,Z5998,Z1876,Z1876⟩,⟨(R u121 Z2961 121),(R Z6648 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4688,(R Z7322 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5501 u27 27) u91 91),Z1118,Z1118⟩,⟨(R Z2161 u46 46),Z6156,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3437,(R Z6781 u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z422 65),Z5040,Z7601,(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5647 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6324,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3712,Z6886,Z3712,Z3712⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5307 u117 117),(R Z7774 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5775 u106 106) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R Z6490 u85 85),Z2680,Z2680⟩,⟨Z3886,Z7042,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4432 u106 106),Z7221,(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R (R Z5432 u27 27) u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1931,Z6040,Z1931,Z1931⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z6702 u116 116),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z294,(R Z4933 u117 117),(R Z7421 u116 116),Z294⟩,⟨(R u7 Z1148 7),Z5534,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6194 u28 28),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3505,(R Z6806 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5208 u27 27) u91 91),(R (R Z7643 u28 28) u85 85),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5683 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2535 121),(R Z6362 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,Z6903,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z713 7),Z5329,(R Z7813 u116 116),(R u7 Z713 7)⟩,⟨Z1734,(R Z5828 u117 117),Z1734,Z1734⟩,⟨(R u126 Z2816 126),(R Z6526 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4221,Z7061,Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4526,(R Z7253 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R (R Z5452 u27 27) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),Z6076,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6728,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4959 u27 27) u91 91),Z7470,(R u71 Z324 71)⟩,⟨Z1206,Z5584,Z1206,Z1206⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6236,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3568,Z6833,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z557 12),(R Z5237 u106 106),(R Z7690 u28 28),(R u12 Z557 12)⟩,⟨Z1556,(R Z5710 u106 106),Z1556,Z1556⟩,⟨(R Z2607 u116 116),Z6406,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3826,Z6942,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z749 71),Z5358,(R Z7840 u116 116),(R u71 Z749 71)⟩,⟨Z1788,(R Z5863 u117 117),Z1788,Z1788⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6566 u28 28),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨(R Z4276 u106 106),(R Z7085 u28 28),(R Z4276 u106 106),(R Z4276 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4630,Z7274,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R (R Z5482 u27 27) u91 91),Z1038,Z1038⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6118,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨Z3351,(R Z6752 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4989,(R Z7537 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1228,(R Z5615 u106 106),Z1228,Z1228⟩,⟨(R Z2344 u110 110),(R Z6288 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3633,Z6860,Z3633,Z3633⟩⟩,⟨⟨Z629,(R Z5271 u106 106),(R Z7742 u28 28),Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5741,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z6450 u85 85),Z2658,Z2658⟩,⟨Z3864,(R (R Z6999 u28 28) u116 116),Z3864,Z3864⟩⟩,⟨⟨Z800,(R (R Z5378 u106 106) u117 117),Z800,Z800⟩,⟨Z1834,Z5964,Z1834,Z1834⟩,⟨(R u57 Z2945 57),Z6602,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4322 u27 27) u91 91),(R Z7143 u116 116),(R (R Z4322 u27 27) u91 91),(R (R Z4322 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4364 u27 27) u91 91),Z7195,(R u1 Z16 1)⟩,⟨Z864,Z5415,Z864,Z864⟩,⟨Z1888,Z6006,Z1888,Z1888⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6661,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z264,Z4704,Z7345,Z264⟩,⟨(R (R Z1126 u85 85) u94 94),Z5509,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u43 Z2198 43),Z6168,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3446,Z6785,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),(R Z5052 u117 117),(R Z7621 u116 116),(R u65 Z430 65)⟩,⟨Z1316,Z5655,Z1316,Z1316⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6336,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3722,Z6890,Z3722,Z3722⟩⟩,⟨⟨Z679,(R (R Z5314 u27 27) u91 91),Z7779,Z679⟩,⟨(R u65 Z1698 65),(R Z5780 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2692 u20 20),Z6498,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R (R Z4064 u27 27) u91 91),Z7047,(R (R Z4064 u27 27) u91 91),(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4457,(R Z7227 u85 85),(R u65 Z32 65)⟩,⟨Z910,(R (R Z5437 u27 27) u91 91),Z910,Z910⟩,⟨(R u104 Z1951 104),Z6052,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z3120 u128 128),(R Z6710 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z298,Z4941,(R Z7449 u28 28),Z298⟩,⟨(R u71 Z1165 71),(R Z5544 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,Z6202,Z2253,Z2253⟩,⟨Z3521,Z6811,Z3521,Z3521⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R (R Z5212 u27 27) u91 91) u106 106),(R Z7652 u85 85),(R (R Z492 u76 76) u106 106)⟩,⟨Z1461,Z5691,Z1461,Z1461⟩,⟨(R u121 Z2548 121),Z6370,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,Z6910,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z720 7),Z5341,Z7819,(R u7 Z720 7)⟩,⟨Z1744,Z5835,Z1744,Z1744⟩,⟨Z2826,(R Z6536 u28 28),Z2826,Z2826⟩,⟨(R Z4240 u117 117),Z7071,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4543,Z7257,(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R (R Z5458 u27 27) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2067 104),Z6092,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3320,Z6735,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z330 71),Z4966,(R Z7484 u116 116),(R u71 Z330 71)⟩,⟨Z1212,Z5591,Z1212,Z1212⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6248 u85 85),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3596,(R Z6841 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5245,Z7714,(R (R u12 Z572 12) u28 28)⟩,⟨Z1581,(R Z5715 u106 106),Z1581,Z1581⟩,⟨(R Z2612 u116 116),Z6416,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3832,(R Z6961 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u12 Z764 12),(R Z5363 u106 106),(R Z7851 u116 116),(R u12 Z764 12)⟩,⟨(R Z1815 u107 107),Z5874,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2878,Z6574,Z2878,Z2878⟩,⟨Z4291,(R Z7105 u116 116),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4640,Z7279,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5486 u27 27) u91 91),Z1049,Z1049⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6126,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3357,Z6756,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z368 71),Z5006,(R Z7566 u116 116),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),Z5630,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨Z3649,Z6865,Z3649,Z3649⟩⟩,⟨⟨Z641,Z5286,(R Z7750 u28 28),Z641⟩,⟨Z1649,Z5750,Z1649,Z1649⟩,⟨(R Z2662 u116 116),(R Z6457 u85 85),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3874,Z7006,Z3874,Z3874⟩⟩,⟨⟨(R Z807 u76 76),(R Z5393 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R u121 Z2949 121),Z6614,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4330 u27 27) u91 91) u106 106),Z7155,(R (R (R Z4330 u27 27) u91 91) u106 106),(R (R (R Z4330 u27 27) u91 91) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4390,Z7201,(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6669,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z269,Z4921,(R Z7359 u28 28),Z269⟩,⟨(R u7 Z1132 7),(R Z5517 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6176,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3469,Z6790,Z3469,Z3469⟩⟩,⟨⟨Z446,Z5197,Z7629,Z446⟩,⟨(R Z1336 u94 94),(R Z5664 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u104 Z2489 104),(R Z6344 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3738,Z6894,Z3738,Z3738⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5319 u27 27) u91 91),(R Z7792 u116 116),(R Z700 u110 110)⟩,⟨(R u65 Z1704 65),(R Z5786 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6506,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4100,Z7052,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4474 u106 106),Z7241,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z5441 u27 27) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1960,Z6060,Z1960,Z1960⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6716,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z313 7),Z4947,Z7453,(R u7 Z313 7)⟩,⟨(R Z1177 u85 85),Z5560,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u12 Z2257 12),Z6210,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3545,(R Z6816 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5217 u27 27) u91 91),(R Z7659 u85 85),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5696,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2564,Z6380,Z2564,Z2564⟩,⟨Z3799,(R Z6922 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u71 Z733 71),Z5346,Z7827,(R u71 Z733 71)⟩,⟨(R Z1759 u106 106),(R Z5848 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u63 Z2830 63),(R Z6546 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R (R Z4256 u27 27) u91 91),Z7075,(R (R Z4256 u27 27) u91 91),(R (R Z4256 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4558 u106 106),Z7262,(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z5465 u27 27) u91 91) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2071 104),Z6100,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3324,Z6741,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z336 7),(R Z4975 u117 117),(R Z7508 u85 85),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5601,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2313,Z6262,Z2313,Z2313⟩,⟨Z3611,(R (R Z6846 u28 28) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z609,Z5256,Z7727,Z609⟩,⟨(R (R Z1602 u91 91) u127 127),Z5729,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2623,Z6424,Z2623,Z2623⟩,⟨Z3840,(R Z6978 u85 85),Z3840,Z3840⟩⟩,⟨⟨(R u12 Z775 12),Z5368,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1820,Z5918,Z1820,Z1820⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6588,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨Z4303,Z7124,Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4666,Z7287,(R u84 Z186 84)⟩,⟨Z1082,(R (R Z5491 u27 27) u91 91),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z6134,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,Z6761,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),(R Z5014 u106 106),(R Z7588 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5636,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2409 63),(R Z6310 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3666,Z6870,Z3666,Z3666⟩⟩,⟨⟨Z649,Z5292,(R Z7763 u28 28),Z649⟩,⟨(R Z1657 u128 128),(R Z5765 u106 106),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2667,(R Z6466 u85 85),Z2667,Z2667⟩,⟨Z3878,Z7023,Z3878,Z3878⟩⟩,⟨⟨(R u1 Z814 1),Z5398,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1855 104),(R Z5982 u85 85),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2953 121),(R Z6624 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4342 u27 27) u91 91),(R Z7168 u116 116),(R (R Z4342 u27 27) u91 91),(R (R Z4342 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4352 u27 27) u91 91),(R Z7176 u85 85),(R u1 Z6 1)⟩,⟨(R u1 Z830 1),(R Z5404 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,(R Z5992 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z6642,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4682,(R Z7297 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5497 u27 27) u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2157 u46 46),Z6146,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3386,Z6776,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),(R Z5019 u106 106),(R Z7594 u28 28),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R Z5643 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6318,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3707,(R Z6883 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z654,(R Z5303 u117 117),Z7769,Z654⟩,⟨(R u1 Z1672 1),(R Z5771 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,(R Z6484 u85 85),Z2674,Z2674⟩,⟨Z3883,Z7038,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4416,Z7211,(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1922 u117 117),Z6032,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3071,(R Z6694 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z290,Z4929,(R Z7413 u28 28),Z290⟩,⟨(R u7 Z1143 7),Z5527,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6188 u85 85),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3498,Z6799,Z3498,Z3498⟩⟩,⟨⟨Z472,Z5203,(R Z7634 u85 85),Z472⟩,⟨Z1433,(R Z5670 u106 106),Z1433,Z1433⟩,⟨(R u57 Z2512 57),(R Z6356 u85 85),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,Z6900,Z3760,Z3760⟩⟩,⟨⟨Z705,(R (R Z5324 u27 27) u91 91),Z7799,Z705⟩,⟨Z1724,Z5821,Z1724,Z1724⟩,⟨(R u126 Z2812 126),Z6520,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4197,Z7057,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4502,(R Z7249 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R (R Z5449 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1975 u110 110),Z6070,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6724,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4953 u27 27) u91 91),(R Z7466 u116 116),(R u71 Z319 71)⟩,⟨Z1202,Z5575,Z1202,Z1202⟩,⟨(R u12 Z2262 12),(R Z6226 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3563,(R Z6826 u85 85),Z3563,Z3563⟩⟩,⟨⟨(R u12 Z551 12),Z5227,(R Z7682 u85 85),(R u12 Z551 12)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5703 u117 117),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R Z2586 u54 54),Z6398,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3808,Z6937,Z3808,Z3808⟩⟩,⟨⟨(R u71 Z745 71),Z5355,(R Z7832 u116 116),(R u71 Z745 71)⟩,⟨(R Z1764 u106 106),(R Z5857 u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2848,(R Z6560 u28 28),Z2848,Z2848⟩,⟨Z4271,Z7081,Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4584 u106 106),(R Z7270 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5470 u27 27) u91 91) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2076 104),Z6112,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3335,Z6749,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z361 71),Z4985,(R (R Z7529 u28 28) u116 116),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z5609 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2334,Z6281,Z2334,Z2334⟩,⟨Z3618,Z6853,Z3618,Z3618⟩⟩,⟨⟨Z625,Z5266,(R (R Z7739 u28 28) u116 116),Z625⟩,⟨Z1614,Z5736,Z1614,Z1614⟩,⟨Z2655,(R Z6444 u116 116),Z2655,Z2655⟩,⟨Z3861,(R Z6994 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z794,(R Z5375 u106 106),Z794,Z794⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨(R (R Z2926 u116 116) u128 128),Z6597,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4316 u27 27) u91 91),(R Z7134 u28 28),(R (R Z4316 u27 27) u91 91),(R (R Z4316 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4361 u27 27) u91 91),Z7191,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z5410,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6000,Z1879,Z1879⟩,⟨(R u121 Z2962 121),Z6650,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4696 u117 117),Z7323,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R (R Z5503 u27 27) u91 91) u117 117),Z1121,Z1121⟩,⟨(R Z2162 u46 46),Z6160,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3441,Z6782,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R Z5043 u117 117),Z7602,(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5648 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2454,Z6326,Z2454,Z2454⟩,⟨Z3713,Z6887,Z3713,Z3713⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5308 u117 117),Z7775,(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5776 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,(R Z6492 u85 85),Z2683,Z2683⟩,⟨(R (R Z3914 u27 27) u91 91),(R Z7043 u28 28),(R (R Z3914 u27 27) u91 91),(R (R Z3914 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4446,Z7223,(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6044,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3107,(R Z6704 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z295,Z4934,Z7440,Z295⟩,⟨(R u7 Z1149 7),(R Z5538 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2250 43),(R Z6196 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3506,(R Z6808 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R Z5209 u27 27) u91 91),(R (R Z7645 u28 28) u85 85),(R (R Z489 u76 76) u106 106)⟩,⟨Z1447,Z5684,Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R Z6364 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,(R Z6905 u85 85),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z714 7),Z5335,Z7814,(R u7 Z714 7)⟩,⟨Z1735,Z5829,Z1735,Z1735⟩,⟨(R u126 Z2818 126),(R Z6528 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4224,Z7067,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4531,(R Z7254 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z6078,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,Z6731,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4960 u27 27) u91 91),(R Z7472 u116 116),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),Z5587,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6240,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3570,Z6835,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z559 12),Z5239,(R Z7693 u28 28),(R u12 Z559 12)⟩,⟨(R u63 Z1557 63),(R Z5712 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2608 u116 116),Z6408,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3827,Z6943,Z3827,Z3827⟩⟩,⟨⟨(R u71 Z751 71),(R Z5359 u117 117),(R Z7842 u116 116),(R u71 Z751 71)⟩,⟨Z1794,(R Z5864 u117 117),Z1794,Z1794⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6568 u28 28),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z4286,(R Z7093 u116 116),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4632,Z7275,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z5483 u27 27) u91 91),Z1044,Z1044⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6120,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z3352,Z6753,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z365 71),(R Z4992 u106 106),Z7551,(R u71 Z365 71)⟩,⟨Z1232,Z5626,Z1232,Z1232⟩,⟨(R Z2345 u110 110),Z6292,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3642,(R Z6861 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z631,(R Z5272 u106 106),(R Z7744 u28 28),Z631⟩,⟨Z1637,Z5744,Z1637,Z1637⟩,⟨Z2659,(R Z6452 u85 85),Z2659,Z2659⟩,⟨Z3866,Z7001,Z3866,Z3866⟩⟩,⟨⟨Z804,(R Z5379 u106 106),Z804,Z804⟩,⟨Z1838,Z5968,Z1838,Z1838⟩,⟨(R u57 Z2946 57),Z6604,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4323 u27 27) u91 91),(R Z7150 u116 116),(R (R Z4323 u27 27) u91 91),(R (R Z4323 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4369,Z7198,(R u1 Z17 1)⟩,⟨Z882,(R (R Z5418 u27 27) u91 91),Z882,Z882⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6664,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z265,(R Z4712 u117 117),(R Z7353 u28 28),Z265⟩,⟨(R (R Z1127 u85 85) u94 94),Z5510,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u43 Z2202 43),Z6170,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3447,Z6786,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z431 65),Z5054,Z7622,(R u65 Z431 65)⟩,⟨Z1317,Z5656,Z1317,Z1317⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6338,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3733,(R Z6891 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z680,(R (R Z5315 u27 27) u91 91),Z7783,Z680⟩,⟨(R u65 Z1700 65),(R Z5781 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2731,Z6500,Z2731,Z2731⟩,⟨Z4074,Z7049,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4458,(R Z7231 u85 85),(R u65 Z33 65)⟩,⟨Z915,(R (R Z5438 u27 27) u91 91),Z915,Z915⟩,⟨(R u104 Z1953 104),(R Z6054 u85 85),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6712 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4942 u106 106),(R Z7450 u28 28),(R u7 Z303 7)⟩,⟨(R u71 Z1172 71),(R Z5545 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,Z6204,Z2254,Z2254⟩,⟨Z3524,Z6812,Z3524,Z3524⟩⟩,⟨⟨Z493,(R (R Z5214 u27 27) u91 91),(R Z7653 u85 85),Z493⟩,⟨Z1464,Z5693,Z1464,Z1464⟩,⟨(R Z2556 u117 117),Z6374,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3783,Z6911,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z722 7),(R Z5342 u106 106),Z7820,(R u7 Z722 7)⟩,⟨Z1750,Z5840,Z1750,Z1750⟩,⟨(R u63 Z2827 63),(R Z6538 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4245,(R Z7072 u28 28),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4544,Z7258,(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R (R Z5459 u27 27) u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z2068 104),(R Z6094 u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3321,Z6737,Z3321,Z3321⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4967,(R Z7488 u116 116),(R (R u71 Z333 71) u103 103)⟩,⟨(R u84 Z1213 84),Z5596,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2295,Z6252,Z2295,Z2295⟩,⟨Z3608,(R Z6842 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z599,(R Z5248 u106 106),Z7715,Z599⟩,⟨Z1582,Z5725,Z1582,Z1582⟩,⟨Z2613,Z6418,Z2613,Z2613⟩,⟨Z3833,(R (R Z6972 u28 28) u85 85),Z3833,Z3833⟩⟩,⟨⟨(R u12 Z770 12),Z5365,(R Z7852 u116 116),(R u12 Z770 12)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5886,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2885,Z6576,Z2885,Z2885⟩,⟨Z4292,(R Z7107 u85 85),Z4292,Z4292⟩⟩⟩,⟨⟨⟨Z141,Z4642,Z7280,Z141⟩,⟨Z1076,(R (R Z5488 u27 27) u91 91),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6128,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,Z6757,Z3359,Z3359⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5007,(R Z7571 u85 85),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1245 57),Z5632,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2402 43),(R Z6304 u85 85),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3661,Z6866,Z3661,Z3661⟩⟩,⟨⟨Z644,Z5287,(R (R Z7752 u28 28) u116 116),Z644⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5761 u106 106),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),(R Z6460 u85 85),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3875,(R Z7007 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R Z809 u76 76),Z5394,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 Z1849 104),Z5976,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2950 121),Z6618,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R (R Z4332 u27 27) u91 91) u106 106),(R Z7156 u116 116),(R (R (R Z4332 u27 27) u91 91) u106 106),(R (R (R Z4332 u27 27) u91 91) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4392,(R Z7203 u85 85),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R (R Z5423 u27 27) u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1902,(R Z6022 u116 116),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6672,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z270,(R (R Z4922 u27 27) u91 91),Z7363,Z270⟩,⟨(R u7 Z1135 7),Z5518,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨Z3472,(R Z6791 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z452 12),(R Z5198 u106 106),(R Z7630 u116 116),(R u12 Z452 12)⟩,⟨(R Z1337 u94 94),(R Z5665 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u104 Z2498 104),Z6345,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3739,Z6895,Z3739,Z3739⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5320 u27 27) u91 91),Z7793,(R (R Z701 u94 94) u110 110)⟩,⟨Z1706,Z5817,Z1706,Z1706⟩,⟨(R (R Z2741 u54 54) u61 61),Z6508,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4114,Z7053,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4486,Z7242,(R u1 Z37 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5443 u27 27) u91 91),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 Z1962 104),(R Z6061 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z3197 126),Z6717,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4948 u117 117),Z7457,(R u7 Z315 7)⟩,⟨Z1182,Z5561,Z1182,Z1182⟩,⟨(R u12 Z2258 12),Z6212,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3546,Z6817,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z5218 u27 27) u91 91) u117 117),(R Z7663 u85 85),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5698 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,Z6386,Z2576,Z2576⟩,⟨Z3800,Z6923,Z3800,Z3800⟩⟩,⟨⟨(R u71 Z736 71),(R Z5348 u117 117),(R Z7828 u116 116),(R u71 Z736 71)⟩,⟨(R Z1760 u106 106),Z5850,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 Z2833 63),(R Z6548 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4260,Z7076,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4562 u106 106),(R Z7263 u116 116),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5466 u27 27) u91 91) u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2072 104),Z6102,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3325,Z6744,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z337 7),Z4977,(R (R Z7510 u85 85) u116 116),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5602,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6264,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3613,(R Z6847 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z615,Z5261,Z7729,Z615⟩,⟨(R Z1603 u127 127),Z5730,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2629,Z6428,Z2629,Z2629⟩,⟨Z3854,(R (R Z6980 u85 85) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u12 Z777 12),(R Z5369 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1821,Z5942,Z1821,Z1821⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6590,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨Z4304,(R Z7128 u28 28),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4668,(R Z7288 u116 116),(R Z189 u76 76)⟩,⟨Z1088,(R (R Z5492 u27 27) u91 91),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6136,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z6762 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),(R Z5015 u106 106),(R Z7589 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5638,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6312 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3668,Z6871,Z3668,Z3668⟩⟩,⟨⟨Z650,Z5296,(R (R Z7764 u28 28) u116 116),Z650⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5766 u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2668,(R Z6468 u85 85),Z2668,Z2668⟩,⟨Z3879,Z7031,Z3879,Z3879⟩⟩,⟨⟨(R u1 Z817 1),(R Z5399 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1857 104),(R Z5984 u85 85),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2954 121),Z6626,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4344 u27 27) u91 91),Z7169,(R (R Z4344 u27 27) u91 91),(R (R Z4344 u27 27) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4356 u27 27) u91 91) u117 117),Z7179,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z5405,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,Z5994,Z1873,Z1873⟩,⟨(R u121 Z2959 121),Z6644,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4683,Z7298,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1114,Z1114⟩,⟨(R Z2159 u46 46),Z6148,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3388,Z6779,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),Z5036,(R Z7596 u28 28),(R u65 Z418 65)⟩,⟨Z1288,Z5644,Z1288,Z1288⟩,⟨(R (R Z2451 u103 103) u127 127),Z6320,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3708,Z6884,Z3708,Z3708⟩⟩,⟨⟨Z657,Z5304,Z7772,Z657⟩,⟨(R u1 Z1677 1),(R Z5772 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2677,(R (R Z6486 u85 85) u116 116),Z2677,Z2677⟩,⟨Z3884,Z7040,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4422,(R Z7217 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R (R Z5429 u27 27) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6034,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z3092 u59 59) u64 64),Z6698,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z291,Z4930,Z7419,Z291⟩,⟨(R u7 Z1145 7),(R Z5528 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2247 43),Z6190,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3500,Z6802,Z3500,Z3500⟩⟩,⟨⟨Z483,(R Z5204 u117 117),(R Z7639 u85 85),Z483⟩,⟨(R u84 Z1435 84),Z5680,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2515 57),Z6358,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3762,Z6901,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5325 u27 27) u91 91),(R Z7801 u116 116),(R u7 Z707 7)⟩,⟨Z1726,(R Z5824 u117 117),Z1726,Z1726⟩,⟨(R u126 Z2813 126),Z6522,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4200,(R Z7058 u28 28),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4506,(R Z7250 u28 28),(R u1 Z42 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5450 u27 27) u91 91) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1990 7),Z6072,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6725,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4954 u27 27) u91 91),Z7467,(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),(R Z5577 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2285,(R Z6228 u116 116),Z2285,Z2285⟩,⟨Z3564,Z6830,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z553 12),(R Z5231 u117 117),(R Z7684 u85 85),(R u12 Z553 12)⟩,⟨(R Z1499 u85 85),Z5705,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2596,Z6400,Z2596,Z2596⟩,⟨Z3823,Z6939,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z746 71),Z5356,Z7837,(R u71 Z746 71)⟩,⟨Z1765,(R Z5858 u117 117),Z1765,Z1765⟩,⟨Z2858,(R (R Z6562 u28 28) u116 116),Z2858,Z2858⟩,⟨(R Z4274 u106 106),(R Z7083 u85 85),(R Z4274 u106 106),(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4622,Z7271,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1025,Z1025⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6114,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z3337,Z6750,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z362 71),Z4986,Z7531,(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),(R Z5610 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,⟨Z3619,Z6856,Z3619,Z3619⟩⟩,⟨⟨Z626,(R Z5269 u106 106),(R Z7740 u28 28),Z626⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5738,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,Z6446,Z2656,Z2656⟩,⟨Z3862,(R Z6997 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z798,(R Z5376 u106 106),Z798,Z798⟩,⟨Z1832,Z5960,Z1832,Z1832⟩,⟨(R u57 Z2935 57),Z6598,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4318 u27 27) u91 91),(R (R Z7135 u28 28) u116 116),(R (R Z4318 u27 27) u91 91),(R (R Z4318 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4362 u27 27) u91 91),(R Z7192 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z5412 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1883,Z6002,Z1883,Z1883⟩,⟨(R u121 Z2963 121),Z6652,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,Z4698,(R (R Z7333 u28 28) u85 85),Z247⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R (R Z5504 u27 27) u91 91) u117 117),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u43 Z2194 43),(R Z6162 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3443,(R Z6783 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),Z5045,Z7612,(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),Z5650,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6328,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3715,Z6888,Z3715,Z3715⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5310,Z7776,(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5777 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2690 u20 20),(R Z6494 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4058,Z7044,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4450,Z7224,(R u65 Z30 65)⟩,⟨Z908,(R (R Z5435 u27 27) u91 91),Z908,Z908⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6046,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6708,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z296,Z4935,(R Z7444 u28 28),Z296⟩,⟨(R u71 Z1161 71),Z5540,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6198,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3517,Z6809,Z3517,Z3517⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z5210 u27 27) u91 91),(R (R Z7648 u28 28) u85 85),(R (R Z490 u76 76) u106 106)⟩,⟨Z1458,Z5685,Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z6366,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,Z6906,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z716 7),Z5338,(R Z7815 u116 116),(R u7 Z716 7)⟩,⟨Z1739,(R Z5832 u117 117),Z1739,Z1739⟩,⟨(R Z2821 u117 117),Z6530,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4232,Z7069,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4532,(R (R Z7255 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R (R Z5456 u27 27) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,Z6732,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4963 u27 27) u91 91),Z7475,(R u71 Z327 71)⟩,⟨(R Z1208 u20 20),(R Z5588 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6244,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3589,(R Z6839 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z561 12),Z5241,(R (R Z7695 u28 28) u116 116),(R u12 Z561 12)⟩,⟨(R u63 Z1562 63),(R (R Z5713 u106 106) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2610 u116 116),(R Z6410 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3829,Z6955,Z3829,Z3829⟩⟩,⟨⟨Z754,Z5360,(R Z7849 u116 116),Z754⟩,⟨(R (R Z1813 u103 103) u107 107),Z5866,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6570,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4288,(R Z7097 u28 28),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4634 u117 117),(R Z7276 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R (R Z5484 u27 27) u91 91) u117 117),Z1046,Z1046⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z6122 u85 85),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨Z3353,(R Z6754 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),(R Z4998 u117 117),Z7553,(R u71 Z366 71)⟩,⟨Z1235,(R Z5628 u117 117),Z1235,Z1235⟩,⟨(R Z2346 u110 110),Z6296,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3644,Z6862,Z3644,Z3644⟩⟩,⟨⟨Z632,(R (R Z5273 u106 106) u117 117),(R Z7745 u28 28),Z632⟩,⟨Z1638,Z5745,Z1638,Z1638⟩,⟨(R Z2660 u116 116),(R (R Z6454 u28 28) u85 85),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3868,Z7002,Z3868,Z3868⟩⟩,⟨⟨(R Z805 u76 76),(R Z5380 u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1845 104),Z5970,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2947 57),Z6606,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4326 u27 27) u91 91),Z7152,(R (R Z4326 u27 27) u91 91),(R (R Z4326 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4372,Z7199,(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R (R Z5419 u27 27) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,Z6014,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6666 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z267,(R Z4716 u117 117),(R Z7354 u28 28),Z267⟩,⟨(R Z1128 u94 94),Z5513,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u43 Z2207 43),Z6172,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3456,Z6787,Z3456,Z3456⟩⟩,⟨⟨Z436,(R (R Z5193 u27 27) u91 91),Z7627,Z436⟩,⟨Z1322,Z5657,Z1322,Z1322⟩,⟨(R u104 Z2485 104),Z6340,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3735,Z6892,Z3735,Z3735⟩⟩,⟨⟨Z683,(R (R Z5316 u27 27) u91 91),(R Z7785 u116 116),Z683⟩,⟨(R u65 Z1701 65),(R (R Z5783 u106 106) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z6502,Z2735,Z2735⟩,⟨(R Z4082 u106 106),Z7050,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4462,(R Z7232 u85 85),(R u65 Z34 65)⟩,⟨Z917,(R (R (R Z5439 u27 27) u91 91) u117 117),Z917,Z917⟩,⟨(R u104 Z1954 104),(R Z6056 u85 85),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6713,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4945,(R (R Z7451 u28 28) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R Z5549 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2255 12),Z6206,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3531,Z6814,Z3531,Z3531⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5215 u27 27) u91 91),(R Z7656 u85 85),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5694 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,Z6376,Z2560,Z2560⟩,⟨Z3786,Z6913,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z723 7),Z5344,(R Z7821 u116 116),(R u7 Z723 7)⟩,⟨Z1754,Z5841,Z1754,Z1754⟩,⟨Z2828,(R Z6542 u28 28),Z2828,Z2828⟩,⟨Z4248,Z7073,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4546,Z7259,(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z2069 104),(R Z6096 u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3322,(R Z6738 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z334,Z4968,(R (R Z7502 u28 28) u85 85),Z334⟩,⟨(R u84 Z1215 84),(R Z5598 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2306,(R Z6256 u28 28),Z2306,Z2306⟩,⟨Z3609,(R Z6844 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z605,Z5250,Z7717,Z605⟩,⟨(R Z1600 u91 91),Z5727,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2619,Z6420,Z2619,Z2619⟩,⟨Z3835,(R Z6973 u85 85),Z3835,Z3835⟩⟩,⟨⟨(R u12 Z771 12),Z5366,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5906 u85 85),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6580,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R Z4299 u117 117),(R Z7114 u85 85),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4644,(R Z7281 u116 116),(R Z164 u20 20)⟩,⟨Z1077,(R (R Z5489 u27 27) u91 91),Z1077,Z1077⟩,⟨(R u57 Z2093 57),(R Z6130 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,Z6758,Z3372,Z3372⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5008 u117 117),(R Z7577 u85 85),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1253 57),Z5633,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u63 Z2404 63),Z6306,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3663,(R Z6867 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z646,(R Z5288 u117 117),(R Z7753 u28 28),Z646⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5763 u106 106),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2664 u116 116),(R Z6462 u85 85),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3876,Z7018,Z3876,Z3876⟩⟩,⟨⟨(R Z810 u76 76),Z5395,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1851 104),Z5978,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2951 121),Z6620,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4338 u27 27) u91 91),Z7159,(R (R Z4338 u27 27) u91 91),(R (R Z4338 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4406 u117 117),Z7204,(R u65 Z22 65)⟩,⟨Z897,(R (R Z5424 u27 27) u91 91),Z897,Z897⟩,⟨(R Z1919 u103 103),(R Z6024 u116 116),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6689,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z272,Z4925,Z7367,Z272⟩,⟨(R u7 Z1137 7),(R Z5522 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2243 43),Z6180,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3488,Z6792,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z453 12),Z5200,Z7631,(R u12 Z453 12)⟩,⟨(R Z1339 u94 94),(R Z5666 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6348,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3756,Z6897,Z3756,Z3756⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5321 u27 27) u91 91),(R Z7794 u116 116),(R (R Z702 u94 94) u110 110)⟩,⟨Z1712,Z5818,Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),Z6510,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4116,Z7054,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4490,Z7244,(R u1 Z38 1)⟩,⟨(R Z943 u27 27),(R (R (R Z5444 u27 27) u91 91) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1963 104),(R Z6062 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3204 126),(R Z6719 u85 85),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4949,(R Z7459 u116 116),(R u7 Z316 7)⟩,⟨Z1184,(R Z5562 u117 117),Z1184,Z1184⟩,⟨Z2259,Z6218,Z2259,Z2259⟩,⟨Z3547,(R Z6818 u85 85),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5220 u27 27) u91 91),(R Z7669 u85 85),(R u12 Z547 12)⟩,⟨Z1485,Z5699,Z1485,Z1485⟩,⟨(R Z2581 u54 54),Z6392,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3801,Z6925,Z3801,Z3801⟩⟩,⟨⟨(R u71 Z739 71),Z5350,Z7829,(R u71 Z739 71)⟩,⟨Z1761,(R Z5853 u117 117),Z1761,Z1761⟩,⟨(R u63 Z2836 63),(R Z6554 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4262,Z7078,Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4564 u106 106),Z7265,(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5467 u27 27) u91 91) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2073 104),Z6104,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3326,Z6745,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),Z4979,Z7518,(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),Z5603,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6268,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3615,Z6848,Z3615,Z3615⟩⟩,⟨⟨Z620,Z5262,(R Z7732 u116 116),Z620⟩,⟨(R (R Z1604 u91 91) u127 127),Z5732,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2632,Z6434,Z2632,Z2632⟩,⟨Z3858,Z6988,Z3858,Z3858⟩⟩,⟨⟨Z782,Z5370,Z782,Z782⟩,⟨Z1822,Z5950,Z1822,Z1822⟩,⟨(R u104 Z2907 104),Z6592,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨Z4306,(R Z7129 u28 28),Z4306,Z4306⟩⟩⟩,⟨⟨⟨Z194,Z4674,Z7289,Z194⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5494 u27 27) u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6138,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3382,Z6763,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R Z5016 u106 106),(R Z7590 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z5639 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2415 63),Z6313,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3670,Z6878,Z3670,Z3670⟩⟩,⟨⟨Z651,Z5298,(R Z7765 u28 28),Z651⟩,⟨Z1659,(R Z5768 u106 106),Z1659,Z1659⟩,⟨Z2669,(R Z6472 u85 85),Z2669,Z2669⟩,⟨Z3880,Z7033,Z3880,Z3880⟩⟩,⟨⟨(R u1 Z823 1),Z5400,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,Z5986,Z1859,Z1859⟩,⟨(R u121 Z2955 121),Z6628,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4346 u27 27) u91 91),(R Z7170 u116 116),(R (R Z4346 u27 27) u91 91),(R (R Z4346 u27 27) u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38832 ok38832)
