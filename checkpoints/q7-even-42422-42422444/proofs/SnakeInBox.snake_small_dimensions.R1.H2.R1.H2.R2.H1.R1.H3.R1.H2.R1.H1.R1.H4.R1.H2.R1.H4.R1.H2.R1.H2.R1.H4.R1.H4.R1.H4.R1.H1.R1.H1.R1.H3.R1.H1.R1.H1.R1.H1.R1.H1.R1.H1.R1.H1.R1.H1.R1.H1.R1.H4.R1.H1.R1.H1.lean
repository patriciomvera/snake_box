import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080969471201902599) (lf 1071961172301643838) (lf 57349)) (node (lf 125906229502117) (lf 1026915280154820652) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 123159932829786) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974951) (lf 1130534363252768862) (lf 974951) (lf 974951))) (node (node (lf 900799099506311300) (lf 1117019160754192486) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 9150593965840568942644) (lf 4228243495) (lf 4228243495)) (node (lf 48384216432660) (lf 134699302060040) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227927) (lf 738667307118788620) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 1117009263874179096) (lf 1204243) (lf 1204243)) (node (lf 136902151184565) (lf 125351439925302) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181475939) (lf 137999446966298) (lf 7181475939) (lf 7181475939)) (node (lf 3211615) (lf 891800691847462932) (lf 3211615) (lf 3211615))) (node (node (lf 4228128799) (lf 8855392004271011168284) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 8855473088855513284672) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 16845832234) (lf 1957999) (lf 1957999)) (node (lf 1080958476085461003) (lf 999887085186564128) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1335429) (lf 1026932874555457612) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 98963160481844) (lf 12416589991) (lf 12416589991)) (node (lf 130305886871693) (lf 136354877866086) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056411) (lf 7010438362724686807048) (lf 2056411) (lf 2056411))) (node (node (lf 112710479093893) (lf 954857684640038936) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 918839882200645686) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930377) (lf 1130514566540247052) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195173) (lf 747674506507796492) (lf 3195173) (lf 3195173))) (node (node (lf 46732801187861) (lf 131948912394264) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 13423296570) (lf 35738356244535) (lf 35738356244535)) (node (lf 57181383196708) (lf 137999447048224) (lf 57181383196708) (lf 57181383196708)) (node (lf 136348770959367) (lf 855780690384781332) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 35736342749209) (lf 7822230229749414133804) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907840311491) (lf 1080983770759037018) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957436235950) (lf 1103492971191943216) (lf 131957436235950) (lf 131957436235950)) (node (lf 1008905281906409524) (lf 891813892429758502) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 2483101701) (lf 15301927012) (lf 2483101701) (lf 2483101701)) (node (lf 32438747488291) (lf 1008916279774150708) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731143) (lf 1117015860944126048) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 747672307753074696) (lf 3219847) (lf 3219847))) (node (node (lf 1187975) (lf 112155286749208) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 136352864600118) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 137453853434066) (lf 138000520839188) (lf 137453853434066) (lf 137453853434066)) (node (lf 3326257) (lf 909804095509184524) (lf 3326257) (lf 3326257))) (node (node (lf 48930482233367) (lf 8486313007608072929308) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565935583390) (lf 8855419042361449857082) (lf 105565935583390) (lf 105565935583390)) (node (lf 127008828350631) (lf 1130500274499485732) (lf 127008828350631) (lf 127008828350631)) (node (lf 125351036649483) (lf 8191102048734865047574) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 123708011454609) (lf 7527109346167288709164) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 16175169712) (lf 134704671424600) (lf 16175169712) (lf 16175169712)) (node (lf 125353654517814) (lf 891817184522125354) (lf 125353654517814) (lf 125353654517814)))) (node (node (node (lf 188423) (lf 119856096428122) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 8855392017465150701620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1103472077786349576) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 972878683709308936) (lf 3244301) (lf 3244301))) (node (node (lf 2214731789) (lf 1026926274868150296) (lf 2214731789) (lf 2214731789)) (node (lf 3557179428) (lf 15033172022) (lf 3557179428) (lf 3557179428)) (node (lf 123160269275294) (lf 138004682096660) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195211) (lf 855766396733407252) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 8043618171436002656284) (lf 1286173) (lf 1286173)) (node (lf 106115624206496) (lf 119859653066816) (lf 106115624206496) (lf 106115624206496)) (node (lf 1621361844068098150) (lf 134702523793446) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 1008892087766876188) (lf 101166210138138) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 1351717) (lf 8265096202707324796972) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1117004865827848268) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023603) (lf 1103500669115629636) (lf 2023603) (lf 2023603)) (node (lf 1035930178205564986) (lf 909834889216999492) (lf 1035930178205564986) (lf 1035930178205564986))))) (node (node (node (node (lf 548869) (lf 116561655423060) (lf 1071967769371410506) (lf 548869)) (node (lf 56628540203047) (lf 9150620983040286703660) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 136354072559706) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16645021926) (lf 5534653800828964536328) (lf 16645021926) (lf 16645021926))) (node (node (lf 352267) (lf 774704900767711256) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 864793387331960886) (lf 12819243183) (lf 12819243183)) (node (lf 134154915848388) (lf 1130485979237498892) (lf 134154915848388) (lf 134154915848388)) (node (lf 3162395) (lf 101164465160204) (lf 3162395) (lf 3162395))) (node (node (lf 1812127763) (lf 15435874328) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1080990361923141686) (lf 1531963) (lf 1531963)) (node (lf 7181459491) (lf 138000520839194) (lf 7181459491) (lf 7181459491)) (node (lf 3342687) (lf 1071944679626637332) (lf 3342687) (lf 3342687))) (node (node (lf 6375596059) (lf 125354795368476) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 112163608674380) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 138002265882666) (lf 7584211047) (lf 7584211047)) (node (lf 98959670804491) (lf 90166933143588) (lf 98959670804491) (lf 98959670804491)))) (node (node (node (lf 1335431) (lf 1080976068271767563) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 7822257255745224917044) (lf 11879620745) (lf 11879620745)) (node (lf 129756131049612) (lf 8412724223781565628506) (lf 129756131049612) (lf 129756131049612)) (node (lf 16779215084) (lf 74769609474056) (lf 16779215084) (lf 16779215084))) (node (node (lf 7527046280383705464964) (lf 1116987273641295896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124835161333661712) (lf 1008911876090232886) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 136354006204616) (lf 134700240912404) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 891789696731136012) (lf 3227943) (lf 3227943))) (node (node (lf 30238650343447) (lf 774704901438930972) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592303) (lf 1117002671233892410) (lf 4362592303) (lf 4362592303)) (node (lf 1099004218327990436) (lf 1130507970812559392) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 9328574488) (lf 12348882964) (lf 9328574488) (lf 9328574488))) (node (node (lf 35736342700049) (lf 9150395803058917769260) (lf 35736342700049) (lf 35736342700049)) (node (lf 112713432342661) (lf 125357748207716) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407076245678) (lf 1130525564072607792) (lf 131407076245678) (lf 131407076245678)) (node (lf 1080962875944468532) (lf 101166210678822) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 4630618117) (lf 868363) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1117002670831239220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 9150621013826612281444) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 7453232278088559411208) (lf 3293443) (lf 3293443))) (node (node (lf 1302667) (lf 123151745204248) (lf 1302667) (lf 1302667)) (node (lf 3557187619) (lf 1026932871938015286) (lf 3557187619) (lf 3557187619)) (node (lf 1826911) (lf 138001460477972) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 855785093665898508) (lf 3178821) (lf 3178821))) (node (node (lf 48929945329673) (lf 864776894657511452) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 1080966172667363386) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 1103490771363348516) (lf 135805189808295) (lf 135805189808295)) (node (lf 131950724382744) (lf 972878684648833046) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 1008911880453079184) (lf 9150422824656682041388) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106338197510) (lf 126457528238156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811091) (lf 16443179112) (lf 811091) (lf 811091)) (node (lf 131950724382774) (lf 855785096081817648) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 1237127) (lf 1035951068926492768) (lf 1237127) (lf 1237127)) (node (lf 129754184655012) (lf 125356405981236) (lf 129754184655012) (lf 129754184655012)) (node (lf 14698586323) (lf 1103478674856214536) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 7305766411889671651336) (lf 3162383) (lf 3162383))) (node (node (lf 3288473609) (lf 125357748158488) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740197) (lf 16107044918) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690018337) (lf 1130494776001740822) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342667) (lf 91262015455252) (lf 3342667) (lf 3342667))) (node (node (lf 18143888187405) (lf 8043645193033766928412) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 12885770304) (lf 4765294659) (lf 4765294659)) (node (lf 58830516477995) (lf 1130511269750145062) (lf 58830516477995) (lf 58830516477995)) (node (lf 1080949681804935196) (lf 111055640805402) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 10773132750418740527108) (lf 9150539918246993887276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 972888033719779464) (lf 125358553464916) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1859795) (lf 1130514570432561222) (lf 1859795) (lf 1859795)) (node (lf 1080966172666970119) (lf 999907981276201030) (lf 1080966172666970119) (lf 1080966172666970119))))) (node (node (node (node (lf 286731) (lf 119860190339162) (lf 286731) (lf 286731)) (node (lf 10847144912193109417990) (lf 837768490630168628) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982089117834) (lf 131956428636256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121139304) (lf 7305541231908302716936) (lf 8121139304) (lf 8121139304))) (node (node (lf 1155085) (lf 109961631989784) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 981886979388424246) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 1130493675819008012) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 909804095509004300) (lf 3293467) (lf 3293467))) (node (node (lf 12013723795) (lf 1026940568519524376) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 105565599039546) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 138001997414426) (lf 15504007363) (lf 15504007363)) (node (lf 3309929) (lf 101166210138132) (lf 3309929) (lf 3309929))) (node (node (lf 10805829783) (lf 8486511165991677591580) (lf 10805829783) (lf 10805829783)) (node (lf 11953868503918561476612) (lf 1117009269243183188) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449960527) (lf 138004682096682) (lf 7449960527) (lf 7449960527)) (node (lf 109963243511860) (lf 7305766427282834440228) (lf 109963243511860) (lf 109963243511860)))) (node (node (node (lf 1597579) (lf 14228217940) (lf 1597579) (lf 1597579)) (node (lf 101166882275492) (lf 7527136372163099492404) (lf 101166882275492) (lf 101166882275492)) (node (lf 647243) (lf 8486529214475047567450) (lf 647243) (lf 647243)) (node (lf 7449862207) (lf 909801896485797896) (lf 7449862207) (lf 7449862207))) (node (node (lf 647185) (lf 981883680853491736) (lf 647185) (lf 647185)) (node (lf 132504104607919) (lf 112163608428598) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909905995) (lf 137999446966292) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162411) (lf 7305631306099873546252) (lf 3162411) (lf 3162411))) (node (node (lf 86871553228934) (lf 810733698457960476) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228341807) (lf 119859250413626) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616103) (lf 1130525562998865952) (lf 61029942616103) (lf 61029942616103)) (node (lf 13422911512) (lf 82466190868502) (lf 13422911512) (lf 13422911512))) (node (node (lf 87046201075363972919820304) (lf 954857684640120876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 1080990367828803686) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584210993) (lf 1130534360165761072) (lf 7584210993) (lf 7584210993)) (node (lf 13422878774) (lf 909818391173873702) (lf 13422878774) (lf 13422878774)))) (node (node (node (lf 9463472261) (lf 16107266160) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 8412634130898297126964) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770998051014) (lf 9150666050922397696102) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3178761) (lf 882780298319052808) (lf 3178761) (lf 3178761))) (node (node (lf 1433735) (lf 136347495350296) (lf 1433735) (lf 1433735)) (node (lf 3959840787) (lf 981901273039798326) (lf 3959840787) (lf 3959840787)) (node (lf 6510338079) (lf 138001997414420) (lf 6510338079) (lf 6510338079)) (node (lf 3342661) (lf 101164465848332) (lf 3342661) (lf 3342661))) (node (node (lf 50029725442067) (lf 10469425180) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738289045536) (lf 13423345728) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108012517094375590) (lf 1130525563267301412) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 85771235541020) (lf 747685501624123418) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 2885984291) (lf 864785693569187884) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 8855446073854818779212) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023669) (lf 1130512370872401982) (lf 2023669) (lf 2023669)) (node (lf 864793392365174842) (lf 7969849220534656024624) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 9739988966106397196292) (lf 1117015862219309152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1130507969201946632) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 7453376393276635529224) (lf 3293455) (lf 3293455))) (node (node (lf 401425) (lf 1026932871938015256) (lf 401425) (lf 401425)) (node (lf 134152768102564) (lf 1035947767908483126) (lf 134152768102564) (lf 134152768102564)) (node (lf 123710025179297) (lf 138001058545686) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260753) (lf 104457765601300) (lf 3260753) (lf 3260753))) (node (node (lf 10738704524) (lf 9150449837458353291292) (lf 10738704524) (lf 10738704524)) (node (lf 5570650179) (lf 8412697187890150195264) (lf 5570650179) (lf 5570650179)) (node (lf 58830449360938) (lf 1103503965637296166) (lf 58830449360938) (lf 58830449360938)) (node (lf 864785695783780396) (lf 999903577189629978) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 15369281699) (lf 11543593004) (lf 15369281699) (lf 15369281699)) (node (lf 50033081294923) (lf 136353669906516) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040053) (lf 1103512763877933126) (lf 2040053) (lf 2040053)) (node (lf 918839886428602432) (lf 999917876880851032) (lf 918839886428602432) (lf 918839886428602432))))) (node (node (node (node (lf 548899) (lf 136352864723064) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 12080037940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 131956697071716) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708437720) (lf 972852292208459784) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 80999653353768227677749252) (lf 85769020735512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446959) (lf 102261695397942) (lf 62126769446959) (lf 62126769446959)) (node (lf 12691900407449987481624) (lf 1103478675124649996) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244321) (lf 1071933684510261260) (lf 3244321) (lf 3244321))) (node (node (lf 29139004497941) (lf 125351439925272) (lf 29139004497941) (lf 29139004497941)) (node (lf 137451705688242) (lf 864793390150582330) (lf 137451705688242) (lf 137451705688242)) (node (lf 57731139018789) (lf 138004682096666) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309935) (lf 12348375060) (lf 3309935) (lf 3309935))) (node (node (lf 14966579351) (lf 9150666010240467468316) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 15436677222) (lf 112713432342723) (lf 112713432342723)) (node (lf 110620845065368920025317422) (lf 1130507971886301232) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 12080021515) (lf 1071947978161602598) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 7158066364012550996100) (lf 116557561544788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166882259080) (lf 9150449850652492824628) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 1117012562409242714) (lf 5302214727) (lf 5302214727)) (node (lf 7382745150) (lf 8191075019440519381000) (lf 7382745150) (lf 7382745150))) (node (node (lf 647199) (lf 98963160465432) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 125357748158518) (lf 12953460881) (lf 12953460881)) (node (lf 51683154083914) (lf 137999849668628) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178801) (lf 828753600296828940) (lf 3178801) (lf 3178801))) (node (node (lf 18143619768341) (lf 98966515908636) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405487) (lf 136351925076026) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808136231) (lf 1130494776941264932) (lf 61029808136231) (lf 61029808136231)) (node (lf 1105944) (lf 7453205264187376533526) (lf 1105944) (lf 1105944))) (node (node (lf 123708011454623) (lf 94565113970732) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 1117024662405972080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175186156) (lf 134703463465030) (lf 16175186156) (lf 16175186156)) (node (lf 1138742) (lf 96764002959402) (lf 1138742) (lf 1138742)))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 13221601413) (lf 13221601413)) (node (lf 26391299309604) (lf 8265096207105371308084) (lf 26391299309604) (lf 26391299309604)) (node (lf 1513271052682756112) (lf 137997836255240) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 3293449) (lf 7010555456314998652936) (lf 3293449) (lf 3293449))) (node (node (lf 1695919) (lf 1116994970222805016) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 116555346772022) (lf 12550824099) (lf 12550824099)) (node (lf 123160269373646) (lf 138003608223764) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260743) (lf 82465117093908) (lf 3260743) (lf 3260743))) (node (node (lf 85231410240267290920763402) (lf 1080949679992520732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691323553) (lf 8265060184905422045248) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 1130534359360454692) (lf 66527500755045) (lf 66527500755045)) (node (lf 918820095219302428) (lf 909815090625380378) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 6644129827) (lf 1117002670294368300) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177416278150) (lf 9150611993433217990732) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007219) (lf 1103512763341062206) (lf 2007219) (lf 2007219)) (node (lf 12483387450) (lf 909831590682116158) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 1188963496839159814) (lf 1080989264223535204) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7449485359) (lf 8412724202890844700724) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1103492968507588616) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 999873891047030792) (lf 3227925) (lf 3227925))) (node (node (lf 10805715081) (lf 1026937269984591896) (lf 10805715081) (lf 10805715081)) (node (lf 531458844581576742) (lf 123152416636982) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 123709958062240) (lf 1130514567211335702) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211609) (lf 747685501624123412) (lf 3211609) (lf 3211609))) (node (node (lf 10738704524) (lf 8043735265026314502172) (lf 10738704524) (lf 10738704524)) (node (lf 14161584323) (lf 8486511185782886891584) (lf 14161584323) (lf 14161584323)) (node (lf 15906676941) (lf 1103512761730449446) (lf 15906676941) (lf 15906676941)) (node (lf 981879286095626284) (lf 855785095008075808) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 15369347237) (lf 981879283881033772) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 8412724220483030745172) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 138002266128458) (lf 2023543) (lf 2023543)) (node (lf 981890281211904064) (lf 130854232637544) (lf 981890281211904064) (lf 981890281211904064)))))) (node (node (node (node (node (lf 90117) (lf 1080969473014235200) (lf 909835983359918150) (lf 90117)) (node (lf 125906229436549) (lf 9150611975841031946284) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 125358956118106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974903) (lf 134706147213416) (lf 974903) (lf 974903))) (node (node (lf 1138699) (lf 131950724382826) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 8855473082258443518004) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 1130534357481406472) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3277079) (lf 747674506507747340) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 14630469656) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 1080989262411497526) (lf 16711622837) (lf 16711622837)) (node (lf 6778806307) (lf 137999715434522) (lf 6778806307) (lf 6778806307)) (node (lf 3244383) (lf 909815090625380372) (lf 3244383) (lf 3244383))) (node (node (lf 6375612447) (lf 9150539909450900865052) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1080969471202246720) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 138001460477994) (lf 62129856929895) (lf 62129856929895)) (node (lf 1080958477897957420) (lf 828753601907441700) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1597573) (lf 1035940073810214988) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 1116991671687888948) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 16107044970) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056379) (lf 7453160220494521352200) (lf 2056379) (lf 2056379))) (node (node (lf 112711552966797) (lf 11543085080) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 954868679756480566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1117015867454554312) (lf 1130525561656688652) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227941) (lf 76968632729612) (lf 3227941) (lf 3227941))) (node (node (lf 83418980732527781374738436) (lf 136347495776280) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244527) (lf 981894682412531770) (lf 35738356244527) (lf 35738356244527)) (node (lf 125909316706469) (lf 1130500274231050272) (lf 125909316706469) (lf 125909316706469)) (node (lf 85771235328024) (lf 104465953177620) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 35736342732825) (lf 98967589650476) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182403) (lf 1080987069293920352) (lf 125908377182403) (lf 125908377182403)) (node (lf 1080995317645164718) (lf 1130514568956166192) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1026919680415924276) (lf 909828290939273254) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 4630585349) (lf 15301959780) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 1035937877538422836) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 9150666047623862812768) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 828753600028393480) (lf 3252619) (lf 3252619))) (node (node (lf 1302673) (lf 116553870131224) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 954875276826345526) (lf 1466419) (lf 1466419)) (node (lf 137453853434058) (lf 16443179028) (lf 137453853434058) (lf 137453853434058)) (node (lf 3244351) (lf 76972793610252) (lf 3244351) (lf 3244351))) (node (node (lf 48929945346057) (lf 810733701947621404) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144299262110) (lf 1026922976736215098) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941383) (lf 134702523777060) (lf 135805726941383) (lf 135805726941383)) (node (lf 125353654517784) (lf 909809593067323414) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 864779649745649808) (lf 102266124582956) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1468216364241534982) (lf 119860458373196) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 974947) (lf 138003206307928) (lf 974947) (lf 974947)) (node (lf 126453166161974) (lf 909831583300042794) (lf 126453166161974) (lf 126453166161974)))) (node (node (node (lf 319495) (lf 1080983766665396314) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 9150539922645040398388) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1130493675550572552) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 999900281473581064) (lf 3260685) (lf 3260685))) (node (node (lf 3288473613) (lf 1035933474257109016) (lf 3288473613) (lf 3288473613)) (node (lf 3557179412) (lf 15301640246) (lf 3557179412) (lf 3557179412)) (node (lf 122610177917086) (lf 137998775828502) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244363) (lf 972859988789870612) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236565) (lf 9150422815860589019164) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194036617376) (lf 123158187999296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1621361844068098148) (lf 138001058676774) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 1026906486276390940) (lf 855775192826560538) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 29140078338083) (lf 8412670155297269645356) (lf 29140078338083) (lf 29140078338083)) (node (lf 119310502109321) (lf 9150666036628746534988) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056419) (lf 1130525565414785092) (lf 2056419) (lf 2056419)) (node (lf 102261695397895) (lf 999906881764573252) (lf 102261695397895) (lf 102261695397895))))) (node (node (node (node (lf 155655) (lf 116561655455828) (lf 999917871512141912) (lf 155655)) (node (lf 10846928735012479320070) (lf 1080958476085968940) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 125359358771296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2039929) (lf 630578716367486984) (lf 2039929) (lf 2039929))) (node (node (lf 614411) (lf 810733698323546136) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 109963645501494) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 137998104739852) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 855760899175251980) (lf 3195163) (lf 3195163))) (node (node (lf 5570224147) (lf 16107044888) (lf 5570224147) (lf 5570224147)) (node (lf 34638576115755) (lf 136347495776310) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504023779) (lf 16845832218) (lf 15504023779) (lf 15504023779)) (node (lf 3178857) (lf 90162772344852) (lf 3178857) (lf 3178857))) (node (node (lf 4228112407) (lf 131951865233436) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 14228717652) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856897103) (lf 138003608223786) (lf 62129856897103) (lf 62129856897103)) (node (lf 98965375074356) (lf 7010555471708161441828) (lf 98965375074356) (lf 98965375074356)))) (node (node (node (lf 1597575) (lf 1080976070084001868) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 8264979113515059462196) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 8486511200076538052698) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986864223) (lf 855758700152045576) (lf 7986864223) (lf 7986864223))) (node (node (lf 7527046286980976582794) (lf 864790088797028376) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 1026926274868150326) (lf 11879702701) (lf 11879702701)) (node (lf 136354476007624) (lf 137998775795732) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260711) (lf 909804095509053452) (lf 3260711) (lf 3260711))) (node (node (lf 84022336846697872777953286) (lf 7822194192156302082076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592287) (lf 8043699252721969889338) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820014244) (lf 1130511269347491872) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 102263909990424) (lf 130854232637460) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 53330676293657) (lf 837764092583657516) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 1080989268317175908) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974385) (lf 134701986414640) (lf 1974385) (lf 1974385)) (node (lf 1116991672963498036) (lf 1071957877524906022) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 2483200005) (lf 1138794) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 7822338320538517733428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 9150666049822886068324) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 8191102041038283653128) (lf 3318163) (lf 3318163))) (node (node (lf 1433739) (lf 125351036895256) (lf 1433739) (lf 1433739)) (node (lf 3557187603) (lf 1035940071326974006) (lf 3557187603) (lf 3557187603)) (node (lf 6510338139) (lf 134703328296980) (lf 6510338139) (lf 6510338139)) (node (lf 3195205) (lf 882806691430170636) (lf 3195205) (lf 3195205))) (node (node (lf 48930482233353) (lf 109961632202780) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 1116994970223198266) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846534) (lf 1130512369127571492) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 136348770959384) (lf 999900282413105174) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 1008911880453062800) (lf 105564659515436) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 113812943986883) (lf 13691076684) (lf 113812943986883) (lf 113812943986883)) (node (lf 811059) (lf 134706147819630) (lf 811059) (lf 811059)) (node (lf 136347495350279) (lf 972878686393663536) (lf 136347495350279) (lf 136347495350279)))) (node (node (node (lf 1368199) (lf 123154631311456) (lf 1368199) (lf 1368199)) (node (lf 129754184654988) (lf 126455917625396) (lf 129754184654988) (lf 129754184654988)) (node (lf 14295916739) (lf 1130500272620437512) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 7453340364479616499720) (lf 3211535) (lf 3211535))) (node (node (lf 139273) (lf 126457259802648) (lf 139273) (lf 139273)) (node (lf 1098979476296319140) (lf 16643981366) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510338081) (lf 137998775959574) (lf 6510338081) (lf 6510338081)) (node (lf 3178833) (lf 2818785300) (lf 3178833) (lf 3178833))) (node (node (lf 17594132414484) (lf 8265006121918684200988) (lf 17594132414484) (lf 17594132414484)) (node (lf 5033730115) (lf 131954281152576) (lf 5033730115) (lf 5033730115)) (node (lf 60480320979018) (lf 1103490771497566246) (lf 60480320979018) (lf 60480320979018)) (node (lf 1116978478823964700) (lf 107764488110106) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 10773348923200854310916) (lf 119858310889516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118760746303624) (lf 126458065109076) (lf 118760746303624) (lf 118760746303624)) (node (lf 1859763) (lf 1130525565549002822) (lf 1859763) (lf 1859763)) (node (lf 1080966174479351866) (lf 108864000032838) (lf 1080966174479351866) (lf 1080966174479351866))))) (node (node (node (node (lf 548875) (lf 125357748158475) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 864790088797044788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 136354475212896) (lf 1679437) (lf 1679437)) (node (lf 8121139288) (lf 7453115184498247565320) (lf 8121139288) (lf 8121139288))) (node (node (lf 42333143965709) (lf 10469212184) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731410598) (lf 1008908577555300406) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 66526963769369) (lf 1130494775330652172) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326235) (lf 972854491231715340) (lf 3326235) (lf 3326235))) (node (node (lf 14161207443) (lf 1026943867054456856) (lf 14161207443) (lf 14161207443)) (node (lf 34088820293674) (lf 8043645209526441345082) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504007331) (lf 138002265882650) (lf 15504007331) (lf 15504007331)) (node (lf 3342697) (lf 972868784883023892) (lf 3342697) (lf 3342697))) (node (node (lf 12819112095) (lf 9150593952646429409308) (lf 12819112095) (lf 12819112095)) (node (lf 11953940561512599404548) (lf 14631370842) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960495) (lf 134702523875376) (lf 7449960495) (lf 7449960495)) (node (lf 918833289358835764) (lf 7453340379872779288612) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 1335443) (lf 1008922871206674439) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 7822284277342989189172) (lf 96768164659336) (lf 96768164659336)) (node (lf 647239) (lf 1035947768177016922) (lf 647239) (lf 647239)) (node (lf 7919747166) (lf 999873890375385096) (lf 7919747166) (lf 7919747166))) (node (node (lf 647179) (lf 1008905279020367896) (lf 647179) (lf 647179)) (node (lf 12953460909) (lf 116561655005238) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905947) (lf 134701180551188) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 7453205258689818394636) (lf 3195179) (lf 3195179))) (node (node (lf 86871553228934) (lf 6862999529118679597084) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228341791) (lf 123157785346106) (lf 4228341791) (lf 4228341791)) (node (lf 57731273252903) (lf 134700912672800) (lf 57731273252903) (lf 57731273252903)) (node (lf 112159514787864) (lf 855766396733440022) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 87046201075363972919787536) (lf 11543167020) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 1117019164847833190) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161841) (lf 134702926594110) (lf 7584161841) (lf 7584161841)) (node (lf 112159514787894) (lf 8781559997477323096102) (lf 112159514787894) (lf 112159514787894)))) (node (node (node (lf 11074084997) (lf 16643981319) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 9150503893848021368884) (lf 26941055131661) (lf 26941055131661)) (node (lf 7584096335) (lf 1117024657037197418) (lf 7584096335) (lf 7584096335)) (node (lf 3211529) (lf 891787497708011528) (lf 3211529) (lf 3211529))) (node (node (lf 1695879) (lf 864793387331960856) (lf 1695879) (lf 1695879)) (node (lf 12550840499) (lf 1008922871206674486) (lf 12550840499) (lf 12550840499)) (node (lf 6376087631) (lf 138002265882644) (lf 6376087631) (lf 6376087631)) (node (lf 3162439) (lf 7231979437793722482700) (lf 3162439) (lf 3162439))) (node (node (lf 50031738724379) (lf 1008892084880850972) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362469408) (lf 1008916280579457088) (lf 4362469408) (lf 4362469408)) (node (lf 1108016365720617126) (lf 134701181108260) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 837755301926486044) (lf 87963749056538) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 2886000675) (lf 13423181868) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 9150593979034708475980) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056437) (lf 1130514569895690302) (lf 2056437) (lf 2056437)) (node (lf 109963646132282) (lf 972874283515314224) (lf 109963646132282) (lf 109963646132282)))) (node (node (node (lf 9739988966106397196292) (lf 125351439925259) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 8265123228703135580212) (lf 3288719403) (lf 3288719403)) (node (lf 981901281160872082) (lf 1103489669972656136) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326223) (lf 8191246156226359771144) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 14227767320) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680295) (lf 1080983764853276726) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101313240) (lf 1130507970141470742) (lf 15101313240) (lf 15101313240)) (node (lf 3293521) (lf 108856348983316) (lf 3293521) (lf 3293521))) (node (node (lf 1310877) (lf 13423050780) (lf 1310877) (lf 1310877)) (node (lf 6644392003) (lf 981890278997311552) (lf 6644392003) (lf 6644392003)) (node (lf 16175177957) (lf 1130525563401519142) (lf 16175177957) (lf 16175177957)) (node (lf 109962706640940) (lf 122052770775066) (lf 109962706640940) (lf 109962706640940))) (node (node (lf 125905692565667) (lf 131952938975276) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 8265123246295321624660) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007269) (lf 1130534361642156102) (lf 2007269) (lf 2007269)) (node (lf 954868683447631936) (lf 118759604682840) (lf 954868683447631936) (lf 954868683447631936))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981896878281670732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 1008905279020384308) (lf 11879637157) (lf 11879637157)) (node (lf 5167947789) (lf 136354743648356) (lf 5167947789) (lf 5167947789)) (node (lf 136905708437688) (lf 999873890375335944) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 81000833945388945089052676) (lf 1116978477548142616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605713) (lf 1080966172666970166) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709622493385) (lf 1130500272888872972) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277089) (lf 675616911664529420) (lf 3277089) (lf 3277089))) (node (node (lf 46731190542357) (lf 1080989262411497496) (lf 46731190542357) (lf 46731190542357)) (node (lf 16778772667) (lf 8855301948771138011194) (lf 16778772667) (lf 16778772667)) (node (lf 57181383442500) (lf 1130493677161185312) (lf 57181383442500) (lf 57181383442500)) (node (lf 3252619) (lf 104457765732372) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 810742494550982700) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 1638506) (lf 117111478853827) (lf 117111478853827)) (node (lf 132507192058063) (lf 1103489672657010736) (lf 132507192058063) (lf 132507192058063)) (node (lf 12080734260) (lf 828759099599880230) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1089541) (lf 1117009265149542484) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 918844287226576948) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 1026943867457142880) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 7010501413119470108680) (lf 3162371) (lf 3162371))) (node (node (lf 647215) (lf 1116991671687872536) (lf 647215) (lf 647215)) (node (lf 16174817457) (lf 126457259802678) (lf 16174817457) (lf 16174817457)) (node (lf 51683154083866) (lf 16442015764) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211569) (lf 792710503452721164) (lf 3211569) (lf 3211569))) (node (node (lf 13745439023113) (lf 8043591149838238384156) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405471) (lf 8265123232001670463546) (lf 106115691405471) (lf 106115691405471)) (node (lf 4353927054535982596134) (lf 134701180600356) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 1138712) (lf 7969714098252183502870) (lf 1138712) (lf 1138712))) (node (node (lf 106113677893777) (lf 1116987273641377836) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 116561923440716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507124990128) (lf 138001998348358) (lf 132507124990128) (lf 132507124990128)) (node (lf 119856096297014) (lf 104465953177642) (lf 119856096297014) (lf 119856096297014)))) (node (node (node (lf 13221798021) (lf 1008926172627337306) (lf 13221798021) (lf 13221798021)) (node (lf 26391299309580) (lf 8412670159695316156468) (lf 26391299309580) (lf 26391299309580)) (node (lf 12396716473472877428752) (lf 1130485978969063432) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3326217) (lf 7305703361494888349704) (lf 3326217) (lf 3326217))) (node (node (lf 7600842271574581133446) (lf 918839882200645656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 1080980466318344246) (lf 12550824083) (lf 12550824083)) (node (lf 1008928926708908190) (lf 16442523668) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293511) (lf 720658405899026452) (lf 3293511) (lf 3293511))) (node (node (lf 85232590831888008332066826) (lf 1116978477548355612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 9150503900445091135552) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642343) (lf 137999849701414) (lf 66528037642343) (lf 66528037642343)) (node (lf 954848892238331932) (lf 90162772344858) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 3615787041520735256611) (lf 112161729380396) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 1035941177349128326) (lf 1035940071595622476) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 1130534361105285182) (lf 2056439) (lf 2056439)) (node (lf 981886982677020730) (lf 972881985465417790) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 9731907717) (lf 1117018061242564708) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 8486511179185817124916) (lf 3154468903) (lf 3154468903)) (node (lf 48384216547396) (lf 1130514566271811592) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277077) (lf 675616911396077580) (lf 3277077) (lf 3277077))) (node (node (lf 11879456905) (lf 1035944469373550616) (lf 11879456905) (lf 11879456905)) (node (lf 531458844581576726) (lf 1080987063388209206) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15101264032) (lf 1130525562327777302) (lf 15101264032) (lf 15101264032)) (node (lf 3227993) (lf 87963749056532) (lf 3227993) (lf 3227993))) (node (node (lf 1302559) (lf 8412670146501176623132) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 8855446067257749012544) (lf 15235326147) (lf 15235326147)) (node (lf 15906676909) (lf 1130534359494672422) (lf 15906676909) (lf 15906676909)) (node (lf 1035922481624170540) (lf 972878685319921696) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 12148056197) (lf 1008900881645305900) (lf 12148056197) (lf 12148056197)) (node (lf 58829979607107) (lf 1008922871877861460) (lf 58829979607107) (lf 58829979607107)) (node (lf 991351) (lf 1130534361910591562) (lf 991351) (lf 991351)) (node (lf 1026926277485690944) (lf 8191246185913173721150) (lf 1026926277485690944) (lf 1026926277485690944)))))) (node (node (node (node (node (lf 155653) (lf 1116998270033264704) (lf 8781560015069509140550) (lf 155653)) (node (lf 8412526040113556504708) (lf 1035922479409578028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 14630600794) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798647) (lf 138004682096744) (lf 7986798647) (lf 7986798647))) (node (node (lf 106507) (lf 136348770959466) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1116991671688314932) (lf 7449600047) (lf 7449600047)) (node (lf 134154915848402) (lf 134699569807372) (lf 134154915848402) (lf 134154915848402)) (node (lf 3293463) (lf 76968632680460) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 15033171992) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 1117018059967332406) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 137999849668634) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 972865486348091412) (lf 3277151) (lf 3277151))) (node (node (lf 2080595991) (lf 119857237147676) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 9150666030031676768320) (lf 15235375299) (lf 15235375299)) (node (lf 7584211051) (lf 138001863180330) (lf 7584211051) (lf 7584211051)) (node (lf 1116987274916986924) (lf 101166075953188) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1138823) (lf 112157300195339) (lf 1138823) (lf 1138823)) (node (lf 12416508041) (lf 7084387492795500675124) (lf 12416508041) (lf 12416508041)) (node (lf 129756131049668) (lf 16643981418) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056429) (lf 7969669054559328321544) (lf 2056429) (lf 2056429))) (node (node (lf 6346382602072256233604) (lf 1026915279751708696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 12885426230) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123159866671304) (lf 134699570495500) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162407) (lf 792710503452590092) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 1117024657037197336) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 1008916280176803898) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260036) (lf 134702523744288) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 94567328481304) (lf 111063023042580) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 53328528777241) (lf 8264952087519248678956) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747322053) (lf 1117015866312949856) (lf 117111747322053) (lf 117111747322053)) (node (lf 131957436039342) (lf 1103500667773452336) (lf 131957436039342) (lf 131957436039342)) (node (lf 1035926879670681652) (lf 972878685722574886) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 1409392645) (lf 15436144742) (lf 1409392645) (lf 1409392645)) (node (lf 58827831861283) (lf 109963243241524) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 1035953265735155812) (lf 13893198023) (lf 13893198023)) (node (lf 3260675) (lf 7010510420318724866056) (lf 3260675) (lf 3260675))) (node (node (lf 1433745) (lf 442392) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 13690830902) (lf 3691421747) (lf 3691421747)) (node (lf 137453652033738) (lf 16845832212) (lf 137453652033738) (lf 137453652033738)) (node (lf 3277119) (lf 7010555458514021908492) (lf 3277119) (lf 3277119))) (node (node (lf 18143619751945) (lf 8855247889082935050268) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935485086) (lf 1035930175990972474) (lf 105565935485086) (lf 105565935485086)) (node (lf 135805726941351) (lf 138001058660388) (lf 135805726941351) (lf 135805726941351)) (node (lf 126452897726488) (lf 855785094336987158) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 1008894837821505680) (lf 8043618180232095678508) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106338197510) (lf 123158993305676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974931) (lf 134705074077790) (lf 974931) (lf 974931)) (node (lf 9329000502) (lf 104460584468522) (lf 9329000502) (lf 9329000502)))) (node (node (node (lf 581639) (lf 1117012563684425818) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 119858847760436) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 1130494775062216712) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 101164197412872) (lf 3293453) (lf 3293453))) (node (node (lf 139277) (lf 112163608428568) (lf 139277) (lf 139277)) (node (lf 29140413874196) (lf 15435874358) (lf 29140413874196) (lf 29140413874196)) (node (lf 1843297) (lf 1130491477466808342) (lf 1843297) (lf 1843297)) (node (lf 3260747) (lf 87963077918740) (lf 3260747) (lf 3260747))) (node (node (lf 18143888236557) (lf 900825489059872796) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 125357211287616) (lf 106115221553312) (lf 106115221553312)) (node (lf 61030076801099) (lf 1103486373450989606) (lf 61030076801099) (lf 61030076801099)) (node (lf 1035913685531148316) (lf 96760244813850) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 29140078338053) (lf 8486457131592242069548) (lf 29140078338053) (lf 29140078338053)) (node (lf 118760746303684) (lf 119860995244116) (lf 118760746303684) (lf 118760746303684)) (node (lf 2056403) (lf 134703328591940) (lf 2056403) (lf 2056403)) (node (lf 102261695397899) (lf 107764488405060) (lf 102261695397899) (lf 102261695397899))))) (node (node (node (node (lf 286727) (lf 1638535) (lf 1071975465952804952) (lf 286727)) (node (lf 10847144907794593103878) (lf 1116987273641803820) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300426) (lf 126458870415456) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66528440295513) (lf 630578717441228808) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1155211) (lf 85765531074584) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 918836583665713206) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 1130491476795719692) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 882782497342128140) (lf 3244315) (lf 3244315))) (node (node (lf 3422773267) (lf 16643981336) (lf 3422773267) (lf 3422773267)) (node (lf 34638576115739) (lf 1117024657037197366) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789635) (lf 138001460477978) (lf 15369789635) (lf 15369789635)) (node (lf 3211625) (lf 101166075904020) (lf 3211625) (lf 3211625))) (node (node (lf 6375596055) (lf 136349911810076) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128261) (lf 1026937276695609428) (lf 46734412128261) (lf 46734412128261)) (node (lf 7584211023) (lf 16442523690) (lf 7584211023) (lf 7584211023)) (node (lf 864790093830291508) (lf 792723701350400036) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 1204363) (lf 1117004867103031372) (lf 1204363) (lf 1204363)) (node (lf 12416589961) (lf 837768493851426868) (lf 12416589961) (lf 12416589961)) (node (lf 129756131000460) (lf 1008926170412744794) (lf 129756131000460) (lf 129756131000460)) (node (lf 7986864191) (lf 882780298318921736) (lf 7986864191) (lf 7986864191))) (node (node (lf 7527046286980775231620) (lf 918833285130780696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 105560230330422) (lf 12953460911) (lf 12953460911)) (node (lf 1117015867454554312) (lf 16844537876) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309863) (lf 720652909012058124) (lf 3309863) (lf 3309863))) (node (node (lf 10256524826167014998022) (lf 94568469331996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576148527) (lf 9150503897146556252218) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 1130512368859136032) (lf 1892455) (lf 1892455)) (node (lf 105562444922904) (lf 972881979022753812) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 87045020344130017658339344) (lf 864785690750533676) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111478853765) (lf 1117018065336205412) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584211049) (lf 138000521297968) (lf 7584211049) (lf 7584211049)) (node (lf 102263909990454) (lf 8191210143922015158310) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 4630683653) (lf 16107233392) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 112162266251316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1080990361923174502) (lf 16040714439) (lf 16040714439)) (node (lf 3326211) (lf 8781397851398063046664) (lf 3326211) (lf 3326211))) (node (node (lf 1695883) (lf 126450682740760) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 1117004865827602486) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034719) (lf 138001863180308) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227973) (lf 909828289194442764) (lf 3227973) (lf 3227973))) (node (node (lf 396334361072533512) (lf 918820090991263772) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 4362584112) (lf 9150666026733141884986) (lf 4362584112) (lf 4362584112)) (node (lf 1108016365720846502) (lf 1130514568150859812) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 774704907143184412) (lf 101165136936982) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 1335331) (lf 8043645201829859950636) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 131955086458956) (lf 127007083520195) (lf 127007083520195)) (node (lf 679987) (lf 138004682702958) (lf 679987) (lf 679987)) (node (lf 136347495350283) (lf 101166881767472) (lf 136347495350283) (lf 136347495350283)))) (node (node (node (lf 1630343) (lf 1080987063388209163) (lf 1630343) (lf 1630343)) (node (lf 129753983254668) (lf 12080463924) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916691) (lf 134702523547656) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 8191210127429340741640) (lf 3244303) (lf 3244303))) (node (node (lf 3288604689) (lf 136352864600088) (lf 3288604689) (lf 3288604689)) (node (lf 134152768102578) (lf 1008926169741606966) (lf 134152768102578) (lf 134152768102578)) (node (lf 6510288929) (lf 1103478675795738646) (lf 6510288929) (lf 6510288929)) (node (lf 3211601) (lf 96760244682772) (lf 3211601) (lf 3211601))) (node (node (lf 17594132414476) (lf 8486367050803601473564) (lf 17594132414476) (lf 17594132414476)) (node (lf 5033746499) (lf 136352327729216) (lf 5033746499) (lf 5033746499)) (node (lf 60480320978986) (lf 1130512369261789222) (lf 60480320978986) (lf 60480320978986)) (node (lf 810742500255236140) (lf 118759604551706) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 10773348927598900822020) (lf 123156845821996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118760746287240) (lf 14227947604) (lf 118760746287240) (lf 118760746287240)) (node (lf 1728691) (lf 134703462809670) (lf 1728691) (lf 1728691)) (node (lf 1116994971498381370) (lf 1071965575314260038) (lf 1116994971498381370) (lf 1116994971498381370))))) (node (node (node (node (lf 286739) (lf 126457260073062) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 918833285130797108) (lf 15503515811) (lf 15503515811)) (node (lf 5167996997) (lf 126459138850916) (lf 5167996997) (lf 5167996997)) (node (lf 8121024600) (lf 8190984947447971807240) (lf 8121024600) (lf 8121024600))) (node (node (lf 42333143932933) (lf 1026906483658555416) (lf 42333143932933) (lf 42333143932933)) (node (lf 1450033) (lf 1026922976333217846) (lf 1450033) (lf 1450033)) (node (lf 1549291054346960920) (lf 134699569987596) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3178785) (lf 999876089398591500) (lf 3178785) (lf 3178785))) (node (node (lf 115460667523219) (lf 1035951066443415576) (lf 115460667523219) (lf 115460667523219)) (node (lf 34088820293658) (lf 8265006138411358617658) (lf 34088820293658) (lf 34088820293658)) (node (lf 1876069) (lf 138003608223770) (lf 1876069) (lf 1876069)) (node (lf 3244399) (lf 999890383049900052) (lf 3244399) (lf 3244399))) (node (node (lf 14966595743) (lf 8486529180390187106332) (lf 14966595743) (lf 14966595743)) (node (lf 11953940565910645915652) (lf 15034024032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927759) (lf 138001058758704) (lf 7449927759) (lf 7449927759)) (node (lf 954862086377865268) (lf 101166210170918) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 1597587) (lf 1008922871206674443) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 105565196386356) (lf 101166211170440) (lf 101166211170440)) (node (lf 778319) (lf 8855473103149164445786) (lf 778319) (lf 778319)) (node (lf 7919747134) (lf 828750301493461000) (lf 7919747134) (lf 7919747134))) (node (node (lf 647175) (lf 1026919677798285336) (lf 647175) (lf 647175)) (node (lf 16174686381) (lf 1638454) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 137999715434516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 7010501415318493364236) (lf 3244331) (lf 3244331))) (node (node (lf 10134634630) (lf 7084360458003596869660) (lf 10134634630) (lf 10134634630)) (node (lf 4228309039) (lf 125356808634426) (lf 4228309039) (lf 4228309039)) (node (lf 61029808365639) (lf 137999447556128) (lf 61029808365639) (lf 61029808365639)) (node (lf 116557561364504) (lf 999881586956779542) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 106113677910173) (lf 1008900880973873196) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 131954818023530) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129789796400) (lf 138001461477438) (lf 62129789796400) (lf 62129789796400)) (node (lf 116557561364534) (lf 101166881308714) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 13221568645) (lf 16644104312) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 116560312827956) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096333) (lf 1130480481410842632) (lf 7584096333) (lf 7584096333)) (node (lf 3227913) (lf 909801896485928968) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 12482723864) (lf 1433759) (lf 1433759)) (node (lf 12148170915) (lf 1026937269984591926) (lf 12148170915) (lf 12148170915)) (node (lf 12913153249393756454942) (lf 134704670638100) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 7453340366678639755276) (lf 3211591) (lf 3211591))) (node (node (lf 50031738740763) (lf 1026906483658768412) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 1117002671636545600) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 137999715991588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 864776899690758172) (lf 855771894291628058) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 3422871587) (lf 1008916279237279788) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 8486529206778466173004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007267) (lf 1130525565012131902) (lf 2007267) (lf 2007267)) (node (lf 109963646165050) (lf 8781623053369664536624) (lf 109963646165050) (lf 109963646165050)))) (node (node (node (lf 1188959098322862084) (lf 125353654567012) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719399) (lf 8486484157588052852788) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1103490769484300296) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 8781541966586139164680) (lf 3178773) (lf 3178773))) (node (node (lf 10805715085) (lf 981901273039798296) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1026943867054456886) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709958062240) (lf 1130511268676403222) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342673) (lf 111055640674324) (lf 3342673) (lf 3342673))) (node (node (lf 10738704524) (lf 1035937875927810076) (lf 10738704524) (lf 10738704524)) (node (lf 13356277955) (lf 8855419045659984740416) (lf 13356277955) (lf 13356277955)) (node (lf 16175177933) (lf 134701315325990) (lf 16175177933) (lf 16175177933)) (node (lf 954857684640038923) (lf 828753601639006240) (lf 954857684640038923) (lf 954857684640038923))) (node (node (lf 125906229436579) (lf 136350985551916) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829040083011) (lf 8486484175180238897236) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007253) (lf 1130525565817438282) (lf 2007253) (lf 2007253)) (node (lf 12886007872) (lf 1071975470918910040) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 1138821) (lf 1008918476045942860) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 1026919677798301748) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 15435907174) (lf 42336164282380) (lf 42336164282380)) (node (lf 1121531563521802424) (lf 675614713715015688) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81000834017446539126980612) (lf 810742494416699416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 1116994970222805046) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930389) (lf 1130507969470382092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326241) (lf 720652908340920332) (lf 3326241) (lf 3326241))) (node (node (lf 46732801155093) (lf 1080990361923141656) (lf 46732801155093) (lf 46732801155093)) (node (lf 16778748082) (lf 9150449853951027707962) (lf 16778748082) (lf 16778748082)) (node (lf 57181383442468) (lf 1103473178908606496) (lf 57181383442468) (lf 57181383442468)) (node (lf 3187075) (lf 111055640805396) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619609750) (lf 7084360466799689891884) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125907571876035) (lf 16107765872) (lf 125907571876035) (lf 125907571876035)) (node (lf 132507192058031) (lf 1103490772168654896) (lf 132507192058031) (lf 132507192058031)) (node (lf 981883684142137396) (lf 855785095410728998) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 872488965) (lf 14630838362) (lf 872488965) (lf 872488965)) (node (lf 58827026571307) (lf 954873084245606452) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 8855473106447699329120) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 7305649318299359805448) (lf 3187075) (lf 3187075))) (node (node (lf 81605370723245044590002182) (lf 102258474139672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 13422641206) (lf 16174686353) (lf 16174686353)) (node (lf 50033282596890) (lf 16844668948) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244337) (lf 101164465340428) (lf 3244337) (lf 3244337))) (node (node (lf 48929945346069) (lf 8264952078723155656732) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299262110) (lf 8486484160886587736122) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526599) (lf 137999715483684) (lf 131407143526599) (lf 131407143526599)) (node (lf 119856096296984) (lf 8191075027137100775446) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 123705863938193) (lf 7084387488397454164012) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 8265096220299510841420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507124990128) (lf 134703731900490) (lf 132507124990128) (lf 132507124990128)) (node (lf 125351036895239) (lf 118759604551722) (lf 125351036895239) (lf 125351036895239)))) (node (node (node (lf 882795696314450053) (lf 1026940571136852058) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 24741830492172) (lf 8486457135990288580660) (lf 24741830492172) (lf 24741830492172)) (node (lf 1513271053890732048) (lf 137997836304392) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 3178765) (lf 7453277314084833198088) (lf 3178765) (lf 3178765))) (node (node (lf 1187857) (lf 12885426200) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 1117009263874179126) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123160269373598) (lf 16845176852) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342663) (lf 82466190835732) (lf 3342663) (lf 3342663))) (node (node (lf 85232590957989897477251082) (lf 7084387479601361141788) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115624272048) (lf 116561118134336) (lf 106115624272048) (lf 106115624272048)) (node (lf 66528037642341) (lf 1103478676869480486) (lf 66528037642341) (lf 66528037642341)) (node (lf 10470121500) (lf 792723697592205338) (lf 10470121500) (lf 10470121500))) (node (node (lf 11208532131) (lf 9150503889449974857772) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 8855473095452583051340) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 1130512371275055172) (lf 2023651) (lf 2023651)) (node (lf 1008908580441292858) (lf 104465953521726) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 13490004101) (lf 126453166194790) (lf 13490004101) (lf 13490004101)) (node (lf 4228243499) (lf 1008905279691817012) (lf 4228243499) (lf 4228243499)) (node (lf 48384216547348) (lf 1103500665089097736) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326229) (lf 76967558938636) (lf 3326229) (lf 3326229))) (node (node (lf 11879587985) (lf 116555346771992) (lf 11879587985) (lf 11879587985)) (node (lf 531454995955236886) (lf 1117015860944044086) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1859683) (lf 137998776467478) (lf 1859683) (lf 1859683)) (node (lf 3277145) (lf 101165807435796) (lf 3277145) (lf 3277145))) (node (node (lf 2214846491) (lf 8486457122796149047324) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1026926275271098432) (lf 13624729795) (lf 13624729795)) (node (lf 15906480301) (lf 134701985955882) (lf 15906480301) (lf 15906480301)) (node (lf 94565113888779) (lf 999900283084193824) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 15369412773) (lf 8855446056262632734764) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 9150611997831264501844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 134704670769240) (lf 8121147495) (lf 8121147495)) (node (lf 1035933476740448320) (lf 909831585313407038) (lf 1035933476740448320) (lf 1035933476740448320)))))) (node (node (node (node (node (lf 286725) (lf 112163608944716) (lf 8781650089261079969866) (lf 286725)) (node (lf 1368103) (lf 8855473077860397006892) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 131956025983066) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712130791) (lf 630578715964833800) (lf 16712130791) (lf 16712130791))) (node (node (lf 221195) (lf 1117024658312331376) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 9150666023434607001652) (lf 11879702695) (lf 11879702695)) (node (lf 134154714497220) (lf 137998104690700) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326231) (lf 792710503452540940) (lf 3326231) (lf 3326231))) (node (node (lf 5570207763) (lf 15301640216) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261812) (lf 126450951569462) (lf 136352328261812) (lf 136352328261812)) (node (lf 7181459523) (lf 16844668954) (lf 7181459523) (lf 7181459523)) (node (lf 3318163) (lf 999887084514967572) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 123155772080156) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1008918480139583564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929839) (lf 138001997414442) (lf 62129856929839) (lf 62129856929839)) (node (lf 98959670804487) (lf 855774093314965540) (lf 98959670804487) (lf 98959670804487)))) (node (node (node (lf 1204359) (lf 112159515033676) (lf 1204359) (lf 1204359)) (node (lf 12416589989) (lf 900822192135553076) (lf 12416589989) (lf 12416589989)) (node (lf 112713499443340) (lf 136355548954736) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007277) (lf 8191029983444245594120) (lf 2007277) (lf 2007277))) (node (node (lf 7526974222789667537028) (lf 1035922479140667416) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 981890277923356726) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136354476007636) (lf 1130534357749841932) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211559) (lf 855760899175301132) (lf 3211559) (lf 3211559))) (node (node (lf 30238247673875) (lf 6641602571436743295004) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362592311) (lf 1035937877941076026) (lf 4362592311) (lf 4362592311)) (node (lf 1099008066820260004) (lf 138001058627616) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 98965375057944) (lf 118759604551700) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 53330676293661) (lf 8412526040109193527340) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 1035953272043389028) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080995317645164718) (lf 1103503966308384816) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 98965375500340) (lf 999900283486847014) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1080973873812209716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 8855473108646722584676) (lf 14966972619) (lf 14966972619)) (node (lf 3285391) (lf 7305658325498614562824) (lf 3285391) (lf 3285391))) (node (node (lf 1695889) (lf 119852807667736) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 981896874993221686) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868874) (lf 134702925594644) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 792710507210866700) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233365) (lf 9150395794262824747036) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015844126878) (lf 8855473085556978401338) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407143297191) (lf 1130507971080994852) (lf 131407143297191) (lf 131407143297191)) (node (lf 9329000472) (lf 909828289865531414) (lf 9329000472) (lf 9329000472))) (node (node (lf 1008911880453079196) (lf 837764095804915756) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1468229558850871302) (lf 125358016593996) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 974899) (lf 138003608961118) (lf 974899) (lf 974899)) (node (lf 131948911968267) (lf 1071965570347876394) (lf 131948911968267) (lf 131948911968267)))) (node (node (node (lf 1122439) (lf 1026943869671735392) (lf 1122439) (lf 1122439)) (node (lf 96768634421388) (lf 123157382692916) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107586579) (lf 137997836435464) (lf 6107586579) (lf 6107586579)) (node (lf 3326221) (lf 7231979435594699227144) (lf 3326221) (lf 3326221))) (node (node (lf 2214731785) (lf 1638424) (lf 2214731785) (lf 2214731785)) (node (lf 3557064724) (lf 868406) (lf 3557064724) (lf 3557064724)) (node (lf 6510338137) (lf 1130493676490096662) (lf 6510338137) (lf 6510338137)) (node (lf 3293515) (lf 90162369609748) (lf 3293515) (lf 3293515))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 126456722931776) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 1130507971215212582) (lf 61030076604459) (lf 61030076604459)) (node (lf 85771235967004) (lf 104457765732378) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 55528894341157) (lf 954857686116761644) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514207752328) (lf 123159530176596) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056371) (lf 1130534361507938372) (lf 2056371) (lf 2056371)) (node (lf 102263910383674) (lf 972886383511928902) (lf 102263910383674) (lf 102263910383674))))) (node (node (node (node (lf 548871) (lf 1638539) (lf 548871) (lf 548871)) (node (lf 10847144912192639614982) (lf 9150666019036560490540) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981896882577490058) (lf 15033253984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 66528373178456) (lf 7010393326728413020168) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1663115) (lf 864776894657298456) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 12482723894) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 1103472078054785036) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277083) (lf 891789696731086860) (lf 3277083) (lf 3277083))) (node (node (lf 5570256915) (lf 1008926169741606936) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 900825491073138746) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 138001863180314) (lf 15369789603) (lf 15369789603)) (node (lf 3228009) (lf 91262283989012) (lf 3228009) (lf 3228009))) (node (node (lf 6375858207) (lf 8412724189696705167388) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150469) (lf 1035944475950366804) (lf 55530505150469) (lf 55530505150469)) (node (lf 7449960551) (lf 16845176874) (lf 7449960551) (lf 7449960551)) (node (lf 109963243479092) (lf 101166076461092) (lf 109963243479092) (lf 109963243479092)))) (node (node (node (lf 1335435) (lf 14228185172) (lf 1335435) (lf 1335435)) (node (lf 828759099600830600) (lf 9150422829054728552500) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (node (lf 7986733119) (lf 891787497707880456) (lf 7986733119) (lf 7986733119))) (node (node (lf 253969) (lf 12080021528) (lf 253969) (lf 253969)) (node (lf 16174686383) (lf 1116998268757737526) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 134700912082964) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 7010483400919983849484) (lf 3326247) (lf 3326247))) (node (node (lf 10256632915856606773254) (lf 9150359765465805717532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228341815) (lf 9150539925943575281722) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616135) (lf 1130514567882424352) (lf 61029942616135) (lf 61029942616135)) (node (lf 13422878744) (lf 720658405899059222) (lf 13422878744) (lf 13422878744))) (node (node (lf 87046200935750735069642768) (lf 109962705944620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 126457259835494) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856913457) (lf 1103512762401538096) (lf 62129856913457) (lf 62129856913457)) (node (lf 105562444922934) (lf 7453376409769309945894) (lf 105562444922934) (lf 105562444922934)))) (node (node (node (lf 4630814725) (lf 16107044875) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 8265060178308352278580) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1117019159479009382) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 855758700152176648) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 131948911968280) (lf 1302663) (lf 1302663)) (node (lf 3959840803) (lf 14227767350) (lf 3959840803) (lf 3959840803)) (node (lf 6510338127) (lf 134703462531092) (lf 6510338127) (lf 6510338127)) (node (lf 3260741) (lf 972878683977744396) (lf 3260741) (lf 3260741))) (node (node (lf 32437539397651) (lf 954848888547098652) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362584096) (lf 954873085050912832) (lf 4362584096) (lf 4362584096)) (node (lf 1071983720075411622) (lf 1103500666968145956) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 810733704162213916) (lf 8191210135125922136086) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 2617548835) (lf 8412580083304722071596) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 136353133035596) (lf 127007486189767) (lf 127007486189767)) (node (lf 64877763379250) (lf 1130511271360757822) (lf 64877763379250) (lf 64877763379250)) (node (lf 136348770959414) (lf 1071957878195994672) (lf 136348770959414) (lf 136348770959414)))) (node (node (node (lf 1122313) (lf 1080987065200279648) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 131953475846196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 138001058430984) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 8781505937789120135176) (lf 3260687) (lf 3260687))) (node (node (lf 270353) (lf 13690830872) (lf 270353) (lf 270353)) (node (lf 134152566751396) (lf 1026940568519524406) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332622901280) (lf 1130500273559961622) (lf 53332622901280) (lf 53332622901280)) (node (lf 3244369) (lf 12348243988) (lf 3244369) (lf 3244369))) (node (node (lf 17594132365324) (lf 864776897476165660) (lf 17594132365324) (lf 17594132365324)) (node (lf 5570617411) (lf 8265123235300205346880) (lf 5570617411) (lf 5570617411)) (node (lf 60480320782378) (lf 1130514568285077542) (lf 60480320782378) (lf 60480320782378)) (node (lf 837764098019508268) (lf 891817184522125338) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 12148056227) (lf 126455380754476) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 131955623329876) (lf 1663051) (lf 1663051)) (node (lf 9224480056518695862450) (lf 138001997692998) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 109964048785472) (lf 972888582535184458) (lf 109964048785472) (lf 109964048785472))))) (node (node (node (node (lf 548883) (lf 126457260105830) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 954862082686631988) (lf 15503581351) (lf 15503581351)) (node (lf 5167996941) (lf 15301689444) (lf 5167996941) (lf 5167996941)) (node (lf 136905775325369) (lf 101164196724744) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 42334217805837) (lf 1035913683047514136) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622125) (lf 1035930175722176566) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248956297240) (lf 137998104870924) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3211553) (lf 76972793430028) (lf 3211553) (lf 3211553))) (node (node (lf 29139004465171) (lf 1080987063388209176) (lf 29139004465171) (lf 29139004465171)) (node (lf 34088820228122) (lf 8412580091001303466042) (lf 34088820228122) (lf 34088820228122)) (node (lf 57731139264549) (lf 16845176858) (lf 57731139264549) (lf 57731139264549)) (node (lf 3285391) (lf 96760244813844) (lf 3285391) (lf 3285391))) (node (node (lf 12819095703) (lf 1116978477548781596) (lf 12819095703) (lf 12819095703)) (node (lf 11953940565911115702276) (lf 15302459492) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449927727) (lf 1103486374122078256) (lf 7449927727) (lf 7449927727)) (node (lf 12080701492) (lf 891803990382428198) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1597603) (lf 1026937272601968724) (lf 1597603) (lf 1597603)) (node (lf 101166882275464) (lf 8265006135112823734324) (lf 101166882275464) (lf 101166882275464)) (node (lf 909391) (lf 1080983764853407834) (lf 909391) (lf 909391)) (node (lf 7919616062) (lf 7969714090555602108424) (lf 7919616062) (lf 7919616062))) (node (node (lf 385055) (lf 1035926877187244056) (lf 385055) (lf 385055)) (node (lf 132504104607917) (lf 123158724870198) (lf 132504104607917) (lf 132504104607917)) (node (lf 50033349713947) (lf 134701314785300) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 738667311682322444) (lf 3309867) (lf 3309867))) (node (node (lf 10604437638) (lf 7527082315773431414812) (lf 10604437638) (lf 10604437638)) (node (lf 96111964126363120197550110) (lf 131953878499386) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65428391780423) (lf 1130534359092019232) (lf 65428391780423) (lf 65428391780423)) (node (lf 196615) (lf 828750302432985110) (lf 196615) (lf 196615))) (node (node (lf 123705863954589) (lf 1026915279751790636) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 136352864600170) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192107185) (lf 134703329247300) (lf 132507192107185) (lf 132507192107185)) (node (lf 1105974) (lf 855780690384781354) (lf 1105974) (lf 1105974)))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 8043735278220454035508) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256589733904) (lf 134699301371912) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 3260681) (lf 999873890375516168) (lf 3260681) (lf 3260681))) (node (node (lf 1695903) (lf 102261695397912) (lf 1695903) (lf 1695903)) (node (lf 12148170899) (lf 1035944469373550646) (lf 12148170899) (lf 12148170899)) (node (lf 123710025195727) (lf 138003205521428) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227975) (lf 999876090070286348) (lf 3227975) (lf 3227975))) (node (node (lf 50031738707987) (lf 85769020948508) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389089) (lf 112163071557696) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129454243941) (lf 1103512761596231716) (lf 62129454243941) (lf 62129454243941)) (node (lf 109961632899100) (lf 891800691847462938) (lf 109961632899100) (lf 109961632899100))) (node (node (lf 3422904355) (lf 1035937877001551916) (lf 3422904355) (lf 3422904355)) (node (lf 1035937878814244998) (lf 8855464088253328293964) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007251) (lf 138001460822078) (lf 2007251) (lf 2007251)) (node (lf 918836587893719098) (lf 891817192172601406) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 1188963496369373188) (lf 1080989262411497483) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4228259887) (lf 9150566944242804670516) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 1130512367248523272) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195157) (lf 8191264170624869285896) (lf 3195157) (lf 3195157))) (node (node (lf 11879456909) (lf 1008922871206674456) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 1035951066443415606) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101313184) (lf 1130512368188047382) (lf 15101313184) (lf 15101313184)) (node (lf 3178841) (lf 130849265893396) (lf 3178841) (lf 3178841))) (node (node (lf 1286284) (lf 116558702215196) (lf 1286284) (lf 1286284)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 16175177901) (lf 137999850209318) (lf 16175177901) (lf 16175177901)) (node (lf 11543863340) (lf 909815090625462304) (lf 11543863340) (lf 11543863340))) (node (node (lf 12148121765) (lf 8265123224305089069100) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 8855419056655101018196) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007221) (lf 134703731245130) (lf 2007221) (lf 2007221)) (node (lf 12886040640) (lf 122058139566174) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 1204357) (lf 1026932871938015243) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 1035926877187260468) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 131956831289446) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905573990584) (lf 828744803935240200) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 81000834017453136398098442) (lf 94561624227864) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446929) (lf 109964048203830) (lf 62126769446929) (lf 62126769446929)) (node (lf 136903762026697) (lf 1130512367516958732) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178789) (lf 738667307118837772) (lf 3178789) (lf 3178789))) (node (node (lf 29139004465157) (lf 1117019159478976536) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564735) (lf 954873084648259642) (lf 1564735) (lf 1564735)) (node (lf 55531914428452) (lf 1130494776672829472) (lf 55531914428452) (lf 55531914428452)) (node (lf 3219847) (lf 101166881308692) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 900818893063749676) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 16644636792) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957436235982) (lf 1130512369932877872) (lf 131957436235982) (lf 131957436235982)) (node (lf 1008905281637974068) (lf 882806693175001126) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 13423247412) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 7453223270889304653832) (lf 3195139) (lf 3195139))) (node (node (lf 1187979) (lf 105557411676184) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 131954818023478) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066955) (lf 134701985955860) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 855760899175432204) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768329) (lf 8412526031313100505116) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935583406) (lf 981886980462428218) (lf 105565935583406) (lf 105565935583406)) (node (lf 131407143526567) (lf 1103478676735262756) (lf 131407143526567) (lf 131407143526567)) (node (lf 123154631229464) (lf 828753600967917590) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 123708011454621) (lf 900822191598682156) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 8412670172889455689804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175186096) (lf 138002266783818) (lf 16175186096) (lf 16175186096)) (node (lf 125351036895243) (lf 12348882986) (lf 125351036895243) (lf 125351036895243)))) (node (node (node (lf 73735) (lf 1035947770391609434) (lf 73735) (lf 73735)) (node (lf 26391299260428) (lf 954862084163272756) (lf 26391299260428) (lf 26391299260428)) (node (lf 1513271053890715664) (lf 1130491476527284232) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 3195149) (lf 855785093397463048) (lf 3195149) (lf 3195149))) (node (node (lf 1140957193) (lf 1008911876090232856) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 14630469686) (lf 1482805) (lf 1482805)) (node (lf 1008928926708908190) (lf 134706147213332) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 101165136265236) (lf 3162443) (lf 3162443))) (node (node (lf 85232590957989897410068490) (lf 7527109337371195686940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272032) (lf 8486457142587358347328) (lf 106115624272032) (lf 106115624272032)) (node (lf 1621357445551800420) (lf 1130500274633703462) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 981870490002604060) (lf 91262283989018) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 1017911383462019235) (lf 116559775957036) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 110514274869385) (lf 9150621000632472748108) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 1130514570298343492) (lf 2023635) (lf 2023635)) (node (lf 1026922978950807610) (lf 1071961177267748926) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 13490069641) (lf 1080990363735162982) (lf 13490069641) (lf 13490069641)) (node (lf 7449468971) (lf 8855446060660679245876) (lf 7449468971) (lf 7449468971)) (node (lf 46734747664404) (lf 1130525561388253192) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162391) (lf 720652908340871180) (lf 3162391) (lf 3162391))) (node (node (lf 792721505079361672) (lf 1080980466318344216) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953526453) (lf 1035953265466703926) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3342681) (lf 855771894291628052) (lf 3342681) (lf 3342681))) (node (node (lf 2214846487) (lf 954848890023739420) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1035933474525855808) (lf 14161600707) (lf 14161600707)) (node (lf 1080994217999302828) (lf 138000520839210) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 94567328989228) (lf 101165808025632) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 15369281669) (lf 9150593961442522431532) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 9150666041026793046100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147447) (lf 138003608305758) (lf 8121147447) (lf 8121147447)) (node (lf 105562445267008) (lf 8781650082664010203198) (lf 105562445267008) (lf 105562445267008)))))))
set_option maxRecDepth 524288 in
private def p33833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x874112833f068e0d240cd8197016a42c40068c8d1912324483b8c54a163348c6a08c6b20ee33ba006c08904a6038c00640b58c4202d421e8443088242c4873cbdd1bd51a3e146907f0c461a3c1a350e58212341a871c071000a04aa869d0d30179438604c82a10cbe435638f86ba801f003c10e862321aa064c86fc365067d435e86b80bca1bb1c6c3404b819706163c5c050db8d02436638d866ca1af19bc81c812aa1ab0a3484b50d38ce20a94868c64b0d7d433e00483c4801b09e431082a120fa1ae4006806100ca18f46758cf70d622f7412490cd8ace33e2865c0870112341a007c28d0c46003c1a350c99a0e06146754ce78e3a19fa007d07f02f6066c0cb81930d1e022413f800f1a82339c6818d1b1aa203b422190ad027e35141128c62a18b058c65a400fa0fe1a3c13f80890326065c0cd817b001e348c6778da9088641dc8628c6aa15b018485650c5844a365283bc0610082039c09f906b80e227e605e90770ca1003e83f828d001e1a3c0e8827f0112064c0cb819b02f601ac31186210bc6176c12880f1067e08641a482a10a961ae45ee863d0d6209242b38cf900c242c2347c193032e066c0bd8d7f1a0e33ac6c58d2104f2021c030844301da02f4334863d0d7209e4311833f06920a9c2d78d8e847b1c5c347400f806e0084312828d011a09a483f86230c42085419f906b068e0d2405480a501ae05ec0cd81970326104c0b0841106ca08942dd800f047a33bc6738ce319f233ec1288567096a27e211ec0612162159c11e8a0b0b12281211ec567087a188411e82511a0635446aa84b50b5e30da11ecd231a1231ac6d4813f01ce08f2007c00f19d542c613f80891b4635346978df504a203b4221907c801f34846bf8d071b1636240768279010e042422184b5001d424629683c8a117188c858507fa0fe36c43119091067d41fe83f908b0c4a0a54134507fa0fe05ec862908b1b2202241308db104e6066c7009071032e33fc03081931a6e03b405e86690c7a1ae412782a10c4642261a4833ea0ff188c83f9083851a0d1a83fd08902c241ac6e6907f1a6e0d5c0e1507fa18a422c1308db11b2235ec03182730112093c311908320fe0cfa84dd09b0d49428e0c2812aa113422485190c91905428e862908b212e0a346bd82611b62188c19f8349214543261158dcca18f1c7435250c5994e422c86090b31a6e038404286251b2209b4862819b032e380467f8d19219204fc86350c980c241c484190a5017a09ec10d8d7aa18b422c86082890c464312863c229190543168488342a1871c7c34550c18c4a09aa85fc44709c542f638e86d2a17710cc0328189217302f433686430dae0f0a85bc15b216b02f4372c68b0c8f1c7c335400f82b61a2c34786410c8e19ac37280bd001e0ff2859c1930c460a241ac8342a117422c6e6423d8212018404486230c42429405e823b047a056459f8689099618f4854c695035d429608480612151422e31190a5215e422c6d890b186aa0cfa857c62303260d5c1a1508b9b22422c1288d59214a34dc1158c8300be03b484182730112425c0cd81971c0233fc68c9071027e42b608490ab817a42a633690a78c861a0409650a5a116364431180c501960a341448d7b1b6209441298d59194e015c0528161067e0d241ab8d37214608ac64150a3a146051467050a381da420c03181ad0d32190c32a8078a1431a0c38b86aaa13f04ac038909d8cfe426e38e8650a1331a5c33bc71f0ced422e845862113d5422e8458d90a1230d546e6508b811242341a490912116188c1a38271051a0a246bd8db100c641d284bc623068d425632586aca12714042b550918336064c70084cb09ee27b2847c6ad017a192c338508d8c460cfa845d083211334dc6e690878c4642161ab833ea10705f468c508183a6082a83fc34920e941f6150907b817a41e635c90778e3a19a283ac62101e20a8435c863d0cd202f4218843320dd41ce0b18ce0a0e3188421f843b20df37cc5ee8dfaa0db188c06780d1068d41ae31180c320d303141a350678bf618d2832c6010c69418e22584e2868317ec308433f8682035419f50618bea0e94241461b8be20c1430d46198be2127c30c505f834a13ba0b5c15302d541762fd8636a0b717c430d50598c0618da82bc1ab069d41560d3834ea0a717c430c5051837e13ea18dc62306350ac615f82b101b5413e2f185d50c5141362bc83b10849412e301832705f1407600f803507712f8e225902a97bf0df480e4bdd811e11141be841097b317dc17f82ea97af2f5c5ec85570aba2f7a5eccbe30ab22f725ebcbd917ae156c5ea50498546411e35290458e3a1ae218ec6230639410e06180c709b5410606380d7038940fe03683d2a07b019c07c8080a0771b6481cc7170d0540de16982eaa06b03340698038a06701b422283d2a06303e40c881c2a05f16e42e0828b205b113c06d502b832a136a814c43108b5072e07c806707c602020e3c1cb0186071a30fc4a10c3d409e2f8861ea04b03f416050238da6408638e86eaa03f0a2c2d3501d811e111420444dd98f612d463f44d989ba035c26c41f5840607d401c501b8bfe40662498612a02f0fdc25c50158afa18a225ec3f70979404e608848d17dd40462ff8612a01f11ac23680389fff184c2e382e09ff70b3419083129f5b3ffc7fd85391f59) (ReplayFast.packedGroup 6 0x8ac68482511a052886686805f0112188c8a18a21068605ec0cb819b0326338c68a8d0101ce04fc09586830e2e19bc8a2c4350179288668582ff1441450e1489141851202d289fc291068d44f6166832f062944ee68385671a2544e623185ce89bb137462e51378c4a113c87251338bc6176c895c5510b51448613982751ab542c68588364a1f30a5431280b50522425c06b90e58b821692321c43f0876190a86fc0f32221436e86d90df190e058c64550df82d2059465650db996234040b38c8ca19301a40cb8130a18316842d485ab085e434a648c71d0d6131366268c91192d42163108d8917ba361a824c349054d37be0e985390425361638d86a8989b095c1298d3c983b1a64502c71b0ca91c563108c7b17ba31da325c621087a1104321cd6f17ba35b2320c061017a436c09740b5816a003c3208d6f20fe1c54877862117ba35b42208ce900c203c413c8623067e0d248958d5b011218f605e86690c7a16c435c82a6816b43bc83f871504f2188403180b521be44a406580d9140a2f7420883670c8633dc67584410a7243c4356864b0db60f12321d0cb0c422f7403182791b0236ec68581d3088214e40c2820d0d52190c3368a8381e202f2502c0b50c8236fa05ac063183a1904877907f0e2a09e400786250bc6176c05a822b0b7615345028df90b5e14c46c490f92091281611581e10c4618845ee9125189a28140fb85b1168e2a0c6aac2c705c131363108bdd224a31342d7910f047e363a626c91d21f2319c675813b197902d660e86410e2a003c83f86250bc6176c2dd854d016a35542d7853104d234f487c8a04816b178c2e986250a4e08cc6f78c4d04d202d42d785831b1e094450240b5811e02d412882571b0e325c6c7853901e6014462380a90a32107c6c24c4d8c4a449c6268269140937be033862117ba37e462685af0a6202d462390c10a3203cc0288ddf07be0202626c2511b113076311833f189a1904007907f0c42178c2ed8d8917ba155460e8d5a9a6b035c1a34c1d8c422f746c38539183931363208d351b7e003c69a907f0e2a358c2ed85e30c422f742aa86250b7a36ec29c85b1189934d6044864121de1c54007907f0c4a18842f185db06ae16ec2a69085226644c469a817f1bf203b48648bdd088237ba842c6211ade35dc5ee85af1ada14bc62646418e2a003c83f9085224219042b390e501da42341ab8d34a1cb41fc3208567226e4484842843d01161c5413c800f219205fc0c290e51a6a0d5c31285e30bb616ec2a69139053a31342988d16a2732dfc2c48b80a1cb074c31182490d6218f435c9089054134d631285e30bb616ec2a691311a69432603182790c4602f4334866d0c7a190c35c86a921e20cfc1a48589054d190689b9121210a018c83f843d01161c5413c80f10c8234840bf80bd0cda190c35490c918ce08ac6c78d3d0a62073c10650c980c605fc05e866d0c861aa4334863d0ca204fc03880071b1e14c41064641a0fe1c54877843d210a448489b80f121ca018c13c8193215e0d5c06280d90386058404586212192341c05e866b0c821a2c0ad84b509c6362a89bd08520fe43bc38a800f19d6159c89951358d66435415151338c4a178c2ed85bb0a9a33f4898c5af0a623132890d1211a1544be25a8c04a25b05840ad5121a0fe36042b39085087a022c38a82790c4a16f407885b1224132461288c90a10b003c8428d62a25706146825085801e188c89590851a3d44ae83f800f0e2a43bc6ad856719d2018421e808b04f21894076817f0b7635dc2d7907b04a234e41158c65027e2482894c6232161449e6b785391bd1197e38f865ea0f741ec15151258a7214c46f7512183a6018c3118621186e448431e86b921120a9a891c6211a0a344c29c8bdd1a21448633486b1017a0554126511f80ae029288ec71f0d65436686c86a8a23706fc1b2511980c643c288bc44b0d1d43e631190f9189941266b78c7b21e203a48244a05940a161405a51158cd21c7432e511380b202a2888c08d00a20292887c6230b0a2d12886c43d088237a2327c6dd017a193c33950cf8d4a1ab431e864b0ca21b6c867510b8cda02f2884c0f104f2188c31090cb1a0e361c63384410b6230d45a38155220f02f4334866d0c7a190c32886d7219f433c03a5105817a0f1433691038e361b5a880c197212d43fe35687070db543f603180651ad943ee04482790c46188421b85b1189a30d45a3823f05461ae431e86690d4a02f487881551a09421e69890871b8d43c60e9820ca1df065c503c069026d1c56878871518d6039c8778d228e2b003c83f8d951abe35fc0e990ed0506018c31286230bc6176c11585bb0a9a36b41348531041a1aa432187150b5a281c2cc90f9847e2d1a87ac0ef1a45437e31190dea1e70db41e450f1a0fe43b40078d5f0506018c878817b1a12021c87950f1801e357c83f90f51afe425c06c81d30506018c8788d0921da0a0c03186a90c8619b405e81890d1e36a287bc539078943d60448d7ea1e702f433686430d5235fc0e990f0a1df188c877833ea1e308342988daca1df0d5c6ca50ed8c4210f42208da317ba367a875c0db005a04ca874c56706da12d4201468f8c42138a007c623051a003c0bd8346816b281c2c78a0a801f41fc347800f051a188c05a90b183260d1a05ac62321be09fc044828d0c46)) (q (ReplayFast.packedGroup 6 0x194435c866f0d5601c401d8003000e00f42c584eb1b51162e0bd80d701860354064827505420a9c05e820d049e16ac2c580a50b4a329a656c17b027e017c8ca812d020632b28cac17b021204b2852c19b2116371c6858087027e039c0bd805f1b02429413d91449973017c8ca464b841e04fc073817b00be192c65c9193234e34346cc810922aa440433f816102ca1c7464e865100e622e40208d46a34f05ec3258cb9027e039c140909e9973192c107813f1a0a042465c9100a33b0c3c19b464b833e04940ce820f0c9634146b3919d1973058c65c51a5940a1af28cecd05027e039c0bd90a7061e356a853c109010e465c0ac464b827e039c0bd805f05ea3434084864b02c2429c0d6464b85ea343404391a101ce04940bd80c30192017c8d1803b007a01040218c9d1a8e373c05280a71172093c20f916d1ba609d4218907c841f04fc073812502f6030c064805f0c460d24107833f0c960bd46868087233a46848d1803b007a01040218c9d1a8e373c05388b9083e45b46e98275086201e64fc8078a34734340848087033e04940ce813f01ce035c06780c900be188403986510e3a18ec00d8367082213646e984fb06d60db46e78dd107ba0f4a8d0c1d31b054676311833f05ea3434084813f01ce05ec02f8161233a06bc853d0a70d31467e1ba83d2a33b067c311833f024a06743108d68a337039c8ccc05f00f1465e310868b0e3e1a5c890c1af1ad3139426c464b8692188c107833f064e359a107c13f01ce05ec02f8d69041e341404391550cfe1a0c38e87170ca219bc32580bd224234e48cac04100e14486073805f00e200f464988b92242357a325c0d701aa18842f185db0c96190c6bd8d730b52066c6b3917305560fe46b78bdd0aa1464e09f80e704ea427a8c8c52d0b51463e2d48db09ad335a4107c05f027e05ec8c791550cfe1c7432886830e2e1aac09f80e702f6035c06a805f213e01c413d8283000e083c29685a91b21463e09f80e702f6427c13d8d069ad3067c0ba8161027e039c0bd80d70192017c3108d05010e04248aa867f0d061a0438e87170e361944337868d02b2056c8c78d6f081a107c6b4804300e5463e043817b096a35cc0cd8d6705560c8c1fc80bca31b017c835518b84fa09cc6cc518981ae035421c843d1bd638048c3c5470b5146162b38df48c8718843215183850a36428c0c34b054d45fe31285c0a2fb0d9c1e24d4d81ae032402f86211a9a2f74208917b1a95424606b80d5019e03243108dd317ba10448488dd0a2f70d9c1e14d3da0ee34f28bccd59043a3732848c03706ce424410c517789d61172871d0811a41427e02f90e30e0e1ab41058015000e427a871c05f0cb21a148715175888641c286cd0d9042145ce3108623064a2a428b8cd2f17ba34b28b7c621087610fc67c8bdd19ed45b66cc82f519dd45ae86e868c8c8f006c05e86470c7d1ade38386b6a2d30a2c2d45165a2ca34628b3c069033204ca8b2c30f1b21458e2088da28d9b1c6c36646dd8d8e1b7288ad1150179458638f915f8cd602f2372c30f017a1b940ac5021817a11748108668a2bb0a2c2dc515b9afe0c3c6cc5159983a06b2584c32f161133061878158996b00f401f8cb5190e22e46605157940a19828aac10902554536187824697ab30c41fb8bd4a29702241235147864a0d32880c05f01ce05fc0d6812b12ff437434c49438dea1b1c33348fd8d6e1c1c33248b9811a03dc130911e9133226445c8a5f0236250a44cc899023204744bf489991fa048444c504599f618c467f4bd988c6124423e4b7f8ce202f2500c13905c5274616382e2938f10446e947e58c4a4392358c5b11bb50aae1a48623055508ee50086231a1a08ec1a482ab8fca453211dc23b140234344e382ab1a1209dc3128a0b06ba341c86589d104d2341411581d318ba092407486b1208a0a82505c62314152d0e2d88b4893a3343431289c704d2087468549c78c4627444e34a2d80c642046834a0b8fca2c62500c2ab21f23422155c23b0556235e311833f06aa342a155c8d705561f9415989d1865e26e23f2c32f064a2ab2155ca2d052a375c1a685e30ba6089c3128527140208842ed89d116fa0ad41558b830aae1f945bf4a0185660c1415d8a0b140215745064a2d91ae28b41598b43137128b646b8a2d155a2d0e1978db4945b235c1928db491af188c4e382b505660aac58c88d7228e188c5a485d30bc6176c3128221044e149c54c8b43064e375c2ab8b450fcb15342a8844d0b4908ee51687e50476235e68590b31a02450c311822d2202452c46b4a2d8fca08ec2e985e70bc618943118d0d1a16089c68185271686079c5168bd922a1454e193834ca2a32c648a6c3271531451e54c83271b691f966858d090fca340c1288d068fcb08ec8a68d0d1a12451c10e822b18ba03a468280d91a1a342413b86230fca1f8c683829303a6093435a86b30e361c7c35486bb210243c4193852d229f0a9c2d5859ea28f09dc311823b0fca1f8c6838251228e340c62e821d01d2341468b81d3049a1ad4359871b0e3e1aa435d908121e20c9c2968531054e34642d585a0a29b188c8a18d071a1642bc880914711ae34048a5cce3027e31728a4cdb5043a08846a382511b3128866e9843d1bb508ee11d832f15cd08ee18a831705a20b34163823b144231746859147845a) (ReplayFast.packedGroup 6 0x39c21a90e7a196341c871c1d31399084685280d701aa32b42d4852d001a06440bd805f0c42021c10890e301d6273421d843f22e1438e0e98d208423021c87390a501ae035465685a90a5a05ec02f85e30bb6039c2a883c121c600540e99085087612d405e866b0cda1c7c38d868b0d52057c1978210a0f302f41a59079054d447e1878b3aa1cf429406b80d5195a16a4296800d0322065c19b817b00be343469491a11baa021c07390e3886a2732852c00d032e429414091aaa14b00340cb8d6704fa356a656c00d032e32b4846d08d05060a146b3508d9af60a046ed4cad81d600340c88197066e32b469b8ddb1c02364468c808702f6017c83880bd0cd61c7c3458621061e41cc0ac815d002e12d46fd8bdd217637ca656c0eb001a065c19b8621195a35cc6ea8d151b160c3c846843d0882423e8738df4a11b362c0e98d15010e05ec06b80c900be188405e866b0cda1c7c38d86b30dae09342b38df517ba10446f5836721ed32b622180eb02f6035c064805f0c4232b411d90cb1a0e44ec05e856717ba104433691231a220d9c38d86d7078932b6656800d032e18c46c14cad81d632b267ec53921e132b606480d70c4200340cb8191088605ec02f8087017a19ac38f86e1195a10441b38bdd0cda1c6c36b8cfd1a3e43dc6964cfd801a032431080d7032e110c0bd805f010e02f4335871f0dc232b420684130cd21c7437584eb08ad32b604384430c42188c3188dd3096a159c59f8403145b0c4417bc62b14590bce17b82f30b9d083e3108623041e34a25b9c567167d083e697830f0ace12d459f400d801a083c67549cda11e0832107c00d066e33ec8b78ce9041e338c043817b01ae035402f827b139a33fc2d4852d041a1ab43838671154f03ac05e49cd801a33a413d833719f645bc671808702f6035402f86210c46273467c84b50ace2cfc3158631062233cc8948ce501ce02f4335871f0dc2100c516c37106e6173a4e6c20f19c6021c06b80c900be18845ee841119ee0d9c1bb853919ea010c1e286d50e3e18fc00d81051955162e67f86210bc6176c311824d168a1acc2aa871f17ba19ac67c843d01790cde006819919d2083c6718087033633cc140819519ca039c2ed817b01ae035402f86210bc60cdc67f85a90a5a08342a886ad17ba1c1c67c8671086202f219bc20f19c6021c14080e702f6017c19b86ad0e0e19c421b80bc866f0a04106853119f9083e0e98cea801b083c2c58cad001a2a9c19b46c38c62364219bc2f5145a0c7c0928337033a27345b9433782f60bd41408a2d00be065487186a90e361b0c19b830f1a41411e310843d088245c25b9c31f0c4606746e38da906b646545444aa7841e162c656800d05ea28b402f829501d22a9c5b982f5145a0c7c0ca83610c9642945564b73810e0a0431086231b160c3c548913315312a9e02f828105ea03a45b98aa71a7318c48b24b7381ae03542d485a50a5a16ac8238210945b0a0469c8a2d0d5a1c1c338865902f6017c0758435017a000c03a49cd954e0c3c6bf8d8106b6192c0a984cb129206dc554400da11a34341078d290b16468409280d5236e469c656805f235a36d4006911f1bb627348b680e92365273606b80d50b4a16a431085e30bb6188c2a88bdd1ba612d45898b73056a273411f8d82a23f34348d0805f0c420a0c8d7820d0d5a1c1c36d91b11ba612d45b985671b0500366868087234205ec06180c900be06d41ad916d01d209d48d98ddb088641f41278d83001a094464e911f1a8d46ce13a80d701aa16a42d2852d0b560834823d047054d423606a820f195a162c894908d236609ec69051b381ae035402f8d2706aa348c07491b31a6e16a42d2852d0b560a9c35e871b0d5243c469051b38b0202d2656c20f01aa32b48db91b31a1a44a468051b7832a066c69451b381aa083c65691a70692162c84691ab23420424043817b01ae035402f862101d610d405e86690cd619b438e871f0e36194431f868b0dc21aa4106852d0b52376c29c8dd117ba374c25a815b02c246cc8dac00900e946ce06180c900be006c1fe803b007a104c0538c9ca363035c064862117ba10446e88367087e0f228d7c5311bad46b68d0810902f6017c8d591a9041546ae13d8d82a3531ab43838685025d469e6ea91291a6132b6656858aa26705ec06b80d50c42469c10886ad0e0e19c405e83f90b2237d47008bdd2265469e06b80d50a5a163c2d48e00a32b0c3c6c550a585ea0a04852517383a60c3c1278246a14b065404391731a5a06540bd805f01d610cc8525173832a021c0bd805f0c422f7469783f901d6429605e866d0e361aa48714d399a2a06546804cad85ea0c94553c623151d162e10780d50c46341468f91291ace162c6ad830f0d570c9c547467f864e45ca2c5c58b1ab5192e3108623154e0cbc589458b841e347c06a91291ace3414311830f162203541078d1f2252359c13e80d70b1635ec2d285ab032a35cc32181b50c96357c32ac35b1ac5192e682808702f6030c064805f01d2434c127825304a2324c88f8d388b17083c68f81951ae6035489486311acd083e107864b0b1619548458d628cab192c06b80d50c4a439405a458b827e039c02f858b0d321c6c32a868100e204fc0bd805f000a04b22c5d0a5033604fc073817b00be06cc0d68161195a19fc341871d0e2e))) (q (q (ReplayFast.packedGroup 6 0x93c68d517181ae030c06486210c4a0294055802300b2104421250dba2e218c46534d4d8122059c8b8863119c1346e8658247049607446ac85671a99333605e86690e3a194403a4cbda202364265ac33501ae0324310916f082242441bb8d0e841f432c219817b00be0cd489680bd0cda1c6c34086690e3a1a541078cb51b2234848539100996b0c3c68d4cb188261032107d0cb086605ec02f8335225a02f4335871f0d661a2c06180c902c2083c86d8cb1061e44a40af8015020a091c666824f00b20292658cd2102c632f2107c16103b20a5410780411969083e865843302f6017c19a912d017a19a438e8651041e13dc0cc917d19ca32c409d8072a2fb0544865843302f6017c19a912d017a19b438d86812189083e31084d9041d43160b18cab1a57017c09f812c841f0cd4107816319c218c466c420f866a44b418f8433219605ec06b80c90c4234dc6908d312252083c69583770821346e00690cb086605ec02f8335225a02f4335871f0d1619a438e865103b2086c03a8005008205648628d1aa253017c894517980be00ec03a517199f63364651810902ce05628b7c23b227634628b1c5670805429e683817b00be429a8aacd211a0e05ec02f8c9702ca18c46c590a7833233ac09f9155214e0c840d6512d84fa460a894c0bd212319a438e865100be010c03a458d827e429a19ac4330b1a035c06a85a90a5a017c84883c7219605ec36b86d90e361c5c3368683017a09f46908d07032233ac0848335025d424602f80c901ae05ec86580d50b5214b42c691070b4a16ac310912908ba139484886d70e3619b405e827d09b2362a848c05f0c420f141b684d9212144a602f80c901ae05ec86580d50b5214b42c69129220f188437786f50e361b1c36b8673078a02f41b3836d04fa235e2088d888da713ac810458d83b2163446b8d0c8b1b076406b80d50b4a16ac2d4852d219605ec064805f0c42163483891071a5206446798109078e1b4c36a871d0e3e1bac345845908ba104c272840d1b6a374c1ad84b5225a071a883c1d92116064c6935071a36e37540c98d308b1b035c06a85a50b5616a4296805f0c421634264819b22da41c41e286d321db1c743758d6908b941c60048019234516360ec858d1baa271e8458dc68b1b035c06a85a50b5616a4296817b00be271c0cb9071021216324e3c0d701921884275845d0dde1c6c36b83c506ce0db44e35071833e07640ce8d51a11633c2677ca050ddd163602f813f1aa10766006817b01ae035402f858d1a1207646cc8193032e066c0078d2319de36a42d49187027e04242968d9f087e3546096903b078d07662c680d701aa18940ec90ed21ca36c20ecc00d0b1a35fc13e8d09061e432c0bd80d701aa017c3108623017a19ac38f86b31aa2367c5ee8da3230e36c42b38b3f03af093431684b703b2075c2e743fb84fa0c3c00b801902be0fec1264d51a19616346bf827d02f6017c05e866d0e361b5c06b80c90c4236b46a883c506ce0db48b14d5181ae0354296852f231d163606b80d50c4a43942c64b8380be441a5bac64f078d16362c6800d219605ec02f800f066e2dd45c1800d001e0cdc2c690cb02f6017c3119071208e02f46a8866d1a0234841b0871b061e2c6436b856722e1411e21e90469aa306542c6800d001e0cdc5c19071219605ec02f80bd0cd21c7435c86311b16371c10e916f1aa141c600690cb02f6017c69b8d91032a380483880bd0cd21c7435c917922df09441504b83801a003c19b858d219605ec06b80c900be18845c1916f1a3234dc8b28191032a33fc700810920e202f4335866d0e3e1c6c34586d702be12d46fd8bdd082245ec6f9516f80be00342c6800f066e2e0c865817b055645bc2b39047017a19b438d86d722e3411c06b80c900be1884318858f212206546978bdd082245f4696509181ae032402f86211bea2f74208917d1bd5411e3109047088642428b7cd2122930654880c6311b1542462208195211d41d65ee8df49707432c0bd8b75a36e34a46868ddb1b0637540c8843519e602f4084866b0e3e1a2c37086b10ace12d4201837102be0dcc315c62b0622173a358c17b086a02f4336871b0dae42422c6c00d01ae03548bf85a5001e2dd42c6834b0d6116368bf800d01ae03542d2800f033e0d845ba8b83066e432c0bd805f20ea432c0bd805f0b1a41f25c1c0d701aa1694358829d1416035c06a85a5001a16146c8825122f12dd60cf800d01ae03548bf85a5001e0d84310862322de45245ba8b1b170608fc6c88d071b0618c40ab8153065e362c0cc8ceb027e44028a4c34b2292360a8b7c00d01ae03548bf85a5001e0cdc0cf836102f6017c8b790cb0c46434c58d8b830b2245946ed516f8696376c21b90cb02f6017c83d510da21a37cc21c8dfaa2db37540cc8cf2a14b09446c14cad8cd202f24dec00700e9190e1a5830f13790cde8c582771b05084605e907b0cd21c7435c91811b0609446a3400d801a06441088d1f01ce341404390a502f6017c19b8d730c8602f4334871d0dd6035c06a8cad225316942d591768423429406b80d5195a16a4296800d03220cdc02f82111a2a34c404380e7225244ce06b80d50b5218842f185db0aa22f742188df4a25305ec05e866d0e361aa48788d8a8423429406b80d5195a16a4296800d032205ec02f82111a02) (ReplayFast.packedGroup 6 0x6640a890cb02f6017c31080bd0cd219ac38e871f0ca21a2c35986e11aa233445ee8cb50212057c1878d291ba604fc83b9162996b33cc67c83fb22c532ae10780d501ae003409281d90336411c0cc8d3d19e9083e06a80d7001a07648c38cb5198107660068cab041e035406b8125208e41fc13f81d91a4f422c6c04cab841e00340ec812519920544865817b00be02f4655908b032e41fc8398d811a4e18845ee90cb02f6017c05e866b0e3e1b84334871d0ca20544678813f2112458c6df508980be41de0048072a0e704946dd4cab8cd61c7c370868b219605ec3108cab02ba056c00b8c05061e37446ed8bdd22c6374a655cc051aa232ac3108623061e334459f8bdd0c6246126a8d0731a6d301665e8d82841f00340928cc9219605ec06b80d500be083c60286f5032e1b1c82386838ce602f20a8c12503b20034865817b01ae035402f862102a2064c0ca8157208e053c66480bd0cd61c7c35986831aa22f74822906f20eb18c46fa506f861e075e2b381d699f733ec25a8cf8a08b380425a83349aa308846dd4683801a432c06a80d7024a05440c9904702f6017c0ca8cc9017a19a438e86eb019218842d291870b5637ac25a8459196237a20a8c125001a05ec06b80d50c421a0c0cd819902a2411c822906f19822f748c38a21061e41c42c68d50a0e333fc21e8cf8998306640cd8125219605ec6968cf7198204fc8cb506f9b0e461c69e5047a08e09f413f8dd1230e376a823cd831b0e461c896504582a21a0c0cc819b024a0034865817b01ae035402f8621017a19ac38f868b0d6633045ee91871a9a41140ac8015021209348668cfea08b1a0c0a88d4d0cd21c7434a819b099205ec310830f211234a26a6c66d0e361a04334871d0d2a066c6c190a71a41330667b8d871ba20424660415182a232d46a64d51a08e34da6a6c125086e352e21883349a7b421421e8d90996b049400680d701aa461c66841518d0606640cd8cb502a2346e89690da82a31a0c0cd8199196a054c0b08125219605ec06180c900be188405e866b0cda1c7c38d868b0d661b843408cf519a22f740a88d37236e34bc1fd856707fe092c2098097049e02ac646415182a206640bd90c499a334b40b18cd099eb432c0bd805f017a19b438d86810cd21c7434a81d91b0634846758d9122aa22e469e4cb582c204940ec800d219605ec06b80d5230e34b467b8d871ba2059413e8c9f117241dc6a54683824a0034865817b00be188c0a78cc90d060674602907f04fe02f4334871d0d2a32d467a8cfb208a34c267ac00d024a053c341819d180a41fc13f8cc9219605ec31084b51a362f746978cf519f1346e09290cb02f634b467b8cf5827e42b265accb5001a432c0928cc902f6017c0a78683033a301483f827f017a19b438d86810c4212d467a8bdd1a5e058c6694cf582a205ec6968d2b19ed30160ec800d033a422c09280d701aa461c6dd4683801a0494664814f219605ec02f8621032e055c187827d017a3014334866b0e3a1c7c375868b0d66083c0ac8015049a1a0c6f58e0117ba4612341c1250d05332606b80d50c4233248ba8deb231241d2664d187086a37aa602c125029e065c0ab827d219605ec02f80bd0cd21c74375820f180a32d6698816319b130160ab8683896a18c419ac62120dd083e092800d01ae03542d291870b5637ac8bb8d2c82af18846e88dd517ba12d46e9414fa10a12d46c54125a19605ec02f83350866049468c8d07196a09fc05e4125841e0cd4310862302ae053c3418b3f024a066c6c18ddb180a159c6e941258c42055c0a786230d062cfc09283350782178c2ed819d20fe163c2a58b3c8d07055c0a78125041e05ec6648683033646dc2c68cf28d07055c0928433066a432c0bd805f033a41fc67a80bd04fe1a0c0848cea99eb33240ab8cf49993055c0928433066a0544664819b0d06346a0abc20f066a18840cf819320e2360c6ed8c051ba6159c897414f829e04941078433066a432c0bd805f02ae354405e90e90c4206746a6907e9aa3049410781d9219605ec335871f0d16056c0848d5119e5055e0a78125041e10cc19a90cb02f6017c0ab9091017a1a0c874c19b21b7360c13f8dda8d0705ec06b80c900be18840ce907f04fe34846758d8b096a34ac6c4868308221c5c1b386d907854246107817b0c4219a438e869519ea13240cd91b7211345b409f912099eb19a438e8695024a07640bd8623033a422c6938cf5208b04fc84481ac99eb049406b80c90c4233ec25a8cf9082242441bb8cf4824b083c2198335219605ec02f8125032e45b46c18ddb04fe02f4335871f0dc230148748dd2980b432c219817b00be083c19a8ddb1b0609fc05e80d701921884358c41121220ddc6e7414f841e0cd400690cb00be18840a9814f208a067c0c990711b06376c13f8c050ace1ac2822c335199241fc3108d1b1a9b164c6024d1b9992065c0ec908b0866432c0bd805f017a19b438d86811a4e34ac6784cc9841e32ae69481631991083e2198335219605ec02f912d017a19ac38f868b196a083c0c881951a9a346c8228159020a04246555045a2ca0c3c8a44d4da19635340af8109208935368b2830f2201346e0b0800d219610cc0bd805f066a44b405e8cb5041e06540c8866d0e361b5c335871f0d661a2c0ec8153197a353410d90db22e2)) (q (ReplayFast.packedGroup 6 0x110413f805f017a19a438e866d0e361b5c335871f0d661bac81183c50a5e37fa811c27f011e18841b38019081e0934209858508b1376e1078d8a937b03ac4de4d4b8a5e2d12553c539168926f61078df5154e26f46ea49c79ae6271c00749bd804a083c05a800d0c460a244de8342954f00941078e01087a021c02f8187050a02f4335871f0d6641bc6c542f78aca173a107c0eb041e009417b8aa71bb6235c13f91750312021c02f80bd0cd219b438e871b0dd61b5c811800f1a96055a811c02522ea021c0c4820f05ee2a9c6ed88d704fe017c05e866d0e361b5c334871d0dd60a1c83645358a6e14d42e74cfd8b663812553c0eb004a0bdc67e8aa7011e188406c841106ce09c48ba8189010e017c05e866d0e361b5c8a0802511ae017c0ab90f71acd2a9e047862101b210441b3827117ba45d40c4808700be2a9c318866d0e361b5c8ba805f078637ca67ec0eb041e0094811862105ee2f74838907322ea021c0c488d704fe017c05e866d0e361aa467e80b51acd41ce05a8dd0a0e300948ba80870312083c81188d704fe017c05e866d0e361b5c334871d0dd60bdc836c62117ba00343118d4b1b7737441a183551b75408e01282f7041e376e0c480870c62376a6f1c0f70859376e075827d22ea017c05e86690cda1c7438d86eb0dae18845ee8df322ea352e02f8d4a9aa314cc7024d4b811e188426583c308ae0d9c209840e841f00343118d4b041e420c6c148d7a0fe376a107cd4b1b06235c0128d911ab60a0c0a782f7011e188406c820e9a9b14bc6c74d4b804a1b0a69ec03d013933d629c8b8299e714bc6fc42f7804a12d467982f72286374a679c4b5004a37ec00686230c62076217bc4b502a318c46fd40258c420544012808f17ba112420684111bd6104c1b383771bc6010c17b47e5940a1ad217bc08700be03ac21982f704e20a446ea818719990bde21980eb0b4a16a42d5852d08b2408c1e242f381d210e45c1402582a237d425b8025010e017c075843105ee09c414782911ae637546c581d3030e02f4335866d0e3e1c6c35986a9049a42042b482f285ef054400686230fca362c679818705ed33ce0a88df5001a188c66482f699a310c402f90f2999316a4296843101d6021c02f827d017a19ac336871f0e361a2c35986d70d520fec1e28deb230e43c46b943c580be0f123f2c1511bea1f9446b8dd4937b0d546e348d7801a425a3f2c151089a37ac1b680c7019a10c40758025010e017c0c38d8b04fa02f4334866b0cda1c7438f871b0dd61acc36b83c50a5a16842d5845908260fdc20a84170496378c65184b3849e444a0a8c7e5052209c406c80cb096a18840a881571ba6083e2088367041d05463f2828f04e2036406584b3096a062401280870c42054446b8bdd081a10442098367137a14b42cf85ab0312021c02f80eb086a330605e86690e3a30163758458937b0624043805f01d610d410790e31ad9235e02f8d6f01d610d40e980bd139a19ac336871f0e361acc354824d0416141417941518fca03440a847e5801a188431289bd11ae023c3f248d7937a169401288d7096a00343118dd3068645fc8598c0509ee34bc27587dc980b41b415849bd91ae12d400686230892076246bc00d0c42189446b808f08921f96206841100561f9246bccc104fa301425a8189004a021c02f8cfb021203ac21a80bd0cd219ac336871d0e3e1c6c32886eb0d161acc36b86a902b2235c2d4852d195637a48c38d6f05ea074c10948d781d6033406389bd11ae091a660c4b50c4236240a8808f089200ac2084cb584a6190a602c069004a0034310862502a209f4602808f0892103420887e581b60ddc3f2842c980b12d40c4808700be03ac21a80bd0cda1c6c36b86a9180a16a42968cab1bd2461c8788d6e995710d402f83c6980b021c25a80eb0312017c21a80bd0cd61c7c359868b0cd21c74375865100d2003406680c7137a091c46b8159020204ca4dec05f1379235e0b08625049e235c05280ab00b2109246bc4351942025c265845682a312d40a89084804b009446b8291232a375246bc00d0c46465417bc3471ba907661a38dd2804b0094043862105ee023c224841106ce235c138829103b2055a46bc62505ee023c3108449081a10441bb842d0056003406d87e581ee1f9217bc025096a0034311913f1ba5009625a8621061e0bdc012802b01a6235a17bc30f05ee053a2c6c52d13990bde1878151896a003431086251b12023c224840d08220d9c1bb842d02a2083e04381d981d642ea0a8c27104ee036c07b8d7e801b03ac0064125861e2cc2006c00d01ae0354310812502a234445ee918722dd0546092800d219605ec06b80d500be05440ec8191032606548238cc9017a19ac38f868b0d661b842c691870c4216345ee8c05041e32d4084815f061e0c446ea8dd305ee458a107ccff041e376a2c6ccf71b0e3744107c109061e057a0ecc151024a0034865817b01ae035402f86210c4607640cd8199208e083c6558cc117ba3344679868b0e3e19ac05e907114420c3c59f858d0b2234da679c15b02ba04241878cf299a3035406b800d024a066c82390cb02f6017c69e8d4d017932ae10781d90336054409286210c4605846558cd119ea2f74510830f167e16446a54cf5886e37ca668c1611956083c06a80d7001a04940ec819b208e) (q (ReplayFast.packedGroup 6 0xdc6043818700be02f4335871f0d16009400686210c460dc4187815f167a0404084853920e50dc6043818719ea3642092c025010e017c310910f06e2379c0928dd51ace37440c48bdd1ba6423c84688d7017a19a4335871d0e3e19443708df9225d423e14585a90a5a360c13d862a9bcf188421a8431211d04961b8910f024a42346f39112a25703f406d4de7810e061c02f80bd0c422f74335871f0dc21a2c0c38025010e44b465e830f02ba05846f3800d223e373407e912a824b00943108623051616a42969141024a356a8a0c1871bbb021c140862b80be02f4334871d0ca201d400389cc86e703f40e24371a21e0094043805f0c4210bc6ee8dd51ba206245ee844d1ba6423446b80bd0cd61c7c34586e1225e005c1b8837302be18ac6c1512fa2c6360a6f3d16320e93776887805f004a37742178087030e423405e912f22250fee335871f0d661a2c0c38087066a36441fd8de6a26f18c46bd512f8c422f74335871f0dc244b46f38631085e0094043912e9bcf19ac38f86e10d16061c21780c7019a009404383351b220ff41878413082a105c0ae8de7194e058402c80a6a25f37d48b18d8aa25b19a438e86511bf144ae1ad81c2a22737ac3188df29bbb061c2178087089211346f48d6d050202f4335871f0d161acc3708c9f07fa0fec6c34c9f8502031c06680870826105420b8ddd193e01646c391730151443e043805f078210cc8879083211a44ac6ea8189222544ae1e0910f21064234219808700be061c889c0bd0cda1c6c36b9112a243458c6ad511f89ee009431086231c0234dc6c884eb223d444e1e083c3078e0d9c1b68537224e37ea887c433010e017c8878dd51ace062488988d7211a14e45ba51138866021c02f84491ba6444c66885331bad444e36b871b0cda46ac05e510f88660f04043805f030e443c8468451017a19b438d86d70cd61c7c34586690e3a1bac3288187018e03342198025010e003402f862107860f1c1b38009002e103c039815f02b6104c187816108ae364427281a50a72071468f510f8892061c219808700be43ec05e827d22130a046ad50fb80be19ac336871f0e361a2c36b83c321cb061c0128087002e0db40af908b861e3622012c0eb0049076614890e4804b0094310800d03b2138a6ddc0bd0cd219b438e871b0ca21b5c8da83c29a4f188c0be83471a5114de310824b811e10420ecc24b004a112c22781d91ba202d400680d90c46092c012844b1b7607661258025089e235c223842f0992021c02f86250c46349c13f81d90b7a422c0078dd31b32159c2d88b4902aa02f4336871b0dae334429b8636a1170094227862503b216f412588d71a4e09fc223844b085e021c02f85e30bb6188c2aa908b0ace14d405e815521ef2d1c2c48b48a117017c6d1912721f514d6336871b0dae19a438e86eb0c42334429c8d5f09b216c46b441d98496009422381d91ba6422c6df41d983b2092c012844f11ae349c22586250c46159c29a8b450b1216e45a445358bc6176c2a541d9804a111c06c824b001a188c0ec842f010e092c012844f11ae349c13f805f02aa02f4336871b0dae0c4425b853519a1349e012844f0496349c87b800f1b0543de012844f0c4a349c2de824b11ae112c2f185db0aaa438a5a3c623221e2d1a874c2790506357a871c05f00de35fc6ad85392211349e1258d271b05436e2238d88849703ac12550cd85ea43162b38a98a17701ac14380daa107178c2ed908283af1acc0eb424b8c42009400690bf0495378e047862108220ddc015840d0c4a0a1c6f180da849700940068621049610bc27150a7851e461a843c34b16310a162f185db051616a488b855084970a1413e8187004a021c006805f0c4202f4335871f0d66092c85381d7210d429e1258025001a1884679ccf309c5427e310800d09be13941479137210b0a1c2d285ab08b9163602f858c841f061c043820e99e7112c2278df284970a1413e8087030e017c05e866b0e3e1acc12581d7010e061c02f80bd0cda1c6c36b86690e3a19446fc8cf3078937e602f91b483af0c3c13e808703ad092e0128625210a37e41258dfb089e41de14790e49bf30a1413e8087030e017c05e866d0e361aa483b8d6f21e214cc6fc5085850a09f4043818700be02f4334871d0dd600940068621210a0a1c1258dfb089e169426f85ab1ad3139422e424b850a09f4043818700be02f4335871f0d6619a438e86eb0ca20c3c012800d0c42188c6b4841307ee105c8bc87e70496138c12780c7089e02a46535085878200942f185db20ee37ec2279083851644aa83bc28504fa021c0c3805f017a19ac38f86b30cd21c74375830f004a00343108d6907ee093427181d3089e35ea6b4c6211ad2115a142c02520ee0a124b2c34b12c941de310800d217d0a16012800d1bb641dc8418285030e0094043800d00be188405e866d0e361b5c6c48d4d21094246006868e9a9b35346685087a0c637a2842d0631b0d420e0128ddb1b2141de88b910ca0e704c467f507185ea427a837c2770502357a6edc621001a26f24e3c621137b113c271420f82120bd432040258c42009410789bd17ba37ac6ed80eb204637544e3817d210d271e70089c704fe1104043805f03a614e44e6502381d6021c0c3830f204541b631286230b6216f42c78b48a04718845ee8e011bd6) (ReplayFast.packedGroup 6 0x1c7438d86b90d520cc429685a10b5619fc15343319ada017c8788d8683b3043c04386251b32367c0c3844d214e35fc6af906f03a616342e0859e801f043c01286210bc6176c31283c103b216f4198800f20fe15541fd84b31abe14e42c28c3286630cc40068621081a076468d8025021e18942de85350662021c02f8621017a19a4335871d0e3e1bac3708cc911ae360c2d88b3110c611646588dd29993076468d808700be02f4335871f0d1619a438e86eb0ca2009408786250b7a14d4198800d199233861878b72999318846c885b108ba18c427284df1b150fee2d884b283b30cc4087862503b2043c1988c37001a188420683fa986f189483b43fb821e021c02f83fb231636ea1fdc10f07f630dc83782751acd30de1fd83310823021c02f80bd0cda1c6c354866b0e3e1a2c334871d0d7219440128d5b1b0618ac03a852d000a001c2cf815f041616ac19082a687f7043c6bf4331821e0094310862507f60cc400785bd0a6a10440c3910f11ae360c22385b1186b374c2b38c368823009408783fb0662003c31285bd0a6a346c043805f0c4202f4334866b0cda1c7438f871b0ca21a2c36b841116e60c3c46b85b1186e163c1e34b73804a021c02f91128a6b1884311915b1b622cfc2c28b40882318942de86211b0635fc6c885b1186e18c42c78d8b19a2436a1fdc3c1021e00942f185db0c4a0cc42de85550822061c46b84b30b620fec6cc44b38c4230dc2c78c348823043c19880b5021e0cc42598411010e017c05e83c10bb6178c2aa86250b7a33245b98d731ace35ec223830f0a6a449c5a34cc9821e12cc5b991371acd2dce043805f017a19ac38f868b0cd21c7432880250c5601d429c800511ae45940af44b3a11a43a483f4411821e0cc41e085db0bc6155431285bd21c63642198c0d9001a188c2278331068e443a198c0d9001a188c1a3833087f7003406c909686630cc422480c701b20334087808700be462c05e866920e61c7429686eb0b4216ac22c90fb0826374c6cc8417082a41ec64e84b31b9d0cc6224810f010e017c6bf8d8304ee43ec05e410f801a043c198842f086610dc2188335214e378c6f4410d861e0432198c10f050e003431083fb0662061c69390b3081b138c88743318662043c0068287212d0cc61fd810f050e021c006805f0662411c05e86690e3a1bac206841116e6375488b8dd096e700940068621145b138c358c6210c4637ac6c58e0117ba0c3c5b98df48823429c84f8dea881b021c02f83fb021e0a1c1989047017a19ac38f86e10cd21c7437580250c42188c20684111b06235c6e88bdd145a374a206c3fb021e0a1c0358025001a188431190a7210a37446c384eb061e34b43ed912a86630fec0878025010e003402f8331081a346c05e866b0e3e1b843588d8311ae2cc46f18dd28d6319ac38f86e1001a18842718025010e38046c59023166237d2206c3c1021e0a1c8488dd5004a01bc31086231b163324187840d1be90cc61fd8025010e017c31083311a3602f4335871f0dc210446c188d71662374c04786b088230fec087828700d6009400686210c46104407e80db1a721f6a208c4c90c62447a198c3fb021e0a1c0358025010e003402f86210c4a16942d58331082234a407e80db011a023c64e84291ba62c8e20b881a8823132484786d28663043c14383fb0b5214b42d285ab00d60094043800d00be1884311841101fa036c04787db20e60cc405e441189920f04012808700be01bc310862309ee338486c8d21017a0c3c839840d8fb62c8c206841107320f9a670c62109d645dc42d910687f7043c143800d0c460d1c1fd497f92fe06ca598c36d22c51b0e310862316610fee36183fb030e443c2258dd087f71b0c8728d1b004a021c02f86210c4602f4335871f0dc20fec6c18dd111ae2f742258dd31baa28b62b3912f145a2cfa1fdd0e51a36021c02f80bd0d86009431086250c460fec3188ce1061e2cfc2c285b9168133866c5844b1b0d1b0e08786c3030e3382361d0e51a360094043805f017a1b0c335871f0dc235346ea88d7088e374c1b6912e9a9b439468d808700be02f4335871f0d1619a438e86510d8600946a6830f2227057c00280749a9b362c223866d0e361b5c6c88d4d1b111b0e872810f0d8633861108db48d87021c02f80bd0cd61c7c34580250d860c3c0af8631020a3382872c025010e017c3108623089e1124226910f21ca37446c38deb1bd20c3c13e810d967e02f42b4862f0cd61c7c345810d02bd443e0c381891ba94396043805f221e02f4872911304fa36d2889d0e51b01423e0cf84eb09ee423a887d0e5089243ec6da50e58442043a86ccd2904fa3482847c6210c462cec61682430662360a839c66d0e361b5c335871f0d1633441e290e51ba50dc686c80bc824b09ec840410f824a00341449096821b043c08685ce824b04941b8842f21210dc61b88d67024a003431084e3004a021c225844f088e374446b8dd30a720db4668912f1bf31b5467ac71f0dc10dc6092800d06e210bc219843708620a1419a4371824a0034310837109c5327e047840c86e3061c0928025010e017c225844f088e423405e866b0e3e1b841b88d6d1ade35ec1b6912086e3021c0c3805f017a19ac38f86e10d6619a438e86510bb6113c2f1844b0aaa111c069802506e237a464f8df907f9))))) (q (q (q (ReplayFast.packedGroup 6 0x35bc67c8dfb224e0bd454b42ab861600948b78a0716e6432c1878569081a176c2f185550c46162c6bd85670556358c1ad8b188b17188c17a8cf719fe16345534569861e1884311858b167e2a442b385691af5162e187910d21fa10342b48d7b19c2347a2b4d0fd03a60bd467b8ce519fe163429c80ef0b1510362ed85e30aaa188c54c8a970ace1032258c00d0c46319462d90cd19050c2e012916f140e18846c18d891ab633ac6c882f505ee418c88042f79b2218842f185db0c46361c2aa8b3d152e2bc45838157861a12dc31682f6804b281c00686250516009411d8d0d1a2631746828d0719c6019c07d82f502ae113406d808d1a5a28b20abcd0519c60bd411d85690c42188c0078d15151e2b7c317830b0961009650387bb1a4e01b41e0844d222e0a2c3108625004a03ec06d808d085235346e98157164632726a6c6210c460c3c3d687db0fce1f5c67d83f705ea35ba693c00f004a349c69cc22d1b69349e0078623061e1b0c67d8d391a4e35ba69cc62319f612d46b98d2785ea2a3a012c00d0c42188c6328c5b18e2137401247bb85160034310862518ce360c6c48d5b19d6019c07d82f51a4e113406d808d0f8a1eec696c42907ee1eca693c621001e362c25a8ade9a370ab406d4d11855e036a658c4f7196133262b390f688a311441e08cc91ba6343e0a88df4999313dc2178b73199237546b98e011a621ac40318ce181de45840eb4cc98c4212d46588d2911ae13ac2b38c2c99631884311830f0c622cec2758d36995715442d04c3581de2732619c0ef1a5d301600680ef18bd2dce5b9827d04f6359a5b9d1091b052d0600681d909ba08b46df8b31896a371a354c4b503b119ee123801503a6057c6b784b51ae519b606c83468c9f1c5c33d400f889e420a006c00f2286188c0068347001d04361448346801f003c0868d0c850b113c61b410d850a003c0068621021a193c19b8b310d5218845ee800f0cda3442370c5b108b11b5e6d486311b6119b6007805f1a12432c68c80e9088202f4336871b0dae1b848bd85369663112461b464f8c420434007800d0c9e1aa685f864a8c9f18840868bdd001e3444142810d20de193c1f7800f00be34646848d0522461104074862b219e0044106464f8c422f74007805f089214dc1bb8d0f1a1234446828d07008603a403a86510e3a1a9432790f0821b04345b9458d968233fa29acda31afe159c6d8433386662d1a086c2850a6a30dc142853520de003c00686211a263414271800f1a0e074c0458d0901d2192c68a8435021912c625885ce8a6b0a1429a4337a3160cdc6bf4535801e113c32580eb089a10bc06380d9019a003402f8d091a26345468882770116163429a80bd0826105420b852d0cd2343c64585a10e3a016405485ab0dd6093c22e917721821394680834903910a160078d0d1662003431084e3050a1aa25b9c00f22dd2cc61428b309683159c6754b3d9b2214e46ad4b31801e346411d913b0dc3111c354c00f1a3218c468a4285801e34343548285001e28b4598828b0dc21692598c28b0d521694142800d210601b415881d8945b1884312808d011e322c2148b231a251b8600682bd21751aa6354844d0dc11aa600784491a26003c227864b085e031c06680eb0516341c13e858d0a6a104c20a84170a5a343c64585a100b20ad4054464f8a66345a142c00f1a1a03ac327800f145a0a148538d10850b1884075864f21062f74516828b0b4a16a429686a904fa0224007800d00be0a143258de7017a19a438e86eb166218ac6b74b318b5603ac007823b07ee1162516c28b01d6193c2d4852d0d5209f4044800f00be10cc848864b017a19b438d86d719563452327c00f089e192c2268449085e1aa413e828b0c9e1b860078d108c9f003c3278d128d53003c683467fa17a1942327c00f04760fdc2c6464b831e34522c6c08b00be14d405e852d0cd2168438e85ab180914d602f808b0c9e3342007c0eb001d10466b388d70c42178c2ed85551ba214e4619440d9af635446f94401a1861b5219ac55116790cc61a58b1283b319fc325410f8696192a086c05f017a19b438d86a90cd21c7435c90810b1a0c9c8a7400f801e10cc21b84311bce376c19a4025861e0bd4548400f821e043405a810f0c4a04342de800f004a003431081d908021034198863114590cc60868d1b010e017c012800f021e18942de81d9081a061c05e866b0e3e1a2c334871d0ca20cc2200c1d9021e189408685bd001e009468d840d030e1002206c62111ae37446c185b117ba30d2200c08700be02f4335871f0d1619a438e8651021e189408685bd001e0094206844b0801103631086231be6361c2d8830f168110063588631066345945b941d9821e04340078d991b3e36c4198909103b10cc6087844b03b318c46d4410d801a188c89f800f021e0094043805f0c42188c0ec8331186e0cdc2278449089a443c6f48deb1ba204346c34331801e076400686210662103400781d906620094043805f0c4210446e88d6717ba09d46e98d83017a074c335858d0e3e16a42cf868b0dc2032c06285ab20f6093c1298251193a351c02b80a9014a104c0b08401047e0572208c08700be003c0ec8277017a19ac38f868b0cd21c743288ce1001e07642088331804a021c02f80d9089e11348878d6d1ba20a0405e86690cda) (ReplayFast.packedGroup 6 0x17046554115822a035c06a83c10b490f4e68f8cb519250f06007917e833b003c1b0819c822b003c8378187010e0034312811518f635bc6c4806303a60c3c2f2862f07a6113c1e08269045636fa1e9c30f1ade018c6d1906f030e021c6fa83d30e3e19ac33dc0f122890f4e0068c7b01f2021c34586b30cf6093c888816107a6334a317cd891b46003463d86250c4609ac650825301c6091c359871f0cd602f42148433138237a420d89bf07be377a2f2cd89061e368c1b08d2f0696162e3118b10866319bc05e42ab8c4a188c135817505560c3c19884b1096a34c465a8ca2896318843118b13138a0d2c1298c8c866318843118d23193636a40b284b512c10aae3108d7f192e34846c58165069612d44b4414f801a18843118c6718d6317c26e830f066104560078625022a053c6ad830f055612c4227858b078209a41158d628b17357c6ad86250c4609ac2148c93082e094c4e044b19ab60c3c2588d728557053c6ad830f001e357c310862306c2347c1a58b13096a26f46b9414f801e04540a789c7055510362188a828783014404680f900ce178c2ed86250152109404083df0b8215442cf42ab80c641bc0c382ab07820c3c0e984b108621032258c4b50d85103607c80871b5203c405e866b0e3e1a2c3598247049e44440b08cd907a704140ac43c180a2023407c906f030e021c3128d7f1b1603c421d84b5017a0f4c334822b0e3a09a437580a91b1e104c2d9845885571894135842905560c3c1e0862504d618843118c9b194612d44e28c4d04560f4e1ae81d887831884311841713822cac12984b51b510aae3108623192e362c25a82aa829f003c08a906f0c420d840a789bd03bf018c0c38087033a0c3c0e982f70cd61c7c3598247049e077a17bc431017a03c487a41df81e605cc888419d89ee18846bf8d211b160d2c25a84eb16dd053e00783610c4218942148175137a189413586210c4613dc0a7830f151a12d44b08b2b16762c4c4e28097034e32320a7c4f71afe325c6908d8b082e0d2c2758b58822b41bc0c38087001a31946338c6b00c603c4218830f03a602f4335871f0d161acc123824f04a6094462a8c63011a015c08a80f518b20294082816102b104561878621137a1952007c00f029e34348b78d130862035406b85a90a5a420c682800d18ba05ec06180cf0192179c2f185e5033a03940778c8b1a0201440c88114833b0a0403190e6829f053c2064115810208a408a83cd03be00e20a7c14f001a31ec1168dbe829f003c0ce83d3029e42341e082f68823159c8a843c18962178c2ed86250c4616e42a683c1061e332431286231af633fc17a858b084a0f7c54543c19b22356c31785311b1d06761e9814f05ee0f04007819d197a0c3c35886210c462a64548856720890f4e00781990322053c208822d06be2d02185c4b51961053e17b8087001e05ec06b80d50b52169429685ab029e35bc0318281061633e46c482f502120a0403181d32352084a185c3c102f606440cc8d2f186637d46f386d2829f2a5c00780d501ae16a429685a505ee021c0bd8b73029e0654185862f061e0f4c6748d1f00c2042421880ef017a19ac38f868b02b2058415a917087a7065400683d305ea1eec62d43d383a6018c06a80d70b5214b40bd80cf0c421894311858b15322a44109842507f21ab41ba87070ce202f460283df07a518be0ca808702f634846ad8ceb086203bc228c06305ea0dc2185c6250c4610a40ba830b061e162c22882f51a3e257c64944518c4633944af8c88861734846ad8c9719d6105c0b282f51299053e54b82f70782003c06b80cf001a18940ce830b08a2076426e814f0c5e0c3c2c5842507be467a228c0d701aa16940da82b722e10c2e312830b08522a9c187858b0c5e0bd42284aa78c42356c64b814f082e0bd45634a97801e06640c882f70782021c5b98a97061e19545838d7303a62a9a583c191096a0764116835e954f018c0cc819101aa035c2d4852d02f644cc61a8d30952f13dc31086231a42053c6c584eb15da0cbc59d4a8d8c46328c698895f82ca105c4af465589ee0034310862309ba31fc62f84eb1675162e310862315322a441fb8a8c85ef0bdc206c00d08190bde2ed800f01ae420c2f185550c460bdc6b78dfb224e195406b90831bf6066483a42f7801e035c8418aa7152e176c2f185550c460bdc2c58d6d1ab635dc18785671a952a5e2ed85e30aaa188c6bd8cff1be60bd4702853322ca2a5a553c00f01ae420c0c88199082208b41af8a2d9662076232accf905ea422c54b458b85ea162c1878cea85ef188c17b8569861e4312258c00d18ce0c3c25844518caa0762208c00d190618c463f430b8c4a10a4310862319f63224155c41716560cbc5634025a22a0272007c5e30bb6188c012800f22de061c8878dd31ace360c46b91170ace15546e884110a7205545a2400f85563434007864a8557443c007d117001d0096865800d140e00948b7830b0556103431084511bf618c48318df488a30c3c1e086210c4615a42288a2d167e16342b382f51af528b61e085690c42138c31747bb845a33c2228c3c108961144358c62f0d620764318835b1b9918be25a8cfb05ea35ca2b4c30f0c42188c5488a99096a159c6798e0085570034155840d9a7231c2155c5db004a178c2aa830b22de281c311830f0556)) (q (ReplayFast.packedGroup 6 0x36b429a8db10b5a2d220abc30f0c42188c6ca8dc7096a27141288d4482ab05441878115001e00340aa819d02ae08746374157801a31ac31086250c46318c134815682630644098419d801a0a1426e4155801a31ac63d8625190616f42584151801e003463382251b01045600782230229053e0c880da822b00341108c6e817b02f4007800d021f31c41128db4817b02f41b0810f1b4634bc6c4834b05ed043e05e8361001e1894311810f022a053c10f82690616104469b8d5904a2190a0a7c18706c20cdc86586251afe3644690843d01da0d2c10f85bb1b1e16bc4008210822b003c05e8361021e30dc22782251459043e0068c6b029e0a140ef40bd801e00340aa800f001a054405e800f04460034641800d18ce08841af8410817b003c0068155001e0a1c087844f0b4a16ac08a90cb0c42061c0ce8d89186637a413e8065086602f48768668833b061c0078287021e113c2d4852d022a432c111800d18ce301463b827d086201941b69104821f003c006810f02ab088c6384151844631ea087c00f0446043a08ac44d214d043e0068c67061e1952007c625001e04546868d131a1241bc045810f02a210c407881d50b7a342c68c8d0500c6003462e85e30bb608ac681854d1a2e073c29883331399054608781151a26022c0078d0d1a2a05443188d1882a3345421a8d0d0c963414031906f1a12003462e862501e219ec334871d0dd60544685822b1a06170468b81cf0b662734186852d01aa16820a8cd0d0c9634240318d150cf619a438e86b901e20d240a882a6821f0454689800f1a1a41bc68483611a0205548b78d0d1a0a08ec0ce83f9021d0676045824701da0604031907882ab003c08a8d0d06c234148378d091a0203b4689808b0302018c68a8435017a19a438e86eb0696345468080ed1a2608ec31084f709d62dbc1fb902902a316cc68b4115801e189404381151ba6359c6cc8151033a235c510820d032a16f40788155052636d20aac8d71ace178c2ed91170aaa37441fd853902aa2d1a149c00d18e208ac6a381cf04ea018c8d789cc841b08340cec19d03ab06544e3419d9ace021c8878dd5087636d46cc800d18e208ac13a80631b3203c46a38d8304a241ec2d98dd682a304540078dd31a52054451088d71b3203b40be8d6704ea018c04385e30bb618942dd854d1bae06742989131096e27341b8856503aa180c2e7420d9baa12d40cec8d71b32178c2ed86250b7615346eb85af096505466da8d991a5203b46b3827500c600346388151089e08ac6a381cf033a16ac34780d50b5214b410686a50e3a1ae485282a2833b113c310819c848f113c31085ab033b169406a84e282a334a40be80871b3203b403182751baa10ec05e866f0e2e1c1425a84eb09a90456043800f001a061c837811502a206740ca824718f635bc6d18dfb00c610dc07885b1017a19a438e86b90dd60a4c186c0f91ad20722149d0491b45091e007811502a206740ca82930b160c3421e86250b7a41bc0c38087001a188c12383d318ca03c407c85b10392139422e86f50d8e19cc20683250fd10f4e007811502a2067431285bd052606542c5830d048e178c2ed854d222e44941e942478bc6176c2a68246861b0c346ca44118c460c3c208458ba0de061c0438db11af6018c21880f1017a19a438e86eb01e2003464180f90392381427282ab8b661172149c19520de061c043834906ba0a4c18685b101e20a9c35f87070ce20aac206430d8c4a16f400685d30bc6176c6358d5f045635042a685271b5a14c42d68b47188e12cc186862d0a2e15a625b85ce896300343118c67061e159c5a14293869200346418db1045610c40788d59096209446c8419d822a343c0ce8115001e0a4c36b86311ae6178c2ed86250b7615346ff85af0a622e041e9c325168d0a4e3548e00833b0454687800f06ba054408a819d0526067436b85e30bb618942dd854d0c6237fc2d7853116122d1a0cec00d0ba618842f185db0c4a320c6bd8e01045612d42dd854d0a4e38141e982f519fe06440ce43d395e22bcc2ab8aee833b00346418067026d055e12889c482a30454007862306c2055c0ce8d6f1b4634bc1a581511bea066467c82f521162a220cec157001e04540ce819907a512c66bd806320f90f4e1b0906f0c460c2c1e98d1f1a4234dc67282f50ad10f4e0ec8187010e0d2c0768a0b07f2163403080bd0cde1c5c36283d30ace083c6ad43d3830e35ec6c882f523390c2e311853522b645420abc00f02ae179217bc30f0b150aae88b90fc852718c46b941d780c608320abc00f06c204548378187010e178c2ed8625052618bc0ce81df00ce055c04680f301b6112c2de90fd0aaa0aac187840d0cd61c7c34586b305ee00540e9815f03ae35ea17bc623049a159c69b834b19fa2c6a155cd911a420d2c123c5b11701055e007811506c218bc312862304d605d40ab83d3001e04541b0862f02ea055c187862504d612c40e9806320de061c04382470e3e19ac17b4247861e021c35981d7048e094c65341578c42188c6c88d21192e0d2c0b2896912ba055c4b741df801a188c6418c6718be159c1879086833b003c08a8361033a0aac0a7906f03be0c2c6b9462fa0de188431185351abe35fc8ad8db10fc62cfc58c8631064e075c6d4871f0d4e445c6f78d9e878311342f185db0c4a) (ReplayFast.packedGroup 6 0x349e280851e9a47105c20a8e8c9a430a741a64b45968a0f0a68fce93028639ea68cc43316df2dbc1e346df8ace1b7a68bc03d082e026a47ec253013223f48a54d158a8e0862687c18502120562686ccef08b11ad635a86608e2701343894d0b8206042473e4d098a56194a682c0612155340e0c2815922d604b2680c1d104aa452a108c273054208448a54cff84e60744128824899fb110429783c899f716c41534cc9888a332267cc31f063133de1318cf381ee02a2269c4d30b2218ca678c4ff0a3933ae159836499d30c0c1764ce5860a409a671c1f705d533862c2863499b317a425b4cd388d24182664c37d07a932f62b985c0996b178c3144cb180b2107c656c377077132ae16282e0994f11a42424ca385a60c7264ec469090d0c5e192831699370eac2444c658bf63192649c1fd05e1323607e84f3032a40ba645c2c5064e0bea644c48b09e515be2c2856e990717643144c7f837e0d7a63dc5fb0c2531de15d836498e311f4637c5c50c2531ae234840c98cf06f40db80da98cb122c3094c6383fa0baa62fc3ab09053176045808918a9316e17f82f08bf317e43094c5985660d7262ac5010ae1313603186db22064254885801103ad311e04680f501b530de1ba83dd207d30d602c80a6986730d40c28c32986b30d4799818d1ee130d60c58187031e3cd2619c189030e3d3a602c65f0da92e061b68b7387922dbe33f807496b30184340903b025d2d260218b4781d201d25a2c67f00e52d0e02880a6968316b42978598937f02644df81ae967b0394024841b01391b7e12881d10dbd2cee2e886289663064c0e44b2b954e40c2591c04100e914f629e85430bdd2c6e2fa862887030e041bf85ee8dcb022413e86e49633426c0eb415582aa3f62589c37907712c2681784f2960f10d432a4af1807a106c0398ac7a2ae026a387c27b03a602240318b7f0d6e1c3a553c2b321bd053e034814e952f03540e14a8d84fe442a541c5750c5128b6187818702b1288619d80da9417066c4b049cd89da115a4e3c3690785271629683d4938306bc04d89bf8cbe1a5a4dec03d02ca01c24b7c1d712d300641e44961852240b24afc44b07b125768cc8cef08ad200660e81ae8fd30dd43f2c44b207d1f8e20d809a8f7715e4214471f89da06ba1ddc03707751c7616683148e3700241e147198be218a238bc65521511c5614885a68e2711e4091471186ea077a387c24d06120cf2384c52d03bd1c1e84d81248e0b281403a46ff8bee17c418346fd8a661ab488c46fb830a042409646f5889a036a374c3a508491b7e139913504911b5e14883448da300cc08886cb85da0812363c3a70af21b1682784b68d870c241a4833c8d7f28148cc46b5940a01ca1bdc7e500e90de61bd83790bdd1ace0c486548d631944673812c84cb09943144527827e149a356d0ff07911aa604290e0804b021401246a580c627321b8c06306e10bce04582f28d47019486746a18112453234dc0eb08ad1a3e21a91768d1709dc8c046898116458a107c281041d1a0621d90f2878303641e0467b82fe34aa33cc17f23250f1621983c48ce7021469e461f8be2187a03ac05f00e901de02f807680e7017c0394159810e0562105c06304150276042809c84930224124415b810e056a0afc08702bd0266042809887ff022c1ff43c380ca0f0a1e4c06507910f1e03283c682bb021c0ae421380c6084a097c061025d04b6030812c8257018409543fd81160ff204dc0850135027e042809e849b022412644038116100a338c71b0e1d19be38d86fa8cd71c6c35146698e3619e232ac71d195914a638e85288c9b1c7436f464b8d8e1c4a324c6c70e11191636386fe8c871b1c37a463f8d8e1b4231dc7070e3118be38387108c5b1c5c37e461d8e2e1a6a295c71f0a55179638f86ca8b1b1c7c350401b8c9a006a2c5c649003514d6322801a8a5718fc00d45298c76006a038c0e700be01c2092c0630249149e084806121450bde0be82f68a4b181c30c44dd89e22f8a204c08f081102b604680ac8153023405444c78be6149a177c5f705dd102e047840a881f023c207421980d60862242c5f50909130631084c08987188426144c58c4213121eac06d07a902060338080814f023405340a5811a0292055c08d015504ce0348132896f17cc29244b38be614aa258c5f30a5112262fa8488890717d424144878bea121a176c5f705d90bc62fb82f085d717dc17544118be2187218cc6230631103631084c687af01b41eb43d980da0f621fdc1870c950036006871487f3181c82943db8bee40da1e9c37d2065072e02a81ca866f00346414333801a31aa186c00d18e10c2e0a581ae80e3456403842f7810e04140b18158826b01a409a42938c5215e417f8204826301a40984285850a05940b18e90848f09dc12342859d66059c781424781da0d2c150413780d2064409b4211a1aa1aca0cec087030e0c3c08480630502074c17a819d049908362be8424833b067435a41df80da0f6a0eac19509c5067638d8681025d055e0ca84e082ab3e8c17a8f4682a31b1c37441158e3a1a22087c08501c6095c0238098817b0034637400f801a003c05e8c5d044a342a05ec00f001a043c05e800f0c4a04540a8830f02aa089410f82691b7e055c2e08285033a18942e081950bb6178c88b854b1b9a41b45a3419d8c46))) (q (q (ReplayFast.packedGroup 6 0x4fc2a9424784a2091a351cb730d453b660e98ed89dff0c840d38efea14715742ad8c44a13f0e2c6934bb38b1216145d74bad8aae15745d94bab975a2eac5d3496180ce03cc4b0509b89da11725a1c0f31685425e23484c0a123144c01c508f86d610541fe508d863a0d1a845c04f0a320e4a2d0c1dd0431167e2cf80d90b41422613b80f1204316cc810508780b20292842c5fd0c21420e16285ce9e1f14e4787508188c611ea4e0c045138141fe0bf80ed1a0941e617a87b6a0ef05fc83ac103025941ce0c6812ca0e3329c1dc506f853a0d4a836c16901c2026a4e0c1691381413e2ef8484a09317a4243504799b2121a33cc2f50cf141162b98dfea07708fc7fd50378b120c9c832503381d209d432a8d050ca20014039503183a61a92817c27b1a0140b613d9118a053163435d50238aee18a27aec33d1cd13d5e2e382e29e8f142c2634553850241c22a7c5530bba153a758c0cf01820722754cea91eae059c7584ea982d2058c7544f318bf618ca725c57d014610b271cc1cf1e351d160c290ac81a738e439c80d3027e3e2c24584ef107d034e067874501821ce40e48f3101a6033c03484e11e792dce00c800716e538e63a287390fea20fc7aa8e388e8b0c14725905b0c0e3d543a28f4700d63d747d34ff78ae612da7f4c5e50ca53d7e0cf84ee824f04a40938646980b301404d4e4b860a416c3038f551e8e3d7c7254fd98af618a27c5c80d00da019c1f54f7da34a0a8a71cc0cf0182019c0d581c91c713dc62d285529ecb18042c486329ebf21147aec5331fed3d5606980cf09c13d4673081411c3d3d3e09c8e1e9e833d0409f81451dbd3d0677e813b1e6d3c5609f8f7c9c9701ac03480671c963d0409d8f149e8f01b47f44f35864e4162798c83f03561fd2790c6570db242241e14f1b84ea1a92351c6a303ad3c5e0e78f0f8506075a785c4570e0b1c143774f0380a203cc04046e3886210541fe83910d9a1b8a776c44d07a93bae06b80c703913b9e06380c50b5123f620f86e786ee1022348c3ff0b3218ec3734015861e094c3488159000a005447e46918d2208f435b86630d42001c04c4ee1896a057a47ec27311f904be0c28109025d3b6e030818d16fd3b6613d82129d8b044c0994ebd831604ba75dc5ff15d13abe1f7856a94b7296c7578895023a25ea757c119024223e252dc8b5127e046c52d4ea780d243aa44fc89f012e2232465c8cd0ab2232a752c6230c513a8624f90609d3f172c1724e9b8a02146a702c5c30c2138066fa85c90ad537fe28584b69bf713fc28d4cad898e12dc02d8cac9bf30b5c1774df5899612e26f9c57d014609aa6f7c39d075e00e26f5c327069d37a602c80ac9bcf3e547d185671f55378e6ef83f2840302342bd820104d9377e04682b303ee099a6edc1f705e1375e1d3842696332c6403a47b99f7e3b441298fcc87e71f643dc877705260cbc1f980cb01920d1c7dd4dd59ba62212302c6050a0a173a6e9c2cd1ba30cbc6a24dcf84ae3af24dec17d13793736303905a9b8f15cc3144d83857617023c5c1fd098d0a4e18288590526360c3c587769b7f04741714dbb8aea368a3c5c2b30f1535fe6bb8d59061e35fa3c5ccbb011a09ac133857b03c21e2c17f8d550f5136b624d84828f1707843c54d958bfe18423c5c2ff1b2a17fc6aa878a9b2b18442ae88429b070a4c1828859011a1eb43b785ff19761fac308855d05661f7c6bdc1f904cd32ee04682b71af5212e16287b382320b8a3adc2c505c50a4e3ec8d8b05fe093c6ca8d5f011a0074017884b06b60d5c3ae875b047e1ecc65d8dc71b5a1cd46c185f5043a0a4c6df8097104d32ee0468153061e373c74582531e411ece11f87c48eb70d5c1ad801d049e0234017875b0f161ca408c8cbb1d0a3c5c04b82570f660a4c785475b811a37340a98dbb1b9e3a1412b875a9b9f1cd46c0873d02321e723adc75b1e363c2c17a821d1e1d37367518f311eca3d9c17a82571ebe08747ad484b8eba35dc1f9c23f10950fc61f883f30c8d371e0468e7d04a6095477682271dcd36fe74d8ea105ea3a9a6bfc08d1afe35626ddc08d1d76059c78b4db184aa09447624dad811a09541288ea49b533ad41298f8a9b47023c04684289b3f140428e4d99847e35de6bb8d9902ca059c77d4d999aee023474281631d59365606580c9011e0d1c0074d91811a054c04b8d831d4a09447514d8f891a31c26adc48f1ab5362e04681769b03023c6c0475b9b16363c1ab8ee08e6b1d6c6c8872702421cd26c8c11b02321e523adc7230e9e04743ad4d8f9db239ec0b28eda9b173b741878ed89b13140411f83f70ae1361e04681749b07023474f8f5b04a63d726c0c469098935fe6bf82f51db23cbc0b48e9a9aff02347a88ee902d23a826bdc57704d535de0468ea31ea605a47754d73865e0c943d74d6f807a2e0621c8b809adb07dc1364d59811a35466ac8d511dfe059c7574d599ab23d526b4c5f70c5112ee26584ba9acf00f403991570ce5357e01680c90265356e231847c9ab33bc40b48ea69aa3058c0b28e8a9a9b132c3ed4d4b80b202a26a3c58f20c9351611f83129a8302241398b7e880710e41b683c91bf2100a69ec539078d34e6045843b0ca934de140818f221534c607e8d2f8326036a696c0fd1a57065406d4d2980a602025d8c55d17612eae2ad85591755) (ReplayFast.packedGroup 6 0x371a2b7c56f17b711a484b8bd1898a111c88384e0979b1614301863297970ddc2054ba187ee17125c4c3f71a6121b610e905a8adf21b42b78b8922022f2c5e683ab08aa2e825e6c3b117852f2e26585c507ee18e41d88bcc971321b42b7910107562e2422a8bb497130ec45e54b878b1e33e4832486d90da15bc88091c9180e11545e1486d970e15bc4369101099641345c485c507ee2f3431cc585225618e25c4cc2309963d9422a8b8917c214945ed4ba38c46371a5c3c56f170e31ec2498902970f132c82e831f090e17b418c45938ae61c622b7cc0117460ec4607856f22022e1c1d88bd10b26310c1fb9145215630f25d1cc0f220247246088b87978a27561fb912b23ad15be88091df07120ec41d58ba3170e0fdc8f0856f05860b8420e825513a947861fb8319063e475a8efcc7b23bb122c24451018ae644028edc5510a9a46fe226903ea37315cc823486d90da111c26f910783360c6a6fac579220d17162658df50b8a44ac31b4b7ba38e17a48df486da12e46e22c9c86d185e2dec57d82c50c060c9c17d910d09a60d34171834f020628042c9907ea3b315e41d88dfea3af16142b585c30c6947560f38cab15cd474e2f985791d4947460f084b0a39f142c25851cd833e05ca8e5c25705cd103e1bb840ea393121c2bc8cd8a38f0ec48e2c579096d46e68dc8579223d2be68a88af8a38716a42df51c18996300a8dfc3b1090d31262828c48a37b132c60951bb810208e28dcc40f06ee0e0c24351b78bea46d62ba8ea4a367079c528ca510a3d46c656c8612a35f143c0f884c69eaf3d5c3094f098ae63c220f9c50f03e6131a528c389090d269e5288097134d30fe8a28c3ea35b03b471c4ad9891612124f3cad913cd43fe2b990fe95b3079c6558ad8a35715cc2dc51a9868a0c628d3c5bf0a9e088c1f54bf397e631ec24988f4a34715dc89149b9a022079c4dc51a18aea16e28cfc5750e3146767ad91230aea327c22480d901ae45dc8be51978a02420c4da5195871611ea8c9c5fd0c25463e2c7918b8c0218ca873d0e7193d462608e8c70a30f059c20e518581ea02928c1c5d10baa152a8c0d15d225d45fe2f085eb0a9545f61a2831aa2f72b541628a5b05c545e631786da85cb17341725177857616fa8bac5810b7d45ce15d835ca2bb45742e051698b7245a42e05171896e45be2f5831ca2db0aec578516b857a16fa8b2c1e72159458e17382e30b9a171c23f85190c21344615e8d10a2c3124445a515b8716079c27f851e88ef11dc17151598942414a8abc05701594556162904aa2a3079c6555149a29231ec23c8d26a29f178430d514d9e8e153c10d85bea293079c1734c899912184a784d0ff1e114516282858f0ad5097604b825ca287025c20e514180ae029a89fc12122770b8c2e6847ea26f122c7854f09881611242dc4ef79dee3c240b28e98a26b11c42605133891a31ea898c37d088a102a897c4490b5144b60fc8268a2570c7c18d512783260c6a892d01115bd448e18e85d91d490ade15b85c0a243403c242511f8bea3a9288cc0d70689445e22485be87670ecc2435115858a0b92889c5fb22231244309510f852a0d4a5ecc11d17b143de54390f7150144363019109864e18d2725c3891c9543fe1c290fea20f0e9c6ff51018c4641b287fc377096d43f622485a4a1f743a461c50f79a6229da87acf570c21423e1d3908ea1d7142c87550f3834e05ba878c4ff0aae146a842c2b3210943b62529026a1d7181c2a550e988c637d2873c44921cb0ad42df50e381e23302870c4490b79436e06a81c8a1b30c9459b50d58b0a3cc2867c4a109e543360908d8ea18b04843ad50c1824211f285fc58920c942ce2ae8340a15b0484173508f83f212ca842c1f904dd41b62f986289ed312345cf4f21856a1702785c47d0b9a0b8a524c48d14913b86246848f11751a460758f0a887b10f4348401584ee00524dfc0e1137d1b960c386e48d53038c3544e0181d6426a6d8c5592109270607089c09b5303ac79046e386d61b8a69ecdb11b5133ee0788cfa9a6f018c69b430b81ce0c2a68cc0eb1a312d660c68b58968311045a04961811a2582698c5851c0134560c48ee09a07110469e4bb18ab22ec23f1c0e50fc533c61448d30992704246814af18aea170243bc0e515e11a8613e86a08d1f03bc347468b81da1a2a344c43d0d111a060328680909f10c48474849808a41b2414c55719e120961478d148daf066c36b479985fe324a339c0df0ce51e0616983188eeb015c10244fd89fa1dd23bec22d0b7d1dd60428089010e3a8a27ec7810f322094424877d082620a406380f3081600dc011837707060df4427848709fa1e642b982050ee920a6424877d082620a46a580a90046014402b8877081611143ba84fc9eb71304409c5ed06391dd63be8087011215cc7b48f5b07ce204c0f387749ed3022c042841c90ef008c64e840e8f03021c04580891ed113f63c0857f01160214044825d083a15c40f0838909fa12c2439c44b186d213e2bd857718ba21da414c577109d1dd61c58774904b42b4424481f893613ca3bec08b01121df42b98579104a15bc414477d8efa207c2ba887710e642b604580890add1df6859877d0afa42b2859c089010a079c12e477d98ba1df2856cc5d104942ae303861aa153127c24185df20a5429e2f58550a14b)) (q (ReplayFast.packedGroup 6 0xb8417181e7023a22a24f6c15905a617848ac8a3f177a274a4f3ca0f03ce2a1a4f0c4c909e526e63018aea8b07181c8ac4513818e138a101c5570b06367a0acc20302b227ca231c493120d0b6e56c901082b30b6c0ac820315c6406c48342db82b2449c101c2db063a0b4c1018a7d15f227ea101c31d0bda080c56c84630406140416d831d0bda46cc4f64463863a0b4c16d90e9233d080e4f389b914ee0b6c101851313c226d44fb85ff08c6465a289cbd90a25279e53b850105b60c7416982c3143629642ff8203227229ca4dcca7720ca0b6e18e85ed13ce2b6418e8c0114be0b6c16189b905c10b6e52f8c0105b628344f3831d0bda294252fcc01063a0b4c16d8c7b1509279e600831d05a629dc8dc848d13ce297a8dccc7b14ed2ef61618bbc980346e48e9919f0a020c742f691b323d630028dcd19f063a0b4c8dc90a8a3a747548cf831d05862ef48e98c00a3ab467c18e82d305b6475463d519f85b627d48cf8a770a020c742f691b2a33f0c74169919ea123144484846e98aea1ba25ecc1e717b1144e8a88ad28a13144c28451eb8926228a8eacee114a9474e24689de94a3079c17085cb14a1453e1c48488a1f707bc0fd803897a30d14148828d0a9d29de8a78a7705b627d253bd0fb19460c7416185ed177a0b6c5428a230a02180c5e8913914ed474604d86670c8611628cfc2db14e146262ba842ca2e30b4c17f82eca2df0b4c177514f82b2449e16d8c1aa24b250c22b45c38b8614726cfcd9f0b6a09445e250fb85b62fc2874d0111435349e7ff81e7180340444d94bd99a4e11e41734bcd94e22bac8a889f4978f12444824ba1892623ca4f8c57f0c510b6e4f882db13e7056460549f185b627b416d8bcd14ce079c6558ae08c7310840bb42db82b20b6c60b815905b62f6460091c11806188c5d086330b0a2f1c8cf8c1885b70b6c5ec863923aa27c231cc62321d218e45d089f3233e276c8a88ac493e727cc8a88ae8a1d327ac8a88ade97b32f645e885df0bda0c6416c905a94eb079c41442db97b2188c16d820323d243a48cf8a6d21f6463c8558a74a1f72e8452650e997f618cc536858514dd371e264863685b70b6c5ec4ce9835637aa31cc4cb0c71324e2478bba98c704741734c3f8996301a607c327160130063018ae297f7180c50c4bf38996240a5f0c4cb16c12f666e3912702e52f465e884c0979b0b4c6744bc58a0215b237ac06d0de92f0e1fb9092977b079c1704afd823a1d6a520c1e7213d05660ac82039eb6441c18e85ed040613123cfc5df20b50b661ab817282f30c7c3c0415982f2182c0ac417982f2309457e8a4114d905e60bc815915fa29045324179a3a605e40ac879f15fa290416c42db85a60c041764179a3a6056457e817914820b6c23184cb202e2932520c2d3148129162238c9e94830c0c6314a3183fa12c241ac6770da91e7e3cf8159994605623cfc83519462bf43c7879e906b29045e28a411786290441a8afd194628c42658f351429290657e8ca3148229945d08a4495fb474c57e4bbb823a3c2a5d2c2c505c6237408e8b5c95fb45bc18e82c305c2078425891df14ff01640bb4a4f8b0a4432525c5e120b527561d784b0906b453c18e483387ee45123cfc57922e20ed46d18ba48b93031c2704565979a2bf225dc447081510762c2850682b30564538815914ce05e452a848d21510b6e5d08a4a85b329f43cf8a4f0f42275453f8573063a45c416c82db1bdd05668e98159083911de23b8604883b302420e8463097630946098bcf09ce405a284c2150aa112ee20e9081071214242e484bb21d215922e4cbd307ee275461f9045188514268408c4117c2105487d441d82f22fc20acc159180210742469124883b05e45f941e5892246220acd1d3083a05642469081071212348b791d11ffd05666078bc51a6227b423184bd010e05841848bd919262b8416285cf05c20b8c17e850903ca018c0ac45c58ae63d1a283c4c91e61119e2b984b2883b119c20e817917422fb2233c179177510760bc81610a2a0c2441a883313c22fec5de83f715a60b142ff82e305c207940f181590b92119423385710a52095436483950839056680b85cf097a0624283810502b111ee637847a8acb2f8456685c50c06132c16285690aca18ca0acc1590a6b08f429a51df82e605dc07a80a8a1d30fdc87444bb88c612ea7b4c1ff09652e968b78579096e0e848ef48ed974a23b2758c48d17292e962478ba494930b142ff82f8947b29045248a3c880b10142124a3ba2560c622c9cb951ed2478c5f8456f8192032c8be4179994605e41d883ab0c463ac42c9856f14ce29bc22a8a3a9d633ac416990f783fa0bba758c56f1d6229c42b790a997b6184a758d1c914e12f6e2ff8a1882f32f6c0bc4203888e13820fac5510a96085c2d24179a1ee2dec85482d305da121c6c582ef060211ac236820303ea03047588178a15343dc854856f147d47a62658a64a3cf115452651c9a372299a1afc35f044e0d828dcc493115d43de24484ab090e11b423585e91b1647248dc856f096243dc0fa806700da0f9a87bcc6521ed47960c98172a1ef2a1453b8a5307ee43da803c4cb0b1e0fdc8034179815205e28f1c49311cd478605f80c90392361a8efc31d22570b6416d8038a0cb34c43094dc782e605dc07a81c89a6317fc5704c3d8be6) (q (ReplayFast.packedGroup 6 0x4140b180e702b632b40394cfb882a422a658c18d20e9271e21f89c6972310cc4e34b5388722d3e1b683c2968b04140be815a964f0da441ec47907211e5e7d282f51fb511f60f0823481a7034c632873910aa11f482d883f10aa0c143fa8b2720ad17e609d81451e79034e23e883f01a617e420888548bf301a4033873909261012069c0d318f617e4069c797107e2154069883d194e20bc24787388f2f01a4033879710aa034c41e8ca7105e1ce408e8ee31c32033c060806b0e72072408e83571e5a41e47894b278fea0c9c3db4b1f9e963c5473146098882073c30445f9964e20fa23ec83f0bf22c7a085c10b020611f22fccb270bf10c561638314964f124c39c4b1f90aa177c0698f55098220f641f84cb10792c260358067057608da559c3ab1fed28f616385ce92c3342403a48ed859a0c8417c47ef8ae60eac6ff47d384f233ea3c5c13920ed1ab60cd896083e715ec0f9412780c2049a1f8c08b07e119ee03090d68c1314e43568f0e8a47010c0394005827e36a481c867b002e00145a2450da3960d4a25bc1f91e8d12b610b854c887b0a2c696442b8a161e2a202cf271cc204ec7a443b589964162157c0d501ae1692089c5f30ae6044c0fe8cb4822700ac2b985f31d4a360c2dc8581055e0ed41d88112876b1fbc40c87d30bf60c9431a42af8ae645742dc9045225e1092089c5730056044c6dd85c1057a12a45844113805615cc08983b1208d0676046808f0855044e6c184ad0226019c03480c1019e072440488191d6238da089c4ad005644046c183b50ae646bc0899045096e17a428682af0b260e8401c9135080a138406a81990b520c1c19f8fbd1fb63db4187819d164e163c7fa43a1811e1312157d101095a360c2c984d9060e0cfc7ed8b531fe1044e0158d83076a15cc8d781130a16148c18383a1018a0abc8dd43a1860e08646b782bd0461044e8808113005615cc8d783b51b060e848cf8471098a32c489a84c9020205841e984ad060e0cfc21e8b4f1e6a2aca21ecf6d1f7a3b3c7f38fdb0866021c0c38a2d04fa039403290b4822715cc26381e1220223b48808573235e131c01583b51b060e848cf8101095a0584089852d09b20c1c19f8f6d1f7a3fc47ed8a2d0d1a36148168fa50436087c8748fcb1cc23fbc02f80e91ed1044e2b991af00560ed46c183a1233e12b42f9811300560e848808573235e131c1da8d83233e0404256841302c215cc8d785ab060e0cfc7b68fbd1e923f6c13e8a2d0d1a437475e82f51f4a086c10c90e917220a3c21e411382260444304419d860e0cfc10c8f6d1f7a3f6c7a4819d1f4923b651e88ed1aaa2c7a304c3070c12370c2f7519fa3c200e28cbc2af22fb16742df4f6988761b921dac573076a3da26c1c5731b05440601585f3236900ae2b985f3005607e465accb5098d41b607980a8a03b06fc63b401581c60052015c5730b8215cc0158f470452089c05e906c805700ac287c229044e02f461e402b855e0af415d802b0ae612cc26383b70a1e08646b7c307010208d2362c48b09f500ae2b9802b0d8932b6861865296270324270402b8ae600ac2e045458a8a17ba251c4c909e900ae15e84a30ae62c4c0ff85230452086c11383b9195a00c401583751ade122c584c4fb036e2c226b7cd4b095235ba45ec325117935be7f98fe71f7a3b3c7308fef1f4a10e429980df04f61a8a251ccbd203a15cc88085f3057a352c58981e103fe148c0f88229044e465c1dc8cad05ba02f41ba83790c1214b42518ecf1fde3f9c73080e51add2c4e15d82af0ae617cc7a384c70bc617ac2ee850f1626086402a917ca32f28f46558ab2a2fb0c1c11a4b55876e2d5289cc0c521b50c5e11f83169e9f3d0471a8f4f1c2d43e687c8332956f2adc007512784a20d327dac3a308d6121a7c2c573098d373e7da8dcf1f09445e7de8fcb04a63b3a883cd3d1f6e3afc12b8f86964b023c59250ff83360c62874d0ff222e092a3f1c0490fc53cee16982ec9c6f38643974b2586ee00e258fcb25091a2c7a70cce251e0a386409f8ee29c4b38dc71281451e7538de09c813b1c6d09262b382488a6f14dc00750e187061022832d1bd1811144e0618512a0670a442d44c8b8c06322a6fcc325069d2e4677685be958311c426084bb09892ade8708c9e95672acc55b848d158128965128b90887b3fd47f98fbd1fce3fbc1b6852f0ace10f25a9cb531b3f0c945904b95a3c62e52693c1130bdd30062638bf38bd60bba5ecc2d505ae00e25aac3a316a92d4e5f08b52979b018c8194bbd851e08625c8cb1d065e2aba476c8ed17212d566fc82ef05aa00e231cc63916d91aae19286aa969f2d545a7848d16a52be67ed8fcb06963dea56cce5f1e4605147bc4a8597e62412512c327064a2a724dcc5fb1371284e509832f144929de0cd834494430ce4510463996ba124446e460f8c1e122c53b863894fb112c1f549df93be124445146398c1e122c0ac84f3220e18e427180d922f918e6311831d0bda176426286390c5129de82881588c1f29dc693860e94ef183c65190a894e7067c27d4a5f874a1222307c60f14be283418e4a5f8c1e056424e8ca31799286e06280c3068908be146822e941b17b424249fb846e34a411849ed85fe31da307cc7b13d9170e2e1860e93ef43ec17549f39d76184a4f6c31d13da0b4c1618a7117e2) (ReplayFast.packedGroup 6 0x39a4340861f01011a0606580bf003a00bc2008da30afa0b0436582308803167c2004127a0b6414c30d80cd0196032405f808d003a0c0c1128081024e16948ac849f07c63cb40b887350d021f0c3ad87a48d03023c04684271f62348c350440188021a04350c8210aae20aa340c08f0d0221bc441900710c51a062ab886710ea2e2442e440190fe21a443e885f1712208a023c0470d421004201c0cb019a16a4065802f0432023c72484031c9a14bc43e44018a66211a1fecd5f019600bc10c80cd0b520ff420084030a661f0c19787e0880739042b38e4c8803393c2b38e6e87fb032c0178219011e39ac7118e491f5e0bd43e14127819a032c7b84047808e03245e890ab10b1024e0b281ae808f14b4350808f011a020c0238d5f0126049c61984011c1238747138e2304fa10fc1b6806501ca4412093cd5f012603340648e5b1b02100c09384e1011e39540468e0d006200742c183bd07fa3942093ce5b1b02023c0468031003a0c3c7058e31024e160c1de83fd1c59100e72d80cd019213840478583098a17b418c87d4880337346af80930a5a02342008e151c66395c18784030daa430c68781671c35100e0478fcb1ced10060c5852d011e10fc2008e311caa0c3c13e83c7011e39540468e13087e019404186d5220644748858d0101c638fc1138e5c880314b404686810daa430c20084031c160c3c0848d1488031a0436c90391c520424097832f0801100e2968681220610fc0c58065010609f4072910a812714b4047808d0106383c7358e2b1c9e100c71080931cd9100e0478e6b011a383c3038031003a049c2c18ff5077a399c1fec4270832201a093c0cd1625024e0c2810906da10e425a8b590d02100c36a86d9218633d481c8d1502b60ff40968243048a024c04a8126808f3d7429686a10f9e38f44028327060e023c735836d0872393c0468e0f05be0f2436a86db0b1a42548168e45043a088471d8d3d008e07440f44f5d8f9e39cc73488049ce70c9c72f4e69863631641f94e3d86360a4a200ce291cae1a042008d149c231e0c441823f0fd51a868ea86a11c7a38441d08e5b819a03242714e47861e39a2708c0cb019217b48468e2f1ca639a418c8e109c7b38bc0478e729c230c3c3f646a18c0e416c30390ab0606396c2968e2f1ca6032c064801d005e391c2a881d3205a17ac353911d1c2238f4102824f063a1a847ae4e119ca6074c717808d1c22032c0648255205e1a841848f5c9cb7394c0468221043a396c1338e3d04a21dda8ead1d5108d478e018801d105a0efc1fb8d8110c939ce2618e7310c9475606680cb005e16a410c8e759cea14c472351d3819a032c1fc85a89ce3394c0478e711cea159c44290eb10f9472e2bb8718a34b11bc26242cb8596045c1714a87a34a298a492c5f10bea17dc543892517fd46ee07c8d28a3731764313808d063a09ac1f951b599760fca8d9ca55023624e28d7c6270b8146961c58a52a16b42ec2a64e058b960b825d0d0b5174211e48d2811d235e17cc483851b9c0a146a8d7c5f1121946962f885f714e217dc8cfc491115d42d685a85f10bea467c2498bf0a33f17d447950b58bea2f9c2fa88f3216a2e842f885f7028e372469981bf060d44060df84f4a16b17d42fb90b5220212444bb811914a9457620f83be980b03945a984171809148e0758522a20317c42fb9100a25f105c348510194e217c42fa8bf102422632874c48d0922245286cc983023a251a646c5f50bee362c39a4ba18be217d42fb8ba114e243645f84ba1974212442f98c8d120e15744854c8d97421244246848b120a1cec39c8c8c9743122c2f985f517d220c4417855d17de32345d08be6991b189c64650dd887a16e2646c5c1191a13ea86cc11d1219435e2488906924b047449250b58bea17dc4578893024223ca593c04d164d18f6078863ca0fb3ea47a682f51fb941e617f9172a0ef0c1462c4383870612fc12543bb80420eea0fcc1f90af6131a21ec44f087941d62f98629084615ec6a54f3d81d216cc79e4cb99fd632e2836c4cb1e61411e028906ca0130cbc1668312896f15ec25b50058af212ca7ebcfd70a663e72801c53318993fde06f80749feb12748294fb3a1b22daa7d8cfaf1f62400c29c90089f5f3fd47d7852f1f653fd6299853120093c067808e8e9dd33ba47414f019e0205947794ee99dd2059477c4f519ea2052c09f8f489fe300f404c4e739ce612d47384fef888e1b9a150c25304e60a827f5d1a505413f9e18090269f970db421c83c89f7b00f40394f7d8c2617fc55a4f6d8332281a7b4d0d10d1518f613c863c84230744128821086f300dc01a82dd06f125fe0bf897f02553d5609c8e889e970224139825120f93cf613982a6932318fc333496d9322225c0d5896c8e3f03bc38f4f2d81f20722793c44506fa077a78bc5311e2e1abc325855e989b31341e480131e2b00643524f1386ee12ea17ec06100c60bf2771c57704d13b3e86e90749d7b03a47be80749d630a3c2d04e6388621162730c05b040938de18181fd1c33292c17545c38aba170a6ffc44708111c0626a815b21861c022b2c5851e6215926e1c55b068136a60c98d6f81f20712684c0f1086a41f20a8c5390a623faa04fc36d0872019404581850d06457c0a8911d0cbe0ff48a58153013d1b8607886e0999b017c6664cad807e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc440d2876a862302340b88f0502361daa149cd81094d091665183f2812b00c404a8d8b0ed50256018888500621d2c0418871034a032405f8161038a025404683f7105a09147a9829319461fb411f87850afa35b2149c74b0f56046477242458e9621c40d280c9017e05840e28095095e033425a81530fda328c3d5811909b63c1a04ac08f011a0a147ac4047811e02346eb4031808e033401881df008e0334018903f2156191c292856f01061fdc06480bf039202340b88735012a1f6416387a10e9e069c6bb83111dc902563cd80c9017e072404681710e6a0b8a041c047019a00c442c903f0b06077a023c2450106328c06580c9005e0864201833d008e1fb43e887e1060615a47eb40478106100c122804700de0a4c40280950ff9100e6518de285270914041804700de0d242018859012b032c0648ca3067a00bc10c80cd011e0c0c11a85f903ee131c82d829309c616a47d880951f5a12d40aa87788807032c064808319460d2419e8245005e0864023806f11021f0c1818321046a100c0fb877b047e21f2122c083048a191e1818dcc8bf315a419787ae880702342fc42458a5a020c6518047011a1fb43e782450a9e45fc20183f30f0a1a844028321110a08fc2fccebf007a037c0478fc317023f02201c08d03ee338c1108266848b011c04187cf19461fb429682df01960324047808d0b02100c1278ddf03ee0804402833d04da21ec190857d110a191c2fc82451789191e43d808f011a3b5475a91e30a323b4a2fcc0df007a3fdc329858d03d23e445c08f9288071f3c3f68dd50f090ff67bc813f1e89090e09d8f228107011c42c8403048617e46c580c9019602fc0e18345005a0324099808307fa191c09d81451e5d191e193872887fb3ccc6ac813b0e45020e047808d01060ff473e8ef51de23bcc77280df007a09f40c08439199917e620187f68ad30c9419387ac898f3dbc2998f628487362c20180c9017e070c12144038196032430d81270bc24232121c0cd0196032405f84030e6a3a9c6c084c7093e090c398808f027605142fc8f39096a2042263c06f098e052471244c781960324046872319ca1ca41a2872d064e3542201c08f011a131c32382850e76100c3fb80cb011a00bc0d18e7f01be00f45c0852d0a66086477c44c78e9e1d6c3a84403819200b418281331e810ff66bb8efb1dba04fc3914243819a03246c0849d09b505563ed823f10c1027e11f87db07ee1f5a04ac0950a6214bc7cb40959f8e14cc7cc4047808e0334065809502aa027c11482230b8a100a04fc50b03f20ff426380cb017e0b0412185c50436027a263c50b019a032c064831b211a178415d81f487fb142c1fe81f907e5100e2d2854e87fb142c06580c9067a07e4121c0cb017e0b042e282270ad21f3c739880482ab131c12186a1008e02540aa80cd019616a420183fd1ce1090e02385f3017e032c263809504862e8c1604243808e0254263815507e6090c18e44c7808e15ec04a815501960324046908503f20ad42f5831d067a100c41187fc82ab02340aa857b210a07e4116872082ab08a411680cb017e05541608573098e1c862f585dd0e42416c06580c9067a00bc10c87cf100a1fb444083211fad1c8606580c92351055673482bb07e60c7c18e8a4b110242fc44340958196032404a831f02aa1c8484685e10c3622146a388808e43032c06483448c8f3aa478042438806178430d888082ab025402385f3019a032c064850b0d961a8484685e1174607d204fc0cb01921a048464095808e023c04680830f06055442387210f9e2214402831b1abe1fb43bb83211c56393c7078e6b1cb23884121823f048a038c21c836d030a042404f83310c8e0fdc11e809502b5211e02381550f06211c2b484030ff9211e0238155019a032c2b485a90806208c2b985ba8807032c06685a9005e08642018e749047032c06685a910fe1f0c43e8585064e39ba2b4c0cd019643ac2b485730b490ff61fe840310f91dde7298e471c5d100e29984028ad3142c303855110da3d1a0aac8591046211c6af808f064a1ddc42f82cd0c0638dc431822b043e21a482d81550f4e181c149823f0f3a1e947b385050ad121a60f08d5490c70234883485f811a1f1411f8ebf1f6e095c7c3822b1f751dde3658776908f0c6c3ec482386361e0c3e887830ffe1ebc16686cb1ba21dc23e0c2250aa11e0e046831b1af60fca365c08d1af5049e71e8e68808f011c09388588d43032c06483f306791a062f090a685d702340b887c10ec635fc3ef4127824e033406586810606416c2f086070b5216fc11482ea8d03049c00e80bf010216ac06680cb019200bc350905b204e187c303849f043216a48bb91e11e5a1cd434046a19b160c141128127003a02fc04085ab0192070c3408735093e474c3be46818eba02346bb8ee91e0214cc81685610c961aba30bc2511d0d100674085191d190a4e04785df0989049e04781270bbe0a4c2628e5a8527032409380cb0bc2423418c80bf011a007430b9027045a08ac149830304ce0204867801d017e020404785df081a032c06485e1211a0c64303859f011a10047968ea102e21cd434087e10f8621a43fe8eff0ec91a0634088790f921ea48a887828d0302340b885570b123bdc3b14617811e177c20680cb005e181c10c80c90bc2423405f801d0c2e) (ReplayFast.packedGroup 6 0x12ce0758705047510ae1b48cfc874310cc84d433d9c0637b429c8d748623037c6b3428580b217cc2fa82848527105411d85670dda33d41ff428586ee457211dc4151cc50806141862a82e303ac22e816b99de01ca0aac1550a6214cc6f841559af214bc6b54127802e0f0a04fc89712fa04744a04095917a22fa041c325064e2a4a023c32f156900c63008603157500ae018808d0056020c0938047013e02543d487a70ab605c43d2874f0a1635dc0fc823f0ed902560238201013e0c2404a8127005600c40468171080608ec2ad829303fa10ac2bc82ef0bda0e843af87790ff2206c04b8154813f00ac04f8ca31b0e100c3a985250fa1027e04a8127010600ac06680cb011a1e743d38d8102e61cd43a784db1aee159c2d28ef6812b12bc0b58095008e049c0158031011a328c3f587e70ab61f543f08df50fae05d41fb82850ea502562578047024e00ac01880cb017e0234184817102d60804201809f04760b0404a855b052607f48e783ab100e1dcc6c8875682d700ac0468171024e020c0b584b2813f00ac0468171008e0804201809f0ece1d343aa903b0ea1027e065840301920c24023802b040200c4093823b0ab60a4c215833d0a1628c41c48579095e35dc1428d590bf2027c19087c4852702340b8876510fa36643bd40958af20252023c127098e328c14980311086157402387690e92100c18881a3069e0c843e444c7824e020c01887a90aba1e8a11dc08d02e21da47088d76824f00ac6c381270476020c39380311b02444c3ca423b8056328c201823b098e1d72292c02b1946100c263c0cb01920cf42b48d588477100c3aa8d7719461f443658525047e1ffa093c02b1b76049c11d84c70d96328c29289ed0ffe1fe43f887fb1b121f42292c9ed0ee1131e0158dbb024e08ec651808f0d961cc429289db0efe1de439284c70edd1496396873b0a491cb640d87d70e661cb40a981a31ea51cee046809702aa1cec3a387e70346054c74e4155811a1cf40aa81a31d591cee04b808f011a36241fb872b03463aca398c75f0ea61d8c3ac87671b121d32365c08d0aee35b2292c08f10ba1f7c3a18875098f054c0d183f71eb108ee6dd8083005612ca093cdbb010600ac25984c70ae636ec015808f19460804292823b0e461d4c3ac87670e9a08fc1fb8f77024e1d840d584030ea9049e2b981270ead08ee651808f0476276c3bf876f07ee054c6898d688477328c047808d0d961cb404b823b0fce0fdc6508d688477054c11f823b1ad11cb63eb823f104d1b2e65186cb0fae054c6838d688d97023c04680971d823a8c1fb81530fcd1496651808d0ebe206c3bc809702aa325c6b444c79b76020c01584b319460804263875f0ef205546bb44c78056020c6dd802d0966328c064808f098e1c8c3a987590ece1d341fb823f1e3a3ddc09c81331e85131e651802b011a35dc14284c7013e20e441387e70efe046c04b81531cf9027e651809f0e9512ce3ce874f0f261e9c1fb8284833b07f42e24083810600ac047819d1b0212cc1428525098e1ba43984525896604640188083033a00ac1428f571b0200ac0188dbb098e124c362885b10d60fdc40e44c78e7a1ccc1fb8746850b023c046828509b63d640b48eaa896700ac6c3875c88ff126c27d419d85be11fc015808d02e21cd401884c7033a0b8c16291630f6911fe015808305be02340b887350ae60b8c2e682c505ce0784259838908fe1ed2263c0310056131a26dc08f011a0a1477a44c785be02340b887351ead020e0188083008e3d5c3ae81190e75084608c8f56824f0eac66c8dac810700c409380830e7506763a18491106d049e01888510aba210c2458c9b101d02561d8819c808f361c015c02b10a2025409380310aba156c42180470e62205c408850b238a0e241d88525101505ae01887a90aba156c3d187911bea1e9204ac02b09b6049c0cf8031011e023439680950f521e743c9855d0ab61e8c3c887a50a161e9c0fc83f70eda05ac0df874f0d96025c39a8e9082d71e3414e8210812b032405f84c70e5a06fc0b5809509b61cd4365873102321d5a365c49b19350256093808f012a3bbc78c8f250d960d6418d8f23061e1f6c3eb83f70fcd1b2e0468e89011e3c9478c8f1f0d96094c3bf87790e970fdc4ed416b8e5a06fc015808f011a05ac3a4882b0ed2046404a8f25082e3a220b5c72d037e049c0cf80310aba1d0c3b1885d02320b8c0b582c3063a1f7a396c0310e5a1d2c2ae886708aa20823a5c02b00621d24437849320221f22396c0c9017e0724396808d0af64212396c0c9017e07140ac80c9017e0fcc0e4402b819202fc01581c9038a32ec1f98cbb02b11c862498c7a84230d4c3c6402b819202fc263802b09b602fc00e802f069232ec0df8205057646d4184831d063617b41ab82390102084439a86a189361212108cf0d1e3e3c640788210805717cc2b9802b19763a941f9402b8ae6032405f81c31b76136c093819f0062182c066802b0b8245a414a904507120eac1a985f98e5a1fe43f985258922420226dc403019202fc263cd8b03850c4601887fb0aba200a149c0310fbe15743f54127819202fc6c581c3011e13142f6831d019603241a38126812b0d5c71e4083892220c2018c0c9017e020c0188871012a219414983111b160712188c74b1b0220ec247808d02e2)) (q (ReplayFast.packedGroup 6 0x33241ba8e911d1a022c8944209848e3a0c14082091d161e943d385268ee714b43b987910f46000c3d04773800a3a3c0bd83dd1d1a010c666876381161dca002c433000a39ec73e808702f6091c7418063032239fc07781971d160a04885910303323a5406b80d50da616ac1e38d030a5a169c74c46b98d721e5474c40058f5239fc0778433048e3a0c031817b1cfa021c3d58b75048e3a0c13a8e870f5239fc21980ef000a1d8a3d5c2470eda3a0a3d4c433048e3a0c00981931c0e39f474580eb041d1d8e3b18e068f4f42748cc47a58326065c73f813f1cf51e8e1238e830f1a3a548cc8651140a339c69b87a31d151e863c882471d06018c0bd875520d5080614182008f1b091c741817b0332066c0ca8e7b1d16429473f47739e4e3a42123c17b048e39fc30b81950326381c73e8e951d16021c7448221043a3a1c74080e904ee01043b942478f1a091c0bd813f1cf63a240cb819904423a2c73e8e951d2e3a1c04387a100be10d484447a1848e04fc73d819909d63a52123c2470f051e7607680e90e5b39fc30b8e06848f3a24112821d1c0e3a043ce865921a21e94745872d1cf6064473f82471d091cb674482250e5a3a543d08ce71a1641ca3d2c7a119ce1e8e0bd81971cf6342c09647a18ca21e743c645af84f216ba3cec78301d24662293c193032e39fc2938e7a8f3703ac3b9c43519991cb60cd81950e5a39fa35cc7911c0e05ec06b80d50c2e39fc7448225045a08ac73e8e831d0e3a0404380630502073c07687730d4a1ae4296868b0b56168a3cac1911cfe3a240a58e071cfa021c0cc8e9502f6110c74b8225045a08ac7418e871d0214c48d647919d26347c0a581911cfd1e362008e068f071d34743472d8e9a1cb2293c5271cf91cb67438e071d160d2c13b80e70e5a3a0465c82511d091d361108e888b5f16bc15344d1850610bc22584451d2a3a44075874d09a2117237ec547089a077a318c0fd029d0ffe218836b07fd185e0098401844a3a22009ce9701f23a0c31880131d26072c37e8e8f07c240f46948e85004600ec740840103a6185a37ec0131d261bf474a81cb1d1a3a0c74b853306d210fc1e486db212a1d7e8168e84825f16cc11d40138f0618c47418e97005603e403380131d1e1134742827b03a61d7c06d814f032639ec7458e7d05ea4644097475f8c623a0c74b828b1d0e03c42d9873b03a609ec7468e810802013c128875f205207aa30bceed0a5a40b4353858d1d1207ac11686168c6318c43c1c1cb1d26015474b80f901020f7c0098e8e8c633a5c7418e990f061cec31847839d2e16bc3b246319d02100478b42139d0a02241438e87051e3a64030827101b20354078843722be430c3188e9509c612bc73e8d0b061e057a097c213214204ba3bdc5b121c51dbe04485471d1e019474b80dd018e030c06280bf0ef6381c07c87771cfe3a1c21985b304e609443b7907a8ef73a5c06e804100ea19643bd90d11d0e09cc12885b305451dee3bd8433086e3a3c2a38e988ef70104296877b1a323a3a3bfc1330222349a3bdc0fd1cfe031c02087610a5a078432886590cb6431c31786430ef63a0c2a38e991d2e16b42af8e01080230dc749477b83a209ec0eb435586aa1b5a361c27304a232e4361914a8da710d436947799d120874740477780ce03ec06d4773830209dc32a4771811209f48854747816202e42198431086a10dc7478e911d2a3a640478f27087a1d1c743475d816202e407e8433086210d421b8e871d1e3a4474a8e990e8e3c9a37ec06701f2072c0ca84f11d1a3cb43b88e8f06d210cc74b802b0eba113c06d8271051e3a1437e8e828ee30f844af90ab09551dbe0be8e7c8edb14cc74b476b831239f23b4c0410ec11d9e21b8e988ec303ac03a475d80263a4c0e58e8d06d23a6439885ad1d0e08a43ae4013805603e4033843300ca1d9c009836d1d221da43b084490ed614cc741828f01b605ec0ca81931d2a3a2c27390890ec91dae21983c68ecf1d9c3b4ce990e621d923b3c43307861d8601580f900ce10cc36d9103212a1bbc3b387631d0e1d841554767a2061bbc219844f1d2a139c15587659d0e1d8e1168e88855703c4155476189ce3a540ca80db04e20a3c7428e8303a614cc0eb475f84a20a8a3aec52f080233f48bc855e8707111c1c14759811240c23abc02b1d2d1d4e29887530eab0224742475384ea1a943a8c1d31d090806298874f04011cee1158e888cf314b413a874f005601bc14a8c87190a18ac2198437086a3a3c74c8e9500da1d1c73f80ff14163a2c33c8e7b03321cea3a7c00300222c623a6c08b086218aa3a3ce970a8e3a0c13a852d1d0a02240e9902d0d4a1abc32187468e9710c43a4c3d31d211d1e0ca844b09c213942d9843108be3a443a1c41322611cee0998ec5022214f2399c1331cf51cc639887d30a5e09e42d880f10866019439d83c90db6440c317863b0dde157c2b08b4108ba3174399910a8e7716c413c80f10a5e10cc0328013078e1b6c881862f0dde442c2b0845d0e670cac268905c8e6314bc21986bd22060f1a396c21d1d111c9e248849317f11c961668d448e0b1c14555832f162d1c16193832515291b2e7bd8e3502863cda2fccaa90ad30cbc58a45259196234226dc4db0a4a24ac08e89268a4b046408d89a089b7228444481211139131e20d84151d21) (ReplayFast.packedGroup 6 0x3a4436e8b4e841f080474c862b1cf6061404380031d1e01842688e870f3a085c34186dd041e11245a78e90841f00141008e991d0e02c40168027041d085e74380b104023a64013802d000a10bc107cee701b508263ce80131d0618ac73d820f000610cc74740b18f3a080474c80131d0618ac73d818500063a3c2688101006a03641488e8b1d0a0bd418786a70162057c21c84af04963a42100c52700063a3c22080131d0614e43158e7b030a021c03084d116fe1a0c84a86dd12d23c3a009c033002608043ce8e87050e0862100c013040218ac73d8185010e000c74784d104123a6474482251d2e381c2978b828413004c0198bbc8403000c747803308822ef474c40b18c5639ec043818502021344320401380063a3c21985270a5a18ac73d8185010e000c74784d11d1208945c18e06800718ac73d806109a2000c100801301623a0c2a38e991d2e39f404381850a4e2dfc86882091d161d3474383270b5d08263158e7b00c2004c6428c87040202c47418e7d030a1344043852722be430c10b8101006a007c013802d000a0d1c184912b0a9211c40af86b917ba138c2d140b18162381c100852d000618ac73d8209015e04a4742902d218e19448cc420989a2080429680130a4e1d6474240b186ce0804009862b1cf6185c73f817f0a4e14b4744822d04563a1c74087551c71004e0588e07000618ac73d820900263a2c17a836788023a0a009c0b11c0e10bc013802d000a004c06d82910ecd004e03f8013086a3a52104c0b11c0e185c73f82010a5a18ac73d867b02823d54749822d044a08ac21b8e871d063a041048e98816310bc001862b1cf6009c0168033000a02c409f84371cfe3a644128e8305ea3a2c148875d01b502c61b380b123310d9e08080b90c561ac473d4201806a077c3158e7b09a2040401a803301b210bc2258445089a086474a8e911d323a0c0c6808b0a4e34141eb8e7b0cf6080470340038c5639ec2688101000610bc22584451d2a3a440c6808b0a4e1902001c035000640fa124c6170026050473f40038c561bf481c86570492381c1b38e8300063a1c2638d1f07ba2d2474644c78f3a4662001c003086e15121b3c2491c0e1bf481c86570d0a425426887570e9e3a1c058800284931bf434386430c2e0f7c1f08e7f1d1a3a4c2768367098e3a1c00182490ecd1d3e268874f00e91d5e5a3874f800e082a37ec62b1cf61bf4396c1851cf91bf63968e8b0c5639ec2688101006a009c016812b0cf6077c703852d1a3e04fc61b8e7f1d1a3a5c67880430a4e1d1c37e472d8c5639ec2688101006a009c0c5812b03be14b433d8e071a3e04fc61b8e7f1d1a3a5c3a380430a4e000c37ec3711d0e3a0c2d98547199a16fc3e343718e9e0dc233dc61707c21cb473f40038c5639ec03084d1006a000c14382891d063a2c742818b01121bf4293910a800718ac73d84d10202009c016800501b61ddc06e80fd1c0e39fc09f817f025619ec81c80030cae01ca3a4c74d1d0515162a28e988dfb36143848ed88d73112c2228e95096a3a42353c68d1b0a074c17a820a8403080474b46a59e2a0f22315c005140d15262a085490bdd151601a86fc89a313442a28e9904f21e0a2d1ce951a2a3a422a2c4d104e200cc10c8545089a3a3c2248e9106da113c74a80bb020214b41e486d52186168c1848d151cf9168e13880051d0a09f41a38e8a8a8b13441388027005a001406d8e8504e63a1c2a2876f0ef1151615e85a28a7f14fc2a244d18ee63a0a0e6c1830da500be298828303ae1abc32184d0805300cc00287330a5a00a410a8e82805300a43aa8283086e149c0e686a4805300bc014818d02fe062c74a8e7f1d16112c67844c78dba3a342288b911d1d114627685271d2e16cc3a1845e86cf149c74884c70862115a124c44d000a0a2c3ab8776848f09d430b8e7f01da11340bf806307c2082429683d51992257c1b383751d223a547468d391a461b248458e96841309d407681cf03ae1a9c84a85e504123a5421a8edb01161d22104c44d07a621cc81f8e911d1a0d9c67d8e968367039c0cbc14b00e504b613f824880271f941be83751d1a109c26388e4800b149c00984351d2a00143c68e06800b004c2188e91000a3a3c0968e9307c20f4a096c2471d06004c21a8e9503363a2c0cc8e7b05ea065473f8d0b0a4e13b40a0876312fd004e29382471d0605ec10480131cfe18ac703875503663a2c0cb819b1cf6342c74a84eb08a21ae47498d05025a0a0c343864520ce125a35cc62b1c0e001474783e101ae030c3ca44518eaa149c0028e8f048e3a0c0bd80c302823d5474983e11a5208b47408e391d0d06ce29382090c56381c3aa80131cfe001474782471d06018c0bd80d701860a04198861d08a239ec0cc8e9509d61d8c0d986b90f430f843cad03f0f23008c040476386961d9235cc6b91d2511461238e830a4e1d540bd828108a11cb60a08e928c571d540098e7f0a4e08241238e8302f61e343158e95050209d42758e8b0f4a466432b861d069a06ca009c5270412091c741817b0026064c7038e7d1bba3a2a293c0eb01de1cb2104c52d000a3a3c1048e070c2e39fc29383df07c23a3474984ed0ec600147478f27048e3a0c031817b098e115c37586550ee709ec7424527800a3a3c06b83d8841314b40028e8f02f6035c104877307aa))) (q (q (ReplayFast.packedGroup 6 0x2982104c20912f2046452b42098236047449d41d783ae12442498be6840343a45f541df811e111c695401380263b1c75b82511d85075e609848f17e104a6094890c83a710140e98edf0292387a0e9c143027a385a094c129178e23da094c48d11e5049613d875881733d4436540958cd2048a03cc19b09c100ee21a818f0ca900b61488d2e805303b410b4027812a0c9c19788d28027004c7dc82551f19004e12b82531f1100460778b06800f2eac5d88bad1771001602c8b248007000c741874d0022001400340038ee6000a002c003005203f474382731d09000e01480c100061d1c0088005000f03fc0144005800602e43158e7b005203740088e0701fa10dc73f8e99086a001409f8e951d063a241aa85531d1500162198e8f0022381c21a84371d2a3a642a381de8007000c3158e7b005200447038005027e3a2473f83571435001601480790ca2324400180071d061d540138e8701ba03140088e07000a3a143bc81d10d85001e016803b0ca2001c35790950dba1d540088e07005218ac73d820f1d1a347c06e8edb1d2a21cc747871b0ec1001e014862b1cf60044703802d027e39fc01d8651041e3a3400386eb01fa3a1c68f80dd03ae082c296812900263a5c74787530b66091c1ee8eed1d31001e0088e07000e1d8201dc0111c0e00b401480dd00be431c3aa865502520494742402d8eaa00b401d40798052037400891991c0d00ee01d8e870c5639ec0088bcd1c0d00ee3aa80278c5639ec01480fd1cfe05fc06e80111c0e017c03c40038c5639ec01480dd0022381c745818b00063a1c07e8e7f027e009c3c18003805203740088e0700be18ac73d8e8b03161d548858d850caa19440018e8305ea1d5a001c62b1cf63a2c0c580111c0e017c01480dd0eaa195432882011d1a074c01d80411d02077401480c5018202fc0088e07000608642968039164a0dd474882f31d1d074e3158e7b1d16062c0088e0700be00a406e87550caa19440e942018022083c70341d38022381c01480dd00e9004e01480dd002502c62468b5c805300a4016c62b0e5a39ea014ce8501620824747802904023a0c13a80111c0e1e7402f80050112074c3ac8d41221614b435b8a05041e3a341ba802d19923bb41ea8e911d3203642b3863d049a0d24192870f1d1500b60088e07005228141078e8d04123a3c1ee802c841f010c3b040b18022381c05c82091d1e00a41008e8308623a440588f268253000c00281290e65082601482011d0609d40088e070f3a10cc3b686a2840308041468e8b000600140998e7b0316084a100c06b00520a540028e970056036c10082091d1e1cc410742018022381c74b80290f3a000c00282871d1e151c22584451d323a54748821502660a0c10042878a5a10bc0088e07005216cc00287311d32113c2248e951d22334436d910321a21bbc155868f09ca39fc0e483491e7a3a12141c18d1cf5092602184b280533a1c74b8749005200ac00285310a663a64747802f85161bd2014c0111c0e00a4035806d0a4e3a0c7478e89044e3a040e7804100ea194485e90c703ae02ec1e3402984923a6401580111c0e00140148e83050600bc06d852705123a2c3158e7b03160bd421b837080530a1c1248e990056001485d80291d1e086c7408527061100a6217800308960f441e78e95061e00ec0149034861f004470385ad0a4e1d8432c865b0c5e190c2b0845d0c16139427384ab1d250a1e1438748861300447038041085e2dba143c2491d3200447038283005e3a14293902d218e19441438e8f08821a8a143c0111c0e466403a80430c563a3468f837507ba0f52017c2830022381c21785270d463a3c2d68751005d092601580111c0e001414580db0a4e11342248e8f1d22334436d909517020104740821b0ebe3a0a123c37506fa3a3411d8e90842f09e488540118eca0d9c001800500221cca059c275086614cc15586ef220636144b7401184ea1e7474b86171cfe05fc0088e8f0866400a008c2170c2e39fc0bf8e970f3a004474983e10e963a243a9822b1d32091c74040118022185c73f817f04ea018c74b85b30f3a00ac03386d31d2a092403f80b3086e10c474c8e91141611447458f690de502ce13a80632041004613a8e97011602cc0088e9106fa111415586ef1b0a1c240eb42178eaa185c73f817f0e76185c73f84ed1d2613ac74a84e50f3a3a5c74081cf042e3a3c439844b07c240fc252824b86fe121a10bc4330a663c6a107ce9908923a442278e9506da022c0328527085e3a14139876b2171082674385b30f3a11342228e991d2208640ee8e810dbe3a12100c05f011609e4217877b199a348c01d83752069077e3a6844b1d0e077c1ba8e8d00860df474884b30b663a5a016c79d00060014502802d233102c63ce86791d2d00b60998d1e804f154c7414003800639f2009c76d1899000e0018e8f0c5639ec03084d1010e06140098e8304023a1c107879d0a5a009c74a843f0d061b74352402780063a3c21982091d1600b41008e870162009c002879d042e036c3158e7b030a021c03084d10202457c86183470612057c2578512841308041048e868403080474c862b1cf6021c0018e8f09a2009c01680050516149c10b80db0eee03f47038e7f027e10cc3a2421784023a643158e7b030a021c0018e8f00c2134421784490d06) (ReplayFast.packedGroup 6 0x25f452e89e5100623ea411c55918e2124444b88b722ca229a410d1a10aea460421447db8a0a0b1c2fe91930b9e122c3ed481d98de465240dc5811d5d20665ea8c44902f244c24688f8902b302c8e08636836b06d40b944db94b6079c26d44d7805613cc3a684fb09ae070406d82b122f9172606185c89023166c2a5480f875a1222406cb7720da2dc2405c375237d2026539834e900b00ac2ba853989e614e427d4803834605ba3cac79509f51ffe2458ffe8ffb0fbc63547fb889e0a2c06d47f99e4e0f9a3fbcc110926242a3fac72111691fc614e9146891f070424747b18f5e1ec23f3c2d305fe338a3bcc1a31bd50ed619783b48d470be45cf4313a0f227b417dc19320d2071217cc2fb156a0be459087eb0e222e4a17dc6a312e50be655a8f7d16421de45c58491059a0cbc2ff82fb05f236c418944f5869e067c27a47798ef22e32251c4a320b91a8e351877b972a3df2351c6a30d8b06fc3628c7a8d472ad43bd87e70fe20cfc5cb901109161fcc1838db50d461f623f9cd8b05dd1fc63f88ab489eb371c27a47f18d6240423f5c32f20b2132484b47c586821f145cb42ef85de12123f3cd9f153e367c1978b0e8fcb15dc79047e1948645444eb47df8d4605623edc461090905be286816e8fb328fc8a889d28faf0e248ee47d581d62e023e8c7d1082e105476547d19fc2106c76647cf84e63e523e4c78d042a476a3e3c235046203ec04047b585721ed23e2c55d1739075e07b80aa80cf019c0eb446f80ce11ba177c06705dd14e603385388f87019c68841df80ce077a3dbc067212112ce03384b2800b019c002402d80ce00b23dac0671a351ec60338a3a887b019c21e47af80ce28823d6c06722411eae0338bd88f53019c5aa47a780ce44aa3d2c0671bdd1e8e0338d2c8f3b019c678479780ce311a3cac06718cd1e3e0338a0a8563019c15840db80ce036a01cc06700711e36033900e8c1f18f4307456d847e15b23bdcb9d172e2e7c2ae877a8f070bfc6ed40a38afa028c136477b9b2a2ad23bcc49111d11dde1c58dfa8e73019c4fb40d1873e120a033c0670e721ddc39c806719ca1ce4068880c8eef0c0470c80670e720c14406873903c23e2c06880670e7237344228b091c6e213441488408ee7129c1f5460986d218223b7ca0d05d91cbe7fa849d209d034e08480d2878710cc1e1457b8dde0c868818b5281a712bc0ad406d8bda121a033cf8b00ce0c84069881906061e3c03688090f622bf439740d380ce15ec06983030e730c8442a457b86423e2c2508854864331947c542138642449c7fd40cf8146084a060c57b0e31019e033873880d7122c80840698f2e3d22033c06b10aa019c3db9011092220ba033c80d019e030403480670ede072424d81d28edf01ac42a806900ce319405c476d890e1dae2f682ec81a31284069406d893a034a035c7f501a2033c060806b00d2019c1a2806d0c3e20fc3db8739039206ac29a83fd05ea3cda036c0d1019e0d143fa806d00d61ec4193876b20b6181c7eb88148ed701ac034907c8ecf0e9c8e247658bbe127c62f4567a0023ff42b38fc48ec7105c339475f8b5a16cc7ea420d9686083486f475da3d2299a3acc09700051d5e1ba83df018e40fa3aac23f04b91d4e25f844721c10d0e0648ca3068511c6218841708ae250c04e41d7a01e121a094c1d7025111be31085ef08e211bc01c4751961a2e141908b4c8e9f10dc2d8845c858303f41ac82c08e9b13ec0ca84f28487090c72f474b8892102a097c0f1025d1ace04386b28e934674635474783ce35523a2c055077d1cee56788c509222baa399ca09141e155c501472d811209cc88544298b8210a407b872c85df17b4235846d21f60bba398cb95173d1cb6214908708491c7606380d703851c6e22486e68d3f126c24445298a521a7c0f5471182a644f2387c2b519790dc61b483708413082447a812111611c2638490d90236046453147099202226c09088ba8dfb0c9c1928a108deb0b1c6df46e19f9216c47ef427d850209f47ca43138e3a0c4c37d90a120591b7e08890c8812705f40494407835637e2202c17d08090e8607783a08543101c8d240e381c60a8236ec4370dc11b6e24d8a5e802b061c00a43ff882a0ffa369c57d211d1b4606f8fbc8d9700f47fb46c3827a32c235cc16316891ade00f86d08d6315145cf424b86ea092a070c0f51869024e07080928d5f094c7f846a78ae6166c1e7914c8d4b15645d746a38aee2c6a343c63d02b11a1675085df0c3119ee15c81bb06c919e615f8cbc8c830fb438883ea8c7b15f4752462b8be63f6230bc49d19c90ec61d890448b4715ec159912c8aa7149c18c45498a9231442c78c528a9316142c48c4e87fb0ff472f425f812e097a2a2c8e709222e2a29cd0dd0b8114d67ba8f3f027e390a293c28d043113462198458898f01241c88991013512ce1588360891f0ae41b2445182fe06ba202c145195910061d3900487030e0481f43d5818a2a5a04fc09f07aa046c09088b687ab23ec08c8a5c87a303d40554371810e074429a8a2c86cf146403b8fe907290d560a3871f21321c4a187d03306310c2652582ec85e70b5c09a42b78bee416c17485ee850f1aac55242838aee0ada13dcbf30961093628589d4848f068c1a7421781ee08da109c57d04dd082e105811b023a2512105c9810232)) (q (ReplayFast.packedGroup 6 0x136a0f1caa90e4222fa0e7c1e3052a0af40e785ff0c26122c0bc80ab04b6088410490590c6a13242c0854f226231ac5f08b6284b70cfc0e3820920b23b247bc84e902ca44f458a4209804e406c2b441e383c617fc058861283c72aa48998aa2839f2aac4d68a89155a140411f857104b60fbc04b86e91541070608b89ed20f2064c8cb811fa2e20d1a08bc113022e37d482283890b8a078429685ab0a2a157c385870d19ea070453681cf023e078c49a90111bd62144193848b033e128c49e41e38056249c5369045073a0ebc35386790f62374c499411f8226045c6fa9045071217140f0852d0b5614542af870b0e1a33d40e08a6d039e15cc08f85c1052a0be48a9899c839f285449887890f0e266c2fd914304be097407883f707ea1a241398f31007618d20e0c1170b8a07840e08cab12a1070608981170b8a07846fa87ef0ae632ac0f085c1052a42b44d8825f1585047e6c181178226082408b811f143217fc309848b09a617fc30981c1133a21444d241c194da070451b8dd31e6a28ac264919d18d61d720e0c5ff0c26214451a411f822e044c104811f1431057e8e48612823f17fc30981c12391045e08b8989022e047c8a8892c823f254408bc15f04120edc23282c50a5a16ac08983530abe18bc80882e30916046408b811f05c2329c26983ed039e078c5248327139d134e653847f103e1d3435081d520c6177c2f4881087db0b142ff82fd07d9119608982090382057c16285ff076e14b42d583530abe184c31782e30916046408b811f05fa0b8465383ed03c622921f6c8f11232244c3a089110996162c232901686a70b142ff82e10a2e05b63e485ce82bf0fb410483b70a5a16ac08985cb0abe2b244db8b010f7e1ef4555870d0c9617ec165809721861a941a98df9069e05b414b829b0656057c26986828d4b067c0d3847f15e9172e4d9820903ce3ffc170848b0b96453c28f43ed84120edc1f68ae283830aec015849b08fe1d348cb85bf03821dea1f6c9b30576079c1f685fb1aaa0b8454c82c30f520c621f6c1e705760b9c7ff81190916329c460917521260fdc463420984120fb44d08a6d142e374c51487c5146631ec193848b10121a923e2ca170bfe0aec18d87a9863e136e8ba863487db08241f6894f12f6454449543ed841245ec10483ed19560b9c08c88c287db079c1f689b08413136c10483b7127e24dc40e8491111517f62468a668413136c50c820922c24042104c209076e136c2fe849114da427c45645fd89b642a2104c4db143231ec246849114d2122c53683b7022614641048a67091622ac26bc3271011082641288ad113a22cc8a1809709ae0fdc104800289b7136c1db85fd19560edc26d83ed0bfb25344aa8957148224a226dd0c509b50b9609082e52181136e090916315c50ede08983b70aea0e94374842d21be0f9c64e8bdc876f45b41db84db0bfe184c24588050bfa1a96519885114b117f61db84db19560edc26d83ed858a0fb226dcc7b0bf6122c4028ad32032230a1dbc3b7071217f423d848b091a20144c343ed89b60b8a1dbc3b70226462486f806b07d917f61db85ff218a4444309848b091a201445943b78bfa0edc498895512ae452449445fd8bfa26dc4cd89290a3244fa2fec3b71262079c4aa43b7822617f41c483b721be17ec309848b07d917f689f8a6d143a140421443b78712462217cca4d0b820a5412f4179874a1ba46698830822705e42ad8113173905e61db8b9882270edc089817903fa3e142f482f90bfa46c4305882a85f32aec47590110922122c2428b8e82f30edc089860b05f21a945cc81791a8d15162b981fd180113d630985ff15c9044e27a8113076e1ea441b8b990ab618145da4113947e1f1408984f50a8a17d42b98ea5076e1f8455e8abb0fb62a2a2a2c4f5076e1a942a285590fb11a961db86a517511f163e284f5156a1f8616d85e9195607847c247c58f8a156427a8ba90fb32ae4302c2c50c0a1f2623082da8f8b0edc55d8975058a0b8c08c88ea822715dc305811305f23a9415a91ae8a8b2aec3f08ba689eb151427a47a99576156c55f44f5a0220edc8c98aba876f0edc25b84f48ef7166c06d44f590860edc30587c50aee447c17c43b7908613d43e283b703fa00ac3d491ce876f2ad41db81e10fb10ede42184f50f8a142c8e783b707461f2416d44f589ea17140fe84f5108647642e281e10ae617d4752877b195629b44cf8dd3144d1dee30581130ef51f666558a3e8ef726bc4a58ab104be0a5465e44f58ef63df4245860d0fb22ad427a8b508fb31f64305917105f11f665cb87d91569214679a832709d20d3a3e4c02b0bbe1f2227ac32709e92136555895520aa2bd2157c2af068d21167ff81e1108a473a423c48102422862422c38908f5210e2a28c7a90830a2c11b483f8756126c4174837948e156c521427b83fa09ea417c02b105e20dc241483b83c220ba41bc46b08da20da41cc11d1b1d20de0ff81f1007120c65ee83e4905f12c42f48482905b17ec8b4844f191120ae3588612816302c45b1481b92da068c0d38914885346842ba881b08511c76015847f09361d3438e87c308fe16fc1ea85a89053435c5f4482794b6000c413882903ca25ec4f18097177d20a64d3893e904f22544788097114920966f4904707d9208e5f584911211200e2ac809f1046) (q (ReplayFast.packedGroup 6 0x157413080ab041226243bc8b648157057c2ae806b022605b40558261005608041088b3513121c4460142099232293c470416d80d64044104815e80d705b4035811282db05b4232406b875601ac417416d822605b404f820b02be17fc41f8613091612dc30589df20a218e4539906e8417044c41f815f0ab6208c808416d822600ac10590f682bf02ac0b680ab15d2093408980ab04f6057c1308ebb1846306453785010f92420a13dc113107e0932130c49b0fe5082e2f582d505ae1e9451841e384c233ca0afc1e3013e02ac089820b1d7609ec055815f0c2509ee05581e30226027c10581cf2021082e1d5827a83c702ac4c580ab15d202ac0f1820b0ef22daa105c0ab1215078e055898b01562ba4055802b0226027c12681e30402082a108c49b194d082e59b87110fd6301a100c49b05fe17dc75287e707b615fc0f781fb0f1a41820f1c0ab02db1fdc1a3415f95b61244467409f8226057c0b6809f107e2f6c2448a5482db027c26d8509013f078c0b6855d0ab6027c0af81130156182c41f869f2146265457f8389074a1d6c16d8bd708c211a46188819230e12f20f1c16d0aba027c0af81130936203c305802b107e1a7c57182db19560be43c681e107be085411a8233060e0d6c27d416d8156057c089809f1d7620fc0b684d6813f078c100855b04162b5c04f875a8417156c0f288cd218a225a100c0ab04022b6c47f820b0eb508060558ebb03c608443098491123a0804490421181563aec88888ce84030b1423b861283c708440f189770922224a0f1c211040212dc0898df503fe02b40f182e50eb60934108848b02be226420e84f285cb230c56189b102321d620f1c1210922000c3ad81e28423080425b81131bea07fc0568211202221144a7421184220b9480881e300050b9610881210729093605581cf068d07fe0ff824c84030fb42ae8a5b04020fb4104c55d1051080663880ab202208220e7cbef0922242a0afc1cf17b6057a0e7c1cf073a156c08982e5040210b41d584a285cb080408981cf0756142c25881e10ffe20ba100c39d0aba262463d839d0aba118c1fa8af4839f08040e790a884031194100817982f21234567420192a208041ce855b09a60b9456944d384224334461442d875637d42bc904d085a3c9c1f386d321bd0e760558a6f073a134a284c0ab14dd128e2518af70a0f115456544db8aba29a21a9c48b06a5135e0558ae889a702ac26980ab0422404446744d3a0222562259c4b30bfa2962259c48d14a90e5680888c28037006c31f839489474044162848b10760b82244d19f0c251196305812920210b96172848d15c10b9642382e5071207848e78ae487db02ac5748a6f0eb6082c4c590c511fd05b60b6884b131505b61628921123614040b643af8aba0eba1cec0ab0fed0806055820107da1574808839c87db02ac1008346876f307c2ac8c18875f118c605439d95ea2b5450e90cd12a90d1e05589f285f300ac2ef85090f190bbe1628a9a82873d140a18e5e84132b6c2ae8ad48403404c2ae834681571f9405540b199060c62055c0b1015615cc1ce81130156082455983ab209105e6464849115a502ae05582010162044c63d848b02f20ebc17c4201815602c410086c518f6122c27984c905de0edc2ac8828876f3cd41db42ef91960fb4248855915a90806058820118f502ae05882ef015615cc1cec82d0b7102ae177811301620e7438e8c7b091602c4177839d015611942ac8b6510121c1419382d3170e2c02232c48b07da135c1db43ed95ae124446540ab873a02c417781130e3a0e740588821075e02ac413855918f6200c1dbcb5f0922238a1cec2ef18f6122c15d85bf0b02141c27942ef8226082463d848b05de0d4e1d5882e85df31ec058820905de0edc1a98559073a45148c7858f07de13248868c6b10190d4e1a988e309262de21a9c32710360d3a177c0b118f6044c1db82ef04120d4c2ac83ed131e29e41fac84b12250fb624987f50c0a24621a9c3b7182a0bbc1f6849306a629ea1f6c353116d0ede465849315ee156457a43af9dce45aa100c2010ab20d1a1cec39d181e2df21cec84d187621445be43478e4e205a177c9ed05fe41e40c9825d00fe071212ec2bb04b708e411b85a1051a0d72058c1130162097401582ef0936096a177c25d005631ec24582ef0226097463d80b10fde0d1c0ac848b0c1a47241ce8d55194e12142308a3d0a2e1c1440a439d966a2a3c8a889c2868f044c12e8c7b091605e405881590056067417cc4891a9605da15ec76d05da09ce1d6839b0f55070617881fb038109760588209022600ac63d848b04b7465c3ca859b079e469a104cc7b039f182c09441c18f560bb20ddc2bb22e60d940c99197068d067606280c3018e06ec1a384b2822f0e641e683e68163045c0ce8113016207043058c7b0916096c089860b039e18e2058c209016209744a98721111908260e080b1129225ac80d888e816302c410481130c1631ec245825b90120c9c0e7873a841302c40e081130c16073c31c8c7a839f126c26940b1822e073c16980b104ba33e412d41e3913e2302058c1c1039e078c2ff8613091602c408b802b22de07bc0fd87ac839f073c104825da2a60a548ba910c8413073c0e08c7b0412096e1a7905503462322104c0270926020a0e7c1c10226073c0f185ff0412) (ReplayFast.packedGroup 6 0x324068c9b90c6903262c086e081731c1451280b90c720c9c39d40b98b863eca056c1431fb5009e1848f3b0192029403680b9004e0cfc05640b985e207dc052833f03fa071c03680c9022602e40948229043e2be40348aa4819301b425340ad82523f6a036c07b00da126c3b7406d814a071c17881fd00f601b4056821f05da0784169833f07ea0e24139802b0a420b52056c06d00f6029417682d3015a09cc1fa406d85da01ec05282d300da09cc1f180ad867e3604064407b815a03440f784fb036a03441cf80a514361e0417680d1073e02b424e80fb00f632f4351407b81a20e7c0528a1b017e01ec3d580ad093a122c178824b1f6a087c34080071fba185451240d19e7603420e9c9bb155e0a7458640d183e20bb42f0841105da07c406880a5067e0bcc0e980270d623f6a0f8c0d1036b0bc417685ed0bce17842f582b70951067651285491fbd0346068876e823f02ac48640d1815a029419f849d05da0b5c09a80ab144a090c48640ad814a071c05680bf194607c41cf80d08193357c06680c9038e137c08f83fd163e35cc6a687dc823f1ca439f872b076a1cf2068cd5f011a3d3c0138d510e4502b66ed8f3b015a034405280ab204e164c19f8a251fb5034625280ad9e7602940e3833f033a409c17882ed03f617b416182d70f5603440da80ad026a1cc408f41bb91b2234416681b4833b067417641b58156009c45488d91a8a248a0cec5e120b612aa08fcf4f0452087c57c8069222e26b2089c6b7026904364dc8ce11849029617f80a522e631dc0c982bb0b7e0a4408f40a585fe067424781130bee1e646ed82f105da3cec20181fb0bce17843d5810d20b6029412289f107320a8421383ef06fa0f942458c7b0a9206d40dd42458bd617841e6854b0d020abc10d835c8403162431a41b5a12631242b5410d98fe446c0df810d033613da0cec2ff18b607dc79d8245036a0aec63b9173033a0c4a0dac11305fe0bb42f0905b18b607dc12281fb0f5617ac2f385ed1e7617dc1568353068e0ae438a8201057a129c09481b505f60df41d6840d083a0eac033900a85f7477c0bb862907320e1a100c2ad05fe3cec0898c5b03ee0bb412281fb0f560ae41a382010bc2416c2f682fb06be0df420683af045222e42168f4f00ce2a146138f65123d0d7e17f8f3b075e0bfc0898c5b05da07dc12285e120b608a43b9827307cd0ae61a985eb0bc20f340fa42ad85fe080408982ed0bc2416c62d81f7048a07ec3d581fd06be0af425383e907360f2c20041b5855a0ae40da80da88030d7411486408737129c1ae821b07350fa61e68681043e0faa1afc2ff02260bb462d81f7048a07ec3d5846308020d7a1cdc22907d2074c1cd812900d214947f9435f86ba0d7c11490410c8110062f585e1079a1a040fa821b0801118e17f8c5b03ee044c17685e120b609142f684a704e6121a216c34904520d6426c842d150a3b5c73c8f81137a3dca0cec19d06a600b42df438788420e1a216ce651efe04fc7a6441d941e314c5a68dd316190e8e047808d0fa2201a121c2431e8906ee0dd8b0a8603188455b41efa3760bc2089c2ff02260e7c15c80f906c90796858835c8227044c17841bb932e2d2c3888c3882270c043c181e5048a41e415d811321f208dc15d907903de17dc29381bb05a6149c29f85be83cb1e0c180841d00b60bb412285e70f5607946b483a30afd10763b68300880341041b243f58ed6120a1cac3950a6214cc7f643959f4214bc7d5430198b60e54180822b07db46ec63b430186023f9c0fe91710d450c061ca84a90602373412e4395872a182c35884a900ce0bfc7f940d5818a03540e242af85220aba1edc03f007a000a1d9c2370a4e0d721d7c36505f60d721cfcd2905e107961cf81e4875b1d7c80685b11fa50eae61f8c10873b17ac1c34395973e0c045ce8dcd0b3e2ecc7fc83011b9a38dc5cb855717310d9e4868c13034a26321a9c0d91a690d1e0cd866d00f10d0e7f68fab0a663fe2136c08d04d907960f282ec868308fc2c78bc485f309dc68441e58bda0792175c6230fbd0b96078874e85b7037c357420981de082215ecd8b05790b0614482c0806b00d4560429388620a4a16acd5f05d509ee02f896084c301041b3424d83121c02008c183002108464118c20841703d483a420988662732100c13505ae0bb20ffc5751b7614e2035c06b1b590176050805c83e3032c1a141e587661eaa0bcc48b09f604a20b6c7c107cd057e0338d9482270bfc2f6846d08d61ce2055c0670681027e30885ff1a62124c462406b875a1e3435040678226057c2ad809f00d6019c41f80ab02da2b5c50f81e5119905b60b68113013e019c055806b107e07c20b6c067022601ac04f883f02d902ae03580670226057c04f855b107e02ac56b88cd092213d2055c11300d6027c033883f015605b6305873a80cf057c2ad806b00ce05b40bc8ad715ee287c41c88cc82f301ac033816d013e05e40f8c61317b62114567416d80d6044c0af855b013e05b457b81fd0802141a0b6c06700d6027c0bc80ab8a1628c41c4847b159d019e0af855b015613d404f81130756473c01581ff03e2019a055c09f06a6044a04fc15f0aba2b8c035c5ff0c26057c03583af022605b4035849b0bfe057c2ae80ab013e305c86a8ce109920c9c8808b648157057c089816d00d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec3e78f9a85fb104c20d874b06ee3e7a0f1c183086a037406382ef0dde1c0c22b8413082e106c7d18f9f03c61b9a177ca0505dd0bc62d98fa8832f03dc0798236831b390c3b48f8280033e9c21a8001031a3e8c1be82f11d7203cc07b8e431f3609e40cb8fab0dde1d2c502841f05f90bc67d38435060619843338a050c86065c7cd80fd01f60bc2181cfa7000206347d1837d0606390c07d80f91f363dd413c8fab0e96104c1764303816e10d406e83031f3603f47ba8f11028a05a440086d08607065c3778a050d95063621a818d0dda197c3e78f9b01ee03f475c8f75082e0bb217ec20f1f3d063606e8457082e3ae407b81971f3500067d3843500023ae407980f71f36065c721805f086a037437586b31ec100067d3843501ba02140008f3f00c2063432a86830dd6192422b8413082e3e8c5ef81e3895e1352000cfa7086a037406380c5017e00047ba80f90c62390c7cd803d00ea196c321819785563ea2008ce43007a10d48974001810a3e9c21a81970022017c0008e4301f63e6c17e8fa303c60bfe1298f9485fb017c721807f07a5065e06e80c70ca21bac22b841b082e3e7c7d18c3707a63e941ef8e43007a065a17dc0611e7d0bce0be8f6085e3390c7ba82ef85ae1b42176c8491e210ba67ba8e4305af051478842d599ba336c3144201864e0802169cd5503c20d3414a8ee2819f451c14a8869019d0b460558708859b23244608455119d0af60b38045020a021c032844104f20cc48af823d0cbe056c04d84af0826102215bc1bb09e50ac60138a68813f182c04f83068113022454642078d5a05d20d4c5ad08b1011e586809f160500c615881a916a200c45cb8d83040e2e645ce8589056e011c4e982bd17360564282856d16410af60d48b51018306fc0b94047857a081c5cc8b9d0b1200c45cb80c10c46167c590804711ad0af65ce8b9f040e370c5cc42b792e62ad442588e6835300c45cb820717320adc2c0858923562e72018c03103510ae681e80210aa627ea018c2b916a22e6c0558b9f20ee0c7c1038b990b1e00c431a42b99736081c5cc858f0062442455a42b1804e28fa103c2b1040e16048558b51056f443455a4207840e0ac60558b9e840f2e6c8558b51040e2e745278ab4840f081c5cb8027147e43940d4c9d303ce06a2103d0ab16a2181c0138a3f0a16153455a820722a906a66558ab4803b00740d442af87b601ca156c027060d07e631585e303f10a8619f800e853b10c420a869a852f03c483d8cc1049e104c823412799ce42f421f812720e5034677580d121b6169a102c3d907ae031c3c840338066007c10242939f4210fc7d3406980d222120ebd0df03ae455c11c4291a0be2662147c1e718c5054e0a98314850f29fc243427395023b8453141fd83ce07f2135c08d04d509163fc8424813f019c04f41fd9d3e14720e0c5db1675027e30a81c10916414404f41c180ce009c12281fd04e636540e08ace84e736544a7888d09221852125c2c705dd091e1dd8e6080ef194c03b42458c2a1f5c28d424388c228f2109c027143107f65ed861083f71d9430c41cd81de07320fbc36b052507be15887af06b9078e072847083a717cc65a40b5856602d20e0c12121e9025e04b89e880af015c0f141bb94fa19020d4c0bf010106864f48bc1012e260a0a1c519183504966138c1b0aae3082056c4ff0a7502962ae83b6804f02b42a280a5004e328c092830301562892092c0ad0fca009c1818ca301560704052833f015a06ec0a1816103de15d40928acd0f962a743e68b0513762c2c1a781a1035208fc1a68bc51a8a315414b859105a20fdc85b8316824b02b40138303015606ec0e085ab03ee306c1a781a103520b34301834d0c6a18dc13c844311da0bf48048089024a074c83d41f7804e328c18181f181562ce20f7cd69061a08b42e041438376070401383030156050c123895a828706ec0e080270606328c05580a50286091c4cb8725125d06ee01383030156328c05281ba8107020c2fc41d389fe180c31a88ed042614c428e41cf889e13ca0e0c0a5004e0c0c06441b58ab60eda0cec0ab183502b60528027060602ac0568027033a0ba418e419da2de02940138303015602b651280ac8287258c46c82471639044e0e78c26804f3cec05285f7022602ac19f82f1004e2a0c2ed905b144a0c341148af0804f0bc40fb802703f6477a089cf3b0612044c2cf80a501560cfc0ce41139e760bb432380a50226070406680cb015616940a141138c8e029408983cd049606d2089c2f103fa376c0118647004e45fc340828f21fa044c351839923bd06d635884a9067e01ec7ed40d981b244620a1c02b011e0cfc4428a250acd044e2f6839c821b01043ea40d1818a031c2d340c981562db205cc023006e023c2378c9e80f70a1c19786ab162101b687f84e080d31e1411f87ec804f3cec03d80270c3e376c0138069014a02ac51289b90c6e034426485810b7e13dc14a819f06a22db2034c06d05e207f4034890d18f6073c8598828815b02ac0868c2680d30bc40fe8113014a01b40f080b9067e03240568229043e01a431c8f4502820d3a034c33f00d23f4463d81d2819301ec03680a505e207840fe80b90916032463d821f07c203442c0854f184e42fc61040c9814a0bc40f081fd00da02e419f848b18f62b641ea9025184e) (ReplayFast.packedGroup 6 0x440c366867108560e5c2b18fa109220f847d2406f80223dd47d4802b002a030c75c82291f063d8428c806f0836012421e8fa7010a0372079c11d1e21037620d80e50cc21bbc3f1845702ce139c0a640c3886e10d47d5843d1f4d021633586cd21160e5c7888019803204740f640159f523ae47cd8f610b6600ac20d80e500223dd40008085025e1b7422f84591f463eac272842f086a00b47d38f9d03be03540b080151f290216376865f057a1f8a008c08500223cfa027c0f50d91006e7d48001082602a412780c30452006c7c18f9507160e340e88528803708a47c18f95009e14640e8801a81a7021c061cfa91f3616cc3e78296817f106c263408585ae390c78881471f4a01c60008135003e02041f08fa100ca10cc0778f611e2204140b1804321de3e72021c6e51f2900f61f180550f8e08a44fd40258cb61b2a000c001007a3ae407982e9007a3ae40798e4301ee3e6c0128fa700023dd406e8f9500be060c21a872d140a466a01ecf11004a3e9c0008f7509d610d406e804502d2010c7cf803d224a026a01ec085018e104c20b86e71f45000606380c3018a1e5c07e8eb91f360bfc00086610186031406387971d7203e4721803d010a037459e8763013a3e7c7d184130dcd000678880c3018a031c3cb8eb901f2390c0008a050da204ec0388f3e810b009400085ed098101c608881308087106c89287e2804b000406e80851eea092407f8f9f004a390c05f8523008619443298657022a197c30e8f6101a61f8c03881af1d72139407b90431f3612bc1a5815b1f3a042411e40d3832e02140b28f74804b02147ba80f31d72059407f8f9f01e63ae400080851eea09243f1865d022a009436f85131e7e034c7b0402581f63e6c01280851eea3e741b1834b12cd00960b080ff1f3e009472180bf10ee065a012c16101fe3e7c00080851eea09242f585e101ba030c6b08d6301f603cc7cd8eb90092106c3f182ff0cc61994333861d21a2190c36e8fab040e3e741a5827703620a94229877f05f6009207fc08501fe390c0798175010a3dd407f8e4301e63ae40a08fa502ca0f8c07d8001042e1b7c79f81cd1121085e7cd8f751f3a0d8c4b2414181fe390c0798eb9010a3dd40b280ff1c86085c0a080851eea000412484ed01fe390c0798eb901f63e6c17f89be849306040bf8f9d047b1b7c79f421781e63ae40228f10828302147ba80010bd617840618d611ac605043bf8f3e81ff02147ba806f017e08f479f817f01fe3e9427682490cae18741858165042e3ae207fc0851eea08f479f817f00de02fc02f80dd10e63e8421980ff01ee3e6c8cd8a050e5a3e5211ec0010222459a05fc085000217ac2f080c31ac2358c3bf8534810b00042f585e1018635846b180f91c86021414c8f9f017e031c06287a31f36030c3cb8eb901f2390c11e8413082e3c4c7d14299818e031406187971d7203e47218f61053221dc15ec1671e210a6606180f91c8600042f585e11ac2358c042c77f010a3cfa124d19b1c8507360a480f900223dd20a4ce43010b04ec788401182723c42000c197029202fc0638001018a07347ba87a31f3602147218011047b0bfc188415d88623e8a0a4c00108260572008c0851c8600447d281491e21078e6b08d630c5107360428e43007a00447d284ed0366052c0d6c65701271874049408581e603e475c8f75010a05960b48f10810b03cc75c80851f3e106c0088fa501f23dd427680fb1f3603743f186670c860bc422f4085810a1d5c7d0408581e63ae404280f91eea03ec7cd80111f4a000406e81ad1f3e073420984171f463fbc2578f6102ca05f40f1815b020204248b38f3e83c710cc03284ed0d2608f408a864306621a541d082990361073607c8f7500223e9410486ed0cbe03cc75c80f905da3dd20d6c0f91eea03cc75c841b04121bbc03cd1031721004606e81cd1f4201e475c801101f603e47cd8f75035a3e7c20d8fa90b66078c26841ad802203e47ba80fb1f3601e475c81cd1f42037406381ad082e3e8c1bb8f6102fa3c4415e82fd1f5506b600880791d7207347d0800101f23dd421980dd0b9213940f18456802301e475c81cd1f4210cc00080c7018a02fc72180ff1eea1e8c7cd80110826000403c8eb902bb105c7d1841b1e263e7a07fceb91c86067c17780ff05d21a3434c82950da219440ae809381263d820aec0850866019406e84e5208612bc7b0816502fa06b40ae865506460d3211dc65101eb42f45c8407981e603d47218f7505d2466c00081cd1f4203d47ba80f71f3610cc06e80c70cb2196c868864304761174272868b00f23e7211dc0f7060507360e68197832e3ae20e6c0c700023ea44398f9f01ba106c0e68f9b01fa09240d48fab06263c9c7d1823b0b56407a0d4c43703510c4e7cf841b000203746b08d630a7a0e0c7d1843108ae0c2627285c884933dd40f1c6ed0cbe0bb20e6c00110e63e7c20d80911ac635840638fa9052a16cc0e683e11c8603fc00884f12056092421b8fa31f563c9c25f853c839b257c1c08b9d0a8616fa008c0dd1f521b2c2d98d0c800300047d384eb1eea03e407e823680033e9c0008fa1032e3ae40e68f7501f2078c0088fa283c703e4721803d086a1a44063841308362f2c7cf41cd810a019421a80dd0306078c0e6910b05de390c07d830385e23e6a0f1c1e31c86)) (q (ReplayFast.packedGroup 6 0x1140488011055e037c32886530cb6339c08a86770c86048c04a8f7501ea01c47d3907301ed01c600880e50122035c7d082af0cb6190c2198377011e01c409940f58826035c7d0837708aa03d425d8fa6812b3c4400b838921021ae47b04079826a005e7cf801110ee390c78880951f4a005c23a80791f420f8400a84a480f31f8c03c8660817f3c44057c1051ec1005e3f186610cd2039402280bf002e048a04ac7e30cc219a407284790e26005c05f409381ca3c44022801101f63e940498f9f08f21f8c05f8661002e0252049c5ab1e2201140498fa3082e10c400c409381260dd407d8fa50b563c440228011015e3e9c2738435003205c42098e4317be01541ef9070815f024c07d8fa5024e3dd427680af1c8605261ef83d2824f024c00081df024e390c1ef91971991049e0478f11008a004436880df08262f7c038c4af00e23d82049c0fb1f4a16ac0728f11008a02440088fa10866006420984171f46023c0498f75024e1d4c7f78f61090a12bc0a48e4300e20aba0a4c3771e121d12093cfa108663e942d580111f4e139c22e86eb024e03da049c01109da0e8404986f081f703ec2d580e51e22011404881491f420f841e98fa3082e10c404d86670c86116c0a681cb10e63dd42758fa6829b0f841e98011084e23ba0a4c5ab1e22011421981491f3e106c00c414981f604d6000803c81f716ac78880450022390c43b8f9f0da2037c328865b0826105c08a86431f46023c06b8fa101ea3e9c7f78f61095e1ae40388f7481eb0044347812701ee3dd206bc3dd07a501c67888167020a194432981150cbe056c78881670312061c7d38f9d088e1e7407d402f938e20d4389401580020054017806180aa03d2017c01506ea139478880111c8600fc0758061207e035c2178fa902d600ba030ce4301d63c4401f84e5002200041ee80731f52194432b865b0056339c30e864300c200bc217843701b621047d5402f8056000422e82ab0b5a3e6c0178faa80c33e942728f1100c23e9c27c86c303223cfa030cf11002206640ca8f3f1eea3d840b18450802b139478880111f3e04d4030817b00e2390c29180eb0cae187400a84351f4e13c47ba81479ec2058c0d740159f52004472185230cb6190c272869b0556104c20d8f9b002a3ae2038c0d700021e82030c1351f3e139403084f11f4e10d40388e4307c212a46e6820480e30044291813d0cb63e8c32187430d35018609a8f9f1e2200447ba80611c86148c3288ce7140e1e2c79f406187c20f4c03080711e7d01867cf8fa3082a10c404580ef09ca3c44008800100c205fc4e08eb9011a08340b084510e2e1a5c34e827119ea190c06d83ff08b611342c38faa82833db479f413d8a4633bc14e41359e223e7c7d28479002223ca099c4471bfe23f42098eb901ca115a05bc01107be390c07580b68223104c20f815d08ad03ee7ca82db1f3503d61ef808081bf1b4406f8ac681e712cc13940b78826107c7d1843112b902be00881ad0da1014e72180110d7d012e27684e71eea2f8c7d3401f86d21b5488185e50dde422c7c182291f3603c42d984d0802b015c11a4011809600540088f751ac2358c07d80530222390c00f8001009600447ba80fb00a6070c07980af016e0d246b18d61002a0444127862904ca098c7cd8feb0319014e025801500a63c0c5a1861f0db6009c1688f1080a700440298f7481e703ec025801500223dd46b08d630372044472180f3003f4614788801f027604cc79f40f39ac6358400a804b0222390c075834901ea3e84219806504ca18a47c1826301e504465a1901521bd03ee02580f51f42019400a80111eea00040e281c702f606540c983491ec23e9c7ce808701f6437c553824f05f23e6a07dc0111eea000402581c500a70644029404b80223dd4788804b01f503ce7cd8f4b1f29012e00a80111eea3c447b0810502c203d47d08433000235846b1805101e63cfc09e8fa5007a3e7c7d4804b09ca13c47d386291722093488184b50dde3e8c155842119ee3e6a025c0f51f420194000801500223dd4788804b01e63cfc09e8fa5007a3e7c1b480511ec206140438433020a006c0268fa902c207240c98f9d17221b5486185e50a56343c516908b0726140c16781da8097005402880111eea3c447b0810502c203d47d080651ac2358c088862906b208a467b8f9d1f06108c0258f9f06e23e52088cfa906923e8421980651f3603c42d981111f560e542d786c10c9604be033856082233d841ae86ad1f4e062406940f5802a00447ba80f51e060f847d28f11027a03da084c27d0f3503ee07d8e4281ff1e7411b40fb827603de09b8f3e81eb03cc029c1491e7d00560798f3f002a014c7d24015802a3e7c0798f3f000200f40a440f38022037609b8f7480df0a2c224814e80a704f47884025a026409c613401981ca474200aceb9083601241c48019002a0094029808f1f46109c1b58391004e03cc3c94053852a390c02f841b009203940088f750186083c34886530cb62814272865f0c861f8c339845902c2093c2d58373058205ec7ce877108fa0962012c0191c863ae431f802480333ae403780531f063c447d485190836012406e866b0d9a422c00c839681bb19843f181671ec102160988f3e80df00040408eb9083601240728fa9002a08a47c1851900de3eac2d681a90dde) (q (ReplayFast.packedGroup 6 0x7c00d8716803f007c7cf8015005e00d440580251f5500d67d0800506423e8a017c00b09d603bc0c18f1100221a640a3402584fe3e5200fc0551d72002c27580051f4610ec0c18011082a04f4721838901de115c378861d035e05841064015801613ac07780051f4610ec7888011004a3e8400a8f9f009a0dac20a813d08ae390c37783e10d9a20f47d24015804a3e8402a8eb9001613ac0c18f1100020f741ef8fa51c86005405b801e804b015475c800b09d603bc0c180051f460044000836d006a3e7c0128fa507861b64881861d0dde00bc38f4035800a3e8c1b6800b09d603bc21d841508ae1bbc88183c2804b015475c800b09d603bc0c1801100020f8c02986990dde00bc0d7401f82c230d200bcf031c85005601f81b3183a0c2a005c0051f4610c400b8f9d030200547d280051f46022c788800b1c8600fc073827d0069002e00b8f9d01de002c13e803c801700547d28fa7000a3e8c788800b00ca3e840128f9f08f2007a01ec0171f3a00547d28f11003606040028fa30116195434a80110e3d00d602f89f9036500be0b08111186900961ef87e8803f10540028fa306d63c44026801107221b3c327801b0245005e00a8fa51f4e00147d18f110022000402a80ef09da3ae4046878f1f56005c721803f027a06cc0b88f9f0ca2196c2d880591922190c7cd81110152015c1278f951f0607440964017802a3e940008fa700aa3ae4046878f1f5603bc27680171f4200147d1836d1f5216b467e91030dde0e8200bc001011a1e3c7d5819b000a3e8c225801701b609c41448f951f360b942d886f303ee18ec7cf859906ea0f7c4e24017800a1ab46f3401580223c447d380171c8600fc07380730ca204546738a05000a3e8c00a8fa10872019404580551d72009479f810302fe04ac32a801f03363d847ce832d05ed00967d380551d7200547d080111e22005c721803f01ce01cc3288a0503320bcc00fc08d000a3e8c21c80650116000432a827101b6113c7d580891f29005e000803d002a3e7c7d08fa9002e3d8200cc02b000216cc2d68f9b0ff63eaa00bc02b000a3e8c20a80ef1e2210e40328001020a058c2bd81a91f561e3c0218f9c802b00147d1808b1e2200444398f9f009a0dac0778431002a0f8472185230ca204547b0810502fa0bdc8c6827b04823e5200ac873089640fc1bf8017090e005200bc95f1b9a12aa002cf11002e3dd400280451d71001603880171eea006478880051f422f7c1e984af07c23d842028e42800b005c0028e4302e62d0a002c0051f3e004411d85228037058c7b040178022023c00b801b1f42111409b8f3f000a3e7c7218523140a390c075805f01fe3e740c5823701861dc47ca401b81ee10cc00d8011000a3e7c00b8e430a4619446738a0501d6017c00090731f4e077c7b08271010e0614885401b9e2204040818084802f016c75c80051f3e0064047800100a202041f08fa11f5201941b48433002e007c05f83c9072a1124016801b1f3a339c0128f61030e034a012c08f00220004037843d1e7e41cc7d3401b86d23c4402686c90dd6422c1c98f830aae08a426880f11f35005e00c800100b63ae4028808107c23e8421980051f3e0da40328f111ec2021c082801b031206140a08fa6800b3c4400280171d7100161bb8f110022000420f8059014e05840128e43007e03ac03986530cee00141df8475015e048a002c001083e352c0f98005005e107c2239135081d00be20f8bca804b000401e801980b63ae400c8051005e00d47cf841f07be009201ac04f02c23d8401a8fa703123c440828fa500221c4c33a8ce70d863cfc1aa80dc809f016c75c801900a200d47d38f611f4a3c440088001014e107c7cf84e708f21254273843500a2000405384131e22041400886f90dee19bc33b8ce70dde1c4c361845702c63cfc0788f7516563e6a017c05b1d7200640288fa51e2200047d0802f014e104c20f804f1f3d00be01a8fa71f4a3e841498f111ec2041402d8eb9002205840178f9f083e139c12684af1f521c6c1ca854f1211006601a80191f4d00d601a805b1d7201c621081e2806b00d401184ba806b3c4c7cf84471e223d84082805b1d723e940088001014e05843898675022a01c47ba8c9f006a12bc0ad8185010901c67888fa51ec204140be8354809f013c59340199c8603ac00c405b9e22005e7b08167002d0156788804582d2005a00ccfa509ce390c0088f11007e01cc32b862d0156125a00bcf11015e005c7888045002201c402a83770032390c06f86d10826194c33b812308ea01e411a805b07d60ee203ccf11008a004402a80191c861d0c06f4019802e01540a48018804b0ddc8388bde8033005c0388fa500aa3c4402280110032104c01281230cfa19147898fa709ce1252012c09300e2015400b83770032104c0128fa900f216b43a58faa80f33e8421980711f4a0394008845d0dde19bc0338496804b11d47d284e508aa009200ccfa1086601c47d2805501ca3c4402280010136006433086672206190c22b820909ce3dd47d383c703be3ea42d9839505163e6a02ac0e51e2201140088fa3082e026c33086690246005c0088f11008a3e8c20b80df1c86015423a8091180a3e841ba83df077a1eec1dc407181ca3c44022801100f2390c0388fa30d6a345a038c0791c86122c00b80e51e22) (ReplayFast.packedGroup 6 0x372c385864b0a8e42f432d8db90ec200241e240038a5a01a410a85f7000a03ac2f980730472027c338864b0d7a196c15187610d96093c01f8002813f14b4097407381d617c4039808d8ac2157c2fb809e80e719c435e8073054d01a601885b30a5a02340558c7d0b6600142f985f10c4e17dc2b08c4b0e1642f4636821d18c201a44f383dd04de31d41428fcb18f102362f885f5022501a6630851918e5012600280491932323c1288c94806b055419e4011999e14cc65b400580620044002802b1b91004600286270bb20c74015808d0be2088411682271aea32046c68ca504da01a40af8010800b17c42fa85f7000a00d41168061015a0b446578c57027e052c05f8cd5094e3db427b40ad800a05ca039c349055901862f8811e806b00142f880351b9217542e88223000201846dc85330aa2007a030c5f10bea0f840bc8dc0806b047c692862718da051403940058baa174407e80351b9202b4033800500c214b41e78db90aa2460c10d82230892350c636810d1b79018607e80350be202b46e48067000a10bc61080b70002086c1118d4318da031415d81c909ca1da40758cef00c103162f985f100b502de29985311b7211346e540058baa17443da87c301b6001405b40ad8bae06546e284c1015a06dc06240358be200d2030c5f1184217cc030845c802b17c42fa8014818b17c4061c0ab20c902b62f885f50c4e17dc05640bf8be217d42fb82d1195102de2ec85f105120a2c18c80af944a15246ec40ad85a201ca029c32500a5029e30084ff210644343ad832719160d3c8a981070b2e165409c8094814b162430086350c66063c05685b50502029204dc11905cd01de81b805080071dd4001404fa21a3cd42218327058a0d341a78cab209603b40c1809a803f007c5b38ae5064e009c535834d069e03b4027401f804e24240538c1501120c1430d801d0bba307c03b801f181a11545e440a7811233940538beb0153127c01840a79212009c0448a6b060a002c14789ee80ef02240138ce5121212745f58a6b023a0b8c0138a6b058a2b9200ec3050039014603b8050809f01dc027402980ee00a201dc0770075029603b8d08813701dc71c409580ee41fa049c07721a5023e08c890c811702ac60440498092095412b8d7c809334ec1298d3e801733ac045808f0566099c1598ce501f201246e682831a52087c1f0859f0016307c048c5ad0b663f3a047d05b0bc2176c62c82b3012101260458ceb20b617842ed8ce50692072c7f28c59056602447688049011d02460c985f104ca08c4146908c811f3f341278ed1011e087c133408f81f200044fd82750c3e1aa40b08da881173734159825a810f355446a4077815601dc42b4081823a2f9a03bd0cb004e13f438c4071804e28d2012ccbf0b62337a00ec2bb004a31dc8b9833b003a360c14185bf02b207146b78ee7046e08e410a85471cc201be1f38030803b009400e848f18ee0aec6e6905b0c3e09742f082b8803b0094247901d22e60cec63b82bb05062bc42df81d7003a0b4403b8f2903de019c2cd8449039e097479281cb1a462b343ad8a52803b0aec2df806f057616fc247917306760ce44fd8071003a02040f780210b360862038c2bb0b7e2bc4141848f005e45cc19d825d0472166c12383a303dd009615d85bf004a0aec2ce81e4804b097403882bb18ee16fc1ae802500fe021a038c3ed1e060a0c03882bb0692022c03389d91b9e2ca411f8bb681173f347688fbf0f72038c35d865f1f1e02ac08789a902323ca2044c0ab184101c66e691b5057601c48bb836506ba021e1a9802c803f1d9c00f40858c460a8203cc7a7063901de01587351e5101ce6618cc50c5101c606280c7057e470a037c47f103e1a8424d81cf08d2075202dc05b024901862ab8c1a80b702940da8c1480b3381428f4057823a44ea02ac5c10c3e160c250822d056d014e1a68d55052a07841344051864e454c1a7829f009f0b148868f351956412c22181831c71013631984c90ffa15aa025c8a9135204744f440458a1a43ca021c6071fe900f62508ce4805f15cc2e0850f005d00d61ad82ac805f15cc0e94025819603342d4401fa0b643b42ee91c680371c24001401986720c6a00bc0e919fe01041bd4015894e04a46fe40118e0e1b2a005c01702a20d0a002c0c5051642d2000c00b1eea006420980011f3e00540028fa3082e3ae40708d6306ea016400880171c863c4401f80eb00e6194c33b81611ec20414091847504160efa00cc011002e390c788803f01d601cc32d8643000a3e8c2188fa900363e940058f7508ae11642738fa7032a0062000cf11002e390c01f801100ee3c4400d8fa508f2004400b8e43000a3e8c1b5803f1f5209847c180010bca19dc1c8841308323ae48a08161015e1c4a00dc0311e22005c721803f002a002c7ba80051f46022c008800107ba3ea47cf80eb0a4604f420a802b0ca2196c3268643109e06a42578fab09ba11340168fa71f3a13340844017802a000403080171f4a00540028fa31e2200447cf804d06d6105423c83910dc61b3c257862d1f52019c24c84e50095005e00a800b1eea001400883e103963c0c3e8842711c900560058f75026e3cfc0028fa31f422d4c00886d920721bec7b0400b80aa3ae400a800b00be005a005c00b09d603bc0028fa30876060c0458f110022)))) (q (q (ReplayFast.packedGroup 6 0x78405140498b06007a000c0010171011e000902280870004541404180020de201fc001202900ce0008264802b00042f740078d0a1b6c0038015000602ac6098aeb076a2ce2015c0010d0d001e00080070db61a1a003c6db0156447c2ba801520ca2434003848b14bd001e003802b20be2632015c565188100561d28c9c801702ac61240078522310a002ca7102322632001c031004e2994045800303f6001a001c02714ca022c0018ce5093e300c4818be5051e27ac182800a80072d840138a65002a240c00281ab09ca00ac14781e719563554568800320de2bca001c00305d62a4200ac903000a06ac6f58903000a06ac015906f00290016045803f000a00cc57781fb006100ce002803f011600cc3978c29185600bc81b8c2e8067001401f8033185200bc6178a4f185900ce021808a800b00fc002802f180500160458033000a160c0184005800a2fdc5fa903715a100ce0198aec800b001456f403f807e240c01581e700824544173811d15a10106397808a807f00ac0f38cab15d900ae4f5803f0002000c16f8349180601042be90150c1e033c0e085e303b2021419f802b07de2f741868db5228a089419a404181160d2402091cb21ce0212020cadf00ee301a01fc1f913d500d619282d280670b14193803319d223d4645904b069a0d3c79a8275099e13a4085809480672f9c57e890e8057000c59f80cf14d900960f38058802f0e2434f8030802b2bbc0178af28027029c0274011800218f2004c08f0eb5001e56f8be5000b2bf44814003804e299456f89851096240a000c0030062000400285f10bea189c2de800702260094646848b025213cc3a6807f002217cc1f2844b01b6002402d8e030b6236aa008c003006200041ef9183000a189c2dd80070be217d40898211006a08940488dc8800f000400286270b76000400185f30baa17442f88007002237f46e082250a9a016a008c003002608ac00840138002000c1f091830be617c402d8dc88023000c1f083e30002004c0088e028027000400183e123060312008c0031bda37946a982250c1235d2003c5f10bea12a400080030be617542e885f11bfa001c2a682251b81002600085d50ba212b2000c003000208ac01880030022001431385c107c60f840008009015617cc2ea85d10be217d42fb816d00b6004c00b804a802700143138268802300245d08dfd0022000400285f30baa17442f886270b82004c2a8805a802708940014011801200c4055800307be004400a80050c4e17042f885f508f2004c5ff85b31a7d005600286270b8202ac6cd85b31249004e2f985f10bea11e428c8bfc8023001431385c10be617c46d28d4f1bc216cc28c8c4a801317c405585f30012332c00881431965004631382d48013189c16a80030002089401880ab0baa17442f883df0aa2004461040018be217d400084a71b8217c42fa8128800300c46e480051b26002427280030be617c42d9801307c20f8c6dc8db70166000410f8d430a32019c6254013800a364c2d9802b0012000c2e985f10c4e13ec27980f90f1e0d746d980b100ce1d42001c003001300148d740038006004c0048015006617c42d98d33028a047a019c0030012189c2d982d4802b010400180090c4e16cc00a82d50be217d42fb82ad037e0b42001c005000608dc01985f10bee29bc00980eb0012000c2f9804904ea1bfc1a482a7008e1af45028b2300ea00fc88a404981d61bfc68e800506920d848dc806100ea196432d90d10c860a9c3e9868f017635e46b8845d06121e3a019c01301d6002400185f30be20104024834906ae011c02f824f0066359413b82a70d7a281403a8061807e32da019c5f30bee09d415386bd140a2c8c03a803f1966331c01982f5026232a202fc0eb05521af45028075007e32dc66382f5026e32a2024c5f1055a01060028003046d004e62b801301562492009c013001100ee0558a86802716cc6404009800a31a407580031aba0184004865100be001465f813b19da43bc6cb828100763db46d34009800a01d401f8cbe8007000c0098009018a005e0028dab1aa609446c64009800a000c313801304d2010400b8008808317cc2f880670e65005e0028dab1aa6005c2cf8e02802708740ee8003000a17642f88eb10a4e154c1d980ab015d0026004821d18d9002664080670be217cc0028c690b66312c2fb862718c209a44f340038006320400280130012000c29686270082380c2a38ded00de372410e80488027002400180690026151c7018041802e354c10e8dc8802f01042f885f70b6229bc13c85f31d7a079c0558c4a8027001403480eb042a0024001852d0be617dc6f6918300de10cc2c08e6116e6354c0208b470ca2194c85e858d1f9637dc1428d8d0026005c84981ea80d3000c640404984de354c1428041168e37dc33f8cd08013000c0028daa800700240028003043a364a004c009000a000c634852d1a7e1da432c82390c5e0232004c005000631a401880eb0a5a17c42fa86270b5a36bc2a38d9d07ce0fac219848b001208745b98d3f0ed201043288653170242f432f858d1b420f14142836f193209bc02481eb03d2027404c855d2182025a004c0051b26000e2d980690a5a000c13c8073043a0234075852d0e16192c85e865b00ea2c8c0048d57078a151c6a44073800609e42968069013e) (ReplayFast.packedGroup 6 0xec40ce801b004e00ee07680ca806b004415d8035018626e48ba8632806b002c01a80271b06067400d80bf0196079c01d80950eaa01c201dc00b0036374c0f840358022009c6c1819d0036032c0f380ea80370a0c045401980320a0c045801b1b06006200dc00500320224005819d002218042c786330682030c0f84019800a002c04480190022037c264810307de451200cc0e123160222008c10b0022036c01a8073024201e2008c03b002207c401d804b0032030400d811f0dea2f9c22a80c880770064002803b001601140538dd301590116036803b80d607c200dc01901ae0a0c01a801b00d6011401d80a7012635540f38d83033900ee02280530075011601380b1006a006c03580270166006406b828300fe374c005403b804e035c01a804514ce02bc08f80f31ab6120407b8c3d008600ec0ce4045806a006c03580e88037009c168801b01ae00d4253812919ae010a00dc03500360424253812901c63c1200dc01901ae0a0c1e880270196009c00c80d7050600d4168801b02523c2c0724035800a0062019d1cd1bf1006600c80d70016001c52780d2803301140138033015e00640538009006a024a00cc033004e02bc017819d00320092019c0270066032a029c11d023d011601380b516ba00ce0198019800e009c022808f0032024c0578035014e024c01780368033042c022808f003215dc725805307161c3c0ce405380a6026200cc04500de0064017819d051e047a00cc0191aaa025a037c38903c2119c0ce81e70115011605d806f01720e240458027013e032c0228072817301bc017819d071602ec013811f05a202e4017819d1e160b9c24581ff018d02e6062807515e2068c887409f804e299c05c809f22ca42b40ce81e108cd01be05d8027014e01bc07880ae817700240f88027006a032a047c623187a00b2022c121008901e60948f0a80db1bd408f406b80220562004d1a3004e032c008806b0016002402c87b3023d01ae05b805b80e201dc04640598586171c07a40378e8e0672004c0b70012023a019c057023d00b6069819d0032454408540198116004618d8019018200b40cd801101b20402016c6230032204c01680c10ade0a1c03c803700d6009c8f281771e06448c0198263068a0c1c117402d8c4600fc18f8019018205cc0cf802d00b20d3c5ae405980320434060819d071602f2016c019018205cc0de91e5002215bc3118047021a067418e80d9068a0ab42f085eb005a0a3400580fd00b229fc1df83750aaa016c74d4011863600640608011021d006601591a3017626e407c831f0032371c07d40198176044400c800b07de44c487e9145011201b42ef85e90a9503e6088800b01760c642f680f900da0fbc8a2808882230c6c05d810f80160c742f685e10bd603e400183ef2262043c36b9145051a155404440bba346035c015810d033a002c2c28111178602ea088c00b171202fa036c01901f2000c89890fd088e45fc036410f94ee0c6a086c6230c5501360388153012900160268027000a034c3ad80ca81d303a4171410b804e032a002c0050061042601382d0800b009c0608005007a0b42026c04d19c90016018849b20a2185c0138005023d03ae17580ea820f009c00988ae820b155c00f410380ce0182080c4af09c503fe257847281fb12bc64f40038982000a07dc4c3000503e6262800281ef1884001401d804e0072000c385000103d667c8ce081e3017c08f40ef87e64782076c1e701d70b84074c2c7058a0252073c9d10232047a063c0c503ce031a05ec34f0179030e2648749018502ae0d1811e808b069c022400581560012072c0ab0341006e055801a81c702ac1b340e18156152206fc0ab23790376055885281b702ac5f840d78156309a069c0ab15d503360558c12819702ac53840c981562f02063c0ab13b903160558a52817f02ac5e740bd81562d6a05dc0ab17a502e60558992816f02ac4cc40b5815628e2059c0ab145d02c60558a22815f02ac53140ad81562b72053c0ab13d1028e0558a0e813f02ac4ff409d8156310a04cc0ab1659025e05589c8812b02ac54e409381562cba048c0ab1375023e0558b0c811b02ac4b8408b815627d203fc0ab135101d6055894680e702ac4c640718156256a037c0ab13050026055800880d344d4001406788d2000a032ccab1aaa26aa030c40d0005003e84b8002801b003431282b304d10036312800d0452087c135822b06ca0d7433d80b5078200b2006c0bd06920b64186800f05660fbc00680650c42093c199827701e237cc64f8a45085e11241fd80930b620cda02fc1a3023205ba02ccfe31fc212d47b5404d894200c2003c00716d60134552805916ca009c8a88a34809b1f944e540078062009c51a804d16ae01645b280c9000e160c8ac801f0bb629d401f89ca800f2d8c0268b57000e2d740138a3519262372026c0c9009a2d8c02c8b650062160c250801f0aae414c2ef90f10eee0e246d68b5c809b01c402c8b6516d214042c28b8900062a9446e860315fa013202cc0c900b22d5c0138a3516d2017c4b38061096e181c4e58aa5058a374458881591fea2e92030c02f16d62da42c28061003d01360268b5c80c320cc00185050c0218cc26491451eb60fbc58882430819017e0138a35154a212c46e4059804e28d446e8aa516f62bf45ae404b9aaa)) (q (ReplayFast.packedGroup 6 0x3c2ba824480172b141c580098006015c4624007802a4432001c031000600144578a670356001a001c00100be013403387e5001600240ff85e109e6014c22785b703760c3c0019047001a441c4d14017805e000600b8001000a009c45788cf064e24846a3804e802f009c00088af000a01dc4624001804e00440008017023a2fbc0088001002e047401e801b149e00445f64001943200041938004800300c40008a6f217e0092000c0210002299c03980050046005400f402394de235c69089a3007e479a010c011002e05cc8d94017804e0084536801717f633845374017802e0012010c02300421d6c57386f505c6016454740238eb62ba2010c75b00372b3c008c031008a0042005c04d00b6002c0dd4015802a163c5734015802a163c0138a6c802b0014193834d0b2a45540318c8b058a1d6c193834f02fe28047678028802312142ef804a80171df4005400f845a002a001c22b001500060248001000600ea000c0010092000e0338030800300c400080030022003c2bb8047056a0c02007c01d0022000400180450a5a0084013801914ce003c18d8b32801f1bd401980348007005401f40018002000c00a80428007002c00e8045005601ac0ab80230006122c024819f00de169400784ef005a03bc00d81f50a9a0f741f0821d042a017401c401b804e1edc05083a900fa0f9c213854107de08cc0f08051008200dc1258c630036019201bc027006d010601382e1006f29b400691d714dd00b626580688047002c00a80270092144402083cd02d90056005806b000601242f18055215e14dc1be8551044a045a000c00b00d6000c02480150bce015485780010a6d005600a801d00d6122c0cf801102ae0c6c034802d0045005600e806b0916067c00a85e90a220564205815700460184016c4cb09dd008e013801914ce2ccc03886f5005900568ef801d008a012400a400f804e003c00c4021804e00da00ac0230042009c035815908160b7400a815701fe03ea028c087115d00b61a78034803741bc01e400f94ce003c01a8afd0059003e533801b00a2003c4fe4051a0de2bf448b401b95f641bc4da4019809a01145f3400b800a006400f8031003600bc036800b182240dc570400b8036002c022802f00a22b3c81b8bee80a3006c017807500a2242a03ac075206e324c4624075804e006c300802f14de0804109401b80f2001403f802700da01d40408a6700361d6a040cce900ff009c50c807500da2b8403dcc93159d01e64628907020e001203ac00b008a00c2028cce915d100de03a845500f200dc4578051059901e622a8a4d00f2324c561407980a2001203aca6f15d2013c002406d80160134018401180da0042001c00322710156001808480130154004407380060342038c003010501be001902480db000c50d406b80063baa033d1590011017e2c1800880b7433c004405380061b5a026c4a10011012e82980088093181c0044045893e002201ec00316b900ee00181c6806f000c46d40358006237a016c003155100960248008803b0fe40044017864e2862008c0031661003600186fd1425001e6f58a18800b001c001c009060a00240068ce5091600145dd8011000a00ec001800d0692007c44987370242005c483855703fa029200bc009001a001401a80031126048430d85dd0b461d9c45181d70eb223ba002c01711e6005c0018977002e000c002801d17ce004401d800d023206947948efd208203542d385ad1e55000e00b8173037e00340018be715c22bf44824003801205cc672848b1ebe1324265879f0005004600b801d17de00744858009001a0474008401d80123734017916d0506009400e8017001a228c479801f22b6241a012c8ef003b0074004400d8012009c457801d0012009c0068a4d006a00f4533845514dd0036004801719ca00b4012916d0d8e00340138a6d14d2268c5378009040642ac00f400d801a00fa012c025006a0ac41d38036807742ac00440378012186c2ee91c4804b45b40138a6f006e009401389390012373401388af023604147944037804e005c52a40358012005c672802d800a1292012c3050011006e0408a66803337340044017801202a46724011a26e3392007c0771369002e8138009804e003c00380090196035c03b80d2801300bc0138009001600b40ce803b0115002e029801906520cac004819d006a002c00880dd017e022c03980270196079c165802504be0b841c780170536173416480df07e212e2004c10b00a6067400d8013001e002402280348037003c004801a806b00d43f2808b033a00440338a51021500d60298037009600d4051802700fe01dc048404b806e022c08f804b009a016c3f8805280b7014c203809c806f00dc066804d802200c403386a0806f003c00481f100a60c9408f905700a500d601a8052803707c401980528017042c01b801b0015011603d804c8037003c004819d008a014a005c0270116003c08f8037033a002c04680b503ce026a005c19d0016140408f803700e610a400d40378216012c02d80370115016e01681f1019e014e0078006809700b40f8404580e6039c0098094806b009c0078035016e016c03a4035823e006e0d1906f00be29ba00cc00f000e01cc055834e801f0014005801901ae00444dc85850c66132406f800e803300d400c8011236e) (q (ReplayFast.packedGroup 2 0x260048027000a000c649800a801300040068005001e33a4004400f8062005c02f8c0a801b005c03c400b80262312000c01f004e0002003c01117cd00060008007000900060008009802e2b8a000c0030002180400a80310022230c03d863317ce00644f040018a5a00c4005800107120022000c00115e2) (ReplayFast.packedGroup 1 0x1c013800500060004296804f0035001e0048031004e000c000805f003a122c0038bbb0019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33833 : (runProg 6 (evenMask 217) (s33833,get4 s33833 0) p33833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h43 h46 h54 h58 h61 h63 h64 h74 h76 h77 h84 h85 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s33833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4457,(R Z7796 u116 116),(R u1 Z3 1)⟩,⟨Z908,(R Z5299 u117 117),Z908,Z908⟩,⟨Z1895,(R (R Z5789 u43 43) u107 107),Z1895,Z1895⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6708,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z189 u76 76),Z4704,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),Z5401,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6022 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3425,(R Z6887 u74 74),Z3425,Z3425⟩⟩,⟨⟨Z387,(R Z4866 u76 76),Z387,Z387⟩,⟨Z1433,(R (R Z5495 u91 91) u117 117),Z1433,Z1433⟩,⟨(R u57 Z2512 57),(R Z6236 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3752,(R Z7075 u74 74),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z713 7),Z5018,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5644,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,(R (R Z6456 u28 28) u85 85),Z2825,Z2825⟩,⟨Z4243,(R Z7486 u116 116),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4532,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),(R (R Z5323 u91 91) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1960,(R (R Z5809 u43 43) u107 107),Z1960,Z1960⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6755,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z291,(R Z4774 u76 76),Z291,Z291⟩,⟨(R Z1203 u20 20),(R Z5432 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2285,Z6080,Z2285,Z2285⟩,⟨Z3489,(R Z6919 u77 77),Z3489,Z3489⟩⟩,⟨⟨Z459,(R (R Z4898 u76 76) u117 117),Z459,Z459⟩,⟨Z1554,(R (R (R Z5523 u36 36) u43 43) u107 107),Z1554,Z1554⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6304 u85 85),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3966,(R Z7119 u74 74),Z3966,Z3966⟩⟩,⟨⟨Z764,Z5198,Z764,Z764⟩,⟨Z1744,(R Z5684 u36 36),Z1744,Z1744⟩,⟨(R (R Z2873 u117 117) u127 127),Z6510,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4288,(R Z7590 u28 28),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4598 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,(R Z5356 u36 36),Z1034,Z1034⟩,⟨(R u7 Z1996 7),(R Z5848 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,(R Z6806 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4802 u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,(R (R Z5452 u36 36) u91 91),Z1232,Z1232⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6128 u74 74),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3551,(R Z6976 u85 85),Z3551,Z3551⟩⟩,⟨⟨Z553,Z4947,Z553,Z553⟩,⟨(R (R Z1602 u91 91) u127 127),Z5563,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2655,Z6360,Z2655,Z2655⟩,⟨(R Z4027 u76 76),Z7224,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨Z804,Z5224,Z804,Z804⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6554 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R Z4348 u91 91),(R Z7653 u85 85),(R Z4348 u91 91),(R Z4348 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z5379,Z1114,Z1114⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨Z3375,(R Z6844 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z336 7),(R Z4832 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5474 u43 43) u91 91) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6168 u74 74),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3663,(R Z7044 u74 74),Z3663,Z3663⟩⟩,⟨⟨Z652,Z4971,Z652,Z652⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5617 u43 43) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6410 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z4096,(R (R Z7322 u28 28) u77 77),Z4096,Z4096⟩⟩,⟨⟨Z864,Z5270,Z864,Z864⟩,⟨Z1853,(R Z5748 u117 117),Z1853,Z1853⟩,⟨(R u121 Z2957 121),Z6614,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4404,(R Z7742 u28 28),Z4404,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4474 u36 36),(R Z7842 u116 116),(R u1 Z7 1)⟩,⟨Z935,Z5305,Z935,Z935⟩,⟨Z1919,(R (R Z5794 u43 43) u107 107),Z1919,Z1919⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6714,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5418 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6036,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3441,(R (R Z6891 u28 28) u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5500 u91 91),Z1447,Z1447⟩,⟨(R u57 Z2525 57),(R Z6252 u77 77),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3757,(R Z7081 u74 74),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5023 u43 43) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5659 u36 36) u117 117),Z1712,Z1712⟩,⟨(R u63 Z2830 63),(R Z6472 u85 85),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4255 u91 91),(R (R Z7510 u85 85) u116 116),(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4543,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1008 84),Z5330,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5817,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z6767 u77 77) u85 85),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z296,(R Z4782 u76 76),Z296,Z296⟩,⟨(R Z1208 u20 20),(R Z5436 u91 91),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6102 u74 74),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3501,(R Z6925 u77 77),Z3501,Z3501⟩⟩,⟨⟨Z499,(R Z4922 u91 91),Z499,Z499⟩,⟨(R u63 Z1562 63),(R Z5530 u36 36),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2610 u116 116),Z6316,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R Z3992 u76 76) u91 91),(R (R (R Z7135 u28 28) u74 74) u116 116),(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨Z775,Z5206,Z775,Z775⟩,⟨Z1751,(R (R Z5694 u36 36) u117 117),Z1751,Z1751⟩,⟨(R (R Z2877 u117 117) u127 127),Z6524,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4304,(R (R Z7595 u28 28) u116 116),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4607 u43 43) u107 107) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5361 u36 36),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z5855,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,Z6812,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4806 u76 76) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R Z5458 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2401,(R Z6136 u74 74),Z2401,Z2401⟩,⟨Z3632,(R Z6992 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z561,(R Z4953 u91 91),Z561,Z561⟩,⟨Z1606,(R Z5581 u117 117),Z1606,Z1606⟩,⟨Z2659,Z6374,Z2659,Z2659⟩,⟨(R Z4040 u76 76),(R Z7253 u28 28),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R Z809 u76 76),Z5233,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1791 u43 43),(R (R Z5720 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2945 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4360 u91 91),(R Z7688 u28 28),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R Z5384 u43 43) u107 107),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u121 Z2115 121),Z5986,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,Z6849,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4843 u36 36) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1316,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1316,Z1316⟩,⟨Z2461,Z6184,Z2461,Z2461⟩,⟨Z3670,(R (R Z7055 u74 74) u77 77),Z3670,Z3670⟩⟩,⟨⟨Z663,Z4983,Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2738,Z6420,Z2738,Z2738⟩,⟨Z4112,(R (R Z7337 u77 77) u85 85),Z4112,Z4112⟩⟩,⟨⟨(R Z885 u20 20),Z5275,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1868 u116 116),(R (R Z5755 u43 43) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2961 121),Z6632,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4409,(R Z7751 u28 28),Z4409,Z4409⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4484 u36 36),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u20 20),(R Z5313 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1923 u117 117),(R (R Z5799 u43 43) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6724,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z247,(R (R Z4739 u36 36) u76 76),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5423 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,Z6048,Z2258,Z2258⟩,⟨Z3447,(R Z6895 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z427 65),(R Z4877 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,(R (R Z5512 u43 43) u107 107),Z1464,Z1464⟩,⟨(R u121 Z2547 121),(R Z6268 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3799,(R (R Z7097 u28 28) u74 74),Z3799,Z3799⟩⟩,⟨⟨(R u71 Z736 71),Z5037,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1734 u36 36),(R Z5670 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2839 63),(R Z6492 u85 85),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4268 u36 36),Z7532,(R Z4268 u36 36),(R Z4268 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4556 u43 43) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5341,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5823,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u63 Z3231 63),(R Z6773 u77 77),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4791 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1217,(R (R Z5443 u36 36) u91 91),Z1217,Z1217⟩,⟨Z2306,(R Z6112 u74 74),Z2306,Z2306⟩,⟨Z3517,Z6939,Z3517,Z3517⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4937 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u63 Z1568 63),(R (R Z5551 u43 43) u107 107),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2620,Z6340,Z2620,Z2620⟩,⟨(R (R Z4004 u36 36) u76 76),(R (R Z7176 u77 77) u85 85),(R (R Z4004 u36 36) u76 76),(R (R Z4004 u36 36) u76 76)⟩⟩,⟨⟨Z782,(R Z5212 u91 91),Z782,Z782⟩,⟨Z1755,(R Z5699 u36 36),Z1755,Z1755⟩,⟨(R u40 Z2888 40),Z6532,(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨(R (R Z4322 u36 36) u91 91),(R Z7621 u116 116),(R (R Z4322 u36 36) u91 91),(R (R Z4322 u36 36) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4612 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5367,Z1077,Z1077⟩,⟨(R Z2024 u104 104),Z5866,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3351,(R Z6821 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4811 u76 76) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1254 57),(R Z5465 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 Z2411 63),(R Z6144 u74 74),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3641,(R (R Z6999 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z606,(R (R (R Z4957 u43 43) u91 91) u107 107),Z606,Z606⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z5589 u36 36) u43 43) u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2663 u116 116),Z6392,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4064 u91 91),(R Z7294 u77 77),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5243 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z5735,Z1803,Z1803⟩,⟨(R u121 Z2949 121),Z6576,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4372,Z7701,Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4668,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,(R (R Z5388 u43 43) u107 107),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z5996,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4853 u76 76),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5483 u91 91),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2487,(R Z6196 u28 28),Z2487,Z2487⟩,⟨Z3692,(R (R Z7059 u74 74) u77 77),Z3692,Z3692⟩⟩,⟨⟨(R (R (R Z700 u74 74) u77 77) u110 110),Z4989,(R (R (R Z700 u74 74) u77 77) u110 110),(R (R (R Z700 u74 74) u77 77) u110 110)⟩,⟨(R u1 Z1677 1),Z5626,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6438,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4204,(R Z7367 u77 77),Z4204,Z4204⟩⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1873,(R (R Z5759 u43 43) u107 107),Z1873,Z1873⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6650,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4428,(R Z7763 u28 28),Z4428,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4506 u36 36),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5318 u43 43) u91 91) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R (R Z5804 u43 43) u107 107),Z1931,Z1931⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6744 u74 74),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4747 u76 76) u117 117),Z268,Z268⟩,⟨Z1191,(R (R Z5427 u91 91) u117 117),Z1191,Z1191⟩,⟨(R Z2268 u36 36),Z6058,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3471,(R Z6900 u74 74),Z3471,Z3471⟩⟩,⟨⟨Z452,(R (R Z4890 u76 76) u117 117),Z452,Z452⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5517 u117 117),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2576,(R Z6292 u77 77),Z2576,Z2576⟩,⟨Z3824,(R (R (R Z7108 u28 28) u74 74) u85 85),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z749 71),Z5054,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,(R (R (R Z5675 u36 36) u43 43) u107 107),Z1739,Z1739⟩,⟨Z2848,Z6500,Z2848,Z2848⟩,⟨(R (R Z4279 u43 43) u107 107),(R Z7577 u85 85),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4576 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5350,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z5833 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z6790,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4795 u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1225 84),(R (R Z5448 u36 36) u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6120 u74 74),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3545,(R Z6961 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z547,(R (R Z4943 u43 43) u107 107),Z547,Z547⟩,⟨Z1581,(R (R Z5557 u43 43) u107 107),Z1581,Z1581⟩,⟨Z2632,Z6352,Z2632,Z2632⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),Z7196,(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z794,(R (R Z5218 u91 91) u117 117),Z794,Z794⟩,⟨Z1760,(R Z5705 u36 36),Z1760,Z1760⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6542 u28 28),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R Z7641 u85 85) u116 116),(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4616 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5375,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5960 u74 74),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3357,Z6830,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z332 71),(R Z4824 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R (R Z5469 u91 91) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6160 u74 74),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3647,(R (R Z7037 u74 74) u77 77),Z3647,Z3647⟩⟩,⟨⟨Z620,(R Z4963 u91 91),Z620,Z620⟩,⟨Z1640,Z5601,Z1640,Z1640⟩,⟨Z2668,Z6400,Z2668,Z2668⟩,⟨Z4080,(R Z7301 u77 77),Z4080,Z4080⟩⟩,⟨⟨(R u1 Z830 1),(R Z5256 u36 36),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1816 u107 107),Z5741,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2953 121),Z6598,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4388 u43 43) u107 107),(R Z7735 u28 28),(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4684,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1139 7),Z5397,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6006,Z2151,Z2151⟩,⟨Z3415,(R Z6881 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z365 71),(R Z4862 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5490 u91 91) u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6212,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3726,(R Z7069 u74 74),Z3726,Z3726⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5013,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z5633,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2815 126),Z6446,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4224,(R Z7444 u28 28),Z4224,Z4224⟩⟩,⟨⟨(R u84 Z903 84),(R Z5288 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,Z5768,Z1885,Z1885⟩,⟨Z3018,(R Z6668 u116 116),Z3018,Z3018⟩,⟨Z4440,(R (R Z7768 u28 28) u116 116),Z4440,Z4440⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4460,(R Z7821 u116 116),(R u1 Z4 1)⟩,⟨Z910,Z5301,Z910,Z910⟩,⟨Z1897,(R (R Z5790 u43 43) u107 107),Z1897,Z1897⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6710 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z194,(R Z4712 u117 117),Z194,Z194⟩,⟨(R u7 Z1148 7),Z5409,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u110 110),Z6028,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3427,(R Z6888 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4868 u43 43) u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1435 84),(R Z5496 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2516 57),(R Z6240 u77 77),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3753,(R Z7076 u74 74),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z714 7),Z5019,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5647 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,(R Z6460 u85 85),Z2826,Z2826⟩,⟨Z4244,(R Z7491 u28 28),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),(R Z5325 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1969,Z1969⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6758,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z293,(R (R (R Z4775 u43 43) u76 76) u107 107),Z293,Z293⟩,⟨(R Z1205 u20 20),(R Z5433 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2289 u107 107),Z6092,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3491,(R (R Z6920 u77 77) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z462,(R (R Z4899 u76 76) u117 117),Z462,Z462⟩,⟨Z1555,(R Z5524 u36 36),Z1555,Z1555⟩,⟨Z2596,Z6308,Z2596,Z2596⟩,⟨(R Z3976 u76 76),(R (R Z7128 u28 28) u74 74),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z770,(R (R Z5199 u43 43) u107 107),Z770,Z770⟩,⟨Z1746,(R Z5690 u36 36),Z1746,Z1746⟩,⟨(R Z2874 u117 117),Z6512,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4292,(R Z7591 u28 28),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4600 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R Z5358 u36 36),Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z5850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,(R Z6808 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4803 u76 76) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5454 u91 91),Z1235,Z1235⟩,⟨(R (R Z2345 u77 77) u110 110),(R (R Z6130 u28 28) u74 74),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3609,(R (R Z6980 u85 85) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z555,(R Z4948 u117 117),Z555,Z555⟩,⟨(R Z1603 u127 127),(R Z5573 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2656,(R Z6362 u28 28),Z2656,Z2656⟩,⟨(R Z4028 u76 76),(R Z7232 u85 85),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5226 u43 43) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5717 u43 43) u107 107),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u57 Z2939 57),(R Z6556 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4352 u91 91),(R Z7654 u85 85),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4640,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,Z5380,Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z5976,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,(R Z6845 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z337 7),(R Z4833 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5475 u43 43) u91 91) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6172 u77 77),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3665,(R Z7049 u74 74),Z3665,Z3665⟩⟩,⟨⟨Z653,Z4977,Z653,Z653⟩,⟨(R Z1657 u128 128),(R (R Z5618 u43 43) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6412 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z4100,(R Z7323 u77 77),Z4100,Z4100⟩⟩,⟨⟨Z869,Z5271,Z869,Z869⟩,⟨Z1859,Z5750,Z1859,Z1859⟩,⟨(R u121 Z2958 121),Z6620,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4405 u117 117),(R Z7745 u28 28),(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4476 u36 36),(R Z7849 u116 116),(R u1 Z9 1)⟩,⟨(R Z938 u20 20),(R Z5307 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u117 117),(R (R Z5796 u43 43) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3071,(R Z6715 u77 77),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4735 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5419 u36 36) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R Z6040 u77 77),Z2242,Z2242⟩,⟨Z3443,(R Z6892 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4873 u43 43) u76 76) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1458,(R (R Z5504 u91 91) u117 117),Z1458,Z1458⟩,⟨(R u121 Z2535 121),(R (R Z6256 u28 28) u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3793,(R (R Z7083 u74 74) u85 85),Z3793,Z3793⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5026 u43 43) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R (R (R Z5663 u36 36) u43 43) u107 107),Z1729,Z1729⟩,⟨Z2831,(R Z6484 u85 85),Z2831,Z2831⟩,⟨(R Z4256 u91 91),Z7513,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4544,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1010 84),Z5333,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u110 110),Z5818,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 Z3228 63),(R Z6770 u77 77),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z297,(R Z4786 u76 76),Z297,Z297⟩,⟨(R u84 Z1209 84),(R Z5437 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6104 u74 74),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3503,(R Z6926 u77 77),Z3503,Z3503⟩⟩,⟨⟨Z514,Z4927,Z514,Z514⟩,⟨(R u63 Z1563 63),Z5534,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2612 u116 116),Z6320,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z3996 u76 76),(R (R Z7136 u28 28) u74 74),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z777,(R Z5208 u91 91),Z777,Z777⟩,⟨Z1752,(R Z5695 u36 36),Z1752,Z1752⟩,⟨Z2878,(R Z6526 u116 116),Z2878,Z2878⟩,⟨Z4308,(R Z7596 u28 28),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4608 u43 43) u107 107) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,Z5363,Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z5860,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,Z6815,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4807 u76 76) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R Z5459 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 Z2404 63),(R Z6138 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3633,(R Z6993 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z564,(R (R Z4954 u36 36) u91 91),Z564,Z564⟩,⟨Z1614,(R Z5582 u117 117),Z1614,Z1614⟩,⟨(R Z2660 u116 116),Z6376,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4044 u76 76),(R Z7254 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5238 u43 43) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1792,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1792,Z1792⟩,⟨(R u57 Z2946 57),(R Z6566 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4361 u91 91),(R Z7693 u28 28),(R Z4361 u91 91),(R Z4361 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4660 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5385 u43 43) u107 107),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u121 Z2117 121),Z5988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z6850,Z3384,Z3384⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4844 u36 36) u76 76),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1336 u94 94),(R (R (R Z5479 u43 43) u91 91) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u40 Z2463 40),(R Z6188 u85 85),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3689,(R (R (R Z7056 u74 74) u77 77) u85 85),Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4984,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),(R (R Z5622 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6422,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4116,(R (R Z7354 u28 28) u77 77),Z4116,Z4116⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5277 u43 43) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5756 u43 43) u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),Z6644,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4412,(R (R Z7752 u28 28) u116 116),Z4412,Z4412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4491 u36 36),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R Z5314 u91 91),Z943,Z943⟩,⟨Z1924,(R (R Z5800 u43 43) u107 107),Z1924,Z1924⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6725,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z262,(R (R (R Z4742 u43 43) u76 76) u107 107),Z262,Z262⟩,⟨(R Z1177 u85 85),(R Z5424 u91 91),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2261,Z6052,Z2261,Z2261⟩,⟨Z3449,(R Z6897 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z428 65),(R Z4883 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5513,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R Z6272 u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3800,(R Z7103 u74 74),Z3800,Z3800⟩⟩,⟨⟨(R u71 Z739 71),Z5040,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u36 36),(R (R (R Z5672 u36 36) u43 43) u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2840 63),(R Z6494 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4272,Z7533,Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4561,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5342,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5828 u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6776 u77 77),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4792 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1219 84),(R (R Z5444 u36 36) u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2308,(R Z6114 u74 74),Z2308,Z2308⟩,⟨Z3519,Z6940,Z3519,Z3519⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4938,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1569 63),(R (R Z5552 u43 43) u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2623,(R Z6342 u116 116),Z2623,Z2623⟩,⟨(R Z4008 u76 76),(R Z7179 u77 77),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z783,(R (R (R Z5213 u43 43) u91 91) u107 107),Z783,Z783⟩,⟨Z1756,(R Z5700 u36 36),Z1756,Z1756⟩,⟨(R u40 Z2897 40),(R Z6534 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩,⟨(R Z4328 u91 91),Z7622,(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4613 u43 43) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,Z5371,Z1079,Z1079⟩,⟨(R u40 Z2038 40),(R Z5869 u117 117),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3352,(R Z6822 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z329 71),(R Z4813 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),(R Z5466 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2415 63),(R Z6148 u74 74),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3642,Z7001,Z3642,Z3642⟩⟩,⟨⟨Z609,(R Z4959 u91 91),Z609,Z609⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5591 u36 36),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2664 u116 116),(R Z6394 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4068,(R (R Z7295 u77 77) u85 85),Z4068,Z4068⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5249 u36 36) u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z5736,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2950 121),Z6580,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4374 u36 36),(R Z7728 u116 116),(R Z4374 u36 36),(R Z4374 u36 36)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4679 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1132 7),Z5390,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u107 107),Z5998,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3390,Z6866,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4859 u43 43) u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1352,(R Z5485 u91 91),Z1352,Z1352⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6200,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3694,(R (R Z7061 u74 74) u77 77),Z3694,Z3694⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u77 77) u94 94) u110 110),(R (R (R Z4993 u36 36) u43 43) u107 107),(R (R (R (R Z701 u74 74) u77 77) u94 94) u110 110),(R (R (R (R Z701 u74 74) u77 77) u94 94) u110 110)⟩,⟨(R u1 Z1678 1),(R Z5628 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2809 126),Z6440,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4208 u36 36),(R (R Z7395 u77 77) u116 116),(R Z4208 u36 36),(R Z4208 u36 36)⟩⟩,⟨⟨Z897,(R (R Z5282 u43 43) u107 107),Z897,Z897⟩,⟨Z1876,Z5761,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6652,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4432,(R (R Z7764 u28 28) u116 116),Z4432,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),(R Z5320 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1937 40),(R (R Z5805 u43 43) u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6745 u74 74),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z269,(R Z4749 u76 76),Z269,Z269⟩,⟨Z1196,(R Z5428 u91 91),Z1196,Z1196⟩,⟨Z2279,Z6060,Z2279,Z2279⟩,⟨Z3472,(R Z6901 u77 77),Z3472,Z3472⟩⟩,⟨⟨Z453,(R Z4891 u76 76),Z453,Z453⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5518,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6296,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3854,(R (R Z7109 u74 74) u85 85),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z751 71),(R Z5193 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,(R (R (R (R Z5676 u36 36) u43 43) u107 107) u117 117),Z1740,Z1740⟩,⟨Z2857,Z6502,Z2857,Z2857⟩,⟨(R (R Z4280 u43 43) u107 107),(R Z7578 u28 28),(R (R Z4280 u43 43) u107 107),(R (R Z4280 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z35,Z4584,Z35,Z35⟩,⟨Z1025,(R Z5352 u36 36),Z1025,Z1025⟩,⟨(R u7 Z1992 7),(R Z5839 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,Z6797,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z316 7),(R Z4797 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1226 84),(R (R Z5449 u36 36) u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6122 u74 74) u85 85),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3546,(R Z6971 u85 85),Z3546,Z3546⟩⟩,⟨⟨Z548,Z4944,Z548,Z548⟩,⟨Z1582,Z5559,Z1582,Z1582⟩,⟨(R Z2635 u179 179),(R Z6354 u85 85),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨(R (R (R Z4016 u43 43) u76 76) u107 107),Z7198,(R (R (R Z4016 u43 43) u76 76) u107 107),(R (R (R Z4016 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z798,(R Z5220 u91 91),Z798,Z798⟩,⟨Z1761,(R (R Z5708 u43 43) u107 107),Z1761,Z1761⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6544 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4340 u91 91),(R (R Z7643 u28 28) u85 85),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4624,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5376,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2054 40),Z5964,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3359,Z6832,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z333 71),(R Z4827 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R Z5470 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2449 u107 107),(R (R Z6162 u74 74) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3649,(R Z7038 u74 74),Z3649,Z3649⟩⟩,⟨⟨Z621,(R Z4964 u91 91),Z621,Z621⟩,⟨Z1649,Z5606,Z1649,Z1649⟩,⟨Z2671,(R Z6404 u85 85),Z2671,Z2671⟩,⟨Z4084,(R (R Z7308 u77 77) u85 85),Z4084,Z4084⟩⟩,⟨⟨(R Z833 u145 145),(R (R Z5259 u43 43) u107 107),(R Z833 u145 145),(R Z833 u145 145)⟩,⟨(R Z1817 u107 107),(R Z5743 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2954 121),Z6600,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4392,(R Z7737 u28 28),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4688,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1141 7),Z5398,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6008,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3417,(R Z6884 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z366 71),(R Z4863 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5491 u91 91),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6224,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3727,(R (R Z7070 u74 74) u85 85),Z3727,Z3727⟩⟩,⟨⟨Z705,Z5015,Z705,Z705⟩,⟨(R u65 Z1695 65),Z5635,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2816 126),Z6448,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4236,(R Z7449 u28 28),Z4236,Z4236⟩⟩,⟨⟨(R u84 Z904 84),(R Z5294 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1888,(R Z5770 u117 117),Z1888,Z1888⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6672,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨Z4448,Z7779,Z4448,Z4448⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4464,Z7822,(R u1 Z5 1)⟩,⟨Z915,(R Z5303 u117 117),Z915,Z915⟩,⟨Z1899,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1899,Z1899⟩,⟨(R u57 Z3033 57),(R Z6712 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5413 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6030 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3428,(R (R Z6889 u74 74) u85 85),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4869 u43 43) u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1438 84),(R Z5497 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2518 57),(R Z6244 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,(R Z7078 u74 74),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5021 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5650,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2827 63),(R Z6464 u85 85),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4248,(R (R Z7502 u28 28) u85 85),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4539 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1004 84),Z5327,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z5812 u43 43) u107 107) u117 117),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3197 126),Z6760,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z294,(R Z4778 u76 76),Z294,Z294⟩,⟨Z1206,(R (R (R Z5434 u43 43) u91 91) u107 107),Z1206,Z1206⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6094 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3498,(R Z6921 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z493,(R Z4901 u76 76),Z493,Z493⟩,⟨(R u63 Z1557 63),(R Z5525 u36 36),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2607 u116 116),(R Z6310 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z3984 u76 76),(R (R Z7131 u28 28) u74 74),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z771,Z5201,Z771,Z771⟩,⟨Z1749,(R Z5691 u36 36),Z1749,Z1749⟩,⟨(R (R Z2875 u117 117) u127 127),Z6518,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4296,(R Z7593 u28 28),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4602 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1041,(R (R Z5359 u36 36) u117 117),Z1041,Z1041⟩,⟨(R u71 Z2016 71),(R Z5853 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3323,Z6809,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2346 u77 77) u110 110),(R (R Z6132 u28 28) u74 74),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3610,Z6983,Z3610,Z3610⟩⟩,⟨⟨Z557,Z4949,Z557,Z557⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5577 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2657,(R Z6364 u28 28),Z2657,Z2657⟩,⟨(R Z4030 u76 76),(R Z7248 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R Z806 u76 76),Z5227,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1788 u36 36),(R (R Z5718 u43 43) u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2940 57),(R Z6558 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4356 u91 91) u117 117),(R (R Z7658 u85 85) u116 116),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R Z5382 u43 43) u107 107),Z1121,Z1121⟩,⟨(R u57 Z2100 57),Z5980,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,(R (R Z6846 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4838 u36 36) u76 76),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5476 u43 43) u91 91) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2454,Z6176,Z2454,Z2454⟩,⟨Z3666,(R (R Z7053 u74 74) u77 77),Z3666,Z3666⟩⟩,⟨⟨Z654,(R Z4979 u36 36),Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5619 u43 43) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2731,Z6414,Z2731,Z2731⟩,⟨Z4104,(R (R Z7332 u77 77) u85 85),Z4104,Z4104⟩⟩,⟨⟨Z881,Z5272,Z881,Z881⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5753 u43 43) u107 107),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2959 121),(R Z6622 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4407 u117 117),(R (R Z7746 u28 28) u116 116),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4478 u36 36) u43 43) u107 107),(R Z7851 u116 116),(R u1 Z10 1)⟩,⟨(R Z940 u20 20),(R Z5308 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1921 u117 117),(R (R Z5797 u43 43) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3079,(R Z6719 u85 85),Z3079,Z3079⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4736 u76 76) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5420 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,Z6044,Z2254,Z2254⟩,⟨Z3445,(R Z6893 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1459,(R Z5506 u91 91),Z1459,Z1459⟩,⟨(R u121 Z2541 121),(R Z6260 u77 77),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3794,(R (R Z7085 u28 28) u74 74),Z3794,Z3794⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5027 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1730,(R Z5666 u36 36),Z1730,Z1730⟩,⟨(R u63 Z2833 63),(R (R Z6486 u85 85) u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4264,(R Z7520 u116 116),Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4548,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1013 84),(R Z5336 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5819 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u63 Z3229 63),(R Z6771 u77 77),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z298,(R Z4788 u76 76),Z298,Z298⟩,⟨(R u84 Z1213 84),(R (R Z5439 u91 91) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2294 u76 76),(R (R Z6108 u74 74) u77 77),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3505,(R Z6934 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4928 u43 43) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1564,Z5540,Z1564,Z1564⟩,⟨Z2613,Z6324,Z2613,Z2613⟩,⟨(R Z4000 u76 76),(R Z7141 u74 74),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z779,(R Z5209 u91 91),Z779,Z779⟩,⟨Z1753,(R Z5696 u36 36),Z1753,Z1753⟩,⟨(R u40 Z2884 40),(R Z6528 u116 116),(R u40 Z2884 40),(R u40 Z2884 40)⟩,⟨(R Z4316 u91 91),Z7602,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4610 u43 43) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R (R Z5364 u43 43) u107 107),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R Z5863 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3327,Z6817,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4808 u76 76) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5462 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2405,(R Z6140 u74 74),Z2405,Z2405⟩,⟨Z3635,(R Z6995 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4955 u91 91),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5584,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),Z6380,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4056,(R (R Z7255 u28 28) u116 116),Z4056,Z4056⟩⟩,⟨⟨Z811,Z5239,Z811,Z811⟩,⟨Z1794,(R (R Z5722 u43 43) u107 107),Z1794,Z1794⟩,⟨(R u57 Z2947 57),(R Z6568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4363 u91 91),(R (R Z7695 u28 28) u116 116),(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R (R Z5386 u43 43) u107 107) u117 117),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u121 Z2119 121),(R Z5990 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z6853,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4847 u36 36) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5481 u91 91),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u40 Z2472 40),Z6190,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3690,(R (R Z7057 u74 74) u77 77),Z3690,Z3690⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4986,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),(R (R Z5623 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6424,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4192,(R (R Z7358 u28 28) u77 77),Z4192,Z4192⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5278 u43 43) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5757 u43 43) u107 107) u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2963 121),(R Z6646 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4416,(R Z7753 u28 28),Z4416,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4494 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),(R Z5316 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u40 Z1925 40),(R (R Z5802 u43 43) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6728,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z265,(R Z4745 u76 76),Z265,Z265⟩,⟨Z1182,(R Z5425 u91 91),Z1182,Z1182⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6054 u85 85),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3469,(R Z6898 u74 74),Z3469,Z3469⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R Z4884 u76 76),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5514,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2560,(R Z6284 u77 77),Z2560,Z2560⟩,⟨Z3821,(R Z7104 u74 74),Z3821,Z3821⟩⟩,⟨⟨(R u71 Z740 71),Z5042,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1736 u36 36),(R (R (R Z5673 u36 36) u43 43) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2842 63),(R Z6496 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4276,(R (R Z7568 u28 28) u85 85),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5343 u43 43) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5829,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z6783 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4793 u76 76),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z1221 84),(R (R (R (R Z5445 u36 36) u43 43) u91 91) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,(R Z6116 u74 74),Z2310,Z2310⟩,⟨Z3521,Z6950,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4939,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u63 Z1571 63),(R (R Z5553 u43 43) u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2625,(R Z6344 u116 116),Z2625,Z2625⟩,⟨(R Z4012 u76 76),(R Z7185 u77 77),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨Z787,(R Z5215 u91 91),Z787,Z787⟩,⟨Z1757,(R (R Z5702 u36 36) u117 117),Z1757,Z1757⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6536 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R Z4332 u91 91),(R (R Z7633 u28 28) u85 85),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4614 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R (R Z5373 u43 43) u107 107),Z1082,Z1082⟩,⟨(R u40 Z2044 40),Z5956,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3353,(R Z6823 u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4817 u43 43) u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),(R Z5467 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2423 u43 43),(R Z6154 u74 74),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3644,Z7003,Z3644,Z3644⟩⟩,⟨⟨Z615,(R Z4960 u91 91),Z615,Z615⟩,⟨Z1637,(R Z5596 u36 36),Z1637,Z1637⟩,⟨Z2665,(R Z6396 u116 116),Z2665,Z2665⟩,⟨Z4072,(R Z7298 u77 77),Z4072,Z4072⟩⟩,⟨⟨(R u1 Z825 1),(R Z5251 u36 36),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,Z5738,Z1814,Z1814⟩,⟨(R u121 Z2951 121),Z6592,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4376 u36 36),Z7729,(R Z4376 u36 36),(R Z4376 u36 36)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4680 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),Z5392,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6002,Z2136,Z2136⟩,⟨Z3412,Z6868,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z362 71),(R Z4860 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5488 u91 91),Z1358,Z1358⟩,⟨(R (R Z2503 u110 110) u128 128),Z6204,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3696,(R (R Z7062 u74 74) u77 77),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R Z4997 u36 36),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z5629,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2812 126),(R Z6442 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4215,(R Z7413 u28 28),Z4215,Z4215⟩⟩,⟨⟨Z899,(R (R Z5283 u43 43) u107 107),Z899,Z899⟩,⟨Z1877,Z5763,Z1877,Z1877⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6664,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4434 u43 43) u107 107),(R Z7765 u28 28),(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z998 84),(R Z5321 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z5807 u43 43) u107 107) u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z3120 u128 128),(R Z6752 u85 85),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z270,(R Z4768 u76 76),Z270,Z270⟩,⟨Z1197,(R Z5429 u91 91),Z1197,Z1197⟩,⟨Z2280,Z6068,Z2280,Z2280⟩,⟨Z3475,(R Z6917 u77 77),Z3475,Z3475⟩⟩,⟨⟨Z456,(R Z4895 u76 76),Z456,Z456⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5519,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6298,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3866,(R (R Z7112 u74 74) u85 85),Z3866,Z3866⟩⟩,⟨⟨(R Z754 u77 77),Z5195,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1741,(R (R (R Z5677 u36 36) u43 43) u107 107),Z1741,Z1741⟩,⟨Z2858,Z6506,Z2858,Z2858⟩,⟨Z4284,(R Z7588 u28 28),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4590 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R Z5353 u36 36),Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z5844,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4799 u76 76) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1227 84),(R (R (R Z5450 u36 36) u91 91) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6124 u74 74) u85 85),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3547,(R (R Z6972 u28 28) u85 85),Z3547,Z3547⟩⟩,⟨⟨Z550,Z4945,Z550,Z550⟩,⟨(R Z1600 u91 91),Z5561,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2651,(R Z6356 u85 85),Z2651,Z2651⟩,⟨(R Z4020 u76 76),Z7199,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨Z799,Z5222,Z799,Z799⟩,⟨Z1762,Z5710,Z1762,Z1762⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6546 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4345 u91 91),(R (R Z7648 u28 28) u85 85),(R Z4345 u91 91),(R Z4345 u91 91)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4628,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5377,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5968 u77 77),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z3372,Z6833,Z3372,Z3372⟩⟩,⟨⟨Z334,(R (R (R Z4829 u43 43) u76 76) u107 107),Z334,Z334⟩,⟨(R Z1282 u91 91),(R Z5471 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6164 u74 74) u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3651,(R (R Z7041 u74 74) u85 85),Z3651,Z3651⟩⟩,⟨⟨Z623,Z4966,Z623,Z623⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5608 u43 43) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2677,Z6406,Z2677,Z2677⟩,⟨(R (R Z4088 u43 43) u107 107),(R Z7309 u77 77),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z840 65),Z5266,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,Z5744,Z1846,Z1846⟩,⟨(R u121 Z2955 121),Z6604,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4396,(R (R Z7739 u28 28) u116 116),Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4696 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1143 7),(R Z5399 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6014,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3420,(R (R Z6885 u74 74) u77 77),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4864 u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5492 u91 91),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2507,(R Z6228 u116 116),Z2507,Z2507⟩,⟨Z3729,(R (R Z7072 u28 28) u74 74),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z707 7),Z5016,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5639 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2818 126),(R Z6450 u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4239 u117 117),(R Z7450 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u84 Z905 84),Z5295,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,Z5777,Z1893,Z1893⟩,⟨(R u57 Z3020 57),(R Z6694 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4452,(R Z7785 u116 116),Z4452,Z4452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4472 u36 36),Z7841,(R u1 Z6 1)⟩,⟨Z917,Z5304,Z917,Z917⟩,⟨Z1902,(R (R Z5793 u43 43) u107 107),Z1902,Z1902⟩,⟨(R u121 Z3046 121),(R Z6713 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4724,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z5415,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6032 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3430,(R Z6890 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4870 u43 43) u76 76) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5499 u91 91) u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u57 Z2524 57),(R (R Z6248 u77 77) u85 85),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3756,(R Z7079 u74 74),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5022 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z5656 u36 36),Z1706,Z1706⟩,⟨Z2829,(R Z6468 u85 85),Z2829,Z2829⟩,⟨(R Z4253 u91 91),(R Z7503 u85 85),(R Z4253 u91 91),(R Z4253 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4540 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1007 84),(R Z5328 u36 36),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5814 u43 43) u107 107),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3204 126),Z6761,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z295,(R Z4779 u76 76),Z295,Z295⟩,⟨(R Z1207 u20 20),(R Z5435 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6100,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3500,(R Z6923 u77 77),Z3500,Z3500⟩⟩,⟨⟨Z496,Z4921,Z496,Z496⟩,⟨(R u63 Z1560 63),(R Z5527 u36 36),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2608 u116 116),(R Z6312 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z3988 u76 76),(R (R Z7133 u28 28) u74 74),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨Z774,Z5202,Z774,Z774⟩,⟨Z1750,(R Z5693 u36 36),Z1750,Z1750⟩,⟨(R Z2876 u127 127),Z6522,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4300 u117 117),(R Z7594 u28 28),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4604 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5360 u36 36),Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z5854,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3324,Z6811,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4805 u76 76) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z5456 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2347 u77 77),(R Z6134 u74 74),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3613,(R Z6990 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z559,Z4950,Z559,Z559⟩,⟨(R (R Z1605 u91 91) u127 127),Z5578,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2658,Z6368,Z2658,Z2658⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7251 u28 28),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨(R Z807 u76 76),(R Z5231 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z5719 u43 43) u107 107),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u57 Z2941 57),(R Z6560 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4359 u91 91),(R Z7672 u85 85),(R Z4359 u91 91),(R Z4359 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4652,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5383 u43 43) u107 107),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u57 Z2102 57),(R Z5984 u85 85),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3380,Z6848,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4840 u36 36) u43 43) u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u40 Z2459 40),Z6180,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3668,(R (R Z7054 u74 74) u77 77),Z3668,Z3668⟩⟩,⟨⟨Z657,(R (R Z4982 u43 43) u107 107),Z657,Z657⟩,⟨Z1659,(R (R Z5620 u43 43) u107 107),Z1659,Z1659⟩,⟨Z2735,Z6416,Z2735,Z2735⟩,⟨(R Z4108 u117 117),(R (R Z7334 u77 77) u85 85),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z882,(R Z5273 u117 117),Z882,Z882⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5754 u43 43) u107 107),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2960 121),Z6628,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4408 u117 117),(R Z7750 u28 28),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4480 u36 36) u43 43) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z941 u20 20),Z5310,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1922 u117 117),(R (R (R Z5798 u43 43) u107 107) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6722,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4738 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5422 u43 43) u91 91) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,Z6046,Z2255,Z2255⟩,⟨Z3446,(R Z6894 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z405 1),(R Z4876 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,(R Z5509 u36 36),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R Z6264 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3795,(R (R Z7095 u74 74) u85 85),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z725 7),Z5036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1731,(R Z5667 u36 36),Z1731,Z1731⟩,⟨(R u63 Z2836 63),(R (R Z6488 u85 85) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4266 u36 36),(R (R Z7529 u28 28) u116 116),(R Z4266 u36 36),(R Z4266 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4554 u43 43) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),Z5338,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,Z5820,Z1977,Z1977⟩,⟨(R u63 Z3230 63),(R Z6772 u77 77),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4790 u43 43) u76 76) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1215 84),(R Z5441 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2295,(R Z6110 u74 74),Z2295,Z2295⟩,⟨Z3506,Z6937,Z3506,Z3506⟩⟩,⟨⟨(R Z519 u43 43),Z4935,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u63 Z1566 63),Z5549,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2619,Z6328,Z2619,Z2619⟩,⟨(R (R Z4002 u36 36) u76 76),(R Z7173 u77 77),(R (R Z4002 u36 36) u76 76),(R (R Z4002 u36 36) u76 76)⟩⟩,⟨⟨Z780,(R (R Z5210 u36 36) u91 91),Z780,Z780⟩,⟨Z1754,(R (R Z5698 u36 36) u117 117),Z1754,Z1754⟩,⟨Z2885,Z6530,Z2885,Z2885⟩,⟨(R Z4320 u91 91),Z7612,(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4611 u43 43) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5366,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5864 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,(R Z6820 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4810 u76 76) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u63 Z2409 63),(R Z6142 u74 74),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3637,(R Z6997 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z605,(R Z4956 u91 91),Z605,Z605⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5588 u36 36),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2662 u116 116),Z6386,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4060,Z7262,Z4060,Z4060⟩⟩,⟨⟨(R u1 Z814 1),Z5241,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R (R Z5723 u43 43) u107 107),Z1797,Z1797⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6572,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R Z4364 u91 91),(R Z7696 u28 28),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨Z141,Z4664,Z141,Z141⟩,⟨(R Z1128 u94 94),(R (R Z5387 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5992 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,Z6855,Z3386,Z3386⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z4850 u43 43) u76 76) u107 107),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5482 u91 91),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6192,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3691,(R (R (R Z7058 u28 28) u74 74) u77 77),Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4987 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1674 1),Z5625,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6428,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4200,(R Z7363 u77 77),Z4200,Z4200⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5280 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R (R Z5758 u43 43) u107 107),Z1871,Z1871⟩,⟨(R u121 Z2964 121),(R Z6648 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4422 u36 36),(R Z7755 u28 28),(R Z4422 u36 36),(R Z4422 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4496 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),(R Z5317 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1928 40),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3107,(R (R Z6738 u28 28) u74 74),Z3107,Z3107⟩⟩,⟨⟨Z267,(R Z4746 u76 76),Z267,Z267⟩,⟨Z1184,(R Z5426 u91 91),Z1184,Z1184⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6056 u85 85),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3470,(R (R Z6899 u74 74) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z446,(R Z4886 u76 76),Z446,Z446⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5515,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2564,(R (R Z6288 u77 77) u116 116),Z2564,Z2564⟩,⟨Z3823,(R (R Z7107 u74 74) u85 85),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z748 71),(R Z5052 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1738 u36 36),(R (R (R Z5674 u36 36) u43 43) u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u63 Z2843 63),Z6498,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R (R Z4278 u43 43) u107 107),(R Z7571 u85 85),(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5345,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5832 u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z6789,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4794 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1223,(R (R Z5447 u36 36) u91 91),Z1223,Z1223⟩,⟨Z2313,(R Z6118 u74 74),Z2313,Z2313⟩,⟨Z3524,(R Z6957 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4941,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1574,(R (R Z5556 u43 43) u107 107),Z1574,Z1574⟩,⟨Z2630,Z6348,Z2630,Z2630⟩,⟨(R (R (R Z4013 u43 43) u76 76) u107 107),(R Z7192 u28 28),(R (R (R Z4013 u43 43) u76 76) u107 107),(R (R (R Z4013 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z788,(R Z5216 u91 91),Z788,Z788⟩,⟨Z1758,(R (R Z5703 u36 36) u117 117),Z1758,Z1758⟩,⟨Z2908,(R Z6538 u28 28),Z2908,Z2908⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7634 u85 85),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4615 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z5374,Z1088,Z1088⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z5958 u74 74),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z3355,(R Z6826 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4822 u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),(R Z5468 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2429,(R Z6156 u74 74),Z2429,Z2429⟩,⟨Z3645,(R Z7034 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z618,(R (R Z4962 u91 91) u117 117),Z618,Z618⟩,⟨Z1638,(R (R Z5599 u43 43) u107 107),Z1638,Z1638⟩,⟨Z2667,Z6398,Z2667,Z2667⟩,⟨(R Z4076 u36 36),(R Z7300 u77 77),(R Z4076 u36 36),(R Z4076 u36 36)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5253 u36 36),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),Z5740,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2952 121),(R Z6596 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4380,(R Z7734 u28 28),Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4683,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),Z5395,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,Z6004,Z2140,Z2140⟩,⟨Z3413,Z6871,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z363 71),(R Z4861 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,(R Z5489 u91 91),Z1359,Z1359⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6208,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3725,(R (R Z7067 u74 74) u77 77),Z3725,Z3725⟩⟩,⟨⟨(R (R (R (R Z703 u74 74) u77 77) u94 94) u110 110),(R (R Z5012 u43 43) u107 107),(R (R (R (R Z703 u74 74) u77 77) u94 94) u110 110),(R (R (R (R Z703 u74 74) u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2813 126),(R Z6444 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z7428 u85 85),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z901 84),Z5285,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,Z5765,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6666 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R (R Z4436 u43 43) u107 107),(R (R Z7766 u28 28) u116 116),(R (R Z4436 u43 43) u107 107),(R (R Z4436 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),(R Z5322 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,(R (R Z5808 u43 43) u107 107),Z1957,Z1957⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6754 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z271,(R (R Z4769 u76 76) u91 91),Z271,Z271⟩,⟨Z1202,(R (R Z5431 u36 36) u91 91),Z1202,Z1202⟩,⟨Z2282,Z6076,Z2282,Z2282⟩,⟨Z3488,(R Z6918 u77 77),Z3488,Z3488⟩⟩,⟨⟨Z457,(R Z4896 u76 76),Z457,Z457⟩,⟨Z1553,(R Z5522 u36 36),Z1553,Z1553⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6300,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3868,(R (R Z7118 u28 28) u74 74),Z3868,Z3868⟩⟩,⟨⟨Z758,(R Z5196 u36 36),Z758,Z758⟩,⟨Z1743,(R (R (R Z5678 u36 36) u43 43) u107 107),Z1743,Z1743⟩,⟨(R (R Z2872 u117 117) u127 127),Z6508,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4286,(R Z7589 u28 28),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4594 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R (R Z5354 u36 36) u43 43) u107 107),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z6800,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4800 u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1228,(R (R Z5451 u36 36) u91 91),Z1228,Z1228⟩,⟨Z2332,(R Z6126 u74 74),Z2332,Z2332⟩,⟨Z3550,(R Z6973 u85 85),Z3550,Z3550⟩⟩,⟨⟨Z551,Z4946,Z551,Z551⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5562 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2652,Z6358,Z2652,Z2652⟩,⟨(R Z4024 u76 76),(R Z7217 u28 28),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨Z800,(R Z5223 u36 36),Z800,Z800⟩,⟨Z1763,Z5711,Z1763,Z1763⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6548 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4347 u91 91),(R (R (R Z7650 u28 28) u85 85) u116 116),(R Z4347 u91 91),(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4632,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5378 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R Z2056 u36 36) 40),Z5972,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨Z3373,(R Z6839 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z335 7),(R Z4831 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,(R (R (R Z5473 u43 43) u91 91) u107 107),Z1288,Z1288⟩,⟨(R Z2451 u127 127),(R Z6166 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3661,(R (R Z7043 u28 28) u74 74),Z3661,Z3661⟩⟩,⟨⟨Z625,Z4968,Z625,Z625⟩,⟨(R (R Z1655 u94 94) u128 128),Z5612,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6408,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z4092,(R (R Z7320 u77 77) u85 85),Z4092,Z4092⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z5268 u43 43) u107 107),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1848,Z5745,Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z6608,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4400,(R Z7740 u28 28),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4700,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1145 7),Z5400,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6020,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3422,(R Z6886 u74 74),Z3422,Z3422⟩⟩,⟨⟨(R Z386 u104 104),(R Z4865 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1431 84),(R Z5494 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3732,(R Z7073 u74 74),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z710 7),(R Z5017 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z5643 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2821 u117 117),(R Z6452 u85 85),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4240 u117 117),(R (R Z7451 u28 28) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u84 Z906 84),Z5296,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1894,Z5786,Z1894,Z1894⟩,⟨(R u57 Z3022 57),(R Z6704 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4456 u117 117),Z7795,(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33833 ok33833)
