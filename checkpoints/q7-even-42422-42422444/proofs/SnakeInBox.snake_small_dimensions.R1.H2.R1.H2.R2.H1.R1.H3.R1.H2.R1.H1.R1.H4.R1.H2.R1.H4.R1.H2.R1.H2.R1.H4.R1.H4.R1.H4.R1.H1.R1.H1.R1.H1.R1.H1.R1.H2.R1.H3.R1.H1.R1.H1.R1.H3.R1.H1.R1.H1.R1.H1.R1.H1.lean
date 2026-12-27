import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35646 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85769020735499) (lf 6272640672762163413028) (lf 155653)) (node (lf 125355869642884) (lf 8412697168098940895260) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062963875027648652) (lf 1026940568922259546) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905775325369) (lf 107756837699592) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1663115) (lf 112159514787912) (lf 101166882308138) (lf 1663115)) (node (lf 4228243495) (lf 94565114003500) (lf 4228243495) (lf 4228243495)) (node (lf 51133398212635) (lf 1130496975025029142) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 828755799320117260) (lf 3195157) (lf 3195157))) (node (node (lf 1220629) (lf 11543150636) (lf 130857454469230) (lf 1220629)) (node (lf 4362592303) (lf 100060390441014) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681093) (lf 1130517867088445482) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162439) (lf 127555161194516) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 125358956118106) (lf 2214846491) (lf 2214846491)) (node (lf 47833655337027) (lf 119853881704506) (lf 47833655337027) (lf 47833655337027)) (node (lf 909359) (lf 936830091722391560) (lf 909359) (lf 909359)) (node (lf 3506553) (lf 1044949472826228758) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1204359) (lf 94567328710700) (lf 972878685588357156) (lf 1204359)) (node (lf 1035927981061849222) (lf 4832264232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 137999446966280) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 15570026504) (lf 2105533) (lf 2105533))) (node (node (lf 7527046280383705464964) (lf 123151745466379) (lf 130854233178222) (lf 7527046280383705464964)) (node (lf 100067571941522) (lf 94565114232876) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869853) (lf 138000521707546) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 101164465569804) (lf 3522845) (lf 3522845))) (node (node (lf 819742003734659206) (lf 868404) (lf 936856480941473860) (lf 819742003734659206)) (node (lf 175926223028256) (lf 9150449851752004452406) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 138002266783818) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342673) (lf 1044949472692011028) (lf 3342673) (lf 3342673))) (node (node (lf 855771900802187414) (lf 918820090991149084) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 48933166948361) (lf 1026926275271098432) (lf 48933166948361) (lf 48933166948361)) (node (lf 24696963152) (lf 855768595756695560) (lf 24696963152) (lf 24696963152)) (node (lf 3506559) (lf 765696603746287642) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483134469) (lf 5771788299) (lf 972867685774458916) (lf 2483134469)) (node (lf 94569476931722) (lf 1026926274868150312) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 1130484879725854732) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 666609716973174796) (lf 3195139) (lf 3195139))) (node (node (lf 927828394321723526) (lf 1117012563684425818) (lf 127557845778520) (lf 927828394321723526)) (node (lf 101717107859607) (lf 1026920777309929524) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600517712) (lf 1130511269347491872) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 828744804740546580) (lf 3375405) (lf 3375405))) (node (node (lf 8043492070650799079562) (lf 868410) (lf 1044953874765119568) (lf 8043492070650799079562)) (node (lf 7121298999747529801888) (lf 1116992771199778870) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16644907236) (lf 1130534361507938372) (lf 16644907236) (lf 16644907236)) (node (lf 3490145) (lf 7969732112650693017622) (lf 3490145) (lf 3490145))) (node (node (lf 8265006124671624773776) (lf 7527091322972686172188) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410416439491) (lf 119853881704520) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056419) (lf 936838887815544840) (lf 2056419) (lf 2056419)) (node (lf 1105978) (lf 127553684160538) (lf 1105978) (lf 1105978)))) (node (node (node (lf 581639) (lf 9328721978) (lf 972878685722574886) (lf 581639)) (node (lf 103915728511141) (lf 123152416636968) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106488855) (lf 1130485979774369812) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 7453178237092054122508) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 126454307012636) (lf 111063023042630) (lf 1812111379)) (node (lf 16644571321) (lf 981896874993221684) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 1130496976098770982) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 720657310548230164) (lf 3506491) (lf 3506491))) (node (node (lf 88521223397525) (lf 15435874376) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 119852807815226) (lf 15235326147) (lf 15235326147)) (node (lf 893005) (lf 138004682096734) (lf 893005) (lf 893005)) (node (lf 3539307) (lf 936849887629803542) (lf 3539307) (lf 3539307))) (node (node (lf 12013887651) (lf 1008892084880998428) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140365) (lf 8412724216084984234060) (lf 51132727140365) (lf 51132727140365)) (node (lf 974903) (lf 111062486171656) (lf 974903) (lf 974903)) (node (lf 15301927012) (lf 882806692772347936) (lf 15301927012) (lf 15301927012))))) (node (node (node (node (lf 286731) (lf 105557411561483) (lf 7453250307880231714852) (lf 286731)) (node (lf 30239724216359) (lf 9150593952646429409308) (lf 30239724216359) (lf 30239724216359)) (node (lf 6376005711) (lf 1026943867457142880) (lf 6376005711) (lf 6376005711)) (node (lf 136904835801273) (lf 107758448312328) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 80999653353768227677749252) (lf 9328836680) (lf 855785095679164458) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 94563771940908) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765570287955625001034) (lf 1130511268676403222) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 765688908775505932) (lf 3211543) (lf 3211543))) (node (node (lf 85771907383428) (lf 119858310889516) (lf 127556100079678) (lf 85771907383428)) (node (lf 4228341807) (lf 1008906378532044854) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 16845832368) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293511) (lf 936849887495585812) (lf 3293511) (lf 3293511))) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 125351439925306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960495) (lf 747680004065902600) (lf 7449960495) (lf 7449960495)) (node (lf 3375485) (lf 7231844337501482516506) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335435) (lf 1008900883859898412) (lf 7969849213937586257956) (lf 1335435)) (node (lf 162730472685604) (lf 125351036878888) (lf 162730472685604) (lf 162730472685604)) (node (lf 6510223433) (lf 16845766664) (lf 6510223433) (lf 6510223433)) (node (lf 7986864191) (lf 5903624713299868942348) (lf 7986864191) (lf 7986864191))) (node (node (lf 385041) (lf 126450683002891) (lf 936856486444400708) (lf 385041)) (node (lf 1387172460461588500) (lf 981879283881033772) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690034775) (lf 137999044624410) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 101164465766412) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 12214403126) (lf 127556502929476) (lf 50031738724379)) (node (lf 106115691389105) (lf 1008906378532159542) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 138004682702958) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342681) (lf 6125012669280108625942) (lf 3342681) (lf 3342681))) (node (node (lf 10625612834976808796176) (lf 774704901304713244) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12101460473106039078920) (lf 1026932871938015304) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 958547) (lf 101165807435784) (lf 958547) (lf 958547)) (node (lf 9060401163) (lf 972874286870757402) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 4630814725) (lf 125353654517812) (lf 1071984265669754916) (lf 4630814725)) (node (lf 59926403964965) (lf 1008918473160097832) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698569923) (lf 1130493675819008012) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 792716007184711692) (lf 3260675) (lf 3260675))) (node (node (lf 5435957261) (lf 136347495776267) (lf 936853188446388286) (lf 5435957261)) (node (lf 105015642742935) (lf 123151745237044) (lf 105015642742935) (lf 105015642742935)) (node (lf 12986944727638820388896) (lf 137999447474208) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 6125012668180596998164) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 12885606464) (lf 1286173) (lf 1286173)) (node (lf 9445602264933327044768) (lf 8486511180285328752694) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61030076604459) (lf 16846225478) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 747680006213517334) (lf 3424613) (lf 3424613))) (node (node (lf 2617548835) (lf 918820090991296540) (lf 2617548835) (lf 2617548835)) (node (lf 981896882577490058) (lf 123152416637000) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 101166210138120) (lf 1859763) (lf 1859763)) (node (lf 1105992) (lf 738678304516898848) (lf 1105992) (lf 1105992)))) (node (node (node (lf 40134926016521) (lf 119856096297018) (lf 1044939578295173158) (lf 40134926016521)) (node (lf 130304007577741) (lf 918828887084269612) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 1130496974890811412) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 6125039685380314759180) (lf 3195149) (lf 3195149))) (node (node (lf 3422773267) (lf 426024) (lf 15570763846) (lf 3422773267)) (node (lf 1414164371814629402) (lf 112157300195380) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 7674584206371291693076) (lf 3309887) (lf 3309887))) (node (node (lf 103914386186389) (lf 119860458373196) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530236715075) (lf 981896874993221690) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315497005) (lf 96766418583560) (lf 7315497005) (lf 7315497005)) (node (lf 3441009) (lf 1071957876451164182) (lf 3441009) (lf 3441009))) (node (node (lf 29139809902627) (lf 1116978477548503068) (lf 29139809902627) (lf 29139809902627)) (node (lf 114912724082885) (lf 1026932872340865100) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130791) (lf 15570698248) (lf 16712130791) (lf 16712130791)) (node (lf 15436177510) (lf 101165807943712) (lf 15436177510) (lf 15436177510))))) (node (node (node (node (lf 548899) (lf 123154362794024) (lf 96768029671460) (lf 548899)) (node (lf 88858040197222780681601030) (lf 864785690750451752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 16845283398) (lf 7449731147) (lf 7449731147)) (node (lf 1153058409375531192) (lf 6308806664) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 95118293082253) (lf 981896878281670732) (lf 127555698245674) (lf 95118293082253)) (node (lf 12886352016) (lf 8043699245025388494892) (lf 12886352016) (lf 12886352016)) (node (lf 12765570287405265141786) (lf 137998776385558) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 96766419058700) (lf 3326231) (lf 3326231))) (node (node (lf 10256632915856606773254) (lf 136350985551916) (lf 127556100276286) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 1116992771199549494) (lf 106115691372703) (lf 106115691372703)) (node (lf 1062975421309026468) (lf 138002266718282) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195211) (lf 882786897133862932) (lf 3195211) (lf 3195211))) (node (node (lf 6375596055) (lf 15301689444) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 981890277923422272) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040902862) (lf 82468069883912) (lf 16040902862) (lf 16040902862)) (node (lf 3473789) (lf 738675005982015514) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597603) (lf 100064886702132) (lf 936838887815823396) (lf 1597603)) (node (lf 58827026571307) (lf 918834384642424872) (lf 58827026571307) (lf 58827026571307)) (node (lf 123709085556881) (lf 16844898312) (lf 123709085556881) (lf 123709085556881)) (node (lf 210014640652350) (lf 792714907673067532) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1187975) (lf 1008926169741606923) (lf 118759067680838) (lf 1187975)) (node (lf 65424633159703) (lf 1008900881645305900) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087639) (lf 138004279803930) (lf 6376087639) (lf 6376087639)) (node (lf 3227943) (lf 909804095509413900) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 12214681654) (lf 114355518177350) (lf 85231410240267290920763402)) (node (lf 141300197744817) (lf 918834385313693750) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071984270166999206) (lf 1130517868430622782) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473755) (lf 693636812295585814) (lf 3473755) (lf 3473755))) (node (node (lf 123705863954589) (lf 8412490002516081475612) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979623499) (lf 119852807929928) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 936836688792256520) (lf 811091) (lf 811091)) (node (lf 1138728) (lf 909828290133966874) (lf 1138728) (lf 1138728)))) (node (node (node (lf 11074183301) (lf 100064886734902) (lf 936845490657034278) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 126450683002920) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14161584277) (lf 138001058463756) (lf 14161584277) (lf 14161584277)) (node (lf 3350935) (lf 1044917586317459468) (lf 3350935) (lf 3350935))) (node (node (lf 10805715085) (lf 100066027552796) (lf 1071961177267748926) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 105560230330420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345375905) (lf 138000521789476) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 7674539170375017906196) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 126456722931776) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 105557948629050) (lf 5033730115) (lf 5033730115)) (node (lf 13355938164705535279146) (lf 1130534361910591562) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408231) (lf 882802294054748182) (lf 3408231) (lf 3408231))) (node (node (lf 6644129827) (lf 85769020981276) (lf 6644129827) (lf 6644129827)) (node (lf 51132727140427) (lf 981896874993303628) (lf 51132727140427) (lf 51132727140427)) (node (lf 958565) (lf 972868784883023880) (lf 958565) (lf 958565)) (node (lf 1106006) (lf 747685503771656224) (lf 1106006) (lf 1106006)))) (node (node (node (lf 1138699) (lf 9329000506) (lf 936839987327451174) (lf 1138699)) (node (lf 8707709976289488486564) (lf 819749695013699628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769417) (lf 137998641971220) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 7674566187574735667212) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 13690830888) (lf 127556906319946) (lf 12013707411)) (node (lf 12953559197) (lf 1026940568519524404) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 137999850127398) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 747678906701889556) (lf 3440961) (lf 3440961))) (node (node (lf 103914654638221) (lf 136353133035596) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931139) (lf 112157300195386) (lf 13758931139) (lf 13758931139)) (node (lf 130307430383788) (lf 675621309442588680) (lf 130307430383788) (lf 130307430383788)) (node (lf 3359091) (lf 7969876227838769135638) (lf 3359091) (lf 3359091))) (node (node (lf 55528894341157) (lf 8412634117704157593628) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 1035947767908483158) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583256) (lf 111063023042568) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 85765396856843) (lf 936836688792567840) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 1204357) (lf 94567328546860) (lf 882806693040783396) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1008900880973791272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 137998104625160) (lf 14027448523) (lf 14027448523)) (node (lf 2105595) (lf 114355518177288) (lf 2105595) (lf 2105595))) (node (node (lf 112711552835717) (lf 112159515033676) (lf 114361558761552) (lf 112711552835717)) (node (lf 3557187603) (lf 918828889097732140) (lf 3557187603) (lf 3557187603)) (node (lf 137453651968154) (lf 1130493676758532122) (lf 137453651968154) (lf 137453651968154)) (node (lf 3277083) (lf 96766419255308) (lf 3277083) (lf 3277083))) (node (node (lf 819742003734659206) (lf 14630469684) (lf 107758448328772) (lf 819742003734659206)) (node (lf 105565935550622) (lf 8043645207327418089526) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808136231) (lf 16846225584) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 127553281507348) (lf 3457357) (lf 3457357))) (node (node (lf 12819112095) (lf 16643981418) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 8486421113790339317824) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976913) (lf 127553415331848) (lf 7449976913) (lf 7449976913)) (node (lf 3383707) (lf 7969741122048971030554) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 105562444922932) (lf 1044946175230820388) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 4832313384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 16845094920) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 666609715362562060) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695883) (lf 119853881704455) (lf 972891880533196880) (lf 1695883)) (node (lf 101717107957927) (lf 918834384642424884) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690018385) (lf 1130496975696117792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 127552744636428) (lf 3195179) (lf 3195179))) (node (node (lf 87421711769747) (lf 704570) (lf 15570026566) (lf 87421711769747)) (node (lf 106115288670369) (lf 918834386655871030) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835916005) (lf 1130534361105285182) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 720658408449245206) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 981870486713958428) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291233317385855918090) (lf 7114244168) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 96768029392904) (lf 2056439) (lf 2056439)) (node (lf 1105972) (lf 882790194058133530) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1105927) (lf 1008906381418037302) (lf 882806693175001126) (lf 1105927)) (node (lf 130304007577771) (lf 119853881704488) (lf 130304007577771) (lf 130304007577771)) (node (lf 14094467220) (lf 1130514566540247052) (lf 14094467220) (lf 14094467220)) (node (lf 3383707) (lf 828747003226963980) (lf 3383707) (lf 3383707))) (node (node (lf 14027071633) (lf 10469687324) (lf 972885284000301124) (lf 14027071633)) (node (lf 12886417590) (lf 123151745351732) (lf 12886417590) (lf 12886417590)) (node (lf 140752589553824) (lf 137999715713060) (lf 140752589553824) (lf 140752589553824)) (node (lf 3359035) (lf 828750302298767380) (lf 3359035) (lf 3359035))) (node (node (lf 51129505521685) (lf 704584) (lf 51129505521685) (lf 51129505521685)) (node (lf 5570650179) (lf 105560230330426) (lf 5570650179) (lf 5570650179)) (node (lf 7315742821) (lf 138004280246352) (lf 7315742821) (lf 7315742821)) (node (lf 3391851) (lf 96767090343958) (lf 3391851) (lf 3391851))) (node (node (lf 15235063971) (lf 864776897476165660) (lf 15235063971) (lf 15235063971)) (node (lf 51132458688525) (lf 8412697194487219961932) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147479) (lf 127554757672968) (lf 8121147479) (lf 8121147479)) (node (lf 14630838362) (lf 882802294725836832) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 614411) (lf 981890277923356683) (lf 936839988267057190) (lf 614411)) (node (lf 8707709976289488437388) (lf 819749697295401004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711950553) (lf 1130488178931875862) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 828753600296828940) (lf 3260687) (lf 3260687))) (node (node (lf 14161207443) (lf 15301640232) (lf 1071971072872398928) (lf 14161207443)) (node (lf 35738356244535) (lf 1035951066443415604) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076771388835266596) (lf 1130507971483648042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 96766955929620) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228684) (lf 15435874390) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13758931077) (lf 7114244154) (lf 13758931077) (lf 13758931077)) (node (lf 7449960527) (lf 96766955520008) (lf 7449960527) (lf 7449960527)) (node (lf 3408249) (lf 82469680889878) (lf 3408249) (lf 3408249))) (node (node (lf 94569074278532) (lf 981870486714236956) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886822541) (lf 123152416637014) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956300009) (lf 15570763784) (lf 141303956300009) (lf 141303956300009)) (node (lf 85771235688476) (lf 936836689732173856) (lf 85771235688476) (lf 85771235688476)))))) (node (node (node (node (node (lf 286725) (lf 85771235967004) (lf 828753601907441700) (lf 286725)) (node (lf 1368103) (lf 8486484144393913319452) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9150612001129799385178) (lf 1695823) (lf 1695823)) (node (lf 141303956185305) (lf 909834881834975240) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1155085) (lf 5771952135) (lf 855780697632653354) (lf 1155085)) (node (lf 7449468967) (lf 8412580083304722071596) (lf 7449468967) (lf 7449468967)) (node (lf 52232909905947) (lf 138000521674774) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 7010528436916257636364) (lf 3227925) (lf 3227925))) (node (node (lf 1243008891726479364) (lf 11543199788) (lf 882809986878046270) (lf 1243008891726479364)) (node (lf 34638576148527) (lf 918834384642457654) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307766132933) (lf 138000118562858) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211591) (lf 855785094202769428) (lf 3211591) (lf 3211591))) (node (node (lf 2214846487) (lf 14630600794) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 1117012562409111610) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960551) (lf 81370168852488) (lf 7449960551) (lf 7449960551)) (node (lf 3539321) (lf 127553415921686) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335431) (lf 94567060389932) (lf 101166076379172) (lf 1335431)) (node (lf 126456052375686) (lf 112155286732840) (lf 126456052375686) (lf 126456052375686)) (node (lf 53331750395977) (lf 137999715434504) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 130857453862920) (lf 1941693) (lf 1941693))) (node (node (lf 7527046286980976582794) (lf 123154631229526) (lf 104465416372286) (lf 7527046286980976582794)) (node (lf 1387172460461703204) (lf 8265123224305089069100) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 138001058578458) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 909828289194442764) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 16643981364) (lf 1044949475913236548) (lf 1269787)) (node (lf 21475368992) (lf 918834384642572342) (lf 21475368992) (lf 21475368992)) (node (lf 135805726957799) (lf 114361558278224) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359063) (lf 972858889681436692) (lf 3359063) (lf 3359063))) (node (node (lf 1318945) (lf 1008892084880736284) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 112155958018120) (lf 48933703852041) (lf 48933703852041)) (node (lf 24696946768) (lf 84668703784968) (lf 24696946768) (lf 24696946768)) (node (lf 3539327) (lf 7453250302382673575962) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630618117) (lf 119855827861556) (lf 1044953871812329508) (lf 4630618117)) (node (lf 11476942986) (lf 112155286896680) (lf 11476942986) (lf 11476942986)) (node (lf 1794259) (lf 1130485979237498892) (lf 1794259) (lf 1794259)) (node (lf 3219847) (lf 1044916486805815308) (lf 3219847) (lf 3219847))) (node (node (lf 1187857) (lf 123152416636939) (lf 15570698334) (lf 1187857)) (node (lf 135802102669479) (lf 4832313396) (lf 135802102669479) (lf 135802102669479)) (node (lf 12986944728738600517664) (lf 137999447277600) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 675621312663830548) (lf 3391789) (lf 3391789))) (node (node (lf 981871590655615114) (lf 16643981370) (lf 127557308235856) (lf 981871590655615114)) (node (lf 9445602264933595545776) (lf 8265123229802647207990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030211084363) (lf 138002265882694) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 1044925283570057238) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079184) (lf 8264961085922410414108) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8043708269824413548682) (lf 1117012562409111624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056403) (lf 972867685371379720) (lf 2056403) (lf 2056403)) (node (lf 475147) (lf 936833391197290522) (lf 475147) (lf 475147)))) (node (node (node (lf 1237127) (lf 112155286781963) (lf 101166210596902) (lf 1237127)) (node (lf 97318390243469) (lf 819749693805723692) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 1130488178797658132) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 7674539165976971395084) (lf 3293449) (lf 3293449))) (node (node (lf 3422724115) (lf 10469851164) (lf 114361557975110) (lf 3422724115)) (node (lf 34638576050203) (lf 1008918473160097844) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 138000521805862) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 1044923084412551188) (lf 3522875) (lf 3522875))) (node (node (lf 88521223397517) (lf 868424) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 125351037042746) (lf 14161633475) (lf 14161633475)) (node (lf 892973) (lf 666609712007053320) (lf 892973) (lf 892973)) (node (lf 3285391) (lf 972878684648833046) (lf 3285391) (lf 3285391))) (node (node (lf 15235113123) (lf 1026906483658915868) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947140) (lf 8486511192379956658252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798679) (lf 114361021104136) (lf 7986798679) (lf 7986798679)) (node (lf 15301959780) (lf 101165807747104) (lf 15301959780) (lf 15301959780))))) (node (node (node (node (lf 548875) (lf 112159246352424) (lf 101166882258980) (lf 548875)) (node (lf 56628540153895) (lf 1026906484061798428) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 1117018059967381604) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315186392) (lf 127556502716424) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 81000833945388945089052676) (lf 119856096297032) (lf 909828291207708714) (lf 81000833945388945089052676)) (node (lf 12886352044) (lf 1026915279751938092) (lf 12886352044) (lf 12886352044)) (node (lf 12765570287955625000986) (lf 137998776188950) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 101166882062348) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 123156845821996) (lf 7969930293024530235454) (lf 1237015)) (node (lf 4228341791) (lf 1026920777309962294) (lf 4228341791) (lf 4228341791)) (node (lf 1062977070778040516) (lf 138001461411902) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342663) (lf 855765297758978068) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 15033253984) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821732469624815622) (lf 126450951569466) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927759) (lf 96767089754120) (lf 7449927759) (lf 7449927759)) (node (lf 3391869) (lf 720660607472500762) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597579) (lf 1035922481624170540) (lf 882795691616272420) (lf 1597579)) (node (lf 1333088032240467976) (lf 100059450884136) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53331750363153) (lf 16845832200) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986733119) (lf 6051198665889813790732) (lf 7986733119) (lf 7986733119))) (node (node (lf 385035) (lf 7114244107) (lf 972885283463430212) (lf 385035)) (node (lf 1499191) (lf 9150566939844758159404) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 1130514567479771162) (lf 6510338139) (lf 6510338139)) (node (lf 3326241) (lf 127555697999884) (lf 3326241) (lf 3326241))) (node (node (lf 50029859659795) (lf 12214517814) (lf 127556905418822) (lf 50029859659795)) (node (lf 106115691389089) (lf 1026920777310076982) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941351) (lf 1130511271360757822) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 828747003898052630) (lf 3359067) (lf 3359067))) (node (node (lf 10625756950164884652048) (lf 7527046286976412385308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663051) (lf 1035940071326974024) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 882793492458504200) (lf 974947) (lf 974947)) (node (lf 10470088732) (lf 855785094605422618) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 10000375941) (lf 7113965579) (lf 828755801064947750) (lf 10000375941)) (node (lf 59926403964941) (lf 1026932871938015272) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569875) (lf 1130494775330652172) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 828744804203675660) (lf 3293443) (lf 3293443))) (node (node (lf 2214731785) (lf 136348770959466) (lf 972881985465417790) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 7114014772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345441489) (lf 1130534359092019232) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375413) (lf 828747003763834900) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236565) (lf 119859653066816) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602263833815416992) (lf 1008906379203444790) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 58830516477995) (lf 138004682096710) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 792727002972241942) (lf 3457381) (lf 3457381))) (node (node (lf 2885984291) (lf 981870486714007580) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 1117018059967332424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 882796790993436680) (lf 1728691) (lf 1728691)) (node (lf 589835) (lf 7969732118148251156512) (lf 589835) (lf 589835)))) (node (node (node (lf 9740061023700435124228) (lf 123154631229498) (lf 882796791127900198) (lf 9740061023700435124228)) (node (lf 103915460010125) (lf 981879282806980652) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348809) (lf 138000521658388) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 828750301761896460) (lf 3244301) (lf 3244301))) (node (node (lf 5570256915) (lf 475176) (lf 130854232637510) (lf 5570256915)) (node (lf 1414164371814563866) (lf 123151745466420) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 137999849930790) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 1044925283435839508) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 123158993305676) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530505150531) (lf 1008918473160097850) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676941) (lf 101164465094664) (lf 15906676941) (lf 15906676941)) (node (lf 3457393) (lf 855766397270605846) (lf 3457393) (lf 3457393))) (node (node (lf 29140078370853) (lf 918820091662532636) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323595) (lf 1035940071595622476) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712130743) (lf 104465953177608) (lf 16712130743) (lf 16712130743)) (node (lf 868363) (lf 127555698163744) (lf 868363) (lf 868363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229480) (lf 972874287541846052) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 94562832187432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 138002668888144) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 15569829896) (lf 2056411) (lf 2056411))) (node (node (lf 112710479126669) (lf 1008918475777507404) (lf 104465954111550) (lf 112710479126669)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 138004279771158) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 909823891147931660) (lf 3162395) (lf 3162395))) (node (node (lf 10256777031044682629126) (lf 589876) (lf 1071984267414585406) (lf 10256777031044682629126)) (node (lf 105565935550622) (lf 864791188845625398) (lf 105565935550622) (lf 105565935550622)) (node (lf 1062977070777794724) (lf 138002669371472) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3260747) (lf 909808493555925012) (lf 3260747) (lf 3260747))) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 1026926274868215872) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958094) (lf 936831191234035720) (lf 1958094) (lf 1958094)) (node (lf 3506557) (lf 1044925283838492698) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7158066364012550996100) (lf 3892740107) (lf 972867685371658276) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 981884780365135912) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159329751244) (lf 138002265882632) (lf 123159329751244) (lf 123159329751244)) (node (lf 210014640521278) (lf 828743704692031500) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302673) (lf 1008926172627337306) (lf 11811930182) (lf 1302673)) (node (lf 11437512784544503578662) (lf 1026915280154820652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 1130534358689366042) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 936825693676290060) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 12885426234) (lf 127557308121158) (lf 85232590831888008332066826)) (node (lf 106115557171377) (lf 8043699250522946633782) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108013067185963174) (lf 104461457145918) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490139) (lf 1044919786011836438) (lf 3490139) (lf 3490139))) (node (node (lf 123708011454623) (lf 774704904928591900) (lf 123708011454623) (lf 123708011454623)) (node (lf 58829979607107) (lf 123151745466440) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 972865486348091400) (lf 811059) (lf 811059)) (node (lf 11543830572) (lf 936849887898239002) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 13221666949) (lf 864791188308672523) (lf 972874287676063782) (lf 13221666949)) (node (lf 1351139264859242508) (lf 1008926169741606952) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14564237461) (lf 1130507969470382092) (lf 14564237461) (lf 14564237461)) (node (lf 3449251) (lf 6125012663782550487052) (lf 3449251) (lf 3449251))) (node (node (lf 11879456909) (lf 10469457948) (lf 107764488126532) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 112155286896692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589619408) (lf 138001058660388) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522869) (lf 693635712783958036) (lf 3522869) (lf 3522869))) (node (node (lf 51129237069845) (lf 12885770304) (lf 51129237069845) (lf 51129237069845)) (node (lf 5033746499) (lf 105558888153146) (lf 5033746499) (lf 5033746499)) (node (lf 13355929156955920744490) (lf 1130522267685158992) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424615) (lf 96767090147350) (lf 3424615) (lf 3424615))) (node (node (lf 11208532131) (lf 864776895194464284) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1008918473160179788) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 127554489204744) (lf 958517) (lf 958517)) (node (lf 704523) (lf 7969741125347505913888) (lf 704523) (lf 704523)))) (node (node (node (lf 106507) (lf 136347495383051) (lf 972868784883286054) (lf 106507)) (node (lf 8707655931444491223180) (lf 7527091331768779194412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1549291054346977352) (lf 1130514567077117972) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3162383) (lf 738667309400621068) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 704552) (lf 972891881070067792) (lf 14161191059)) (node (lf 12684992669) (lf 119853881704500) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426180) (lf 1130534359494672422) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473729) (lf 7674593213570546450452) (lf 3473729) (lf 3473729))) (node (node (lf 103914386137229) (lf 14630469718) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311491) (lf 119852807929914) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 693635708220506120) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 1044942875756363798) (lf 3391859) (lf 3391859))) (node (node (lf 88255274378863047984037892) (lf 8486421093999130017820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323589) (lf 119853881704534) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307161204) (lf 114361557975048) (lf 206716307161204) (lf 206716307161204)) (node (lf 819740903416971292) (lf 972865486348402720) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1335429) (lf 94567328596012) (lf 101166076182564) (lf 1335429)) (node (lf 127005875298467) (lf 1026915279751708712) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 137998641561608) (lf 16040730831) (lf 16040730831)) (node (lf 2056429) (lf 127557308121096) (lf 2056429) (lf 2056429))) (node (node (lf 112711552966797) (lf 119855827861590) (lf 118759605272664) (lf 112711552966797)) (node (lf 3959873587) (lf 1008900880974135340) (lf 3959873587) (lf 3959873587)) (node (lf 1126020317460381850) (lf 1130494776270176282) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326235) (lf 127555161128972) (lf 3326235) (lf 3326235))) (node (node (lf 86871553228934) (lf 15033172020) (lf 127556502732868) (lf 86871553228934)) (node (lf 12819284126) (lf 8265006136212335362102) (lf 12819284126) (lf 12819284126)) (node (lf 13208400242012121219142) (lf 138004682637422) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490125) (lf 909808494898135060) (lf 3490125) (lf 3490125))) (node (node (lf 10671579287) (lf 774704900767809564) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 918839884214009920) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317522370640) (lf 720660604922314760) (lf 202317522370640) (lf 202317522370640)) (node (lf 3408255) (lf 747682206847385626) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483101701) (lf 4832264203) (lf 7969930278730879074340) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 123151745237032) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123159329751184) (lf 15570214920) (lf 123159329751184) (lf 123159329751184)) (node (lf 17248821441) (lf 7453151215494289850380) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302663) (lf 119853881704459) (lf 114361021218896) (lf 1302663)) (node (lf 105015777091751) (lf 100061329932340) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018337) (lf 138000521756704) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 909804096851623948) (lf 3244331) (lf 3244331))) (node (node (lf 120407194837147) (lf 14630469690) (lf 1044949476315889738) (lf 120407194837147)) (node (lf 141300197695665) (lf 1008906378532274230) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638249700) (lf 138001863196740) (lf 15638249700) (lf 15638249700)) (node (lf 3375457) (lf 1044923084546768918) (lf 3375457) (lf 3375457))) (node (node (lf 864779649745649808) (lf 1008892084880834588) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291233317385788735498) (lf 136347495612488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 101166075904008) (lf 2023651) (lf 2023651)) (node (lf 1138740) (lf 1044942876024799258) (lf 1138740) (lf 1138740)))) (node (node (node (lf 73735) (lf 100064887128118) (lf 101166210400294) (lf 73735)) (node (lf 95119232770189) (lf 1117012562409111592) (lf 95119232770189) (lf 95119232770189)) (node (lf 14497120404) (lf 1130517865075179532) (lf 14497120404) (lf 14497120404)) (node (lf 3178761) (lf 7010456379322219577356) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 119857237147676) (lf 107764488323140) (lf 14027202705)) (node (lf 136352328261814) (lf 125351037042740) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214162190496) (lf 1130514568150859812) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391803) (lf 7231844334202947633172) (lf 3391803) (lf 3391803))) (node (node (lf 51129237020685) (lf 14630469704) (lf 51129237020685) (lf 51129237020685)) (node (lf 6644392003) (lf 1116998268757737530) (lf 6644392003) (lf 6644392003)) (node (lf 7315742797) (lf 1130534362313244752) (lf 7315742797) (lf 7315742797)) (node (lf 3441003) (lf 855785094336987158) (lf 3441003) (lf 3441003))) (node (node (lf 11476983971) (lf 918820090991411228) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140421) (lf 8486484170782192386124) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121147447) (lf 12349472776) (lf 8121147447) (lf 8121147447)) (node (lf 14630469643) (lf 96767761236000) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 1155211) (lf 1008911876090232843) (lf 1044949473899970598) (lf 1155211)) (node (lf 3154468903) (lf 94562832302124) (lf 3154468903) (lf 3154468903)) (node (lf 16644833497) (lf 1130491477466808342) (lf 16644833497) (lf 16644833497)) (node (lf 3293455) (lf 747674508655378444) (lf 3293455) (lf 3293455))) (node (node (lf 12013756563) (lf 15435874344) (lf 118759604600920) (lf 12013756563)) (node (lf 4362592315) (lf 1117015860944044084) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382180388) (lf 1130511270018580522) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3178821) (lf 909823891684802580) (lf 3178821) (lf 3178821))) (node (node (lf 846763051944411276) (lf 868438) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907840311429) (lf 1008926169741606970) (lf 125907840311429) (lf 125907840311429)) (node (lf 909415) (lf 101165002031112) (lf 909415) (lf 909415)) (node (lf 3424633) (lf 127553415725078) (lf 3424633) (lf 3424633))) (node (node (lf 125355869642914) (lf 1008892084881113116) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062963875027697860) (lf 8412724223781565628506) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303956299961) (lf 130854232637448) (lf 141303956299961) (lf 141303956299961)) (node (lf 85771235803164) (lf 1044949473497317408) (lf 85771235803164) (lf 85771235803164)))))) (node (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 828755800930730020) (lf 548869)) (node (lf 25841275035683) (lf 981870487788011548) (lf 25841275035683) (lf 25841275035683)) (node (lf 5436465227) (lf 1035947768177016922) (lf 5436465227) (lf 5436465227)) (node (lf 141303956185273) (lf 936856480001851400) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 24740957921293) (lf 9060401224) (lf 936845490925469738) (lf 24740957921293)) (node (lf 7449600047) (lf 864785693569187884) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 138001058545686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 765688907164893196) (lf 3277077) (lf 3277077))) (node (node (lf 10537312403) (lf 11543314476) (lf 936853181466984510) (lf 10537312403)) (node (lf 34638576148511) (lf 100061329965110) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307766132901) (lf 138004279935018) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227975) (lf 882806691967041556) (lf 3227975) (lf 3227975))) (node (node (lf 4228128799) (lf 136354072559706) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 1026943867054456890) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 127553281097736) (lf 61030076833871) (lf 61030076833871)) (node (lf 3187075) (lf 6125039693076896153626) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 981879286095626284) (lf 127555698196516) (lf 1597575)) (node (lf 1035927981061849222) (lf 119852807651368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448841) (lf 137999849668616) (lf 5436448841) (lf 5436448841)) (node (lf 140754267504828) (lf 5534689831825006821388) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 7527046286980775231620) (lf 125353386082390) (lf 972881984928546878) (lf 7527046286980775231620)) (node (lf 1387172460461703188) (lf 8412697176895033917484) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321693) (lf 1130507970409906202) (lf 6510321693) (lf 6510321693)) (node (lf 3211553) (lf 936849886958714892) (lf 3211553) (lf 3211553))) (node (node (lf 32437539397651) (lf 12214288438) (lf 972885277960503364) (lf 32437539397651)) (node (lf 106115691421881) (lf 100061330079798) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777063) (lf 138002669437008) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178841) (lf 127553281703956) (lf 3178841) (lf 3178841))) (node (node (lf 53328528777233) (lf 1026906483658653724) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101460473106039095364) (lf 981896874993221704) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974965) (lf 127553683800072) (lf 974965) (lf 974965)) (node (lf 1105931) (lf 7674611231267590848538) (lf 1105931) (lf 1105931)))) (node (node (node (lf 2483200005) (lf 123154631229492) (lf 8781623046772594769956) (lf 2483200005)) (node (lf 1417261) (lf 5771952168) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 1130488178260787212) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 8781316788803793485836) (lf 3227907) (lf 3227907))) (node (node (lf 1140957193) (lf 123154631311456) (lf 104465953243198) (lf 1140957193)) (node (lf 105015642841255) (lf 5771837492) (lf 105015642841255) (lf 105015642841255)) (node (lf 12986944728738600452128) (lf 1130514567882424352) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3440941) (lf 7674521155976508391444) (lf 3440941) (lf 3440941))) (node (node (lf 981870491076804746) (lf 12885491776) (lf 127557845106776) (lf 981870491076804746)) (node (lf 9445602264933595545760) (lf 981884781439172662) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930564976683) (lf 138002668585030) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375461) (lf 792724803948953622) (lf 3375461) (lf 3375461))) (node (node (lf 1008911880453062800) (lf 8412535038512355262492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 927853687049044106) (lf 1026943867054456904) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 127554354970632) (lf 2056371) (lf 2056371)) (node (lf 1138746) (lf 1044949473094664218) (lf 1138746) (lf 1138746)))) (node (node (node (lf 1368199) (lf 5771837451) (lf 127555698212902) (lf 1368199)) (node (lf 130304007577765) (lf 864785690750517292) (lf 130304007577765) (lf 130304007577765)) (node (lf 65426780905495) (lf 1130491477332590612) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 693631314737446924) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 136349911810076) (lf 118759604551750) (lf 1812127763)) (node (lf 32439015923739) (lf 1026932871938015284) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 138001058676774) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 792723704303091732) (lf 3244351) (lf 3244351))) (node (node (lf 103914654638235) (lf 16643981384) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235375299) (lf 7114129466) (lf 15235375299) (lf 15235375299)) (node (lf 7315693645) (lf 693631310173929480) (lf 7315693645) (lf 7315693645)) (node (lf 3375473) (lf 101165136855062) (lf 3375473) (lf 3375473))) (node (node (lf 8338730055520019054755) (lf 1035913683047874588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947084) (lf 1008918473831350348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798647) (lf 118759067680776) (lf 7986798647) (lf 7986798647)) (node (lf 15436144742) (lf 936849888300892192) (lf 15436144742) (lf 15436144742))))) (node (node (node (node (lf 286739) (lf 9060401192) (lf 855780697230000164) (lf 286739)) (node (lf 30239724199971) (lf 1035913683316555804) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302214727) (lf 137998776573974) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315186360) (lf 114354578571272) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 81000834017446539126980612) (lf 9329000520) (lf 936849888971980842) (lf 81000834017446539126980612)) (node (lf 11879678096) (lf 1035922479140896812) (lf 11879678096) (lf 11879678096)) (node (lf 12765570287955624935450) (lf 1130514567211335702) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 855780695619387404) (lf 3277079) (lf 3277079))) (node (node (lf 47832446984211) (lf 125355869110316) (lf 1044949475510583358) (lf 47832446984211)) (node (lf 4228309039) (lf 1035927976698921014) (lf 4228309039) (lf 4228309039)) (node (lf 1062977070778040484) (lf 138001864065092) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457353) (lf 882786895523250196) (lf 3457353) (lf 3457353))) (node (node (lf 6375596059) (lf 136354475212896) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 918839882200711232) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040902862) (lf 101165136265224) (lf 16040902862) (lf 16040902862)) (node (lf 3416479) (lf 7674566195271317061658) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 94567328989228) (lf 7969876235535350530084) (lf 1335443)) (node (lf 162730472669192) (lf 864791188308672552) (lf 162730472669192) (lf 162730472669192)) (node (lf 101553310987325458780586000) (lf 138001460477960) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449862207) (lf 6124985642184786214924) (lf 7449862207) (lf 7449862207))) (node (node (lf 81605370723245044590002182) (lf 9329000534) (lf 107763951452228) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 8412724198492798189612) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001999) (lf 1130517866014703642) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195173) (lf 7453340366678639755276) (lf 3195173) (lf 3195173))) (node (node (lf 50031738740763) (lf 123157516910646) (lf 1071967769371164742) (lf 50031738740763)) (node (lf 141300197744825) (lf 100062672257078) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365787996386) (lf 138001460543550) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391835) (lf 7010456384819777716246) (lf 3391835) (lf 3391835))) (node (node (lf 10625756967207516225552) (lf 8043555121041219354652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 50033081294923) (lf 112157300195400) (lf 50033081294923) (lf 50033081294923)) (node (lf 974931) (lf 87965628104712) (lf 974931) (lf 974931)) (node (lf 10470121500) (lf 882806692369694746) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 11074117765) (lf 9329000500) (lf 101166882275366) (lf 11074117765)) (node (lf 1351139264859291684) (lf 112157300195368) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14564352197) (lf 1130496974353940492) (lf 14564352197) (lf 14564352197)) (node (lf 3318163) (lf 675616914617319436) (lf 3318163) (lf 3318163))) (node (node (lf 5435957257) (lf 10469310492) (lf 104465953439806) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 1008911876090232884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622460577) (lf 1130494776941264932) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 7231817312605183361044) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236557) (lf 123158187999296) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1026920777712959542) (lf 1597507) (lf 1597507)) (node (lf 13355938164705535475786) (lf 1130517869235929162) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506533) (lf 828755799991205910) (lf 3506533) (lf 3506533))) (node (node (lf 2886000675) (lf 1008892084880883740) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 126450951569480) (lf 1679437) (lf 1679437)) (node (lf 1126035161941164210) (lf 91264163037192) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 1138760) (lf 1044925284241145888) (lf 1138760) (lf 1138760)))) (node (node (node (lf 9740205138888510980100) (lf 126452897726522) (lf 7969876236634862157862) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 1008900880973856812) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 1130507970007253012) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 7231844329804901122060) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 12885426216) (lf 936859785516154954) (lf 10134659219)) (node (lf 1414162721943142426) (lf 7114244148) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 1130514568285077542) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 792724803814735892) (lf 3375425) (lf 3375425))) (node (node (lf 88521223348365) (lf 125358016593996) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505183301) (lf 1026932871938015290) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 882782497342062600) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 855766398881218582) (lf 3482023) (lf 3482023))) (node (node (lf 55528357437477) (lf 8043699236229295472668) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082829) (lf 1008926169741606998) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781943) (lf 107764488110088) (lf 16577781943) (lf 16577781943)) (node (lf 1138794) (lf 882793492593016864) (lf 1138794) (lf 1138794))))) (node (node (node (node (lf 1106053) (lf 136348502523944) (lf 127555161325604) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 918828887084204072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 16845283422) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 127556905418760) (lf 893021) (lf 893021))) (node (node (lf 95118293049477) (lf 1008918476045942860) (lf 107764488994884) (lf 95118293049477)) (node (lf 3691421747) (lf 8412634126500250615852) (lf 3691421747) (lf 3691421747)) (node (lf 137453652033738) (lf 1130534358420930582) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195163) (lf 936845488912203788) (lf 3195163) (lf 3195163))) (node (node (lf 10256777044239291965446) (lf 13690830900) (lf 936856480001867844) (lf 10256777044239291965446)) (node (lf 12886466742) (lf 7527136373262611120182) (lf 12886466742) (lf 12886466742)) (node (lf 1892455) (lf 16845766750) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 936830091722801172) (lf 3342667) (lf 3342667))) (node (node (lf 10805829787) (lf 15435907174) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 1116998268757803072) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040902862) (lf 972859988789870600) (lf 16040902862) (lf 16040902862)) (node (lf 3539325) (lf 828753601236353050) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1089541) (lf 9328607284) (lf 127554355249188) (lf 1089541)) (node (lf 58827831894059) (lf 1008906378532012072) (lf 58827831894059) (lf 58827831894059)) (node (lf 1008921229322190992) (lf 138002668584968) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210014103650366) (lf 7010429357724455305228) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1695889) (lf 1026940571136852058) (lf 15570698310) (lf 1695889)) (node (lf 11437512784544503578646) (lf 1116987273641803820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 1130493677161185312) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 972854491232124940) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 589882) (lf 118753564753990) (lf 85232590957989897477251082)) (node (lf 106115557171361) (lf 8265060179407863906358) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108016365787996326) (lf 138001460740158) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539291) (lf 792721505414021142) (lf 3539291) (lf 3539291))) (node (node (lf 106113677893777) (lf 85766739230748) (lf 106113677893777) (lf 106113677893777)) (node (lf 99739700883462732043010058) (lf 125351037157448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 87967238717448) (lf 679987) (lf 679987)) (node (lf 11543085067) (lf 101165405290522) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 13221798021) (lf 100064886964278) (lf 127555161341990) (lf 13221798021)) (node (lf 97318390292645) (lf 1026940568519524392) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497235140) (lf 1130511268005314572) (lf 14497235140) (lf 14497235140)) (node (lf 3482023) (lf 6272586616372495335436) (lf 3482023) (lf 3482023))) (node (node (lf 14026940557) (lf 105563585773596) (lf 909834889216999492) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 5771952180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709555343520) (lf 1130507971080994852) (lf 123709555343520) (lf 123709555343520)) (node (lf 3359031) (lf 1044919785877618708) (lf 3359031) (lf 3359031))) (node (node (lf 51129237069837) (lf 136352327729216) (lf 51129237069837) (lf 51129237069837)) (node (lf 5570617411) (lf 981890277923356730) (lf 5570617411) (lf 5570617411)) (node (lf 1941613) (lf 114357061795920) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 936845489583292438) (lf 3457383) (lf 3457383))) (node (node (lf 11476967587) (lf 864776896133988380) (lf 11476967587) (lf 11476967587)) (node (lf 51132458688581) (lf 112157300277324) (lf 51132458688581) (lf 51132458688581)) (node (lf 991351) (lf 96768432095240) (lf 991351) (lf 991351)) (node (lf 1138774) (lf 1044926383752790048) (lf 1138774) (lf 1138774)))) (node (node (node (lf 221195) (lf 918839882200645643) (lf 127554489466918) (lf 221195)) (node (lf 8707709976289488486540) (lf 8264961094718503436332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1549304248956297302) (lf 137998642167828) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3211535) (lf 7674584201973245181964) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 14630469672) (lf 114361558089808) (lf 10403111059)) (node (lf 105565801250972) (lf 1117012562409111604) (lf 105565801250972) (lf 105565801250972)) (node (lf 13134604257418382426148) (lf 138000521838634) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506497) (lf 747678908312502292) (lf 3506497) (lf 3506497))) (node (node (lf 720662262378037388) (lf 15033172054) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543875) (lf 123151745466426) (lf 15369543875) (lf 15369543875)) (node (lf 7449960551) (lf 720657306387382280) (lf 7449960551) (lf 7449960551)) (node (lf 3252619) (lf 936831191234428950) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565667) (lf 918820093004709916) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724033677) (lf 1117012562409111638) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264583256) (lf 118759604551688) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 85765799510027) (lf 127554086813728) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 1597573) (lf 864785690750451723) (lf 909828290805055524) (lf 1597573)) (node (lf 100066766635142) (lf 94565113888808) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040714443) (lf 137998775795720) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 118753564753928) (lf 2056381) (lf 2056381))) (node (node (lf 6346382602072256233604) (lf 119856096297046) (lf 12349472862) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 1026915279752052780) (lf 12282388643) (lf 12282388643)) (node (lf 6510321755) (lf 765696606900404250) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 855785093665898508) (lf 3375389) (lf 3375389))) (node (node (lf 100065692762246) (lf 15301640244) (lf 1044946177378304068) (lf 100065692762246)) (node (lf 1581121) (lf 8486367065097252634678) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 138001461477438) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 7969930269934786052116) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 85765396955164) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 981890278997311552) (lf 48933703852101) (lf 48933703852101)) (node (lf 24696963180) (lf 747682203089190920) (lf 24696963180) (lf 24696963180)) (node (lf 3441023) (lf 828755800259641370) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630585349) (lf 112159514787892) (lf 936838888755429412) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 7114014760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123159329734800) (lf 16846225416) (lf 123159329734800) (lf 123159329734800)) (node (lf 3162371) (lf 7674512144379207122956) (lf 3162371) (lf 3162371))) (node (node (lf 1695879) (lf 119856096428122) (lf 127557308907600) (lf 1695879)) (node (lf 105015777091735) (lf 981884780365135924) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332689952801) (lf 138001058627616) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 5682272796012252938260) (lf 3260715) (lf 3260715))) (node (node (lf 120407060603027) (lf 15033172026) (lf 1044953874362466378) (lf 120407060603027)) (node (lf 141300197695649) (lf 1035927976699150390) (lf 141300197695649) (lf 141300197695649)) (node (lf 136355080093924) (lf 1130517868833275972) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408225) (lf 6272631657866327261206) (lf 3408225) (lf 3408225))) (node (node (lf 1008894837821505680) (lf 1026906483658752028) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410416455883) (lf 1008926169741606984) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 882795691481792520) (lf 2023635) (lf 2023635)) (node (lf 12214919222) (lf 909811792090808346) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 188423) (lf 105557411708939) (lf 909828290939273254) (lf 188423)) (node (lf 103915460059277) (lf 1026943867054456872) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232775721031) (lf 137998105296908) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 7231817308207136849932) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 123155772080156) (lf 127556503666756) (lf 1204243)) (node (lf 136352328261814) (lf 126450682888244) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 137999715909668) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 720657308937617428) (lf 3440955) (lf 3440955))) (node (node (lf 10478164982626875817996) (lf 15033172040) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624713411) (lf 112155286896698) (lf 13624713411) (lf 13624713411)) (node (lf 7315742765) (lf 16846225502) (lf 7315742765) (lf 7315742765)) (node (lf 3457387) (lf 882806692101259286) (lf 3457387) (lf 3457387))) (node (node (lf 12013854883) (lf 85767678918684) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162629) (lf 981896876067078220) (lf 59928820162629) (lf 59928820162629)) (node (lf 974951) (lf 107763951239176) (lf 974951) (lf 974951)) (node (lf 14630871130) (lf 972874287273410592) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 1269899) (lf 105560230330379) (lf 127554489663526) (lf 1269899)) (node (lf 4228243499) (lf 918828887084318764) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 1130493676490096662) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 7969741114352389636108) (lf 3326223) (lf 3326223))) (node (node (lf 14161240211) (lf 868392) (lf 127557845844056) (lf 14161240211)) (node (lf 35738356211759) (lf 136347495776308) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108474425541) (lf 138000118366250) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195205) (lf 936845489449074708) (lf 3195205) (lf 3195205))) (node (node (lf 846764701413179532) (lf 16643981398) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15369543813) (lf 1026940568519524410) (lf 15369543813) (lf 15369543813)) (node (lf 7449927727) (lf 882786895388639240) (lf 7449927727) (lf 7449927727)) (node (lf 3449251) (lf 7969930271034297679894) (lf 3449251) (lf 3449251))) (node (node (lf 125355399856260) (lf 85769021210652) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697804) (lf 1008926170412744794) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905775456473) (lf 104459913379848) (lf 136905775456473) (lf 136905775456473)) (node (lf 981870490002604060) (lf 972865486751203360) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 155659) (lf 9328558120) (lf 7010528450110397169700) (lf 155659)) (node (lf 30239321546787) (lf 1008892085552283676) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465223) (lf 1117012562409242714) (lf 5436465223) (lf 5436465223)) (node (lf 141303956054201) (lf 972885277557686280) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 42334217805837) (lf 5771952139) (lf 127555161374762) (lf 42334217805837)) (node (lf 106114751766673) (lf 918828887084433452) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 1130507970141470742) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 7453250294686092181516) (lf 3162391) (lf 3162391))) (node (node (lf 10537312389) (lf 11543429164) (lf 104459913445438) (lf 10537312389)) (node (lf 4228341815) (lf 981884780365168694) (lf 4228341815) (lf 4228341815)) (node (lf 128108474179749) (lf 1130534359763107882) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 101165002440724) (lf 3260743) (lf 3260743))) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 123152416636986) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 693636807732150280) (lf 61030076833839) (lf 61030076833839)) (node (lf 3219847) (lf 828750302701420570) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 1008900883591462956) (lf 1071957877390688292) (lf 1204363)) (node (lf 22542605918217) (lf 123151745187880) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223437) (lf 138000118136840) (lf 6510223437) (lf 6510223437)) (node (lf 7986864223) (lf 5682263784414951669772) (lf 7986864223) (lf 7986864223))) (node (node (lf 253969) (lf 125351037157387) (lf 107763951255620) (lf 253969)) (node (lf 11363716796102272647188) (lf 8486484153190006341676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241755165) (lf 1130511268944838682) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 972878683977744396) (lf 3244321) (lf 3244321))) (node (node (lf 50029725442067) (lf 105565330604086) (lf 1044953873959813188) (lf 50029725442067)) (node (lf 106115691421873) (lf 981884780365283382) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805324288167) (lf 16845832286) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277145) (lf 6051225692985136201750) (lf 3277145) (lf 3277145))) (node (node (lf 53330676293661) (lf 85769020833820) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460469257547055112) (lf 1008918473160097864) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 958563) (lf 96767760924680) (lf 958563) (lf 958563)) (node (lf 100064618266635) (lf 96767358582810) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 4630683653) (lf 125351036878859) (lf 127554355445796) (lf 4630683653)) (node (lf 24741897609229) (lf 981896874993221672) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 1130491476795719692) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 6272568601973985820684) (lf 3252619) (lf 3252619))) (node (node (lf 2214731789) (lf 125351439925259) (lf 909831590682116158) (lf 2214731789)) (node (lf 100617327796375) (lf 119852807700532) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738332016672) (lf 1130517866417356832) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457325) (lf 675621314274443284) (lf 3457325) (lf 3457325))) (node (node (lf 981871590588432522) (lf 112163071557696) (lf 1071984269159415896) (lf 981871590588432522)) (node (lf 9445602264933595480224) (lf 8412724203990356328502) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61030076801067) (lf 16845094982) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 828753600967917590) (lf 3391845) (lf 3391845))) (node (node (lf 1335331) (lf 819740901202378780) (lf 1335331) (lf 1335331)) (node (lf 981897982156300426) (lf 1035951066443415624) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 96768163627016) (lf 1859795) (lf 1859795)) (node (lf 12886007872) (lf 1044953871141240858) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 40134925950981) (lf 119852807700491) (lf 1071957877524906022) (lf 40134925950981)) (node (lf 103915728511117) (lf 94562832252972) (lf 103915728511117) (lf 103915728511117)) (node (lf 103367511432038939215151174) (lf 1130494775867523092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 8781343810401557757964) (lf 3178765) (lf 3178765))) (node (node (lf 3422740499) (lf 11543085096) (lf 12348801094) (lf 3422740499)) (node (lf 1414164371814629418) (lf 1035940071326974004) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 738671707447132180) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 13690912844) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 136347495497786) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 720652908340805640) (lf 7315693613) (lf 7315693613)) (node (lf 3408241) (lf 127555698081814) (lf 3408241) (lf 3408241))) (node (node (lf 1351717) (lf 85769021095964) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114897932) (lf 9150593979034708475980) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986667575) (lf 11811930120) (lf 7986667575) (lf 7986667575)) (node (lf 15435874315) (lf 972878685319921696) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 548883) (lf 119856096297000) (lf 882802294994272292) (lf 548883)) (node (lf 56628540203047) (lf 819749693805658152) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 138001460928574) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315055288) (lf 118753161953288) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 81000834017453136398098442) (lf 112159246434380) (lf 101166479032362) (lf 81000834017453136398098442)) (node (lf 105564995944592) (lf 918828887755554860) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765561280206010400794) (lf 1130517865746268182) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 882802293383659532) (lf 3293463) (lf 3293463))) (node (node (lf 47832447049751) (lf 11543593004) (lf 972881979425620030) (lf 47832447049751)) (node (lf 96111964126363120197550110) (lf 100062672142390) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1044961022799544484) (lf 16845766726) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490121) (lf 7674728321559367811092) (lf 3490121) (lf 3490121))) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 105558888218688) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958118) (lf 882787994900283400) (lf 1958118) (lf 1958118)) (node (lf 3441021) (lf 792723704705744922) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 1044942876695887908) (lf 1597587)) (node (lf 1400875) (lf 100060390408232) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 138001863180296) (lf 123709085573325) (lf 123709085573325)) (node (lf 210014640652382) (lf 6272559594774731063308) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1187979) (lf 136348502523990) (lf 114361021104198) (lf 1187979)) (node (lf 34638307581975) (lf 8486511174787770613804) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 137999044821018) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 882782497476739084) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 125356540198966) (lf 972891874627551302) (lf 50031738707987)) (node (lf 106115691323553) (lf 1116992771199664182) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394278) (lf 1130514569895690302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 693636810684973078) (lf 3440987) (lf 3440987))) (node (node (lf 106113677910173) (lf 8264916049926136627228) (lf 106113677910173) (lf 106113677910173)) (node (lf 50032947060803) (lf 1117004865827602504) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 909815090625380360) (lf 974899) (lf 974899)) (node (lf 1105960) (lf 101165405093914) (lf 1105960) (lf 1105960)))) (node (node (node (lf 13221601413) (lf 136347495333899) (lf 96768163889190) (lf 13221601413)) (node (lf 1351139264859291660) (lf 123151745466408) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14564352149) (lf 138000521592844) (lf 14564352149) (lf 14564352149)) (node (lf 3326211) (lf 7453160222693544607756) (lf 3326211) (lf 3326211))) (node (node (lf 5436088337) (lf 94568469331996) (lf 127556101013566) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 1026926274868150324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345441441) (lf 1130496975964553252) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424565) (lf 693635711173345300) (lf 3424565) (lf 3424565))) (node (node (lf 51129505521691) (lf 125357211287616) (lf 51129505521691) (lf 51129505521691)) (node (lf 4765294659) (lf 1116992771199942710) (lf 4765294659) (lf 4765294659)) (node (lf 13355938164705535475754) (lf 138002266046538) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539301) (lf 765694404723032086) (lf 3539301) (lf 3539301))) (node (node (lf 3422904355) (lf 1026906483658801180) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921925) (lf 136347495776328) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 936839987327189000) (lf 991349) (lf 991349)) (node (lf 13691314252) (lf 828753601639006240) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 79791760605864921497911300) (lf 7114014731) (lf 882796792738512934) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 94565113954348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 1130511268542185492) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 720652910891106316) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 589864) (lf 972888582535184458) (lf 10403094675)) (node (lf 12953559213) (lf 1008926169741606964) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 1130517866820010022) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 828753600833699860) (lf 3408193) (lf 3408193))) (node (node (lf 103914654638229) (lf 13691076684) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953832472922519257092) (lf 1035940071326974010) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906480301) (lf 127552744161288) (lf 15906480301) (lf 15906480301)) (node (lf 3539313) (lf 882787995034877974) (lf 3539313) (lf 3539313))) (node (node (lf 55528894308389) (lf 8265060165114212745244) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886871749) (lf 1026940568519524438) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 12348604424) (lf 2039929) (lf 2039929)) (node (lf 16644104312) (lf 1044942876427452448) (lf 16644104312) (lf 16644104312))))) (node (node (node (node (lf 1138821) (lf 94561490010123) (lf 855785095276511268) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 981879282806915112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 138004682154094) (lf 7449862223) (lf 7449862223)) (node (lf 208914994790492) (lf 972891874627551240) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 112710479093893) (lf 112157300195339) (lf 12349472838) (lf 112710479093893)) (node (lf 3959857203) (lf 8486421102795223040044) (lf 3959857203) (lf 3959857203)) (node (lf 137453652033690) (lf 1130491477735243802) (lf 137453652033690) (lf 137453652033690)) (node (lf 3244315) (lf 972874285931233292) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279781031942) (lf 704564) (lf 972885277557702724) (lf 84023517546408279781031942)) (node (lf 12886466718) (lf 864791189785149494) (lf 12886466718) (lf 12886466718)) (node (lf 56631493189671) (lf 15570698357) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375437) (lf 81370169262100) (lf 3375437) (lf 3375437))) (node (node (lf 10805829783) (lf 136354877866086) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 918839882871832640) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902862) (lf 82469680496648) (lf 16040902862) (lf 16040902862)) (node (lf 3359103) (lf 747682205236772890) (lf 3359103) (lf 3359103)))) (node (node (node (lf 872488965) (lf 105557411659787) (lf 7969903257133114802212) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 105557411708968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912791199888) (lf 138003205521416) (lf 114912791199888) (lf 114912791199888)) (node (lf 17249018081) (lf 7231790286609372577804) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302667) (lf 1035947770391609434) (lf 111062486335562) (lf 1302667)) (node (lf 105015777091763) (lf 100060390408244) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690051153) (lf 1130494776672829472) (lf 53332690051153) (lf 53332690051153)) (node (lf 3457321) (lf 76972122750988) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 13690830906) (lf 127557845057606) (lf 85232590957989897410068490)) (node (lf 106115557105825) (lf 8412634131997808754742) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846502) (lf 138004280098878) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211615) (lf 828750302432985110) (lf 3211615) (lf 3211615))) (node (node (lf 123705863938193) (lf 918820090991247388) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291179273090748661770) (lf 126450683002952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13651122103079349665842) (lf 127554086502408) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 11543863340) (lf 855768597904474138) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 882795696851353733) (lf 981884783653765174) (lf 855785095410728998) (lf 882795696851353733)) (node (lf 97318390292621) (lf 1035947767908483112) (lf 97318390292621) (lf 97318390292621)) (node (lf 14497235092) (lf 137998105100300) (lf 14497235092) (lf 14497235092)) (node (lf 3514795) (lf 792718206208000012) (lf 3514795) (lf 3514795))) (node (node (lf 11879587985) (lf 10469572636) (lf 936856486981271620) (lf 11879587985)) (node (lf 136902151184567) (lf 119852807815220) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589619360) (lf 1130511269615927332) (lf 140752589619360) (lf 140752589619360)) (node (lf 3424567) (lf 6125039689778361270292) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 13690830920) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 1035933474257109050) (lf 6644359235) (lf 6644359235)) (node (lf 893035) (lf 138002668699728) (lf 893035) (lf 893035)) (node (lf 3359083) (lf 972874286602321942) (lf 3359083) (lf 3359083))) (node (node (lf 12013838499) (lf 8486367050803601473564) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 8265123241897275113548) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 882798990016725000) (lf 8121147495) (lf 8121147495)) (node (lf 14630469639) (lf 101166882226208) (lf 14630469639) (lf 14630469639)))) (node (node (node (lf 352267) (lf 105558888153099) (lf 7969930279830390702118) (lf 352267)) (node (lf 8707709974640019669132) (lf 8412535047308448284716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549304248486510664) (lf 1130534358286712852) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3244303) (lf 1044925282898968588) (lf 3244303) (lf 3244303))) (node (node (lf 12013723795) (lf 15033172008) (lf 127557308973136) (lf 12013723795)) (node (lf 1564735) (lf 1026943867054456884) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 138001058709546) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522881) (lf 1044926382947483668) (lf 3522881) (lf 3522881))) (node (node (lf 846764701413228692) (lf 15301640278) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15369609413) (lf 125351037157434) (lf 15369609413) (lf 15369609413)) (node (lf 909419) (lf 747678904554258440) (lf 909419) (lf 909419)) (node (lf 3375481) (lf 972859988790263830) (lf 3375481) (lf 3375481))) (node (node (lf 125905692565637) (lf 9150503880653881835548) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 1026943867054456918) (lf 130306155323533) (lf 130306155323533)) (node (lf 206716307144792) (lf 12348801032) (lf 206716307144792) (lf 206716307144792)) (node (lf 864776894657298443) (lf 7969930276531855818784) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 1138823) (lf 864785695783780396) (lf 936849888569327652) (lf 1138823)) (node (lf 126455045701766) (lf 105557411659816) (lf 126455045701766) (lf 126455045701766)) (node (lf 130855844045002) (lf 137999044263944) (lf 130855844045002) (lf 130855844045002)) (node (lf 2105581) (lf 127557845057544) (lf 2105581) (lf 2105581))) (node (node (lf 7526974222789667537028) (lf 123154362794070) (lf 15570763952) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 1035922479141011500) (lf 12282388627) (lf 12282388627)) (node (lf 6241869901) (lf 1130496975293464602) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 882806691430170636) (lf 3473693) (lf 3473693))) (node (node (lf 100066162565254) (lf 15435874356) (lf 7969930296323065118788) (lf 100066162565254)) (node (lf 21475369022) (lf 864791191127326774) (lf 21475369022) (lf 21475369022)) (node (lf 131407277777123) (lf 16845832262) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244369) (lf 936830092662407188) (lf 3244369) (lf 3244369))) (node (node (lf 12819095703) (lf 819740897712603164) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 9150566950839874437184) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317522370640) (lf 101165404733448) (lf 202317522370640) (lf 202317522370640)) (node (lf 3473791) (lf 7231889373497756303386) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409392645) (lf 9060401204) (lf 1044949473765752868) (lf 1409392645)) (node (lf 11544125578) (lf 1008911876090232872) (lf 11544125578) (lf 11544125578)) (node (lf 1728595) (lf 138004682096648) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 7969660049559096819724) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 1117012562409111563) (lf 118759067730008) (lf 1695903)) (node (lf 135802505339063) (lf 1008906378532012084) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332555735073) (lf 1130507970812559392) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309867) (lf 792716007721582612) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 15301640250) (lf 972891875030270032) (lf 711654513434574986)) (node (lf 141300197630113) (lf 100062672371766) (lf 141300197630113) (lf 141300197630113)) (node (lf 16644907238) (lf 138001863393348) (lf 16644907238) (lf 16644907238)) (node (lf 3440993) (lf 792723704437309462) (lf 3440993) (lf 3440993))) (node (node (lf 1008911880453079196) (lf 7084369465202851627036) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410282221763) (lf 1026940568519524424) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 90164651393032) (lf 2023603) (lf 2023603)) (node (lf 12214951990) (lf 936833390257684506) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 319495) (lf 4832313355) (lf 936849888703545382) (lf 319495)) (node (lf 130303739125901) (lf 1035951066443415592) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775720983) (lf 1130534357749841932) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 693631313126834188) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 125354795368476) (lf 1071964475802632260) (lf 1543675923)) (node (lf 16644513974) (lf 136347495497780) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 1130534359360454692) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 7674566191972782178324) (lf 3473723) (lf 3473723))) (node (node (lf 10478164980977407000588) (lf 15301640264) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161584323) (lf 5771952186) (lf 14161584323) (lf 14161584323)) (node (lf 893029) (lf 130849736343646) (lf 893029) (lf 893029)) (node (lf 3506539) (lf 101165136658454) (lf 3506539) (lf 3506539))) (node (node (lf 15235080355) (lf 981870486714122268) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 9150566957436944203852) (lf 44535388872717) (lf 44535388872717)) (node (lf 974935) (lf 11811733512) (lf 974935) (lf 974935)) (node (lf 15033491552) (lf 855785095008075808) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1400971) (lf 105562445267008) (lf 1071984265803972646) (lf 1400971)) (node (lf 7449468971) (lf 981879282807029804) (lf 7449468971) (lf 7449468971)) (node (lf 52233044189211) (lf 1130494776001740822) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178773) (lf 1044926382410612748) (lf 3178773) (lf 3178773))) (node (node (lf 7748434236364146507923) (lf 16643981352) (lf 130854232637534) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 864791188308705334) (lf 4362592311) (lf 4362592311)) (node (lf 128108474425509) (lf 1130514568553513002) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342661) (lf 972874286468104212) (lf 3342661) (lf 3342661))) (node (node (lf 1302559) (lf 123159932829786) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 1035947767908483130) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909391) (lf 81368558239752) (lf 909391) (lf 909391)) (node (lf 3473785) (lf 936831192174034966) (lf 3473785) (lf 3473785))) (node (node (lf 1026915284114751620) (lf 8265123215508996046876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062962225558880396) (lf 9150593986731289870426) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905775456441) (lf 127556100014088) (lf 136905775456441) (lf 136905775456441)) (node (lf 1008892087498440732) (lf 127554087010336) (lf 1008892087498440732) (lf 1008892087498440732)))))))
set_option maxRecDepth 524288 in
private def p35646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c8b28770a4eb19643195273809a027291ed23d0d6149c60dc834aa4df06040a680ad011648ce33987850ccd47862bb8b8a8d5f10648f04651882210546a1464d8e1602b4328867c8c7f1abc35a863f0c9a196c38492328c8f191c936c677015949ae05686730cee18fc323865b0e0a48ce919806ea4d31dd4382526780be01846755265838e090a931c1cd0425478603d861323c149860b681baa4bf0d4c92ec463071d496e28c8388a4b346e492bc02d048549569028cbaa4a7105468752518a920d4c24283ba840301f4100524f8d160442926c0dd01ca47c464f524b81ca48ea924c06b0002044290cc4631a3d1c4e38992191a11491e20c80c0a433483c8f180650c3a184c15d91f50636087405b80bf033a00c40e98179079632ec6508c4f19a233d468a8d11029a121412389ac8e27019438981d32431491691f80aca47748ec05652438eea1a2a920c463190948fe345923d8eea19da91dc67924734614088523788c6349a91ac189031a3242919c005071148c603a8077193d48be03d816d239d48b63c286868e271c4c0329219a4320872915c05d0076032c914c06b244f02b48e9d1d30cb548862318116a3ef019415d821c8e27187430d807b244609c43218613003600c491080b3017e05fc050809d07960f340a48cf5005a47c403b91f71942345468880e5082e12142a483b90e2604ca912c7630d31488618d9219857634228fbd1f706360aec1648c84a3ef067c6414cd799ae308c1ca8cd88c87187430d91f70c8601ec90c91db244209c4911c1db048548868ed921b1a51487e28a838ea43b0c740d44bf783de2fda90dc32923cb0aec18a51dba432337c67991db044e30fa8edd1e523b6332c9008d1aa3cb33cc68d921b23ee190c12b8d0704f601dc02f8d61239a02b433b86470d62475c15591e4a437346c9008ccb019630fa8f2d1e50629486632191f704c6346a90bc31d05560c528f4d1e90d5d48568e68d60a4230624088520582c647ea321c643016e4852321cc5f23ee483c9008ccb018e01cc9088d07240a485405d819f033a358464a8cb3029a039402e91cd23b647cc056827b19e6087415581110d0e1a2431f86430d461a540d584ab026548568fb9215241d48168fb920f240a48568f28316a40b317c8fb920f2402332c01691f1196605349088d070c3a186c13b81d319e609ec02f8031018e476c0398613017e067c1e58d61192a35448e680e5090a4812909c7870d29484662f91f7241e480466580c723b601cc122861304aa090c66f802d006201048f88cb3029a0224333863f0d26484418b80bf033e0f2c6b08c951aa203942428132a42347dc8f2920f8c3a186c13a8279241b01fc0ea8242a4170f341f883ed1a9635046ad834f0722481c6b052098f0a1c02903c40700c2063405686730cee18fc323871d0e0a10b42548386a40b04cc056869524071e1c33a520183320cbc18b51f7a3ee34a2389c6990ec61c4a8ffc6a3035547ce072805d23e547f618b80c1063a100c0d480ad23a61a8a8fdc61323f301f40a151d1a3a2053403d8c5ea39717142dc806300ca0b448e551f79a360ca418b80b3051147d60cc832b062d47ce33986750cee18fc32186470d461a5434581ab026612a408951f1833a46e28f7c68d0ec61aca8f6c11100d647ae34391e98f0a196a8f3c7870d0147961948d28a3c701fc11f51e187da0f1a8efc64d0d6947763c68758a3ab1ad4056864d0cf5080630991d483f707ec00d8200a3b705fc3098181030632cc64a91d980fa47528ebc1cd0421475607a8146a3a71e1433951d18292052c0a68c7718be473e025809ca39b104c6a551cb81760c6a8e4c0b30635471e03291c583a608728e1c06503a6087a3b5c59d0cab19543b551c18baa18c48dfd1550be146f600e91bb806207e232cc7970cb21e263c48616a373184c8dbc07d028d46d60948cb2a2af17548ab473f88e210a439f51b385d21b6432c87770be546768ce86d8a36307740ef85cca3330bc48cc51af8bae17c28d6c5d50c6546ae3bc86cd8f1a1b32329c77b0ca61bc418f45e38bc60e1423351a98886115a8cfc617098a467c3c551a78bd618e416b860e8caf1d0432b86f5064146960e28032a347196437651a18bc218ca36ac7990da9467e3c6873ca33b1e6436546cf854a075e30b81d70d9d1cae3cc872a8e471e64391519b8efa1b3a8ccc1b5012605e28cbc56b06ee0fea8cac4790c6e182a8c9c62f0b361e5c3cc87648e7f17c421ec4c10ef61df439f4433886602d421e51918c6e18428c7c109005a07f28c6c2ef0c49462e05a80bf037946261cb8e12a30f1c1c8c2c7630d19460e05c80bd006546062af917f8ba213ec0ecc6170e92075e3be878e838b075c0ec85cc837f071405981bea2fb035c8bdc339052145e63c2871c89a3134431251779866121461c51758c7618928b9c08106ba0fa420c83c2a2e3185c18f878b0f1a1bba8b7c56f0b8645b61798624a2d7170c8b4c2f10c49459e24486170e5645963cc8788a2c7173c2f984f522c31de43a3c78d0e8d457e30b86c70eda1e428aec5c322b715bc3125159893a122a8abc5f30c6245563bb91538f321e5a8a8c0fd028117d62e785db0be9453e2228447006545362b185a2a29712742548441091145268a48b2508e22cea8a4c46d08de2ca22f8c5cf0be1) (ReplayFast.packedGroup 6 0x190235fc7390d7d3346668920d19e91ba60e686e9061e0b8c9a4c62d0b2632ca374c6e50dd21dd439c86b10cf608649a3c0ad0a2a105c2ca91cca6874d0c659532183aa4c829a2c06302394d0e1718d06a6830f2c688533b80c603b499d533f83aa09d299ec0632677065c08d53398dd61c2a99bc0d32666338413e8ce7266b0ca4148533380f6095c11f529388064a4c998c59319e548ce91980aca65f19d40565179815a10b48bc8672a65b032c0628cb72586312a995c0e101be326c1008c7ea65333d41718d0aa64f01fc9115325829205349398c50a64301fc12a8240a63b4a6c0d4530b85760d1a97bc05b018a022403692eda53219aa970c0e502214b1617182369a13127422084a909152a160ce83168db701dc11b4143a5d24bac36d8a8502852bf65688aed84521adc3bf4a85840201f430e85c50b72186c0ca9205241e2a141674ad18b9e4bb2565d1b901de05f236dcacb0db6334c36d8acb02864bac0ca92c9199e248448792c526152b2e97592e9156a07e410085c50b7200b40e991f105a92ad603e861d0c260064028804d028a051c0ca817c950b0b54911917d04e91b6e36d81428ef70bec18f46db91fa1b6c2e792ed0ef61df437881e725d6080403e92e90346065468491b9240a00b456592c9150a07ac1918ad1258a0ce467a4a85a5d601f40f38195240a46e40168acb121d1b6e47e81e725d6080403e92e90286068c0ca91b9240a00b468486db03d62b2c5408ab50fd60b5c5424acb8c3a186c12182768db74ba457e8acb15da0b5c568832305f61bbc37b878d0df21b6c3d182e9235b16bc3194d098b8a16e416792011a111fae17d829723460ba236cccc9075b18b40f4c5931995050e9758143033a05fc05f92e925c21b6416b831d0402184c4c18921133207a41d692db192212ac316898b25ee32521d6c9410ba60eb406f931c875b032c30989830fd6250402d92eb00fa4ba415585c302221a1c34687850ec61a8c33c9307035a052425581451a6a00bc0778309079631d40568d4f02ae0eb42028c5d08b225bc1fa8d5683d3184c4c18cbf199212ac316898b25ee332a0a1d2e925c21b6416b831d00b64bac03e82ab0c26050c8dc814901ba03bc4a0892113320a5c0f4930718ca46b49908110a35b06440c791ad05d21e6c991c78d0db54c8601c93118d0e1e1433f8102a60f016c065818303520444973d2430d4d07a697086d925d624843f58941040231ec0658c8325d6080463d807d0c26050c0a492e9063a23f42e285b906524b9c16a92db18fa061418481e903d6488c0d48c8126221aa235ec7630d791b6697092eb040201f4974861d0c2617142dc861906960b3c957819d02864b9c0be80d30b8a16e4975820125d20b3c8e582d111fa47c4016821f005e006403e8613033a050c17b86191282248414b82e90db21e643bb93071332183429c896313220a340f7809b06fe335a983c5d325d94b869838953063e250437786f70f1a1be436d87a305d216bc9708632a63f02cc148531d852e0a9436986f90f064bb298dc0d705214c6637586708cdf1ce4337531799324c56069931384c60a22988c7630d7a08e2939c07b01a6098c939530fa4023282986d2df0de14c2e4a0895326130bec946530792820bec4a9464b8d7e004c39c864aa5eb080497a5305992218b464a530384c60a32980c5f325ff185c3bc878d0f154bf61bb8510a5f71b4435bc76d0d6d474e05691d300d94ba64a092e9060e24c297cc06301da047297bc6192576136297ac0bf192218b4979c59319294bc61948314a5db17542f952e9a5d24bb418d52ef8a7214ba976d2e9033a4bae9708caea5cf01f4309814725ce050a974d2e11a694b9e30e802d003203bc0fc826302f94b963cd872d8f1a1cb2971c5390a192bce2b9852e95db184c57984b115d94b863098983096225ea96fc77d0ef54b7633d80aca5b732941008c86a41f480490752d9990a4b5e1008ca2a5ab174c14b82a4a5a70f2c69752d1848633e2967c3291945468e18f91a30db1163628a858ca59b177c2578632a5970a5c15152c980fa08fa963c19d06354b1619c9205189e091c66852c3832a4812100c19b04014afe03e8613257d4b0603e8613006e00e46298c6d257f03bc0b38144a57b0a6c18382e8a45f034491752bb8836164a3cbc7990f2e46b28d9c5cf052e46ca95ccc9f0a9232aa8bbd177183d4ade21383b11a99493620d80c0a44301746818cfd249a064491052b586a6004a959d2ab06354ac62098ceaa55f03bc8f851cf816602dc8e752ada55a4abc620814b18894abe0ab814d18c54ab66328c9702a2311a946c5d325194aae05f8592a553100c2c9528d852e4a32940d28118f2060463d52a78aee190a91cd2390b17017c33c86b3015a162c10c52a58c260f1c94283cd006e022a951c1cd0a320862950c0ad247a475a94fc7750d614a760888c80a5371a9c94cc7750cbd4a5e031811ea52b067c15e831aa4b301c403a8077193633840ce9258a5271054675529180ba02b491f8116a51303740729288a51f118c678528d85464674174528b8f321b62944d1f119354a1e05f831aa50b184c04083c718ae0fb46a252838ba60a8c8d585f2a503060c0c48c96a4ff17142dc819923ea0b4418d527d99da14646a1527b8f0e19a293ccc9b24ef146465451658b6e)) (q (ReplayFast.packedGroup 6 0xb40188145079605246768079156a4d6c671935926661d8c625866d01112ad690f932d03524c1c354932b0ec6319c33692bf0112312a0f4cc93032a02fc9938d050cd234dc0f446698c3201dc03980791972313467f8cfd0d5e118c26c8d01097a22820f4d32705fa324c0ca819d02fe016c0f48cf91972032c55a80ad0cee19a43ba8001249d2ad699380bf050a164c6834669992606549938cb90196341417e817f016602dc02d86130ce619dc3c287750cce1a8c34581112696037418e814519ea05241448ab5048a02220f4c1e905fa324c0ce817f00b619a400092c1022209f4922466983d2341417e8c93033a05fc05f80bb016e016c3098669028a00b401780dd0796044434687630cf21c1c056827d043e34bc28a925f1a5907a606281e88cd3065433491ed033a19a498981491a0a0bf4649819502fe016c05686730cee1e143ba86a30d1604546328cbaa62709f46854669829234140ce817f017e016c33481e9156a02b413e827f0b2634e290ac4bd08c62dd255ac2fd192606540bf805b0ce619dc3c287750d461a2c088811501be2ad4632c4af03552ad662392bf18c907a60918143032a02fc06580cd198e311c35781e9198919a60a493270246050c0ca817f00b6020c0628669048a08c412380ad0ce61e14351921503a62ad40fc4669818a341417e8c93033a05fc02d80890cd619a43ba87870d1619d408a80ad08c6357613e8d2c9a0b4c9c17e8c93032a06740bf80b3016e016c3098d351992340c065807704fa341405686730cee1e143ba86670d461a2c9a58111063a037400080df1a2a051463a828902924afc122808918b9341605f8d47082a164c6b042fd85fa0aac1d68cf1264e340c0918143017e02ec05b8613043a35740188585079635842a48d4e85fb0eb40ca819d02fe02fc05b805b0c2634149968ce7196e4ac490f8d4919c24b241218245005a00c40a283cb029233b403c82fd0f0e19a40448c4b2666338a17ec6750d4a02b417e81a89a930eb4958819d19ce4cb4091814302fe02fc02d807704fa02b433b87750e0a352467685492661487e01b803918964afc6334d49875a4ac464980bf016e016c30983cb19d60d341ae8463070e0e546744d05817e341469bc4170b264732682d327192606746a487010e0a1c1c3c287750ec6199c33b868d1a0a33e4989827f1a72161469b4d059a921c143ba8677264e06540bf805b243e32e406593471a0a01e42c280ad269b0a14683521f9a921c143ba86770246050c0ca817f017e016c03b827d015a032c9a381e98a9207a266cc0bf016e016c3098cdb079633641a6835d08c6335c1c34d499a924d1a112c0bf017602dc3098d2f079634b4018834d08c6487c1125347a64e0aac0ca819d02fe02fc05d80b700b6184c10e802d006205141e58149198a34bc67f80cb00ee09f405686730f0a1a8c17f81a89a934c9c1558c930246050c05d805b1a921524111851524be33f26a4c2ab192602ec02d82230a2a497c6a585851a914bd61ca8388a4bb145410f4c93840232440ce8c87075a31fc649862d0b0a3252924c31d0521161605f85250b2d0eb697a8195075a16148f6c0cb197516161d6925d040206742e285b904060b540918143032a05fc05f805b23da089c6858d15197633442c287630d1a1aa49ac935b269547b692e817f269a0a0433146d9816e475c10892651971198e02d86630e721ad4108800d000647b21d6d25d02fe02dc02d86d9269a0a049a383ad0cc61ce435a91d704224994681466380b6198c3479248a68f1b649a6828124ba06540bf805b0196031462392bf2666319465c80df23ae47bc08843ad8db24d34140925d02fe02fc02d83ad0ec619e43598211042e00249a34a33882e47321d6c6d9269a49745199359075948f691e8216875b065405f83ac94671b6492e8201033a17142dc820305aa184c519534da4ba06740ca817f016e016c30992c1197e34d4065806b0cb6197c3c287750d0e1a9c088811501ba12bc9a6535b8c260bec58353598d521a340bf80b700b6184c088811501ba12a49a6c145029206aa36cc0b3052206541139303017e0c749a686d926b233742c9862d19bd4d669908d03264202fc2c993578c5a341a9aaccb9264232d2981c0b30196031465a9303188d1b6692e8123028606540bf80bf00b616143b1868d0d521b649a5c17f016e016c309934aa69b49740918143032a06740bf80bf016e016c3098cbf19aa032c9908cf90b0a1d8c34686a9269704440d480dd269549760918143032a06740bf80bf016e016c30992f5055e4d3465f8d35044e082410580cb1a1633549908cf900ee164c69c84170a9202b4697867707961dd4696834d0e0a497297ac201033a4bd46435353863a09141445351a666310a9a7c41319154d360ca819d016e016c30982af258232fc065806b0cb619743c287870ce61a1c3349313015609ec6858cf925924ccc121824518a600b4044934b82920512989c19d1a6a05fc02d931318da037c08984631a594c4e0ce8195197e032c69a817f017e02dc02d8613257e03bc629814500e60524056840f0812104c9528d2ea43b342c1578c82a42b05fc059861d0c3609dc65a921d0511161613d81cd00ee19e435980ad043214542c285972429483606180cb018a325c62283392625480e00980ad2406) (q (ReplayFast.packedGroup 6 0x330c1cc925a85cb00d40cb80b70c2602fc0cf841702fe016c03a80ad0cea1e1c34a86b90e22053c1e383cd0ce61e1438e862d1a6234b425e83990859053e03a841702fe184c085862d19ce324c6078d2f090a15245c0823907720eec1728627029d042e309810b197d085e01a8197033e07a430980cb018a033464b8cbf1992332c65d8c47198e4ccc3578cb9021733141718549090a2e0201ac03503d205fc05b805b18f231fc648807502164d3c17e8c810486075463e822725563254141821706b203149a88c8286b3475410942fd806a02fc979803518fe09ec648934f021607a463c8075181a05fc02d861305fa323424285491702189c31682e5190e49fc63d80cb015a19d43c386950d721c4411c83b90776053e2b4800f06b20d6c8b2814f02650bf605f80b700b6184c1e383cb19160f341a6835d0a32322401e839507121c043c286fb06dd085e28c8c8a821702dc0e381cd0486320201ac5c50b72042c01a82fd160a2d5417b82d50dca1ba415782f7021607a40d0866f01ca0abc14080bf016e016c35982e310a6085c1088515038e165c121935690a705fc30986b50e721a3c08b84af09620eb40d98b428cdf0bdc0f481a11a4e345419c83ad0cde2bfa374c1e9017e4d2465746e5855e0a040f4817f017e016c11386e5192e32bc6518ca119320ce4990920d10a61ba464f46e5844e0abc140817f017e016c03a89bf19764c0c9aa81cd05c60c3c37286e70eea1d8c358858b0432163466549bf844e0abc4df8c671a4e0ce468a49bf8d660b8c6688d3706720eb409484ab137e06c458d4d3799ee4c8466946b38c261acc5834b55806a2d5465f8d1d1a160ce469b4d498a9233e25aac10b006a49fc0598cbd266a32ea582cb05063a00d408580b31a6e49fc5aa4d3781660a446854ccd8c120b723b9c78d0ee616da582c31d05fa042c2e285b905ee0b545828c668cdf01d414080b700b60b8c0948d03048608fc99981c7048a317410880c5006e022433786b494570bec5154c6781660a4468a4c65839a0b8c631c245046d2d561488cba960b0abc5824b19899a10ea582d35b05f61ace2588b048d0f0bfc582465f85fe4d6a17ec0bf05fa4cc21d6c61316320c1c5aa42fd806a32dc678810b24fe08563168ce6806b0bf46338035042a0eb415592f119c90eb610a82fd18ce00d467892b1251249640f48c9b019605fc05f805b25c24c1c346814d0ec6312c33c9333015a338413f9330842b319c17e8ce3006b032c0f4817f017e02dc02d8613042a0eb401a86a70d521dd43b186450cbe1a2c33c868700d608241038ca11a2a01d407280ad0026103c1a693408d0f05fc02d8001022634542318d0e806b0eb410a80cb02fe016c0d681a902921acc343868d0f0a1d8c32d867918c601ac01a8037007a345425e80b3016e313c6868c651a25318e06581e902fe016c1048ca11a2a01d425e80ad1a26494c95d8d1a8d6705fc06581a9029206b466683ad03d2016c3598c99195e12bc08980dd01be318c682c051021133361d680cb03d205fc02d8cd70cb6197c3c287750d0e1a9c0d68ca10d6705fc0728113095e34521d6c2150556032c0f4817f00b64bc46518d2701ca0eb46698cd70cb61e14343921902250eb60f48ca300ea032c0bf80bf016e016c990932519ee06a48f9827b0d5202b43b18409081e104c33692a51a4108560f483ad1942328c1948214875b05fc065805b00ea039497093070d0e1a340a4814d0f0a1d8c10a865b0cf21acc66b83ad0652333266bc05b044e00ec0354ccd98a249cc669469785c60c3a17ec31d0d2e0bf2649c0b7038e07349684c678346042c0f481a098cb0fd404f469783d20aac18a81a30216068217ec31d019607a40bf80b300b60bf410a8c9b00ea4b84343868d0f0a1d8c3338679252602b46328ccd0076338c6728289266e091434b8c4a98cb07a464d8075063a032c0598ce324e60a246258245156b00dc34b421583d202cc10a8291194108560bf82150196016c03a92e10d0e1a343c287630cb619e4359931f189e0eb401b822700d51a5e0a680888cc7341c9908cde842b032c0bf80b300b62ad403a92e10d0e1a343c287630cb619e43598215044e0a441d6c17f017e33440e6827b015a086492985150b2e346a17ec31d034607a430e817905fa2ad403a861d034607a40bc805b02fe2ad497086870f0a196c34687630d660854113868b0eea1a5c0728149075a04cc2428d15262a337210ac0cb02fe02fc02d866300d609ec14180030076334410a93330a2a165c6834ab5819607a40bf8ab50cc609ec6509333193d2ad60f4822718c90eb60f4817f00b60eb43b1868d25c204546548463195d0eb60d180cb0cc22ad41d64c65a62e328255ac6790c3a068c0f48179019605fc05f80b700b6184c01e8ab5078e1abc1f8809b1a7634f411f840719f609ec0564ab580762ad21d6c61d03d205e40bb805b00d601b411383ad156b336c98a8d10875b012c05f80b70c260f1c1e583f119ae026c8dd42fd8c3a068c0f481790292032c0bf80bf016e016c3098c9b00ea039497086870d161e143ba865b0d2e04cc17e8ced078e1abc1f88ceb19de33a41cc803d00d90bf62428cf083d305fc05f80b70c2617142dc8201033a06541d68c9305fa07a416a932d19ce33c465b921f1a9233849648243048a) (ReplayFast.packedGroup 6 0x333c12291cf18aa30341fe4ccf83d200d49939231046e08ec0e58cdf19ba152466c49bf8c3a02ec01a81d125560bdc0f4932724622ad40bf805b163602b463a830f032e329c30d808304ee02cc6378d19042a26fc1cd83991aa6114c69e49bf83d200d49939231156a05fc02d92ab163602b433c87630dce19dc3ba870503a202cc05d8d370a2a0e3425889be994f17142dc91c522fa0b3a63acab5255600d40f480bf017602dc3098cb707962c141ae8ca6861f00d499392ab061e31be1128d06861f0c3c0f48035264e48c455a817f00b64aac58d80ad0cea1e1c35c869503a202cc1718131001a08dc122828c861f07a401a932724622ad40bf805b25562c6c05686750f0e1ae434a81d1016602ec05b814918ea0c3c9568cb505c6346409b800d01c208dc6378245009e027265accb9029631a2187cc75029208540f48035264e48c455a817f00b64aac58d80ad0cf21d8c37386750f0e1ae434a81d1016602dc66782e3061e04dc65a800f001a473411b8245013a34fc1cc8c5a999f052410a81e9006a4c9c9188ab502fe016c9558b1b015a19cc3c2865b03a2340465c8399029a31349398ccf007601b28f6c3cd0859318e6408c4318fa473c0e58c629983016c0894cb5829a32e465a81cb048e08da63ad2ab03d204a40a482f7034233040a5814d23da31dc3168c74a3db03b48e68108a3ab02fc05980b70c260f1c04f8c59090a31728e6c035264e4aac58d8ab503a207a4918817f016602ec029804b189a346462a4cc1806a4c9c9558b1b05ee2ad40e881e9246205fc05f80b3017602dc3098ccb1972332468c810b198230361ae83ca861f00d49938b1b02fe02cc05d81d3061d085601a9327255608546068d06842b4aac10a8cb703d200d49939231156a05fc02d8b1b015a19d43c386b905c6475411b8245239947569558215196e0b8c0f48035264e48c455a817f00b62c6c05686790ec61b9c0e880b30176071c9938b1b061f08741559249061d47360e891bb81660a3269fc1e9006a4c9c9188ab502fe016c9558b1b015a19e43b186e70cee1dd438281d1016602ec1c485151a6f088c14482ab063a0c3a68cc05b015a19e43b186e70cee1dd438286750f0e1ae41ca834f0712145410f8223038e0aac11b9353061d33a66488c7518ba03940a881309987118c6464cb7806a4c9c0f48c938286319e95c8cb2981f15241dd4c0d806a2d569938224963709f49a64215956a4aac0f48035264e48c40bf80bf017602dc02d861307560f1c1e583e9042a341c67d8285160a02b210ac031156a4aac0f48035264e48c40bf80bb00b609f40568215160a18b46a04b058cee1dd4382834d0062016c1ca925d071108560f48035264e48c455a817f00b609f405686770eea1c1405d925d04292bfe155821c956b4aac20a84131ac126fe02d838906a60852429c3cb19fd1bee69a819919911ba690d8c848db34a6438f41d1806a1b6468587130b0a34620e7c1d1039e15a48b246e584fa0b8c0078011026e0ecc11e46d99a3200d42c286b39a3618b468a466f80b649aa10ac0bf016e016c3098d4f0796351c1a6835d042908963168d02823b05fc08e80ad0cee1dd43828225055634b4328c4632521189e01a932719f207a491880bf016e016c309803b0396004c11c834d0a924b4a20bc775249d0ee63288d4b081a35421adc67301590bf63578d2e806b02fc2c98034842f0b8c5bd411d882634b201ac035033e04740a7c14f05060a14673414f99e60a0469c411d842e00d40cb819f03d205fc05b805b023a33cc6598ccb1a7235848e68075015a19cc3c2865b029e341c12181d519ae337a0a7c1e9196601d40bf805b239a02b433a87870d721a5405f80b3016e184c17181cd046e09148e88131026a003c00084851aa20f1c1e58d4b079a0d749378d4118be0e5435792071ab5047610b8035033e07a408e8cf11a6a32bc0a78d0305c60bf420a8d4685fb053c68181cd03d232bc03a817f017e02dc02d8613015a19d433b87870eea1ae4382823d0a92353c1e58d47069a0d7428c8215a5ea34fa0a7c1e9195e01d40bf80bf016e016c30982430062071c0ea83cb19ba353c113841106b214646a3411d842e00d40cf811d029e0bf410a83b906b6089c66843b9833e18b4649435b882e05fc02d8075033e0d6428c862d1a590bf601a819f03d218b4652414f823a07a40a78ca0823b105c10b81e902fe02fc05b805b0c2604740a18c9b05fa48c495c80ad079619dc93c8ca9069a0d743ba8ca70e0a4bd217ec1e902fe02dc02d824326664c840e38c45193201cc113927706b1047620b8217006a065c0bf80bb016e016c03a80ad0cee1dd4358814f05fa32dc65c93550486089c01686d90556047217ec417042e05fc02d8075015a053c33987850cce00d40cf862d00ea02dc67c823f2666091455a8c5285cb18b467c414f882e085c0bf805b00ea02b433b87750d621c1433a87870e221ae434a86730f0a199c01a8197033e02fc05b8613029e0f1c1e583cd069a0b941ae84210d5e0bf41dc835b18ae053495243b980ea33a4625803d029a022a1adc07500b61464931838900ce0e549378c5485fb016c65b8cc31982146497a42e5816e02fc3098035033e065c20b817f00b601d405686750f0e1a5435c8711029e0f2c1a686770eea1c141728cb7198e)))) (q (q (ReplayFast.packedGroup 6 0x4be242818d00ea184c09781e90102107401283ca98db4aec031801f03d209f4630859300ea12146a680cd031a016c20480ad0cee1dd438286750f0e1ae434a86730f0a1c740318035017202d46a1839918c608dc11d813101ba046a631c05b038e00440e6838924ba33b211dc1490c36091411d809d0146013c1fd423b9a9a102462c8087095610b20f4c485031a01d40978c4319fa08ec0f4412f9a9a102408e8d42803f04b4094812f18c6007c648803518da34d418d831705560c749838cc923ea349a653c0250181007e630801f090a318c0978129006a2ad4697831b062e0aac18e930710a73314325d1f51a41007e242861305c6192c011801f004a02f4121885298c704bc0968c6318da34d4644d2951a4d31d66ab8075080a31d4681827b254131d66ab83ab0246187430d8d152666480462e83fd02f20f4c4d04c6d80ea0b8c681807f2446310c1218cf11a9e071c0ea828119ba00ec63692bb1aad31b602d80cd080a02b433a87870c824ad46a34c6380c6192c2428c5518c310742c94c559a5e4a54690464b890a0b8c3258cfd1a86310e03f82430062184c20e83ca8c970b8c09681e9257608ee209848500ea00d4309861b023a020420e83c707960d74200821581a2030208ec05b19fe353403f9223019a04720f4d2bb0826121403a80350c26186c0f48081083a0f1c1e5803106ba1004060824301a633d20f4c05b198a33fc6a680cb00fe488c08ec243073233b40ea828119b6042e0568227007619dc94c806e806b02fc0f4811d018a033401a8c45195a1abc2c98cb6806b047406280cd017e0854942810b033234b42c98d4b0476085408580bf006a164c6a5932719fa066469682e30a92250210ac10b0332065c08e80cd018a00d499386132556192c112821505c62e045b98c470a92310c5824c479ac2118c64a42158c2634d46438d391a62314c23186af042a2fca325d2ab0216066408e80cd018a0bf46218b05090a192c68a4c43981a18b460acc5d0d5e355a606cc5f0d5e356a582c23b1aa1192e01a9327023a0314066810b0cfa066417e82e3032e2c1407292ab015207a49188353090a358462e85490c96337493981af26290bf669a8d3118a6121417e4b05956a310c3578c8e8cfb340c6268d01090a1abc67f410b823a032c01a8cbb0216486c65e410b823a032c0628c47019a331c3578035264e32e49558ccb02163322325c05b0076072c325823c8c5300140364487999634e48e882e3048a04dc0068236844b31bc67c41a18cfa02b208ec11d03420664112423b8c5a353a0e7c4a105c6152424284870dca08ec11e83b7182a18a40e74ab59922121464646fb9a961ba63168d46861f35749938cfc83a32c6c63041a1861e074401a81e90342486c08e8d1e8c4f164c5198d46861f04740cf8225a556351c696862d1a9504760f48035264e48c40bf805b25562ad408e8cb3193e31d413f80ac842b1524697411d8c26085408e82251702303495581e9254e0682112c215181a2ad495581e9006a4c9c918817f00b606843218225015a09fc62a80e51901089611282151609089610a8c0d156a4aac0938c55061d08566068215255600d499386130346066437d8cf91a72089464384631a5e15242428bf2823b04746068ab5255607a401a9327246205fc02d8c630dd202b430981a10c4e190a374cc0d042a07440f48035264e48c40bf86750f0e1a5409980e50dd2321a631c11d181a2ad495581e9006a4c9c918817f00b604bc5828c550159318667c827f1a71315601a932703d205fc05f80b700b6184c0d0864304fe32046818463090a330467f868d07961d8c1a6835d0e0e0e1c1ca8cfa960b19dc3ba868b0ce61e143518c0d03a200d40f4817f00b6068490d8cbd160a06a490b92e0960b303455a8035017e02ec05b86131922121464683cb160a0d746444c0d842a2ad495581e9006a4c9c918817f00b6067c69a8cf91a7209fc05686750f0e1c4411292511a5d08960f48035264e48c455a817f00b608549558d3919f209fc05680bf017602dc309812587962c141ae8d2a823b085495581e9006a4c9c918805b0c2604a409282250346065c0cc86fb190e33e469c846304fe2fcc2a4811c844b4aac1128643033e00d49938613061e189e13f8c811a06118c2c48bf2861f08940cf81d1006a486c55a81e9264e48c40bf805b015a19dc3ba868b190a48dc66042258292085455a92ab03a207a401a9327246205fc02d8cf91a7232fc13f814b029a02b46368c530cea49cc8e7878719aa091432086b90c4d085655a92ab03a207a401a9327246205fc05d805b05ee2c6c05686750f0e1a5435c8c75061e065c4df8215044a04c4637800d01c2039411b8c61048a329c9178c7d048e310a112c035264e07a411249bfa462089409b80e5260908969a182e3044908560a481e9006a4c9c9188ab502fe016c9558b1b015a31d41878197042a19dc3ba87050cea1e1c35c869503a204a463789bf181a318c62a8cd9048a08dc66781cb18f9336605f80b3016e184c30d809d0146007402783cb07f5318e9398c5599d218b462f4c0d81060544674862d18ed26fe05d80b302fe00d40f493272462074455a92ab1636016c0568c75061e065c6378d19042a19dc3ba87050cea1e1c35c82f7017e02dc309861b194e26fc8e68c6323aa) (ReplayFast.packedGroup 6 0x2f405c840700ea00d402d811d1a7a02b413e828119e23384231824318fe00b408d470b816a02f42e285b9023e070c19c82cc823b10740c580b90732101c03a805b1a7e02b413e8281023a33841a99333047e0e1c62582450e160f4c98c8cb69a7f016c33a86770f0e1dd434a870519f60e1a69ec41d080e19d433b87870eea1a543828cfb0476192a69cc0bd1a57046c65ac18b017201d401680dd01da090c09b813305c632d267dc18b003e01d40078353026e0b8c08e4cdf8b26335266ec0ad247e044a653c12303024a0465f8c6d85920c6a62ec61318ab02041e54c15a3960302606ccc5260e32325c5c28319c52de603280c0956b316c9998d0090db341c9998c5e8eb30e7c21647398102184c1e5835d004a0f1c30d8c89194e0302097c18b00ea04ba35ac0b5051919f63ac878d0cf71e6c317435980b6146411383588cc719dc3ba86b11a0e01fc9118cf305ee053c01a805b0cc6089c0e482430422008c01682ab055e046464a46478c8e350c20292bb1a89191e2068407257635320e7c28119c5047695d811c825f0394093c2af2521007e00f812f024e073c11e83af1a6908f6323807503160b8c11e4647818a033460a423d9a2a35846a3841504fe016c05686770eea1c14358864700ca19d43c386b9006a32246ab867b0c96145410f81c70b0608f233dc27f002215dc11e46479ac209fc6a3803500b617042dc8cf10a6e073428c821910da0aac157811f1921073e00f812f1ac2049c6a3841500ea340c33d81cf1a6a062c323467b8cfa049a323cd151a8e020401a810b19120e646ab4127825e049c0658cc91a2a45f469344118a322e2a093c12f1a9e049c69a812f075f345417ec03518aa0c5a0e7c075006a016c03f922319e2090c18d8283038e07541558cdd044e084435a87390cf62ad40564127803e04bc6b0841100ea016c0c58285015a19d43c386950d721c4409393271a06152417181cf047a00340984127803e04bc6b0841100ea062c02d8285015a19d43c386b919e2049c681854905c6073411e4127825e007c6b0841100ea062c02d8285015a345403f86750f0e190433987850cce04bc03a805b266608fc1218c5d048a071c01b8cb701120ebc0938012825f007c01a8c6d0c8e04bc6068cdf0196031406682fd16f21c4a66fc647003e31b40978c0d19be1c4c6854cdf803e28cc03a818d0c8e31b40978c0d19aa09fc02d80ad0cee1dd438286730f0a1c7401a8c8919f6337a686c57519b70e64040805b0c26336a66fcd312436349266dc64b071a0d342548cd9a3da0f22097cc6d006a336409780cb018a033417e8ccf999e2de66449201198d04be323801f19b2335413f8c6d1466063403a805b015a19cc33b87850eea1c7466f8d0f0d621c14040861316f2336c8b9841907960d342bd812e99bf007c5198075031a191c66c8cd504fe016c05686770eea1ac438286730f0a1c7463680351912337c67dc03516f234b4674c3170652347a66fccdb1a89322604086131911336e13f803500b633bc69881cd0a320c6c155821899b3007c6368647181b063403a862d1819329e0698400981b329c06280cd1819329e13e8a3300b602b433986770f0a1dd438e87051a36184c6a58081146600d45bc8d5b1913106406d8c49994e0f2a5bcc05b0732020430984b109560e1c216834d079a0f22323cc6d003e28cc0c68075006a322466a8647264e33f467c831b062e1c4c33e82ab05920c749008c81197203942319307252204a42c48b788c8f191c00f8c8919aa31b401a867d1892053c141831719c60ca46724c498c260204121803107920f341e5841903aa08fc12285b90b8214dc519818d00ea016c05686730f0a199c65b8c49013615dc2bd91e10252283266ac6431a71191e6448c6d003e28cc0c6807500b6341c6708cf9050619f4323868b006a0c6c155922119024a5467b4ccf83d21abc6894c8998da007c33e8c89264e4d5a33ec081006a030c06280cd0cfa090c01180c10832344c9998c5a9913007c17b814f18da28cc0c6807500b602b433987850cce18b46444cb7806e0232624cc5b1896315c62483990a32089c3374c89810201d43098d07047e090c122803103aa0f2466f83cd241600ec0468c5e98db007c2428c6d1aa1214e065885298eb02d41484c6d806a18b4697831718c734841948d1096eb18b46a8401f98c24aec00f85928257101402d83530255192e02d812b87320e2200fc01f1a9e355c05c8d4706a60e645ba8d350256340c3258ab5991248d2325c03506360e6400f8d4f06a6101402d8ab50c9531561948d26956b0aac6a78405019a01d402d87050e0e1dd43b186770d1a02b413d8cf105924b8455a412b806a0c6c1558d57019a01d402d9223048633c40e381d519ba089c01d806f0cb61e1431e80130256049c63a4b75803e351c1cc835301721014066807500b6062c0858d0304fa02b433b87750e0a192e1c4823b8a2a163a085c05b2446090c67881d50502042c66e41e9818a313a097c05b0e0a0e241ca8d0c803f4aec2c9801f025e121430c841d1a8634bc62a8ab508c612ac5ba864b09b104be95d8c61025e09f46368485031a007c03a805b156a353407280cd081202b433986750cee1e143c387750e3a1a5435c87050262164c6a68409019a02e405e80b51a860e64631823b046d)) (q (ReplayFast.packedGroup 6 0x33dc13f80ad0cee1dd434592e119091b96325810b006a0c6c16482f72402329c90d932717da190c37283ae981f0d4c6074c11870e003c1a9811719191b961cc801f00ea016c372827f015a19dc3ba87052482184c6084bed8c96042c90d8d270c96042c01a831b05921084900861909b20bdc6539327003e01d402d86130dca2fb40568c87046a32f65fe84af17e5321e3098b7b095e2dca5f6c41d0c96042c01a831b05920bdc9008ca700b619dc3ba868b137e32340728b6188c6044a4dfc6770eea1c144df46e58842186426c86131972320425e846317d9192e3258d2d02164c9c372864b003e184c6a58cfd05c622de2bb8b808c97042c01a864b0316062445b8c868c97042c99386e503a22d8469a810b264e1b940e8807500b602b433c87630dce19dc3ba87050cea1e1c35c869516c202d4032801f197a0b8c09b800f001a192c11b8515048a34da65ed3271a052d861cc86e50216007c03a803500b602b433b87750e0a2d8466a8cbd116f22dc68e4cbd8c26321c2318c1197e6160c1c64b6180ea016c0568399003e184c5b086638c5a198a45bc0650582087401681208dcb042c993801f00ea016c309841d160a22dc6968c1119fa351c6a182e304fa2e0405685450a9618ac33a87870d2a1ae43888135026e1b94632cd5307692c160c5818d1a6922de03a805b160a02b445b8c6504fa3472632c10b264e22dc67b4b05883a0bf245bc41d016a042c993807500b622dc17e80ad22f632fc13e8cb8916f10840859327003e01d402d86190346136417e80ad116e12f469a827d1a0522de3098b7b17fa08d41848cf885fb08ec33b87750e0a19d43c386950256192c67d8d2e821700d408582fd0806121c2c98643082a351464483b8890f101c63242fd821600d418b83292396007c309848705fa22dc67780db1912164c0608ced0c8601fc45e854919c122de0858035062e0ca468f82fd090e042c01a83170652472c00f86130b8216e42c986430a6e146469288b701b6030217ec48702160bdc17e8cde890f121c085803519d10bf662884212402186426c8b0505f9314601a83170652480465e4b05803e184c25e8b04890f042c01a83170652480424381811979121e243810b0c8600d418b832919ca00d4085831b05560c5c194831d240201d402d82830a3202b46288673044e1e1465e8cd30d464c940d44487806a042c18b83290836121c6924c51a47a02b2243c10b2402314401a83170652121c68f4c51831a06046644487821600d418b8329090e339228bc27b23ad121e085841d006a0c5c1948075090e09ec11d8d2106a604ac01a83170652007c03a87030f0e1c441da83d319ee4ccc6284487806a0c6c155805b015a19dc3ba87050d6208ec32580110431042e243801f0216164c28b8d2c98ef129c8b24c578c2601fc6a488bc8a2f335467386130b8216e4695410b8216121c6988ce7003e184c2e085b9083634f46964487890e4aa45198d61082a1bea243cd3f0b26315c0c5807500b634fc2c9814f015a053c085801f0c2617042dc85370df6336433a87870d721a540c5801f00ea184c6b08c171ab6198c06d82e3039a2e0409a8137046e2dfc315848701c203ac07482450aba145c8b28c7702aa48bc62f4d3f821634fc0a78d5d0df547166ab862d1ab535762e085b90a6e315c0c5807500b602b433b87750d6202e400f86131aba14645bf82e3060e18b46819265043135760c5807500b602b433a87870e221ae434a801f0c26358460b8d5b0cc610645ba82e30dca2e0409a8137076a15142a5862b1aa7129c07580e922c934fe05e818b0216007c03a803500b617142dc841d083635346ab8cef1a8a0a0405686750cee1e1c3ba86950e0a08ec92f8c8f1a7245f4166811e9a771e1c38843c780fe03021ddc081078d042e08583bb1a5931962048d4687770eec08585930df50eee0858d2d0216007c02d83bb0df5315e678862d19e52c162bb8bfc8777062c20180b900ea10746a18ceb050202b433986750f0a1e1c33386950d721c441dd83b5000a1b9467e9333047e315c122808c87770a0405a80b900ea0f341e783d31a76315c999804f19fa3194050410b803e184c2e085b90216164c29b83bb19ce336466a43bb8216164c0a7840700ea00d402d8613031602b41dd80d7160a31260408c48960b19dc3ba87050cea1e1c3888407003e01d4582864b1a7e49f428c83b5181e0f4c625cce12666312a69fc01f0732184c3318b6185c62d82582c35316090eee20385930cee1dd438286750f0e1c4433987850cb6184c10b83bb01020f2c1a6857b0c950eee1cc8407003e01d4385864b24fa15d41dd42178842186426c801f0c2635846658663097a085a385c05b0c51042e00f86130b8216e40858d3519ce06343858d3d99aa34ae29b8cd98a3231f62bb8c048e17101c00f807500b6107469783530e1626fe11d812a8e171c0c38287870eea1c4433b83b5015a0f4c13d811d98a64ccc67c410b8732101c2108075006a016c0c5811d029e107c05686730cea1e143c3871d0d2a34f408589bf017a02e4309811b0e1600bc25a8cd8937f02f400f80351a55042e03a818b00b602b433a87870d2a02e400f8123137e311c08593210486118c63e81c706b231fa69ec6770eea1c1433987850cb60e642038cb780b618a41c3411d8316) (q (ReplayFast.packedGroup 6 0x16c309811d1956353c1008147191a162606e8b608767042c03b827d003e085c201805b015a19d43c38641083a02e495d83b30c4e16246a643b380ee007c0a1803500b6184c6548ceb1a86051c0e683b301ba03bc009803918e1189e00f8217083a100c05c80350c2604746558d4f19da15161008147191a0374157865082174aec00f80350c3a184c3138545264e340464f810b00fa47ec0a380ef0cc62de4357c0d301ae05f2331c01f193e0804640861300fa00d40a380ef18d200e40a1805b083a121c681854b0cbf0ecc326c39908c601b41c3864ba412196a315c01f006a184c6528cf9075f01f41d745458b26189c00f80b9083a15142a58487042e0a042c44627818a033455a458980f2100c00f805b015a19dc3ba8705023a32b409a823b0402497c647454b803e00d43098ca9075e33f22a2c01f006a184c64d83af19c1121e00f80350c2632ac67f83afa4ae051a10bc18f032632441008cae823b08ec074c05b00f21934095401f806a007c07480c30196033408e821703d232ec689807b075e0eb620d91f51829085e08e80e90196314208ec11d003e03a406280cd075a121c309821718a633543578d2f0a92296408e83ad19aa007c07480c5019a121c62986af1a5e1524309806917810c3e3b786f90dee0c8a10bc30f023b0eb410b80e9018a0eb4436811d16aa03a40628c4b075a21b400f83ad0b8216e429b86fb0a32184c63e4487a38a34c21d6d2bb01d203340628d131a622ad4187c2e3003e184c49d42e58cbe0eb2092c3cd086d03a609280e9003e344c18782e5075f343c3898ce31a36187430985c10b72186c28c8537180a2dfc52b822719a208bc2a482331a222a9c3578274861f03a410b82e581d2049495d8d12824b121c092423785c60abc583412581d2343c074801f0c2617042dc8125046e1c4c8ed853719b2338a11bc0e9024a085e3598d0a824b164c074801f042e4c9c09287130c264ca445b8d1a824b085c01a8125160a31b491a4125883a085c993839901d2007c01a805b0c26049418d82ab05760b2411b82e5047a2fcc11a8b7285cb0e6403a805b015a19dc3ba87050d16304469382e5198508f668a8463190508de6818cff19020d4c91084630d224ce41c34125883a03a403a805b046e085c9938124842f03a411e80e9042e0ebc03a803500b602b418786770eea1ac42a2831b23b60aac9518ce28a8b03a410b83af061e08bc00f85b90b8214dc3098ce32652346c28c8b7e875f053c5c591da861f03a410b807519c6334468d81c906b1085e0748217047b063468a421781d23454074823d042e0bf613d8ce2842f00d410b8317083a318c172c07500b626fc056423d883a02e41cc80e919ea090c01680bd01d200d402d8ce31a2233441a9803b044e01bc32d87850e020e1c231811b1905085e20e80e91a1603a403a805b039e085a11bd313042f0bf4056412599ea03a601a80e90806189c0858403081a049464485930771049639c8d4c8217100c20384050e72350a074c10b006a085c092810b264e019400f8075024600d402d861d0c2603a411b9201062e0c6c18e82ab05920b942c98643061e09fc05686770eea1a2c11e80db1912030403d88bd02f215243fe8cc5029a3162187c0351a0232e464080db01ca0304983807b029a3132172c07500b633f4075827f015a19dc3ba868b190908f602d92e1191d08de074812502164c9c032801f006a08f42c9830f1a8e08dc172430f9a62335406d8c89061e030211bc613046d0b961728d06847b03ac3748d2c81d7352c20d8d4481d3007c01a80e906360aac0758593047903ae074810b006a0c6c16482ab24020494993801f01d608f63218545047a0eba2a2c0e9021600d418d82c9024a4c9c00f807500b6323c6408c8904fe32340568c0f1a7619d211ec0750c2603942318bf30b124a42075c0750c26186420d813509b234046478c8701ca118c5f98235252103a6092810b264e007c03a803500b603a42c981d1015a19d43c3871101d633a403a805b02164c9c09280e90b2607440568065003e00d43098663046f0b8c434862d0182036c6ad40e9824a042c993807500b603a409a81d1015a34d433a87870e22049411e81358836355a074c12502164c9c00f8075006a016c2a281d1015a19d43c3871101d203ae67c8d3119aa32246078d2e81d301d402d80ad0cea1e1c38886b90d2a02d4092810b00ca007c309866305c62e0468c8137026a18b43158d41001e003407580e9182e356c8b9823716ea15742a58c770769151603a8613083a106c6a68d31182634041a9827d05c602b45c086750a8a152c31587870d2a1c4409b8c65026904960858035024a085e0c58ca724022c12092c125021600d418d82c90556486c17b864b264e2fb466f4125824a085c6a3430f98ae34ba10bc07500b6042c092830f015a1b9410b8d2c824b192c0859327003e01d401a805b024a164c0e880ad0cea1e1c3888ce919f2335460787391a5d33a633a87870e2208f60859327003e01d46b08d03047a303c6a741258c96042c9938065003e01d402d86130dca074405686750f0e1c4410b8cf919aa303c69780810249085e325810b264e019400f8123006a184c10b80d7018221a43169342842f18b410b46e58b26192e085864b24361b9468f4c85a5c2322a5f6c07500b6) (ReplayFast.packedGroup 6 0xc6c16482ab062e0c74993806500b6480408e854b016a100c03b91fd015a053c63d42fd811e08f401a831b0576007c651423d811e17142dc8127044a08040f48a85258e0ca416842258196023c00f930f192d049e04780350c2617142dc8127062e0c6c18e82ab039e01f410091fb028e49fc1688149005a0374194824305fa152a0e7c08f006a0c5c00f92cf1941049e093808f003e050c0e785790c85073e95481278216184c03e8035028e037401691fb02920804047805b062e0c6c93f8243063a0aac2a58077015a19cc33b87850eea1a8c34581a9022231ea085c10b011e007c01a85c50b720c5c18d832925ae0b42047c08f024e342a0a7c05b082d049e047812718c21aca093c08f1a1e073c047801f0286053c99380eb040207a420f8b1b01d6184c03e8035028e037410083b9003e050c02d822500f202b433b87750d16049c11e8549188e044a11ec05b16c2340a093c1271929089602d8cff191a353c03b846319b9053e00f8217039e053c047830900fa08040f48613006a051c06e83b900b60d6405686770eea1a2c11281cf011e053c18482010c2601f401a814701ba07a41dc823c86b316e42e0853700f235446468d4f24fa118c454423d9a224874641823d00f24a420f4c035019649540f4422598fe4a3c08941cf8b26023c687808f0172184c01a810b028e00b4121835901de007c10b841b017a073c10f85150a4a08921acd31319e908961128d58839f023c20d8d131a22100c04781cf003e085c20d86628217007c650408f803e050c01a805b0c26042c0478ca525b6335403e8147258200bc1ac807704fe152469783cb1a5a100c20c83b31a6234d41cc819123a50d66315808f8216023c01a8309023b1874309862681d7007c649408f8216007c0a18035011e085c08e9327163615141ac80ea8a8b02f408593270a8a080430980b9006a051c01680dd23f6052420185c50b72087415582cf0b1232241d98d57191e340423180772521162605a801f028645f4148831d0a9616242a48c0c8b1332549838cca8a9732049838cb88a8b007c0a18035195a32cc64492b8823b007c04780b9028600d4309811d01d632a40a3802d04860d6667e85491a8632246a2411d8216023c01a811d1912471208ec01f042e042c0a780b9028600d430983590402051c01680dd0486047406580c518de152c2a48cc5240a31621acc4030172007c0a18cb3193632ac95c807926424ccc1218c99188a071c0628358811f100c05e80b90216007c01a805b0c26033404782170b124c9c58d85450402051c01680dd19fa322c03b80ad082f087433b82ab082d162600f808f042e042c0a780cd080602e401a805b0c2615141008147005a03741218cfd19d6322c03b82af24750476201801f0286016c2c48077015a19dc3ba868b0c521524676811d191918a602d8c95023a33ca2c4c4030172016c2438ce1190201e415780ad247e4a722a2c01f195108961cc80cd080602e402d80e9090e31cc03b803923a5023e0858309011e02f430980b9006a051c016821f0a2a090c58d8399019a100c00f805b042e089403b80ad0ce619dc3c287750cb61c143148388883f063c64a8c8d024f1524640411d855e0442047c2010b72170429b80b90c2600d40a3802d04862c6c06e802f23f605241cc80cd0842100c00f814300b6085c20f83c9079a049c08e822500ee02b433987850cce1c7421684b5097a321c119808f0a8a15d42a5cccb240a317a2a2c613095e2fc2093c01f042e2c6c02d8d611a0633c46488077039a0abc91c411d96360e64066801f0286016c08e854500ee02b433986770f0a1dd438e8705085a34342548c95024e33ca2a2cd070a32338208ecb1b019a016c9ab807702390c2600f8cb30c5a32ba08ec0ad0ce619dc3c287750e3a1c1466d410b803e00d430e861325760ecc0858ca51a6201f48fd8147004203bc2c4801f25b63294960805b080610746978d351a5a0d4c326410b8b26042c95d83b3003e00d430980b90806107410b854b023a32b409a8d4d0402051c03c8c8f01ba118c5b983090a89152e00f8217080602f405c92bb076600d402d86130a9632a403b827d0402051c0568c8b01ba19dc3ba868b022219441578cea823b007c10b841d080602e408592bb076600d4309811d090e32ac6a7807704fa08040a38c8d01ba118c5b98545860e4a4208ec545264e007c10b8403017a02e495d83b3006a016c309811d0402051c01680dd043e145409580e90e0e09f43b18d0319021a345b0411d8a8a4c9c00f821708064aec1d98c9f04fa04722a2c01f042e107420180b925760ecc01a86130cbe33b42438cab1a9e0a0403b85448cbf007c10b8403017200d4309865f028e00b412186af04fa1ae61408ce08d5f4aec331c3b30239197e00f821708064aec1d98c9b05020472085d2bb0766007c01a861d0c26042c6528d3100fa47ec0a3802101de162400f92db194a4b040a1805b080610746978d350cbe34b2313c07d23f6051c01080ef0b131abc060410ba5760ecc08585928767007c01a80cb018a03346638c5b240a32b2085c01f042e107420180bd0172042c13e8077257600d402d8613015a19dc3ba868b076619443138cad026a08040a38589191d194600f803500b6184c6548201028e322c01680dd15fe0442313c01f006a))))) (q (q (q (ReplayFast.packedGroup 6 0x44602e8110876b01e41da408b80e6022a153c5d3054d0a962e982a48553174c15442a38ba60a8a2f9c5cf0be517de2e785f689f7174427d44f38ba213ca27ac5d109e91bee3be87528daf1df436b46f98efa1d22342c78d0d091b0e3c686c28c8b1dd432246838eea1a0a1adc78506b518f63c2863c8def1be437b46e38df21b8a369c6f90da51b2637c86c88d431be435046eb8e861d02374c7430e651b9e3a1871a8dcb1d0c38746c78eda1d7235ec76d0ea91ae63b687188d671db438646b18eda1d2a2dbc7990b6d1abe3cc87568d5b1bac39446a98dd61c8234cc6eb0dfd1a5e3b187268d2b1d8c35446418f0e1902349c7870df91a363c386ac8c2f1e5430b468b8f26185a342c78b0c2d1a063c886168c9f1e3c30b45b78ee216da009c64f0025192632480128c8b191400946418c82004a31ec63d0025107e065805b083d145e02f85168cf3039402e92108cef174c96543c381020f0a052c07b0149028603d80a0843b019410e43c581020f121e4c081079108860328220843f019410f422380ca088a120c07f0481125e30984968933184c24c44958c261252090c0630241027e03d809e813b01ec04e40a380f6028a08dc063023519d603e9150828301f40a0413f80fa04fa0a2c07d0289126e309849a8ce70eac093424380fe090a331c01f1871197e00f8c368ca3007c61a464d803e30c2323c01f185d18ae00f8c248c53007c6114627803e30822c4c01f183915e600f8c1a8a97007c60c45458cba1e1c3408102890f15ac312441fa63a01aa20bc3f5086d104636883cb8eda1b1a1dcc3f709a10eb6068807b013e02740dd83ad0ade0bbc13843b3832e4a5a1d6c0d100f6027c04e81bd037615bc135917486b315bc13843498c760d06177915a861315bc1fd42fd8c1211ea172c6bd0d3108ee06c8436846b0d243108340839f15ec60241478dd61c52093c119006a0ca498f831682171e143494035806a0892056c0df022100d601a8134811f09dc0698290806b00d400f808f046a07a201ac03500fa184c0568195028e00b41218035015a08042e285b905aa007c6168195240a048c97482010216046600f8c2a82170ce4172801f0c3630946198c1d184e0abc1d88549021630fc95d83fc815b04d405680348217073c58a40ad840201f400f8c251866308460e8281030a0abc047807900be007c95d8c350216101405686770eea1ac411d8219038e07341218c26806b00d499381270232163c2928cb0824f049c112423f803e45da093c127046f035c11b8290847b065c0604237803e0ce461542358a4a163a118c01f186507a600f8c3c824f007c6168127006a4c9c95d801f03d2309a0e7c2fb039d00d601a8225803e30a210bc679015907a617181e8806b007c01a8c2c83d3186426c801f0c2645dc61c8c35184212f45bd41cf8c262c3c58383b11605053e00f8c3e806b00d405f8593024d050e00f8c1e806b00d409ac01f185900d601a8127803e023e61f862d187100d600f8c1f003e30b403a808f257600d403f823f048a4ccc99092670c8e007c619801f184a30d46118c19050201041e980c9023f48cc0464035806a023e5828217194900d600f8c1f006a03ac2e285b905aa007c3098c25183a30b48bb8236806b03ac01a808f0233319c975408f803e17042dc8c25185a30cc61f82e30a9214dc2088c30806b00d406b80630b8a16e408f917b059900d695d808f023232b464b80cf006a164a08cc593257603ac04780350232050c0938cc9019e04d20a1cd4d019e3312093c2e30c3213642428c86823334c40678cbe8217007c61080cf186903ae00f8c2681570304013811a811f023c13e827b19cd023e35c8cf8806b499c2019231015a19d433b86790f0e1dd43b186950d621b9c01a8c75003e023c1558c1f003e30b4031801f023245dc65a408f863a499c0558697011e326a055d26719ce023e0e6823b043100d633a87870d2a33e467f8c9f1a06121469c401f81d6023c055803506360b2400f8c8303223452055c1cf011e00d418d82ab062e0c7490080aa81d703ac085411d8ec61a12075c08f006a080418b831b24fe0c7415580ab8c2601f401a814701ba47ec0a48201003e02ac9838191199102ae63d81871921007e047801f0156049c0758c610e2503ae047801f0156049c01a831b05920aac18b831d264e0204309920105fa47ec0a3814f023a052406e841d0a9609fc32140ab811e00d406580cd199d007e047801f028600d4309823d264e0c5c18d831d05560b2405583b310a6089403e91fb028e07a40a480dd24024aec2a585490c8502ae047823d006a0c6c16482bb062e4c9c30e8619061203ac03e91fb255e052411a8713069648140da83ad0156007c0a18c6b19ea313c6878d13007208c41cc92f6846b184c075807d006a051c06e91fb0292023c957831b05560c5c18e801f0286187430c92010a9605f413f82350462190c49d89032576026c26c8937256e24f2075c08f003e050c0758c9f046a328490092bb195a325c63c8619195e136490a8ca88613023c11e803506360aec18b806500b61874309861905fa01f48fd814701ba053c1a581b50182100c18480ad00ee01e42434309811e00d418d82ab00b619dc3ba868b0222023c01a831b0576007c96c414f8c2601f401a814701ba00b48fd8149011e) (ReplayFast.packedGroup 6 0x4022407c5550ba6203c45981eb0c9e128c448856b116a22f4428c4e109e920c61d884888fd3214441888590ba60a5c3f482a50da6020401a84990c4a215c2aa8d408fd301ec03e810102f51ec6014821d1a6e35143d687bf0932009c00b8109015e02dc3dd87c50f621f7409487d50fd2351c6a58d4908f206f469847e98f62005c014807d1e52361c10582270fd23c9c799853903f9352e03e8d471a923e6422f8f9a9a930abc113928c9a8f01ec03e8d9d1aca0abc0ab8da10656366a6a2c7ad0932009c00b81090052087469b87bf0f8a0a6c03e87bb0fba0a9409486cb1d7a3b2494582af05d1350e4608499810201f424c4d41893a185a69fc07b00fa05e269ec07d1f1d34e6178807b00fe01f4137833902f134de05b8027024134d601b806a8a3f147c2e64d3180f601f47c28ec902ae394a64ec6810caa166a3c7c07f00fa0bb464e878e9a5f1b1c36f476b8ed61a02696c30710ad34ae13a80af0521349e00b802903f934862ab85631059347e132828c9a1f1b4c6874d1d8aba216a68dc43b07f9346614b86ce9a2b055c0a58e629a2702bc1464d118b9e3182687c7830be534360ed821e9a17013c0504d078aba08cc3c4928b05cd340630c81e183c2078c2e64cff8e5a1cf42614c95992a0bcc04f463d80be072431e4cfd81ca336a67dc19d027d33e62ee863099ef035c0cc80c099eb0fbc3124cf386720a2a3cbc7970eed33c627d8cefa2c217ca27cc4e109f133b62ce8ceb8caa1dfa61bcc37070d33a6972848a99cf0b643074131831203940984ce38dd61a2a670c04702051d4e1d0875299bf037c0728e2699bb03ec8db4cdb80ba337266cc055006533462f685cc999f14442b5856d0149332e0cd80f5024133260c1924502291cc637487a10e621b1c2bb854d0b5618ba663c269198b034c05046f1a3361bc2661c27104ea058c3c8814301d60b8c09a4cc1860e17d48aa8632997f026c0be4cbb89be13d265cc6eb0f4132d631c8624996303bc09f4caf8aee18c2656c5c70a15329e3638550994b110c22a4ca388f246a23adc4f30df21d6a650c5d30d0132661f48432992f1a0432a85a2992b03540504c93895612742614c918ef22b42647c55918c9124625884908aa3155c2a84c8d88861162175c2fb05d5322e2b0864e9913110c643c37708b1321631d84d299071b748cd92d48aa315dc2a84c7f83720d1263ec6af0e2d31ee39e84c098f313ac0194c77895612321f2c4270ac20f92639c10708b131c627584e900650576252815c98df110c24a4c6d8886125a0dbc1b703620302635c789052e4a2c1764c698d721cc2633c29705d9317e03c807318bd319603c807718b5318e96f875a98c34bfc2f84c5f884e0f920aec07500e6069c0ae4c5b89c2154a10ac07b0429315e00c81f8954f06a4553808898a7013c04f4c51877631541ae8400989f01440fe4c4b989e06246254c4f989e3cb40c88fb6989f063c0c581931e61312e0c6818b1ed9311e06680c51d2931161c4864b00dd30fe02e84630e1a461c08b4c3da45a199a61cc03d072a0e2461bc64b00d930d661990b10742429a619c395073642aa2c8c41b0b2130c60cd80f5027d30be2b783fe985b02d42c94c2b81122a9c0d54c29831e0abc0884c2781de06540b0813e81fb04fc8fc80fd0929307e06b8c1f24c1309626786249847067c08d4c2181b60a3260fd22f183b09a419b4c1ba45e05b4134826709a20cdc0df4c19899a10ca60bc4d1037d30561948c0e867f0a4419bc33f066e18923b6c2690ed9304e25a843a9823072466b91e90421303e06d8290981b10241ad4bf18a0e15025f6c6ff171700b40844b7f866618925bac037073e0f7c0368b73a5da022a15ec19f06520af41894b6181be4c425aac49d0c9d08f6031823c9637036c21b4b1581ae10da582c32f05212bfe1a78386956b06ac0458aa7a4f61a9252bc19f0e4126fe94d81aa92070a5c17348b782a2040a454c37f006207f2436c2a310d31b34377831e90a7044c8c28648875b03441d647998a0e1e5630485408f2702cc18b479184da09ac312478fa5161e22196c32d0c491e36018837e8f1712ec22f81ab25ce044a3c3c463022d1e161ad91fe8eab1d540d5477d804607e23bac14902051dc61a783888edb0fdc05047638dee185a139c199037509be139862304dd1d762af86848eb30134068826b02e202723abc1a90eab1d0c35347538a8a01b23a5c0d507ea02823a4c66b0e871a0c08143618c2e1bdc190435f86c20d7c2e64741809a09b41fc80a08e7301ac8f586788e671a2c394c6eb09811c9e06c84348e4303b408d43b98c1214fa1d6c43b077210da169c04b02da0eb2165c2cb0b7e0b4a08fc073023d1c762ed91b28b170a0c2c5471b818e49ba074c40d01d118fe030863e8e33060c915471580ee4b12389c0cd0eb11c4603c8c0e825f0a04097470f80c24a8a386c40f24bd1c16028918e815b060c05647018306330237fc05103f11bf61d1918880df016c037406b80b601aa036c05b00d913de2e884f689f3174427c413180ea04c2108c05f04210236039808c847301dc11c413380ea04ca09bc075026d0e2e030838a871301841c4408980e602221dbc079076d0e1e0308386871f01841c7438d80c20e3210cc05f0431084e02f8212822f017408b411380ba044a08ac05d0229)) (q (ReplayFast.packedGroup 6 0x421686e839521d140268719007872a435a6accd571ab140060b9809c9a9b141c6a64fb780e600dc045866b0cce4a64921835b00d60824088474982ae1d227c5cfb71f1605447374fb782ae052c72f4fb58a0618927cec5d50c5d3e6e11387ae9f1f099c1444f6f855e0a046644f6d88e211ac4574d9b8ade026c2004d7586a60ed267ec18919f935ce05d8021236d359e36682a29a8335042fb4d65988a35d46b1814d1ae531166228d6702a2366a622c157029635923a4c749011500467988dee800700440018c449e7b018c6cc46359e7a18d2182c56706093d361cf8f6e9e7b3ca43e44f339e660e641cf8f0c9e6735fc1c88d7c9e630e641cf90d28f1f17ac16b878e9e5b0e647104f2988521f7a436c29510d930e61a78c389e4f01948274ed9844e3792765c8b505453af61a7836e9d2b0a4485c4e8d8fbe1f2423587d0910b303c85f46358c6a1f444428d969d03303c8594d9780c638746cb84611c21221603180bd016210ec89f8f7f22620e6c2308884843308648f78116997f02ec05887bd83860bc40de46358c6a182405e80b1087643d2376c5930a6918d605d8635197e1ef418d86ed219932fe05d806500c60b2c2f5878f062d1f962bd862e8c6b1f7c30087af08d218d473187c705ae0ccc19c87bd0f72178414a87e5197e18ba3f2c0650ae614d42bd87e4997f1e6c3d086cd0dd60a9415184c1020207ac25184a50f661f3c65f87aa9cc70c746ae4e57863e368637b87a28c6b1ebc3dc86350f8e0b5c3de82950bc21bb48d0879b0f3a1b3436b82a30566089c6f446ed860e1f0231ac63505f61f0231ac065063e1bb48a986330c6a17742b985350fc9367600a80230ad615bc0ff4d8785e632fa6aec0b10521356e3f287c9070a1f426acc0652099355e113900a9aa7089c70d4d5189ce14ca6a7cdef044e406a6a6c015004607f265bc0bd016210ea31fc6610e0e0e6465b42138c7e084a6a5c5c70b9607926a4c19b0235351e1a78393070d350e05f80b5038534de1f8835d078534b68d8821c826f121409b4d1d8312039408b48cb86ca1732462c0f10036042245ec0b1015e0d740298032915b09ec10c48a382ce32c244ec1691961216e0bc885982fa03bc8db41b7836e136242bc6810d8e1532055c063015500a6032821f0052030242ac7790e8e13ca426c63b231920be2f5853b0c1520b62d982a68ffb1384279467d8aae12ac3fe85b10b5a19f42a646438b1e190a3fec4ab0aae1cc43fe482b8ad2021c34086b907cd1d6e2af857709c21d6c2a64805820a05f23fec49d095612223fdc57509ca15323f9c2f30ade026c13a47e9809e02920ebc5d303ad1f766e49059072a416a3e2d04b20ba152483347bf8df21da23dbc5e90f1f18e4306424b8c9e466c15140858f8a1ec43df824b0c7602143c784790c1e20b405c80b70bd220ac2cb831b0b060c1c868478f8f62201c05b807f0f1e200c119831b060e42223c7c7b100fa1e3c0948fb50f6e08cc25888ac8f6f01fc03e8f9c8f1f1ec43db878f0466126445e47b7893234b23c7c0b700fe0c6c844448188f2183a042c24b0f7e02146a1882f0ac6201c402829b025212843c788ca860b07b427d424b8f62120412582f100f601fc03e81791f6a423c17190cd065e4272125c481060a1ec424c87fb00fa092c44e448189320c1424044c5884a166a240c89d0956228a182c48109320c12240c7bf0f6202dc18d830721990c1625884af1165092e0948fb4810b1ec43db8085060a092c3f9849910ae04a403f807d1f3a08cc42d424b9a6e1ec43db8085060a120442685cf00f601fc014807d094204a414d8f9d1cb23cac12586170dc60ba4157821d1f29120624c87fd0bb61ec426285cf010201fc03e8803046617cc7ce908b0ef2120434247ada2a618c2182c80710b20a6c40382f100f601f40bd8101108a4b54365928b118a08cc18382e6810b1edc04283050f5913162ae8802860b126425a85cf00f601f4178817b02021f7424e83050c2e1b4c96a87ba860b02e4057808100f615542b48d1b0fd102163db85cf094a021468e878909321cac42b81291a122152042cd370f621edc2ed84a50b9e020403d807100fe01f42b1868b0d0a1bac3bc85f108da22b414d84a50466341c7ce8f4d1d02422c1828303010a053467e8405081e13126a2ced91d9605347194d418ef21b3496a4d3d8da61e0c2f84d39894e12844484d318ada1892661c07b00fe09d4137856d1a4d22d635886d091330a54152486b80f601f40bd480785e201ec03e8806909b12643ee48498b9e0c1c8ab483d848e3a320ebc1d70ced20a63bc86cd0ced209603d807d048e395a3d8c7b105bd1e3e119878e9027176c407c5cf2601201e0dc81788fd3157444c47b19a6e020400b80290c7208743d882f11a7e0ce419581b9006a1fa44078835100e204c0fc8819104a07b4424884d0466189442280b9015e01fc2b5883d0872109c842482580fe21aa409c32b06720bc403f88131985203e04082f11a7e0cac01a81b9067218e403d807d0ba61264312817b0aaa040440788131036209441492d5093a075a409c017005234e42b681fc901f155414a85d3002e00a412281f9054a1b44369919b0d62203c409861690d734f443582e3201921ae8038f3d055e4002409c08100fe1274435881303d634f446284810466) (q (ReplayFast.packedGroup 6 0x35fc78c8ec10c12018c7618191081203340328ef100b235cc74b926d253e15042838ee7044e072438c82111dba0aac15782dd06563c2a6b9cf131dba35cc7d48e3907e231ba7d4c0631d8635fc76081910812033402c8073042e1a540d68e631df13c4e78c86090c9a02ec058847b089a133c24a84971ae633d477fc33502ca06ea760c0651de20a0477c8f0b0652357274bc0bd00e601e471c8d371e253a0622983328563380c19981f3196e114c3268dd70996189426680bb0162008400a8edd1d02325423c82b1101604fa740cd7f00c63b0c065819100ca3bc425a80bb00b20f341f483f51e2638e4207803706aa3b3c07e814915690d5606583549c070ccc0f9806308a63c1c58a8ec09af335ec78383991e1130ce6198def0742434a619c39b072637b21aac0e506a90cce0f98333186635e46f28e0308ba1f42701c0631c1e365c6c84d79a39e440a619c33300c635e47d4839b1eae0ccc6bc8fa9073643040f98fa9066635e47018cb707363bfc23180bd01623a0421b8e9718653ea619980631ea607cc1998d791c0632dc05e80b11df230d48588e8108be42d474b84369edb17cc8d582a49c0735e4199909b0736425a406c45f101935e60318e03196e0ccc6f281f31af20ccc7b68de89edf02f40128c5d23ea00d27b6cddf016202f421b8e8108ba0e4c6ee8e978842008c6eb917707ea09e44118e971e6708943124e978c0a22bc8a68e8d99d62b42740c6211f36135a6bcc3331af1360e31d8625066a135a1abc43b109a0a32199c3571b06227c1998d5c9b0718843118ef5017a02c421d84d7066e303a1abc1f300c60d5c6c18e039bde36348c78df49b07018c6c190e51ebe365e22f87d09b07018c1cd8f63162b118c3e8489f9e66227c1cd839921e5227e87283a321c50d5e0f98357067635723e0d11b074244da3d4c3950736449a1abc35709ae1ea46ae468d87361a323d4ccb706521f043d48e8d00c636cc70b8d95097a118c44f47a988260194031805907320e6c7fb90771efa442c06584630f523dba3e0ccb71d1a3ca4897468d873245021abcef50c4a02f405d80b10672070c2698b150ade0a3a0f9c3571b061f046cb8e811c060e641cd81f30d1a43cc8be84da8d1b0e541cd8e81003e02c401080150d1a375c31284c71eda0a3a346c0bd0162436460791c5086d07ce6cb8e0306ae360c3e08e8123a207cc7cd84da83e71f046cb8e0318661f046cb8e03073643046c187c11b2e380c1cd91d100c607cc7ab44c780420054179810883e70d5c3e08d971c060e6c7cd84c70176019401280150046414c7ee91770196060c809803b044e072466b865d0cc21a3434a81ab035a0c74800824503e622742788fa906fe05341fa8e96a3ab159c0f882a923a722d427d51d19d02473c1cd8395003e18946eb9124a39f0e6c1cc90b8a39b098437f4e039b2e360c1ab87c11c05375e05e80b11bad472e1138c10a38b0ccc8ad828ca367008400a8108a003052417a4e039d02007c05e80b1226a0e841d191192262135c7cd8e029d0318ec8008e811aba440e85783a32161400631d888587320e6c442913e9b2f1f046cb4fb78f2e2b427cdc021002a05bc0844f339bde37d41cb8df29e47384c1c98e0a9e3f02c400a90009e2f0ccc6074f119dea08926cbcd970fa1380e3128dd787e610da333c40700b23c446eb807704f60d6c3338541017a02c401280150ad615b428280a1078a36f46b68e03048e0f4c0464f11804609042b685409e1f02c41464ef5817a009462e81268f83360c23484790f731f443f785d90f721f0469ecd3d25a93bce7f283991fc530568818c1521593ba621b856b0a813b863bc86cd11313b4e15791049d8f44cc1d191369b07131c3ef4d739afe3c6479980651de2009400a837f0a0e3e6c773435786ae3c5a158cecf1dba05d41588e3886af3c946c184c706ae32dc1ca83991e1e35cc6a68ee89ae70194779822710210d5e6c1839507360e64032806300b23c8c78f8ef51d8e3c442668ee11e360fa41ab8ed31ae6113424a4f1b817a02c421b435781ca060c06583cd07d20fd478d8e41081a0d560a68fb6856305343d542ad8a320a0c9369269071e003c1ab835525220ac415685f10b6e1dda8c7c4610fa146263839269230a49b40038112898f12d42634f6d85e20422263c6351eda131a40ac8150c49131e31a8429098e02f4058843b08f6385a8bdc4e10ab213d28b2c4e70a19455637287809d2b150429f84e70a21210e05885410ada0a3238dc0750e352056084880b85e20b82263c4c70c6a11ea263d155101610a40119165073620542fb87790f021b3437584c7098212742528e9503ce45dc1548ca510853a5605e80b100ca018c21d8f7d20ee40ec0c1803b044e107c18e8e94902b45941cd839522aa202c2148635017a02c40328023087641dc88f91772076089c40a51778a0e313a8b2c6351eda10a405e80b122ed45568aa9164a2ef10ec89751658c6a3db431a847b226d455631a83950736455423d9126a2ab0e6c4058429017a02c4229843b2281202e21480bd0162202c8a8c43b1e4114d636682a88a6314d42dd8530901710a405e80b1101610ec78a480b88520e541cd8cb71e1e202c31a8540a11f02ec05881c290170194779863506ee141c7748227102a202c2fb84a30879422e87e839b21d1) (ReplayFast.packedGroup 6 0x22de0928f2921c522be0f98157104e1a941478039017600844528429027e02c417982f1051242ba452c183019602c461587ff137e0914178889b85121df412e46a583e6018c7af8f751c9a10a43524827817600840b5813e8d4b188c031802302ae1ffc1798241104e3d3c12386a4824b04940c18063030e3de2092c0bd0162049421d47afa486037c05682070c891a96326877d115e4042135c0b11f1d097679381f9844e4042092c28f03e6032c08080b1002a22943539299024a09741358c950f5602c400a80231b0e0a340fc88b684d709743268101017a02c444d87ab086e02c46c383f5051a30d2092c1f3020204940be826b0f55049614781f3019600e4352927b017a02c43dc87af024a022a45bcf2719ae40423bec0150ef922be058833b05111ebe311864d1d421ebc74847b9817600840a487b8914b12d414781f3019602ec01081ab029209743dcc13f1f1509ae0f9828f04ba055c750826b1bae3abc1d08eb51d7218243dc426b80c6393432686251d6e132c6cb8eb484bb05240588015013e0fd41f6825d0c9a02c400a809f07ea040444d845a84bb02c40a48015013a052c065803901760194031805900420974135813f1f7a3e447d08fb91f2e3cbc1a88cd701be20fc32e428f851e1f421d3c157074d096e058801504b6027241fc077039a19021d3c0c701150a3e0318d91051e0e9a411c03f116d0ab6312833505c10a3e234828f03e6040423c87ef0bb2384425882ad0fb20d9c646480b884a1f3a3a4c1571569199e00a80230f2207e22bcc5bd08ad131e01f80c70e910e9e708845f1c1d0d5628583338b8e1162156c5f122aa0e9a147ccb71e5238320f9c0bd016207cc21d8355051e0ab46f78ded072237ca156c28f06aa0ab47098e0b0722386a156c33305fa07ce1aa828f066607cc2bc82ad098e199c6d6917d1bbd199e05d80631046202c6be8d8f1b5606442668c251c0a0b4c23c8e0b1ada032433380411b7a14142a0480b9046202c2668db70c12369c6ae87b90675202e1c88db122fa378a169cc1f245e097c16944c7855a0d5414783331bde37b46d48391099a37ca156c57906aa0a3c19981f3030e0ab408c8d7b1bde37b42098391069e37cc263880b1ad620fc44d480b8ce202f40588059004201cc063804303420a0421b8deb079a022c0a4814d19f6367a263cdef00c636342318413017a4ce41c785150a3216546fd42ad86aa0ccc1568d7f1016131c7878dde901719340d188a50996202c31248a589b218ec6ae8dde9137132c4528624907f131c78f480b817a02c421b856f051a377a156c33306aa0a3c0f9883f0346187c26c88a51016061c031889b1b3235bc06382ac914b02f405883f7086d226e199847903461ee441fc1f310460ccc1478355101618942658b1500c6363c1c88d92904702f405d8063004a0084309858918ba46e4231823f11351ee630f87b909b10ab60398333051e0d540f9846308f2104c2bc846900b230ec70581e90722386c26586250aaa22bc15685f719d6166a40ac27b1ba9202e03188151ae236648d98609101520560118815104636148e68de8904718743118015004618240fc884d05c1205623186231c06188c6c28dc50a26131c411883f03e222923d7c33b181d15e61aa828f066601946e68dc91aee372c1c88dcf1ba6132c3048579098e3c3c6e3457980ca18ac68f43558666019400f83550af20e7c3d7905b1de241c483a860905fa132c40a8d1f8f72189240ac065098e3c3c82747af8af200f41aa801f066607cc3d78d1f1d0212d426684cb1d2e061c40a8f070c4a46cc06580150046052417989bf03f2353a40ac4cb003e008400a88151e32189408484791015205626588151d7e007c19d8ef89d7f303c77c48158c12007c010801510293a5e00f8edd0c4a131c7878fda9d0332dc68fc7af0af20e7c1aa801f051e0ccc8718f152266347c7014c259f3630924dfc9bf00d5380e3048e949a3f182401182e10dfe213423d47af8f5e15e41cf8355051e02f40589009086e15bc14690968f5f0d5470180b10f5e089c85a8d1f2069380e1998579073e0d543048843215e1ee605e80b11dd11e562668cb68af30d5400f828f0666434c7868579223618243ca87b91fda3e6c26786251086429a3dcc1a309b218ec6ae90a68f2b0bf488d471989ce142a2bcc28f06aa0ccc21090d308d2446c1d286090d661fbc3bf85f686ab07cc199828f072a2c5423480631eba3dcc30487b8856313347f0428f86660a3c22981f3056202f4058806306aa0e6421b8b151d890d56199828f08a60ac40f980631ae2118c44780bd016210dc2128d80851f0ccc22983cd03e60ac42098e03066602ec058806500b215e438c87951d02064474b8d851e423bdc6eb83e907ea13347218ee306aa3b54780833b051e361c07e4e9783e60ac41998e030e321e54740846306ce11a43048e9707521acc3bf85f7115d3a5e1998e030c1207cc15887190f2a3a5c75f8e3107ea3bf275fce810c123a5c77e83e9018a150429f85070a2a019402c8eed1df63b94386864b19ad3a5e2bc8d729d0315e40318ec51bae132c3128f171d7d1e5638c8e0306661e542bc8cb70c123bf46b9c84316ff357419dc33b16fd1e5605e80b122a11c661bb82b10732380c6c2879506650ac6701833303e60ac47408f150852)))) (q (q (ReplayFast.packedGroup 6 0x4441cd8395003e02348928dd71b062214088428f817a02c421d811104b60e641cd82898fa2118c89f425b84b6463c088425b84b6044212ec32309921bac37a425b962a3872106c5bd0b960b52046c063011a363408887d108c637da092c0bd0162105a046c08d019603140888399072a04640929099212a3a2c1d68fd6824b023406580c502220e541cd80bd0162049421b843b041a0fd415890d8841b39ac2668ea6824b04441cc808d018a3a940658ef3023202c41488c1d05190236088839900ca0234092900920be43dc66b8d4d203d04960468111072a046405e80b100ca049482c8cd7203242541468c0f04ca213421d412583e600e4046806b023204941038d4d1ab1081e6eb80bd01620d5c6074125817a02c409290f1040b0fa421b4125822202340f9806520ca427c66b902500c63d9c06f908b007201ac02c8079081a0d4c09286890f2a3fac05681830f5e0824936412580c63d9c032906501620164320883f040e0814848923b04aa060c0c782891fd60cbc867408d82220e640f98039017a02c4032806300b2008c32e927b024a421484590651ece43dc10684cd01be10d41e683e907ea43c47558353011a20fc12282412121049632e812504ba096c0f981110732018c7b080df23ce49ec01c80bb0042199c3ab8ea50206208c0a4828e8ccf02ec01083cd07e23a94045814902a20a3e09f8fb284b707cc088839900c63d8406f806520be19748f3865b00720164012801521da01e41a9863d107e407c846850706fe040c0a4825b1b3a0ff212ec125041a04441cd80bd0162018c12e8b191ec50976088839b017a02c458c8111162a43ea106c65b245a19740f9803902220e6c080806500c601643d2828f04ba3f9c7b190610e8602b40c180df21de10341a9820c851f07cc03187a50cb648b432e8111073200e403280591fca3d8482f80ad0306037c089838107060836106864084bb07cc031865d24f600e405e80b11bae0a3c21a83cd07ea097479b83a71c950a3e3308695023207cc03184b50996189412e8f371eca061c0d581570296392c4138f2a84bb07cc3d2865b245a044406f825d1fd209ae0c88463022509760f980df0cb648b432e80390222019402c8701015a060c1c0846307061904831820d841a0d6a092c65b245a04441cc8395073607cc03190d921ae3d7406f8125099a436c7f084630e0104960888395073232dc86b41118222425c088828f03e6018c7af80df024a09743ca90e3019a439c0c8840904d602c4582426b80c63d7c032905b00b20b2c8628281055e1e9c91d425d80c604447af90e51b2e439a088c125051e07cc0318025002a1a94135811121623d4c1d190af216a199c1bf85072166097440646678c9a0eb474880c500ca413c1e686670cba335c6a690108ccf03140318f5300ca413c01c802124f6022c6a6814902a209748088fa70cce304467d82af21451d5e05880150eea027a3a1d1a922e50eb605e80b1002a0eb41fa8c948e7302ec0588015037606f404e809f07f22132088c28f03e60494352826b0e72353412e86090072018c3a180cd00d6196c916877d1ea6037c61490a30eae0aac859819102211df63528f268eaf0cac16e4743824a1e5435290ae8e731a9485a426b824a0a3c13587c10f2a1d5a135c125051e07cc3be87430c1211ec14781f3024a1df43a186090f721fbc2e784690d4a00e432680bb0162133c3d58625066a06ec20f826b05e6059462384010f660b742fb87cf05561de42b487390d0a3efc1f08e5e8f570a3c0f981250efa1d0c30487ef08d204042aa87ff03721eac2e7845908861f443ec85d9094231823ffc125051e07cc3be87430c121ee43f780df08d200e408080bb016206ec0a485f70eee1c8c08184590cfe10fc3e8922d0bb2119c0c88111055633323dcc0631e9a3dd23bec1010f2a116a3abd11b073e44ca3a1c74307460e8488a4743a22e0e7c89746a58672357220fc0bb0162423c0dd84cf04c305c43124125851e07cc0928fe31fb6098478782690d4909860318f3901be01947e880391cde03143dc82610cd60224122877d1f92151466b42618f72018c79c80df00721d0a092c063024a107c130875703063d4a3abd0af051e07cc0658039085206ac353868300c63d4c06f810284c3107c130828f019607cc01c864d020202c403280631022226c214875720b63d7c45b8f31030626fc0be8d4f0e8245d498a475783e60a3c20f889b07461ffc06f8e630ead1ffe32680631eee1ffc7bd4757819600e40c187569137107c092828f03e6019403190e320e23dd406f8d5d063a0ca476993069023107c3d547ff8c1235ca20fc12503e602ec01081490296107c09f8fbe883f00840a480bb03e60a3c1cf813f083d1a963268b7e8ccf00841408cfb2145107e0a581490c9a02c400a8f8b1f5e3ee404f83f916fe3e9a130c1250c421364130426b85e20bcc058889a84c3049414781f3007222dc457826b0106055c35288a50852107c3be8261215d09ae09288b7115e07cc080826b02ea3e2c75984290ffd09ae45786210c460a3c32681f30cce107c214881104ba0cec135441f819600e405d806500c641c47ba8fbf2062060c0a58227083e1ce418e82ab055e0c4c88248af851e209c4578eb308523a440328e7b0c461934058833b10220a2411382611ce5) (q (ReplayFast.packedGroup 6 0x17da3e3c46d18c11f06253882a8f731784660478b830e1e2a31fc0cd0c7d0b4e30d82d28f6720f480647af819606aa3d5c191187d03a606680e88c7b157c31e42fd81ae0bf23d4c7a90f8119f62bb867c826f063409b47318aae1cc2248c44109211e9e24e8c768f4b158462f479581922dd238ac27d0e291c4620687108e1f09fc387470d80c21c323bec5cf22ad0e9e01f83a689f3156427c477581ea35223b6c5570ff51d5e06a876c815b017405646f580ea01e46558ca900ee327c9938c9b188632cc2e085b90de91d263098145005e47e405f8c55033a00d23a1c3bb078a110c1ae84588e73146400146fd80ea01dc63346f58a3214dc3f3425183e20942346c1010551199e0dc84d88c9301e403b85508c7b07bc27a463588f2135a267c4550b7a183a232c5770b35107e4258577083e205c2aa807900e601dc12786c10d5e154220fc5550ada211c4258c6523ba1d9c2ce43ad83da159c65d4383805a00640fe42fd8672070216ec5c90a650ac62d18ceb0bed084e20e85968007000c10942ad839a22b2147c5570ac2157c5f442898af615dc5e6425b84b6386c37e8e1e84b71a3476342118f7e1672103c1c9050208420fcc0c90816047a0f9c5cd06be04962778032802b175400a411783f2413a088c111022e26a40f789b0822f07ac0f689bc8223266c4d281f1133902f62bd86310f3a1b5c37d82b30b661472046c56509e500962eb84df10aa17ca011c56522c5004e031802300260444012839b0b120e647be83951ee2081c7ab402580c616246ca83970726364c6c782071b15008e0128063002616240468111017a0e6465b8f810c12008a012c013011a04440f98025017a13340318117024a061c7c182b11eb104960318124822f13340318117024b3cec1588f34822f0e540318117024a3dcc1588f50824b018c0928e510562392208bc0cb007212d43a483cd1e3502f60318013017900960318013004a02f604685891e7a18246b98d8a804b04440098063011a0e647c086090026044403183991f02162404680239ae63d52009c25b011a044401183950732004c01291230c12007c6b990a8804b096c3ca811104b600940f9802302220e54009825b01be023403284b5099602f4065811720de0a3c1444117962a044205ecfef05623f6205dc163013d0096012847a8047096c046811100461fbc30487d108c63882011c01304b611a408881f3020201943e88d5b08c6119422c85f10b7a171c3bb853722a615cc317401384b6023401186090fde004c23481110fa211942f8877f0caa18242a083770f9e02c62b085a280b3125c62a402384b6008c25a847b004612d40888025962a18d2011c7df04b611a4088806508f21f446ad87ef08c611942988573002b46fc3174013901607cc00a8429019e060c0888399011a0f34012802303d235bc1f883f91c2a37a4009833b008a4c546e2401382220d4c1cc8c3b00ca374c0f98183019e10a40128d6f03d21e9420380df011a01646f4833b262a1f1c6e281c90c7a004c32486a3028e46140d583b7185205642ab9170804b00fc3a4402386ee07cc00a825b011a18243f784290f4a033c0c1811107320d9c23480df00b21f843e8838108ca17c43bc87830e8e1bdc0118025008a02c431e83830d460a0418f81ac81633c4403286f4804b18a46b98db88047079c2af84fa802b04441cc825b011a008c05d801505fa36da00ac0b1004a00547b7908f197e1d5c05e837f0c4a140c2b680a11add02f619c8f6f0c4a0fe46b440bb804604441cc825b011a02ec7b784cf022e02f46b7873907f206e420f40bd8c1202f42818540817b18247b780bc822f096c267808d02220e64012801506fe11e415681171add0ab67b780b1002a1ce405081b90ada107a08bc25b004a00541bf808d1ede04441cc8503017b189416e8335083e35a205dc3990c4e36dc3048742804704441cc842104b607cc06f808d007e02ec7948479004636dc6d783d30f9e465c2a0402388f2009400a8f6f099e008c1bf80bd0a060ab205ec3991c2a3cb41e98463111d008e0648083080e0e64210802307fa15bc120807300ca01648be8dc71bce37846ea881503220d4c1d640bb84b604440468399017a009462e80bb022e199c1bb877d197e36dc30487748efb189430387570eeb0e642a08db68ccf02ec3334757867a423a08bc0bd004a0fbc1e240bb83e60444046825b019200fc1cc80df017a009423c80bb1b6e3cb42318117078902ee12d81f30222023423c8025017a317422680c9007e0e6406f8757099e02ec1f7811705ba118c6f340bb804a02f462e80bb016200541bf83c30a06125c77f86248eaf096c088808d08f2009405e8c5d07321d0e6b98da685bb0cec1704117804a02f462e83cd017602c42678cf5066a06ec0a4816501160b7433582ab2486347408b81911b451bd66b98dc68707033c0c18407070648ec0d682af063d1a9667184c88ccf109421488928c8310ec20bc4cb0c490eb641f932e87071a9c351924306b60e0c089435782ae031c55342b19dea1824607884306750a260c180df0512490c35381ab035a055c18e8c0f1d1d0a3e25a81830196007c0588015024a0a2492191850d4e19840d581ad19ae052418e809d05221e44807428984d630a460a425b8222096c1cc839b05120a3c12d8111162a) (ReplayFast.packedGroup 6 0x2c822f1c4410962178a7bcd14f0066041422b4f7781360ff27bac5cb059931ae2e98c6a8d0f0bec3434919923212c448b4eff9dfe25fc25889749aaf41346ab8dda9ee70a841af4b1185fe0bec58846d78dae1e727b8c0f101e617325a0c5d516813dbe0cc831696eb19dc17d8b749ecf070c0ba4f6590522b4260fc4ab183d3d8e22584969ebf158464b4f5d8852109c5d24815902a3e727aac57723253d468a98cae8efb0bfc3be4f4f920e11bc4824f4d87d6189279ed1d305452f065d6849f17813cee2588e728aa708bc2a94f39888a0dc422a4f35930a127c4b845538756154a797d005204e152480e4f2d89c21532624c41d189114be2f6852e9e5715dc67685f6915b1d1c4564f298aee0842793c1ed0421330666087889683177c2f08b4099d3177c258844119d218ba78fc36d060910c6218842f01811f1e2e787c69e37127c5f2412589da0492725c3671c953c661b884589e2720547394ecb88da241a428c10110a11e5e2ea879698d311641b38ecb09f121461b3845a891b1cac24643e398d20f8a3d6c7ad0ec908462ac821110a13c3e2ef8441096233a43194f0d9492127c5294d7383de35ca785c12302ed3c0621386a49dff12ac2578972905720ac77ec4e10a9d3be60f78ef89b2b155c6ca4efb83da23a277cccc9116a214277ac1f11de73b2c428430f861e168a778cef1063d33e637882a48a3b13942f285750416147265dc5d119f132de65b8cba9937174464d451b8bb2146a778c6550de53bb607c9344983f127460f84889dd310641dd4ee78aee380a772c3ab06ce0fea6f3d1e70e053306395848a95d33b9436dc04f02f517762ee8bb68cf71a1433d46bb9bce33ac8d746458396191435d86da94df33045748a6e9dcb05dc0bd80d1014133462738cd098c3185c36982a30b5e3182771cee30ab615745494ee397ca15a45584d1b8bc218c21bdc56b003a025c1bd8c62817b178405e477d8aee1df23e4c07b010202bc05c8d1a8a3713942ba851a8027004c3e44ee1884e10a45694ed5820a1162769c4e50aea153a763c91308d6245a762c91b08da245a761c19902ed1f3e2e787ce9d8311ec22a4ebf88f6116a574c56915d13ae6251849d15c13ade236847112b134fe05780b7038634fa75ac95d08de25d2367c5d30d9d3ace4bd83b112cd3abe0bb817b01a2070a755c4a3093a2cca631cc6307fd3a9e21384a30e653a5e1bb8e9186ba0f1233ec3b10cf93a3e2548c1f22953a0602e924a9cf712bc2ef85770c5d1ca634584af08d61ca2739c5771f39365e2ab8d969cdf15ec8c94c1d887e16d460e4e638b7a11343054e5f9cae18c2728c1eb0545393620d843a9c9710fc22a47698ed24b7c2f94e0399da2b426f3c57b0b350056257846d002937862ed85f2983b307422c4b439686127c59a4dd783ce4a0a6eac56b06ee1c626e3c5770a9a16ac3184daf88e21f3a6d5c1eb1991327e2ed8c9e9b5307c48bf4da783e2359e2ea8d669b47129425189f49b3b0d741e44d978ac2158c54c4d958ac6157c5594d6795a2458c3bc85b31acd364e251849d17b9363e2368471177136360f881ef14312f9e6c6849f093a2f9a6c6cbff09462f7a416d19b105935fe2f684ef0b9935f6571849f15dd35c62e385bd1ae135de6bb89bb09422bba6bbc49d094a26e26b9c1f1142d35c610d85369adb45842f84d6986ba356e029837e999b07ac52e4a09999a13e24fbcd5b13ee128c5044d5b894e12945f34d59913204048d44d4f894e268a6a6cd4d15c6129c4dd4d4d894612944db49bd95ca129c4de4d498886347e02a805108b1194e32985f2887b10f42fb486d85fe21b2677c55919de1ff268ec5670d0928460f881ef142107660ec87fc9a331b4c2d782a299f307c464d4cf581a20272125c5d30495338e257862e8a370e1423785f10efe1af428d484389ca160c4214c798a2614341bd8c78999b22d41544cc9852a0a8a465c363119532de2ac8cb6998315742ad8a68997f10740604cbb9976159c2b28a9899772acc2b48be8996f15742ad8a94996710642694cab8842134a654c4190789327e2e98c60993713842ac8c9583b213d242bc4e10ab2215a648c3e908321154222844318a931ee20c843a98ef17a429b4c73834e261a4f1c12913c5319e8d585f698cb32e42604c6398aa10642004c5f930e316e238895e988f069c4714c4386f231ca61fc2ef196930ee0778108985711c42378bf898533a5428947c78bb21f1a612c02d04852ad605f8ab4983f1cb463d4c1d82020a9260ac295054d304631b8624979b156462d4b7f8d5e1d921b2c36518a92dd68ce8902962b174c68c4b05a5aa46ac56841e3883a2ad20eac1e303aa143255ac24300623152553c7e5102b20543ce49bf833603d40a049b181b210ea45bc53909ce221238cc5390e3122be8ee88ad8ece166a452c6091b51226e214859a8fcb17743f2489389c218f2447c469234d22162f4852c90ab466c154473b8e561cea425c01d03f9211e633919d0ced1e5e3cb85f090870e1428d483f8aee470241ec055080117d677085f490571b1c3cf8630904f0dec411c1f70a21205696f8ad0902315ec67c480d832a0302405c68519211ffe02e8cc88fdf157c30b47e78baa203a3f0cc630aa11f7e0598243005a04fa39fc4af0e7d1f662bb88488fa3157c60547cfa5fe))) (q (ReplayFast.packedGroup 6 0x22561bb8f66912322cc44a849d112122ce24f84a3116549e63108d3e90af174442b52778ade45b27d8c1291f6149be2df85c90a5949ae04383e699f30a5c67c52678ada21327c5c56b0f9139a60a88e689d933e2c76452658172164c45b47b380f601fc3d952638b2614c216ec5bf05b949861839274a4bf05340d5525d852209ba63cc56b18f1496e2bb90a2a4b315ac285433386ee0ccc84752578ab6129c3424ef98ab23be292ac449092935b66b687fca4a710041fe875b86ce0eac3ad4c2f86e20efc61743bd877a125278dc6131701273625184a71399364e6c98f1b17f9208e2b6837d1045494613b80d3013d493e27581f5211d492e2ab8d10a48f1294342510ba2163e72922c55f0b39343e2ed8d0f199136365138af703da29b2666cd8d199a2ab2678c55f19e12fde5fb8a4e854716cc1515241a4121c9291fc55f1acd192e3259174a3ff0fb406a91fea47b06e426b523b896a10e291cc3f518a518fe066863e83b315640ec5237924607c44c952358bda0b52919c29704660bb2918c1ef1ec908a697d8228a45707b48bd4c678202319a7c7c2cd05a2067c7c7811a98cf4b542348c66a063173429b82c5a3620b126e0cdc1073640c23c6c01b0f190b16162821ca44707bc6b3522189ce487e2b583770a152bce1018af2a0ab15b42864f89884a168a7c3c37708a93dd66f48edda0aa089c80a4d9180b601740308d909db7188c0bc4ed78c2618921d3c157007e031c0448569074d1d5606f81830ea93b3e62e835d0069396602984549b8f0c1c14d82e6906311044184ac19b8e2b0472c45138ad6144a729c0ef01e6125a6e3c1571cb12d5e0ab814b1ca52c762de8f748e732d5c1838b1c8cb3105439c45a58aae1694363854d1b8e169c32c45a58f3e1a042d286309cdb134c06c84d69cbb39740a8814b1cd9397672e81571f113b267648e389cd739ac7164ecd9d9a053476d4ec99dba05347674e6b9d92053476b4e599cd6052c72c4ac182a23e1a3b4c7690b4529de90f8ac103d629da90fc1ef03da298a90ec03b00d90b0e111821f058646c290dd1d3054d00ae015837ea43337141cd9034a42f090c137411381ca044a90acf71021148460e28c4ea41b0394099520b85e205e23cbc1850f2d43ee0c190faa40f149410f4e9187d23a42902c47d028107fe28381fea40317bc2a051ff883210da8fec2b9058647ee29085cca3f30dfc0178108a3eb1d240a151f388c211ca8f8c03700d947be05980bf086d256623089589d23106474851ed810e24428f5c13f23af00648eb51e985360ba28f0c05500660dd40ff51db80ee01d472a51d7805e0dfa7b9c031005e3dca8e8d05b055e4312338c6990ce1473e48d84af122d473631b84daa38b139c97151c183b60872757ceaf032e05da72bc3e104a5204672b8810a37f25240d388d8996731d42ca4737996612520ffc05503fd12ce259813324261cda6d3c5631b4d46ce2bb88ad22f50236212836d0b361efc04651afa29e11528d5c4a10d09202e2e784a7101522be457854ca33b01547de518f8aae15845265189832a01f406c9246a307065409f517f82c6065409f8021042945de8d88220a03b04cc80e806c9a8f104c6a35175881a0d4c1c3516181c2060409947af8976061c3d7475380721d4a3c3c1910f0d30f61d38c3d0159455e06a841907da027c00e83c2a217442c37751558bde11ea8a8cda11f39452e2518684a24b11ec22b510ba646440a882c1291a11440e14b82e8a1f7032c0d4929b00d943c614b85b6983b1b3414b8c1d0b6d43be2f6900d2183172416a50af8ada42a61998510a147158c7015091813630ba796c5591e593bf62ac8efc8ccf18ec33348278ade209a3fec5590ff9423e2b592fc8f4b128c3d250018ada4002845c05d24750cfe06a833e986f01748c4470183063ea231fc39f007a01b2000c63f07324614380800f000230da68ec5d11a3942162608cb90c65420e14380c0a0eb127c3274093a36e024c4024cf999f23e72837c24304ed419625591a09ecf01ec04083fe9c3f1ea470f4eb980fa01ec05780b71ecd35f675c8d7ca09f480401a50278b9216ec167501da4261972295c52b0b99403e17881b902f9249617d8924a01b17b4299500989461f1a802c443088e46da800c4eb03ea14320eac1d504853fb60ca91b69fcf415c1138dea8e6712bc3994fdd846609327edca2108e2289a7ecc2971f910f661ec854c9faf0ddc2004f9b83d63e6a747c49d1d1d3f461ba844508b12dee7e88b7b093e2daa7e8c49d09462da23c9c1990f26070a3d9c7b321053ef60408fbc9f930bec1744f63827a3d8a565c625159605e27dfc19d236d315e0168c569e233c440bc817d00fa3e9c07792af00a600d47dec35d00653ee61e484e906ba14427d4c0df02253e9e018802d0c2646dc8f880bf18bb317401a4c2385a2308c166477388863b02241d3230ee6120c1744139827205dc0cb80fe99fb118c67e4f9d85f60c827cdc31f0de219da7cbcde321520e548574eb78896125424b83c5027a460a5bac23316e92c862f68f7b0b992c465888b20946f0bec5804a2d807201b2515ca37145628b275aceb71d6908a60f582289f2307ac33b4f8f85a23df607c85cc9ef70a747bd474b809e1d2a7bdc29f006528de17f8307146d2d6e221849b02ce46a2590cb5b060e) (q (ReplayFast.packedGroup 6 0x30c6b18e3101b6035c71e8e291c724a74000402983a63362003c4190409000e7188c41000e04dc001400b886e0d2421d4003800e38e401d80031c7a068471d800b1c5e01fc1e38b791c5a072c0318e251ac600a4074828104f900a60c1818f0579002e71c803b1ac638f40d08e3b02561c248ef8291005238b413d82ad001603a4155927b1c4900a671c803b1ac638f40d08e3b02561c0c69d80071c86000c0148b791c8a01f413f85490e22389c074812d10e1068671e81a10521072e0018d5d078d0686003800301022de47168e390396164c722400b880e358c005805b1c660ca471a81a1055e4a2494f82ac8397101c6b18399001600ec02d82830396089c7158e3306720ca47148e35030a4a8c71781dd251249a4385838884fb4a0471a41cb9ac6002c32c4007851a100c6b1805b000e000c122838d0c460a4412c82651c5e38ac03b81cb1c6645f41948e2902fa38d4065818504fa4b7435f8715053d0e361488c41067638ca15ec2bd1c690c66278853a807700ec71685151c7214642c78e448077145472191c31a1a00ec71e8c0f051a0bbc13b856d0a7500ee28a8d0d1c5e163c7228e391ac600ec72042e3a362087a15ec32f1c510a7e09f8e268433101c1c8877080531494014421781b2106c58c4137886e38cc06d8c0f067615bc146412f800e04ba010c0db2499001e71c800708263902003ce41000e38b401681370632008428a821e826f001c10b8e2c800f04dc7128007055e0a7c71a40079c720af47228519026e38940c8846304320374010800725210a7e718800305560a7a15ec2bd005a0b8a15ec52905790c6601682bd05c701dc28b42bd826e389410c81911c72118c06e8cda853f0a7c71940219c7204dc71280dd0042009c00180c30016030471e84191c821eac71d429f86520c6210bc02d2541062e29391fa826f04dc71a8e31057a38ca09bc0f51c4e0374016838d0316489410b841d1c8238ec09b82e30a2d085e1c680f901ee310410b851f1c85085e2ca838c83170e3407a8e27031601d410c829f1c5a017c2948217040f081c72045298042009c00180c30016030420d8e3c8a2f090c717438d871a391214fd27f005a087210cc219005a087410c829f1c8a0a143ff429f843200b42c242558a5214aa10cce2d04f6309471741df853a35c46bf41dd80be38bc03b865b06b6068671a818f1c4a062c941412f8006046a037c0cb00d900ee01d8193030e38d47149281263500ee1cc800b082a018413f8077042e0d6c0d091850cb64ce409781dd0a3238b48e182231c560aac01d806f0432389423189270f0d077603b827f082a04bc030800b25ba477c0d093390732000c33781dd1c4a0864716870f252d04be030800b03424ce41cc80031882145433781dd1c4a046c94b829f01f24a1466883831c55000e0018e38801703346b14003801638b40978e25033e38d4140817f0336389c03a81df1c7a065c71480cf00be358c1cc840724da49a412a80030a32145c722400380060e24113834f1c5638cc72187991c6d145e05f858c89ab0e4457f425583be38f40978e25032e38a472084bd1c7e13541cb845d176504be94981df1c7a04bc7148407019e00046b1412f83be38f4203800b1c5a06540cc8d631c4e390471a80cd08c604ba0efcd631c72077c71a819d1c4e01d40cc8e29019639040cf8e2519be002c716841304d633f48c28e3104f619847178cd724fa38aa0efc00b1c5a05fc05f80b30502077c712819b032e389c7208e2900ea032c718858b04aa1a8c28b4255801638b402f817f04a9162e18e8c0e8a2f304c0d6425586b6081e2098e3883bf002c71682af050205fc05f80b31882081c0ef81151c52032c72091cb1c62117c7198e2b18423c5c71f82650c81081e0058e2d055e05fc05f868f230a477c10382271c5638c47198c2122fa09547148e2f019601dc0e682ad0b1614542ca8e44840f002c71682af040e145c7158e2f1c6249f612a8c20986f078412141df832e065471286791c4d002e00581df1c651ffe93e8e34801738940598e31052238cc71883390652002c7144585a51e087a1c6c62d1c81077e160929483bb118c1c6400b9c86358c0658e3502fe016c620800b0556471c10e91c1044638ac0ef81dd1c5e145429385250b9a38e47228415251230e494c8e37243a0e6c2268e3e8017390c6b180cb1c6a16147228e3902fe0a1420a9293186e1ffc03b800b1c5e0e3c28a8d0ca547095414652a18556087294ed2931c494a5610e802d268908668e18223250a38aa004c0d70479001e003800904313df607b8f7ca527118c720528f8a4a390a944c07704fa49b2942c2271c660b047164cd986be3362924d24903594a0e3ba8e26a5030ca4719527f858238ca93ec2bb1c6519661cc8658a4f705fc94b511f9906440a291c2630e95147e291851e9c2f15b474a409185e602440be4e07863e1bc47284d459a8a381c1cc911e9a8b0e441ca8e16961b2b046a247398e720bfc17d8b0c9c933cfc1238e48a2e3006c04f826e8e1f0aac387425d894a0972493c00f070d249649289269ecf23dc47681a71199290607d813e946f0bfc51b4a1f943e28445204f018882119a2eec5df0bb93a1e17d91709cab128c78047b385f61eca44ac56b112922ce119808100f601fc03e80871d0e39541d8812910e1) (ReplayFast.packedGroup 6 0x7ca67bc01319ed085600982148183004c0604033802600ca8a7c013229d1d468ee8750a01315a4804527b83ce45ea938c013017e47bc0db526185f2497e2ed8652a4ab15bc61f46c98d9245ea926c56f013609da88ec65524891b26364874e9f7744a488e84851f75029605287e90096116232bc1a712b9132632b84c89fdb3fb40be5239832a05840dd452f843614ba675c5f119d613127becf7d023548a614a81011ed9489631d82f124e102f610580bc84130a6c1048303056547ee2ed87689e8b089c7a251f1a32a11e42bc4fd59f9a36dc1138fd4a3b711f41e151d98ada45b231ec56d09a10a8e3a386cd054618f28e8c2f3013615bc13c51cb85e615b46084f5788c63d5a053c0a700d946b62f4860e9ed747447b542078aae081a36dc0530db546962218674a34317242df85c50b9634b42994edf85360a5c55f43558ad60ddc1aa43dd87ba166a262c5610989363627581d30a1933366668d8c9ce339c40a8814d1dbd39c6000814b1ce127ee4ff84b113f5203603e880ca26f3a2c06490988d931b2474d5127a24e44dc1c891409cc301cc03c8e609d0301d474048038aee200a8c8c1291e1d16962bb85a4a30f453c22c50b388c2117c859444b889611240194fc98b8e3f22896c407081610148964d4f8946353a8b0c41d0789457e22f811296772ca45a483851675456605980bf087544be2588aea87bb0f741e7854c905320a42f85117a30e044a88ac28b2131442e06d843a9d0b01dc0398e84a10f4bec1165085813615bc631507f85e6239283ecf870b8e423a3aec123221516d62e8875c83b317440ec44df8c46137a174d3230e5a0ba42da9158a0f7109c2d1402b802e00aa190c321261a2b42824c5571241009e0138108a073157c338501589ae065c08f4fdd83de1dc269ac0c51a69047e73681bb09ad031e063811e9f9303fc0924f9d85f646b47e44f7796d612944e44f4b852e3cf60f78e389e570a5c71c4f1785de0b82788c55f0aae26423efc7df04dd311e623898a9e17052c7ce4ef5860e4b32779c30723413bc6214842517ad38160c08e049d6f158c2ce4711807a1c42671c5df19c50efe1df92549d3715747ee4831893e20c271bc02d1c6d35d62068d749c9318ec91e44d5880e1352722c0c523e1351e22e8d469c87052c8b0469b82da1a6a0a0c1610281390603991da9c7f066c8ec4e3d81aa48e271dc2ef20dd20ae2ac882a9c7315647794c618ba6318271bc0191d6d38d630e8f109c67157477a42518ace09421f2c4a307c935fe14e8d7e9c632ec42578bbc9c5f03446294e2d8b9e174c57a40bb81a202ea706c05123493816063925e9c0304240298ca4822706240894d4580ba063c96e4331809e0d741f8837e864f0c9c198862487130e246a2839b072e0e4c7024389871238041d0839d1c19380688a83a31c010e261c49116802300448714e2b88f218dc2694e29820e04140924c47988e254a12ec1a704b9389e2198d549c4b12bc8424da1875631ba6b6d1e91ac7048c6364d5d843e470c275850c9aa712bc93046418ac21902697c21b03c9343616b838c8cdb15843364cff8bbe0bec3bd8da10c6533f623c845699bf11e408d80ed01f2115a660c4a10252330266ccced0be5335e0808f0a997f139c8474995994a3a446374389871244ba45ac5390f1d09362b1824c89eb39b421b84d2854f155c795420f89ea22d415341158af62652035c56b077e0dcc1ff400f818a00dc035865b245a4824039805b0322104c13584632452003c08a820f071d1e5e0c387969917021c253915f04a531fe2778242915b157c2bb88ad0ff91eb63d6859a85cb15ec1724c4182de0cd40df4c3d81ae070a606c47919490a9e14b82a685c70b8c1684b198a0614ea58bc47923212bb625184271ebd19c60f7892486df010c1b78671011524962e986810c2e1ac436989249473159c0f887470d9a249615184f48fff488c51c47bf85f64b323d5d00502e91e667758fcd1cee3d0c81c903f07a630f23c3c18303551dc614b8f3c8ea714941114145892a051239dce491e951c5606880a28977104c25d845d070e4904239471187421ebc94d806e8e1f03843a9470b82f2012c0bb41c1815e02dc0e04709846609f2381c54f1a5e0b9a0a0c0ef032a050234dc0d10d1f012c04f44c38d0e2c5a244c4c30e761222337c49d095633fc245466d884a0c3a1a4c5b9069113de0f784f705511966638850e8c83109c2cd458da0fe41241138e228b17162c7e69047097a40fa2c5c58b0b1a089c7ea84bd20f916366db84bd1c41162e6a9907a8b0b2bb42f9452b86f21162294c2f302ed13de45a84f68a4f129c64545179de2167226fc40107fa0d7462a43e3805e007408440658102019465f403b80763a6a1e3c61f0c460d0a1dac5bd0b960b3a1c6c63b05e231fa1c4cd45073e383a172c55f09be166c3df84f2857b127c2ad83b107c620c2014c06500510a7e22185d52352116423483671ad909f62ab8ed2840f15d42cd42058ada14420eec3751d81072e6e392bd04720b9409941a186ce0eac84841478066453c78c413781aa0272097c56f1eed04b62e485bb059904ae1f88d9c81d3249417f83071265018e1788346800b102406483d3090a04cc34d9225028e19b41da8005011500ee84382472029000e0678c0c8003081c0978e250006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c4e74ee58e8e47743fe8ee51e594ae6250849f13dd3f662b08b389e173f6478592d4960f19dc5834eaba57242ba5a1ceab16854b9e2ac855b166d4b8624f8a049a5701fc03d8d2a934f4b8c4d352cb86660ddc92792b983ee004a647c4e119de4b2c8bd4bcd8946203a322cc8f1e5a2f3413f8644a153188c8544891893222424dbc9b7093e26e2725c53f200116de2bb84c489e713842798e4b0b6d3a562ab8684961f15ac74a8512907f0c1c41f477d8efa2c3c92fd2b912c51df63be8b0f125611bc4944b1f92ce11bc4ab47d991b211bc46b477d8efa1f644994b0fa5c2497c58f8e59161d497e970925f12a54b96526907514b1497e17f925ea5c707bc66452e181d220fa96dc5071b354b6698d91d0a5af0ddc6cd44bf897e0c8a969c107020a31c2968c333211e041c082889518e14b3e6cd8fbd025d299625287ce9423284450f81ed14c9081e214820687a31db41e88206a59b0e546fc52cb83ce0d9c271529d8946204a09cd345252e03dc09c49eda53a27b2639c8df18e6253a964c5d324ad43c62e990f0a14b155c7734c7989d231e2297c4ef0a5d38de0178e3689d313a48524e6180ea398278cc4451e314b1630e861b20dd30762e98c1c8913127424448af8aae22ba259c18d096536be2e78dae8007061c001408d8aca02328d9c55f2365154e2af85571699138e926855321210da61b484e309e54b0614a8e32a57f128457052b988de25ea95bc01d0132014c63152b592de129c4714da39b4627d2658cc6f078a02fc6588c6ca5632b44589cb130efd375e05f8dd6a55f11442e652ad91221f3a954c09700ad4a9e6d18a05093e27d26d1c4a1094e2f72503cda3140e129c5f252a58372403c077920a958b0c1c56246d78dae32ba951c4a318c14a864c384a511bd4a7e1838cae998b098c6624cc1a68a4be4223845697b311042588cc093e327c42538bd8995b15ac656529d893a27ba4d2c9a5094e292a7c2cb37094e2712700c0ef1c0139ae46f84a712d939a649782ff129d001686490c7219a3eac0028e9c96af39ac5ab8e691f093b562e38ed518e14a6e22d8d0b1d45353e94d84a5094e2cd24d0cd4f149212944d0529b9382128c4e14a079b46281a94aca4d094e269a947c2df023149868d88532a4b336842a849f19402127c4f84bd989422f625c2cb8509462db28f5c3751ef142961b992588cb304140838658952f0dd48f5444b8ac6158454b42e38c7645a20cfc44b092903b62dd85c90b82171c17180ed0236067c852432d864a0cb28f5c4e706fa2f2a8f4c377086546466168e4ca1fb4a1426c4bdb8942129c5ed4ac995920bec56650a589d6087c096500d91c2069c4c44fb786fa31c2656c377195a3e1a72cc5f70f061bdc3bd4e558032028252acf9114a938c638580a1241506be0d783449b1f363c5e44dd7991a47ac6364d6d9ae62892649c61308861732645c12704492f2e8a78b2097570a148524ba788de23ca5b1c5c71c52115a5a8ce5908ad05660ac92d4965f15a46454b2b89424642378c6770de21dea1e0c56120e90ef624a83bd0cce0f046544ad784364032561c5611ca9274e4e984a717192ade9478ba713bd279e5d684a713cd278e14a8dd68fff02541bf4781884e2eaa38ec2df21f919062bb864088ff0c1c83284ab02520ba43cd43219c6212ac2588bb2856b0bcc13dc09b02f1072e0e58964839b0c1c9458d6c8397073449a827b12520c1c5688779264647a40918c6d0d9a0a6c2e7855f03961f9c8d58153054a2b5a13dcb2b15b60c1c38e812318da278a0e6c149039a09ec1908b2f03970c1c14d85db15a221247db87790eee160499191530daa371c95e82b50566048c0c681ca86430bc45958adb060e2b4438e8b050f02048c08086eb02ee31b40d181b9177e2f2c6498bc484f72d8c561855f0ffd07360a48a3724c22b443bc87772646454c36a8b510642176c14d91e905ce0ad4159812304f606240e5c0e5039a31b47db91e90bb6157c65787e708fe2b5c6d381ca86432b443bc9323156e0c846d38b052206068c5388101024614a25a8ca371602497c5a846db8db6026c75140638c7606e4031529382a62c1277ec55f0fcd2cbe55b9231145d2c4e2bb911c93c7278c5df4321965e0c845894a37946e2c4c51b830716a11d163a286af1df9316e8a7845697972f2c62d8bc49ca7394c700528f8942129c5d24ba7893e276a4f0c9e1094e12945d349e193c2128c4ed5289a3de1362942c0b5017e06ea941c04f198d3a8e8d48457088e3fb274fc2971c650f5e1eb8ea307a60f3c74f4ea3a1aa0f7c75143d79d4a43b41eb90d69fdb3fb40bd4a139426288236dd1a908ae116c223844506fe1b6c0278feca50346dc905427d846615d413e8b7f96fe3ada7b9cf7306fd284e0f88a128db71b6c1bf527f84361504299524d85e64932930cb6317962e4c9308b2a811f023c1384eaf8eea3aba93ed00502ed3b0e0ce8ec2a30f176440740a381a6028a009c013230d2036009880c8897004c2254fc980263f22706c0131c1938a60098e288cb3004c32c41b7802606da092c01302494676009919c8043004c01041478026051a590c013164131c60098c70a3c3004c8f051af802646ba841c0132105462600991889f7b004c7de4f7980263de2218c01308613dee0098f7a98f3004c63c41f38026) (ReplayFast.packedGroup 6 0x1b34664877f0d6617bc2b68c2906ce10cc21483a9003e089c82f833b20a11da639c85f70ef24774051856d0efa0bbc2f78c2906fa3d24117867317ca155c92c8cea8e7319cc3b487390ac249742fb877f0caa108c2d147399652109439c47698ac21cfc33987691343278464f47698ac2176c21287688e7f19cc762873f1dc24124158473f8ce62b8c6588a8f056102c639f89a30ce62684238903b0bee26ac3bf8a310caa02c24d0c9a11486158451749ab8e7e19cc4d0918f193d268e33989a3146a29242ed85f30ef24b24530473f8ce63f6c5138a211446108c39cc5610561028e339873f0b9e028c23889e10e722c8c6e68f5e8e7311c44f087391025028e339843313be1cfc53780a3135626bc53a8b3513862ca40f58425010e39d24d7c5db0be61de43668dab1dc626ba4d5ca3719622afc54791fa8e7f19cc39f89df13562cfa537c9df0ce6365c53789ab150e26be4d7847113c2204c53849af935e29d454984a710252a1e2f781eb05be402a4d5c5f70ef21b345438c6113561f3a630c9af14ea2a4c2538c9e94df173c6a68a6f146e325c547c4251dc22b624d5cd4f0bb626aa543c1eb1b56353c630473f8ce63b8c30a85610ac629cc5478a870bb61cfa537ca6f1a9a1f3a658c56115c528be3e78813146a11c451749df8ce63dbc4d085ef13be401c4098a2e93bf3dbc4d087ce8ce717bc16f877d0c7619cc17781191a6119ce339846913be2c9e59891a893bf365c4ef8b268ce71df465882ef0ada21348d68fb90b8200d410291c918a608c433982789963365c3e782a725692cfe153892096630f8c6584b2d8aae15845d6847117c92c9e4eb8813164e11bc5914b2790262cc24efc5cf165a277c40986850f362cfc5938f3b16492cfe2128b3e93bf129c24f89de967f173c2bb8c9c965b34444098b2d08de2cfa688c4a725c12cfe4098b3e99d72f5c59a92b9102528de571847115a5275e4eb846f156d277e4ef846f13f1280e25b859a93cb43e434249d3894e274c4f383d187a227924e9cceb084a15dc1d28a0d070a27f228dc5f125be344455b8a031b46274c28d89d69407173c25383c119d6280c2ba8a048e7315842b18fab150d130e2618a37070a1ce2141d0c521920e646f541f9850607e292ec9e10f9d1f0621287c0822b497492d811521454976852890ea4a314fc28751ad8c763b5a8b3c5650ace29ca80bc5650ace28527f3cad10eee17547f38cb7101d3f9e4f88b6d039a3e1268ec5d515a2203c3bc8a1b1a3a159450a4a1b943615a45254f779fce405a4e6c9cd1eed43766078493025d07960f285cca0a701fc03d80af24b907960f2914e9217242c4884fc9930a0ec44b842af855e37fa786d05311fd045e08b8dde998b158c66c47458e8a45ea523c04d198919165238f0c86d70dac3224a6594ca24f2765c5c91f91322608089d48ea31db43a8851c94cb11b449c49d5991227524d5ca651a22128c4d5490b9d96242a829c8f708da23ca523c49d0946291a7cbc0bf027d12a625491669edf158c2b08a148ed7158c3b54ed59f2e414c76a47d18aae1f42766d0e9259a4372343c687092939767b79289062d000672e8ecd000125ae0cb928892af25ac4ab436598c6012c09b809d07f602d41b25197935a1f3a893c5ab192944062cd8ee588423b927d5c4711525375e47284a513192f3e5e78baf07622f0a63dc57713312d4e6378efe8e8731ec1ff46879b3a375c3a1400598963d6c7d580e50009130e26183070d0e2d4a7a4d25104e136267a4839b1b1143e625090e5894a2f5a32bc657128932562e88c94a1b311ac496500da01a2542503c16d07fd27de50382a713ed41b661b826e9d9f184c30d80351d9e41b2868c54103d1433e35a910a9b9b37345915077851244020a1c1810306050c10085889c3f0e6c7644e15890a38523d4c7a91c3d41c610588e0a0a70e7c1cc90a6873b449c82983a1073a386a829ce0b0746448a81dc429084a2922803c8ff08e223da076c4e701d925768f181e492af255c213895c9db3129c68e42af9b320abc6e9496b885210944b54dcd884e2ca2440c8811b91372e00881ca9b6725f425889849867115444a914e974f2e9c47f48b38c7246b2446cc331b65222e6e683931b95220682d839920bd21868298ed9202520866e1903b073240ca3fcc88d1102218441087f91166222a6e7d0071b9e0e5c6e6500787360e8c8384dd1a00e3742839cdd120e60e6483b508d9e4608d2836c4010775401e836839520e53c8e8ac831a806f00e401b80009dab37741c88dde835b032c0d647a98f523c8a61ac46918691eb62bb87ac8023004476a90071be5152687c90ed0a924232863c4330711422623190ea9fa337e487b839921d13cc62128429166936ce6d990d89dab3cc41c88dec9beb086c7c74db39bea0e548724bdba31626c25e8c34b068a46ec18d48a59b6e22946d947d58c2634c23e6c7d508de1f325cbd089218e433c2a4852521a127ae44a83771da9275e5e884a113d527567e8833293a72f6c4f9484393a62e5c25389d51086275a5ccc4a3093e129c4ff4b97972e2e344218b989fa322541bb856b1fa2318c0268013249e027405a80d518aa465a796c46f12ed26de4db84a7257d26b679684a7093e26b2796c9ab09422a424e4c9c9094e127c4e549c996d212844e44b6d96da)) (q (ReplayFast.packedGroup 6 0x195435985610f9e129c4e983db0d76166c2bb8a0c850f30ac6c742718f061bdc3bc93230d9a2dbc7858ae683cb2eb40eecbeb17ba178c5ea41d584360b5208ad27d08b102862e392d308b1006600c84690142392475a40a183aa045414385ef0ada30a462982ef0142007a0eac01903aa077475a856d05e209c403f87f91485077600c801f0bde3ad4385850c83ab007c2f781150ada0bbc13882791442459427389af1c2d06ce4db8454822b00647a78b1f0ad2202c3ec401983660bc408a801f0bde0cb400c856d18520df41ba80a100f6095c0ea802d0cb107564f7803320aa0a7429f40a18ada09dc166853f03a900662f781b3065a045400f843305e2344c35a81dd077600640698d0b0142006c4e44019a376344c0f2832f236e00b400c802f0cb311ec7bc432fa3761ad468991e305e2482c0bd81b5065e413c083810516f231c458e86591d810796178833910b2482a0eec6b503ca110c0ee46598cb20a7454b433d9caa0c9a196c115036618ec178832d0ada21343ea8fb9006a0ca408c432d8366268408a432583720bc471841b3822a007c0d984e7064a0a1c1028c53059b15b4177827700fe139c10285ed10460dd47bd932719263ee409382cc864b365c2f78715003e06cc273811523c60a741928d131842365c3e78119152e200c0088ab6864b0ce46108902836704542f781b30ada0bbc1438c290a7e314c800906e8367365c2f78715003e0c942ea8d97022a344c35a8c2112060cbc06b81b316f20b2c6188c6d0a350c9631d81150672308426c41e5878a31ba08ac01f022a139c2f6832505e207942b6827104f20814661809506ea4c9c7bd8c931b3a0cb419e81191f1d0cf619e832b006a4762196c5ed192608947c785ed065a4abc91a8e3f0a511fe642681b91c92090c2298fa70a510796192801f022a1c2c17884e70bde07944fb8c290c3e478c1a5829d036a1fe44e449f7803e0454192870b0ff226da0f2c325003e045438585ef05e2139c3fc89b71852186c30f91e3053a07940da89c988f64a6c08391ae83cb0bc42f684e7068e0adc18882bb03c91fe66cb87f8936f139c1128a9723c60a72385c2f10bda139c91281b9100e018c15b83110576478c538861b03cb079466890050e150c9600f811509ce0c942b682ef04e209e410289af98a64c9c2f68c2d0a6d240e31d84d88ff312649564325864a17bc6cb871593ee1f3a192c01f022a139c2f7863b064a1fe4614862323c60d2c14e871490072cc464647159b2e1c523fcc115064a089400f84e723c60a7454b84990172164c6cb87cf1a72200c85043258c76007c08a84e71b2e17b42e783250c46478c4d787f9068e0bdc15b8c930f9e26dc4e489ad0baa17dc41487790eee4b7c0f59323183a454c97289030a8e18c23fcc1151b2e007c273832523c626bc14e87158e2a040459887cf136e35044e447158e2a323422c845b00ae453c2668ed50ff126be00f84e7053a186c3f48503152e00ec24c9196864b139c288837506fa29c41928335135d29c631d8f32935f18ec1a3861d135e02bc05c8a6f886e136214ec29d1a5d196629f858f08f6451c12d82888a1b0bc431d9225100e018c15b82bf0576478c29f850d14de49442e3865908b129be30d837d0a02079208ac5ef022a28862b682ef144209c2286c50d0b821892531cfb9006928de29f9054944314fc4f0d00104850c9e0dc92a525010b36193833b059926be590844d1b0519ce8a58a22803f1df44d785ef003e27843398a63003e17bc3be8673135e278451b8a2115a21de436692d5020246a423482b11e6237324f0c56d251e21324d7c01f0ce626bc4f08a63968645243e749e1803e26bc4f08673229217dc3e78c6d0ef2048c9918a631606128c5844a6394c6128c59c923314e5298e5a5923314e928de55c85d5179a2afa517c4a3192d28865818b091602128c6d749e589461f9a4f0cab914c62afc8048aba93bf155c4ef483f9442128c24e8a908e73208c8f544719c921df20dbcee71241007e2ed801f146e06dc596873908da11c45178ba28e73176c2f9877722a61ce45b5929f17c91ce62f9877f0caa4b7c2e7880f0782364c2db8bbc836f28dc00f85db0be21dfc3bb865522a606dc517873913ca203c41f8d928e73176c30a855713c21ce45ee41b7803e06da521c20525a642ba51bc8130bb628dc2349229235128de00f85db0be21dfc3bb8655036e28bc51b81cd13c928de2ed8615039a2782517c561179906de2ed81b716d620fc5f241b78ac20ac466c84250aee2f2200fc01f0efa17bc31d880705be489408c91d90d6a30840db4a21954641d454949ef8ada13ac63880951c7527965b88b6b0aee226c5ae49e1901e492c4efc56116e1270e54c83c1155126be00f877d0bde26ae16f89a3a44a2686610866690274294490476985ee3d443bb473fa4b629a239cc30720c919ce2ab8fd88163155c2b089f48147158483d401f8ce6007c8a4801f08d21cfc33985cf0bb617cc3bc80a3165a02c423889e10d0902c62ed85f30ef21b342e789ef113204048d489e48147176c2f987790d9a007c234873f0ce615844098d591731007e3398739003e2cd459189a30aae2ce200fc739014615b43be82ef0bde30a41be8f49238219cc39f80b10ed2007c4d089a388520ac200fc01f0aae2eb200fc5f70ef2) (q (ReplayFast.packedGroup 6 0x434417141158bde04544d58022822b17c401182f10bde2b443bc87770e8e454c14386450ffa0d9c08a82df237608d2322c92114722ac45408aa11dea29e2143cad10ef2175408082870c8a13c46ca857719d917c62f7802305e217c40bb8ec3200a44922f8c5d5050e17c43bc81010ed21912143c5ef14ca0a1c4858e9f1d8919164908a391a7a2a022f1c33d1c19176e2dc86248a1b007c0f3923f003e079c2af85d50a190cf6018884a864b4b5466b9102839b0c9419e91b682a7442428c906880471df45688b1315a21de436684f112420734011815325c6157c3f384a514c1054e5a58553022312943f340239242073408882ef004615bc56887790d9a18ec2af87e70942176c44c815325d2456a2edced7168907364e3892115a21de436689a6822304442788d9515a21ddc3f384a10bb63b9c5408aa9039a29e22edcda724b62482088cad10ef21d1c278811122f624846d389b28a9312bc4fc451b8bb6278c0f24023804607940f3923e8047157c0118ab90bb607940f3850da2c6138449040238aca07940f38023094e07940f3856515a21de43a384fb06da359c4da44c5825247d21eec45716a247e422a43db973227b21e8c37718650a76277829c875b127495c432f8ac23a9a196c5df1aa50b3617986da854b157c7ee429f8bbe3892138ce53235102ae8b6826902f205f40778fbe803f02ac0028ad10ef21d1c00f828f059a0a7c4f28270853f2b443bc86cd0e8e4b7c2e782a5065a48c496a83c114c2040414f8a52865b28ec4498b86859b0a3c568877722a61dfc32a85d5059a27945f485771ce6280c40742cd95a21dfc32a8be1181216dc5e2401f83ca2b443bc93230d9a1d1c055801f000a17bc147832f059a0f440f783ad06590f467738a3c875b1d1c8bd84fb06da2d92197c1b90c760bbc96a8101201e05dc091910305ee018c13490d122d90b367738b88854b2dac9188a4883cb2b443bc87470156001414782a5059a0794138c271065b48c40f7917b16e10b364f887e6854b110c5988687100509c67738a4c83cb2b443bf86550ef247742ea92230fce4a5427080e319dd06de8e48346815702ac0d9c55f036d038e2bb83dc8157001457289210ab63b9a011d127101d007e0558005003e369c65b8023142a48c453e40239b4e239c6d38ad10ef21d1c91881ef09f60db453d401f8156001400f891511d2240456887790e8e17540f683ad1e3e008c26e85ef15ba15042f690a315e62bf2055c01f000a175456887790d9a06cc0558cb7123a203c07182a51f222e12071cad10ef21b3400285ef11f20aac2a080e2815702ac0d9ca8b152a2b443bf86550b6e2aca071c1b905e2052418e81eb1ca20aa47e680e3020205dc3ba8dc5260e3d0a055cad10ef21b342ea8cb7101e26944de8f9116d9007e0d980050b9e0794055801f15a21de41668a19142a4a7450740ab800a06cc0f282711b4e24542ea81e515a21de436680ab1b4e2f3448d4271800a06cc0f28ad10ef21b340558271244629a2138c0050366079456887790d9a02ac2ea8bcd199a359c53641e5854a2b443bc86cd03ca09c454a41e595a21de436685d503ca15a45e68ccd15ee33245a341e5955a128c19641b383ca00142f782df134606ca0f2c5ef1356079400285ef1fce07b416f9201204907962f789ab15a21de43668005121a02ac0f2432d996e1f9a166cda70ce6289a152ca5d1496128c68e427195ca36ac59b41b3803e2b443bc81b311ce28e45118ed91339079691187e71352129c53441b39cd61f9a055c56722ce15949718a68803f405c50d401985e23b5a002c5ef003e00640e7800509ce0814829882306ea3dec2f684e705c204646fa8a9680ff0bcc3ea4005839e006414584e7003e17bc170800508d21f3475a81b3136e170c2e585110c3e0792002c1cf003e00646cb84e70bee1de496f86cd065e1f3c13880050a22186c30f807f24b602aa0f2c5ed19a2111c72e82cf12d6046a055c5cf03ca39645b8849f170101fe3bc86cd25be17bc17085cf135a270c03f85cb0526116408082a5065a0b3203fd1e30bda139c6688f8f088a111c1e48e5d076a2e5c08d83db24e100160e7801f0bde00641708d97065e1f3c14582ab136e367403e807f00f602bc05b80b91a7210dc05583170b2644dc0028c4b07a21524797912d07b64204850873b04fe3a0441243db90360bec40f43d190fe3964438432f839e17dc3bc86cd003e17b427386130932110c6498d7f05262a5c22c8101054a2484166925b065b1dfc32a85b714cd067e7de819e84e3173c3e78b7b1afa20fc7c8864483cb2e6c83a8b9c83bb4cec26b41cf865a077400c85ef04e2414c521837d06ea073c2348e4b1ef1073e2ea82a70be61ddc391877f0caa4b7c2e781e50ac2073c40741dd803217bc138832d20a6290c1be8e3718e228da0e7cbc103ba13141e081ce865b00642f7853f05160b8484f42cd8e7e2482138c271059a1754234832d101e2c9c4eb432d8baa17cc3bf86550ef247742e7832d24ae203c2db83d0865b1f9c4f384a708de27f2166c5610aae2f542378bac84e30b342ea80190bee1de48ee877f0d7a0cb43e7851b065e210c1388da10ff509c613889f2865f2fac2bd8cd8865b0b3400c85f70f061bdc3bc93230d9a41242ab8b9b13ea3c2c4ef42cd8baa17dc3bc91dd0efe) (ReplayFast.packedGroup 6 0x197a317c0310439167e018821d0c26167c2eed2b3255630b462480348b3f17042dc814f0a6e0a222b9c5cf0c2e346440744b78bd221fa208c4e70a7217a48e3853287c345443df419383262b52190c1e7003d08a610582291b550c3618387028327064c544830d1771064e2b984b703262edc2bd8411171e0f845da83212396190c2c78b5f1a1a33541838b24864310445c785730c720f845da84b700fe2ec40c98bb70af62ecc190859f174619f45dc459f8c7249dc2c78d60896f27740c98bb70af617741f08bb50ba6291425b8a89198a07ac3b58b2f177612942508ba317662ec41bb8c0c896f10445c784b70c7215ce5dd90a5177112de2088b8f05de0f845da856d13ba064c5db857b1dae2ec425b874916be163c8da44b787c22ed42b68411231a2e3a1f0c3e116bd064e5af8ad503262ed41f0ca4503de0a5c71c8bb8856707bc37841938326155c5dc4193832614e45dd8e8d056615cc2ce430d96be0f04522419389ce0c34544856d2002142c0c9888903d22a5a186ca4503262b54159857303d6428c5dd88b5171e1bc45af4193856615cc4438883164a1acc5448563148a2b542e981eb1b561b4436586d3079619548a982530bc218c431786170b3e0c340c9840907c212dc06491788d672c943598539177637843bc86cd0dae079c6648ad48daf1acc29c89b717751ace59284e720aa40040f38ad51a1e2eec2f4821d1aa10ace5228411171e2ee42ab8ad5056615dc852859d17761d9c45a874711262ed2159cbb90aae2b541598577214a16745dd87670bd21d1c4498bb509ce4bba159cb2515aa080c14a8bb905660c1c5af42b38bc21b5c1594411977215dc2ab859d0ede1bdc3bd8b5e878307ac74d84111f210c161cc803683ab20846e083a3072e36fa0e1c1c30b7a0c140df92850c6e11e4307845b1c5608ec2188379202a06648a782d90b9616f40ea43058fda110c0a4830508b611e430489a500220c846fb8ea921ea1e5486d43058fc6113418282cd05150c163f181c3088a0c141bf83c1134a06c421843c1888e110c7158d4309be3fb2182c7e3089a01541bc836708860b340d183c1060a1acc6dc90110736404a182c323196e1bbc3a387630ba213ec3fc8685093e0c143e78a14860b07c41828a228ec719b44b643c1996e0f045c98ba9177e2b6c191849f0ba61d8a1e0c5d10ffa13ec3a786f90dee0c8c5c683c117211fb62de91951a86171c296c5930a591f8e0e18447088616f429c91950fc611340df87190c463fb23f1c5bd0b8e14e429984470b96170c305845b0c3e00a48e241c3a4ca070c31b847909a6116c21083670fda22b43f141c3816e02bc0e149ed8dee1b4c3718f0a93d32e545e18adf13d22d9c094930883ef07dc0fa803293cf0b642f582e0806f00dc03649e5895e33fa4f1c9af216103ee2e681c501f646724ebc06100f2103493646b38d66287c56781eb1505274e29c9054939338a422c47fd8ffa284a1fec07b01020ff24e3cdf11bee12146cf44e38ab217440ec8c9b0d020d9c0f386c709c51d965888b4f0aee155c2ce876522a62d04318473b8c76121a2a6c5570b361cec2a649c3922208cc4a149bda11e00124dbccbf000926d620283cf0e25249e916920908c6104c493826a936742fc4d7d0b31eb211747a945959a8616524d6c11708c23cfc7a28d8a935746fc4ba49a9a306125a261c315026a130c32647279a861c9a4d3d07111a1210e0be884302f526966a189b093474a1411d49a19b3e3ecc1cc8fae933b3a846b583991d491b6e08386da839f073c1bb851292d70ccc0e7405780ae004a485d23712211c562de87149207416c209906291d3163c144832121fd21fe29c860c90e3303c3f948599ce23e347388d151da1214610a82788a9312ac2a44823a00200cc0fb8c788f8f15b400d81f7013238ea275c56d09d607d4288446d8b8e208c8a740158f8e005423685990879212e30992549087065461e483f86ee290a240c5eb090120f61bb8b0e8fcb12bc2608cb90fc920b67db80a0904b13f4050481f8ba628a240dc56b1595200e252849d0265120631b84808ffb07bc0f68a668ff713842bb808c834322b40d088ae8fab24840f787d48ff335b46b981ed14d51f668e18c228e871d0c21947d5924207c450e470b91ee23bc38588fc8f9f07bc534450d8a1a239c0f789008ed31c84757473f87c63c62188c61f0c460d2a0d7c2f1062206ba39dc42107560c2238ac5c70b963e3a09bcf391ef20de4083845a809b013409b470b885246ca1d6cb9907591b6e1bc92a88d77233425088f48a1b07c477d43db83e21aec428850c875b0f6c1d690e48a1b174428646bb8ace36a2359c4f114211a1e2bb89208ce7086c61146598abe15dc8804645862e0ed22f8c0230ef9025e04b883c8a6b114c0be450d8c9e20b464a431b8aee32bc3d68ee50f35045618d83448047008c2f784f10a1a04542b7828715a21de42f8864506ce1d1c3fe80230a1a04542b7809b05e2175429a817b02464ba419b91d103ce33c229ac1010a69191601185f10a1a045484886451b3517c62868023022a2b443bc87471b0e04042f883670ffa14d636689210a6a07bc96a8a3c8be3008c28681150bde366c6c390911922113c7604115822a008c0dc8ad10eee454c2f887788c8b10644d845f189e236547738644850f)))) (q (q (ReplayFast.packedGroup 6 0x39e40b68fcf02ce3e540c080f3096a052482f80cf03561aac35486a7253205cc0018ce503f2487480187411822036c5238bf1213d036e1e683f101b610b20fcd05f07460c0a0fac1f51f9e37240fc905904260c0e22990608427052482d839b1c8a198434a87af20c507d60fc9059029203cc0b081b103723e540fa818904261334831906122be1a24909920d08fa12148b9905c84273724062805b00e6417c1818213080e416a181cdc90cb622047224213831248b4085835b0cf204c418182ab0626415a0fcc1f9018a37220fcc21320c203cc0a484b520c637243ca905f099a3f3c0c381ab0d4e4a640fc8e448427084c7a383871b923e5407984b50742391433086951c0a4cec7e74387829205847e78dc90e22418a109c21308c2416a109c3870e0e084c82d438b800610da1c3c14901e612d48c2869502261e1c7ca81611f9d084e1a7839307160e1c8ba8515082a41741099066885f39140628b7287bf000c1e683df0d1e39e211bc65711ad03ce82d823720c203cc82f8405872e10ba11bc237079a11da11bc0f320be114c82c82371b9200f4202863e88ef03cc4ab905e88133acc4b94141a48211da079c43320b6102483080f309d24162079c3e920ba03cc7e7840920c2137c1cd8dc881e710240798ce502820fcc28886248a970e6c230864b1c89144600187bd032a31b41c64141a0c2416465281412676418c7ca8f4708be445c6a34409879a33942298dc920b200f4204905b0fba3af434c86651c8a39e460d904c881341646e484091f9d13a682d8393085f064c1b9c45d20c503ce1e683731f9e10bc83080f307d2372482e905b0736137e1a984d18976418a079cce508aa03cc38a93451e8e418482d888d12b110be2298dc920b210263ee80cb007a01b4202c65d0d263af482d438d9dfe418a1b9c37308a60fa4830905d08a2125483181411f2a12144bf895b08d625ca1b9c61f13621064503918a86df45640de4363821203cc22a4359883a0d262be906685ff349c2f142e7a67a3d1a16dc3df06dd09d6831820588c6416a06dc40520b9000e001906301b6417c25e8fcf01ae4132001d06320b609d40018e7883eb4cec7a340039b92000c06d905f0812081406181f50e3e10b41e683d307be417482c835d22c107d610281f484f7114c82c4003a0ce413406b80610b02000a0fad2991c89000e7e7807301b6417c10280030cb607d213ac0d3209908de1cf8dc8840b220406dc0db209907e622987dc83eb39146e441ed9f2a06863ba8f46825f363410e412b89c2026c92984210341049e2f282ff0af6397a075c5770c2a0b9c38186e30b5603aa090c1ed0d9103ae3d18cae818f182485840af89c2185441585af0e0501ae0f586150ece1dbc36186cd0dee094c72882a906460a64263405f8bd2182a021c58d19663dd2020d0fd09bd00be7758d85044e3bda007c1e9001e00bc0fa8242805f003c993800b0c3a184c2e285c10b72170c1e6856d048a14448fa86290c56017c01782790a96049c02083e903c6198c328814f031a07e2017c2570449003e2e088270c3a184c005856d001e09dc66783590256049a007c00b001e49cc112400f8a0e187400583cd0ada09d420092bb029e152c326864723ea03ac0308415008609fc38d82370c4d002e179809b001600bc6c3827b01de003c93b807f10363efc7d380bf1d9e090c438400f805e361c179827b01de01f4005809b015e003c30c802f1b0e0bcc13d80ef00fa026c06381f706e601ac84888cb156a3372063c02f1b0e0bcc13d80ef001647441a491d105e600bc13d800f0c32002c86e8c36801f18640178d8705e609ec077807d0016026c2de85bb104e031c0978c79040a17e41b9803303b60d8c09d853f16424b1c3be812116220b6c3b28f77219a3dac74e8f5b1bd6003c82b436385e600bc13d8d8701de04bc8e8800b06934c7c8db412f818e00bc6c382f304f603bc03e809b03ee0dcc0359091156a46da063c02f1b0e0bcc13d80ef00fa002c04d80afa49a1fcc0fb931f00d646da018c4291d1d00be05780c7006200bc00e8373259e4244266836308a9031e057809b05e615b496b842f09a2483c62e40af8016350c09780c709d202ba097c12f01b21efa057cf8b015e002c6a18f6318a9031e00589b125b64b62057c00b03ee4b62005c7cf0fc6141c8488d9b0832002c0dc89b080171f8c3e785071b36424420c81f5015e026c179856d1b0e09ec07781f700d646dc71f8fbf01664aec3a1800b06920e342e283b90cc6031c16a47ed956a46e23f1c0af107d1f3e3e780af810202bc05c88070f7d1f3e27482f310461f3c6c380ef04f51f3e2b689e10fe607a419b47bf887604ba3c2c2e10e291d763ae810110d24b523aec09b05e6361c0bd81a30eb91d8e0d183248daf49dc219424d83d60932359c5d30d09199e2ab8f5483a30fa48b9800708661e348eb88bd1945050e0658784818f0aec160863b05e206e416b80630cce036c6108d910a820914698807f0c4e00d4519814304860744774800723fe0f34323854b0086031a33ed0ff21123da2288c5110c361732321c9ad10c1005625780148c6312bc6328ce281ff171c2e480fe8c5f006c5c545dd9b9e41ca2cfc107229d0ee608c86130bba18bc2cf801d0b8216e40178031044a049c7de864d0a6e191c1c981e90772) (ReplayFast.packedGroup 6 0x225405040a9846603ac683404b809603bc0b38108814f2654715409f82524af204ec4e50b060072036c2fb0aee177c72f4061921a24740f588f8808f0a2c1708541213d00de3598920803b1574119829b0619001e146831080070184023801d1f9e00dc0cb800720ba000c99e81ad01f206f47ca906309361334242888112b5011e00e8fcf006e001c82e80db1dde05246e4803900c24cf406e81ad01f23e5402384cd20c6417c440818d090a033480e4061803a3f3c01b819701b6339494b871508ad011e24b838c806f3d1c82d800720ba036c7778dc90072011c01b806d22e900de02380db1dde372401c80371e8e037c003905d20b60d4c2068061003a3f3c03c88810736418410b906720c6064413588530d121a440e38d3b26720edc1c787c50b0e336c062904d1cf2095c120404784ea3d1a01bc0db1dde3d1c06f800720ba416c206804720b21f7401b906280db1c1c99c91850cca029c7d440479e8e011c82f83cd20b601b473c8dc9000e417404e854b20c1027600e8c191f9d01b67a3804720be00747e78ce5209a013c3ab833e808f0f34003905d003a3f3c1e983cf1cf241640278e2f017605247ca818901b63bbc06f800720ba01b4344921302661214831401d81523d1c00e804711024a64023905f019e036c7778a2d1b910076023809f1cf2007482c804f00f6418c82f84bd019e061c00380db1dde000c35381ab0292052c04e8f95209a095c13180f5137e067c6a584948153011c831905f097a033c0c38003209a01b492186a7249101b606d8eef01be418c135905a803b011c831905f097a001c00e905c808f01b405480db1dde03cc82c8047000e4174831840f030e01e46e4805b03f249b2054cdc901e64164831905b0152001c82e840f187214542c8834881e7418c0c380db1dde03cc0c08f47040a1c0492186a7033602a40a0419ba0c606047a3820501b63bbc06f800720ba103c0c3807900da336a0c0c1811f2a066c23e8e3e8337416c0c08f950346066c003905d1b92032c02d80f320c6103c0c3807902864cbc25a8d3b1aea0f34219419b81ea066c03e80db0006030420d9067050a09fc82690572096303c67d82f1266605f20c0cdc90196036c77780f3000e41748318187090a390c08586a3028306a418e8c0f209903ce06d8eef0292055c71e8e7880df016c1d080cb244e01ba04fc0db1dde055c0f6406d8196372200ec0f31b91001e00e8e7900da3f3c06d8eef02ae07b40039059008e09ec1e68dc90fba10ba00ed05b003a0fb482f800720b20e44203806d1f9e033c1e680db1dde418c0a08187097a06ac216814b0e3e3e5493481a109a900760368fcf000e416413d905f019e0074201841d20b6419c6e4857b187100760368fcf04f6417c067800320c6061c25e81410356052404f801d0786001c06d8c8c8283001c0c0905880db0504001806d1cf2084c20c83ed0625084e82f905b000e41646e4863f0cb6482494c80cd00b608641098f47035a065c7ca80750606101c040800324da0d64060421381ba001c82c8dc90c7e196c916826b20c5037606d8eef01ba037c173406d800e1f7406d80071dde01b47ca81511b924164023842f079a0d3a036d189035a3d1c83180db1dde037c003905920be416c1c88407006f09ac231869126722bfa003c0db1dde01b473c905b000e417c0f680c902ae05447e78f951b92220401b865b035a084c7a341ad81ea4cf2036c04f00060fc404f8d0b0282339419891d900da417c20c84cb086901b600183f1009e027c06d8eef1b9200e40a4905b07320334036865d23ce0d6a0a0d063069a3e541b98e7920c20eac0018dc9060a417c826841907da291c82d839b0282052491d81ac8283117471e81e520b205046a3434da0c60eac1a6905f060b37240668304869b0d3406d91a8869b0dcc73c906307da106483091571a6e0f0c0b1905920b60d347e7839309750dce1d590631b920314182d06120ba036c7778dc900720c1482f83a300da198434b84b920b6117423940078006001a182cdc90006001c83080db1dde00e482c83a100da196c9048d4720b507b606d8eef03da372482f80c901b63bbc01f808320b61514182435b8206036c77781ed81be03840f6434f81b63bbc7ca81511b92031400190590f2a1c3c82f906108320c4e266843886070634831427b88320e2a0fac47d22e506b606d8eef01c2104c22e84b308fa45cc82c8d471bce33820d0c463034103ce31f86d91369036e06d905a80df00f403740db81b641640d6906101e612d41c981f51e8e47cc3928213924e418a0fac0db035a41641a7906107264cec2688fce81b7416c0d690611b920e6c0fa905f1b92036c71e8e7920b639143308697035a418407984b506e611ca0fad05b035a101483041ad9b92416c0d6905f080e07d413d41ad84f603cc2668fcf20c6061c6e480cb1206416c03084b5072a00f4036865b0cc24a6449386951e8e06b452b87cb20ae0c0493641f581b603cc25a83df0c7e1b6438941818d4e4a6431f8dc881b7036c82c81f51cf205b47e781671f2a06040798149096a372401e80cb03561a9c0fcd2990fba01b206dc1f51cf205b47e781671f2a06040b9804b029203cc06d8dc920b612d467280cb03561a9c94c81f9200648741cd904d20c21d5c20b41f98a46413206dcdc903ea)) (q (ReplayFast.packedGroup 6 0x5642bb890e82b306342cd406b871e061a021c96300d624a42bb82130086241475b87670d9a36ac0c3406b8aee084c02189050aae0e3475b87670e8e1b0c36691dd2456257c0ac89610a7222d44a2828b1a2e1dac0c381eb1ca201ac12985b307b1056602189051d6e1d9c8ee87091269010e1c680430c720bbc0ac8577045e0b5c45a858f1a5234c2117c577045e24a40ac8213071a1e7437d851d04222582117c92906e624d2108c411067d05660c3821312be224c0f7874f0da60eda021c2130086257c2bb82108087010c4a28557071a14e44b085750b3a1d9c3b786cd0dee061c2e983230d0a08bc179893502b2235a117c043071a14e44b089450aae15d42ce876723ba1db41d581870a2e0bdc01a83b103ce1dbc37b832309ca153c117856d1a62304413b86050c0608dc5ad88e8876315d42ab859d0ece1b341db40438426155c1d889610aea16743b387470d9a061c449895f0086079c1dbc6771269010e2b68d5d00850ec64a2838d0762257c19f81e7030e1bc449a43b18aee084c108c21103de061a1c7c1ef04250e368528964871741f400243878aca128c3384373860e346a1adcd5704250d6629b8571264e08748e3917086a7014c1f181091ab613f47b8413b994611e4652844318da04ec4518637113a058456580ef16a2126430991d906ea31c428485031ef246542df85e90bd6088c4ae4213833e23e447e84e10aee084c478808d11dd084e47e825706a6067c47c835908f20d6c35d8443042632943ad849a86b723f40c3819f11f223ac74f80cd11cd0d6647e8353033e23e447b84a5119a1c2c066806086a7067c47c835311e223bc1b681d911f90d4e1a788ed030e067c47c85d106a623ac17d875d119a27b43f74353830e067c47c88e700c2159c492434f833e23e41a788e700c2159c1a98186869f0d6447f834f119a067c47c85d1109623d447e855911d62f644794359833e3bf447c434f830e067c47c88fd0ab20d3c030835383ae23aa1a7c19f11f223f427084e2869b4b540c3419f833e095e47f88ef174e0a9c47e419f833e23cc2ef825711e215ac477847906ee329438c88f511f60e241a684b1084239ba12bc8f3033e15841e685df0c6e11e4477842504ae39bc47d85e90a72465212bc19f0962134c27a88f5083231ba0cfc8f311ee12bc12b819f11de061c2e9819111f6139c29c921f069d064621485df095e06421a7c32f11e10d362ab88fc84af23bc47b846b11e5067e78688ff030e23dc12b81e7069a067c478434d91fe061c2fb87790d9a1a341bb8ebe8693184c3f6412f8ea604ba186c4a706190d062778ad6867f139c4e9431b912a4b2a189c55909e502ae17980aa81c7155c071430d8ad249aa127c563049d0c0e2ab87ac85ff13ac75542e78ab2323a0d3c1a707c10af62138a2e851b003c1a04121838605f200ec921057a2bdc2bb911d0aee0af457b84e1003a0a34571401d824200741738afb057a2bdc2e88557109603346bb868085cf0af49588af6857b0af409082e7116a2bec181801c85cf00742b682bd02422be42ba82e715f60b5c2c78d29187d0b9e57c85d705fd0af615e8afb157e15dc424893c857b048431c801d05ce2bdc2b682ef057a2b8c0078624857b00741738af70ada048417786391dae2bbc56c842507620c341b382bc861b00741738af70ada2afc38c8af90ea2289a15ec01d0ada048417786391dae2bbc575912f05790b9e55f8aeb0bce0b9c2ab801d0ade24f4183831a84fb1cc44184121924215dc2ab8acd1592145a054c5e90a72354200ec313061a2bec13e8acd0d0e29b45138921127a048457b88b5157e3b7c00e83070b4e02a2189c68714da248457c893d16fe1c2213eca6d12420c4c57c827d12790c4e4908a6d0d0e289c7938af7061a2bec29c831d05164884571843315b2109485e430d9242496c5364305860e02a2181c93d15a21e0c37b904906061dec566430395a21de427385cf108a0c0c4dd880b23562b8c57787c70c260efc9278bca86072b443bf865500162b8c49085b715b10bfe57c857b20923362173cae30aee1384146c08d15b10a1626689a484ff31d458d427b83d6421c72842758abe07bc90d426b9e12182478e4257800a11ec83e42419bb618246f442338bda49fa10cc36d0aca07bc8e992e28427328c23c8e00840b0bfc83641f99d2e32320f6cff51fde0e546db41bd8aee18c20d5c5d3130a04e422084a88353174c0c341a18f7224fa0cfc5612545066e4c3893f12da128c0eb4187830e204c4914187830e066c48d84291225066e0c3818d884238aa0c3c9170bbe067c48e8187031a246c8e7819b123d067e490855f122e177c2bb84e11eaa22bc6d0891883373b1c0c8c7e50c2a39ba0c6c5e90a7246544898dd5122a246c2118ec70946245c3438630830f18dc23c8187123e017e29c805e830f245c2ef87bb030e3ce47c3907d088e110c0fb89191202158c7374187922e177c48a85611cde246427a84430e6d060630b8c970dee108419181a32399059e0288362828316f42e584470fb104e67e48998826701445f6412b9cee39fc1138d6e81f32ebc5698b5d163e176441440f5a50a165a079c99d134205446bc40eb8a0e0376170801081b725c48f688e4819f0ddc29e40618a1a0182066c5770ade04aa062d2f91dda04e205dd21f06ee) (q (ReplayFast.packedGroup 6 0x18e430785b90b7a392404c82ef22b6499c1ee40998c72183c2de84550c2233f47248053021200b40ff85b91166469c11082131aae0264068cc2109b5026658c833680f70f1424a40498c72183c080857880831884311861d22da0bbc94280490082110c6a489a918da31bc01680ef03f207f2020c2ef0c42188c30e916d037e01ec23c8049099a1d64942804118a23c5c068809901bb3f44021409985de079c28380eb0131034617781bf099a18843ac80411e2e079c2a08fd1051e2adc0c9918713d102661eb80f9032501ee02486210c4618748b6807b0132116c22b85bd0b96111c17781bf0c42187408f80b7032e066401482d50efa0b643078b111b66433204cc0490c42188c30e916d05de06fc068811f0e0a059c8f7407b80921884311861d22da2c9c8d48ca506ee1c12024c6210c4618748b682ef250a012463686210c4618748b682ef013201ec0798043037e11e406e40f380f6034631086230c3a45b417784d3037d01ee04c807b0c42188c30e916d05de06fc2668237023e006c12180f2813301ec31086230c3a45b417781bf0132133408f819703321884311861d22da0bbc068932701e74c7c13740d1981e09bc121801b005a042422b80d10b7a083467340d793ce4652068c2e106b5033e2e8881e81330bbc31086230c3a45b403d9285009206fc628804103ca02640688f168133188c310861d22da0bbc02080d120fe033c04c40d188f2134a067c89f08f2114c079907e81332f3c5b38fb1178501ee31086230c3a45b41779285037e01ec0688215047a066406b8f17034e1cfc04c8c55034a0ddc71e84d3089a06a48138b21019e03d47e8907683531df40e58b110505069e068807b0d1e314c22d845905fe13341da8dca834b0bbc31086230c3a45b41fd8285046d035e17786210c4618748b681bf08f238ac71e845b046e4adc34d4049901a45fc06b87de804b497c01285570fcd009675a802508d246a408085d50be61de4366818725aa04ea012c049034e11a40d28f39004a0d9c84281b31b4e3d3a012c469034a069c021846f0be21f3409b84f10c2a17bc012897916c608ca0d3c4691d6a069402481a70bde22541c5837b06ee06a47c391af03a6186431d87850ef90126024849f163d01262348eb5034a11c40d2804903ee17542f9877923ba1d1c30a8983191e09dc7a7404983ee17544c18cef0be61de43a385cf08d21ddc189874722f601241b384e123ba09dc0c387d712d2307414c83d506d507de0d2829f047217542f9877f0caa1de436187cd163e11a41c581e703ee11545a883750a0e3de480082ec83ef1f3458f84690716079c222844703ee0bb67a786151cae453214fc1a51d6a11a42f78239112a0e2c0d48f87026e074c30c863b0f0908e64af846f17dd069685281a51306128447141a79e5a257a0d2c46904e1053696a893c81cf1cfc1b240879eea084a037c20b166900de33b893c801b129425785df096a00dc1e68561084e069c14f857f0b020d3c19792750f121a2c196919f06164a2c37381a50f4a10cc0a4806f010e05347e18c311efe351484586bf001a039c11c82ec80df0f9c0378e18869f00dc1e68427096a12bc713429f895e177c8c941a78aee19ec6af92bb1aa900de14f8037076200543e883b70f3639ec60581a7180d0a7e01b83b1094a12bc2ef829f0aae15dc73d867b0f3617442e9872d220a2bc214fc03707621294257829f0abe3004094910508fe3c3c674872d0aa60bec2cc873d1742223c260429f930626440d3c5d117b100de0d384a5095e177c01b85d10abe49d433d82fb0aee254c1a79039124100de1d8801513260ec40d384a5095e257c214846b037a130414f873d05f62e844258d95006d0ede00a84a50e5a16d48828c028763069c25284af008610a423581bd09821cf436681491242322496a43ad82020c6a1c7c4290085069e1d681a7071d0eb625283ad15a623bc81c895e875b1294257842908d6130439e85b515ca0a3c359438f876212940a4838f171a10a423581bd17350e3e1d684e70bd214e431c88b508220e3c28780a90c26398c69643b192e200562528014875b010c1d684a50852064423581bd17d50eb64f9819113b50e3e25784b5075a0e3c4e083071de61e6c05889f50d0a15dc6af92b31a650e3e1c784b5075a04a423f8ce90aee2ce21c7c4af096a0eb45998b691de61e843758ba51eba11ac260419188d606421c6d17b12410dce8d2845686c745fc0b19284867f24e409d893d0bbe12bc02184290cce25020acc46b008504ee0c3813b067e0a9c23c8ca519460d9c1bb8101127e47540ac433f928204ec0c382a7067e0dcc23c836302cf0ddc4ea816720f90dce0c3813b067e2504153863708f206a41b1c93f0ab20f6c0ac433f9276250415386370942234c23c81a9127e056413b87470ece15dc75b41a99e7215ac1bb8f8708b6318c2e18173090d05660ac82a68277010c49b81a9054e25042ad87fb127e15dc2128c9d094e127c469813b12750a9e49c8943008611bc153894084ef48ac109423786c6116a0acc159042607bc278823703de09dc1598f29128109de4998f2b12a508de2b78c3f0b8207a4314853b067a08bc13b803518ba107411b4277a56608de8e38c76845f0b5c08c418d92e6128446c415984260564449890e82b313c46ca87470ece) (ReplayFast.packedGroup 6 0x124200cc19b003224f4432885f0bbe12bc214866710dd006631c8193003201d403c80770dfa211c36e86df23361ae436392d50f4a04042a881e7112e212c19987d5118d064e03c8077003a064c4614019883e210400c800d0fe1066e03c8077109e232443981938dfa064665386de804f01e4039807707ca31f42a84017802e009a0c6c18725aa0cfa0a6c14d003905fe2f0830282a34cfc13c410d85524122084d083062103ce68f81fc819334fc0e040998022010a02ec0331a7e0422024d30b069500f60a8810d02fe00f431c805f00562d8c024805d0bfe469c04c82f1018a03cc06480bf22d103268eb878d05420d9c2aa861b01924abc166806082ff017408691a701320bc40628639017e2c648b440c9830e0cfc3b8819a80bb469c109803d01e6032431c860b0bd210cc2c7825b05120172064c10d05e218e4064817f08aa142428385db0c1505fe064810d0c7216f42e1860b0a0a45a2064c10d0c7207ec19e817f08aa170c8b4879104ca00f465283c901e610cc0c68389019106360798efe819304348568e992176052406482db06a242da0bfc33d007a01541bf410d821a00f40a8805502fe141c454417f821a054431c860b1cc616e422b862f0e0a1bfc2848c3e82a303cc01e8150821b03cc01e810d02a3431c021410f8742010a086d1a70c7200f4086827101e6084c2198eff12ae40f470c822720f10436111805f0f1a0872079ce49009202648d38cc1007a084c31c8c85017e39b426b8d8306720cd407983dd0b7a171c305853b086e106c1ac40f39982017c31e82230c86315c68280d123e10176111858c807b061c04c8639234e00f4087805d017e495202ec10d007a03cc8d3863900920264087821302a202fc26b8d8306720fcc321820308b6040403082a90da21adc1158043186a01720a8cc850079043e1d984d6821b00f483e80f38132469c0fd8c57268a02fc024856b1b0502fe331865f08be162202ecdc303aa40cc1f98395205900f601e80bf0c5e01741e8805120f9017601e80bf0e0a084c04c8639234e010c08681ef00c224bc177805d01e504363149255008618bc04c91a725f2084c0ea90cf043a190a05fc45b08ae170c92a837706ce02648d4803d067e018433b86d10d961ac439580bf11be261c8828980817f365427d403d8c720bc401e845708b63a8c1fc916a807b02641788639017e084c0a8803d0086017623589871df2262a01ec151052a04048d380490c721ec409b81c701320bc406280bf042603cc0fd803d00c2365414a85e71e82370c60a805d021e043436886cb067e1ac436a820902fe24341e0899082ff4a2c37e872300ce01a42e983690626083c27d9203131616c41ca84ad08cd00f60fd81010426257c3fe803d04e90546080863905e202fc1098099234e05440798a7705521b44358892f22f624c20a8d0d9008500f602491a725f23d040a4831d1b8600f487d8fcb0672404a079c65f22b502fe24385c31f0d02661098187017e03cc04c81ef2352116c1b3818d230102fe05f86390bd2182c29c897681e7469c05f86390bd2182c29c8187020205441b3892b01e625da0a8c099017e18e42f4860b0a721c1408081870326469c0bf8151125625dc14a8275072a0e84819417f817e18e42f4860b030e14e40f7897682a3370c6de83931b7d03e60c381ef12d90346282853a817f061c8d3892b017e226436886bd12f214744bd40bf92f2469c495820b01322364080817f017e116c71e82231cfa055c0a88fd31f3206541b940bf809202640c988d9020225e48d3892b041617bc068817f017e03e419583b3189606446c48fa90d221ab423a84b506dd06468d3822282ff469c0c982230bb903e60c988d9020202fc07c8e3d08b502fe0c98101234e17bc6658373017e05fc1118d891f521a443568c1308e903e60808e1f188903468d480b3044603e42ee8e3d01b22d5c33a8456817b10a43c04099813218e405e860b0bd225e205ed1a7017a39240c8856f0ad603420c8c63905e2006465a8eff0cc503460c3892b120e25dc960897a817b064c04c91a712f214e40c3892b12ce08644bb40998a2a064c04c80d1017a14ea068c6390c1616e493b825b247a10ca05ec0990c72002c2b680bd22d1026604c91a7125608a448340bda34e184c1dc83c9081208c204cd1a701322aea024c049030d026656280bc8093034404c804911321b4432a81910842065e44f8042832315ec2d040d1832e0d9c04c86390322034465582e481a3469c49791a70c72183c0cb88b3032224a472483670ba618442dc85bd0a06141c1be8cfd1f0e2134084802d0442034419b8d57133e28c43e08a0e832302648d381a71252064449641a7a34e24aa0d2c3f308650346068835a832f18e426740f99ba2222c1d0839b20d5026631c860f0b7a026422a40f3852a09d204cc0f30132061c31c86111166469c29d850701f22d2452f8bc7034a2aba07cc6390c2222cc29d8b190c7222cc07981870ba6012430785b90b7a469c0cb8a8d1252158c14a86cf057a03e20cbc6390c22141c07981870ba6183c2dc85bd1166469c0cb8b3d14a22a7c0d2c29503d609ec80d839b2041065e214846b095e0cbc07c87331f0e112a07cc4a522d23e1c4f940f5a4aa10ca079c63905de183c2dc8d310c721844459853a81d7408c1138df68133))))) (q (q (q (ReplayFast.packedGroup 6 0x79c33b85ef054d050e2b58fd6803300640a141d38032480a0e5c01925b9071e00c9290838317b429641ab86f2453a0d4c5610ba6128c2138c9c834f15b40078a628337121c29d4193896e187c8e240c7818e42d20c8ce0f0c12384a0afd15b086505766648b0682ab17cc3bc86cd055232242f987790d9a19dc4e58b8125922da209dd22314b1036e1208de480f700141bd89eb137901de8408247201501d66e98e130a32388a039d1bd00f501c6013898d030e174c4cc807112e2156c25186170da601cc23d91a902020632039c999004e263403889710946156c0c381ab12f901c60138999030e174c63d855700e2264c0398dd7197632740ec8857122210840c9407380e2264c63d8999019a242c4e1874480e326640c38071001601dc48840719332155c013898d030e174c4728dd713aa491c30b81010ece1b4c02182a9040e079c65f8996804f009c0388613004e25c404688e5094e061c4cc855b00e6255431d85d30c9e1be406d82ef1a6201d44c940db9ac6023401380db122225c447284a7030e174c4cc855b0c2e1a8465086b902be0404221845906ce010c212830c811b01cc4aa863b011a04ec03f8443092e061c488899902460cfc4e192330dbe0f2c12688fe8277009c03840af8c7649c4193408d93262664270802712e231ec03cc08d0085009e03989551332061c013813b122201e4057899280f301cc4aa8079004e0bc431d84870b82423a09dc63b0016434493b4027854e057447280791332061c09d8911138606440cd86d10d960f2c363928b004e48cc4cb8155197e09444c9419b82ba0d320c8c9990aba2c540c3413b8ade01cc4aa82ef11ca18ec09d415d91ca01cc4aa863b1332061c08089d513260cfc74f891105de15bc09dd15b1dae13144c2407980f20a9a053c09b201d01e60c3829700e6255431d815d05de01e48ae819102022664053899303ce31a203cc1e7030e04ec3a786d300f106460c882a683270eac1b383088323061c0f38999014e264c2708559041d04ee05389931332079c27c813b12e1057605381fa82770db44b240af9d3e0cfa053c1e7014e04ec368919b07960a9c4cc855700e6255431d81870ba6057417783ad0ada3b5c057415d93323a6c488413b83ce04e603c8186814f079c0c3885500e6255405382ef0ada04e4007873a8273061c03989550c763b5c4cc85570ba602be79a864e814f0a9c48886c51332079c74d40798cee0cfa03bc33f078223fa03ac89311fd01ce15388ff05f6061c03989710de2204415981e7132e32fc4c940738ac20bec18f86f30caa3e24021407192fa26644b88985027236cc13e40318c460fe429a40278aba3b4a00cc019004e17cc2ea8018804f009c0188027124100c63bc93230dfa21ba013c01900f201dc3f08ad0803300c403887610dc6006403a8077004e21e41758866804f00c401380710ebe1ba403986af00ea01e4250848f0b52155c3c44071806201e403b80710aa201ce03a80791176124445540718e6a1b8c00c807500ee19240e04027804e01e403b80728063009c03c8077006201c4039c801032201ca038c07500f201dc252807102ba1a7c34e86c725161544175886e80e3006403a807710ba21f42ab81ca806301c40184073804e006403a80770fea0bac3fb407180f201dc2a887610dc601c400c81f680e301e403b85510ec21b8c03a82eb027624f2018c19b118611e40534027804e21cc01381930061009e00c80af004e01d403b833f05d60bec8d14027804e207442e807500ee20dc42381eb1011009e01381a900e201cc03c8e611c7e393c75d8a851d5a069c7584071804e06a40388e4100e601dc5428e8300ee01cc7208e3f1c8e3a2474281a788c60752038c02703c601c418b81d3035201d403981c71cc901c655a802783520bcc03880270ade30bc2218c6d188604f401981511086040419f81a7003a20dc4f2884083ab21dc17d8864804f009c0ea41f790ba1bf441b41cb98d620da0d4c07500f201dc0e5809b004f009c0d441d580ea01e403b81cb90f6230c2a887610dc60bac49e402780ea01e4039807707ca1c5c9458027038321bc175887c835301d403c807710ea225c2a887610dc60bac43140af803201d403c807703820bcc0d48c11015e097c0ea8fa308f2072a0eac2f30352304412f863724ee01d403b81f71b3a07540b18fa100ee01d47cf807500ee47fc7d283910f9507de0d482f3182207540d882d31945075631b91ff09b102be0d491cb00f201cc03b81d51c823a1474487751c8e118c43b88a710ca22ac17d85a50aee02ba0eac1d500f201cc17981a91822096474941d583aa18dc0d492771c563ba46548449092d075631b81d3092633f4613863483a72ad41d741a980f201cc03b86f503a631340d48c5883a71bd47d392c304861bd41008077190219a468141c1803207020e5c63702c6135a0e3ce5b0c5a399a0e0c07500e601dc0e08837102e20cc12786c125160baa0e0c07300ee1ed43e186fd0dbe0f2c12740198032066c0d9c479007906a6612834883271b7c363807700f2154446440318dfa213a00cc019032600c445f807500f21e9c25588c900f21cc2018c0750fb600c43e98d090e6a1b8c37e87c2806300f42348079108200c441d41a799061bf20c9c0191162228403a8079003a24f437e86e10dd2) (ReplayFast.packedGroup 6 0x1de43bb91530a364c8c2ea82ef0b9e15bc8d689cf000e212477983071b8e151c24140118bd61832003c06d1296011c01e8007002225fc25183cd08d202fa008c1b3008d001e023803d08f225a40238015000e004401e809324aa046430481e88127001c4c087f9012605742e880a31579024e00386d10d961ac48a9917b168a2e0465e8ef2802318e401e82f1090e002c2b580bb06ee170c304845917a20ee40b68c62800f010c0238015019a0bc431c878f05ae06bc1178007090e024c21991690a060042049c2f10c72121c91283272396034a003c981002a011c066822f05ae18e41788007049a024c1a280ab0695024e02380cd0abe174401e8469008600540d181b9067e024c4b4836d15860a945294093803a0af4570400783f61fe400380cd008e0b5c00a8639035e024c912832701a7034c0e64093808e033416b804308663bc480f40078ff2011c06682d719a6005431c81af05e2024c65a800703723bfc81140cd80da252a05fc97f12e625a421381bd130501b60368186814729ac4908ac705360c1203cc1ef046101b603c8909130601b40f88b75067d01e64c1801500f225a400580cd130101e603689830aee138403c406d81462424023806d01c618dc00a91cb0b8611e467e805f03ba163c05f814f0aee2fca036cbef180201b45be40e38146038c4848043002a002c0738bd70ac20bcc3368f8903461d9c3669323044e24f2073c0150016010c7ae89690ac2128c2e9872912e5038e5fd80e301ce155c60040e78ba61e248a98c011cf62fba071cbfb0c2a2fbc60085771cf6010c3cf86551135028e4c0819f03d61bc419f40478352039c00a814915a21dfc3c186b70caa1bdc02380e3001600140f385d503ae2e7445c8bdd14b2158419180a30b0a0c7c701822d030a0a042bf801881c7039c0d380e70baa04ec568877f0caa1de48ee815503c6038c57041e3827624820aac0e70baa04ec0238ad10ef247743a3801505ce248209dc0e715a21de42e7815501ce18540eb813b1801075e85280e6808f06a402381d701ce2b443bc86cd03c619dc8528b8083af039c11e80148353039c0d481d70402285c6d38a248403039c0d48015043229620ebc0e70352005410081d704332b443bc874722f6033419041d783ae2482100cad10ef21d1c27887f922f608041c641d7a4622e020d4c1a90432039c00a81d71eca08f60f3807a83af24842bb80e715a21dfc32a81d71d6e29aa10cc1a903ae039c5c0925b14fd075e0738015001600140f381e31eca075a0f1c81301cd075e073856d002a075c17190a51e35075e0738ad10efe195400a800b03ae2f5c5ee85571eba11920ebc0e715a21dfc32a81d7047a2ff20ebc0e715a21dfc32a84a3084e190465e8025087906a607381a7a14a30020c0c2491b8d039e0738bdf0302300c021836d084a22b4603418181ce2f7c2b08b83048200540738bdf1182301c0c08be717ea010c2ef806d084a0c0c5cf82f7043202ba0c0cb83180e2bd471682410ada005417980e717be1e2432781d72516466c0f38e87173e15dc0d48bff109a06e40f181a681cf2e0c00a80e71806002c5558c07048e2bd2073c01501ce2e0c5558af5052e38cc60340e7819a301a013c4250085005600a85571305005600a81871296093c073802704ae174c23c818084af095c4c0824f01ce009c46d84a708f2059c4b44257802a252c0c3821305660cfa073c0e703ff2b443bc85ef030e099412b40e7830e236c2ea898101ce07fc44a83770636493c23681011f0e11a42fb87790efe3db48ee8655130616cc2bb854c83ff07940f38969094e07fa128c2f9099108e61c58c67066505562da8e95180100560aa801504b2055400a825100e22b443bc86cd04722a9452a8b7c8473055400a825100e21fe491f42019552369c600415592420944038801524b629aa00ac01504a201c456892df1c5a080400781551372149c570415584a201c400a800f03ca079c2ea8154840308e4128807115a21de45008f11040108e600a825100e22b443bf86550ef21d1c2da82390ade19644268921140a2e043a4929325d5005612f801504a201c4568877f0caa1de436692df1c5a27fc2938bd704e218b40a68101063649145fd427195a21ddc8a985d5195e2ff212fc25100e22054568877904be24842bd8c0503aa2964600826583de0a8a12fc2511e2601c212cc25100e2039e2ea815503ce039c0f2401584a201c456887791c5a096492380150aae2fca12cc25100e22b443bb915313f239ec50242518366093e4bf833f12e6003446d424d845e4952123c3c114b509065558a5b15ea2e0c1e08c06847b16dc021423983ca49ec953423385f60d82118c55f054640e43778767097e168a115ce95124108a62298d86844f0bec19242218a7e02ea10cc00f0c7601fc8ec8063148e069a10ad0490cee277a107d03b11dd060e4ab909880ef01dc745403f807e060c1ab420ba27a45142428fc681cf15ac65f89bd12d60ddc073409385e206d404991988413098c00f4207999a00da101c41b047508062e791ab130107fe2b0857283f317bc38e40738886315c0398f9718d9054e0a9911283ef15244fd4037806e007206bc0d7162d073e0e788251379038e67784e101c5078e17b832483b34aac7be400f801e499a0eac81315a21de436684e7137a)) (q (ReplayFast.packedGroup 6 0x271c0c090e71f5e121487041a9835237e210ac2151bda06048694215834200946f741e583ca3c12104cd5b08a908167e29143090a44ea100c1771be507fe86b8df3030a438a0fec81910721ecc41a41f986e23dec11281f282230e3c3524037893a12ac08882e90b5a00da0fbc143000d07c60408132821b20b4236810c839f073c87641ed8af628320f2cd7b030a3c1a0f1c181203507766e2903f030240d20ebce211c2a36920eacffb1fea06046db41cfa1ea12147d9409d867e238446788d1013a238a097c5e91aa222dc27391a1025e186c30f8e630b9907360308c73030e282462341bd9d2208fa0dcc1590c6106be007845681af06cc06b41a9830243da0d3c41923b5038e00780e280870e0402141a18722010a0cfc42b008506661cb8042830b0e5402141818732010a0bbc39b0085019e033804280d301a4021415d8726010a0adc3a3008505561c2804282a311f41dd414388fa0f2209ec47d236d001e24b80068267126c003411b8c26001a088c48b0e6a1ba437187a11f39043639c845481633f8c3048ff2814f07b40214083873a010a03dc25b008501ce0e280f280e3007488f893c80db1ca4021405b827a001a01bc79b0c6500961cf8042800b001403840199ec6001a007c443000d00160bb81d500da001c0bb800500f6079c00785ef04422b443bc86cd006e4b7c2e7821516a900160418ad10ef21b3400781770b9e00140c0815d003200942ea81e7006e204c4149247139a016a002c083001e05dc0398185000901ce0078177030a01ca041c08315a21de4366800f02ee05740f3803702220064644810c81072b443bb9153001e07dc5538e731419016e2e780b10d09006600281e7042900563d48042801f016c30a801515a21dfc32a87790d9a1b0c0bb82131026003c92d81eb0b46395c12982a90842020c0ad814313e9003e0bb800f10262b443bc86cd214a006202dcad10ef2173c1158177001e2b443bc86cd0b9e1f9c74a856300330544540400f82ee0064007800503ce15b417791ad002a2b443bc86cd042a429449092a70ae5006600a817715a21e0c37b92df0b9e0064852811b0a4e05545b84019a14a2b443bc86cd02ee0544490401582ee084c02d80a7002a052425a8133214a009400281e712423d945ac8ad10f061bdc3bf86b70baa0ac419186530602380c116840b0f2e0062099c00503ce2b443bc86cd0429029e02d8d97014e42940bb800503ce24847b28a80814f010c568877f0caa496c7c4896e80b7029c0bb401980b60062036c177088601b46438181014e04cc0ae4185888645547c3418186ee184c2f7877324ce0552036c5d502ee00140f3802500d905e65f6845882ef07fc852899082bb17bc41e81e480f701ec0028cbf0932073a0aac5ef06ee010c0ea853f05c23b32053c5ef014d054633b81e7047200120a7cc8d000d04ee4e485cc823727443bd89d88213349c82940ed8b861c52071c495000d02be6368006811b066467b885080ff1ad494383c680ab01544544047a11e0ccc7c3860901d9005631d8807002a499c005807f015e011c1318224808f005493385c120aa011c031c03d0093182408c4047802a002c002808c802b06cc1788015008e06e431d82df00c6012486887910a82021a031c01504d20a1a023d225023209a44264015808e201c31d927100c600540d9808c80c718ec0dc82f115964a940bc91b9201e201c42d9005077a04248418063057e081204bc15104f2025c1c192ce803f07bc09d9043003e3f34266847b02360fa45a99046803f07bc09d904301c6053c812811b003d053e1fa8e7708a63bac26380df01c23d0c3ba8f92803f007c038413b808607bc90c40e3808607bc2b2836d09f61d34372842101c60ea4234874f0da61be42e882a9020246a483a800681c7038c0f7856500860db427d86b10efe04ec1cd85f7079a01c408dc4790865038e021813b073601a40f783cd06da13c4071904302362184810878d240e47dc8228bab20520c642a0851500860e6c8f7843303a2337c81b8f41031e275c934870d208104ee02181ef079a0db42b284fb0e9a1b9421084f1206a0e942349011023709fc01e854081c7038c6de40e7a1b643542428fac81c740ac1cd902c81a70e2402140cd86be356a05fc01706a610c426d40ab888a13b481840a783aa0882051c2b905b9004e22c8d710025027e36d8e291795024e390811b088e116200fc01f05c101b62f7818710520a9a011cecd008500563be802300863cb40498007004600540c385f70ef21b34991809f199201b405184b10341028e54e818116ed01b604980230bee1de400385cf2356237c0c3806d0bee1de404f85f502024c8c2f782f1037205dc09192bd054d027e01190a51699024e2f78023054e024c183892e8127027c3bc81870bde358c049409f8046010c79685f681274c8c88182a6802b0054036c0230bde317c2a0847b03f1005600a8047037218ec177806d020205f4048820900c64a1c537406d802a2b443bc86cd008e061c0118b0516160c8460a4047837218ec177856f014e49dc04d82b5235a4adc7d381fd20dd00561778187002a011c2b791ad000e01b456887792646027c19f406d830e005417780470ade46b400384a10aa61f9a023c02303ca079c6878b4d1f0a4b9c2b9401580462714505829515a2) (q (ReplayFast.packedGroup 6 0x16e002803b036600f402d80430c122f6c04c405b800a00f402180130c1206cc31c809900b614ec219828d219e423202dc005007a010c3048099000a00f42278043002600ec0d986390a7610cc023828d00d1010e00281b30076010c17780450866016c90f851306aa171c034c05102f1016e0fd806100b5019600281b30865016e0bf8dc4808700140d9803b0f1e07a431c804323160114943834702be433a021c045000a1e3c002803b036618e421d8bdb221606da01dc0050366010c03a803b22b2011602280492245011605e8e0b0342384a01dc005007a016c03a804308d200ec0228049034200940c84049a266061470d40459c160124891403b80ea07a4002863922d206cc219803b05e20fac1fb80e32416201409e403b800a016c03a878f0f6206d401e8601008606cc034803b2342039c0f4813b0b8e14cc4428065200a0112073d1a101ce116409d816d0c361d0a073c0050b8e4aec442404583ae3eec0128204807700140d9806900860bc431c8045007611642e1916908660fdc802817a807700ec03440cfa2ee3dd201dc00502da00f422781b500b60ce40d1860100ea010c0d9846908661d0c05d85550c3615bc0fd82c3186e3dd4067803a80d3010c034814e817b0094024c181223500ee024803b1431011600281b300860234022405b80b6001403a80430c7218342de845905e2176c3c781b3086645641f5811501c6058407389c7030a43a203ac00505e200f40d986390c12004c08c8075033610ca03ac005007a182402dc0430131012624e8110808b01147048e1903423842022c045004a060488c4045a24206148984043800a0bc401e8043196a012400282f1008607a465a4043800a06343c78043025e00140218075007a0bc40ed8601031a186c229886b089a06cc039804507f21b6c0bd80bd00b6031604690c2817b051c0929260808b001401e844d0c36076c300807300ea06343c785710f1a3dcc04a9216808700140d981a5000a00f40ed8601089a186c0c6878f22ee01d40228043018a142405e40c5800a0114021803d03b61804226861b031a1e3c8bb807500e602f676e821280eb00140ed803d08a60bc419c817c808b001401e81db0c02113430d818d0f1e45dc194832b0062084c7ba850900a9010e002803d03b61804226861b031a1e3c8bb82f1018a114c0d984690c7201d46c8917703c6072c0f08dd31b0a36641578e1b1bfe03cc06f8b3b080e063c1408dc5033e071c02281c90086074a03ac0c50c36121c2c78075055e386c05e8b48839736440f18dd31b0a36641578e1b1bfe376406f8b3b080e063c140819f0396071c8ef81550559078e0c8800483b700140d5c18d0366069406e418d800a004c58c417d82fa00c494140a981520012046c4b1011905fe81a8185205d059e4ab90bc81fb43a484f8c0f035103e60b081be817f39a4497817f132102362558974808344c489f81771c3100d600284790c6e00d402084d6806b001431b81b308f200d422a80d322ba268c05a4035800a11e40d98637017e15b40b38d3106ea176c08d8143232a02d401a8507250a023205fc00508f218dc05f85c319fa0f743178219189e4b1205fc0050c6e06cc23c915b016a4a1427a40b5800a18dc26b40ab80fa07c204fc04122b501fe2ef8633096202ba03bccff0fd612c409180ae80d30584057405982aa3c0202bc2fb0c2e08cc36986e30ec5004e0d9806900c600f42199255219e18e430485e90a7207ec009834b05e208d48ac805708a611340e883f5017e478c07e8d5700ee2c344cd4057807a06cc034843300c6495486786390c1217a429c81fb00260d2c178823500fe472401e8609036601a4031843324aa433c2f486390a7207ec009831106960bc403f80d507fe02d439f87c922b2478c14e8057089e227402c407fa2b207ec21d841901fa02bc4e3806101ce061480d4013a19e10cc8ac8bdb042e26c406c87bd22d21b6c05c834307e601fc055801303be027a034c03d0c12026401e85390366182403180f924aa07ec034818d03c636ea0c6c38f199901a60fd806881f300f429c81b30c1211343c680f312ae348c80f8213030e07bc07c8aed130d052e2298098817f0b140c5406980c2407a031c0630232170c30484550c12197c2e085390bd219340cc865103a200d48f292bb0a6d00b61b385390bd2495401485cd0316188417984dd01e600b430484570202010463f80bf04de086403440f782ee3fc205fc1010c120bcc31083670a7217a498f80bf00d103964528db1033236b2034c213030e3c440c685d309ee1b4c9508616805b17a4310860f08a603dc16880e480530dc41bc92550ade14e42f486251a561814301802908ae00b401980f10706062c1ad8c0f032d00b601681e1038a07cc92688c4805315bc31286030c0a49546958c110bd2172c22381ab005201a433980e5862a084c0748f7680d315bc69581ab08a214e40f384470b9617a43399345059a0c5419f80e90426061c0df928d1fbe37ac7818f5b21964334072814b00d21e2a014cd2b0052076c04740f78c4217a430784790c3a03dc2e3844d1efa08548ac81fe81ef18842f4860f0eea0bcc39f82ef08f206fc29c81090c3a14ac11080f3006603dc10981870316355c1338b0d11ba235403c88de844300b46bf934484330fd426941cf839e) (ReplayFast.packedGroup 6 0x2409780c31c3645040bb91328027004c07e40bf802602fa016c013039900160168004805300a400240b1816200120fec01303f90396072800480c7018c0024047808e0012084c01302110046008800481af035c00242018026403206dc0db0009064e0c9800483ff004c39341f3802609ca0f8c013182d031e063800480bb004c02e41ef8026210a064c0130191017e02f800483db004c14241eb80260d8a0e8c1d10009070e00280130385078e00989e683c3004c3c941dd802626920edc0130b29074e0098a2a839f004c98f41cb802619120e4c4810009071e00989aa838b004c26141bf8026303a0ddc0130ed106de0098d2a836b004c75c41b380263aba0d5c013188d06a60098c728343004c942419f802648e20cdd1cb0009047e009811e8323004c80a418f9c5600120c6ccdf0009062667e800481d3004c074418380263d9a0bfc01324f105f68ca800482f7004c6a14179802634fa0afce630009055e63b8004829722140024147905e001209dc01305e904c63058004825f1814002412b8c6e0012090c5fd000904762fd8004822b17ac00241138bd20012088c013062d043600983148217004c1484103802606ea07cc013037d03d6009894681e7004c4a740eb80262352073c0131299038629c800481bf004c14540d1802628fa067c6090009032e30180048187181c00240c180260b6205ec0051e4209ac78a81771b010296009931a813b004c4a440918c461002047c01301f1022e0078209035d022600988d5001a2532004c00921e60804871403987f20982004c005029611e404e800500260244871847902963c2423480a50c0637cc01c80890346350c0df8149011e05544c4895101163ecc07081030cfe48b408580091ec2062433c813110060942004c013037e3ae46a18008811f004c0df8eb90292350c784803912ea022c7d980e1020619fc91681131ec200260049098811705240d18d231a4a1dd40b1880d02ca3d8475280c30c4a037c2aa81030d4a1a0c251866b0115022600280130122438c23c8fe5011205244d58155201902260028fe5029602448718479017a0224294808e8113001423c809121c63f9405e814b1be6022405286031a4a05ac312817d213102267f280cb1e1200e40c38ea502ae02f40ba87751ec20cfc06f8755052e040c2638683023a128c335866101120e9c69a81eb049502f600989ab02aa2382052c1a921c5024687b80050026029422685e908f2052c23481871a4a14e4109808f00e6042480f81ef2132253c4c3931f263631d412e80c10122237a052c00508f2052c04ec14f011a43d2047c0132229021600980050bd209b4039844f024102060028469014e182405888a5030a3f8203ed0431b8a05dc81a4075800a004c08d927722da4764007814f19fa183402a82d900d20254663837f1eea0ae41af406980260bcc421906c80b70014007845505e60414055805b0c3e17e403a810d0a0e34040344075801e0bcc08d8073186e01a6009808e80b7046c8ec9277001e11546b480e2808711e4002403f85f62caa01ec199022d00060008ec9030a359201dd01b203206146dd402f8426023407540219db60fdc2194013800a00f4009860903d2001401e801305ae016c010821100860bbc31c915b23ae4d14300844d00e630fc3048069048a114c0d9831d1a5a00ec0438269005d00ee002803d0026182402d8601007606cc8c586ec805f084c4ab8fd5025600bc01f8f8080d300140108043007a004c30481b3010100860028013007a010c16b860900b601a409781fb010a07a4300844d1a5a14c403e8021010d01a6002805b008600f4009860905ae0014097806880b70014021803d002618240d9805b00ea02060f481a5187d01d6002805b05de00f402180130c12180416b844d0c7207a48ad91771a6201540438005007a004c16b805b05de18e4304804303d2456c698860100aa163c2269177187e114c01d833904d20754109802f025616340ab857703d9016e02d91bb000a00f4021844d0026180402d80b70c120b5c11181e900e901f600281b322b1016e002801305ae00f402186090c0211343d881e922ee016c03ac08700cb315c0e291e080b7001400982d7007a1804021844d0c12016c03281e90076029422981b305fa0cec03a85010b9a02744ab8a4110b101d6002803d00261824034405b800a004c16b803d00861824300844d06ee07ec03a83f303d20cec02d4075800a00f402180130c120ddc034c1fb00c2077202dc0cf0425004e021805b007601a43f483771c7a0374009853a80d301a4002405b800a016c034c2ef008604640d58cb480b7016c009c00500261eda02dc0050086016c0d991e90a7607ec030902480b7001401e8043089a046406e85fd002614ec27e837506fa173402d8f7b00fa02040e780aa80b7001402180dd002614ec1bb81b30306001401e8043023203742fe844d002645dc001853b09fa173458c8453007646ec19b8a41161a269c1094043800a010c01e8609013200140d9803b17b6001401e80430c12016c009806900ea050422c4075800a00f40218609023206cc02d80130c7202f2034c005007a010c304811900ea004c02d81b30c7201a405ec53b086642a42434075800a06cc07a4069800a010c009803d01a2182401d81b3009a433c11a91c90e85)))) (q (q (ReplayFast.packedGroup 6 0x31040b281b524c60b0401c814b0b8e13b407f81250a5607dc003803b811a009a01cc00101ae05ec004803324c6028c07c8171188218740e1825480670004004802901ae05ec06180330c4a17040e0403380020024089861b006600e415c835f000500e627681130a6500ce06b80f902f2044c01980391c5214ca01cc0330012035c07c81e1036643ba019c0010012086c06b80f902f200e4019803b19e6031400c4039807600e40fd80d701f21b6c2b8403b800200a406b80f905e605ec01c80c3019203040f48625014a164c042852f048609bc0b681eb012a06cc76581c0804f009c8a140398002030406b817b09ce0702014c0010182044c098812b02f603e401481130262188430f81b716c60702014c029001100be0d7808f015d00a608a8131025603e40bf8029068204da014c115026204ac07c817f16c6077431086190052020c000811501464aba014c45b08ae2ba40b181c28047116c22b8379038600e467a4011809e070a006c1c30311002e17980e10312116c222806300521ffc0e1400981820002001c00101a6033c022400180020724001800b01c20132001c0090022000400182c9067e008c03588df130e00344bb402380121dd40c3801101f219dc365915301623f7c03f81c6800701e400080030012046408a877500e600bc05740098002002401181110595008e07e800b0002086c011801101c21cfc29080bd001203e408c805102122f2c0e583791a3e00ec040806b0351008e00880f9000204640058115017a01347f580230352113403580732049013691080fc80130044005804d0012456406e4009839e03e4070852522b202640048367009206a40c38183067e42842cc8fdc809b073c00082cb033a427404680ae8023013400081190016024c04b80a122b201bc04d8521002218840dd40a180020454050812d0a6d028605e800102320b1c06e8099089a062a04dc001022a3df2037c001022a01ba04bc093009a002c08c80bd012e032c070805124ee03f204bc001022a49bc1674093a32200040268115012604b4165811903b1024e005852501b901be0968f7c809b013406e806f001501e6076800080df02f407080cb0232014493b80f680a3037c0ae404da2b20442005c04d001613c429d80dc809b002c278853b0099002e05e805100de01e41c78009023207b421991590b2247a4049867d012e002c2bd820080172254000811501424b4400591c3237a05047c78c431ef5025e7f18fe908c63cda03cc06f01ce007403b893c80df01444ba897901fa0e3c2bd83770012164487590df030a37ea028c98f12ee261c0aa84af21cd009e0eb8181002744ac89c84851f8100060788027003a004c000819303ce039c436892c800301440788001017a01bc06f80a501ee08a46cd406f80a20024078800102ba255c179856f0136025a028c0f10026044c0008433037e45640ee811900a205748e882b5200a01ca028c0e1213d009e009800101e202f41c78009023210cc0df909f0196038493b815c802703c400984330012009c1118002802703c40288013146a297c09380d080a303c4009838f001206fc79181d3212501360df909e802700041118119017a013493b80cb0025013605e846901be427c6ab853b0a0e036c84b81852129009e01380eb071e01bc5f14001800202f407880f9038a088c0268453021a026404081bf0306355c84f805109fe048490a404d800201e41118003016603c407c821301fa269c009853b06660ddc18d8c8703ca026402691a5158101e600080f100f203f400989d50a7501e605e80f908a603a404c8081037e10ec20d80e4800303c408980bf0152000405e81190152044c03c80730b8e11340ab8e4d013101e6109810b1aad000605e811901f204340c38213002600041b3844d00e6355c0df80090092031c0d44001817a061c05980f90132020422c80d503524694000807911b9043605e80f908a61c1404c8081037e355c0c140bf817e084a074c62f043902fe05e8119022603c407e810f017e045c04c40bf830e03e4210810d01d20cfc05f8fdf1e9606aa0aec1fb00c2402a08bc44d1a59043e27380e1243d03f621980f792ae0022078c043017903960788200817b02f407240f18006428428c909681cb039484b81771bb503ae10784330011039684d80bd837e065a058c2fb0112027202fc05f016202f406d40c7854a0cfa05ec185018d02d605a843280f301e407540b182ba043c6ef405f9bba429c0bb90aa809303940ad8181016101060208047808e38440cc8e1c808f056c0c09134807b11440e1402d805a00f4430402da172045c0bb8de2800b002405e804903c6063c07e8131000a030402380d308a2194428f80531afe03c47de80e3185a042c04690ba800b002405e8651008e03040f1818f01fa012409880d308a247f46bf805300be073479c800502ae07f407c40058092002405e865103c6011c060818f01fa017c06981cd1e7211446bf805306ce04c407b81570b9207f4002802c83fb0414714805d0c460ff20e6c0cd0b920ae40ab40478092034c05e800903c6063c07e804902621944023853a81ef36c407b8ff6808f04c422881cd0182014c28184fd008e0dd431285cd242a0bcc1498f7b056e037c4488d210d9e07f2024c0bd0012033c024845322450736283921081fb) (q (ReplayFast.packedGroup 6 0x64410680b7043e00d400d813b046e2c640f840018b86002400a80230016004c00680010336051a000c015004606c40c6801301be00cc0098015001600340048147000a037c0d18421013a00041bb8d97061d008e0ee8004803325d4073803f11b9005600c80050026003c001800d09ae24f48ac811112ea02c400a40198012045400285c30b8e004c007800d09ae00bc0df915909623df44d940118026003c002800d002200a480284d722b10046009800d08aa115c5a881f5184e015402580ef187638d409e862507e647ba007c00f00120014001811502fa039c0578123022a05f449e82fb00e2040401b400580060014008893d002200744ba807701cd003e007801316a211540d7811b001a02bc0718c3b02d20d74015862507de022a002c0050032004c01681ae8033046c0048115001a05f409881e100a10016013802300320014022800d005e010c269402f800624f4017801c804f00140228003031e24f400e84b1005d0016008808d002200c40028ff9004e36d4009815b1ff900c60088003127a00740178019004d00be2e9809d149e0bec7cd8a9b0eba0bcc5e98bf9093e156c02b402780220234011d1431c42060489c40058012000c00e893d052e00340e384b1000a198c011815f004a08040aa9138804b060c0298cd103523cf40d540238032071a002c0050033004c0114005a28644a40128e208007009c00284690026006400184ab1ffe0e3c24e84b5038e061c22085d3037201b460f85430355000e00c849d000a004c01384b5000600c4017803b0832054201dc0bb056a00ea017c1f5007a00bc22c403d82460eac006843f088a123c0d380410e5e45bc030919b027100c60018009000a052425a80190026009c15580310eea00bc109808d1c423e0c7ff8f2500ce2d84056402f820a00ba018c00d096a009c0018019000a08fc01082f30c46004c01881750e9611642e3850b007707ec030808d208d00c600684b5004e000c00c8005047e008422981730061008601086248063009c25a80031db60ffc219402fa2b204f2001c005002612d400681e90006476405d80df02cd000e00280090026000c226845303d2009c01784b50032045400680730076084c2c5803d06be011c027816b06fe00c43124047822a07a403982ab02ea011c3ba8798805f00240028019093a004c01384b50756000c0f48453089a0d74017812300820cc40238139011a12343654047822a079c03480608083004c05d8142805f0d74226845302ea0fc40fb4019800a004c0138009022a003408d800f015600bc071800308a6084c19f81870082006403a80650b1600f402691b10b9a017c7de882d05f60de402e80f280830014009802f004e0cfc0ea84b5038e2794044402f815e12d401b80ef005e456409f403781c632640a7402f81c602bc08d84b5001a05a47a68432800b12d40068005037e00bc32f8037001e06bc22a8b51034a02bc3128169187500de25a808d217d00be0028009001a045409884b502b23b1c19f8213013a0a5c17d8e07120e00bc01b812911b21d74219402f813a06bc080805b038e33e2002c009004e01040068115026206bc0808005009212f40234027896a009c0178063008312ac0204063896a0772013c01308d212d400481e10346018c257866300a21104337848902460eac0ee802680a3004c07c800b022a003c05780e300a206b40b0816502c60b540a781ef0b9203ec0434063896a0784031809d05f60cfa031c013096a002c09a8063095e12ac4bc800f00a2076c0a940638026444202fc1d5221a12f4888405581de05a40a2402d800e000a014c195200900562588dfd221e05dc8834011801a010c26d400d805a04ac006801103ba01ea008c011001a00a400a8454805300a4016800d00aa32b430c801108a201cc30f862100f606fc1fa807d04f20182008c12b00aa00340168cad035e116c22b844700f645640e883f50f5648140084015801a00b4228801480bb0e1c07a4055805a04ac006843300f5000602f800080a7028c000405185860002026c2bb000100f615c8000805b04bc0004029823a0002009c0cf000100360618000800f00341bb8375000e046c0a18c8a800f014c009800d06ee00a40b78451000e00ac03d81f5002100ae000812f1f6900a60d0823b0089004e0b08c3a801b002c009800c804712c402040138046114400580d907d2067c009402388a2002c6b483dd02c2004e099853b0023082c0eb81770025003629d807a801700040898029019e0384005800d00c6008c02a8011019a030415c917d00590046000802901c20034011878d0056033c22b801118b5008e0008029019e002c069400d8002002c014812f019e018c004800d004600f40268105020e034c0008063019e3ce42288d7f031e0172026c00b008b063c07c403d800200a40678063025e0034011800b0012038491781fb01be024422891fd005b00b4109400d800200a4031812f013d002e00080c1000200a4067800b014a017a005c00100520774005806301b204bc08983f507e60de4006803d0c4a4cec8fe816f03e6430490a400b800200a403180cf01b204bc219823b040647bc05c80c1023e077c5b1815723fa167c0e1845b0016342a019c9e3136626bc7ab4029805207b4019403983d249da019c00101ae05ec07c80090066) (ReplayFast.packedGroup 3 0x1408a800102fa10ca008cd870865002e0048115000205f4002800d0015001e0018009022a00040be893d003a0a5c0068131001e00140808453089e05343658723000e002e07c803903fd001e05381e9001a0454098846902fa1b5c0e380250962177c02c82008003003c002800300260044000845508ae001c0058015002e00d400c893c802b003417984d7037a0082005c013000211540028457000e0044004800d01be1d2c112800b020a3b6c06f801308aa115c00380b5002611545a88115001a3e1c0a381f909ae1f22005c11506a604ec1f986248003004c0048005001a170c00a800b01b2008c00081f30206))) (q (ReplayFast.packedGroup 2 0x3c4ba84410bbe43c426e800b243e10ca006c11502fa0534103810106aa10ca005c11502fa00740fd8ccd1f9a005c00a4007801e002408a800102fa000c00e8005001a001c005801100260d540f4801502be01cc00b8fcd1ffe12c45fb40178352007c0c14015814e071c25891392252061471040138012) (q (ReplayFast.packedGroup 1 0x3e400540038012000c0028001000e0454007817d005e12c400681fb199a411a006c0bb0865002e0048003000a0004003800d0d9604540be801d127a) (ReplayFast.packedGroup 0 0x120454000817d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35646 : (runProg 6 (evenMask 217) (s35646,get4 s35646 0) p35646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h52 h56 h63 h64 h68 h76 h84 h87 h90 h93 h99 h100 h106 h107 h110 h111 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35646 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4107 u117 117),Z7489,(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5030,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1976 u110 110),(R Z5824 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3107,(R (R Z6856 u68 68) u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4472 u100 100),(R (R Z7633 u24 24) u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2304,Z6188,Z2304,Z2304⟩,⟨Z3413,(R Z6972 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z440,(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R Z7768 u28 28) u52 52),Z440⟩,⟨(R u63 Z1562 63),(R (R Z5419 u93 93) u100 100),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2592,Z6476,Z2592,Z2592⟩,⟨Z3642,(R (R Z7126 u24 24) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4877 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1767,(R (R Z5562 u93 93) u117 117),Z1767,Z1767⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6743 u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3863,(R Z7285 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4208 u100 100),(R Z7527 u28 28),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,(R Z5972 u68 68),Z2030,Z2030⟩,⟨(R u126 Z3203 126),(R (R (R Z6881 u52 52) u68 68) u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z296,(R Z4595 u107 107),(R (R Z7696 u24 24) u28 28),Z296⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5281 u107 107) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2358 62),(R Z6252 u24 24),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3458,(R (R Z6994 u28 28) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R Z7809 u111 111),(R Z545 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5441,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z6548 u28 28),Z2643,Z2643⟩,⟨Z3696,(R Z7165 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R Z754 u111 111),(R Z4910 u84 84),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1833,(R Z5639 u117 117),Z1833,Z1833⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z6770 u68 68),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,⟨Z3885,(R Z7336 u99 99),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4279 u90 90) u107 107),(R Z7561 u111 111),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5121 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z6032,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z6898 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4644,(R (R Z7728 u24 24) u52 52),(R (R u71 Z333 71) u87 87)⟩,⟨Z1375,(R Z5321 u90 90),Z1375,Z1375⟩,⟨(R Z2475 u64 64),Z6320,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3527,(R Z7043 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z647,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R Z7844 u52 52),Z647⟩,⟨Z1653,(R Z5479 u107 107),Z1653,Z1653⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6628,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3762,Z7211,Z3762,Z3762⟩⟩,⟨⟨Z808,Z4955,Z808,Z808⟩,⟨Z1908,(R (R Z5683 u100 100) u117 117),Z1908,Z1908⟩,⟨(R u121 Z2958 121),(R Z6801 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R Z7381 u52 52) u99 99),(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4376 u93 93) u100 100),(R Z7593 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R (R Z5174 u84 84) u117 117),Z1113,Z1113⟩,⟨Z2198,Z6104,Z2198,Z2198⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4746 u12 12) u76 76),(R (R Z7748 u28 28) u99 99),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5365 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6404,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,(R Z7079 u111 111),Z3595,Z3595⟩⟩,⟨⟨Z679,(R (R (R Z4844 u12 12) u76 76) u100 100),Z679,Z679⟩,⟨(R u65 Z1695 65),(R (R Z5524 u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6708 u111 111),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3809,(R Z7252 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z854 65),(R Z4995 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1939,Z5732,Z1939,Z1939⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6833 u24 24) u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R (R Z4026 u12 12) u76 76),(R Z7445 u28 28),(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4139 u84 84),Z7506,(R u1 Z13 1)⟩,⟨Z922,Z5040,Z922,Z922⟩,⟨(R u7 Z1986 7),(R Z5839 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3117,(R (R Z6860 u68 68) u111 111),Z3117,Z3117⟩⟩,⟨⟨Z268,(R (R Z4480 u100 100) u107 107),(R Z7643 u28 28),Z268⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5249 u100 100) u107 107),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2316 u61 61),Z6204,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,(R Z6979 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4776 u12 12) u76 76),(R (R Z7780 u52 52) u99 99),(R (R Z487 u76 76) u90 90)⟩,⟨(R u63 Z1568 63),(R Z5424 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2605,(R (R Z6496 u24 24) u28 28),Z2605,Z2605⟩,⟨Z3649,(R Z7132 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4884 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R (R Z5573 u93 93) u117 117),Z1788,Z1788⟩,⟨(R u63 Z2840 63),(R Z6751 u68 68),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3873,Z7299,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4228,Z7535,(R u65 Z29 65)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5082 u84 84) u90 90),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u56 Z2047 56),(R (R Z5988 u24 24) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 Z3229 63),Z6886,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4603 u107 107),(R Z7707 u24 24),(R u7 Z305 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5288 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2402,(R Z6268 u99 99),Z2402,Z2402⟩,⟨Z3472,(R (R Z6998 u28 28) u111 111),Z3472,Z3472⟩⟩,⟨⟨Z609,(R (R (R Z4801 u12 12) u76 76) u100 100),(R (R Z7815 u52 52) u111 111),Z609⟩,⟨Z1637,(R Z5447 u100 100),Z1637,Z1637⟩,⟨Z2652,(R Z6568 u28 28),Z2652,Z2652⟩,⟨Z3732,Z7175,Z3732,Z3732⟩⟩,⟨⟨(R Z779 u12 12),(R Z4921 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1844 u52 52),(R Z5657 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2936 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z3939 u107 107),(R Z7349 u24 24),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u90 90),(R Z7566 u52 52),(R u1 Z45 1)⟩,⟨Z1083,(R Z5141 u84 84),Z1083,Z1083⟩,⟨(R u121 Z2126 121),Z6048,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R Z6906 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z338 7),(R Z4715 u117 117),(R Z7736 u28 28),(R u7 Z338 7)⟩,⟨Z1384,(R (R Z5333 u90 90) u93 93),Z1384,Z1384⟩,⟨(R Z2480 u64 64),(R Z6340 u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,Z7055,Z3534,Z3534⟩⟩,⟨⟨Z652,(R (R (R Z4829 u12 12) u76 76) u107 107),Z652,Z652⟩,⟨Z1657,Z5489,Z1657,Z1657⟩,⟨Z2735,(R (R Z6648 u52 52) u99 99),Z2735,Z2735⟩,⟨Z3778,(R Z7220 u99 99),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z814 1),(R Z4968 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u117 117),(R (R Z5689 u100 100) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7404 u99 99),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨Z160,(R Z4392 u93 93),(R Z7603 u52 52),Z160⟩,⟨Z1118,(R Z5197 u90 90),Z1118,Z1118⟩,⟨Z2242,Z6124,Z2242,Z2242⟩,⟨Z3373,Z6933,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R (R (R Z7752 u28 28) u52 52) u99 99),(R u1 Z404 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5369 u90 90) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z7090,Z3611,Z3611⟩⟩,⟨⟨Z684,(R (R Z4851 u12 12) u76 76),Z684,Z684⟩,⟨Z1715,(R Z5534 u93 93),Z1715,Z1715⟩,⟨(R u62 Z2792 62),(R (R Z6720 u24 24) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3828,(R Z7256 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z866,(R Z5000 u100 100),Z866,Z866⟩,⟨Z1951,(R Z5739 u117 117),Z1951,Z1951⟩,⟨(R u121 Z3046 121),(R (R (R Z6837 u24 24) u52 52) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4032 u12 12) u76 76),(R (R Z7450 u28 28) u111 111),(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4162 u84 84),(R (R Z7515 u24 24) u99 99),(R u1 Z17 1)⟩,⟨Z938,(R Z5060 u84 84),Z938,Z938⟩,⟨(R u7 Z1993 7),(R Z5926 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3123 u122 122),(R (R (R Z6866 u68 68) u99 99) u111 111),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z287,Z4524,(R (R Z7650 u28 28) u52 52),Z287⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5260,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2321 u61 61),(R Z6224 u111 111),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R (R Z6985 u24 24) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4782 u12 12) u76 76),(R (R Z7794 u52 52) u111 111),(R Z514 u12 12)⟩,⟨Z1585,(R Z5429 u93 93),Z1585,Z1585⟩,⟨(R Z2611 u122 122),(R Z6512 u24 24),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3663,(R Z7149 u111 111),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R Z5590 u100 100),Z1819,Z1819⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z6757 u68 68) u99 99),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3877,(R Z7313 u99 99),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4256 u90 90),(R Z7547 u99 99),(R u65 Z33 65)⟩,⟨Z1027,(R Z5091 u84 84),Z1027,Z1027⟩,⟨Z2071,(R (R Z6004 u68 68) u99 99),Z2071,Z2071⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6890 u24 24),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4623,(R (R Z7714 u24 24) u99 99),(R u71 Z319 71)⟩,⟨Z1361,(R Z5294 u117 117),Z1361,Z1361⟩,⟨(R u63 Z2413 63),(R Z6288 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3501,(R Z7016 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z620,(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z7824 u99 99) u111 111),Z620⟩,⟨Z1641,(R Z5455 u107 107),Z1641,Z1641⟩,⟨(R Z2662 u99 99),Z6584,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3738,(R Z7185 u111 111),Z3738,Z3738⟩⟩,⟨⟨Z788,Z4931,Z788,Z788⟩,⟨Z1879,(R (R Z5672 u100 100) u107 107),Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z6788 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7356 u28 28),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4316 u93 93),(R Z7583 u24 24),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),(R (R Z5160 u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 Z2171 106),(R Z6064 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3328,(R Z6915 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4736 u12 12) u76 76),(R Z7740 u28 28),(R u71 Z362 71)⟩,⟨Z1391,(R (R Z5348 u90 90) u117 117),Z1391,Z1391⟩,⟨Z2500,(R Z6360 u24 24),Z2500,Z2500⟩,⟨Z3568,Z7063,Z3568,Z3568⟩⟩,⟨⟨Z657,(R (R Z4833 u12 12) u76 76),Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5509 u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2743 u61 61),Z6672,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3786,(R Z7240 u24 24),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4975 u93 93) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1926,(R Z5717 u107 107),Z1926,Z1926⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6814 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7416 u99 99),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4408 u93 93) u117 117),(R Z7613 u99 99),Z194⟩,⟨Z1124,(R Z5210 u100 100),Z1124,Z1124⟩,⟨Z2259,(R Z6144 u99 99),Z2259,Z2259⟩,⟨Z3380,Z6941,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R Z7757 u28 28) u52 52),(R u65 Z421 65)⟩,⟨(R u126 Z1542 126),(R Z5391 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R Z6440 u111 111),Z2560,Z2560⟩,⟨Z3616,(R Z7100 u99 99),Z3616,Z3616⟩⟩,⟨⟨Z692,(R (R Z4857 u12 12) u76 76),Z692,Z692⟩,⟨(R u106 Z1743 106),(R (R Z5538 u93 93) u117 117),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6731 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3833,Z7268,Z3833,Z3833⟩⟩,⟨⟨Z882,Z5006,Z882,Z882⟩,⟨Z1957,(R Z5791 u107 107),Z1957,Z1957⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6842 u28 28) u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R Z4059 u90 90),(R Z7469 u99 99),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4192 u90 90),(R Z7523 u28 28),(R u65 Z21 65)⟩,⟨Z943,(R Z5066 u84 84),Z943,Z943⟩,⟨(R u71 Z2007 71),(R Z5956 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3195 126),(R (R Z6875 u68 68) u111 111),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z292,(R Z4540 u117 117),(R (R Z7692 u24 24) u28 28),Z292⟩,⟨(R u57 Z1245 57),(R Z5264 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6240,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3446,(R (R Z6989 u24 24) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4791 u12 12) u76 76) u90 90),(R (R Z7800 u99 99) u111 111),(R Z540 u76 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5435,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2632,(R (R Z6528 u24 24) u52 52),Z2632,Z2632⟩,⟨Z3675,(R (R Z7156 u52 52) u99 99),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨(R u56 Z2881 56),(R (R Z6762 u52 52) u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3881,Z7328,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4264 u90 90),(R Z7555 u52 52),(R u1 Z37 1)⟩,⟨Z1046,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1046,Z1046⟩,⟨(R Z2080 u120 120),(R (R Z6020 u68 68) u111 111),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),(R Z6894 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4633 u117 117),(R Z7723 u24 24),(R u71 Z326 71)⟩,⟨Z1369,(R Z5316 u90 90),Z1369,Z1369⟩,⟨Z2459,Z6304,Z2459,Z2459⟩,⟨Z3519,(R (R Z7020 u52 52) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z626,(R (R (R (R Z4817 u12 12) u76 76) u93 93) u107 107),(R (R (R Z7830 u52 52) u99 99) u111 111),Z626⟩,⟨Z1649,(R Z5460 u117 117),Z1649,Z1649⟩,⟨Z2694,Z6600,Z2694,Z2694⟩,⟨Z3756,(R Z7195 u99 99),Z3756,Z3756⟩⟩,⟨⟨Z800,(R Z4944 u90 90),Z800,Z800⟩,⟨Z1895,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1895,Z1895⟩,⟨(R u121 Z2954 121),(R (R Z6795 u24 24) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7370 u99 99),(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4344,(R Z7589 u28 28),Z88⟩,⟨Z1106,(R (R Z5168 u84 84) u117 117),Z1106,Z1106⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6080,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3341,(R Z6922 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z7744 u28 28),(R u71 Z369 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5356 u90 90) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6376 u99 99),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3589,(R Z7072 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z665,(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),Z665,Z665⟩,⟨(R u1 Z1677 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2777 62),(R Z6684 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3803,(R (R Z7245 u24 24) u111 111),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z847 65),(R Z4987 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1933,Z5726,Z1933,Z1933⟩,⟨(R u57 Z3021 57),(R (R Z6827 u52 52) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4018 u12 12) u76 76),(R Z7436 u24 24),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4439,(R Z7624 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R Z5218 u117 117),Z1128,Z1128⟩,⟨(R u106 Z2280 106),Z6172,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3386,(R Z6961 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7762 u28 28),(R u65 Z428 65)⟩,⟨Z1554,(R Z5398 u90 90),Z1554,Z1554⟩,⟨Z2585,Z6460,Z2585,Z2585⟩,⟨Z3620,(R (R Z7121 u24 24) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1756 106),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u56 Z2828 56),(R (R Z6737 u24 24) u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3859,(R (R Z7275 u99 99) u111 111),Z3859,Z3859⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5021 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1969,(R (R Z5798 u107 107) u117 117),Z1969,Z1969⟩,⟨Z3102,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3102,Z3102⟩,⟨(R Z4076 u100 100),(R Z7480 u111 111),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4108 u117 117),(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨Z917,Z5031,Z917,Z917⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,⟨Z3114,(R Z6857 u68 68),Z3114,Z3114⟩⟩,⟨⟨Z247,(R (R Z4477 u100 100) u107 107),(R Z7634 u24 24),Z247⟩,⟨(R u7 Z1148 7),Z5241,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2308,(R Z6192 u24 24),Z2308,Z2308⟩,⟨Z3415,Z6973,Z3415,Z3415⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z4770 u12 12) u76 76) u93 93),(R Z7773 u111 111),(R (R Z462 u12 12) u42 42)⟩,⟨Z1564,(R Z5420 u93 93),Z1564,Z1564⟩,⟨Z2598,(R Z6484 u111 111),Z2598,Z2598⟩,⟨Z3644,(R Z7128 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,(R Z5564 u93 93),Z1770,Z1770⟩,⟨(R u63 Z2836 63),(R (R Z6745 u68 68) u111 111),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3864,(R (R Z7290 u52 52) u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4218 u107 107),(R (R Z7528 u28 28) u111 111),(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5077 u84 84) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2041,(R Z5976 u68 68),Z2041,Z2041⟩,⟨(R u126 Z3208 126),(R (R Z6883 u52 52) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z297,(R Z4596 u107 107),(R (R Z7698 u24 24) u99 99),Z297⟩,⟨(R (R Z1310 u28 28) u30 30),Z5285,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z6256 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z6995 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z599,(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z7810 u52 52),Z599⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5443 u100 100),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2644,(R Z6549 u28 28),Z2644,Z2644⟩,⟨Z3716,(R Z7167 u111 111),Z3716,Z3716⟩⟩,⟨⟨Z758,(R Z4914 u84 84),Z758,Z758⟩,⟨Z1836,(R (R Z5654 u100 100) u107 107),Z1836,Z1836⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R Z6776 u68 68) u111 111),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩,⟨Z3886,Z7337,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4282 u90 90),(R Z7562 u52 52),(R u1 Z42 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5127 u84 84) u100 100),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6036,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3320,(R Z6899 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z334,(R Z4659 u117 117),(R (R (R Z7730 u24 24) u52 52) u111 111),Z334⟩,⟨Z1376,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1376,Z1376⟩,⟨(R Z2477 u64 64),(R Z6324 u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,(R Z7046 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R Z7846 u52 52) u111 111),(R Z649 u93 93)⟩,⟨Z1654,Z5481,Z1654,Z1654⟩,⟨Z2722,(R Z6632 u99 99),Z2722,Z2722⟩,⟨Z3763,(R Z7213 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R Z809 u76 76),Z4959,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1919,(R Z5685 u100 100),Z1919,Z1919⟩,⟨(R u121 Z2959 121),(R Z6802 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7389 u111 111),(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4379 u93 93),(R (R Z7594 u28 28) u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5193 u90 90),Z1114,Z1114⟩,⟨Z2207,Z6108,Z2207,Z2207⟩,⟨Z3357,Z6927,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R Z7749 u28 28) u99 99),(R u1 Z395 1)⟩,⟨Z1461,(R Z5366 u90 90),Z1461,Z1461⟩,⟨(R u57 Z2515 57),(R Z6408 u24 24),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,(R Z7080 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z680,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z680,Z680⟩,⟨(R u65 Z1703 65),(R (R Z5526 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6713 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3823,(R Z7253 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z856 65),(R Z4996 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1945,Z5733,Z1945,Z1945⟩,⟨(R u57 Z3032 57),(R (R Z6834 u24 24) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4028 u12 12) u76 76),(R (R Z7446 u28 28) u99 99),(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4146 u84 84),(R (R Z7512 u24 24) u28 28),(R u1 Z14 1)⟩,⟨Z926,(R Z5043 u117 117),Z926,Z926⟩,⟨(R u7 Z1987 7),(R Z5858 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3118 u122 122),(R (R Z6861 u52 52) u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z269,(R Z4484 u100 100),(R Z7646 u28 28),Z269⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5252 u100 100),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2318 u61 61),(R Z6208 u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,(R (R Z6982 u24 24) u28 28),Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R Z4777 u12 12) u76 76),Z7787,Z493⟩,⟨(R u63 Z1569 63),(R Z5425 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2607 u122 122),(R Z6500 u24 24),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3651,(R Z7138 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1789,(R (R Z5577 u93 93) u117 117),Z1789,Z1789⟩,⟨(R u63 Z2842 63),(R (R Z6753 u24 24) u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3874,(R Z7300 u99 99),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4236,(R Z7539 u99 99),(R u65 Z30 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5088 u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2048,(R (R Z5992 u28 28) u68 68),Z2048,Z2048⟩,⟨(R u63 Z3230 63),Z6887,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4607 u107 107) u117 117),(R Z7708 u24 24),(R u7 Z309 7)⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨(R u63 Z2404 63),Z6272,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3475,(R (R Z6999 u28 28) u52 52),Z3475,Z3475⟩⟩,⟨⟨Z612,(R (R (R Z4804 u12 12) u76 76) u107 107),(R (R Z7821 u52 52) u99 99),Z612⟩,⟨Z1638,(R Z5448 u100 100),Z1638,Z1638⟩,⟨Z2657,Z6572,Z2657,Z2657⟩,⟨Z3733,(R Z7178 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z780 u12 12),Z4926,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1871,(R Z5658 u100 100),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z6785 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7353 u28 28),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4299 u90 90) u117 117),(R Z7568 u28 28),(R u65 Z66 65)⟩,⟨Z1086,(R Z5142 u84 84),Z1086,Z1086⟩,⟨(R u121 Z2128 121),Z6052,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z6907 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z339 7),(R Z4716 u117 117),(R Z7737 u28 28),(R u7 Z339 7)⟩,⟨Z1388,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1388,Z1388⟩,⟨Z2497,Z6348,Z2497,Z2497⟩,⟨Z3563,(R Z7058 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z653,(R (R Z4830 u12 12) u76 76),Z653,Z653⟩,⟨Z1658,(R Z5490 u117 117),Z1658,Z1658⟩,⟨Z2738,(R Z6652 u99 99),Z2738,Z2738⟩,⟨Z3780,(R Z7227 u24 24),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z817 1),(R Z4971 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u117 117),(R Z5696 u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6810 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4003 u12 12) u76 76) u100 100),Z7407,(R (R (R Z4003 u12 12) u76 76) u100 100),(R (R (R Z4003 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4396 u93 93),(R Z7605 u99 99),(R Z162 u12 12)⟩,⟨Z1119,(R Z5200 u90 90),Z1119,Z1119⟩,⟨Z2247,(R Z6128 u24 24),Z2247,Z2247⟩,⟨Z3375,(R Z6936 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R (R Z7753 u28 28) u99 99),(R u1 Z405 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5383 u90 90) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z6424 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7093 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z686,(R (R Z4852 u12 12) u76 76),Z686,Z686⟩,⟨Z1718,(R Z5535 u93 93),Z1718,Z1718⟩,⟨(R u126 Z2815 126),(R (R Z6721 u28 28) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3829,(R Z7258 u99 99),Z3829,Z3829⟩⟩,⟨⟨Z875,(R Z5003 u107 107),Z875,Z875⟩,⟨Z1953,(R Z5743 u117 117),Z1953,Z1953⟩,⟨(R u121 Z3048 121),(R (R Z6839 u28 28) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R Z7451 u28 28) u52 52),(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4164 u84 84),(R Z7518 u24 24),(R u1 Z18 1)⟩,⟨Z940,(R (R Z5061 u84 84) u100 100),Z940,Z940⟩,⟨(R u7 Z1995 7),Z5934,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6867 u52 52) u68 68) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z288,Z4526,(R (R Z7688 u24 24) u28 28),Z288⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨Z2339,(R Z6228 u52 52),Z2339,Z2339⟩,⟨Z3441,(R Z6986 u24 24),Z3441,Z3441⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R Z7796 u52 52),(R Z515 u12 12)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5431 u100 100),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2612 u122 122),(R Z6516 u24 24),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3666,(R Z7152 u99 99),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4892 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R Z5592 u100 100),Z1820,Z1820⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6759 u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3878,(R Z7318 u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4259 u90 90) u93 93),(R Z7548 u99 99),(R u65 Z34 65)⟩,⟨Z1032,(R Z5094 u84 84),Z1032,Z1032⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6008 u68 68),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6891 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4624,(R (R (R Z7715 u24 24) u99 99) u111 111),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R Z5299 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,Z6292,Z2423,Z2423⟩,⟨Z3503,(R Z7017 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z621,(R (R (R Z4813 u12 12) u76 76) u93 93),(R (R Z7825 u52 52) u99 99),Z621⟩,⟨Z1643,Z5456,Z1643,Z1643⟩,⟨(R Z2663 u99 99),(R Z6589 u111 111),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3739,(R Z7186 u52 52),Z3739,Z3739⟩⟩,⟨⟨Z794,(R Z4933 u117 117),Z794,Z794⟩,⟨Z1888,(R (R Z5673 u100 100) u107 107),Z1888,Z1888⟩,⟨(R u57 Z2946 57),(R Z6789 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3982 u12 12) u76 76),(R Z7357 u28 28),(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4319,(R Z7584 u24 24),(R u65 Z70 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5165 u84 84),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u106 Z2177 106),Z6068,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3333,Z6919,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4737 u12 12) u76 76) u93 93),(R (R Z7741 u28 28) u99 99),(R u71 Z363 71)⟩,⟨Z1392,(R (R Z5352 u90 90) u100 100),Z1392,Z1392⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6364 u28 28),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3570,(R Z7065 u111 111),Z3570,Z3570⟩⟩,⟨⟨Z659,(R (R (R Z4834 u12 12) u76 76) u117 117),Z659,Z659⟩,⟨(R u1 Z1672 1),(R (R Z5512 u93 93) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2744 u61 61),Z6676,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3787,(R (R Z7241 u24 24) u99 99),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z840 65),(R Z4979 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z5718 u107 107),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6816 u52 52) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R (R Z4015 u12 12) u76 76) u107 107),Z7419,(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4415 u93 93),(R Z7614 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,Z5211,Z1125,Z1125⟩,⟨(R (R Z2264 u12 12) u42 42),Z6148,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3382,(R Z6952 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R Z7759 u28 28),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),(R (R Z5393 u90 90) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u52 52),Z6448,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3617,Z7102,Z3617,Z3617⟩⟩,⟨⟨Z695,(R (R (R Z4868 u12 12) u76 76) u107 107),Z695,Z695⟩,⟨Z1744,(R (R Z5551 u93 93) u107 107),Z1744,Z1744⟩,⟨Z2825,(R Z6732 u68 68),Z2825,Z2825⟩,⟨Z3835,(R Z7270 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z887,Z5007,Z887,Z887⟩,⟨Z1962,(R (R Z5792 u107 107) u117 117),Z1962,Z1962⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6843 u28 28) u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨Z4064,(R Z7470 u99 99),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4200 u93 93),(R (R Z7524 u28 28) u99 99),(R u65 Z22 65)⟩,⟨Z958,(R Z5067 u84 84),Z958,Z958⟩,⟨(R u71 Z2013 71),(R Z5960 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3197 126),(R (R Z6876 u52 52) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z293,(R Z4590 u107 107),(R (R Z7693 u24 24) u28 28),Z293⟩,⟨(R u57 Z1248 57),(R Z5278 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2347 u111 111),Z6244,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3449,(R (R Z6990 u24 24) u52 52),Z3449,Z3449⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4792 u12 12) u76 76) u90 90),(R (R Z7801 u52 52) u99 99),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5436,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2634 u52 52),(R Z6532 u24 24),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3677,(R Z7160 u111 111),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z742 71),(R Z4904 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R Z5604 u117 117),Z1827,Z1827⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6764 u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3882,(R Z7329 u111 111),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4267 u90 90) u100 100),Z7557,(R u1 Z38 1)⟩,⟨Z1047,(R (R Z5108 u84 84) u93 93),Z1047,Z1047⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6021 u52 52) u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3306 126),Z6895,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4635 u117 117),(R (R Z7724 u24 24) u111 111),(R u71 Z327 71)⟩,⟨Z1372,(R (R Z5318 u90 90) u107 107),Z1372,Z1372⟩,⟨Z2461,(R Z6308 u24 24),Z2461,Z2461⟩,⟨Z3521,(R Z7024 u111 111),Z3521,Z3521⟩⟩,⟨⟨Z629,(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z7835 u52 52),Z629⟩,⟨Z1650,(R Z5474 u107 107),Z1650,Z1650⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6604 u99 99),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3758,(R Z7200 u52 52),Z3758,Z3758⟩⟩,⟨⟨(R Z805 u76 76),(R Z4945 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1897,(R (R Z5678 u100 100) u107 107),Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z3988 u12 12) u76 76) u90 90),(R Z7375 u52 52),(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4356 u117 117),(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5170 u84 84),Z1108,Z1108⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6084,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3351,Z6923,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4743 u12 12) u76 76),(R (R Z7745 u28 28) u111 111),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5357 u90 90) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2506 u110 110),Z6380,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3591,Z7074,Z3591,Z3591⟩⟩,⟨⟨Z670,(R (R (R Z4841 u12 12) u76 76) u100 100),Z670,Z670⟩,⟨(R u1 Z1678 1),(R Z5519 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2780 62),Z6688,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3805,(R Z7248 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z849 65),(R Z4991 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1935,Z5727,Z1935,Z1935⟩,⟨(R u57 Z3022 57),(R (R (R Z6829 u24 24) u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4019 u12 12) u76 76),(R (R Z7437 u24 24) u99 99),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4443,(R Z7625 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5223 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6176,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3388,(R Z6964 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z7763 u28 28) u111 111),(R u65 Z430 65)⟩,⟨(R u63 Z1557 63),(R Z5401 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2586 u52 52),Z6464,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3632,(R Z7122 u24 24),Z3632,Z3632⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1757,(R Z5559 u93 93),Z1757,Z1757⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6738 u28 28) u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3860,(R (R Z7276 u52 52) u99 99),Z3860,Z3860⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5022 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1971 u110 110),Z5817,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3104,(R (R Z6847 u28 28) u68 68),Z3104,Z3104⟩,⟨(R Z4088 u107 107),(R Z7481 u52 52),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R Z7502 u28 28),(R u1 Z7 1)⟩,⟨Z918,(R Z5032 u117 117),Z918,Z918⟩,⟨(R u7 Z1981 7),(R Z5828 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3115,(R Z6858 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z261,(R (R Z4478 u100 100) u107 107),(R Z7638 u24 24),Z261⟩,⟨(R u7 Z1149 7),(R Z5243 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,(R Z6196 u28 28),Z2310,Z2310⟩,⟨Z3417,(R Z6975 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z7777 u99 99),(R u106 Z473 106)⟩,⟨Z1565,(R (R Z5422 u93 93) u107 107),Z1565,Z1565⟩,⟨Z2599,(R Z6488 u52 52),Z2599,Z2599⟩,⟨Z3645,(R Z7129 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4881 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R Z5566 u93 93),Z1773,Z1773⟩,⟨Z2837,(R (R Z6746 u52 52) u68 68),Z2837,Z2837⟩,⟨Z3866,Z7294,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4224,(R (R Z7529 u28 28) u52 52),(R u65 Z27 65)⟩,⟨(R Z969 u87 87),(R (R Z5080 u84 84) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u56 Z2042 56),(R Z5980 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6884,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z298,(R Z4598 u107 107),(R Z7701 u24 24),Z298⟩,⟨(R (R Z1311 u28 28) u30 30),Z5286,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z6260,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3470,(R Z6996 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z605,(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z7812 u111 111),Z605⟩,⟨Z1633,(R (R Z5445 u100 100) u107 107),Z1633,Z1633⟩,⟨Z2646,(R Z6552 u28 28),Z2646,Z2646⟩,⟨Z3725,(R (R Z7170 u52 52) u111 111),Z3725,Z3725⟩⟩,⟨⟨Z773,(R Z4915 u84 84),Z773,Z773⟩,⟨(R Z1839 u52 52),(R Z5655 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2933 57),(R (R Z6777 u52 52) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7338,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4288 u90 90),Z7563,(R u1 Z43 1)⟩,⟨Z1076,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6040,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),(R (R Z7734 u28 28) u99 99),(R u7 Z335 7)⟩,⟨Z1378,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1378,Z1378⟩,⟨(R Z2478 u64 64),Z6328,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3530,Z7048,Z3530,Z3530⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4826 u12 12) u76 76) u100 100),(R (R Z7849 u52 52) u111 111),(R Z650 u93 93)⟩,⟨Z1655,(R Z5484 u117 117),Z1655,Z1655⟩,⟨Z2729,(R Z6636 u99 99),Z2729,Z2729⟩,⟨Z3775,(R Z7216 u24 24),Z3775,Z3775⟩⟩,⟨⟨(R Z810 u76 76),Z4960,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1920 u117 117),(R Z5687 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z6804 u52 52) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7390 u52 52),(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4387 u93 93) u107 107),(R (R Z7595 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z5195 u90 90),Z1115,Z1115⟩,⟨Z2209,Z6112,Z2209,Z2209⟩,⟨Z3359,(R Z6929 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4749 u12 12) u76 76),(R (R Z7750 u28 28) u99 99),(R u1 Z398 1)⟩,⟨Z1464,(R Z5367 u90 90),Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z6412 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,(R Z7084 u24 24),Z3609,Z3609⟩⟩,⟨⟨Z681,(R (R (R Z4847 u12 12) u76 76) u100 100),Z681,Z681⟩,⟨(R u65 Z1704 65),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2789 62),(R Z6715 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3826,(R (R Z7254 u28 28) u111 111),Z3826,Z3826⟩⟩,⟨⟨Z859,(R Z4997 u100 100),Z859,Z859⟩,⟨Z1948,(R Z5734 u117 117),Z1948,Z1948⟩,⟨(R u57 Z3033 57),(R (R Z6835 u24 24) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7448 u28 28),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4154 u84 84) u107 107),(R Z7513 u24 24),(R u1 Z15 1)⟩,⟨Z928,(R Z5047 u117 117),Z928,Z928⟩,⟨(R u7 Z1990 7),Z5886,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3119 u122 122),(R (R Z6864 u68 68) u99 99),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z270,(R (R Z4500 u100 100) u117 117),(R Z7647 u28 28),Z270⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5253 u100 100),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2319 u61 61),Z6212,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,(R Z6983 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z509,(R (R Z4778 u12 12) u76 76),(R Z7789 u52 52),Z509⟩,⟨(R u63 Z1571 63),(R Z5426 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2608 u122 122),(R Z6504 u24 24),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3656,(R Z7145 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4887 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,(R Z5587 u100 100),Z1790,Z1790⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6754 u28 28) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3875,Z7302,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4240 u117 117),Z7542,(R u65 Z31 65)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5089 u84 84),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2052,(R Z5996 u68 68),Z2052,Z2052⟩,⟨(R u63 Z3231 63),Z6888,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4608 u107 107) u117 117),(R (R Z7709 u24 24) u111 111),(R u7 Z317 7)⟩,⟨Z1355,Z5292,Z1355,Z1355⟩,⟨Z2406,Z6276,Z2406,Z2406⟩,⟨Z3489,Z7003,Z3489,Z3489⟩⟩,⟨⟨Z615,(R (R Z4806 u12 12) u76 76),(R Z7822 u99 99),Z615⟩,⟨Z1639,(R (R Z5450 u100 100) u117 117),Z1639,Z1639⟩,⟨(R Z2660 u99 99),(R Z6576 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3735,Z7179,Z3735,Z3735⟩⟩,⟨⟨(R Z783 u12 12),Z4929,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1873,(R (R Z5659 u100 100) u117 117),Z1873,Z1873⟩,⟨(R u57 Z2940 57),(R (R Z6786 u68 68) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7354 u28 28),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4300 u90 90) u117 117),(R (R Z7578 u24 24) u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5144 u84 84) u117 117),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u106 Z2164 106),Z6056,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3326,(R Z6910 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z7738 u28 28) u111 111),(R u7 Z341 7)⟩,⟨Z1389,(R Z5345 u90 90),Z1389,Z1389⟩,⟨Z2498,Z6352,Z2498,Z2498⟩,⟨Z3564,Z7060,Z3564,Z3564⟩⟩,⟨⟨Z654,(R (R Z4831 u12 12) u76 76),Z654,Z654⟩,⟨Z1659,(R Z5495 u117 117),Z1659,Z1659⟩,⟨(R Z2740 u61 61),Z6656,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3782,(R Z7228 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z823 1),(R Z4972 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R (R Z5698 u100 100) u117 117),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6811 u68 68) u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7409 u52 52),(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4402 u93 93),Z7608,(R Z163 u12 12)⟩,⟨Z1121,(R Z5201 u90 90),Z1121,Z1121⟩,⟨Z2248,Z6136,Z2248,Z2248⟩,⟨Z3376,Z6938,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z7754 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6428,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z7096 u24 24),Z3614,Z3614⟩⟩,⟨⟨Z689,(R (R Z4853 u12 12) u76 76),Z689,Z689⟩,⟨Z1724,(R Z5536 u93 93),Z1724,Z1724⟩,⟨(R u126 Z2816 126),(R Z6723 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3830,(R Z7262 u111 111),Z3830,Z3830⟩⟩,⟨⟨Z877,Z5004,Z877,Z877⟩,⟨Z1954,(R Z5789 u107 107),Z1954,Z1954⟩,⟨(R u121 Z3059 121),(R (R Z6840 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7461 u99 99),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4182 u84 84),(R (R Z7520 u24 24) u52 52),(R u65 Z19 65)⟩,⟨Z941,(R Z5062 u84 84),Z941,Z941⟩,⟨(R u7 Z1996 7),(R Z5942 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),(R (R Z6872 u52 52) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z290,Z4528,(R (R Z7689 u24 24) u28 28),Z290⟩,⟨(R u57 Z1239 57),Z5262,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6232,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3443,(R Z6987 u24 24),Z3443,Z3443⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z7798 u99 99),(R Z518 u12 12)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5432,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2613,(R (R Z6524 u24 24) u111 111),Z2613,Z2613⟩,⟨Z3670,(R Z7153 u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,(R Z5596 u100 100),Z1822,Z1822⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6760 u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3879,(R Z7322 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4260 u90 90) u93 93),(R (R Z7550 u52 52) u99 99),Z35⟩,⟨Z1038,(R Z5095 u84 84),Z1038,Z1038⟩,⟨(R Z2078 u100 100),(R Z6012 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6892,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4628,(R (R (R Z7716 u24 24) u52 52) u99 99),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z5308 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,Z6296,Z2454,Z2454⟩,⟨Z3505,(R Z7018 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z623,(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R (R Z7827 u99 99) u111 111),Z623⟩,⟨Z1644,Z5457,Z1644,Z1644⟩,⟨(R Z2664 u99 99),(R Z6592 u111 111),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3741,(R Z7191 u24 24),Z3741,Z3741⟩⟩,⟨⟨Z798,(R (R Z4940 u90 90) u100 100),Z798,Z798⟩,⟨Z1893,(R (R Z5674 u100 100) u107 107),Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R (R Z6790 u68 68) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3983 u12 12) u76 76),(R (R Z7359 u28 28) u111 111),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4336 u107 107),(R (R Z7586 u24 24) u52 52),(R u65 Z71 65)⟩,⟨Z1103,(R Z5166 u84 84),Z1103,Z1103⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6072,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3335,Z6920,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4738 u12 12) u76 76),(R Z7742 u28 28),(R u71 Z364 71)⟩,⟨Z1393,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1393,Z1393⟩,⟨(R (R Z2502 u110 110) u111 111),Z6368,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3572,(R Z7066 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z661,(R (R Z4836 u12 12) u76 76),Z661,Z661⟩,⟨(R u1 Z1674 1),(R Z5513 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2772,(R Z6677 u111 111),Z2772,Z2772⟩,⟨Z3789,(R Z7243 u24 24),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z843 65),(R Z4982 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1929,(R (R Z5721 u107 107) u117 117),Z1929,Z1929⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6818 u24 24) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7421 u52 52),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4427,(R (R Z7616 u52 52) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z5215,Z1126,Z1126⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6160 u111 111),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3384,Z6954,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R Z7760 u28 28) u111 111),(R u65 Z424 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5395 u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2582 u52 52),(R Z6452 u24 24),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3618,(R Z7104 u111 111),Z3618,Z3618⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u106 Z1746 106),(R (R Z5552 u93 93) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 Z2826 56),(R Z6733 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3854,(R Z7273 u99 99),Z3854,Z3854⟩⟩,⟨⟨Z897,(R Z5008 u117 117),Z897,Z897⟩,⟨Z1963,(R Z5794 u107 107),Z1963,Z1963⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6844 u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4067 u93 93),(R (R Z7472 u52 52) u99 99),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4203,(R Z7525 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5069 u84 84) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),(R Z5964 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),(R (R Z6878 u68 68) u111 111),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z294,(R Z4592 u107 107),(R (R (R Z7694 u24 24) u28 28) u111 111),Z294⟩,⟨(R u121 Z1276 121),(R Z5279 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2351 62),Z6245,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,(R Z6992 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z7806 u52 52),(R (R Z543 u76 76) u107 107)⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R Z6536 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,Z7163,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4905 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,(R Z5628 u117 117),Z1829,Z1829⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z6766 u68 68),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩,⟨Z3883,(R Z7333 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4272 u90 90),(R Z7558 u111 111),(R u1 Z39 1)⟩,⟨Z1049,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1049,Z1049⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z6024 u52 52) u68 68),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z329 71),(R Z4636 u117 117),(R (R Z7725 u24 24) u52 52),(R u71 Z329 71)⟩,⟨Z1373,(R Z5319 u90 90),Z1373,Z1373⟩,⟨Z2463,(R Z6312 u28 28),Z2463,Z2463⟩,⟨Z3522,Z7037,Z3522,Z3522⟩⟩,⟨⟨Z632,(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z7838 u52 52),Z632⟩,⟨Z1651,(R Z5476 u107 107),Z1651,Z1651⟩,⟨(R (R Z2716 u84 84) u100 100),Z6612,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3759,Z7203,Z3759,Z3759⟩⟩,⟨⟨(R Z806 u76 76),(R Z4946 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1899,(R Z5680 u100 100),Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R Z6798 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z3990 u12 12) u76 76),(R Z7377 u99 99),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4371 u93 93),(R Z7591 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,(R Z5172 u84 84),Z1110,Z1110⟩,⟨Z2194,(R Z6092 u111 111),Z2194,Z2194⟩,⟨Z3352,Z6924,Z3352,Z3352⟩⟩,⟨⟨Z387,(R (R Z4744 u12 12) u76 76),(R (R Z7746 u28 28) u52 52),Z387⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5358 u90 90) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2507,(R Z6392 u111 111),Z2507,Z2507⟩,⟨Z3593,(R Z7075 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1692 65),(R (R Z5521 u93 93) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2781 62),(R (R Z6704 u52 52) u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3806,(R Z7249 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4993 u100 100) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1936,(R Z5728 u117 117),Z1936,Z1936⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6831 u24 24) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7440 u24 24),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4455 u117 117),(R (R Z7630 u52 52) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5224 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,Z6180,Z2295,Z2295⟩,⟨Z3390,Z6967,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R (R Z7764 u28 28) u52 52),(R u65 Z431 65)⟩,⟨Z1558,(R (R Z5413 u90 90) u117 117),Z1558,Z1558⟩,⟨Z2589,(R Z6468 u99 99),Z2589,Z2589⟩,⟨Z3633,(R Z7123 u24 24),Z3633,Z3633⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1758 106),(R Z5560 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 Z2832 56),(R Z6740 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3861,Z7283,Z3861,Z3861⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5025 u107 107) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1974 u110 110),(R Z5819 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3105,(R (R Z6853 u68 68) u111 111),Z3105,Z3105⟩,⟨Z4092,(R Z7483 u111 111),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4128 u84 84) u90 90),Z7503,(R u1 Z12 1)⟩,⟨Z919,(R Z5038 u117 117),Z919,Z919⟩,⟨(R u7 Z1984 7),(R Z5833 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3116,(R Z6859 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z267,(R (R Z4479 u100 100) u107 107),(R (R Z7641 u24 24) u52 52),Z267⟩,⟨Z1222,(R Z5247 u100 100),Z1222,Z1222⟩,⟨Z2313,Z6200,Z2313,Z2313⟩,⟨Z3422,Z6976,Z3422,Z3422⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4775 u12 12) u76 76) u107 107),(R (R Z7779 u99 99) u111 111),(R u106 Z484 106)⟩,⟨(R u63 Z1566 63),(R Z5423 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2602,Z6492,Z2602,Z2602⟩,⟨Z3647,(R (R Z7130 u28 28) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4883 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R (R Z5568 u93 93) u117 117),Z1787,Z1787⟩,⟨Z2838,(R Z6748 u68 68),Z2838,Z2838⟩,⟨Z3868,(R Z7297 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4226,(R Z7530 u28 28),(R u65 Z28 65)⟩,⟨Z973,(R (R Z5081 u84 84) u90 90),Z973,Z973⟩,⟨(R u56 Z2044 56),(R Z5984 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 Z3228 63),Z6885,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4599 u107 107),(R (R Z7705 u24 24) u99 99),(R u7 Z304 7)⟩,⟨(R Z1312 u28 28),Z5287,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2368 62),Z6264,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,(R Z6997 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z606,(R (R Z4800 u12 12) u76 76),(R Z7813 u52 52),Z606⟩,⟨Z1634,(R Z5446 u100 100),Z1634,Z1634⟩,⟨Z2648,(R (R Z6560 u28 28) u111 111),Z2648,Z2648⟩,⟨Z3729,Z7174,Z3729,Z3729⟩⟩,⟨⟨Z774,(R (R Z4917 u84 84) u117 117),Z774,Z774⟩,⟨(R Z1842 u52 52),(R Z5656 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2935 57),(R (R Z6782 u24 24) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3915,(R (R Z7346 u24 24) u99 99),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4291 u90 90),(R (R Z7564 u52 52) u111 111),(R u1 Z44 1)⟩,⟨Z1082,(R Z5140 u84 84),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6044,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3322,Z6905,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z336 7),(R Z4679 u117 117),(R Z7735 u28 28),(R u7 Z336 7)⟩,⟨Z1381,(R (R Z5332 u90 90) u93 93),Z1381,Z1381⟩,⟨(R Z2479 u64 64),Z6332,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3531,(R Z7050 u111 111),Z3531,Z3531⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4827 u12 12) u76 76),(R Z7851 u52 52),(R Z651 u93 93)⟩,⟨Z1656,Z5488,Z1656,Z1656⟩,⟨Z2732,(R (R Z6644 u99 99) u111 111),Z2732,Z2732⟩,⟨Z3776,(R Z7217 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z811,(R Z4962 u117 117),Z811,Z811⟩,⟨(R Z1921 u117 117),(R Z5688 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z6807 u24 24) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7393 u52 52),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z157,(R Z4391 u93 93),(R Z7596 u28 28),Z157⟩,⟨Z1116,(R (R Z5196 u90 90) u100 100),Z1116,Z1116⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨Z3372,Z6931,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u1 Z401 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5368 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R Z7088 u99 99),Z3610,Z3610⟩⟩,⟨⟨Z683,(R (R (R Z4850 u12 12) u76 76) u107 107),Z683,Z683⟩,⟨Z1712,(R (R Z5530 u93 93) u100 100),Z1712,Z1712⟩,⟨(R u62 Z2790 62),(R Z6716 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3827,(R (R Z7255 u28 28) u52 52),Z3827,Z3827⟩⟩,⟨⟨Z864,(R (R Z4998 u100 100) u117 117),Z864,Z864⟩,⟨Z1950,Z5736,Z1950,Z1950⟩,⟨(R u57 Z3034 57),(R (R (R Z6836 u24 24) u68 68) u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4031 u12 12) u76 76),(R Z7449 u28 28),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4160 u84 84),(R Z7514 u24 24),(R u1 Z16 1)⟩,⟨Z935,(R Z5058 u84 84),Z935,Z935⟩,⟨(R u7 Z1992 7),Z5918,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u122 122),(R (R Z6865 u68 68) u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z271,(R Z4518 u107 107),(R (R Z7649 u28 28) u111 111),Z271⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5259 u107 107),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2320 u61 61),Z6216,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R Z6984 u24 24),Z3428,Z3428⟩⟩,⟨⟨Z512,(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7791 u111 111),Z512⟩,⟨Z1574,(R (R Z5427 u93 93) u117 117),Z1574,Z1574⟩,⟨(R Z2610 u122 122),(R (R Z6508 u24 24) u99 99),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3658,Z7147,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4889 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5589 u100 100) u107 107),Z1791,Z1791⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6756 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3876,(R Z7309 u24 24),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R Z7544 u52 52),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5090 u84 84) u100 100),Z1023,Z1023⟩,⟨Z2058,(R Z6000 u68 68),Z2058,Z2058⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6889,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4614 u107 107),(R (R Z7713 u24 24) u99 99),(R u71 Z318 71)⟩,⟨Z1358,Z5293,Z1358,Z1358⟩,⟨(R u63 Z2407 63),(R Z6284 u111 111),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3498,(R Z7009 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z618,(R (R Z4807 u12 12) u76 76),(R Z7823 u99 99),Z618⟩,⟨Z1640,(R Z5452 u100 100),Z1640,Z1640⟩,⟨Z2661,Z6580,Z2661,Z2661⟩,⟨Z3737,(R Z7181 u99 99),Z3737,Z3737⟩⟩,⟨⟨Z787,Z4930,Z787,Z787⟩,⟨Z1876,(R Z5661 u100 100),Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R Z6787 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z7355 u28 28) u99 99),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4307 u90 90),(R (R Z7581 u24 24) u99 99),(R u65 Z68 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5158 u84 84) u107 107),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u106 Z2166 106),(R Z6060 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3327,Z6911,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4734 u12 12) u76 76),(R (R Z7739 u28 28) u52 52),(R u7 Z343 7)⟩,⟨Z1390,(R Z5346 u90 90),Z1390,Z1390⟩,⟨Z2499,Z6356,Z2499,Z2499⟩,⟨Z3566,(R Z7061 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z656,(R (R Z4832 u12 12) u76 76),Z656,Z656⟩,⟨(R u1 Z1663 1),(R Z5504 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2741 u61 61),(R Z6664 u111 111),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3783,(R Z7231 u99 99),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z828 1),(R Z4973 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1925,(R (R Z5703 u100 100) u117 117),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6813 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7413 u28 28),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4407 u93 93) u117 117),(R Z7609 u111 111),Z164⟩,⟨Z1123,(R (R Z5204 u90 90) u117 117),Z1123,Z1123⟩,⟨Z2250,Z6140,Z2250,Z2250⟩,⟨Z3378,(R Z6939 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R Z7755 u28 28),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R Z5390 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z6432,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7097 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z690,(R (R (R Z4855 u12 12) u76 76) u117 117),Z690,Z690⟩,⟨(R Z1734 u42 42),(R Z5537 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2818 126),(R (R Z6729 u52 52) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3832,(R Z7265 u99 99),Z3832,Z3832⟩⟩,⟨⟨Z879,Z5005,Z879,Z879⟩,⟨Z1956,(R Z5790 u107 107),Z1956,Z1956⟩,⟨Z3071,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3071,Z3071⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7466 u52 52),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4191 u90 90),(R Z7522 u28 28),(R u65 Z20 65)⟩,⟨Z942,(R Z5065 u84 84),Z942,Z942⟩,⟨(R u7 Z1997 7),Z5950,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6874 u68 68),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z291,(R Z4539 u117 117),(R (R (R Z7690 u24 24) u28 28) u99 99),Z291⟩,⟨(R u57 Z1242 57),Z5263,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6236,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3445,(R Z6988 u24 24),Z3445,Z3445⟩⟩,⟨⟨Z519,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R Z7799 u99 99),Z519⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5434 u107 107),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2629,(R (R Z6525 u24 24) u52 52),Z2629,Z2629⟩,⟨Z3671,(R (R Z7155 u99 99) u111 111),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4896 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,(R Z5599 u107 107),Z1823,Z1823⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6761 u68 68) u111 111),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3880,(R Z7325 u99 99),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4263 u90 90),Z7553,(R u1 Z36 1)⟩,⟨Z1044,(R (R Z5102 u84 84) u93 93),Z1044,Z1044⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6016 u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3302 126),Z6893,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4632,(R (R Z7720 u24 24) u111 111),(R u71 Z324 71)⟩,⟨Z1368,(R (R Z5315 u90 90) u100 100),Z1368,Z1368⟩,⟨Z2456,Z6300,Z2456,Z2456⟩,⟨Z3512,(R (R Z7019 u99 99) u111 111),Z3512,Z3512⟩⟩,⟨⟨Z625,(R (R (R Z4815 u12 12) u76 76) u93 93),(R (R Z7828 u52 52) u99 99),Z625⟩,⟨Z1646,Z5458,Z1646,Z1646⟩,⟨(R Z2665 u99 99),(R Z6596 u52 52),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3752,(R Z7192 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z799,(R Z4941 u90 90),Z799,Z799⟩,⟨Z1894,(R (R Z5675 u100 100) u107 107),Z1894,Z1894⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6791 u52 52) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z3984 u12 12) u76 76),(R Z7367 u111 111),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4340,(R Z7588 u28 28),(R Z87 u68 68)⟩,⟨Z1105,(R Z5167 u84 84),Z1105,Z1105⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6076 u99 99),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3337,(R Z6921 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z7743 u28 28),(R u71 Z368 71)⟩,⟨Z1427,(R (R Z5355 u90 90) u100 100),Z1427,Z1427⟩,⟨(R (R Z2503 u110 110) u111 111),Z6372,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3575,Z7069,Z3575,Z3575⟩⟩,⟨⟨Z663,(R (R (R Z4838 u12 12) u76 76) u100 100),Z663,Z663⟩,⟨(R u1 Z1675 1),(R Z5516 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6680 u111 111),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3801,(R Z7244 u24 24),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z845 65),Z4986,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z5725,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z6821 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4017 u12 12) u76 76),(R (R Z7434 u24 24) u28 28),(R (R Z4017 u12 12) u76 76),(R (R Z4017 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4435 u107 107),Z7623,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨(R (R Z2266 u12 12) u42 42),Z6168,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3385,(R Z6957 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R Z7761 u28 28) u52 52),(R u65 Z427 65)⟩,⟨Z1553,(R Z5397 u90 90),Z1553,Z1553⟩,⟨(R Z2584 u52 52),(R Z6456 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3619,(R Z7105 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1755 106),(R (R Z5553 u93 93) u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6735 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3858,(R Z7274 u99 99),Z3858,Z3858⟩⟩,⟨⟨Z909,Z5010,Z909,Z909⟩,⟨Z1966,(R Z5796 u107 107),Z1966,Z1966⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z6845 u28 28) u68 68) u111 111),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨Z4071,Z7479,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4204,(R Z7526 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5075 u84 84) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z2024 u99 99) u111 111),(R Z5968 u68 68),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R u126 Z3201 126),(R (R Z6879 u52 52) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z295,(R Z4594 u107 107),(R (R (R Z7695 u24 24) u28 28) u52 52),Z295⟩,⟨(R u121 Z1277 121),(R Z5280 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2356 62),Z6248,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3455,(R Z6993 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4794 u12 12) u76 76) u90 90),Z7808,(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5439 u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2640,(R (R Z6544 u28 28) u99 99),Z2640,Z2640⟩,⟨Z3691,(R Z7164 u111 111),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z748 71),(R Z4906 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z5630,Z1831,Z1831⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R Z6769 u28 28) u68 68),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩,⟨Z3884,Z7335,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4278 u90 90) u107 107),(R Z7559 u52 52),(R u1 Z40 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5120 u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2083,(R Z6028 u68 68),Z2083,Z2083⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),Z4643,(R (R Z7727 u24 24) u111 111),(R u71 Z331 71)⟩,⟨Z1374,(R Z5320 u90 90),Z1374,Z1374⟩,⟨Z2469,Z6316,Z2469,Z2469⟩,⟨Z3524,(R Z7042 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4820 u12 12) u76 76) u93 93),(R Z7843 u111 111),(R Z646 u93 93)⟩,⟨Z1652,(R (R Z5477 u107 107) u117 117),Z1652,Z1652⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6620 u111 111),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3760,(R Z7204 u24 24),Z3760,Z3760⟩⟩,⟨⟨(R Z807 u76 76),Z4953,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1902,(R Z5681 u100 100),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R (R Z6799 u68 68) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z3992 u12 12) u76 76),(R Z7378 u99 99),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4375 u93 93) u100 100),(R Z7592 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R Z5173 u84 84),Z1112,Z1112⟩,⟨Z2196,Z6100,Z2196,Z2196⟩,⟨Z3353,(R Z6925 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4745 u12 12) u76 76),(R Z7747 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5361 u90 90) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6400,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z7077,Z3594,Z3594⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1694 65),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6705 u111 111),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3808,(R (R Z7250 u28 28) u99 99),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z853 65),(R Z4994 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R (R Z6832 u24 24) u68 68) u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7444 u28 28),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4456 u117 117),(R Z7632 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5227 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2299,Z6184,Z2299,Z2299⟩,⟨Z3412,(R Z6969 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z436,(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z7767 u28 28) u111 111),Z436⟩,⟨(R u63 Z1560 63),(R Z5418 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2590,Z6472,Z2590,Z2590⟩,⟨Z3641,(R Z7124 u24 24),Z3641,Z3641⟩⟩,⟨⟨Z705,(R (R Z4876 u12 12) u76 76),Z705,Z705⟩,⟨(R Z1761 u100 100),(R Z5561 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6741 u68 68) u99 99),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3862,(R Z7284 u111 111),Z3862,Z3862⟩⟩,⟨⟨(R Z915 u90 90),Z5029,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1975 u110 110),Z5821,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3106,(R (R Z6854 u52 52) u68 68),Z3106,Z3106⟩,⟨Z4094,(R (R Z7486 u52 52) u111 111),Z4094,Z4094⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35646 ok35646)
