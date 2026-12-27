import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32082 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7084387479601361141788) (lf 747685501892608032) (lf 90117)) (node (lf 15369412773) (lf 15435874358) (lf 15369412773) (lf 15369412773)) (node (lf 13758980237) (lf 1103464381204840456) (lf 13758980237) (lf 13758980237)) (node (lf 3350935) (lf 891787497707880456) (lf 3350935) (lf 3350935))) (node (node (lf 1155211) (lf 837764093523214380) (lf 855780690384781354) (lf 1155211)) (node (lf 11879702695) (lf 981886981804605498) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905947) (lf 134700107366420) (lf 52232909905947) (lf 52232909905947)) (node (lf 3342703) (lf 8191264170624869285896) (lf 3342703) (lf 3342703))) (node (node (lf 14161191059) (lf 98960878780468) (lf 891820485338775620) (lf 14161191059)) (node (lf 136902151184565) (lf 15301640264) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108016365720846534) (lf 1130534359360454692) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 864793392365174842) (lf 792710507210866700) (lf 864793392365174842) (lf 864793392365174842))) (node (node (lf 87971467526284) (lf 9150566944242804670516) (lf 87971467526284) (lf 87971467526284)) (node (lf 1613893) (lf 131956428636256) (lf 1613893) (lf 1613893)) (node (lf 974899) (lf 1103500669115629636) (lf 974899) (lf 974899)) (node (lf 15435874315) (lf 999880488116797460) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1597573) (lf 1116978477548503068) (lf 855771897110446112) (lf 1597573)) (node (lf 11208532105) (lf 125351439925302) (lf 11208532105) (lf 11208532105)) (node (lf 16174915729) (lf 1130511267736879112) (lf 16174915729) (lf 16174915729)) (node (lf 3277079) (lf 7453223270889304653832) (lf 3277079) (lf 3277079))) (node (node (lf 7526974222789667537028) (lf 1008900880974020652) (lf 104460584468522) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 1116994970625966138) (lf 11879702701) (lf 11879702701)) (node (lf 123160269373598) (lf 1130522263792844822) (lf 123160269373598) (lf 123160269373598)) (node (lf 1035913685531148316) (lf 7231790286609372577804) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 117110136348821) (lf 8486340042399976734772) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956091) (lf 126452293746760) (lf 69823350956091) (lf 69823350956091)) (node (lf 13282196226605860044900) (lf 138000520839210) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 102263642112058) (lf 675621314945531924) (lf 102263642112058) (lf 102263642112058))) (node (node (lf 14966579351) (lf 9150666023434607001652) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276495052932) (lf 16107159664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859795) (lf 1130525566756962392) (lf 1859795) (lf 1859795)) (node (lf 1117012563684425818) (lf 6493992586751244533782) (lf 1117012563684425818) (lf 1117012563684425818)))) (node (node (node (lf 1409392645) (lf 9150566931048665137180) (lf 972867685371428900) (lf 1409392645)) (node (lf 58827831877675) (lf 8043645209526441345082) (lf 58827831877675) (lf 58827831877675)) (node (lf 48384216547396) (lf 1130493675819008012) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326247) (lf 999873890375516168) (lf 3326247) (lf 3326247))) (node (node (lf 1433739) (lf 125355869110316) (lf 909834889216999492) (lf 1433739)) (node (lf 3959873587) (lf 125357211287616) (lf 3959873587) (lf 3959873587)) (node (lf 7181492323) (lf 138003608223770) (lf 7181492323) (lf 7181492323)) (node (lf 1080958477897957420) (lf 792710503452590092) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 2214780949) (lf 1026919677798449204) (lf 2214780949) (lf 2214780949)) (node (lf 1581121) (lf 1117004865827848268) (lf 1581121) (lf 1581121)) (node (lf 1080994217999302828) (lf 1130511270421233712) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 116557561364552) (lf 7305631310497920057364) (lf 116557561364552) (lf 116557561364552))) (node (node (lf 123708011454621) (lf 12885426230) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 1117012562409242714) (lf 40136939708425) (lf 40136939708425)) (node (lf 16645021926) (lf 7969624018563054534664) (lf 16645021926) (lf 16645021926)) (node (lf 131950724382826) (lf 8191210135125922136086) (lf 131950724382826) (lf 131950724382826)))) (node (node (node (lf 73735) (lf 810742498040643628) (lf 1071947978161602598) (lf 73735)) (node (lf 96768634421388) (lf 918836585679126586) (lf 96768634421388) (lf 96768634421388)) (node (lf 66526426865737) (lf 137998641610772) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211591) (lf 7305766411889671651336) (lf 3211591) (lf 3211591))) (node (node (lf 10805715081) (lf 8486529189186280128556) (lf 7305793463174249873470) (lf 10805715081)) (node (lf 99517816152213) (lf 1035933474525855808) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003074083391570215076) (lf 134700912672800) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1080962875944468532) (lf 7305649320498383061004) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 85232590831888008332066826) (lf 8486457135990288580660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1035944470984310868) (lf 1597507) (lf 1597507)) (node (lf 131957436235950) (lf 138003608961118) (lf 131957436235950) (lf 131957436235950)) (node (lf 112159515033676) (lf 909828289731313684) (lf 112159515033676) (lf 112159515033676))) (node (node (lf 15235063971) (lf 8456306742) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 125352782151780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826975227999) (lf 6051207670890045292552) (lf 69826975227999) (lf 69826975227999)) (node (lf 7822230220953321111580) (lf 792723697592205338) (lf 7822230220953321111580) (lf 7822230220953321111580))))) (node (node (node (node (lf 286727) (lf 837755299711893532) (lf 7969786161343779700768) (lf 286727)) (node (lf 8412526040113556504708) (lf 1032246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931085) (lf 1130491476527284232) (lf 13758931085) (lf 13758931085)) (node (lf 3293449) (lf 74773770223624) (lf 3293449) (lf 3293449))) (node (node (lf 42333143965709) (lf 9150422824656682041388) (lf 96764002959402) (lf 42333143965709)) (node (lf 16040452263) (lf 8855464078357723643962) (lf 16040452263) (lf 16040452263)) (node (lf 50033282596890) (lf 1130491477466808342) (lf 50033282596890) (lf 50033282596890)) (node (lf 136348770959367) (lf 8781623031379431981064) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 1220629) (lf 981883680853508148) (lf 972886378143219782) (lf 1220629)) (node (lf 1531963) (lf 16643981384) (lf 1531963) (lf 1531963)) (node (lf 1108016365720617126) (lf 138001058676774) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 981886982408585274) (lf 1071957875780075532) (lf 981886982408585274) (lf 981886982408585274))) (node (node (lf 4228128799) (lf 1008905279691817012) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 15301689444) (lf 55531042086981) (lf 55531042086981)) (node (lf 64877763379250) (lf 1103512763743715396) (lf 64877763379250) (lf 64877763379250)) (node (lf 16107266160) (lf 972859988789903382) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 1204363) (lf 9150503880653881835548) (lf 7969885240535582031904) (lf 1204363)) (node (lf 12416589989) (lf 126450951569462) (lf 12416589989) (lf 12416589989)) (node (lf 16107798672) (lf 1130514566271811592) (lf 16107798672) (lf 16107798672)) (node (lf 3277083) (lf 747672307753074696) (lf 3277083) (lf 3277083))) (node (node (lf 139271) (lf 1116987273641525292) (lf 909828291610361904) (lf 139271)) (node (lf 12953460909) (lf 1008911876090298432) (lf 12953460909) (lf 12953460909)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 837764092583575559) (lf 8191020978444014092300) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 954862087519248530) (lf 837768495193604148) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 96111964126363120197550110) (lf 1117024657037197384) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030076604459) (lf 138001863180330) (lf 61030076604459) (lf 61030076604459)) (node (lf 12886040640) (lf 792714901499101204) (lf 12886040640) (lf 12886040640))) (node (node (lf 4362346527) (lf 102259413696566) (lf 4362346527) (lf 4362346527)) (node (lf 56630151028807) (lf 1008926170412744794) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040053) (lf 134706147213416) (lf 2040053) (lf 2040053)) (node (lf 123154631311456) (lf 909809593067323414) (lf 123154631311456) (lf 123154631311456)))) (node (node (node (lf 4630814725) (lf 8486529180390187106332) (lf 7010555471708161441828) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 864793390150582330) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 134702523580428) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260715) (lf 7453277314084833198088) (lf 3260715) (lf 3260715))) (node (node (lf 783713206245867654) (lf 136350985551916) (lf 1071964475802632260) (lf 783713206245867654)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (node (lf 15504007363) (lf 1130493677161185312) (lf 15504007363) (lf 15504007363)) (node (lf 837768496066019380) (lf 909804095509053452) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 5972959255) (lf 1116991671688036404) (lf 5972959255) (lf 5972959255)) (node (lf 4362584096) (lf 125358553464916) (lf 4362584096) (lf 4362584096)) (node (lf 62129856929871) (lf 1103500667773452336) (lf 62129856929871) (lf 62129856929871)) (node (lf 123154631229512) (lf 738671705568083988) (lf 123154631229512) (lf 123154631229512))) (node (node (lf 1008911880453079196) (lf 1035933474257109046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57730333745221) (lf 1117012562812010586) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121139288) (lf 666607513386516488) (lf 8121139288) (lf 8121139288)) (node (lf 1117024658312331376) (lf 882787997316579350) (lf 1117024658312331376) (lf 1117024658312331376)))) (node (node (node (lf 1122439) (lf 864785690750533676) (lf 101166210678822) (lf 1122439)) (node (lf 1062946280693858444) (lf 8412670162993851039802) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510288969) (lf 134700106858516) (lf 6510288969) (lf 6510288969)) (node (lf 3342663) (lf 855758702970912776) (lf 3342663) (lf 3342663))) (node (node (lf 1319057) (lf 1035922479409578028) (lf 8191246185913173721150) (lf 1319057)) (node (lf 1098977826827436180) (lf 1080969471202246720) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 61029942616135) (lf 137999715483684) (lf 61029942616135) (lf 61029942616135)) (node (lf 105562444922934) (lf 792710503452721164) (lf 105562444922934) (lf 105562444922934))) (node (node (lf 18143888236565) (lf 954862085505450036) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570650179) (lf 9150666041026793046100) (lf 5570650179) (lf 5570650179)) (node (lf 1974385) (lf 138004682702958) (lf 1974385) (lf 1974385)) (node (lf 112158642372619) (lf 7305766418486741418004) (lf 112158642372619) (lf 112158642372619))) (node (node (lf 1351717) (lf 1117004865827602486) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 1080990361923174502) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826908110942) (lf 7010438362724686807048) (lf 69826908110942) (lf 69826908110942)) (node (lf 8486313007608072929308) (lf 96760244813850) (lf 8486313007608072929308) (lf 8486313007608072929308))))) (node (node (node (node (lf 286739) (lf 7822284264148849655836) (lf 891813892027105312) (lf 286739)) (node (lf 10847144907794593103878) (lf 119853881704502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 1130494775062216712) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 7231844327605877866504) (lf 3293453) (lf 3293453))) (node (node (lf 81000833945388945089052676) (lf 105564659515436) (lf 108863999754282) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 8855473085556978401338) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126021967331868874) (lf 1130500273559961622) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 837755301926486044) (lf 666609712409772044) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 3556941829) (lf 98963160481844) (lf 999917871512141912) (lf 3556941829)) (node (lf 34088820293674) (lf 1035953265466703944) (lf 34088820293674) (lf 34088820293674)) (node (lf 57731273498697) (lf 1103490771497566246) (lf 57731273498697) (lf 57731273498697)) (node (lf 1035930177937129530) (lf 7969885229540465754124) (lf 1035930177937129530) (lf 1035930177937129530))) (node (node (lf 6375596059) (lf 1026919678201331764) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 15435907174) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007219) (lf 1130525565549002822) (lf 2007219) (lf 2007219)) (node (lf 1138814) (lf 7010483406417541988374) (lf 1138814) (lf 1138814)))) (node (node (node (lf 1597587) (lf 954848890023739420) (lf 972865487422292000) (lf 1597587)) (node (lf 828759099600830600) (lf 136347495776310) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698586323) (lf 134699302060040) (lf 14698586323) (lf 14698586323)) (node (lf 3244321) (lf 7305658325498614562824) (lf 3244321) (lf 3244321))) (node (node (lf 647199) (lf 9150503889449974857772) (lf 7453340386469849055280) (lf 647199)) (node (lf 12953460881) (lf 8043699256020504772672) (lf 12953460881) (lf 12953460881)) (node (lf 15101321433) (lf 16844668954) (lf 15101321433) (lf 15101321433)) (node (lf 954857688331354156) (lf 6051207673089068548108) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 1237015) (lf 8412580087702768582708) (lf 1237015) (lf 1237015)) (node (lf 106115691405487) (lf 119860458373196) (lf 106115691405487) (lf 106115691405487)) (node (lf 60480320782378) (lf 138003205521450) (lf 60480320782378) (lf 60480320782378)) (node (lf 105562445267008) (lf 909808493555564564) (lf 105562445267008) (lf 105562445267008))) (node (node (lf 4362346513) (lf 1008908577555300406) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106405347334) (lf 8486529214475047567450) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2023543) (lf 630578716367486984) (lf 2023543) (lf 2023543)) (node (lf 1117018060974129252) (lf 891813891356016662) (lf 1117018060974129252) (lf 1117018060974129252)))) (node (node (node (lf 13221568645) (lf 1116978477548781596) (lf 972878685588357156) (lf 13221568645)) (node (lf 26941055131685) (lf 954865381221662778) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098997070630109380) (lf 1130512367516958732) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244337) (lf 882806691161735176) (lf 3244337) (lf 3244337))) (node (node (lf 3288473613) (lf 8486484153190006341676) (lf 108864000032838) (lf 3288473613)) (node (lf 1482805) (lf 981890280339488832) (lf 1482805) (lf 1482805)) (node (lf 57181383442500) (lf 138001058627616) (lf 57181383442500) (lf 57181383442500)) (node (lf 918833289358835764) (lf 7010483400919983849484) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 5972860937) (lf 8412634130898297126964) (lf 5972860937) (lf 5972860937)) (node (lf 106115691389089) (lf 136353669906516) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826438324327) (lf 138001461477438) (lf 69826438324327) (lf 69826438324327)) (node (lf 954875280248963148) (lf 792714901499232276) (lf 954875280248963148) (lf 954875280248963148))) (node (node (lf 2617548835) (lf 112155286896694) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 123153758896224) (lf 1663051) (lf 1663051)) (node (lf 136905708437688) (lf 7231790284410349322248) (lf 136905708437688) (lf 136905708437688)) (node (lf 774704902646890524) (lf 87963749056538) (lf 774704902646890524) (lf 774704902646890524)))) (node (node (node (lf 1122313) (lf 11543167020) (lf 7969849215037097885734) (lf 1122313)) (node (lf 4228259887) (lf 123157785346106) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007636) (lf 138001058529300) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342667) (lf 7969876220142187741192) (lf 3342667) (lf 3342667))) (node (node (lf 1812111379) (lf 1080958476085968940) (lf 909831585313407038) (lf 1812111379)) (node (lf 30239992635415) (lf 1080969472141819968) (lf 30239992635415) (lf 30239992635415)) (node (lf 56631493189671) (lf 1103489671851704356) (lf 56631493189671) (lf 56631493189671)) (node (lf 123154631229494) (lf 909804095509184524) (lf 123154631229494) (lf 123154631229494))) (node (node (lf 17594132414484) (lf 126455917625396) (lf 17594132414484) (lf 17594132414484)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 7584202800) (lf 1130522266477199422) (lf 7584202800) (lf 7584202800)) (node (lf 1080980468130512980) (lf 8781505944386189901844) (lf 1080980468130512980) (lf 1080980468130512980))) (node (node (lf 12148056227) (lf 1026937269984591926) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 1117019159881777254) (lf 1679437) (lf 1679437)) (node (lf 3187075) (lf 7969669054559328321544) (lf 3187075) (lf 3187075)) (node (lf 837755296490635292) (lf 108863999754266) (lf 837755296490635292) (lf 837755296490635292))))) (node (node (node (node (lf 1106053) (lf 9150449837458353291292) (lf 101165808025632) (lf 1106053)) (node (lf 15503581351) (lf 123152416636982) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 134702523547656) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 738665108498317320) (lf 3260687) (lf 3260687))) (node (node (lf 95118293082253) (lf 864785693569187884) (lf 882809985133166634) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 1116994970223198266) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12913153249393756454942) (lf 1103489670912180246) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 954848892238331932) (lf 666609713483513868) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 117108525670547) (lf 7084387492795500675124) (lf 117108525670547) (lf 117108525670547)) (node (lf 16778772667) (lf 125352782102600) (lf 16778772667) (lf 16778772667)) (node (lf 66528037642341) (lf 134701315325990) (lf 66528037642341) (lf 66528037642341)) (node (lf 102261695397899) (lf 675621310784782356) (lf 102261695397899) (lf 102261695397899))) (node (node (lf 10805829783) (lf 9150620987438333214772) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 16107044970) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023603) (lf 1130534361642156102) (lf 2023603) (lf 2023603)) (node (lf 1035947770391609434) (lf 7969714098252183502870) (lf 1035947770391609434) (lf 1035947770391609434)))) (node (node (node (lf 872488965) (lf 119857237147676) (lf 101166075953188) (lf 872488965)) (node (lf 101166882275464) (lf 864793387868880954) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698569875) (lf 1130484879725854732) (lf 14698569875) (lf 14698569875)) (node (lf 3211559) (lf 792708304429465608) (lf 3211559) (lf 3211559))) (node (node (lf 1187975) (lf 954857686116761644) (lf 909831590682116158) (lf 1187975)) (node (lf 8855301943827497320592) (lf 9150539929242110165056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709958062240) (lf 134703328296986) (lf 123709958062240) (lf 123709958062240)) (node (lf 1008900883859898412) (lf 720652908340920332) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 86871553228934) (lf 918833285130944564) (lf 86871553228934) (lf 86871553228934)) (node (lf 105565935583390) (lf 13691240524) (lf 105565935583390) (lf 105565935583390)) (node (lf 16175177901) (lf 138004682096682) (lf 16175177901) (lf 16175177901)) (node (lf 105562445430848) (lf 720657307058569236) (lf 105562445430848) (lf 105562445430848))) (node (node (lf 123705863954589) (lf 1116994970222805046) (lf 123705863954589) (lf 123705863954589)) (node (lf 15436669062) (lf 1035947768177016922) (lf 15436669062) (lf 15436669062)) (node (lf 8523800679) (lf 6493884492663606050824) (lf 8523800679) (lf 8523800679)) (node (lf 1080990363735162982) (lf 101165136936982) (lf 1080990363735162982) (lf 1080990363735162982)))) (node (node (node (lf 11074183301) (lf 7822230229749414133804) (lf 855774096133701668) (lf 11074183301)) (node (lf 24741830492172) (lf 102261695512634) (lf 24741830492172) (lf 24741830492172)) (node (lf 1777753) (lf 134699570495500) (lf 1777753) (lf 1777753)) (node (lf 3277119) (lf 999900281473581064) (lf 3277119) (lf 3277119))) (node (node (lf 9731940489) (lf 981879285223211052) (lf 999917876880851032) (lf 9731940489)) (node (lf 29140413874196) (lf 1026926275271098432) (lf 29140413874196) (lf 29140413874196)) (node (lf 130307497435301) (lf 1130512368859136032) (lf 130307497435301) (lf 130307497435301)) (node (lf 1008905281906409524) (lf 720652913172807692) (lf 1008905281906409524) (lf 1008905281906409524))) (node (node (lf 50029725442067) (lf 116560312827956) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624272032) (lf 9150593983432754987092) (lf 106115624272032) (lf 106115624272032)) (node (lf 110621361578709332299202606) (lf 134703731900490) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1026932874287022156) (lf 7010555462912068419604) (lf 1026932874287022156) (lf 1026932874287022156))) (node (node (lf 3422904355) (lf 126450682888246) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 9150621013826612281444) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056379) (lf 8191020976244990836744) (lf 2056379) (lf 2056379)) (node (lf 8855211860285916020764) (lf 909815090625380378) (lf 8855211860285916020764) (lf 8855211860285916020764)))) (node (node (node (lf 106507) (lf 94565113970732) (lf 7453376409769309945894) (lf 106507)) (node (lf 7449468971) (lf 12483280954) (lf 7449468971) (lf 7449468971)) (node (lf 16644833497) (lf 1130512368053829652) (lf 16644833497) (lf 16644833497)) (node (lf 3228009) (lf 7969885227341442498568) (lf 3228009) (lf 3228009))) (node (node (lf 3422773267) (lf 1080958477025542188) (lf 8781650082664010203198) (lf 3422773267)) (node (lf 531458844581576742) (lf 1035944469373550664) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 135805726941383) (lf 1103500666968145956) (lf 135805726941383) (lf 135805726941383)) (node (lf 136347495350279) (lf 828759097855049740) (lf 136347495350279) (lf 136347495350279))) (node (node (lf 87971467526284) (lf 12080627764) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235342531) (lf 14630764634) (lf 15235342531) (lf 15235342531)) (node (lf 16175177905) (lf 1103490773510832196) (lf 16175177905) (lf 16175177905)) (node (lf 15033524320) (lf 8191246162823429537812) (lf 15033524320) (lf 15033524320))) (node (node (lf 12148121765) (lf 116556688949302) (lf 12148121765) (lf 12148121765)) (node (lf 42336164282380) (lf 1103458883646619656) (lf 42336164282380) (lf 42336164282380)) (node (lf 3252619) (lf 74769609474056) (lf 3252619) (lf 3252619)) (node (lf 10469425180) (lf 972886377069330458) (lf 10469425180) (lf 10469425180)))))) (node (node (node (node (node (lf 155653) (lf 837755297430192156) (lf 828753601639006240) (lf 155653)) (node (lf 15369281669) (lf 868406) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 1130485978969063432) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178761) (lf 909801896485797896) (lf 3178761) (lf 3178761))) (node (node (lf 1663115) (lf 102266124582956) (lf 891809487940616234) (lf 1663115)) (node (lf 12819243183) (lf 9150593969139103825978) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 137998642249748) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 909801898499457032) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 918833285130797108) (lf 972885278631592004) (lf 12013723795)) (node (lf 16711622837) (lf 15435874376) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720846502) (lf 137999849701414) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 102263910105146) (lf 891813890684928012) (lf 102263910105146) (lf 102263910105146))) (node (node (lf 1302559) (lf 981883683269722164) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 136354475212896) (lf 46734412161093) (lf 46734412161093)) (node (lf 811091) (lf 1130525565414785092) (lf 811091) (lf 811091)) (node (lf 15436177510) (lf 720658405899059222) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1138823) (lf 85770363273244) (lf 7305793446681575456800) (lf 1138823)) (node (lf 12416589991) (lf 1080989262411497526) (lf 12416589991) (lf 12416589991)) (node (lf 16175079569) (lf 1103490769484300296) (lf 16175079569) (lf 16175079569)) (node (lf 3293463) (lf 7969732104954111623176) (lf 3293463) (lf 3293463))) (node (node (lf 7527046280383705464964) (lf 1035922479140896812) (lf 1071961172301299754) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 954868679756546112) (lf 132503030849709) (lf 132503030849709)) (node (lf 123160269373598) (lf 1130525562327777302) (lf 123160269373598) (lf 123160269373598)) (node (lf 85771235967004) (lf 7305577262904345001996) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 117110136283269) (lf 837768493851426868) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956087) (lf 131948912394312) (lf 69823350956087) (lf 69823350956087)) (node (lf 13282160193960349040712) (lf 16845832234) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 102263910547514) (lf 720657306387431444) (lf 102263910547514) (lf 102263910547514))) (node (node (lf 14966841503) (lf 1080962875072053300) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 16644030584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859763) (lf 134704670769240) (lf 1859763) (lf 1859763)) (node (lf 119856096591962) (lf 7969732112650693017622) (lf 119856096591962) (lf 119856096591962)))) (node (node (node (lf 2483134469) (lf 8412724189696705167388) (lf 90166933143588) (lf 2483134469)) (node (lf 58827831894059) (lf 8265006138411358617658) (lf 58827831894059) (lf 58827831894059)) (node (lf 48384216547348) (lf 1130494775330652172) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162411) (lf 74773770354696) (lf 3162411) (lf 3162411))) (node (node (lf 1302663) (lf 126455380754476) (lf 972885284000301124) (lf 1302663)) (node (lf 3959840787) (lf 126456722931776) (lf 3959840787) (lf 3959840787)) (node (lf 15504023779) (lf 16442523674) (lf 15504023779) (lf 15504023779)) (node (lf 1116987274648551468) (lf 101164465209356) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 1543675913) (lf 1035926877187407924) (lf 1543675913) (lf 1543675913)) (node (lf 35738356162593) (lf 9150666036628746534988) (lf 35738356162593) (lf 35738356162593)) (node (lf 1957999) (lf 1103490772168654896) (lf 1957999) (lf 1957999)) (node (lf 1105992) (lf 7453205263087864905748) (lf 1105992) (lf 1105992))) (node (node (lf 123708011454609) (lf 981890277923356726) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745223) (lf 119855224012890) (lf 57730333745223) (lf 57730333745223)) (node (lf 2039929) (lf 8190984947447971807240) (lf 2039929) (lf 2039929)) (node (lf 136348770959466) (lf 855766399552307222) (lf 136348770959466) (lf 136348770959466)))) (node (node (node (lf 188423) (lf 8855247897879028072492) (lf 855785095410728998) (lf 188423)) (node (lf 129754184655012) (lf 9150503897146556252218) (lf 129754184655012) (lf 129754184655012)) (node (lf 5973385289) (lf 1130491477332590612) (lf 5973385289) (lf 5973385289)) (node (lf 3227975) (lf 7453340364479616499720) (lf 3227975) (lf 3227975))) (node (node (lf 11879456905) (lf 1026915280154820652) (lf 7969876249829001691198) (lf 11879456905)) (node (lf 101716973625493) (lf 8855473088855513284672) (lf 101716973625493) (lf 101716973625493)) (node (lf 1099008066820014244) (lf 137999447556128) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1116991672695062580) (lf 7969732107153134878732) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 85232590957989897477251082) (lf 954862084163272756) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 1080980466318524500) (lf 4765294659) (lf 4765294659)) (node (lf 16108085422) (lf 16443179112) (lf 16108085422) (lf 16108085422)) (node (lf 1080976068271767563) (lf 972878684514615316) (lf 1080976068271767563) (lf 1080976068271767563))) (node (node (lf 12013854883) (lf 954875276826345526) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 9150666049822886068324) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826975227967) (lf 675614713715015688) (lf 69826975227967) (lf 69826975227967)) (node (lf 98966515908636) (lf 855774093314916378) (lf 98966515908636) (lf 98966515908636))))) (node (node (node (node (lf 548871) (lf 9150422815860589019164) (lf 792721502327144480) (lf 548871)) (node (lf 1368103) (lf 1008926169741606966) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 1103472077786349576) (lf 15906480269) (lf 15906480269)) (node (lf 3178765) (lf 6493974564656153624584) (lf 3178765) (lf 3178765))) (node (node (lf 42333143932933) (lf 837764097147093036) (lf 1071953475719790634) (lf 42333143932933)) (node (lf 16040583343) (lf 9150611983537613340730) (lf 16040583343) (lf 16040583343)) (node (lf 137453853434066) (lf 1130493676490096662) (lf 137453853434066) (lf 137453853434066)) (node (lf 774704907143184412) (lf 999873891047030792) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 46732801122323) (lf 1008905279020384308) (lf 999907975907491910) (lf 46732801122323)) (node (lf 34638576115739) (lf 1032264) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076870067985174806694) (lf 1130507971215212582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 981886982677020730) (lf 7231979437793722482700) (lf 981886982677020730) (lf 981886982677020730))) (node (node (lf 6375612447) (lf 9150593965840568942644) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 131956697071716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023669) (lf 1130534361507938372) (lf 2023669) (lf 2023669)) (node (lf 16644104312) (lf 999881586956779542) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 1335435) (lf 8043735265026314502172) (lf 891800694129475616) (lf 1335435)) (node (lf 11879620745) (lf 1080990361923141686) (lf 11879620745) (lf 11879620745)) (node (lf 16107962512) (lf 1103500665089097736) (lf 16107962512) (lf 16107962512)) (node (lf 3293467) (lf 828753600028393480) (lf 3293467) (lf 3293467))) (node (node (lf 385041) (lf 94566456295468) (lf 972878686393663536) (lf 385041)) (node (lf 11879686289) (lf 1116998268757803072) (lf 11879686289) (lf 11879686289)) (node (lf 6510329944) (lf 137999446966298) (lf 6510329944) (lf 6510329944)) (node (lf 837764098019508268) (lf 666609717644263436) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 954862087049461892) (lf 864790089333997620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 96114251527134608856825886) (lf 131949851967560) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 58830516477995) (lf 134703462531114) (lf 58830516477995) (lf 58830516477995)) (node (lf 981890281211904064) (lf 101165002080276) (lf 981890281211904064) (lf 981890281211904064))) (node (node (lf 4362346525) (lf 954865381221548086) (lf 4362346525) (lf 4362346525)) (node (lf 12027628456416746422278) (lf 8855446081551400173658) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2007269) (lf 138004682096744) (lf 2007269) (lf 2007269)) (node (lf 1080987065200279648) (lf 7969786155846221561878) (lf 1080987065200279648) (lf 1080987065200279648)))) (node (node (node (lf 9463472261) (lf 9150611967044938924060) (lf 7305703376888051138596) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 8855301948771138011194) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307530389) (lf 138001058463756) (lf 119311307530389) (lf 119311307530389)) (node (lf 3309867) (lf 7969786148149640167432) (lf 3309867) (lf 3309867))) (node (node (lf 1187857) (lf 11543756844) (lf 909835988728627270) (lf 1187857)) (node (lf 12550824099) (lf 12885934144) (lf 12550824099) (lf 12550824099)) (node (lf 15504007331) (lf 1130494776672829472) (lf 15504007331) (lf 15504007331)) (node (lf 864790093830291508) (lf 972854491231764492) (lf 864790093830291508) (lf 864790093830291508))) (node (node (lf 5972877321) (lf 98964502806580) (lf 5972877321) (lf 5972877321)) (node (lf 35738289045536) (lf 126458065109076) (lf 35738289045536) (lf 35738289045536)) (node (lf 62129856929839) (lf 1130525564072607792) (lf 62129856929839) (lf 62129856929839)) (node (lf 125353386082376) (lf 6493992585651732906004) (lf 125353386082376) (lf 125353386082376))) (node (node (lf 1008911880453079184) (lf 105560230330422) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166948361) (lf 8486529217773582450784) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121024600) (lf 5903624711100845686792) (lf 8121024600) (lf 8121024600)) (node (lf 136348771008632) (lf 7969885235038023893014) (lf 136348771008632) (lf 136348771008632)))) (node (node (node (lf 1237127) (lf 94562832269356) (lf 1071957877524906022) (lf 1237127)) (node (lf 1433647) (lf 9150539925943575281722) (lf 1433647) (lf 1433647)) (node (lf 8120967257) (lf 137998641741844) (lf 8120967257) (lf 8120967257)) (node (lf 3195211) (lf 8781505937789120135176) (lf 3195211) (lf 3195211))) (node (node (lf 1450129) (lf 8855473077860397006892) (lf 891817186803892286) (lf 1450129)) (node (lf 1098979476296204436) (lf 1116998268758081600) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 61029942616103) (lf 1130500274499485732) (lf 61029942616103) (lf 61029942616103)) (node (lf 9060286518) (lf 101164465340428) (lf 9060286518) (lf 9060286518))) (node (node (lf 18143888236557) (lf 119858847760436) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644392003) (lf 1080980467258097748) (lf 6644392003) (lf 6644392003)) (node (lf 62129856913457) (lf 1130511271360757822) (lf 62129856913457) (lf 62129856913457)) (node (lf 14228185172) (lf 7453340371076686266388) (lf 14228185172) (lf 14228185172))) (node (node (lf 55528894341157) (lf 14227767350) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860459298954) (lf 1117019159479009382) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826908110910) (lf 7231799291609604079624) (lf 69826908110910) (lf 69826908110910)) (node (lf 8855247889082935050268) (lf 104457765732378) (lf 8855247889082935050268) (lf 8855247889082935050268))))) (node (node (node (node (lf 548883) (lf 105563585773596) (lf 909828290536620064) (lf 548883)) (node (lf 10847144912193109417990) (lf 1080983764853276726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 134699301552136) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 7305631303900850290696) (lf 3162383) (lf 3162383))) (node (node (lf 81000834017446539126980612) (lf 8043645201829859950636) (lf 118759604551722) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 9150620990736868098106) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826911) (lf 134702523662358) (lf 1826911) (lf 1826911)) (node (lf 864776899690758172) (lf 5903624713299868942348) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 5704687637) (lf 1080962874132054068) (lf 5704687637) (lf 5704687637)) (node (lf 34088820293658) (lf 125351439925320) (lf 34088820293658) (lf 34088820293658)) (node (lf 66528037642343) (lf 1130512369261789222) (lf 66528037642343) (lf 66528037642343)) (node (lf 1035930178205564986) (lf 1071933684510949388) (lf 1035930178205564986) (lf 1035930178205564986))) (node (node (lf 4228112407) (lf 9150611980239078457396) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 131956831289446) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056439) (lf 134703462809670) (lf 2056439) (lf 2056439)) (node (lf 1008926172627337306) (lf 7231844335302459260950) (lf 1008926172627337306) (lf 1008926172627337306)))) (node (node (node (lf 1597603) (lf 8855392004271011168284) (lf 999887085186564128) (lf 1597603)) (node (lf 101166882275492) (lf 8456585270) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916739) (lf 137997836943368) (lf 14295916739) (lf 14295916739)) (node (lf 3277089) (lf 7453232278088559411208) (lf 3277089) (lf 3277089))) (node (node (lf 647215) (lf 116559775957036) (lf 7969849220534656024624) (lf 647215)) (node (lf 16174817457) (lf 8412634137495366893632) (lf 16174817457) (lf 16174817457)) (node (lf 123710025179297) (lf 138000520839194) (lf 123710025179297) (lf 123710025179297)) (node (lf 11543085063) (lf 675616912738271244) (lf 11543085063) (lf 11543085063))) (node (node (lf 3691175955) (lf 8855301945472603127860) (lf 3691175955) (lf 3691175955)) (node (lf 106115691405471) (lf 125358016593996) (lf 106115691405471) (lf 106115691405471)) (node (lf 58830449360938) (lf 138003608223786) (lf 58830449360938) (lf 58830449360938)) (node (lf 1080969471201902599) (lf 972858889278275604) (lf 1080969471201902599) (lf 1080969471201902599))) (node (node (lf 6510092321) (lf 1026922976333217846) (lf 6510092321) (lf 6510092321)) (node (lf 12027736546106338197510) (lf 1026940568922259546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8523817079) (lf 5903588682303826657288) (lf 8523817079) (lf 8523817079)) (node (lf 1117018061242564708) (lf 909828289865531414) (lf 1117018061242564708) (lf 1117018061242564708)))) (node (node (node (lf 10000375941) (lf 9150666010240467468316) (lf 101166076461092) (lf 10000375941)) (node (lf 26941055131661) (lf 12482838586) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098997070630109332) (lf 1130514566540247052) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260721) (lf 891813890416492552) (lf 3260721) (lf 3260721))) (node (node (lf 2214731785) (lf 981879283881033772) (lf 1071965575314260038) (lf 2214731785)) (node (lf 29140480991253) (lf 8412724209487914467392) (lf 29140480991253) (lf 29140480991253)) (node (lf 57181383442468) (lf 1130507970812559392) (lf 57181383442468) (lf 57181383442468)) (node (lf 954862086377865268) (lf 7305631306099873546252) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 5972959241) (lf 8486421107193269551156) (lf 5972959241) (lf 5972959241)) (node (lf 106115691323553) (lf 14228111444) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438324303) (lf 134703329247300) (lf 69826438324303) (lf 69826438324303)) (node (lf 13691314252) (lf 101165002211348) (lf 13691314252) (lf 13691314252))) (node (node (lf 2885984291) (lf 589878) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 1117015861346893920) (lf 50033081294923) (lf 50033081294923)) (node (lf 1121531563521802424) (lf 7305577260705321746440) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 7822194192156302082076) (lf 101165807435802) (lf 7822194192156302082076) (lf 7822194192156302082076)))) (node (node (node (lf 9740205138888510980100) (lf 981879282806997036) (lf 8191210143922015158310) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (node (lf 15034163412) (lf 1130507970007253012) (lf 15034163412) (lf 15034163412)) (node (lf 3162463) (lf 8191237149027105013768) (lf 3162463) (lf 3162463))) (node (node (lf 1812127763) (lf 1116987273641803820) (lf 8191327250706466537534) (lf 1812127763)) (node (lf 34638307581975) (lf 1116998269160849472) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029808136231) (lf 1103490771363348516) (lf 61029808136231) (lf 61029808136231)) (node (lf 126453166161974) (lf 972854491231895564) (lf 126453166161974) (lf 126453166161974))) (node (node (lf 15944663597068) (lf 12080463924) (lf 15944663597068) (lf 15944663597068)) (node (lf 15235326147) (lf 14630600794) (lf 15235326147) (lf 15235326147)) (node (lf 7584153648) (lf 1130525565012131902) (lf 7584153648) (lf 7584153648)) (node (lf 14630838362) (lf 882786897804951572) (lf 14630838362) (lf 14630838362))) (node (node (lf 15369281699) (lf 1035944469373550646) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1117024657037197418) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195139) (lf 8191029983444245594120) (lf 3195139) (lf 3195139)) (node (lf 864776894657511452) (lf 118759604551706) (lf 864776894657511452) (lf 864776894657511452))))) (node (node (node (node (lf 1138821) (lf 864776898818342940) (lf 1071957877122252832) (lf 1138821)) (node (lf 1035923583015338118) (lf 1117015860944044086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 138001058430984) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 6493992579054663139336) (lf 3293455) (lf 3293455))) (node (node (lf 95118293049477) (lf 9150449846254446313516) (lf 891817184522125354) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 102263037968442) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 105785658228184424664121374) (lf 1130511268676403222) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 10470121500) (lf 6493920523659648335884) (lf 10470121500) (lf 10470121500))) (node (node (lf 117110136283283) (lf 837768491569725492) (lf 117110136283283) (lf 117110136283283)) (node (lf 16778748082) (lf 126450951569480) (lf 16778748082) (lf 16778748082)) (node (lf 62129454227529) (lf 137999850209318) (lf 62129454227529) (lf 62129454227529)) (node (lf 102263910383674) (lf 828744804740546580) (lf 102263910383674) (lf 102263910383674))) (node (node (lf 12819112095) (lf 1035926878798266420) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276964839618) (lf 16643981418) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2056419) (lf 1130525565817438282) (lf 2056419) (lf 2056419)) (node (lf 119855827992666) (lf 8191075027137100775446) (lf 119855827992666) (lf 119855827992666)))) (node (node (node (lf 1409359877) (lf 123155772080156) (lf 855774093314965540) (lf 1409359877)) (node (lf 101166882259080) (lf 7527136375461634375738) (lf 101166882259080) (lf 101166882259080)) (node (lf 1744981) (lf 1130485979237498892) (lf 1744981) (lf 1744981)) (node (lf 3227943) (lf 855758700152176648) (lf 3227943) (lf 3227943))) (node (node (lf 1302673) (lf 9150539918246993887276) (lf 972881985465417790) (lf 1302673)) (node (lf 1466419) (lf 954868682575216704) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 138001863180314) (lf 1859683) (lf 1859683)) (node (lf 1035922481624170540) (lf 738667307118837772) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 86871553228934) (lf 954862082686779444) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144299262110) (lf 9150593979034708475980) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15906676941) (lf 134702523875376) (lf 15906676941) (lf 15906676941)) (node (lf 112159246352456) (lf 828750302298767380) (lf 112159246352456) (lf 112159246352456))) (node (node (lf 123708011454623) (lf 102263037575222) (lf 123708011454623) (lf 123708011454623)) (node (lf 126457193447558) (lf 8855473103149164445786) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523800631) (lf 7010393326728413020168) (lf 8523800631) (lf 8523800631)) (node (lf 1117019160754192486) (lf 1071957876451164182) (lf 1117019160754192486) (lf 1117019160754192486)))) (node (node (node (lf 13221666949) (lf 98967589650476) (lf 792724797103882278) (lf 13221666949)) (node (lf 97318390243469) (lf 1116994970222919738) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332425) (lf 137998105378828) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 101164197412872) (lf 3350935) (lf 3350935))) (node (node (lf 10805715085) (lf 8486511174787770613804) (lf 118759604682840) (lf 10805715085)) (node (lf 3557064724) (lf 8855464081656258527296) (lf 3557064724) (lf 3557064724)) (node (lf 1099008066820260036) (lf 1130514567882424352) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1026919680415924276) (lf 738667307521572876) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 50031738724379) (lf 8043735278220454035508) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624206496) (lf 9150611997831264501844) (lf 106115624206496) (lf 106115624206496)) (node (lf 132507192058031) (lf 138002266783818) (lf 132507192058031) (lf 132507192058031)) (node (lf 1026932871938015243) (lf 855785094202769428) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 6644129827) (lf 7114129462) (lf 6644129827) (lf 6644129827)) (node (lf 58829979639883) (lf 1035953267077333092) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056429) (lf 666607518621007880) (lf 2056429) (lf 2056429)) (node (lf 9150359765465805717532) (lf 972865486348091418) (lf 9150359765465805717532) (lf 9150359765465805717532)))) (node (node (node (lf 221195) (lf 1116987273641377836) (lf 909818391173873702) (lf 221195)) (node (lf 4228243495) (lf 8486484160886587736122) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007636) (lf 1130514567077117972) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342697) (lf 8191246156226359771144) (lf 3342697) (lf 3342697))) (node (node (lf 5570256915) (lf 1116987274044571692) (lf 1071961172301643838) (lf 5570256915)) (node (lf 531458844581576726) (lf 1117009263874179144) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 135805726941351) (lf 1130525563267301412) (lf 135805726941351) (lf 135805726941351)) (node (lf 136347495350283) (lf 7010555458514021908492) (lf 136347495350283) (lf 136347495350283))) (node (node (lf 10738704532) (lf 8265123228703135580212) (lf 10738704532) (lf 10738704532)) (node (lf 14161633475) (lf 125359358771296) (lf 14161633475) (lf 14161633475)) (node (lf 132507124990128) (lf 1130512371275055172) (lf 132507124990128) (lf 132507124990128)) (node (lf 15301927012) (lf 891794097059708948) (lf 15301927012) (lf 15301927012))) (node (node (lf 11611185285) (lf 14630469686) (lf 11611185285) (lf 11611185285)) (node (lf 5167939596) (lf 1130480481410842632) (lf 5167939596) (lf 5167939596)) (node (lf 3285391) (lf 792708304429334536) (lf 3285391) (lf 3285391)) (node (lf 1035913683047727132) (lf 108858631045146) (lf 1035913683047727132) (lf 1035913683047727132)))))) (node (node (node (node (node (lf 286725) (lf 7527109337371195686940) (lf 855771894291709984) (lf 286725)) (node (lf 125906229502117) (lf 16107044918) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871693) (lf 137997836304392) (lf 130305886871693) (lf 130305886871693)) (node (lf 3211529) (lf 972852292208508936) (lf 3211529) (lf 3211529))) (node (node (lf 1155085) (lf 8043618180232095678508) (lf 909823886718533674) (lf 1155085)) (node (lf 16040468655) (lf 1008908579568877626) (lf 16040468655) (lf 16040468655)) (node (lf 50033349713947) (lf 1130534358286712852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 8191327221019652587528) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 954862082686631988) (lf 909835983359918150) (lf 14161207443)) (node (lf 16711688377) (lf 868424) (lf 16711688377) (lf 16711688377)) (node (lf 1071983720075411622) (lf 1130500274633703462) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 918836587893719098) (lf 972878683977744396) (lf 918836587893719098) (lf 918836587893719098))) (node (node (lf 2214846491) (lf 8412724202890844700724) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 15033417824) (lf 55530505183301) (lf 55530505183301)) (node (lf 811059) (lf 134703328591940) (lf 811059) (lf 811059)) (node (lf 1138794) (lf 82466190868502) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1204359) (lf 7822338307344378200092) (lf 8191237162221244547104) (lf 1204359)) (node (lf 11879637129) (lf 1117018059967332406) (lf 11879637129) (lf 11879637129)) (node (lf 16107962572) (lf 1130512367248523272) (lf 16107962572) (lf 16107962572)) (node (lf 3195163) (lf 8191093033839028895752) (lf 3195163) (lf 3195163))) (node (node (lf 7527046286980976582794) (lf 94565114118188) (lf 1071965570347876394) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 12885491776) (lf 16174686383) (lf 16174686383)) (node (lf 15034212510) (lf 134700241584150) (lf 15034212510) (lf 15034212510)) (node (lf 1080949681804935196) (lf 7453151215494289850380) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 810733704834072708) (lf 8855274923874838855732) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576148527) (lf 136347495776328) (lf 34638576148527) (lf 34638576148527)) (node (lf 61030076801099) (lf 138001460477994) (lf 61030076801099) (lf 61030076801099)) (node (lf 918839886428602432) (lf 738671705165348884) (lf 918839886428602432) (lf 918839886428602432))) (node (node (lf 999903581619609750) (lf 1116991672091082804) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1026937276964839556) (lf 8412724223781565628506) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1728691) (lf 138003608305758) (lf 1728691) (lf 1728691)) (node (lf 1026943869671735392) (lf 828753600967917590) (lf 1026943869671735392) (lf 1026943869671735392)))) (node (node (node (lf 4630618117) (lf 9150593952646429409308) (lf 1071946878649974820) (lf 4630618117)) (node (lf 58827831861283) (lf 8412580091001303466042) (lf 58827831861283) (lf 58827831861283)) (node (lf 46734747664404) (lf 137998104870924) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195179) (lf 7010555456314998652936) (lf 3195179) (lf 3195179))) (node (node (lf 1433735) (lf 11543593004) (lf 999906881764573252) (lf 1433735)) (node (lf 12550840499) (lf 12885770304) (lf 12550840499) (lf 12550840499)) (node (lf 15369789635) (lf 16845176858) (lf 15369789635) (lf 15369789635)) (node (lf 1116987274916986924) (lf 855760899175301132) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 5972877333) (lf 98963160629300) (lf 5972877333) (lf 5972877333)) (node (lf 35738289045536) (lf 1117004866230616140) (lf 35738289045536) (lf 35738289045536)) (node (lf 62129856929895) (lf 1130512369932877872) (lf 62129856929895) (lf 62129856929895)) (node (lf 1138760) (lf 7969714097152671875092) (lf 1138760) (lf 1138760))) (node (node (lf 864779649745649808) (lf 1008911876090232886) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166964745) (lf 9150666044325327929434) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528373178456) (lf 630578721601978376) (lf 66528373178456) (lf 66528373178456)) (node (lf 9060728938) (lf 7305793441184017317910) (lf 9060728938) (lf 9060728938)))) (node (node (node (lf 319495) (lf 9150395803058917769260) (lf 891813892429758502) (lf 319495)) (node (lf 129754184654988) (lf 116560715481146) (lf 129754184654988) (lf 129754184654988)) (node (lf 8120901717) (lf 1103472078591655956) (lf 8120901717) (lf 8120901717)) (node (lf 3260743) (lf 7969849198544423469064) (lf 3260743) (lf 3260743))) (node (node (lf 1187977) (lf 8855464070661142249516) (lf 882809987549134910) (lf 1187977)) (node (lf 1098979476296319140) (lf 9150620994035402981440) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1892455) (lf 1130534359092019232) (lf 1892455) (lf 1892455)) (node (lf 98965375664180) (lf 738667311682322444) (lf 98965375664180) (lf 98965375664180))) (node (node (lf 85232590957989897410068490) (lf 8855392017465150701620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1117009263874359380) (lf 5033730115) (lf 5033730115)) (node (lf 131957436235950) (lf 16845832296) (lf 131957436235950) (lf 131957436235950)) (node (lf 1080976070084001868) (lf 999900282278887444) (lf 1080976070084001868) (lf 1080976070084001868))) (node (node (lf 15235080355) (lf 13690830902) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1080989263351119972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826975096895) (lf 6493929528659879837704) (lf 69826975096895) (lf 69826975096895)) (node (lf 8043591149838238384156) (lf 91262283989018) (lf 8043591149838238384156) (lf 8043591149838238384156))))) (node (node (node (node (lf 286731) (lf 837755301054070812) (lf 855785095008075808) (lf 286731)) (node (lf 56628540137507) (lf 1026940568519524406) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886822541) (lf 1130493675550572552) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195149) (lf 828750301493461000) (lf 3195149) (lf 3195149))) (node (node (lf 42334217805837) (lf 864785691287486508) (lf 104465953177642) (lf 42334217805837)) (node (lf 1071961176731410598) (lf 1026922978078392378) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 137453853434058) (lf 1130494776001740822) (lf 137453853434058) (lf 137453853434058)) (node (lf 810733704162213916) (lf 1071931485487693832) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 3557007381) (lf 1026919677798301748) (lf 972888577166475338) (lf 3557007381)) (node (lf 34638576050203) (lf 1117012562409111624) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129454243941) (lf 1103489671985922086) (lf 62129454243941) (lf 62129454243941)) (node (lf 1008908580441292858) (lf 7453340366678639755276) (lf 1008908580441292858) (lf 1008908580441292858))) (node (node (lf 2080595991) (lf 1008905281033994292) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 136354743648356) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056437) (lf 1130514570432561222) (lf 2056437) (lf 2056437)) (node (lf 16643981323) (lf 6493974572352735019030) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 1597579) (lf 8412670146501176623132) (lf 7969903254934091546656) (lf 1597579)) (node (lf 12416491657) (lf 1117019159478976566) (lf 12416491657) (lf 12416491657)) (node (lf 1728595) (lf 1130522262853320712) (lf 1728595) (lf 1728595)) (node (lf 3178785) (lf 7010510420318724866056) (lf 3178785) (lf 3178785))) (node (node (lf 647175) (lf 112161729380396) (lf 101166881767472) (lf 647175)) (node (lf 16174686381) (lf 105561572573248) (lf 16174686381) (lf 16174686381)) (node (lf 6510329888) (lf 137999715434522) (lf 6510329888) (lf 6510329888)) (node (lf 864785695783780396) (lf 8781316788803793485836) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 7822230220957683957892) (lf 105565196386356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 96114251527134608588390430) (lf 136347898544200) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 60480320979018) (lf 138001997414442) (lf 60480320979018) (lf 60480320979018)) (node (lf 1026926277485690944) (lf 855765297221812244) (lf 1026926277485690944) (lf 1026926277485690944))) (node (node (lf 6509830173) (lf 12482723894) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 9150593986731289870426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007253) (lf 5460866824533992112136) (lf 2007253) (lf 2007253)) (node (lf 125351439925259) (lf 855785094336987158) (lf 125351439925259) (lf 125351439925259)))) (node (node (node (lf 10000343173) (lf 9150620974244193681436) (lf 7969786163542802956324) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 9150449853951027707962) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112149942421) (lf 1130507969470382092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178801) (lf 792708308187611144) (lf 3178801) (lf 3178801))) (node (node (lf 1140957193) (lf 8265123224305089069100) (lf 972886383511928902) (lf 1140957193)) (node (lf 12550824083) (lf 8412697187890150195264) (lf 12550824083) (lf 12550824083)) (node (lf 1876069) (lf 137999447048224) (lf 1876069) (lf 1876069)) (node (lf 98965106786356) (lf 720652909012058124) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 2214764553) (lf 7822338320538517733428) (lf 2214764553) (lf 2214764553)) (node (lf 4362469408) (lf 14227947604) (lf 4362469408) (lf 4362469408)) (node (lf 69826572574823) (lf 138000521297968) (lf 69826572574823) (lf 69826572574823)) (node (lf 126453166161992) (lf 747678904822841364) (lf 126453166161992) (lf 126453166161992))) (node (node (lf 1008911880453062800) (lf 1116998268757737526) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259970569) (lf 9150612004428334268512) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775325369) (lf 6124985639985762959368) (lf 136905775325369) (lf 136905775325369)) (node (lf 6641602571436743295004) (lf 891795196571336726) (lf 6641602571436743295004) (lf 6641602571436743295004)))) (node (node (node (lf 1368199) (lf 918828887084285996) (lf 7231979452087373643814) (lf 1368199)) (node (lf 3288719403) (lf 954865384040333370) (lf 3288719403) (lf 3288719403)) (node (lf 8120901705) (lf 1103478675661520916) (lf 8120901705) (lf 8120901705)) (node (lf 3260747) (lf 7305793433487435923464) (lf 3260747) (lf 3260747))) (node (node (lf 1204243) (lf 9150620983040286703660) (lf 8781541996272953114686) (lf 1204243)) (node (lf 34638307680295) (lf 105561572851776) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427989127207) (lf 138001058660388) (lf 65427989127207) (lf 65427989127207)) (node (lf 112159514787894) (lf 855760899175432204) (lf 112159514787894) (lf 112159514787894))) (node (node (lf 15944730714125) (lf 123157382692916) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1117009264277127252) (lf 13356277955) (lf 13356277955)) (node (lf 7584202856) (lf 1130512370872401982) (lf 7584202856) (lf 7584202856)) (node (lf 1026937272333533268) (lf 8191210134026410508308) (lf 1026937272333533268) (lf 1026937272333533268))) (node (node (lf 10773132750418740527108) (lf 981901273039798326) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 981896882577490058) (lf 9150666050922397696102) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826907979838) (lf 7305586267904576503816) (lf 69826907979838) (lf 69826907979838)) (node (lf 9150395794262824747036) (lf 855780690384781338) (lf 9150395794262824747036) (lf 9150395794262824747036))))) (node (node (node (node (lf 548899) (lf 8043645193033766928412) (lf 972878685319921696) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1117012562409111606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 137997836435464) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 7969714090555602108424) (lf 3211535) (lf 3211535))) (node (node (lf 81000834017453136398098442) (lf 8265006130714777223212) (lf 12348882986) (lf 81000834017453136398098442)) (node (lf 62125695672337) (lf 1035930177333149754) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825498701915) (lf 138001058545686) (lf 69825498701915) (lf 69825498701915)) (node (lf 85771235688476) (lf 6051198665889813790732) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 46732801187861) (lf 1116991671687888948) (lf 46732801187861) (lf 46732801187861)) (node (lf 34088820228122) (lf 1080989262411497544) (lf 34088820228122) (lf 34088820228122)) (node (lf 62129454243913) (lf 1130514568285077542) (lf 62129454243913) (lf 62129454243913)) (node (lf 102261695397895) (lf 675621309711040532) (lf 102261695397895) (lf 102261695397895))) (node (node (lf 6375596055) (lf 1026919679543509044) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 136354877866086) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023651) (lf 138001997692998) (lf 2023651) (lf 2023651)) (node (lf 1026940571136852058) (lf 7305631311597431685142) (lf 1026940571136852058) (lf 1026940571136852058)))) (node (node (node (lf 7158066364012550996100) (lf 9150539909450900865052) (lf 747687700915863588) (lf 7158066364012550996100)) (node (lf 96768164659336) (lf 1117024657037197366) (lf 96768164659336) (lf 96768164659336)) (node (lf 14295916691) (lf 1103512759717183496) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 747672311913824264) (lf 3195173) (lf 3195173))) (node (node (lf 81605370723245044590002182) (lf 8265096202707324796972) (lf 8191210149419573297200) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 9150503900445091135552) (lf 16174686353) (lf 16174686353)) (node (lf 15101321377) (lf 16845832218) (lf 15101321377) (lf 15101321377)) (node (lf 11543863340) (lf 6493929530858903093260) (lf 11543863340) (lf 11543863340))) (node (node (lf 3691241495) (lf 9150449850652492824628) (lf 3691241495) (lf 3691241495)) (node (lf 864796144299262110) (lf 126457528238156) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16175177957) (lf 16442523690) (lf 16175177957) (lf 16175177957)) (node (lf 1080969473014235200) (lf 81370839990292) (lf 1080969473014235200) (lf 1080969473014235200))) (node (node (lf 87046201075363972919820304) (lf 1035930175722176566) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356253318) (lf 9150612001129799385178) (lf 13356253318) (lf 13356253318)) (node (lf 8121147495) (lf 6051162634893771505672) (lf 8121147495) (lf 8121147495)) (node (lf 125352782102539) (lf 972878684648833046) (lf 125352782102539) (lf 125352782102539)))) (node (node (node (lf 11074117765) (lf 1116978477951549468) (lf 7305766427282834440228) (lf 11074117765)) (node (lf 24741897609229) (lf 1008908577555415098) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098995421161226388) (lf 1103500665357533196) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309873) (lf 909828288926007304) (lf 3309873) (lf 3309873))) (node (node (lf 3288473609) (lf 8855419034664868462636) (lf 972888582535184458) (lf 3288473609)) (node (lf 3557179428) (lf 9150593972437638709312) (lf 3557179428) (lf 3557179428)) (node (lf 55531914428452) (lf 1103489671583268896) (lf 55531914428452) (lf 55531914428452)) (node (lf 12080021515) (lf 7453205258689818394636) (lf 12080021515) (lf 12080021515))) (node (node (lf 48380659269640) (lf 918833287144243252) (lf 48380659269640) (lf 48380659269640)) (node (lf 106115288670369) (lf 981901274113589332) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438324271) (lf 134703463465030) (lf 69826438324271) (lf 69826438324271)) (node (lf 981896878281670732) (lf 855765297221943316) (lf 981896878281670732) (lf 981896878281670732))) (node (node (lf 2886000675) (lf 119852807815222) (lf 2886000675) (lf 2886000675)) (node (lf 58829174317131) (lf 1035953265735155812) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905573990584) (lf 7453151213295266594824) (lf 136905573990584) (lf 136905573990584)) (node (lf 94568469331996) (lf 855771894291628058) (lf 94568469331996) (lf 94568469331996)))) (node (node (node (lf 79174032212100) (lf 1008900880973873196) (lf 855775195645329446) (lf 79174032212100)) (node (lf 3154468903) (lf 131953878499386) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007636) (lf 1103489670777962516) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277151) (lf 882780300735184904) (lf 3277151) (lf 3277151))) (node (node (lf 3422740499) (lf 94566456573996) (lf 972881980096708670) (lf 3422740499)) (node (lf 65425170161703) (lf 1117004865827602504) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427854647335) (lf 1130512369127571492) (lf 65427854647335) (lf 65427854647335)) (node (lf 9329000502) (lf 76972793610252) (lf 9329000502) (lf 9329000502))) (node (node (lf 17594132365324) (lf 131953475846196) (lf 17594132365324) (lf 17594132365324)) (node (lf 13624729795) (lf 131956025983066) (lf 13624729795) (lf 13624729795)) (node (lf 16175194349) (lf 138001460822078) (lf 16175194349) (lf 16175194349)) (node (lf 14630871130) (lf 7453376399873705295892) (lf 14630871130) (lf 14630871130))) (node (node (lf 125905692565667) (lf 116555346772022) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167988804) (lf 136347898544234) (lf 5167988804) (lf 5167988804)) (node (lf 3219847) (lf 675614717875765256) (lf 3219847) (lf 3219847)) (node (lf 85766739247132) (lf 891817184522125338) (lf 85766739247132) (lf 85766739247132))))) (node (node (node (node (lf 1204357) (lf 10469572636) (lf 7231979448788838760480) (lf 1204357)) (node (lf 11879637157) (lf 123153758814262) (lf 11879637157) (lf 11879637157)) (node (lf 16175079629) (lf 1130507969201946632) (lf 16175079629) (lf 16175079629)) (node (lf 3326223) (lf 7010501413119470108680) (lf 3326223) (lf 3326223))) (node (node (lf 112711552966797) (lf 864785694911365164) (lf 909831583300042794) (lf 112711552966797)) (node (lf 91882494649641645491191824) (lf 9150666026733141884986) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12913288357382577569822) (lf 1130512368188047382) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 981870490002604060) (lf 828743704692031500) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 99516339626117) (lf 102266661453876) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 1080990361923141704) (lf 1564735) (lf 1564735)) (node (lf 66527500738633) (lf 1103512761730449446) (lf 66527500738633) (lf 66527500738633)) (node (lf 1080966174479351866) (lf 7010438369321756573716) (lf 1080966174479351866) (lf 1080966174479351866))) (node (node (lf 14966595743) (lf 1116991671688314932) (lf 14966595743) (lf 14966595743)) (node (lf 954875284410613892) (lf 1032298) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056403) (lf 138002266128458) (lf 2056403) (lf 2056403)) (node (lf 119856096428122) (lf 720658410730946582) (lf 119856096428122) (lf 119856096428122)))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 891802890870800420) (lf 2483101701)) (node (lf 25841543503907) (lf 7822284280641524072506) (lf 25841543503907) (lf 25841543503907)) (node (lf 48933972369429) (lf 137998104739852) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260711) (lf 891787497708011528) (lf 3260711) (lf 3260711))) (node (node (lf 1433745) (lf 119858310889516) (lf 104465953521726) (lf 1433745)) (node (lf 3691421747) (lf 119859653066816) (lf 3691421747) (lf 3691421747)) (node (lf 6913040483) (lf 138001997414426) (lf 6913040483) (lf 6913040483)) (node (lf 94565113888779) (lf 747674506507796492) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 10134634630) (lf 12080185396) (lf 10134634630) (lf 10134634630)) (node (lf 105565935485086) (lf 1026932872340865100) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906676909) (lf 138001058758704) (lf 15906676909) (lf 15906676909)) (node (lf 112159514787912) (lf 7010483405318030360596) (lf 112159514787912) (lf 112159514787912))) (node (node (lf 106113677893777) (lf 105557948629046) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964805) (lf 1035947769519194202) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798647) (lf 7305541231908302716936) (lf 7986798647) (lf 7986798647)) (node (lf 126452293746699) (lf 7231979443291280621590) (lf 126452293746699) (lf 126452293746699)))) (node (node (node (lf 13221798021) (lf 8043591158634331406380) (lf 891803990382428198) (lf 13221798021)) (node (lf 130304007577741) (lf 102263037689914) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769429) (lf 1130534357749841932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178821) (lf 1071957875511640072) (lf 3178821) (lf 3178821))) (node (node (lf 11879456909) (lf 1008900881645305900) (lf 1071975470918910040) (lf 11879456909)) (node (lf 101716973740197) (lf 9150611986836148224064) (lf 101716973740197) (lf 101716973740197)) (node (lf 1099008066820260004) (lf 1130522264463933472) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1035926879670681652) (lf 828752500785184780) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 50031738740763) (lf 8265096207105371308084) (lf 50031738740763) (lf 50031738740763)) (node (lf 869299194036617376) (lf 1035944469642133588) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16108085478) (lf 134704671424600) (lf 16108085478) (lf 16108085478)) (node (lf 1035940073810214988) (lf 882806691967041556) (lf 1035940073810214988) (lf 1035940073810214988))) (node (node (lf 11208532131) (lf 131948912115766) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 1080989262411546724) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007277) (lf 675614712641273864) (lf 2007277) (lf 2007277)) (node (lf 810733698457960476) (lf 87967909806106) (lf 810733698457960476) (lf 810733698457960476)))) (node (node (node (lf 352267) (lf 94566456148012) (lf 8781559997477323096102) (lf 352267)) (node (lf 7449468967) (lf 981886980462428218) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 1130522263658627092) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 891787499989942280) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 837768490630168628) (lf 7453376426261984362564) (lf 10134659219)) (node (lf 531454995955236886) (lf 14630469704) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 131407143297191) (lf 134701181108260) (lf 131407143297191) (lf 131407143297191)) (node (lf 136348770959414) (lf 7305703363693911605260) (lf 136348770959414) (lf 136348770959414))) (node (node (lf 10738704524) (lf 8486484157588052852788) (lf 10738704524) (lf 10738704524)) (node (lf 15235375299) (lf 126458870415456) (lf 15235375299) (lf 15235375299)) (node (lf 974947) (lf 1103492972534120516) (lf 974947) (lf 974947)) (node (lf 15301959780) (lf 909808495569223700) (lf 15301959780) (lf 15301959780))) (node (node (lf 15369347237) (lf 15033172022) (lf 15369347237) (lf 15369347237)) (node (lf 13758980293) (lf 1103463281693196296) (lf 13758980293) (lf 13758980293)) (node (lf 3293443) (lf 101164196773896) (lf 3293443) (lf 3293443)) (node (lf 1116978477548355612) (lf 118754235842586) (lf 1116978477548355612) (lf 1116978477548355612)))))) (node (node (node (node (node (lf 548869) (lf 8043618171436002656284) (lf 87967909888032) (lf 548869)) (node (lf 125906229436549) (lf 16643981366) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906480325) (lf 1103469878763061256) (lf 15906480325) (lf 15906480325)) (node (lf 3227913) (lf 999873890375385096) (lf 3227913) (lf 3227913))) (node (node (lf 24740957921293) (lf 837764095804915756) (lf 972874282441244714) (lf 24740957921293)) (node (lf 12819226791) (lf 1026922976736215098) (lf 12819226791) (lf 12819226791)) (node (lf 51683154083914) (lf 137998775828502) (lf 51683154083914) (lf 51683154083914)) (node (lf 3219847) (lf 972852293282758664) (lf 3219847) (lf 3219847))) (node (node (lf 945853788350218387) (lf 12080037940) (lf 8781560015069509140550) (lf 945853788350218387)) (node (lf 136352328261812) (lf 16107044936) (lf 136352328261812) (lf 136352328261812)) (node (lf 1108012517094375590) (lf 134702523793446) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 12483387450) (lf 101164465848332) (lf 12483387450) (lf 12483387450))) (node (node (lf 2214846487) (lf 8486511179185817124916) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (node (lf 679987) (lf 138001863475268) (lf 679987) (lf 679987)) (node (lf 16107233392) (lf 855766396733440022) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 1597575) (lf 8412634117704157593628) (lf 882793494874718240) (lf 1597575)) (node (lf 12416508041) (lf 125352782102582) (lf 12416508041) (lf 12416508041)) (node (lf 15034056848) (lf 1103492968507588616) (lf 15034056848) (lf 15034056848)) (node (lf 3244315) (lf 738665112659066888) (lf 3244315) (lf 3244315))) (node (node (lf 7527046286980775231620) (lf 1080958476085690412) (lf 891813893100847152) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 981890277923422272) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967062686) (lf 137998776467478) (lf 14967062686) (lf 14967062686)) (node (lf 810742500255236140) (lf 7969660049559096819724) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 954848892909928580) (lf 9150422829054728552500) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 8456585288) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030076801067) (lf 134703328297002) (lf 61030076801067) (lf 61030076801067)) (node (lf 954868683447631936) (lf 81366679240724) (lf 954868683447631936) (lf 954868683447631936))) (node (node (lf 1318945) (lf 864793387331960886) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8486511200076538052698) (lf 1630279) (lf 1630279)) (node (lf 9224480056518695862450) (lf 1130534363252768862) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1035951068926492768) (lf 792716001010860054) (lf 1035951068926492768) (lf 1035951068926492768)))) (node (node (node (lf 2483200005) (lf 1008892086894460956) (lf 828759099465662500) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 8486367067296275890234) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48384216432660) (lf 1130500272888872972) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244331) (lf 7305703361494888349704) (lf 3244331) (lf 3244331))) (node (node (lf 1433759) (lf 131952938975276) (lf 107764488405060) (lf 1433759)) (node (lf 12148170915) (lf 131954281152576) (lf 12148170915) (lf 12148170915)) (node (lf 15369789603) (lf 138004682096666) (lf 15369789603) (lf 15369789603)) (node (lf 98965375074356) (lf 891789696731136012) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 2214780937) (lf 1080962874132201524) (lf 2214780937) (lf 2214780937)) (node (lf 4362584112) (lf 123159530176596) (lf 4362584112) (lf 4362584112)) (node (lf 69826572574827) (lf 1130514568956166192) (lf 69826572574827) (lf 69826572574827)) (node (lf 119856096297032) (lf 720657311219318804) (lf 119856096297032) (lf 119856096297032))) (node (node (lf 1008894837821505680) (lf 1026926274868150326) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729259986953) (lf 1080983765792981082) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121139304) (lf 5534689829625983565832) (lf 8121139304) (lf 8121139304)) (node (lf 9329164394) (lf 8191237156723686408214) (lf 9329164394) (lf 9329164394)))) (node (node (node (lf 581639) (lf 837764092583657516) (lf 972878685722574886) (lf 581639)) (node (lf 129753983254668) (lf 8265096210403906191418) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526963769417) (lf 1130493676355878932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293511) (lf 8191210127429340741640) (lf 3293511) (lf 3293511))) (node (node (lf 11879587985) (lf 9150611975841031946284) (lf 7969885257028256448574) (lf 11879587985)) (node (lf 1098979476296319124) (lf 1035933475868033088) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 57731273482279) (lf 1130494776941264932) (lf 57731273482279) (lf 57731273482279)) (node (lf 102263909990454) (lf 747674506776330252) (lf 102263909990454) (lf 102263909990454))) (node (node (lf 1286173) (lf 9150539922645040398388) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 116556689129556) (lf 5033746499) (lf 5033746499)) (node (lf 16040902830) (lf 134706147819630) (lf 16040902830) (lf 16040902830)) (node (lf 1117004867103031372) (lf 101165002719252) (lf 1117004867103031372) (lf 1117004867103031372))) (node (node (lf 1017911383462019235) (lf 112157300195382) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 981896882577490058) (lf 1117018060370149476) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438225983) (lf 828744803935240200) (lf 69826438225983) (lf 69826438225983)) (node (lf 8412526031313100505116) (lf 855775192826560538) (lf 8412526031313100505116) (lf 8412526031313100505116))))) (node (node (node (node (lf 548875) (lf 864776895194464284) (lf 882806692772347936) (lf 548875)) (node (lf 10846928735012479320070) (lf 1035947767908483126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062962225558880396) (lf 1103473177297993736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3260685) (lf 7010483398720960593928) (lf 3260685) (lf 3260685))) (node (node (lf 80999653353768227677749252) (lf 7822284272944942678060) (lf 107764488110122) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1035930175990972474) (lf 1450033) (lf 1450033)) (node (lf 137453652033738) (lf 137998775959574) (lf 137453652033738) (lf 137453652033738)) (node (lf 85771235541020) (lf 5534689831825006821388) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 5704491029) (lf 1035926877187260468) (lf 1071967769371410506) (lf 5704491029)) (node (lf 32439015923739) (lf 1117015860944044104) (lf 32439015923739) (lf 32439015923739)) (node (lf 66527500755045) (lf 1130511269750145062) (lf 66527500755045) (lf 66527500755045)) (node (lf 1026922978950807610) (lf 855760901994168332) (lf 1026922978950807610) (lf 1026922978950807610))) (node (node (lf 4228112411) (lf 8486529193584326639668) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 15301853284) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007267) (lf 1103500669249847366) (lf 2007267) (lf 2007267)) (node (lf 16644137080) (lf 828750302432985110) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 1335443) (lf 8486457122796149047324) (lf 909815092638990368) (lf 1335443)) (node (lf 12416589961) (lf 126452293746742) (lf 12416589961) (lf 12416589961)) (node (lf 6107603027) (lf 1130525561388253192) (lf 6107603027) (lf 6107603027)) (node (lf 3211553) (lf 7231871349203642138632) (lf 3211553) (lf 3211553))) (node (node (lf 385055) (lf 918828889097732140) (lf 1071957878195994672) (lf 385055)) (node (lf 132504104607917) (lf 112163071557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510280736) (lf 137999849668634) (lf 6510280736) (lf 6510280736)) (node (lf 94567328710700) (lf 675616911664529420) (lf 94567328710700) (lf 94567328710700))) (node (node (lf 954862087519248516) (lf 8043645206227906461748) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 96114251522628260181950494) (lf 9150539935839179931724) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 60480320978986) (lf 138002265882666) (lf 60480320978986) (lf 60480320978986)) (node (lf 1035933476740448320) (lf 891794094777647124) (lf 1035933476740448320) (lf 1035933476740448320))) (node (node (lf 53330676293661) (lf 981886979388424246) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736542807803314182) (lf 1008926171754922074) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2007221) (lf 5534653800828964536328) (lf 2007221) (lf 2007221)) (node (lf 1080989262411497483) (lf 882806692101259286) (lf 1080989262411497483) (lf 1080989262411497483)))) (node (node (node (lf 11074084997) (lf 1080949679992946716) (lf 792723701350400036) (lf 11074084997)) (node (lf 1417261) (lf 864793391492759610) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 1103490769752735756) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211569) (lf 855785093397463048) (lf 3211569) (lf 3211569))) (node (node (lf 2214731789) (lf 8412697176895033917484) (lf 999907981276201030) (lf 2214731789)) (node (lf 837768498751226002) (lf 981890278997311552) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 57731139018789) (lf 1130500274231050272) (lf 57731139018789) (lf 57731139018789)) (node (lf 98965375221812) (lf 828750301761896460) (lf 98965375221812) (lf 98965375221812))) (node (node (lf 5972959253) (lf 112162266251316) (lf 5972959253) (lf 5972959253)) (node (lf 106115691389105) (lf 131955623329876) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826572574799) (lf 1130534360165761072) (lf 69826572574799) (lf 69826572574799)) (node (lf 136348502523976) (lf 828753600833699860) (lf 136348502523976) (lf 136348502523976))) (node (node (lf 1335331) (lf 105561572507702) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 1117015860944126048) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905708437720) (lf 828743704423596040) (lf 136905708437720) (lf 136905708437720)) (node (lf 7084324429206577840156) (lf 972859989864153110) (lf 7084324429206577840156) (lf 7084324429206577840156)))) (node (node (node (lf 1630343) (lf 954857684640120876) (lf 7305766428382346068006) (lf 1630343)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930389) (lf 134702523645972) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293515) (lf 7453367386077380771848) (lf 3293515) (lf 3293515))) (node (node (lf 1543675923) (lf 1035922480751755308) (lf 7969903271426765963326) (lf 1543675923)) (node (lf 34638307680279) (lf 9150666030031676768320) (lf 34638307680279) (lf 34638307680279)) (node (lf 57731273252903) (lf 1130507971080994852) (lf 57731273252903) (lf 57731273252903)) (node (lf 1138742) (lf 891789696731267084) (lf 1138742) (lf 1138742))) (node (node (lf 18143888187405) (lf 125356405981236) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 125358956118106) (lf 13624713411) (lf 13624713411)) (node (lf 62129789796400) (lf 1130514569895690302) (lf 62129789796400) (lf 62129789796400)) (node (lf 1026937272601968724) (lf 855765300040679444) (lf 1026937272601968724) (lf 1026937272601968724))) (node (node (lf 10773348923200854310916) (lf 1008922871206674486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860392116362) (lf 1080990362862747750) (lf 119860392116362) (lf 119860392116362)) (node (lf 69826371108926) (lf 7453160220494521352200) (lf 69826371108926) (lf 69826371108926)) (node (lf 810733703289798684) (lf 107764488110106) (lf 810733703289798684) (lf 810733703289798684))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412580074508629049372) (lf 999900283084193824) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 119855223881782) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 1130500272620437512) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 720650714149552136) (lf 3244303) (lf 3244303))) (node (node (lf 95117487743109) (lf 8412580083304722071596) (lf 130854232637482) (lf 95117487743109)) (node (lf 62126769446929) (lf 1080966172667363386) (lf 62126769446929) (lf 62126769446929)) (node (lf 69825364451407) (lf 1130507970141470742) (lf 69825364451407) (lf 69825364451407)) (node (lf 918820095219302428) (lf 6124985642184786214924) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 99516339626131) (lf 98964502659124) (lf 99516339626131) (lf 99516339626131)) (node (lf 137451705688242) (lf 1117018059967332424) (lf 137451705688242) (lf 137451705688242)) (node (lf 66527500755017) (lf 1130525563401519142) (lf 66527500755017) (lf 66527500755017)) (node (lf 102263641948218) (lf 5903633724897170210836) (lf 102263641948218) (lf 102263641948218))) (node (node (lf 6375858207) (lf 8855473082258443518004) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 15436071014) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023635) (lf 1103512763877933126) (lf 2023635) (lf 2023635)) (node (lf 1035947770123173978) (lf 7453205264187376533526) (lf 1035947770123173978) (lf 1035947770123173978)))) (node (node (node (lf 1089541) (lf 954848891365916700) (lf 792723697592254500) (lf 1089541)) (node (lf 101166211170440) (lf 136347898544182) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698569923) (lf 1130534357481406472) (lf 14698569923) (lf 14698569923)) (node (lf 3162407) (lf 8781397851398063046664) (lf 3162407) (lf 3162407))) (node (node (lf 1187979) (lf 8412670155297269645356) (lf 891817192172601406) (lf 1187979)) (node (lf 132504104607889) (lf 116561118134336) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272225) (lf 138001460477978) (lf 15101272225) (lf 15101272225)) (node (lf 981879286095626284) (lf 7969669056758351577100) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 10256632915856606773254) (lf 864790092957876276) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935583406) (lf 136353133035596) (lf 105565935583406) (lf 105565935583406)) (node (lf 16175177933) (lf 16845176874) (lf 16175177933) (lf 16175177933)) (node (lf 1116998270033264704) (lf 6125039689778361270292) (lf 1116998270033264704) (lf 1116998270033264704))) (node (node (lf 106113677910173) (lf 102261695397942) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457193447558) (lf 1026940570264436826) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147447) (lf 630578717441228808) (lf 8121147447) (lf 8121147447)) (node (lf 126453166194790) (lf 999900282413105174) (lf 126453166194790) (lf 126453166194790)))) (node (node (node (lf 13221601413) (lf 810742495758942252) (lf 7453340379872779288612) (lf 13221601413)) (node (lf 26941055082509) (lf 1035930175722291258) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070629994644) (lf 1130525561656688652) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244351) (lf 972878683709308936) (lf 3244351) (lf 3244351))) (node (node (lf 3288604689) (lf 9150566939844758159404) (lf 111063023288394) (lf 3288604689)) (node (lf 3557179412) (lf 1008911878103760960) (lf 3557179412) (lf 3557179412)) (node (lf 125909316706469) (lf 1130511269347491872) (lf 125909316706469) (lf 125909316706469)) (node (lf 981883684142137396) (lf 7969714092754625363980) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 32437539397651) (lf 9150503893848021368884) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115624272048) (lf 8855419056655101018196) (lf 106115624272048) (lf 106115624272048)) (node (lf 110620845065368920025317422) (lf 138001998348358) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1008918476045942860) (lf 828759098391920660) (lf 1008918476045942860) (lf 1008918476045942860))) (node (node (lf 3422871587) (lf 125351037042742) (lf 3422871587) (lf 3422871587)) (node (lf 50032947060803) (lf 8855473108646722584676) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056411) (lf 7969660047360073564168) (lf 2056411) (lf 2056411)) (node (lf 8264916049926136627228) (lf 891800691847462938) (lf 8264916049926136627228) (lf 8264916049926136627228)))) (node (node (node (lf 1138699) (lf 1035922479140749356) (lf 8781505954281794551846) (lf 1138699)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (node (lf 16644776148) (lf 1103490770289606676) (lf 16644776148) (lf 16644776148)) (node (lf 3318163) (lf 7453376393276635529224) (lf 3318163) (lf 3318163))) (node (node (lf 5570224147) (lf 9150666019036560490540) (lf 8781623061066245931070) (lf 5570224147)) (node (lf 65425170161687) (lf 14227767368) (lf 65425170161687) (lf 65425170161687)) (node (lf 127008828350631) (lf 1130514568150859812) (lf 127008828350631) (lf 127008828350631)) (node (lf 131950724382774) (lf 1071933684510441484) (lf 131950724382774) (lf 131950724382774))) (node (node (lf 88521223348365) (lf 136351522422836) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 136354072559706) (lf 14161600707) (lf 14161600707)) (node (lf 16175194289) (lf 1130534361105285182) (lf 16175194289) (lf 16175194289)) (node (lf 15033491552) (lf 7969885233938512265236) (lf 15033491552) (lf 15033491552))) (node (node (lf 125906229436579) (lf 1117009263874179126) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167988748) (lf 1117024657439916144) (lf 5167988748) (lf 5167988748)) (node (lf 3227907) (lf 720650709317664776) (lf 3227907) (lf 3227907)) (node (lf 954848888547098652) (lf 999903577189629978) (lf 954848888547098652) (lf 954848888547098652))))) (node (node (node (node (lf 1335429) (lf 1035913683047874588) (lf 7969849211738563002400) (lf 1335429)) (node (lf 12416508069) (lf 1035953265466703926) (lf 12416508069) (lf 12416508069)) (node (lf 15101173905) (lf 1103489669972656136) (lf 15101173905) (lf 15101173905)) (node (lf 3227927) (lf 7305649318299359805448) (lf 3227927) (lf 3227927))) (node (node (lf 6346382602072256233604) (lf 11543314476) (lf 972881979022753834) (lf 6346382602072256233604)) (node (lf 11216124835161333678096) (lf 1080966173606936634) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15034212570) (lf 1130514567211335702) (lf 15034212570) (lf 15034212570)) (node (lf 1026906486276390940) (lf 7010429357724455305228) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 117108525670533) (lf 8043618184630142189620) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244535) (lf 1117019159478976584) (lf 35738356244535) (lf 35738356244535)) (node (lf 66528037642313) (lf 1130534359494672422) (lf 66528037642313) (lf 66528037642313)) (node (lf 1116994971498381370) (lf 7969669061156398088212) (lf 1116994971498381370) (lf 1116994971498381370))) (node (node (lf 12819095703) (lf 98964503085108) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 136355548954736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056371) (lf 1130534361910591562) (lf 2056371) (lf 2056371)) (node (lf 1080983766665396314) (lf 738672805079711766) (lf 1080983766665396314) (lf 1080983766665396314)))) (node (node (node (lf 4630585349) (lf 10470015004) (lf 909817289648717860) (lf 4630585349)) (node (lf 32438747504683) (lf 105565599039546) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 1130491476795719692) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309863) (lf 909801896485928968) (lf 3309863) (lf 3309863))) (node (node (lf 1302667) (lf 123156845821996) (lf 1071961177267748926) (lf 1302667)) (node (lf 3959857203) (lf 123158187999296) (lf 3959857203) (lf 3959857203)) (node (lf 7181475939) (lf 138002265882650) (lf 7181475939) (lf 7181475939)) (node (lf 94567328989228) (lf 76968632729612) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 10604437638) (lf 1008905279020531764) (lf 10604437638) (lf 10604437638)) (node (lf 105015844126878) (lf 9150611993433217990732) (lf 105015844126878) (lf 105015844126878)) (node (lf 15906480301) (lf 1130507971886301232) (lf 15906480301) (lf 15906480301)) (node (lf 116557292929096) (lf 7231844334202947633172) (lf 116557292929096) (lf 116557292929096))) (node (node (lf 123705863938193) (lf 954868679756480566) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259987013) (lf 1080983764853407834) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712130791) (lf 7453115184498247565320) (lf 16712130791) (lf 16712130791)) (node (lf 126453166358630) (lf 7969849206241004863510) (lf 126453166358630) (lf 126453166358630)))) (node (node (node (lf 1105927) (lf 8486313016404165951532) (lf 909818389160345638) (lf 1105927)) (node (lf 130303739076749) (lf 8043699252721969889338) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288981) (lf 1130485979774369812) (lf 6510288981) (lf 6510288981)) (node (lf 3162439) (lf 7231979435594699227144) (lf 3162439) (lf 3162439))) (node (node (lf 1187981) (lf 9150593961442522431532) (lf 130854232637544) (lf 1187981)) (node (lf 101716973740181) (lf 1026926276613275712) (lf 101716973740181) (lf 101716973740181)) (node (lf 1099004218327990436) (lf 1130525562998865952) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 98965375500340) (lf 7010501415318493364236) (lf 98965375500340) (lf 98965375500340))) (node (node (lf 85231410240267290920763402) (lf 8412670159695316156468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115221553312) (lf 8855473099850629562452) (lf 106115221553312) (lf 106115221553312)) (node (lf 131957436235950) (lf 138003206307928) (lf 131957436235950) (lf 131957436235950)) (node (lf 112157300195339) (lf 891813891221798932) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 12013838499) (lf 136347495497782) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1117018059967381604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16779215084) (lf 5903633718300100444168) (lf 16779215084) (lf 16779215084)) (node (lf 7084360458003596869660) (lf 90162772344858) (lf 7084360458003596869660) (lf 7084360458003596869660)))) (node (node (node (lf 614411) (lf 7084387488397454164012) (lf 101166881308714) (lf 614411)) (node (lf 7449600047) (lf 8855419042361449857082) (lf 7449600047) (lf 7449600047)) (node (lf 52232909905995) (lf 1130525562193559572) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309935) (lf 8781541966586139164680) (lf 3309935) (lf 3309935))) (node (node (lf 12013707411) (lf 864790088797044788) (lf 7969885260326791331908) (lf 12013707411)) (node (lf 12953526453) (lf 15033172040) (lf 12953526453) (lf 12953526453)) (node (lf 135805189808295) (lf 137999715991588) (lf 135805189808295) (lf 135805189808295)) (node (lf 9329164342) (lf 7969786150348663422988) (lf 9329164342) (lf 9329164342))) (node (node (lf 10537304204) (lf 981883681927544884) (lf 10537304204) (lf 10537304204)) (node (lf 8338874188302428700867) (lf 15033253984) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974931) (lf 1130514570298343492) (lf 974931) (lf 974931)) (node (lf 15436144742) (lf 972858890352525332) (lf 15436144742) (lf 15436144742))) (node (node (lf 12148056197) (lf 15301640246) (lf 12148056197) (lf 12148056197)) (node (lf 15906480331) (lf 1130484879457419272) (lf 15906480331) (lf 15906480331)) (node (lf 3318163) (lf 855758700152045576) (lf 3318163) (lf 3318163)) (node (lf 85770363125788) (lf 738678306798600224) (lf 85770363125788) (lf 85770363125788)))))))
set_option maxRecDepth 524288 in
private def p32082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352a8f4c1d504fa019430b85f90c76479e10891e589d635328f1c5d9066e311c0678ccf23c30d4469e51df80f2060c0cd80b5019e333a8eec5d7082a10646a391431a89476e064802902754766294836709060f928d9c5d7094d002e2ec8287001623e60c1833e815b23ac47c88f080171f548d9800b050e176405691d783360cfa47cc55111f102b62ec91c5050e176410f8227066e0cfc1a081a3033e02b48eb91ab187e30ec0a38bfaa3af333c60b91d5828e32428d5c07d04a6034400440ad8bae02b420a841b083246ac8e9d1431b2146ce14387d50bb246cc19f51d18bae106c8928d32a39f03cc65851cd997a450c65f51bba37602d28e5c08f0532472630691c78d0e193a8dec0830191002e005821f0bb246f40cd91c586be0cda8e1c6830c3d2b8e5788ae90aa22b8a8e0c61f237f1a0c30b51bd850e46128ddc61b053a17fc32a51b9a37233040ca8c86a37306340c88ca2800f001c1d6400984e6175c14c91710c9a002403180670be2323c64e8643228609248dbc529193d46d603d807d1961002e14385d900160cfa8d6ccb1031a323a633c08102ee459a005c19f0336002c6458cc9028e33b41138c0c815302040b38169013e014c633400b8336067c0058ccf1922051c60b82271a79002e3ea8287001646cc0e9827900fa066c0cf81a30306176c131806d0bb2175c2cd859304a202a419b821b06820a64280864d228617c432182490a52327c03191aa815302042eb80a901ae46b48c48cdaa367066c0cf81a3030634846588c8f1a663334139807b00c6106c06b80b50c2617c432682730bb20cdc1a0829f236315ac69b51af8cfa18a28d6c27900fa175c20a852911a6092432285f50c2a02d406b8cab0906337a005c033003e176c143808104c61f542ec85d7042e0cdc8af833f0682028c04f81830346067c0cd83f102ce0fbc1af82270af6002c8d68c911916321c64f8ca304a214a424188d2a35b018c8d58529235a23d4478854d11d146b629485d7235a09446568cfb19fe120c2b58bbea35b333c0a38c168017002c64751ab84f201f46a38cf719b6366c12880d7083645c2005cccd1a4232c46998d2f01ae09cc03d80f30836120c005404983a601f420484011b16367c0248365002d465e27283b2a2f717648cb516ba27a0a623eac7d51a9e17648b583368fab45ec3ea85db23530a3c13151a384de01942ec91a722e145ee8bd818323461f5469c807d04b6353c13681a31b4e45940cf8ca900c6066c67280d7016a184c2f8864d049e0a642ec91a786820cda8c6c287067d461e8c38636a2f745ec8c691a7186d46368c280c52319469e1168d68a34b1a1431b51a38faa467c8c98ce50bb6099c8d1819f1952051c8d251a38faa467c14185d9234546961158c36a34745ac19d51a18d0e18928cfc5db04c94676342865ea337058405a91998c4a17ee34386148017058431286290bea17ec30a866d016a002c1ef519383361764141835306751f563ea8d68a2d345a40b5808118b9463e19f828306bd1f563ea8069018a30dc8ca919319c91f562ec918f232a1f546a79197869e0cda8cac5d903360d4419d47d59a721f541288d01231e33941168c37232746140cf9191828e32a28c7c7d51a72176406382831a9e0944680833706a233948c6822d186d46360a68147190a32a48c5c0fd02711886310867d0c79461e34286028fab1f542eb88bca2eb0fc41ef47d58faa34e28b5c34f1ad11f568be83410faa45d42eb807d230e369c8c280bd018209ac14382831a3e353c032916aa30f01f48be83410faa45d42ec833f22ca175c060826b050e0a0c68f8d4f198e01948b8848301a2461c6cf518988020faa8c3c3eb080231728b5d16b224a33928c2c5d9067d460e2ff863ea30312fc29647d58bae02ec05f81a30336369c6638ce5090645a46cf83eb0faa10040be517f8c7e02d42ff861aa2fb176419b5175a2ea45ee6728d6922f317648bbc351066d45d60c28cc6a2e707541075171853245be05a916d8c9a1a14309516b8bae035c14c864d0ca617c42fd86130c6602d48b28da7094612a40da8cc722d3059c0b4816b190a31748b3c053013d45962eb84170826458e6cc91431b3d45862ec80c3018a0cfa8afc5d9017602f419f515d8b7217aa8adc201228145662d985c68673166c2c98502866f0ce40638336a2af0a2c2b341e583c607942d345d18b520c142e8515582b605c28a9c5a90ba145460ef8034a29f16ec2f6514d83660d222e7c1af06910c662d485ce856f176418c42a7856e0a9c064514b8b36163c2ef51498b2a163c23785cea28f16ec19182f8a28b0074018839ca287020c1ba83eea28316bc17f82e4a27f0a6c89ec63722771a14326431b8bb20c6a89cc665226f19f431041e1858a0b920efc1df03c2169a89ac06f076944ce1718124a26301bc2e785bf0775174e2df85d2a25f0384896c06900e919ce23e91252251073634286728393073405d81c88bab16a42ea512b8bb22a6a1f3c08307cd44a66148483185d449e2d7820109c5447e041836f223d0ede037836d076d44960ce84b50945448e03483b6a24301a40728074a23f0ff41f3511d8b6e11ac2e4511b87b214c288cc53f0bbd445e2db85c8a22b10cc21a8034a22717242c082d48a9715242a580b4a1f30b0418f8310a0e743e487484f320e5) (ReplayFast.packedGroup 6 0x159c2b191b50ad2483411384fd0bea48bc6478c031912328c1368061244645ba917c5f500c648bc6668cdf19b209b420b916ea45f018c915826d22de488c0a38c2ea457051c60a5223882e104c61291c11b1948362eb859b0b2632346818ccb1a2e141c031826d01ae450c8b784131a2917e620b84130bf147ee06c9202a2cf02ec05f916698c7318c8fd8c3902d230f28fdc16f02d63182631cc63195605b461f51df81ae30fa47cd1fb00d223e48e7828b232a46148ef80bb01a2035c9098c3ea3f723e48e7828b232a17d48efc28b04de082c032859b0b2646140d185670ac615a428391b5074e477c8b791ad082634ca8f4c06b033e04e28efc28b04de01942b3856309ca15a489f91ec91f3473c14585d911f1473e14780aca38b0afc16a4c4b989648bc62251c18bae450c8dcc147193946b62eb8d2f228634b267fc5d707d6468c1f88039012133a6341863a9897095c1298ce891df1a0c30348e98bae30a48a18c248bff14a468a45f99a2a450c68945f180c602d48e08136815b02b400585f11a2a1f548ef91e30bae450c6898419191a176419b83412456340c8d59224830f193414f40ada3c61f548ef82730bb2175c03280ad22c2471419b915f245203040c3914307de00841b0836f0bf2327464d8c8f083213cc8f6863f0bfe199c1d683c100ea300a2fcc5d722860d046918d57196a10640c691ab2312312a0c3c0ad0be2356a056c065030e17c48f187d523be09cc00585db0b36164c056822d0af6140c2fc8d9d0ad613ac697920d11dd17e611685d72286488c2fc88e92312467a2fcc5d72286488c2fc827319fe15ac90082411a6d33fe0328bef241a154c60a8d2d191e34dc0a38143078e333463591fb033646541a88c45017a47a2056c1870be2477c00587d50bb6166c2c9857b0a0602b467f856b09d6098c674920d11d102b62cd858d0bb6137411a91b9235a098c056856b0a8a34dc12888e8815b020c056825104ae34b46228d3709e603640258bd70146133c2018d28a35b176c91391ad04c623a28dcc0690bae450c6ce91ad0ad602b48cf80d9242546b61288d2ea34f03a48bbc4b7039517e606a80d123122fea0c3c5d9066e061c2f8800b0faa175c2cd85931a5e450c2858d030bae450c69682f189e62e420c3c5f1030e356c8f18187238a0d043ea91df0bae450c8c4912523720bc48d18d91083646aa178c4192356312a0c3c07d0be2478c8ef800b0faa176c2eb859b0b260d442bd850322ee48dc91a85f9030e367406b82f1228610646ca51a38bae020c8a183eb080231428bbc5d71a2a346c8a1856b1a2613a45f445f581ae035460445f1a3be002c3ea9177246617d429485f101ae45f41a885f88be31f542fa8529247648cc8bb841500fe477c139800b05e2061c0c685f10bf20d442ed859b0b2615ec28191a305262fa42758cc4a3472b84571854d15d917c60ea85d90492190c2f8864d234e0a622fcc5db0b36164c2bd8503246a338a178c06504e617648d180b504a2184c30b85f10bf2193431d91ed22e60bc419b834105fe0a7c2a682d5133d17d691d923322ee01943ea841500fe477c139923f0bea33340c380b50c2e17e431d8147182a08b469b8ce909d6074410845f58faa477c8f1841522ee48cc91d923f239e0194139819b232a0d4405e81c502ce01fc2eb91ad196202d430a85f50c4a058424184a71a6548fe06580d501a23054622923d80d2484a91dd1770faa478c8ef800b191e14a491b52398c8a471c14d52378bb6166c2c9857b0a06329c91ac56b09d62fa2919d1c50faa175c6918529196a44946b0923189062dca917c251188148b6026912ea2ef002c8bb8d08a45706346575177801617649159177199548ae3ea800b23be478c6818c8d00c6105403f827301ae061c68d856b22de0944673822d028e3042914c5d923ad489e68a84f31b191836343860ca2df45bc14d5225a312310a911c4f309d63652910c5d7195e32fc279921fa28632f290ec0df2437015404f521980fa01940ea91ed049218e490bc6870c8948562818bb8a427012c03a51bfa37e18ea908c1c106bd483e03291eca41b17648f58be8a417151c5de48ef9a2a30a48f680d5227d23a647488ef0a8e02b2904c18502d602d404892078c261a14305520581a2095c14d52038102012c04f52018bb22a542a38a8ea3ff01ac03a91fd809601340bf51fb8072001c03982110c0600542f8865f075947e620a84191b19180633480b50c021872003c6370c7e17c42ff86030cce001a8fbc5f923eb185c05a51f3816a184c30b85f10bf2180c3318007800e01ca8f8c6830cc547be0cf9184a2f3337c8bc8d60a3db075410851e3833e4786035813ea31302042eb9188a3bf478c8ef8c1701a6478466751e982ee07128efc00b0faa477c8f180cb1a7a012c6828d210102176c2cd85930b1a08b42818d4d19d6137413184eb23d2028a8f5c241152147a620484011a82351c267852917a947162ec91c4a3cf0d9c1d951e38faa47740058d0504fa01948f18183196601ec05a86170bf218ec6a684eb0422075469051e3801634143ea91e31a42075413e806523ce32cc8ee827d00ca18ec2fc8617016a06448d98d4aa3c701ec65951e18bb2478419b51df8faa47740058d0504fa019462380791a42478c8f491df016a175c6598191094e)) (q (ReplayFast.packedGroup 6 0x4ae46bb841b22e2093c69291ab04a2313490d8ceea57309bc06385670ac613942b48211227b44f414f52a3818e051c1a2929f245245f4951827519994a8e063806119a20d3c66780d5254633942b3856309ca15a414f86510d0618ec8f68ccca547150c0564345828e031c95192b5068a32dc9148caaa56b06740d18cd2868b031c0a392a3255a0d0494f917d255e4a6403092b5042218fc33b8667256e35bc2098344a56f02fc2eb914307de35b41b0841707654ad606384e50ace35dc959c4eb1ae90d1603d818300c2186c05a80d506894ac694c80f3030601849578623041d4abe13a8d248c4718fc33b8623026d4ab66b9922919bd4a8e951929ea557060c06385d72556084c31f86770c3602d41ed85531b36369c8a19236a557031c27285510ace369a954c30d1a654a5e0988071033a4a5c65052a7849e091a94bc5d7252d4a96660819d19554a8e17992a291e31a0c47852a3a5420c8450452a18bb226b294fc147018e17646578ccb2452342c94f8d03061a26b41918a78a4ef175c2ec9277063e0c8c540529fa53e340a4e1c5d70bb2270c568832714814a7e0a38ccb018e48a46858caf0bb20c3451f80c7028e332c9148d0b04ee4a7c68f85630ad2067468b85f9036e4a8468283551a114a86657807b030602ec05f806101aa46ec127825304a2310c90d8ce6a53f051c665819d1a2e031c9148d0b195e17642f38d03061a29e2899c05922654a761868328a5370c34681529983aa349294bc4b1093d4a5620480a0a52713942b352918ace353a947d1891a5d4a369278d20a51709dc1368d3ea513031c20884151b22369c943c4fd0acd4a166d392838a52366a2fcc5d70bf14a0613f8d38a4ff0d0c14f5197818e030c05f85d71ade450c1f78d6d00660d848cb821a9ad3340410f8d68a4fb0f041d6527ba2e6323a93cc41b22c946fe8df8212a4ef175c2ec8a17064226ba93accdb22863362939c0b5065a186433e8658a4e3493c654526f8bae104c20b8c9f22863272936cd3f05e632422fdc017016a17ec2f9526b8c36091c325c6770c9549a607e9268a4cf499c663526980d6068409d5267861a34e2932c3ef1a8d47a607e91e88cd3196c3345207a40e02d2931c6150169466618680b52332057a66ecd21061a34fa650ccdd19414986515832717dd497e186815ea4bb0c34123525b80fa091a92cc321068d184632586770c21495e04080dd04b6486a92ac3c1197517f632580170cee17f2928cca30bce32a266eccdd1912054c6014cdd829605246044ca1994233740a38c2ca49f15dc2b1524b885e491e2328442a3df186c05a513ba326467a570c14105ad2a5e15f82d691c7238c6bb492387de35ba471c56b1ae9226610f8d508c130d042ec86088abf248c2ec8cb70abe0d04304c899249e44aa2afc55f124632dc4718609196609c42ed89cb06ae32c48da8a9704c632bc11681d5180a092406a86438c8644ec14c49cb8bb2272a54bccb70bb6238c131821f1969238e2ec88e3110d2a1e928912a946701948b98cb09397226452449238c12157c47c8cb291e318ec10746098abe248c543860911320aa4471c8f5064e21e244cc899063e0c9c576489994660c844e54609952e0a3c6ba83470b36163411485db09ba238c111859311322b6415682a115d214343048ae091c70aa418282b311e2238c28c88f2952f2a1c54b82a911ea47bc43c4a97950e2a5c4e58aed23df0c9c6a84a97950e3544190831f14652a1e2ec912b110e0ab415482a11492248c92585d9152e44ac2c6859b0b26176c111822909ba26dc54383231aea143454786098ac6140a2afc6090abe248e65a91931956490c11791ef248d18262af8609225616342cf859b0bb6176465b8cb5045232b426e8a8703d6248c8a09250a4a70c8c1a352519492493e19189b6a49726dc1918d508abf32d4659855f195a1c661288cb08e2b07041ad455f8c12492c65b8cb30abe087c1168c0501aa32bc65b8cb304e2176438c8715225632c414681d5249b093432386450d061a1c31d864f22e647b419184e524930a7c2b4855c8abf09c42ec86090e321c548958cb104a249246568c05043e03546578cc503aa093432386450d061a1c31d864f22e647b419184e509d60a7c66385690abd492e9218cb1196a46548f792491956491e6438147180949166a8821f044633bc1288d3e8f8f468c6b747c59ade10546bb4609a48e32c4127823f0f8a28cc19087c7196a492410f8229180a32bc6628cb300c203548b982530c7e30f433b808100aa182406f80a3081232ec630c3cd007e01ca3e3ccad196a16342cd85db09ba272c51081eb24891f1618e824f0b1a166c2ed8327063e1f1c3e28aed249632d410f822905fe32bc659835b133e0bcc1298c87187a066409c80db00aa319c01780a318c2082408984db07262d9a925c58d0b3e166c2ed8cad2282267c0f584dd17c1491e189831505820afc9238c05196a4926117822d196609446565247996e176492192470676067c0cd8c87028e32aa923ccb5248b0bfc48852438516490614180aca47f0b04193831298cf036c633523b996214a465f5223885e1622894d129180923e647c9222a46f166c2c992338a0e159a917c26d04de340a911c28f015a0a2c2ec917d241b475c1af48f9851e23e4056828b232a47bc8c281830346) (ReplayFast.packedGroup 6 0x325a3e8c343061a21fa194c1a702ee031c2eb85db0652106c2098417239a45948d6856709fa36346ca9189223e468c0be82651af605ac12983cd0fa10ca62b48177236a060c030832922da02d42fc86130d0a193493f8898a2db4a2c1388d248bf302d48b786130d0a193493f8d2504a233ba194d1b5030601848be8341065209b48b680b48653067c17ac147191d05de0c180c700c20ca40bb819f03320bd42b1856924fa49d46578ccb1a16345c2fc807b01a602d430986850c9a4a6493f8d04a533031c92782f4a4eb0bd40bb81990652018494c927519be034c90d8d4b06864ae40ea8d32a4eb49f406382f50ace13940bb81990306018493a8cab01a64734955d1b5196207541a251cd8bae104c20b91cca4eb49f406382f50ace13942b181770332060c03085d700f64aac95792b1068a104c20b9274a56303542bb8ccea55f075466652ab80f64a6493e80c705ea159c2728563030601842eb859b0b26034c28383a722864aac00881d5235a104c24180b50c2a185c30c86870d0619f4312863b0cea05940b08213064e4ab60d6849aa55715a41a28211082618dc34285770c9a49fc6a352a3816a0d0c8b6d16d053d4a6693e80c705ea159c27281770332067c194818300c232dc66992991ae601ec0698345253f175c20984171ade4a5e8a18d6ca4fb05dc0cf927d04f64aba93ec177033e342c13b8d0285eb05dc0cf82f50cbf197c13e827f1a15197e68f827b1aed0bd632f81770332067c19482f51a3e33946bb8da71a72331c03d818300c2459405a86150d0e191431280bb017e175c18681d5048e093c8b4815f02c6000c2418d9f07d60fc4904927ba312317217ac65f02ee067c19485d705ea345c6b98cc11a660c3493d84150832474e8e98d9aa4f734cc0ea8cc100f6060c05f80610bae02d430a86170d0e1a0c3228663049a14a46cd914307de36441b0836f09e649ce93e8d82a4530d0c5684cff8906351a17ac41b0cbe060c05f80610bae0bd42af91b5196248ec05a852922860fbc30b9221197a0d841b786831976198c93e42f585ea33fc061859b0b2634b428183b899ff106c32f818300c201ec05a86170d06198c17a8cff0c3219f433a8177033e166c2c983a70a1648a46858d1524e3179c241849ca45313cc2eb8d251a5e179c2418bbc99ff02fc03085d707a20fbc1b0836f1a52340c8e091ac85eb106c32f818300c201ec05a86190cfa196430b86830c76198c30a86870cd6184c342860b02ee06640cf80bf0bae0bd48a183eb07de0fc41b0836f231248a4939927118a205ac67f527380f6343c621803f02d60242938c06124df13cc8f6522980c2332c66c8cd7238313cc93e42f580f6106c0c185d70bb20bd46b7848322ff14a453e8bc307ca0c3c2a5c5e10a950bd62eb85d90bce0c34540832f1536120c24085271a2a0bd489ec2ed0b1106de2eb85d9036e334a653c52914f9197e0bb8199033e0ca42eb85d901a603346558cd319be339461f9189199a06de66d830d0a52120c53e4177836e05dc6474345a2fe08420bbc1b70652328c9378c8d068a321c03d8183018e018413a81771952159c2b184e5042218fc33b861b016a03542bb8c9082ef06dc64682750652328c9378c8700f6060c06380610bae17640bb8c9f090614a45e18a7d0bc2179c1878c972452322406980b50c2a1a1c33583e50a970da41b5858882ef0d14643807b030602fc03085d722860fac1f78c9d07e200c4010836106de13cc64d803f07820eb432f86610cc61a1434386830cba17cc30b838b002e02d421d80f101a6033462f8c89187605dc0934329836e068464681a3192e067464480c706520d0c3049277192249c41a28c8700f609ec069818300c2152c31f86770c3602d41ed84192382327a2a5c27b042213ac6534329836e06846468345190e01ec0d18c9704f6067464480d30306031c03085d7065208442728567195213cc64e9143193e105405a86150d0e1914647830d0a5209321a2c1d5191d0ca603081b70342068c64b8c87191a067464480d3065201ec13d8183018e18fc31b86770d0a186c326834524da0d6c14f89cb0ad2152c2b18ca8868b06840db819d1912034c643807b191a068c64b827b0306018431f86770c3602d431d86830cae191c0638c8f03aa0c34195824d0aa649c2194c27b030649ec31d86830cae0ca4196c30d191d06de0a3929f068a06dc89e832c939f060c311432d85e60cb418e8131252e06944e79272a543175c20a841924e949ce18e85d9034a35846a583552552269a89ec147253e0d140db82f3065a018406a913d252e01ec13d85d70bb234cc18689af13764aac4db513d80c209ec17980d514660cb403d81832542499c2f3841b24e528ce06385670ac613942b4913d04250cb613d8183018e4a9451986370c761a14341864d0cae0cb42f38cc70ac615a490d8cb301aa0a7a90dc0c7249d273e950830d1a42348c1aa89c3139e056c24a87f3037227120dbd2a3196e051c669929f253204c406392b5255a0d1403092b11aa206dc90d8d77256649b406a92b8a567031c2b185670bae166c2c985d90a0e450c6b7848314822b3c15688930482349290dccb7253201842eb827d2566084431f86770cce4adc6b78483159e46ae2948d24836f32dc03d9299030602ec05f8061036e0d5493680d504de))) (q (q (ReplayFast.packedGroup 6 0x2fc03085d707d60fbc1fe918907e20e2c69c8d2904fe197405a438b86c200840188ae9110246d40c1806104ee02d41c5865d1b1632ec2f388e28cbb184c342860300c210ea1c5d1b515d2060c0308277016a184c3428603071606746c1843b807e0f04039438ba36a2ba40c1806104ee02d430986850cba182c0be8aed19ae30fc01f83c10716024421d812718c52bb613b8ae9236a018457881a11982360c5768c5695e309dc57491b500c2051c64d8c3b190e2bb601f920895d3220420c84171247369c0ce81a123223392440d21b0011200e1f78d2e8f8f4ad46b9819b19bd18068bd8d6086d345ec64a400980120da469f819b033e4754667436982ee00246908cb3018e1764186836923ba353c9438d4d1a8a0f1c20b84111a96351c0ce9189199e05f4623816b10050da60bb80091a4209dc659830d236a060c06380610bae176405a86150d0e19141b48d452286351c9438d4f03b714a454d8a7d03b309342f1848503b607642c443dd84ee0c34009801502ca0f741264369a36a002469082770306018405a86170d06198c05f85d71a9a0f1c1b483ad06c20d9c9324369818e13942749290853b179c53c400982ee46d40c180c7017e01842eb829d0012159c2b184e509fa15a41b482710f8e06640ce8601016a185c341866311020dac8f38d9d07660d841f7436b878e0daa440d1b504e2060c03080b50c2a1a1c3128cbd1b2234b464e830d01e605948b7848304a6468c6c646018bb6175c2ec8601197a36446968d9508260c346c691a32312447c12982651af60f3444046018bb6176420b8411254a34cc6d28d9b061a0f1c8c48c5704ca18023e3c36904e2031c00485db02ee159c27e84e5053a46d40c185d9195633346718cd9061a0f1c1b5841119b646241328c3f0c03094c440436b80c247ca1b4c00902ee031c2b384fd09ca0a748da818300c24ad41b58ccd19c6336466f826d06d10dae14e92b5001205dc063856709fa13948da818300c2066c8b68d751ada35cc1b4c3c7082e18041d84009853a05dc8da818300c2175c005916d06d20dac0bb800b22da0a748da818300c217645748609016a002430b8cab199a0d6c341830d149e292433185291245182620a87c68013067414e8177001645b41b58ae9236a060c03080b50c261a1432680090bce34cc6b0821f0c1233ea004c177236a002c8b6818300c202d430c867d0cb206641b5832b0012323c1868c86801305dc8da800b22da060c03080b50c3219f432c836b0656184c342864d03320a7457485db0012348c10f82630532312c0a18c6718d500268da8183061a157c120800895d305dc8da818300c2339469c819d1b4e459405a86130d0a19346b4860984a20a621b5c177001645b414e91b5030602fc03085d706d618246638ce524ce06640ce8ca91b4e03cc8b280b50c2a185c34386830c4a198c0b284831b3e450c1f78d9906c20dbc3ecc3ab0782362a304c06102ee0a74005916d06d646d40c180bf0bae18243ec85290f8e02d430b86830cc6248c4718cbf22860fbc65e8a4b86c20dbc92a83aa92471f1c05f80610bae179c2a88923033a336c8a183ef19b20d841b783ad0782335a491c0bf00c2175c6cd914307de36441b0836f24e51f1e2eb92a108361f1a471c30d05ef176453c42ef85ee0bbc2c447d9a36a060c2ec8ccd196247440cc819d016a323c699861701e6179c341861f026e0c7c53c47c7883206748e94607a286366a1b5d1b50306175c1b4d2b519a632dc6bb8d251ae6066494f8c97016a03cc30a86870c4a19ac2a7852909060f941b48bc302ca0dac2f0830f0b11153e0c1929f016a185c3418663232d152669291b5017e01842eb803d03a6005c12483610a52248a14ec177018e0a742b1800b0c0e15241a188e28a930a740bb80c70ac6002c0d3835b0c0e1f1c8b691b5030601842eb85db0bb2153c2a48cc71a72499c3e88a41149209948b883db2312367a2a4d1b5030601842a4454fa36a060c0308d770a9345c42a4854f15d91f1e063856311c60a4c4e58293018e158c0bb85d90f8e293c2a38d3904a235a23e3c0c70ac6499c12091b08c0f069c0bb80c7053a158c005835b0bb21f1c3ec8af114962ba41208d391a4a179c30351f983420bd23ecc343248a34923e3c177018e0a742b1800b22da069c1ad818300c2176c8fc83430f8e32dc042816b02fa09943ec51f9a36a17648dd8af114962ba42a992671aed1f1e1a18d7723f2105420c87c6a3f346d40c1806122dd0a762ed829d0af522768fc8d990822367a194cd730342325a14ec329053a2274128922aa4fb184c05a522b82ee48ac0d08cfb043e358293ad1891add48ae0a38c8b043e325244ec3290c0f01c469981a12456323a14ec5db02ee031c2b384fd065215a48da818300c222741329189053a34cc6968d2f034610448b6916e853b176c0bb889d04ca4624063856709fa0ca42b491b5030601841368607034645f414e8343197a32fc20891ba8c0f05dc063856709fa46d40c180611b22366c208916e853b09b42ed8177113a09948c480c70ace13f41948569034e46d40c180610bae17641ad917d06860c348dd829d14822924328864f07b61a0c3438d9d1b1a181c32283c7048e0014039489d8652069c2ec88f906b645f41a1887f90fe22741938868a2fb35cc0d08899828e) (ReplayFast.packedGroup 6 0x185434386250c8a0bd48a1928706d218240af801101e609348db8ca88c13076c1b481a309260c348be8cd286d347e466642f5993a34b46b680f324bd056617a888102b2092e3048ce482b302a41b480b302b2056c0b38009236a02ec061806102d205ac1258415234631ec6298d8d24ae459c67b824f007a074c12386470d0617dc00b83b586c20ed2125c16b016605640ad85d9065245a462e83db07a6093c12d8a610496340402486470d0617da1b4d1ad082a34e217ac1db0342068c1b482f50717238c64a42f583b606841b4815b02ce02a400491b5030602ec05f80610bae02d430a86870c4a191433582f5039e450c1c58ce5256a336c1ee852907c2092c1f8808d049e029461f438b82b6059c0d08009236a05a40b5814718be30ec92b838a839f059c66c816902d631e4628925722ce073c67a4369815205dc063928706d1076e0ed87c71946051c66f47c783b6175c24185552286336c0a38c9e8aab02a41b4d1b919b1076e0bb80090152152409891b5030601842eb819f02ae0c3413b80b506d2185434386250c8a22040af80030022091c126824f03b636446d391432505076e0bb91b50306018405a861b0cee19fc30c867d0cb2184c34286030152002405d80c70b1a166c2ed85d909060ca42f3832b06820ae410e81db0ad201cc26e85590a222a322a4c0c70bae493c93c8d912512181a1b4c167015204c40cf815704ee0c348da818300c2175c05a86150c321a1c33e86450cb222041b48d911b4e337c8a1816902d6366c63f8c570a52459c127824a86d3055c13b830d0bae120c19485e7065606ac66c9143036d0ca62eb916282af175c6b68d732286120c6b74131a35a120c69940a9a36a060c030888115d202a46638cb115da09e405a40a9815222042eb85d906d2055c1948a7d0262068c6928d770a92153e2948d6e8263175c1b481570bb20ca453e8a81026222041d3859b0b2606943ea85510a0229ea194c13101520ca40d1889925690ca61b4813115d222048da818300c20ca464580b486530ca41b4c0a91102175c0d3819b0f8e34946bb85491ade14a4918415782ae04c40548ae9110246d40c180610a9e0da405a8c9b0bae06942aa87d486d304c40548009236a060c30a86870c4a05840798369192d153e09880a915d222048da818300c2153c05a8c8b1937068c64acd2504f235da645c1a50faa09e417ac2f51999153e05483290926068c8be92b4865304c400481a522f633440a38131017e175c6518483193e0fbc32e836f193504c60548ae9110246d40c180610262067c1948d251aee09e405a86150d0e19ac2a491d91add15268da8ae90306018405488811aee349413c80b5017e175c1f7865d06de35aa0abc0a9110205dc8da80610bae056c0ab8549034e066c3e38d251aee09e45b985290a9d15565b9855516f115262a4819f001245ec6688147192915260b380a915d2220400491b5030601846928d7719a609e40b4816b016a31cc626861524ae459c3438cef049e17cc322854898cf46d42eb85d918ce2a040b280f324a1319e933830d1a6631062f3849c95e302d430986850c0601ca576c881017e175c64383ef0cba0dbc65d492387e20faa1d5c52705dd0e2e6478c3b1916459c0e7c1d3254d02a68da8ae90306018444088e3016a186433e86750716321c0548aed1a7102a6440838b190e46d4574818300c2238c05a86150d0e191418681cf048e093c05441cf910205dc8da8ae90306018447180b50c261a143018009000a076c1e380728153073c440838b190e0c340bb800901520f1c0edc2231ac902a60bb91b515d2060c030888111c602d430a86870c4a184c3428603001202ec10e8073000600e401e815f199202a462041cf91020e2c643830d236a2ba40c1806111c602d430b86830cc61854343866b0c8a189405d80bf033206740e781db1b06328c6d38d9b06ca03cc294815f04960f840b3824f07e202340528c5683b7018417b85e71b16367c1e083650755073e0ce819911020e2c643830d236a2ba40c1806111c602d430a86870c4a17cc0e7803700b6017402b81db05ee179c6cf8ca91a020d9c07981d3002d076e6518c7f18ae03cc0b6815e839f0674440838b190e0c348da8ae90306018447180b50c2a1a1c32281db039e0934671928483b70674440838b190e0c340ed91b515d2060c03088e3016a18543438625018602fc01a80ed02ca248c17b84830bce367a491c8810716321c1868183236a2ba403088e3016a185434386250186076c05f803501da057c0b38c670cd619144918d9b18ae0d9c8b241db91020e2c64391b515d2060c03088e3016a185434386450c4a0e9c2cd85d90b3a00841b0837f15e20c34671892303b606640ce8ca31b3603cc294816503b3076454d41db861a46d40c18061016a185434386450bae17648c881a103b6366a8c8c30d236a060c03080b50c2a1a1c32285d70bb246440ed8c9ea3230c348da818300c202d430a86870cd6191431280f302be059c6338147187e336c8b2c529049602341f04ce3861a175c2ec82f70bce367c2418a6e990f157c91d8cc698d714a41f24c67817602fc94a4af1871646d4574818300c2220447180b50c3219f433a8d3919622bb66978af1199a47e45764af183060674576d2711a65238e13b928087172ba444091b50306)) (q (ReplayFast.packedGroup 6 0x18ec1d683c123da343a276c483032201ec0308369235a34a40668039082e153a273c289050a09ac0308d2f1a8e345406a81d50aaa156c6ce85fd1b1a0edc6bf803f079a01cc30186850c6e47b410784ed09ce44f22fec0d5082e13bc1b5455583aa17642ae84e504220d1431d84970d062a7c3238657048e0a4c195454f87822bc20acc483032201ec00480610bb205642b185670ad215dc27285491ade34bc6a3833b01aa09b41a0829f0ca2195434186770c76186c8f680b51a2a105c9438d8c8a93175c2a4454b8bb2297424a8a5482b3120c01180090bae158c2b384e502b20f542a4c08307de009c0bb43d58012158c2bb83ab07aa0324036806f246d0f566a385db0bb20f520acc483032201ec8d6836902b234dc20b80cd04e20daa1eac08118a6099412986aa8757351c697831d0bb6176407480df19b60d6c6298265061f094c3e841778bae020c0bb83ea8047008c187828b255235ca187c0090bb24aa417ac33f1ae5008e0ad815d00f6018401182f504d60a1414583b51a4a4a7c69f80cd0072094c903808e85eb00242eb856305ea020c1f583ef08420bde01380c885eb008c24180090bb2092e19f8d6e8093094447c40238906175c18680490046009c401417788420322024c30d009204c2054c4e506890126186848302b6057403d800900c2175c20b804901d234bc1b4808307d6033401c80c907e2024413592068093105c241807b00c2175c6978ccd06d2020c1f580d300720fc4904826b04e24a32004c0c7001203540668049196630f48c4924f190d012612585d90bae29bc17a80c702ee002406a80a9053a092c06691a30092066c2eb830d07aa35da17ac0c702ee002406a80a9053a092c024819d03360bda14ec563250e15dc6a2424b8012033405491a3009206740cd80d5018e17640ab8131061a0bd4125830f053a366a187c0a900920674063800901aa033417a824b0262066c0ab830d03320eac2418529061e052c6d0430f801206740668c570176176425b8a59084e10246c183cd1b490bd60db8562815301240ce819b001203342eb85d905ea02a417b830f0bae35dc626918907ab153c5b942f78bae34946998d390bce2de2054c2f5009206740cd8009019a03541b483b5061a0bdc1ea84830152352a17bd27b05ee0f5e8c48c5687ab367c6cd82f78bce0bda054c17700120334024819d06d2066c1da830d03320eac07982f5015646d41b384831b4e14a4054821d19f50ed66b98c4d090649d21d5c7c7231230ea1b4cd33188a120c94742f58092066c00480d5018e175c2ec856305ea15dc66e8a6e861f0c3453742f58012035406385630092067406681b78aee311c6a5918919fd05662bb8d208093002406a80d3199e01248bd8cd08093002406980cd187e462466d8ccd0092339429485d70bb2334c0ac830d06ca29f466b83d7081229820acc00901a6033461f918919b605dc666804919ca14a406a8ccf015646d466981b7061a337c0d08c8901e602a410e8cc88153018401e81d30bfa0932024c00901a6031c9588562801305dc06385d70152002465e9143250e321a004c0a9001205dc8da8183018e01840ac80490332066c0ce82f50a9202d430a86190d0e19f431286450cd619d41b492870bae0da48a183ab039e2ba40798165061a0c3c6b98d6f0a5231ac2a58bc2839f32a40e78d76875734948d68d3324e234e21b4cc9d1a5a35b40e7c0f3061a0592024c159015205dc8da8183018e01842eb85d90756068c0d082f5110201242aa914306d2073c31286870c2a02d430487c5061a2a0453e81470aa633920e7c16102c603cc1868c96809322041d581a1034605640548177236a060c03085d70bb20ed40e7861d228618243e280f3061a2a0453e81650aa6189c67283290d0605ac1ea85f718ba297c0248d688c3b336444e816b2345073e1da8881018e05dc05483ab03460bd40d08159001246d40c180bb00c2175c05a86150d0e1894322866b0c3a073c8a18ae901e60594186814719a52ba664b8c9f07ba31aa0e7cd6d061a073a1dac369075705dc1d58881018e02a417a87d504f200248bd8d22875722040bb8009015215240ac91b50306018405a83ab22f61f545748d230bae450c8da818300c202d430a86870cd605641da8c6b1ab50ed606183b495d302a46ab43ab8c3219f433a86150d0e19ac3228625236a060c05d85d70756058c0b0801315d20c346b68d77228631ac6b74ae98c3219f433a86150d0e19ac69291ad1a6634e41ef85e707e2126c25484268757060c05d80bf0bae059c1d5861d15d235b4669914302d205ac6b78c73189a14a402983e307e20282574c5d70bb20c340e78a8114fa450c44cc5e7250518766728d7722d20c3412781650022091a1d5cd25199a34cc69c85e72559076e30e80b482b302a40048177236a060c06380610bae05640cc819b033a055c17a81310a9202d430a86190d0e19f432286591102076c8a1824b0f8e0c340ec8d9b0902179c89583ab065d076618685d90a5207623e3cca30906327a125cda709060ca20edc2231aad05660548177018e175c0ed81a303420bd40ac855522864a1c3048147049518266548415193d15560d0855485eb0bd413b82791ada4a1c6bb42f59a4a34b494388e282b305640ed81a1034602a40bb91b50306031c03085d7016a) (q (ReplayFast.packedGroup 6 0x175c2cd85930bb2142c4078a590c2a1a1c312818f001601ec2eb85d91b4e34e41868a8102ca29ec2f280fb01f213c42c44a5f850a493a52cc4f314f62ef418689238bce34ca478c66111c71a1c33543eb81060faa0e7c13b039d220603080b50c261a143018073000a0d12073c0e7038d203e2eb85d91b2236642f38a81061a34b2273c28b09cd1f662eb87d89007166c2c9826b24651f668928cd28fab17640c2833f19a51c862eb91248e2f175c388c08307dd19768b080c88caf17649008a908cab14a44db43b580da0ed230ec5d7224a333a300c5d7224a3332240c59b0b2612022a5c289250d152618e85d70bb235148928cd906b6149e1a18a48815301840544023831e01ec0114481850a48ca1f6c0830bae0fbc1b7800907a20c748d68d2908320f0469c91890aaa4494622817d050a33341ad816b1a420d0c407400b8156002a1ebcd2d03b31044697415784e209ec68240ab8bae0024253402381e60bcc2f8400b8bae008c0ab80ab228636440ec83d706d235cc005818522f1002e6d3800b04f2106403d806103aa13cc1a2436987ae01ec0c7830d06d10f5e06683d686d3369c13c85d72286364420c808300c202d430986850c160da46a5918905de315a1b4c5d72286369c6c8841904f2018405a86170d0618ec1b48da704f2364400480610b36164c2ec8d170a16075427982150e220bcc09f8ca283b3055c69940ab8046055c6d3807b001217646cd81d90196034c06a80cd19be352c62b9193010235cc6998529061a1c5c05583b585020322195c4e9151d02ae69980ab1b4e345c0ea824d0c8e1a0c31d832b09d63692195c0ab00c247b217ac4f3151d07660ab8d9b03b20bd46b9400b9a2e180400542f58046055c05680090bb20a0c2a5833a83b3008c0ab8da7082a01ec030818f04fe02d430a86870c8a0764699424b8a4a16220abc0230012092c17a815706560fb406683b5050e100c00543ed85ea008c1258157065610ec13c808324f2064403d80610bae02d430986850c160fb40058d3f05de0ed21f6c24b02ae0da6004828108050cae0c8807b061a120414083690106175c24083ef06de0d841408277228649e403085db0bb202d41f686170c32186c2f386830cfa19dc33186590cfe0cac8c48265111615242ac8527052635122a4c5d90bb62a6c2a2857b153d149e0308559075a0a4c1e08d4089031204004808300da13b606580c8890309dc2eb914324f2002403085db0bb202d430c867d0cb213b41f685e70656462488f854904ca2a7c44582931a8229741e08d4487db49e413b8061016a184c342860b1a9e020c2eb927b05df094c49182ee82af0bd4125802307da12040ab80cd076a0a0c1b441578046092c17a83ed0902020c2eb83ef06de0d841359279032201ec03080b50c2e1a0c3319241004610ec03081571a1647046b544818106175c1f7836f06c209ac2c991430b36142c93c819100f601842ec831d061a0a3424080b5019a468c93d85e7152a13cc91244818b26166c28585d90902179c54a8a9b0a8a0a9454f44818c2e1a0c331927900c21f646cc43ed849600241f6840306d10fb617a802307da175c12591430902149c93c807b032210ec13c8061016a185c341863b24de02b46854527815a35b2240c4ed0495100e04185d709010fb6011824b05ea064403d830d07da179c2ec8a9b0b26175c8a1859b0a162a542a28a9f001215221f6c3ed019a49ea1f6cd1f03aa09dc2eb9143010649e403080b50c26185434286870c06191412384ed1a9e0cbc129836f18ba100c1f644ed8bae020c004848181d60bde17b83ee875713bc6d542f58012176417a83ab231a349221dc7d51aed0eae0118d391a0609f412580830bae0fbc1b784ec86d34624304432f80c2366421d8d8a85eb092c0119279032201ec03085d705ea04c447180b5223e197469442f5819a0da2177c0390125092e241824b05ea120c697824b04d603140118d9f090249e40c8807b001201842ec830d0bce2a6c29383ab0502351c06a80b50c3219f432c832f05de18721d5c0230906367c2f38d2f061a092c13580c50322002468a81d507560bcc30ec13f0f8d0eae030832f11e2195a125c0230906367c00485d9049634bc2ec830d0bce1c8c39080c901d60eaa0accd9f0b36164c2ec815885eb490c6b741598a16489c54a402380f6002403085d70046056417a808322860fbc6c88d3306de360c01f83c12312315c066855504d60a141448d4b1a2e094c0ea824700e623bc32345558106175c1f7802702ef05dc2b142f582b2008c03d80611b360bd4135828505120a2c6a58d171ae634cc06a81d5031e15546c8861d07b64934895461d80c202d41a2861309ca1a141db86031b0631846d2455588220d142778da485eb05646cd802300f600242ec85630aee352c6d28d3305ea09b406a856709ca01842a78d91250e345c0ea91ed068a18ec1ed86830c8e09322a7c0d508220daa17ac18f05e9152e1a78d6089cf00248c2415980f606440ac826b050a0a2414584e702ae34fc68585fd1ae9139e0ac8289050a09ac060848109060644011807b0bae139c8a183eb23120ff41f7836109da18242a7841d0a9615546bd83cd1b2915561e383c11b0d153e030855d09ca153c68985551a89153e030841723ee153a304c0d5019a311a2a7c0610cc6) (ReplayFast.packedGroup 6 0x2c2eb8a6e851b094c44241d9a4ee270a0e7c343138502ae0098d25039e46b420980ab1a65073e20b81d907da34ca009c0f9002602b42738013853a03e4005807b001201842eb860722da02d430a86870c4a1914335828d039e0bbc197843b1ada450c6b782a30a5231ac1f18013002a0fc40b0824902ce093c1298c4d01be0292197d16d0c0e01ec2eb85d9061a1c2c0b28163002203c40b38247049e094c128832f0f2e2a3a177c1cf051a181c03d8061053a03e48b680b50c2a1a1c33586130d0a182c00585d706ca10ec44c8d6f010646241778c4c86cb073c146860700f6018414e80f922da02d430a86870cd61914312800b0012175c2ec830d0e1605940b1801101e2059c123824f04a60944197879706d10cbe6428c5d1a02016457441cf839e3494146860700f6018414e80f922da02d430c867d0cea1854343862500da002c00485d724ee270c1ad9125027e319a146c60700f6018414e80f9039e45b405a86150d0e19143128289051a0cbc2b3854b09ca35b41b58d74865f0a24036800b00f600242eb85d9061a1c2c0b28011048e094c2aa856701920f5427280df18b6152c2a78c50851b0a242b3854b09ca34b41b58d36839f181c14e800b00f601842eb87d90cbe02d430986150c2e1a1434386830c9a1894322866b0c760cbc14681cf1ada342c21d91431ade47b463584e506ca0edc6b541cf8016197c303807b0bae17641868a7d02ca004412382532346073c2ff8d1e839f181c03d800b061a059407685d90bae1c24540800900c247b440181ce851b0cbc3ec828d1ada01bc19cc3390771200e2eb85d90aa2153461d8a7c851b0cbc3ec829d01f2002c00485d7051a34e4696806f015629842f387a3019203a41ad922919990cbe303807b00c21f6432f80b50c2e1a0c31d86150d0e191431286130d0a180c14e83a710060cbc1868d0b24de10ea197c5930b36142c005807b0bae176453e8a810e1605940b18a7b002203c40b38551048e3214197824f04a6016c62e8ae981be027a401cd251a06002c3ec860700f6018432f80b50c261a14326829d16e6164c2cd83a70a16002c2eb880309e62ba43ea480380f60a740558da70bfa36aa3ecc60701f201ec03088030fb24a2c05a86130d0a180c6398d6d1a16075405483b71ad631846ba4c7380f6018405a86150d0e1914312829d0016175c2ec830d15021c2c0b281630022059c123824f04a6094463c889d80c202d430b86830c76184c342864d22e602a419192488fb334943038803053a01ec004806104e202d430986850c9a46b4681889d0fb215a414f927f1a6e0d0466683cf01d245dc69847d980f6018405a86150d0e19ac00585630aba02f40548429002a45d2303c18f030a1f643034803900603e4945829d001601ec03085d70bb202d430a86870c4a19146398d0b061a1c2c0b281630022059c123824f04a6094463ccc43243a339a639c6170d0618ec30986850c9a01848f684e509de15742b4829f24ee35d2401c3a7053a200c692818f113a0f1c69b429d81f20a7405684e705392f1e5e3854518bf140c5de429d81f234fc0c7829d1a41310618682f3135d30ee190829e96e715a493b829e95d3482c5dc4a9b8bce13cc5de429d80f6018407c928b016a18543438625001600242eb85d919ba1c240b280ed01e60a7244ec07b00c202d430b86830c76185434386250c261a1432686030016340c692888100e6139400180050aba05941078569063e0a7a3eac5d7178e2efc2a88bba871734fc3cb8d4e853b04ec64840f9801600242eb828f01f201b4140838b0faa0a7444e843b01d603243d185530f39227693c8a9a8fab0a041d3840314be22721c5c0f9050200241c5818f0faa464c3908606871703e414080090bb20cfc1c580f9050201b4147800b00120a7454f8a9b15d2296254fc43b01d6100c54f80c895d3175c2ec8b7294b3175c69c8d250bce03ac3d180c88f2f175c2ec830d0bce2a021c5c0f9050200242ec833f01f20a04005807b0012018452f838b016a1854343866b15d2296403d806101f20a0452f838b016a01b400580090bae17643cb8b73861a1c2c576c0eb01912ba6692843b080622646b74a9f854635ba54dc00b00122a3e2eb84a714c3175c2ec8d911a66369c8a1830d194e366a52cc6150d0e19ac00485d706d3129c005807b1b4e34cc1b48d9b11330d9c63547978c3219f433a800b188234e2303c18f032235ca2f2c0090506176419d834f23263342194d1bf016903ee13a917281f303e40048283230903e600580090bae03e4075832914be1f1407d9296865303e400485d706520f762538d72865303e4075800b00f6002403085d70bb2064452f865f087602d430a86870cd603ec6b691431ade45fc69242a38bae46ac3ce40fb8876342c2eb859b0b2617641d384f30a161e5c3cc8bb914f62ef4064854717763494151824111a103e600580090bae03e425385d714be49e46d38419082a181c40740f98156002c2eb85d914be03e468b8d1f0bce4a6c54040f9831e01ec0308a5f0cbe02d430c867d0cea002c2eb85d901f20e9c8a180fb06520c3453e889915010ca6699818f0016310207dc18f00f6018405a86150d0e19ac32286250016175c2ec8d39065203ac18681d507ba0f7c3858163048e0fc40468167049e029462e40f98016))))) (q (q (q (ReplayFast.packedGroup 6 0x5641238ccb061e310a123c06523da0754032863f0c7619dc341861b0c8e093412383db04a6477c05a41598bb23414667926d02b2311a201c1571a42340c6668c8f00ca0d0c06b82f314650f762ed8265001230541ee8c16800704c40ab818f00f6000c68a8d2f00ca0754186847f090200242018c28890334bc6a385d70bb617641328c5304a603444428247111619143438615016a125c8928d9a88ff34bc1868d4706b6336c1a1832b8bb228fa001c1310bae0fb489280e900060fbc146923d0655100e025912e865703a42eb91250262055c0048c11065e44a40ea82f503b201ac040830d031e01ec004858d0b36176c09c802f003a03b40b286290cfa1924123824f04a2028c606840905fe136c104428d861a04c40ab818f00f6175c2ed85d904ca0a34195825301a22214354888709060f6c68b80b503aa49aa146c0090bae1764894828d17f50fbe18680e90bae449400485db0bb2305c6a5806909060bd4116826319d6221412a9213188d000e07485d7224a055c0c78009182a34846818d3300d20194209848305ea484c0048c150bae449469980e900f6311406880b50c26185430c86850d0e19f430586250cea000c0e384a90931000e068807b02ce058411680031896023a1f6c5d7094e02aa1eec0090bb230241878bfa874f186405a40ab82620d6c055833906cb012c89043398bb61764132817d06720c341b283a70906337c1878c56874f175c2ec8a41110a0d0c1298c3e86cb175c2ec8ccf188e352c0b58483100d0ce62eb8d21188a3334699816b0686120c40a40ab8012175c2ec8c15182e3024894830d01550cae2ed82650bae17646238c5709062214625822d05eb0d5c0ec41318262297c643424b8a522a1a0acc16b0fe104c652f81590262030c19c417785e603cc13d806503aa188c10a415982b200241b241598b2604c4240859b0a1617640bb8d151b3e489c1ee84811b3e06846cd85e7065a05620bbc48102ee0e9c2c9859b0a16176412582f51a26340c68d830d0a520caa1d3c5930b36142c2ec8d1f195236641798dab09de499c4da4177826212040cc81a1074e08bc1ac817703b10f7664f82f3136a0cb61868d2e85eb0bcc19682f48497176412583ab861a19521d3c5930b36142c00485d7182230dc6129129153630ba1c5d207012504c600491e114be321c09883650bae1764186838b1a2a327c6cf82f31376179c2538d9a87170c342eb85d907160e9c53e83690a520bcc68f43a78716175c25384830f8e0bcc68b438b861a175c2ec89af136e120c29484a71b4d0d961c58c1c86171fc4191880085eb17641798c9d19520da417a413194be321c8f085d71a4a34bc6818c8f1a720bcc12583a7094e175c69981310bce285a125cd390bae166c2c985d91a5a142c1b289b5141e28bc514830b090a178c125438b845e3542197c0090bae17646088c03183a44a4620417789063582005c48303b1002600592430bb2002419f800a81530a0c19f400b801632dc1d5800b0012175c054832f07aa05dc1c585d72286002c65e800b00c232cc8da8cc701aa106405a86170d06198c525871682ef01b414481768717129c009432f875602a40ab85d72286002c030871706de32ec6598cbd195e32c401f83c101aa01cc30186850c6e0cbc8f640a981520e2a1b4c36919510bb66a38d210a52353a054c00b07ba02a42a58cbc81530eac0ab800b0012175c65f8caf094e002c65881d50abe14ac03f8cb301aa01842eb85d9002633048e68345016a02a444e86170aba1a0c2b4863b22de45cc12085bd05da2a0423f858887bb0eac00585d7196632fc138807f07ba0a242b384e5198a153c0c48013224a32aa1eec3ab001632cc00485d7094e002c657807f04e2004c66085fd19890f56945916d1a410eae0058cb714be0eac14083d48757002c2eb83dd243e0eaa1eec0090bae129c2c98a5f0b360e9c285865f001601842eb801307560f4404183ef06c20dbc65d8cc7198248841e084190bce0eb43de86630d06185c05a80cd231230f21eac00b0abe0024663840324750eae52f838b8016321a1b4c529191d0d9669c84f31a050cbe2778cc4854746743014013832e3302005c0090026032c00582a30c12020405682ef85161972151c00b0026034c2f2400b80260354069800b05460bbc197861d0716352a197c00900160a8c197806d05022a7c004800b00260cbc17780cb0bae1764186870b07690cbe17780090016004c06682a30196175c2cd8593065e313421d8081231235bc2948bc30f3603241528bbf0a9a4852197c2ef0016004c15180d30bae17641868a7d065e0e9c8a183650f2e14a4530912519b50d962eb80090026032c2ec800b05de0c34385870901aa0324152857114fd0cbe2ec85d700160bbc18682a3150229f42cd85930a1629ec2a88d1f07563662177c01301aa3484004800b00260a8c06986011a4a0bbc036828114b234ca177c0131a06034c30082a31a72002400580cb0bae166c2c982ef101e01bc69985e717861e8c06482a5178d0bbe2eb859b0b260e9c279850b12462ef2151ca5f0026035400480cb0c1202042ec85d70016348469f830d0e1203241448d05135e04fc936429da342198207cc50714f5004e07c8013015a139c00940ab86862902009c0130012175c055929f07b902ae055830d0bb2) (ReplayFast.packedGroup 6 0x177a176c5df0a760bfc104413980d604e2146c28d02d605a4752428d9daa05b47a1424b84e2035c1a18298827f01ac0cc813e848f471c32241b780f6063c18680f300ca09ec0ea82f3036e0932108c4b70855075e25b81c8836f06dc32341cf80de0eea0dbc6830c3e04da0acc19d0949055e07484288263196c3384075a2e609048b5402380f2034412b8043011d004e0048c1a8017018c0328c8c80070024001800b180a089c65a400b80060024009800b0006175c2ed8023026201d4113822104c6356c892830d0bae176469e8d61090622141288cec80eb04c418680230016000c004815700ea087c60d40758012305c2eb85db0bb2303413180748273066409c4157801219ca098c003001230541138d228047000c1128022816b066406440238012088c60d400b8016000c0048013983a089c6a8400b80260d6c0058d4719b634bc1a182468017004c1ad80030bb6176401180b50262088413182ed0016339468082510fa104c60c7835b07aa46d42ed8d211a72333420a80d7068608842bd8d370ad61ccc2fc40b58006004c1ad8023031e0f548da85db0512152c2b185690262055c1868159044e08840ec8263039e075c0db80b50422333c0688c3e8423035c0678c4683af10441ed8548839f019c6ab41b781ca175c04080a3083a127a05ac0b50c261a1430581b7199e33ac623816b0086095404741b7989645ba0acc5d70bb61764026804b23fa0144631840f100e20241ec880482af348466683d71a5a035c03392a282630a242b1856901ca152c0c7835b07aa46d40368339010a020406481a503b2120c0db8cdf1b224a241a180d700ce46ec12791ff2405008e00485d70bb2305460b8c0907ba0c340ac83430a9629245208c2507b228ec619840914720efc61040138006002401180030012004c52f8003044a002461b8009182a088c1ac800a8047089460e4013844a30a2001c5d7039e44940e78003197e01fc0988cb71982004c66385e7196a331c6598009180a16342cd85db045a02ac656857b198a137465d856b099e2f92009ccb7042232d46578cb3198247340098009180a038403481570b1a166c2ed822d015632b466284dd1976133c011824b01a2075a125c0650e3245ba011ccb30bb615a40118297052a098c44b4211995e32cc66091cd196e004c0048c0501c20194034815706820d5c1168cad061e075e9098c3c839f000c65f8131196e055c659835b1956075c6438cb7195e157c10883db039d084603f824b01ae062403292a283af04c40018cb7195e055c6598cab01ae32fc03f818900ca33048e680b50c261a14326927f0ad2008c663856b1989008e032855d09ca4aaa001c131000635bc01187211ae6120c6a88009183a16342cd85db045a02ac6b584e119de34fc2eb85db1a4a098c12888cf099e35d2055c0512241008e00181311ade334c01187c5087634fc06b81851a1609bc032807b0b36164c2ed857b0a0635d4055856b09d648d42428bef068a0ca429281d70b761622055c43b1a7e166c2c985db0af6140c6ba856b0fa9008e6a88d3f19a6035c685826f00ca002460e8023045a33bc0e880ab0ad246cc063856709ca084431b86850c9a0a6c1288d248157175c055424b8bae15a4055c563018e129a011ccd3030a01ec6b984130012307469f80d700ca09bc05a86170d0618ec6928023045a17e2011c26f00ca15a42ae84e523d9000e2eb8023224a000a005c5d9061a092a001c0030262002c6cf8d9b0bce367c6a38d150b36164c2ed832a80170a340018131001602ac17a8d170b36164c2ed857b0a0636942b584eb15c6195c1908bee85eb166c2c985db05e9002e0058da6851b000c098859b0b26176c1468d151a8e367c6cd85e7065715ec2818d9d0ad613ac5f7428d82620d5c01180030b36164c2ed828d0656345c17ac57b0a060bd2195c28d0156166c2c985db0af6140c17a8da50ad613ac9308656861f095c068917085eb175c24185e70faa2f0c2a28bbc851b00242c685d70b36164c2ed8c371a3e369c11684830af6140c26e8dab05ea0bcc654819905190bd65078a130a1a2832146c009186e01a409f40ab9a9e352c24185e71a9e34142eb859b0b26479462f407584a22212011c003026217641ad828d004634546a38cdb068601d46cd81a1193e0bcc19689a680470a340988003015606841ad81570bb20bb40118ccb199a339464482f30755008e0ec818f00f60d0c06b89cb07b60da403180b50c3219f432c82f50a52008c68142f5831e347c69c82f325390bb62ec82ed19ba2a1a146c13107da11fa03ac009185201a46cf85d70bb2179c5688a4f02b6206c8fe817d01b201d2123c30d065505de032821082b300242ec8c37182a3024294830d0a4d000e0c781310006031c2b384e502b234546978247033205dc64f42479a5e07540328d4719b60d0c06b92b882b3000c06385670176030c098815903320674123828d24260cba146c19909ca055c6818c8f00ca03cc17989cf0425091e0988247051a0fba123c5db04ca00242eb8c151a42340c6998c8f09060bcc17a8873045a312a0acc0030176030c098835b015606840ac8247061a484c00485d91822305c6048c0306860bcc4d342478342100a0acc13106b6000c0638567015606840ec84e502ae063c03d85db0bb209940be8403061a)) (q (ReplayFast.packedGroup 6 0x95479482291e493246787825520b1323e7578ebd05e63b12646c0811dd205b47a84c8b84aa094477d4c89810209541288ec0990f3b7c1299048990b12fc2694c7f848231466288c7f02d605b479c4c7f98a2020474c81691d99318606080bf01060cfc00147a98102056c0468c5d1d82094475f4793838205f2378c0830de21e4c63087a898f711744d34c79a0763e7c17990349877117c61d4c73810204240bf4c6b8106316a633cc6718d60d4478e46998d32043c08686d28d331a34089869898d73c54747816b1e2d319e78c830d1e29318612083d918c24272631c24107b240fa630cfa905e6417a299c4bf04820f642994c5f810205f262ec0811d763f7c1298fe098b710c42474c578a720992628c0811d7e3f440b78f26989b313437f83210dd1313618f8739864e1ce2625c039100310444004c4783f2099a61bc081186730dc6198f3d02da3b4261bcc371fa9310e115835e988316bc2ef4c3f805202fc09d4c3d88ba445a61dc42f088530de796816f1d8930ce0b4816b1d3d30be0b68ed6985b12543854c2980ae028a612c55122b923c6120831087cb10441b383b311e20f92610c07f0826182260ec0d101ae36ca60dc19b0191305e245911e963b3c1c0208f66809f013c8964b158a3a146458e47598a26145c2878b148e9712fc26a473b8e961cec1c387588e970e241c1874a982b0a4c1a34c119d4e052c7474c0d84a2496a604c059025530160c680f302bd03be07780f31d21300e0e9825524b5091e1368299048e496a5ffd1c905352fee04683fa978f0c7418b4bc384ba2ef606e80a296e709042a390a295d302740c046778cee0d7a571c4bd09a52b46154835e953f0c0c1734a9b860a1752097c1f905c904a6097801d02512a3e2a385ea950f168426d4a8188de29221d2c375039d0e6e1cd8021074929be2cd85de94c3037c0514a5986de0e72527c3190b2a1372525c2bd05a92926218845294830b1418d431586420c5251dc09d02fd28ce159857a939f080417542fb857a0c8c17d43718b42137426d805d06e20e72298c5470a61272e0e083589387131c01a49bb8b6617224dbc2b306bd269e22189238afe1722474c1b3095d233e08f8454913b131c2628034913310c42484897837e06e4064488782420ba2442c20105c9205603f807d1011203e1548356901312fc2994489885e1222403c0650cce47c48c191f5001a05da402c07f082a1822401c0570141065e0cb818d1005065e0cb8f87032a3fda0cbc193031e065c7c548038322063c7e0480186ce0f1c151c3ad054601ca3f8c0e901911f660318619227204da3eac03f01aa0f3403947d1809602823e3c2850aee15823e2c53f081d1ef605e8562849309440e982488f47007409e479b8b16177a3cbc19b03951cce23e84a08e430cb47d947198b5a177a1bcc37906ee169a384c07d04ee4662354d18702ed1a1e319839c8c93097432440b580d602d2342c57705711a0e2bc85de8d0314dc2ef467f861a063c0af467d8336071233dc53904cd19e619980c88cef0a0c0d18aec86d3068c1b44675824e04bc07f82e48ce7067c03583688ce300c489a466b86da44d2331c4d90bbd197e019839e8cbb16a42ef465b84de13ac2b5913f02ed196601782088caf12cc18c41df83be082232ac5af0b520c1a324c40b0145092613692390491191e145833c8c8b00bc08182e70411190e8a584da8c7f037c20480a28c770db41d0463780a618d606f809e867301f412881d3067118ce1b983710b4d097e12f85de8c53034402182570c451896074842680eb019403a433984da0ce2311c07923950e2e03c838a868b01941a2432980ca0ca230fc04d2259153e03f854e8bfb09bc2fe400780ce001a30ec07d24b9186e138927e85df066c17746198826479a30bc5a92261185613a92188c270024894407380c201ca0afc07b02bd083e032820e812701e4049424980fa09220b0c07b02c1059603d8164875f019c1d743ad80ce0eb2047c079011d0f8603f83e08767019c1d943b180ce0ec20b1c07b02c50856032821484270194109413780c604da1efc07f07bd0f8e03f83e2812301e4048409580f20252126c07d04990f9603f83e4802f1a0c00b460b8d0619e2304c68524f9181e32d86808c03196c33d45ff8cee19fa2fcc67d0ce917de33e86328bcb1a1c2f245f38d0e18d200bc5f7002d17962f9801681f7019407d432b830a0caa2f1d2432309174e2d485d28aab039421540a78102029a051c081014513762d584dc85d316bc17443e981060fa210dc06d0435114e2d684528917175c245448d8bae1232247c5d7091d028604080a0813f020404f40a58102029209dc06b0275136e2d584da89c716ac27144df8b56137a22bc5ad08ad11462d6845088ab16b422a42e78b5e0b9a175c5af05d50b962d782e4862f176418b44918bae12421dcc06f0771152600488e88a5716fc18c41e18b5e0782293c37522691496028912e89cf002461b44e1801230ba24cc0091859125e0048c28890b002461244818012308223fc009182d100e0048c1487df002460643ed801230221eec00918050f6e0048bfe87af00245fd43d5801230121ddc00918390eae0048c3286d30a2c06443398c860922197c53b0bbd0cb60cc806b23150cae03d80f102d2057a187c0fd027b01ac09e42f58816) (ReplayFast.packedGroup 6 0x2e42148d3d00d230ac0378e790bbe3a1c69983bf1ce135ce00c8a611adb14e42ef4d6189ea01bc0348d611ada35be73c8e71077e3a1a6b6cd611acb01bc0348d651cda0f2473e4d69866a39826b2c069077a0f0c73a4d6189ea142469e84071ab733ec2ef4d3d818646ca67dc027003216b42d583a08a1301bc0348e851cf60f0c74544f589ea14240378069004e006467d84b109c239ec74583bf1a7a39ca07bc44f0eda03da024c04908051db62278d568ea3009400c85af0b5a04aa39dc73b0ea20e143b64cfb89ea33ec1e683c100de12c48854cfb89ea33ec2844d57804e00641d0853b073934f622783a1073a14ec07b4cfb8012009c00c8cfb089e0e841ce8d238b560cba67dc06b096212dc7e3814720491ec672d83bf1ca11dde1e691088dc7160416b44f589ea1dda284c50900d201bc6e98f7901863dec1e78f7709621292284c06907b614241e083c7078a355c7bf8f810962343a284c0691bb214246898d2308f2375a284c06900d6371c25a8dcb029212c46eb44f58952344c69e85090dc6344c23c80691856343a278c4c309b903de0128019188204aa07ac26f00be498c67d85e509ea13c407a80f70b11142628486e300de35846ad83cf079a1ec46c78d0e8f631b8c689806f0f6235e46874d5b80de34146c98d5a9ac3344c1e083c7078a358423c91029ac30f141e385090dc6344c3d88da31a1d142628483c11aae34146adc6e30bbd1426061806f094a3de2282c5090b2a14126abc027003216b42d583a118e9353e7d78147201d352e34182389a8f424412990a69a8b35147eb816d1da535160b781691d8d3506037806b1f2a050c7a04d3f8b6617a269ec4670f1534e60e88cfa9a67009c00c85370a6a0e7a3d8c44f08f50a8e01382a28dc7030c03485d709461382361c6c30dc607ac3d84d319a62372c6d6816b1b9134c66988db302da37da698c16f02d236c2151c53707d1001600a8005054534be29a84da9a5b0abc1af4d1780d601a468b4133826a04cc2fd4d298a7a177a692c113088d348e3bb84690e8534862dc854d0bd1347e72b81491bcd344e06184a51a25345e68a8d171b9e01ac0348d1b8282379a68bc06b1a2a01a47064d159a2a051c0a68f1a9a2b3cec0a18f8e9a2701a427085a91a1f34142ef4d0b828e405a682c0b9085614dc2134d038646453a680c53d09c533fe261850699f709bc1a24007800e05da67bc1d119eb09f40bb4cef88a204aa676c0bd0acd0f861f085570bfe19ba675c48302c9339e0c680f3026d3396031819523dd338e1be85a699bf02e405b836f00b600d230ac193026d0a5603f852903aa0d140bb86150c820a54303855699bb0df41f44cdb8b6e28123f3c7e7021a044c41647e78fce043c4af4cd980d6476a66bc5d90bbd17162da85c499a70e1c668c4bf09a1333e65e85830a5933360be817b00a6028a665c4c309b533262888cc7897a134252cc4dd09b6017452c4cc18592046c1744cbd892a121a65dc545098214b265bc323069132d602b80a69967432472e83c121a532be6568784840b020429e820504cd32b604082a9195707e41304ca983f20baa354c6a900e5329e23385c899474254783825321591e1638386ef0d6a061c65387851945329e19387909947030405f833f2119327e05b842a993b16f4260858899370b0464bc32711e1325612b8eea8ef30cfc1ab47758eea1de424a8790991f020c2464c8d8b7e454a644c5350bbd318610084dc8d8f3cec795816b1d39061e182878f030e318436386b498f3044c16b4c69810610b4217848f0d6d1b1e154880501020994130853d03d21b1c17f91c50dc11b1e0f486c698cf16dc2e346c785fe319c2db91c50d8d319e2e385190ef931860c383050f1e020437386ab0b6e201438e85c70a320aa43878c5d83fa0982402c081055e315a3abc2bd0de3043416b46ed857a0b5a192c08102fd061e0c3870685db02043c94187860a1e3c6308c3f01020bfc3768c5f06aa0d4462e82ed030e326a176c6c718e62a5a0c3c2ff18be0d541a88c5d0182020c04080770056061c19282ed0de2095c75982f31dcd1bc67d382f320b50bb610d822705d90c96040908104ae3bb2176c4e5031e0c9419386f11de23acc7748ef51b6e018c2a780d51dde13f477b856b05d91bc6272825700863e9c71c9089210a018c0668801210613f4845880505da180c28f807285db10542ac85ff23dd061e17f8c5f06aa0d4462e83410182020c040802b05da40ec63c8f9f1db640fc81b818f064a086c113806301a2410c2728e190a9e40f427e90450ad620140c342eda23a093c00d802b041216ac10f8c5f03820d44040802905da05fc3ab812b18d61bc262ec0810482319c1868c8b18b9319e1208c8918bb471436f46ed85fe093c6308c3f010200a400d802b024a325c1aa83510d361bb41208c6718d23254644869918ba16b410f82ed191e02343b04c698052006c092808102b60c3464e8e9f04a63d62633c2410de91bb61a883550052006c092824f010200ac63386c7021a31a474c8f51011a095c37682ed1e91319e014801b024a020464d815b191a327474c825718cd327634c8c6b021a1b5a633cc671eaa3d24179821f1e99326e75f8f851fd23fac17982571fca087c7ef4c978d360bfc014801b024a31443c2c2410f0932560408e9104a6))) (q (q (ReplayFast.packedGroup 6 0x16ac2ef4c8b88b611745844c87863a0d6a60ec4430b0e0b5a384d117122d0f8620a83e0831f063c384464581fa1912311c0d10c450a5628782948fb3322c6434195832a1f6258ac0e50c3d273e2d183168eef010c6c340f580ca03d2284c5090eed20562a38cce8f6b06446754137832a04da3d7c50f1629187613b861c8c37035c30d42ef81d20bba30cc0670c311eb606a8c1c8ee7143457146478346191a3b4c2ff139d192606f86488ec7030c03485d70ee6129c270475f80420fa23adc48b0dab169418d45318a621b5235ec38907f114c6298807f00f20fda298c07f00fa1af429a853b0ebe1d8c29887688d7b1af43ad85370f5e1eb403f807d0a621ed235ec8150d7a14fc649481580fa01e40f582588d7b205435e4c93902a1d7a617c5bf0ba12f662d18506875f0b1418b400786c60eba002c005000d2c9e0d184a2964301640964b1fa1ae437c29490948fa30e243a543db87b630bc7ed47b18a36145428f8bd88f171e2c5908545164d1e2e2a6854716351e1e286851b0a322c7a3accb170eb22c423bdc0d90fa11db6218848a8ed7169c31985e5899600d21eec31b067d0a8e0ee821a852b16d42e340c5857a162202fc4f319e90026004805f018a0f1c1e0806b1f9201ac03483dd1b190316035806900120f7402f8c01018a177a07bc4831bdd031669e876c801300240a185e5052a002407b805f02821dec15184770b5a031403484b70ed51dee23c82a3818a01a42d482a30ed71dac1df8e108ea710bc22045e5852a03dc00485e502861dec3a98cfb018a1dac3c38d331b151e1e0628d5a8eff122c388477b818a33ec6ab85de818b01a406283ec8ea733ec2378d130ee61d4c3bd876b0a3635fc3c3476b80d20a8c70b475381721cee1c984268bcb050400445798c7205da27ac0d71c990f6e0b781691d950a560048143001205140348c2b0932002408482951ce2115c3b58383070e1d4c197877a852b01a461584991ac103de004806901ee0a540a181451cad0a5607b805f00d601a46f383c51f6903de00481091a2e01a4009806b01ee324c15140f780d200240a18c190212345c00982a280bf360c02f8cfb01ee01bc03484850545017e07b805f00de01a4242829505461dda1c5c29306990a8e68285de852b01bc67d8d93041b0f346bc40f78012017c07b81091a8103de02f814d0011017e0378069001201ac6f6805f0282384a07ac07d03aa179202fc06f00d2308c2428d0f00d201bc02f84b71cf1017e034806f00d605146f640458b2e114a00cc393150e1152004c4f5001200643b9820d1a1d006600480f71aca01bc0348019008a12dc709404580d2011425b8e10808b01a41df84b71c2d006600480f700de01a400c87b11ca500661ed800901ee13d40378069041a00647368e7d00de01a424280451b7a1cec2ef404580d201bc242818b019e01142ef806f00d2017c2bc85750546391c73f8e7704de38f420d84eb0529017e05c806f00d2017c21483f107fe39dc71e841304ea0e2c12982551c8e08a470f40199aca0f6c037806d1bee006423780f509de1dfc3c585050a3e15d43c340f58012083427a87731bee03d439dc0b9081635cc21440f5801201a407a8dc4803303dc0048df700d200646e883bf0e76102c07a8dac80333594012801902560c0c23b473b817210a429a873a9bef13d43b98009041a177a3b9c49300d2009c2eb87170c261dca106c069004a00642d785ad02562ff207ac0f7001201a473a80cf00f213d407b800907b6062c3b6841700d2017c1b180451bee08a4726826f03b603d4334820c9bef01140678417031602e4036806900be30c41d582351c4e1a0c21483f11c8609d412a838a8edb01ac0348deb077e37d21edc00901ee01bc03680691c6238bc1df8e34801337dc3b683cd07b600240378d930bbd37de3b683cd07b63594037806b1f9a34140a3902a9b0f095c0494d05896e34123b6c0f707b600243b68d0500de35e42ef476d80de03dc1ed8d6500d63f1425b814720451d4629a8cca87b735943a884b7078e0f0407b83db028e409a3a8c3c70782002407b8f730ea2343a1edc06b1f9103de6c38d65004e009400c83db089e1db41d0812b05c613742cd80f69b67371c1e38f20841b0ecc008820d0be10f6e03483db1b1936ae12090f89b4f1534191915c9b1b33ec6b04d879a7a01a40098d5a9acb35940048d8307820f1c1e28d8d1b0d360e6b2806f00d6360c7e583cf1f99360e6b2800900de052c6c14d6580de01a46b28e791856126474383bf1ac239c26b2c0691aca33ec69e8da707860eac2ef4da79aca33ec0378069090a177a6d0c3c3079239b2062c0c5004e1c5c6cfd1950005366e6eb83c31bb536661e383c51efd362e3c3851f0f151dde3bb90ff079e44023bbc3cb0eed35d62848d8f079635e2284c3c1078e0f1488144f589ea14246c58d749b2b07541a24d9184ea300a6c5c3c1078a362c6c6ccfb1b01362e1e283c7078200246c3c5df1a7a440a6bac4f50a1200240378d751b07363c88483cd1ac243fa6bdc275241d35d628483cf0796002403791011b2635862ef8d3d8172101c69984288a1313d428480b900de01a46b084291aea35ec1e183c91cda34cc69e806900de308c2ef4d7b9aea35ec69e8cfb017210a46bfcd330bbd35ee03780691aef39f41de8e749aeb) (ReplayFast.packedGroup 6 0xaf416b8113156d417e7ed905b80ae05fa82cca4b141141262a38deca08b0174261839d06da087c283503f8b32454a81dc2930add40de1ec8954a06b04240bd5025842e141a7fbc53509e13fa629a84e29fcb44744fc4fe1a22e2422481d1171205248e49184409fbf12542554fdb82f605fc06d80a29faf007c019839c9fab014411a4fcd8406138a61ec45d18792c3e22f8463161d3f2e7e589491316116c4b34fcb9f96117c233893a9f9724fc230895c99173f2c645846b16a13f2e5a38c3d17053f2689a85049f8f02fc06086bc8e8700243a14f3b9afe3cea7e2cfc50b913d667ac85c89f8b16dc48349998a3e14544cc4fc18a0e140410c85629f6725e424a896a9f533dec18b819b02f53e2e28f89429f0f02dc05f81cb18bd3e162368afe9eff0b2c16680349ef705ec0bf80db03953dce388840e9eb316dc4fe4f4d8b5632222bfc3d90afd20561ec88149e87087c8a94f3b9b061092792c46911d13bde2ec8c889d0b0f641fa4d838a6a360a726d1350a0d32f60d182b68aff125465e857f130a17b2721c53b0726332a713c1eb1496280a6bfc5ab0a76335a6adc4c309bd1dae2ec803505961daa6a0c25705b52ece1b783e69423284428c851f162528465ee851d1645234e4698bb3167a2842699c3931a1f14ec26d4c7b967a28c250ccb3d14312f4629c8cd6979b0dbc1f449f588ce2c12085c10b13e92ede24a8b6e82171db40854bb58ab61414140857a93eb27d41f542d983d60b625d7c49517052926896823a942b14dc66b49f58216267e29b8e74931b11642e44985863a0ada2f0c2bd05b30b642f084d492ff10c42288a4911eb0dbc02d839e9173131c0f984dc8dc71b8c2e448618a6a26420fac4c703ea1372308c5270a09024e30880928c57085c26581e68bc30e0408484548b8b016422a4489891222e22c3c5351afd12260f58a4b13e9042e77b85371ab61d6c243810b09122d445a991590a3a2bda244c10b1691121e29a8f24888b14dc32e410b8eb6042c29b83ea818b12fc06288748217356c222810b0eb6171479283d1090e389c5e08ec11751121e5f0899f11ea2fd44bf8bd08217356c08584458eb62ec221ec05d0741042e3ad8f2502150b4e2da85c8832315442dc85e882bf0e0c22d8752821717142c3875b07a2042c0af843d085e0b4c5da84bf2302121c2f0819085a710bc2d98489097e111416989ba891339344dd443d87a210f446b8bb503d6292c50a443d8b66122425f8445137610f4169c589087e0b4c3a544899d822e920afc15f091234cc4c54489885e16cc6998985052b12fc0c8cf3b0b11057e4bd8ec11301042e1e88861131a042c5f388fb03d6292c51b410b885e15a41848b8f2302202422282790216121c244841b0322057c31585ff052a15624c6cbaf17922edc46c897f88ba236e0f5911290c326344d246bd867a0ada2c3c75b1e4a17142c3875b07a2218408a88db0d7a10745c488c503d60b6415e8a191a662842430c3d112fe267c430841d1a6626225d8c41d07d5236e5f089e711e917163ad8e8507d5161e3ad8f2518f63bdc74285c50eb6390c20e811507a22ec48c085430aa2279c8a183d10b0e1c441be8d4111b634cc4684bb1a2860f445da871106fa25545d885431797343c2964bb19a822ec46998bca976b2f346998bb49c8731ec77b8e850b8a2e3c08a83d11c8607ac3a582d9070e0af44f04f2783d6321263dc75b0b8a045477b84451e4a31ea77bc75b07d517163ad91430b8a3c9c1e891810a86335c77b8f398b16163c28045c58eb6450c1e883eb1e7246042a185c51e7b3ca418d4f3b85760c6a79ccd8312dd3ca62cc85a30a013c9e3ad896f1e4b35fc3884993932614444cc49c389c613741cb89c29e330acc1ab4c3d88c22bfa4c6c917187a263277dc1eb19f5390e08a85870dda21f44358955070e21dc72184468b0f22a41c3844708b6107446f444585b60b5c2c38581088a133c2e34c7b883a31ec5bd4ef78bb2197477d45c58b8a117420e8ef68b8b1714787d117121d3bee4d2855113313bde4c68551130d3bae0f588709dd30af48a34e4388b214aa59ec1eb149522be21f874a87f30e2440483f904aa1f4235ec11507a22314457808d0d7a2e22457c8af1679338e1bd8ce293cf07ac16d49919afe0fa24aac4c10aa214b2457c8af13ce07ac7214259811a0962430c861132225541c4808d07f13b9e02a80a08b8b143c2e24edb855a3aea769c1151da30b5c2c384449d97098c13281fb01be0282763c43909153b0622e89ba9d7b0dd41f44ebb83fa098a757c3230bd93a1620082ad04c939e6041911508a2114c1b78119006939d62d68cd69ce706b42574e71835a205a736c5190a362c92467c395119d1d3e004874e9c9b11745bd4e43857a0b62717c10905ad389e6998b7e9bef0ab41344ded8b76374619185ea9b8b00c4010812a9b1b072c0be4d8b81d205f26bfc37d1afd361e074842a9b0717646494d7f86de136a6b9c5190b9535962618d409ac306bc0ba4ceb855233aa5aecb5d16c5356e2d48cd69aaf11cc2ea4d418b7e14025aec54d16b92d7e2a3855116bd34f62338af69a6710bc65e4d178a8a2d8263dc11518f5344e2eb85de9a1f161416b4d058a9a457267dc11505b51b3600486cc99eb0e1c3a54ceb83fa09a239fc0090e7d333e28d8cd29927)) (q (ReplayFast.packedGroup 6 0xb2e449897d0595224e1658a411f891b0e28e8519114d0b2e52083f90b5a24bc4498a15063616942cc82cb08a6114408f83810632082418390510d86236c73c90d5091e235c47981eb1339235e1ec8981190a235a449c5d907f216b4497897b1306224a4c2c10905b5260e18d85a508a2233c1c6874f1f8e3dfa4bdc92f07f2176432e85411223244418d492f87f203142378a41125d258e05e80bb067908c61438230929f268443289490ade269249fc8f318f62672488c5a51207101c22848db916207ac4ab48d38472013c11948798a222fb2439c3d9166d21b60e0865785fe26da1fcc65706360b141fc82bb10f224421fcc94f06360b142c88657127e285446983f9222607ac4398753222e0e2443643f992060e241fc875310b90fe61fc88da91a7164450a88d2929f195c88b89bb13f124fe32b88dd1ae6195a485cacd05c9237666d85c891b30e2459b46578636195c16282bb12ee31e45a846578cae03142ec865d0a82237416282cd224203142cc81b9234e0c62469c2c5059a1694848848e914b006c09583248caf195c162848911b2242c45288d291b30b144b948a5885e229232bc0c5058a236432b897b127e253c4b1497b92d622f40f58cf503d6292c4ea49638ea60e1c44f493fa26224f246cc2c511b1242e06286578bb219742cc85a50916123c202865702f915be28d85470add22962208387114923760e0908c919b16ec50348bf86020d62457c30506bd22861c3851119a1223617f8358883f10bc5a84191883e0322062c0c50322223243ac2bd159e445a384c10908a506460c88f3b018a44744ff41919e762794062c19106360b14062898914322372062c191063616940628a9f0e121164228838110ea321423688a090eb0c6c3848a9f03220b14236893e8e131c2406284bf03220c6c15d85a505b222fa384c31b058a06444c18a9e818b22bc3848985032244f448588b510ea23342db842f0189242e21f89ee915f261425f819106360b1415d890b12ba16dc89e922312f51c264c28f590323064438488af13ea11a459248af86361c244b188af057621e616a81eb10f122be4b18709032223cc457831b0b4a2aca4b1c70906360b140c889111339122624489629223445c4884c8583d61d2a567c4591c5e114a4a7c2bb111d1c265678709153e12fc18d82bb0b4a0b64235894e959f2a7c18d82c508d63f12384c709153e0c6c15d888f159e253a384ca9f06360b14599895913761c2254fc19111922a7c4c284bf06360aec2d282d8953f0c6c1628a9e8bcb13242f2443f83d610fa4f7cb3d13dd2ede265902496730e3422a4879a22e21e2599c45f12b12b3e22e88b2956707ac16d82d5021216148b58454915f26144578ec115652b360f881ff00692ace4c288af1a7a26ea457cab313091c263849117115e21f2559cfe508ba172c28e8ab1a22e27824f3c33d05160a1c282498593ce26140c888c8930b2614520831b057616940c88ab1111e06444ce8915097e16ec65e922313012ac615d888f13492a7e0c88976942f292c4fb49e79e7627960c88b8c915f07ac4f388af222521ce88b887291b7236c7f0456f990a15bc1288aa2930b06445a84983a22e242a4bed11303d6253e88b8870887f1d2c21f82da925f25dc5038b3d119123664ac88d903d622ca46cca4b13d5224e2a085de8bdf16ec5c241918bde0644446cf3b16f517be0c888bf032229044b681eb149627f22bfc45906310bde04182f683233cec0c88b891e76064489e8b8f22ca2edc5b785d90afe17a42a38b33088a2e2a0c8c191111a44f42f78e27118917be2ec88930bde15fc46c8445115a2cf44f248d9918e2cf45024893917a2cf44fd488d8322224c46545e183d61dca0c8c5e10bb22234520913d1f6623642228973125e0644617897c925f15fc4a748d9a2c617a44b9854712e9223652089788fa3124c2f646bd80b219622f0cf3b227a1af42f087d116de2e3c8ba8b328fa32b6456f8ab30afe2b322f0c6bd130a17843e8888d22ea232c4bc889383d64162446c7d122e62ce23e8cacb155e15fc56245e1930a1af489e85e11ef623644c181eb1496285a2f0c92f15622b3c44981eb097e1f4444685e0930b1af44c28a9f22510fe61ec83f8953f0b1454f917322eb1254681857f140545ce24a8d0313c92a7e59c8b9d11960f641fc8a9f16a545c60d98cb6a253261489e8b791ef706cc65b89fa930b261435e8aaf22522adc0908f7aa253117c8944985a27a2af22f7c4950a8e26142f7516d82260b6a8b5c38109a945a624a8b74a2cb16ec4ff51638b76241a8b0c49515791af618d859906320c6c16282cb0b4a17642228f3b08e6233c10486bd227f02ec21546bd8d7a02f489682b7050e0a0c11a4f7b82f63dec0cd82b6a27b1b5465ec48b197a129289cc1a706912a9e28d8f26953f048454f4aa3897e14ba4a2c06f0191223e0f582d4911b0e141fa874b07a207ac4478c5b112517865538aa3125622344de843103d61782452c9db114a2cf44a25131870e1d4a895c1130dd944a61c48752a24305ec0be8053025544262348af6a207118c57f510188d22bea87fc463127d435e082813ca1930c741d750a78402137a103c11d040e0ba2851c01f005e04aa848c3e9004204ac7ed508d860a26da822c4f1208a454a845c5471a2d42160898c1ca103) (q (ReplayFast.packedGroup 6 0x16c0bc40b9818e158a004c5ab0a6a00241008a6e8013009c20e8027072e14d445c80b90726330427184db03d2168422a81190186002401a40c38102020c20740b9804e0bbc1cb847b020a0094034806b0172030c09581cb0e7e1d3c61e8dd6820b11ec0138a1505de0e5c29a88b9020a1d4426d85a1098a073c0c78c8b07c200d476384a5018e06842b38307066e430c86d9093219a42ec1df8ff3061a06dc52b8a5d0aa243721f0c083091d063e29a8027020a136c2628a1508f60bbc7b983651916063a152c5091add063e24f8307066e430c86d90bb1cae43641e68a191561041601382ef072e14d445c81050986135c183818f017a0a94524418f860e086c37582b50465041608280270a6a22e41cb82ef071e236c21c83fd091d041629a84dd03d2285422e8a150a6a22e426e8027072e0bbc1c788db01da11ec0b3810509ca127c18383371fe6424c86c90bb0cfe189c6748d7b20ce087411084872156395c86a806101aa063a082c5351172009c1cb82ef071e236c23d85ab020a009c1c78a150a6a22e41cb82ef11b603b423d83f102ce14d445c8569060e0cdc7f990931f6a42ec13b867f0c4e470c30a82f320ce086c24381cf05120f82082c105020617020dbc307066e086c7f9909321763ed40db906688bb3f2c4c491c508b9170618385c11abe169a46dc0351dfe020405b80bf11b5063e209818e95632ac45d1456f8b2e166408343978a6a0e5c7e642ef8a6a16ac519914b0bbe136c20483fd072605f4001856f05dd285601385ab1429009e29a85ab004e07f4537ca6f09b9367e06c80a2998313141c884da937f07044db458789c61374262839c804f14d42d58027137e360c2c38e270af6156c2118cc110c244b42ef817d1b3e004a713c5350b0e13c40f480270ea20e446c188b91c4e3c14004894e9e0b02dc2134e278b0e1d44013844f1b063f6a2c3c9bf0a6a16ac51e85df0b0e1c5a6c1c53507323f324dfc0270a6a26fc3a884f1072208742bb8fc89a7b11ac23687489853464c0014a5988da1d124dfc9bf045608a40098f4c937f0a9415a82b3004e14d427184dd0732131c10d86eb860e44b411b40278a6a009c3214371817e12920afc4a70971009e0af8535004e18fc2bd8d8310c245141b885ab1dfe02ac3438337060e000c11c823b03ba0a2426b82cf0ace13ec2d3468783820602013c2b518520a940af91450dd6080c1ce802d004e3bfc44b817882bf451429a83711b0616ac69e8f05066e1a1c0f484d703e6296416780030b4e16c464589f51c4e26fc0af46878b5614d478284dd0b36168c2ca868700a20c1c11d4f05884e06f406f817c9a7b45146c185ab0dd6080c0f9822b043a08a41ce82cf00260db431985c10aee1412375c2b3054a14d42d584f109ba166c2d18595098e1a1c10d80510dd526fe4dd8d3d12ed057e2e4815e8dd70c1c11b46cd9efe26fa004c6cd0012292c37549e5873227924dfc9bf00693bfe02d812a98f731ec5794ef3817a109a771c3eb00050c5612083149a3734547068d1b1b9d100e23f840307ad3b0612883469d0f14d426e4c95a0fe325481c4e79a12642ac1298f0488cf020c2334e2f83460c5a713c53506e22184248486790ce421c77f82552099219e433825104ae3bca433cee304a641021f7c3230642219a024c47f000601241f74917863e245a70ac0bb084d2f4e676857a94cf414478282572155295602e84da880723e4129840290e72ddc4398b9a88cf0dbc01a445d88ba29542308a6688bb1174233415f96da057c5e94dd79be23d146eb81471e3d37c65e48df1029a3e625e4c141028638520afcb2d168a057c5e44d738e2e000a69ec2d5238a0af44dc4cf5975e2dda66dc0bb094d330620e8a60997b40c474381471f9d32160bd8199020d2aa655488fa85f716ec17d4c7b95420c7c51b4b5986420d224dfc1191f5123fe47f89be87c3437486d9093219a43541b384e90a520f8250cca19161f0c845294acf86da2a7a528c46b1f09119e2338a50933b249c120899c95532fd41208aa0954f13742d184c5098e0ba408bc11700692a7e16382c9006927961c889e48c7f015c31f445b9152237c22d88ba947b177c2bd9157000528668b08aa893eb123c24f49ef8512086a4f2c121130526fe526832713992626587910116b1260e66082e9058e00d24beca990aa22a4a4bdc12105d5253e88a80350232114a49fc321064626b2497c32114c9246685d90ab06864052488c3210621117e22f9108920728f419389be91ff0c8c19089b8820303fc08085a6919b16cc46648db839605e246bc09902f922ce47f83271231229e0d1833c8cf30cc433c443f887e03140e0831b02fa16442058cd68d87236c5a6457f96a2118c584443f818a107421f857f119616cc36185c68aff0b2c21f8a4108da274c59e893c8adf00a445244899166118444f443f948210fc49f848911f6226c47b904910f5122649f894f11ae2cf451a856f13bd10fe16584590bb2197421f857f0b2e240a21fc43f059624bc459443f8bb21974165845912222904165848911b6122421f84631279122624488a715ed24be231889e91b7118c58248a7969e15bc5a943f99376445c50442cb8596176406283f90b5a177c45385410382108c66648d7965a23ec5538bf6914f176406285ad0bbe0704449c40b02f9) (ReplayFast.packedGroup 6 0x1f2c37e8db71ad21cda6dbc3231c9d35a615b880f0f09061e15b8186853b37e47208619053a1ed23d0c6c10f82090438e46b59b6e386412b8e3887a71e8435a83d31ad20f8405f84a69b230c347304d69818202fc2d283dd1c0238f473083171ad10f4e700808307a535a6186871e8d6b16fc8a985bf185e0c0c35a84e51c0238f406080bf003600ac718850703aa35ec2d18639242e364470f8209049e0c6c30e8d689b2338f40ea8e01010236f406080bf04aa364430e83091ad11ad671e80810446087c72382611c3e094435a47a19e421e0a3b3c02d00361d9c1d183d918d61e821e9c48d07a61e82790c0c10056159c10d8ecf9cfe13ac7184e779c7a020c73b8e7f0a521f0c6b287b6938714ec4e142cf806600c41674ec3803e44b273dc5390cb9392e0fc82629ba7374c4b34e2381c2013a702c8050f0937962d485ad08ed378608787e29ba70e244ab45858b0a0b526e4c1c1097136ce1e58d849007037c20488029b3f17742bd4d9b8b5216b46454d998b5616b431d4d1f8b5616a42d68b5b16d2146c57d4ca1906a044c3f64c218b760c9c2f54c17a0d23ee417990bc95cf0bfc78c4ab1860a203a52bc31f23520d1a32fc01f0cbd291e0fe853d09b927261c98450911b16b4689404b8096367a420c05514c1194e6b9836f0005121e02d845086230c9c160831081ef14f424340af8ca602bc07b46638a76138a329c16f01ed18c685b84ef20c518be5738a47064e2722316c0cd00e5183e23783188bef112483d910509e6443a224c44920f213a483e444989de13ac88340fd81fa3a8a11ecea71e6605ac7a240fd9e8205ac79740f79d9e05a476140af82da3f4a00bc1a7010a05f400b40418516158a00bc0ab002e113c020832b034e328407e8341095216b4057824f0bbe14fc22480f7047906d60da85f70ca511260678043011e183c2fb81b5030a3812195cd1f02a6051c7da40af815e010400b844f015616b419540af8082005c22780fd01560d04254823f015e069c1af81a70156005c22780411942016c2d682e3024a00bc3318f04847f08fc0a981471f5508fe11f8de48657069c650888c815f02bc11ec23d02a6295a057c0cf004618a430780af0bee06d211fc1491c9508f671181491bc10736017812481ef016c17184d91f3102461c885408083069c00b844f24d212e200bc0ab034e07340a78017097221046eb4017896211240e680cf015603f425483410282366400b8df3031606d431791a11bba37cc5588c1701ed005e3358449039a033c05580fd008212a41a08d9900f2305c00b8185036a18bc31691a10c1a2ac41958091011e08fc1e98067047a18221e9ce7b090639da11fc3d31d02105c73b423d847e39042418e3e802f033c05581cd1b32010407e8079068212a47038e011c06062c0338367036a18c4317862d0c1a30840478f7d002e08f46fc4d99829a073607e80850d0e073440e449b828e3c820e6c66b034e033c05580850d0e03f41a084a91b9206140da862d039a36646e98d9b09721db47bc845908de447c7ba84130935366e25881531eed36661a080cf01fa12a40558dc9030a06d431791a11f0236cc079816108fa447c79a84b11b32366a7c0c341019e03f425480ab1b9206140da862f234221043b6911f1e6a05847bec0ed02793cd679a83c71bb2120c6ea4f359f02120c7be48418962068422984350275126e24188411376126a6e4c66b1fc103f66e480fd1f9a19ac0b5816f1e6937267e680ab02d605bc6e4429984a609b414c4fcd889e02ac0b58fcd1f9d3f866e48f359e5e0f1c79a4fcf834e16b4055816b07aa22341ad4f99873e00c4092488d8bbe101c7e240fd834e03f44468f99089e05ac0558fcda3d238127e4c3010ba93f163418f9b81d610a27c4c4ef000903f67cc844f0156016c0b58167024a03f4702ce0502a605246ee4e059c0a051c7c44f999f36114c22c8f991f6f17247d4c5b713a53e8e05d84289f3702ac0b7816b089237240a98f329f3305bc0b580ab034e2c2423784b91f323c527acc01d1eb13e660d091e09e2b3c540a38dc89f0b017401a83911e09091e0e98251048d03d613a80f486733a6c74a83391d313dee464808d166d3d66018839e8c6700cc01882cf0c65201e8f0813d0176148e00e912c868b13ac67b86410c02148a007c807075a003c00a8344908f06cc0d688128af315e456b81ad103515e60d981ab108d0bf629a8a3280cb018c03282fc81eb03d42bc4f3b8a72098a78fc28905453c1602e82089c4f0c0c100903f05c922d62358465116935be28991589abf03840e34d4185663fdc2bd84e30ace33b414482351a1701448964c61855e0d6a61ec4f309d6434204ac3670822019c03f818d03b6498c09892170c1a0f7c92d815b01292bc60308af0956303c40c2816094df0394258842694af051c7d14a19a0ce0bcc85d4a15828605347cd49899f6e342c72c4313857e0c4a46dc1430282385a3e2c2bf0b111dde160831f05f11d3e29c82af0af5112e2d685a708960ba239fc09d0f891bae29a8fcc8cff03443bb41f58a7a07d2099c063026501d612180748c2b35041a645c1855a07e411d44d780b64514093448783fa13c222ec5ad08ee3572221c4b1063110be02d839c872f10bc087844285df130c63041b79ec6395c0a18fb4831f12548a7410580ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c28c871c888702fc05b8443038a020c24785a50636030405f833f0539061e1a881868887110c0e08c8f09261e443778d030e51110e05f802918d602dc0e5813311490fce63580810052006c1d3c17d024d04c65208784819b0ab4104407784aa094c7a54011802200b489a40398a720ab42bd4011819a04c452080c1017e00ac10d8133066a004438f87010e260c0c39183d30c6100460988133019a004403880390e6e01dc3974133948232ba01cc0cd02620044038834100721e3c03bc0c1017e290419a802b0436020c1818237032e07e41d391530266129c2b385f700ee41cc24180950d6d00e606080bf026229041a08335019a00ac10d801100e21eec3798303063e08dc01c81f90d7609043db40cd826203340f6c3031919065e0cb87390dd1065e1e9831f0dfd00e60408038819b13940988a410022020438f86fd03da141479483f30f0a1b140cb8737063e1f0c12080399dda00e40668083213a200484d43f3810207e40978245844609820f6c01102621bf4520871f09ca0b4406080bf010602042a183f3049e32b40fc82050e6e0cd413082670f660c7c156853f0f921f0c28d844303da091455144438f66020c0408f0d1dbe1d9c2678f0a83db033401c862d0c0a17cc0f690551002415a1f9c6fd0e3e1b143e18c9b0f950f760408c5686cf40340a38fac82c3050c7ad413180221e3c0b0813106ce02fc014813b016e006c09281c500e20f740a1814d1f050f7678a8f2287a70c8419186e6874f3fd42778fe6826304c41b3cc5f02c2069c7e387070e522d643c8413182c202fc05b81c50261058606080bf0ba20a742cc83dc8263030405f80b706ce1a6466c8c6b074e04c40418143029a28547cb8f95090605821d3c07102a237c21b3c01b005204940418081074e03cc14683670e520304040802b03563a4c066803910021394277821b1e6d0e9e34686ed0d1d0d9e05f8029060a04ec68a4161878e1d1a098c0bf18d611bc25040958e1609043ce408784821c2c1ec870480ef01dc27584e920b901de85284ef20c1010e2778e7e8023004406080770086021c11582251fee0582043c4c3148e04c41b380c1016e0ae40438ff7043a02521b3c4c3018202fc15b83dd0b320acc7e04131898604c4523878482c3158c28241318986030405f8335148e021e06080b705723fdc11484430dfa1cdc6db87ca80870d9c0b08197002201dc04380c10ace04c40218e7682c300442d580b701820d9c03b81611dee0ae20b0c01100ee0d9c043878502c20c6a1b3c0110a7a01dc04380c1017e02046758a47055a168c18d83350262112439740878102021c29e8ceb148e08bc1b34087845608bc06080b7010e0ae429a84dd06cf168c2ca836722a6030405f83350056086c37e87370e3e1eec18f863086cf030405f833d062d021e6b482b30f0a0c7418d903f0f961eec68287c880ef021c03b40fd9a8e3c0a079cd4501f901de0798077018202fc19e83dd02c304c42cc85d10f7503ce03b80110b56030405f84c306e2065c1ee85991dee3f0204ac0c1017e06541ee408b8d6a022c6da82511b71022e12982551c3501de0088083010201dc1e980870bf21a2437e87c30e6e0adc61f871f07e60c7c6ff8e3b1b76398c7228de90486090412280d108220d9c0c680f3012a0e9c2fd83d9235e022c0b045f98022021c1e985f9088604c439745f98022021c06084430ace04c4224849d8a6a15ea098c0c10ace00ac10d81311d9d112606085670f721efc37987b70a8e0c8c7354443818235941f285350ac5010e02181310f6d0fce71e8d911c0104c6277813087cb130c2df85071e8613c21efc1e923890f4e04082b718ba1e121b8c08118b90a760c38d688023021c0084197818202fc3c28334832b16645ec416d84a23a6a0b1ce95099e3a82099c0830b2e123a043c0b7003644b2008c011010d04c60608567018200ac10d80831c6604c471b84e90f6d021e3c187450a221df2021cc3f018200ac10d85670086021c09884ef0de61efc1938712826338a42948e36810f38ec2948e6a80870304015821b0106398c6f78e3308920bcc3794011802202fc4f38c2f0f1d00461e980670106020403b802d0036010c61f81950266065c0b68ddd1b5e378c6f98def0906105c1b3801107be0fc41f9839f1bd5004613b8483061a19bc33681310c9646bc0ed87b502c6021c008861c82db323461f819509ca0204014829d1b86381c720830d04ee0dc433092172342300c6028e2502ce05b48998dd886e3020c740836708220eca14ec1930b7e1394041802d0036105c14e8e031c7e0c3413b837107660d8c73783a118d6183c3ba4371810638fc0408dbf082e019c03b866123e2485c8fa8c0301a238841148e48853b139404086190cc2468414e83711b620c3407987b4853b186433285f9226e105c0c98df901e6120c673829d064e12721b8c4e50c3247c420b819300ce030403b8277011247d40688dfb0446493c282419589ca020c04080771b76398c6ff8e3b026637a40448e66826716fc22183708113063407983670822120c0ca861907ca19848d088e30f6a05841ef8243048a02240458132808736f43e584e507a61bf40c3873706460c1c0418e6306ce104471d80811b760b441d986610cce17cc8c18d7b1c5a087c1118e1d0fb2010c0e981ec9b7b) (ReplayFast.packedGroup 6 0x4cc11e851302e60804177853b05d216941f0869d0d6e1cac3aa808d0c6105be043802702de29043858c5f02661a441e98700810f05bc04381970022290438e851f0e05021e0c38197004e004406080b701020c240b8817902de08140998087047a0ae4149851f04021cf435787a90d2905be0cb834b0395021e013808102e205e40c382050266021c351868b0d2636ac3474087818205c409980bf0612061c01382050022065c11e851302e60bbc19a84c3214e0e0429d847d18a205bc61b85fb010e0c7c37a4173810205e435087b718fe1aea0b8c197004e02040b8817302fa1a920b9c1710696009c00880810052006c28f83a7010205cc0be868c82e7048434a417182120c240c38197002200a400d816702b60494093820505260f6c289915502e60a4c23e8171035a0f74099837087bb081435d86b90d5a130c00b90a687b71b043d083dd0ec90a4e29d829282e306ac0b84187832e0f6c520844900221df428c81870d4a04cc2fb81ab06920c7c37b43db832e0d2c00886e10a321b6a11ec08102f21a943d08c50832f009c62f823d032e0d2c0088c6b0da611944dd86e4832f009c11e83f3148204cc1ed81970d350f4e0138a410266065e1f980c1017e0cd461b83d30e460fcc06080bf066a065c61b43db82661a4c6288a410e0218642fc82410e610dc6398872b0e4a1284380423d804e08f41ed83710abe186452085f90cae1cc439587250e5a14cc38045f98cae1ab22afc027047a0f6c1b88a410106186430e85f9115a1afc35b855f0d5517e631687550e0a17e40ad81ab1fa118b6040808d0c6218b438d81ab02b63ae2318c081012a06ac766462d811a020c04083d903563b5230ec69d0d221a7c34b86a30a661a2a30cc0810a72311a2afc15b03560f647ec44a184820f721b8c23d0696009c014801b06e10f6e11e834b004e00a400d83db06e304941b843db8a6a08f410283db09421a5c35183d90106081434586a314821a4412080b7003644b434a8e3f079a0fd2250ca410106128445686bf0d560f640ad8cbf188112865208083010212842fc808d0abe1c6c1ec8c531881157e0ad82410abe31022fcc70504821d82250ca4107ba1c140ad8cb118810f760418081011a3bc475f83d902b61c6a1edca4101021a743aa86b7011a02546228c40810f290404383dc86e31b5c34686d10dbe0f640b7423d8696009c00885c3010200a400d841d0a6e0dc434681250db211ac11e83db0db60a4c23d43db8696004428e86ce86e3004420e83711a7a0f6c739869487b7004420e83711a7a009c2e185170a3a0f6c739869e87b714dc20e80810052006c149812708f608f414686a0847b0f6c11e437180221d2428b851d0f4e1e94146c2011fed05be0418081051a0dc47ec816f1d91110e0f4867a86e3020c040828d1e610d2e008834b030e1b8c086869a869b0434371434b94b20042149c3930185061e62f8027804e1e240c384430022146428f85130efa1d343a384c31a1e0e041c985f90e81072e0e58010830f009c2508011030e072e370851f0d9d061e05f80b7030e0714639802703960b5c15d82bf063611220e5c011004e061c22181a703960d2c14987250eca144c3ae84c3148e0e2c456429380220f6439887c10a261edc1a684c30526291c35f434b80221cac3cf85130f32130c523838b0d6d072e0c381cb05ae0af437a41cb804e1e240088027094202dc0d385c30182020c28981cb069a1cbc2618a4705720c1c85441cb8ad62f2a0c3c1cb03820d2c0c3802700220dc428f810d0d290dc608686a4830f006c01484a10396070409284430106061c7958f531ec20dc41a982b71eb60c34385870507b21c6a1b8c0811d3a020c7b08f531eae0dc412986bf0d6e0f761ec88ac8697006c01484a10396070409280270886020c1a5879f0d4a04340c38f2b1ec2120c8928f648697072c0e08443034e004428c869f0f2a043416b915505760c6c38741cb834e00440e583dd0a320d2c3d243dd804e00443d5846b222e1bda0e5c0bf016e072c1ee80810a7a33aa1eec0bf016e071c06280bf016e1e140e5434b88d612ba013c0bf016e009c0e581c7100a1e14066c8050189009e250861907ba107405f80b7038a009c066861d051e110c0d3801b1fb604241a582b70c5a192c31886a68c97020c1a6872b0e5a1ab4380873103d6318a1a5c619063a0f7414781a706961ca230ec0810cf5033600d802b01990f7601384a1003600ac30e83dd0411187630c84a10022170c183861c8c6318c436586c906920c84372463185ae0afc16d81eb0e1d18b63688a970e09187600d80b71491186601384a1016e006c015880504120acc70282b706a22922013c5ab0a6a009c4028cd70f09009e05f80b7038a107425080110b86009a2fdc72b0e4e17e623287528943030405f802d0b5e290409984a10bf214d419d8d730bbd17e622180bf016e04cc0e283250242042400885f90a3a1d0409980bf016e07141928109002211944d344a1888604cc05f80b7038a0c940848121002212842fc85190f3e492c3b845f98f2a492c3b745f780221cb428c87348943110c05f80b702660714192812102120044250872b24961c9a250c133017e02dc0e283250212048410281a7002217e42fb84a08bf31dc41c586b08bef11941c588dc894331a492344498022)) (q (ReplayFast.packedGroup 6 0xd1432d40079d56004403480e5001e032409b828f000e3a4c00a828905163a5c74c8e9f068619bc74a8339048e01d41798660816b0ddc22a407b9b5a058c031c0d31d2604dc74d800f1d3a0d548d38c10806f0f3405a40258326092c74740159d22005401b8e9a802b005475680250052017e007828515d900de1358137002a3ab410a8e9702c63a3c0c686711d4600dc076803105163a7c74c82f3061a07bc13f8165082211f43888ea4802b085474b81631d1e06343388ea3006e13cc20c801500be3a6c09b829f05e6084c74f405f802a19c475182151d2e13cc0b18e8f0c0a3a6200ac19f0ce23a8c20c82151d2e13cc0b18e8f031a01ec031803723de076c8c1866900be00541d9429f8ce23a8c20c81631d1e063401b807b042a3a5c2798328842b00bc10a829f026e3a6c1b1c28104350a7e10a829f02c63a3c0c6807b0ce23a8c01b83631d5a3a741138eab1b5a13a41b54363842a00bc4f7429f8ce23a8c017841913de3ab2135c1631d1e0094014800f04d509fe0b18e8f00f6063407680370be1085633881631d1e0094014800f042a0a24135c0ef019108562b78f290a021684083421385063a6c74c81370d1500360068e9680030004194420f853e3a5a0f7c62719d20754179820e833f0094014800f09d9058e00791e081f713dc27f85a681df03a407280cb9d26051c6d64037806e032c756827306c5032e01b826b004a00a400780c91d3209b474d80ef01961a5a077c2b50ac100de34a8e96801f00dc74d800f0d1e36b201bc0bb033e3a5c1378eab001e36b4055912d009e058c01080371d2a074407781770c7217cc1a281ee81df139427791231d45003e755800f01a63a4c06a8e9b017603bc07d8ead096e05b62bb842a801f05b40cf8e970306084c75184ef078e003c13d82151d3d084e0cf8e9702da060c2938ea500fe085474f82131d1e09e689a8271806204f2109c27b05e60ca40cec4e5077105b60b68ea9082e3a8c209852482db06840ce816c833f060c0cf8e93000e06740cd8dad1d223aa474f80ef00f63ab474e8223043e3aac74d8e9501aa09c4109419f875a060c0a380ef01a63a3c7568e9d033e068410f82231d3e3a447548eab1d2a3a6c138807b042700f42a58ea3078e105c578413781ae035474980071b5903ee7538c1102a6066474940ef882a3aac07d8e9704fa13ac13c8e8f028e3a4c0ce819b01de3aa474f82f3042618f489b813684f309f40c181991d26034c259837081f701840c1827f01f608547478e9f03323a44749807b01a6182474e864d04f1105620c84151d4614962938ea489670f1c1e680b51d4509fe13f819b1d26051c1d6c00d1b5909fe006827f00f63a4213fcdad1d3e09fc0c181471d3a3a4c111821f033a3a6c7558e951d5203542b5803d0836179c6728af10bfe0f1c1e685591d463a8427283b686c70a7c74d434584a23a6214fc2231d3909e61118e9b068615ac14f42158336067c0b6ce93028e3a3a07dc2791d3102d63358ea0800f001c006c2271d39001e75580e11d2e14940038ea3225e013c74c8021006e3a540b181d502d9001e0038ea709663aa42928ea11d2e3aac27783bf06c6105c1d68667230635ec74c40079d323a5c75586011d4613bc1a280ab1d420f2400880e100d202d4063828b1d3e003417980fb0c8219a400340b59d2e075413a87f1016a066c7478e9f1d220bcc94982148c033a5c74c81d51d5602ac070804f225a3a540b18021006e05b60e784e51af618e42f98e9d03de08bc0b6434581563aac74b8ead1d421a743008ea7079219bc1a246019d5a1a747558e9709d6388c74a816319ee190430084b70a42170c23c469d9d5615ac34843459d2a058c1a2469b879a18860e7836d1d411816135828105063a5c74f81d505e6085610a862119cd032e06580e51b59032e0e981e909fa3a8c75584e5019600f41e380731002181475280eb0be63a6c12881ef0d12058a34bce9d043e3a5234ac2751d310de61bc9134896730e407084b314de10ac22284788d2713bc75546919d361a3e1178e9c8537094414d468d8a4e3a8a345c07d1b291a261fe8bcc86e313ac00083708cdf08b474e400da3c23a3a000c001001a1aa2336c19d0ccb12d4252466182763a3a325c21f1d39092e0c191e0836b092c0c4c343031206d2318c537199918be16088f08c5b14e41568e4a815f02bc363461d8c5e2a5418f8a2e8c33289c56f831f151917ee2fd89c7064e29122fdc323064226ca2fcc62f06460c844da43ef90fe0fbc43e831f111517de151823a8abf4054706814b1f1d14ce47f8c7a894327141938a4288b7052c0a881531e2d1126224825504a23ad2224ceb104a63e821f0c8b508b50f761ee87d302261f321eec10d021e21621edcd4f1ca10f4e6d48d9309e634621d1c05d07450e9e02d812c86e309f4440434b869613ac2778d96869734742748d10866b015c6cc42ef905e044c3f4423d8226043c3f741cb86420c8c4d8419793f229b418f8aba830f29e4504831f159505ce19389d282e316e42dd89d882df0acc11d408783d64712013c121064900460088081004e0d2c0cb8187010e05bc0b886d70dc21b7c1f9851302f21b7434684c318a2291c12086a682e3021c0cb8027002205c41f9879f0a3e1d1a0b8c187040a05bc1848087032e009c008808102f2) (ReplayFast.packedGroup 6 0x221a350c14702822ff234fc5a508a51a7609084548d37382c7c6814b20111a5e04588670296092a022c60f08de0112051c0a302f11a5629e87188d2707a426a4691a1f641dc27790ec8d1f0c7c76090f88d1b027429f82688d1714f432e468594323ed233bc12108aa16941734671837a235a337c05b20b519a61a290fa803314ec00c4667a1f643c429490a08ccb2a7428d8a5a8cc328445ef8e6d17e5085610a895f0706254232dcfb312d919462d68c8b1b4519361288edc89e314ec278464b8482096219dc0bf14820cea322d11508a910e62eb85a7087210dc01a45f78b4217da2f9c44f025105860b08e4e86170c2c2f9880c8217042c44c4641a1be30f4834407780ee000231ec3371efe0c6a1aac0eb08550d161aa83448c7316942198435159a221a318ca511612189e2348b828c4316642d185028c372ccc87f895c8c3319fc8e492048c132c3c52e415b82b648fa303c1fd055a3fa440182688c0b05246e3423d847a20dc08689688c0700a4092430b861617ce2f9860310350e9e8a283a68c070c9c3f946019096146c42945ff9942043c08689668bfb0c8c19088fc8bf7245c49445f7820e17922f9c321063e1ffa2f8c2bf18f1179e7a388db1f3916ce0d78b5882d305a45ac457f8bf61862189c321062515e62db85b3141115be074805e8533034414c45618a6a350221fc4cd087d0b2e26682ca82db03ac0b6401581d60052066c2ed01990bde1578f3a8517164c2cd855d0a0e175c8a18041000502560cd80e90bae0a2c17b876300be00446ce8cc5224a369424185d92326353447c80951a6d157e00e86448ab305145e44557865215fa2a7c53d1db502d61b680b48a9717dc11c452580b24542047c0d117fe023a27fc11f0232179227bc50f163513b629c871889670ecc062445f8a9a15b2224c2b1037a0d7a20cc5bf09e2087c67f441788de114a20ac67713950f8e29f8718876b16fc26184f11e8639321d9c53f19ad0ec62d58d28875b11bc54d43a587261d420c4c0d703110dc629e82a91d750dae0ea831686cf425c7848253215d0d561aa8bed0aa22fca1aac5470a9a2faa1a2cbf117ee15145fa434386ce393a19cd01b1f76051c72e432b804244d2039c54d00e50ca6236830d88ca2bda179c45f22062d1a177c44f0499092e12584491d650b7602d844f228a04aa14fd0031f4a051c71541d5850e086a07ac1d501e90a6e23785d4850b08742bd427f864e222213ec58509a509ee153835a8313062430d42778a361464596427585620d7a135c10d02262042037c06f159d093602d8dc50741092e04284491f3e095c7d34249810a094c64a4247805e00cc7eb89c3074108564a0821392720e2449d421185c6302206dc2ef021e04344b040a581b60292107c27704f640020fdc31f064e2ab20f7c17d00a605ea0edc5391119074681f82e6836f0b2409e419f8b5e454c16e85a6833b15e40e49014832724fc4e04007800e1ec40c9851d0a2e2f5a0c9c7b117c613343d88878831b14e431841778a7207ec6fb416589be168c1744163872a11520aec1ab069104de0188021024903be077810f02261faa077c833021a2592076c0ed105604344ad40ed821e044c3f240cb88020faa012c0251e023b941288ef48167214c08689a0816306dc0588f1b02a2379a058c14b028a373a03dc2af06ad01e603c826d04a645ba03ac5390a7e10a2039c50d0ad901b613a868a80d70cac2af406982122a5a031c38107a21cfa030c635081d017e1458c1a806f04a468d4025804a422412a904e804b095c1299042802b0a14342400f88021d7c53040078eb21ebc3c38b288003058c74780ef0001001616282e8800300540028ea3000200dc74b826f000e36b409b80611d563a6403e800f23ea1a2c47784e50faa1882007c05f000a3a8c037800f1d560044064828b004a3a7a02fc0051d46067402f8ea51d5a018c74c8529006e3a5c0ea8015000209bc6bd86390c82485c4718607049a155c2b4842907e20f8c0ae8e9080c7005400080371d2e09bc09b80630d163a62031c005033a3a8a02fc0050d1900560038dad02c630440b18e8f000a3a8c03780071b5a003c20a8ead002a3aa42098ea5237a0e940a3855b04223a4a00ac1631d1e001c33680ca800b00540078005016204ec02f4005800e36b40008137006e3a5c1378693000a3aaa02fc001006e3a5c13780071b5a04dc0078e8f00be13947558005082e3aa433280ca80bf3a3c00080371d2e09bc0038dad1d5613bc3c0854f0bfa3a9475480cb096a3a646bd91a50c061f5475083fd084d00de02f8e9905123ab40008137000e36b4755856b0c963a5412480370a52194475288ef0d121f54750405f80da3aac0078011019100de136829a8003000474d400d87fa10a2000ceab041e0004008800f09d613bc7568ea3050a2512000c0071b5a0004035806d00de018c74b8ea3078e3a741148e9503a200f40398603233a46940bb80b3076100060068ead0022001c6d6800f00be01a474b850504fa032403d82831d3e00dc0b18e8f03260bcc20a8000806f001c01b8dac80d3004400783b480bf083c0068ead000e36b413e8e9900f635ec8d2860300be3a8c20c800480bf001c6d6869b000e36b4039803f0c4100161e38004801b004402f40078d2219bc0038ead1d2a0034755813703a2))) (q (q (ReplayFast.packedGroup 6 0xb9a0dec0bd017606f419f827a869b090480242d38a520fda0c6c2d30a260d340c68b0685a711ac1a68b02831b004423582d3069a063429a88b904023a1c2d084c508ca16d428786b70ea5143e2e1874e88cb276488b846508b21d0457c44f79c2a1bba0c6c34d08d60b4c2e1818d09ee2c0c2878745219230921a6c51708d611b42e485b714010ca6046878485a70b4c194834d08d61b8c3ae8b030a26147c591434d869a0ca449e434d86520b4c2d685c3069a15f40048bd1031915f619482d30afa16b429a8cd708d61cb44ed89d90b1226a22bec2d3065211ac27b857d0a1e1c7227bc46b09ee2c4a1a6c34d05a61ca4396c8750b42292c0f48e868e530ca44e9434d869a143c19482d316261c764eb851f857a32742168874869b0ca423589d90eae207a194c46b0b86147428b834d0eba263c004851d0a2e263c30385170fd2217c1948953011a147c1e483fa8a3f145c78743298a2e243c2db841d06510d3628b851f08d60d345c94525872614921a6c34d0b8600243c4434d88da11ac88b85170ff611b41a645878a7a161a303c5390c0d1c063a682628b0f1a34134809b0b0d15f64ec872f16210ca6653898685a70ca42be82d28dc7276428989dc8afb11b42be42d3a22e11ac16989d88afb145c235857d1e1e145c28f846b222e27cc5159113124607a41c08fe88afb145c28e9117143d11ae23580f70af91b863be84268afb1dbc2be846b0b8609dc29c8e75031911ae2be876f0b861ca413b846b0dc20804371446b8afa1ca4380872d13a63ea42e48459160e1d8423588ab0e3a208a396c57d0e52170c3b782771c861cb44ed886b0fea1e444e846e380221b8c6ad47018ede15f42e1872904ee0594370c6e10e0215f40f487948e0315f43b785c30e5209dc2618d5b07320e4449e870110e91e4604683f707a20f6462d89d48e531ca47fb82010afa1dbc3948e431fee07a43a883810b8600243c88795949624f23c8c86b0fea2fec4e847298e5215f42e18a4103191ca62be8b010afa1ca4370c9d30afb11b42be41e787320e4437086e50d6e085c0f3457d8a3e15f446e47018022165c3804165802205943b4915b0f1f0e4416386b68afb15f407b87888efb037c132457d8f120a342368ff70ede16b429a8cd70ea21df42a1857d1fed11ae191846a8f1311b488b851d13fd1e16087800089e308042784783825200023c0c63f0d0d1df62bd821d0eeb19ac282477186f20b3c89a476f86520fe2195c32b22591dae19f8767817a0864469476599362a223b1c38f1a1d15f60f4857c8ec32a9428f8ac680ab015402c81808afb444c4b985c90afa14bc48e824110b51d7e2618cff06da39323aec75d0a263e2a3aec9470a2e265a0b2c20102c9149629d80190cc604642924759855248423aac20303e600d20b2c01109be059426284c70d6d1d4e4c684528a4b33042d5801109b616842cd85950a491d3e2ab85c88e9b3b9c13247499cae3d8c0a690148adf0e4c54389c880f71d3c2b7807a8e8f10840644709855a35b429c85d7176228f2369c5d90da5162626082bf0b6a0b4c2c482d708b21c223a2cb190a2e2f6a3a1c4270c4a03ac1ae474188a61ade09186b6890f121c22945258a4a115239ec05d1fa91ce62368b0a8e6f090484946b7823600d20e1c1c304e9063e193818e8a330634584430d946614dc312418d831a274c585830d14a614640ad8afc831b063440e430d861a3eda235c349034e1ce20c6c18d1f6e11ac57f418d8e6e1adc70281c1161626ec22c8dc908460acc38a8369031a28ca31cc0270c711cde4e986b703f61cdc19b8b01222e116430483071aa213b439446098242009c30447378e6e274a39cc7d109711cde2ab91168e6b02740be4519864e453c249876c84ef09dc28c8b008c1318e42294277a2b2278413b8c66882b070417684151b9109de58c8277165507ee30489bd0c1207ec51c46098c120c7c58789e08e633efc7328147203d19167ac86448e5f250c59e88a28e5b16dc31885c88e5713b40624709885a1c22394c93d167a227a393c24b0296022a392c6d708a51c760d5838a855702f421442a185420aac064471b815608d2389ca6102f91c3e0e0817a8e170704090817a8e0f25fc62d470588f2115a381c23f20111c0636b82171c991bfe0cd88931f451bf6087881c8a33146458346f783860322322c7430c8910e63a184388bef1d0c2fb45258e86149231cc7430c7118f63a1863c89ff1d0c27f456f8e8615ba20ac7430829091e3a182468bcb1d0c2f2427b8e8609ea02fc74300bd1bd63a1889c8de71d0c7c246ef8e861fc2374c743154d1b363a186cc88cf1d0c23346798e8619e2373c743129d1b963a18a9e8dc71d0c4f241918e860642370c74313051b7e3a18acc8dbb1d0c7bf46db8e861daa36cc743112d0da63a18368854f1d0c15340c98e86032201ac74300691b5e3a191148da735b416546d187b2460221fc3b3087d1b3e59e89d28d97090429746b7960e2c0458485190d6d1b2629b8c408d8f07ac13e46c18b52446235ac2ff055207e435a46bf813a1e4a35dc5af22311ae629f809d04cd1ade63389d28d6b32a411d86b1a45a0d7a357c0a7196a014c22a46ad95f6236458b46ab8e86242a354c38d08a1045e3a1811d022d1a9e0d384ac8d3f1a7c17346a58a6e1c62351c1210d3e) (ReplayFast.packedGroup 6 0x7dc0f0830100aa009c23981c102f6024405481f703c20154180802708e604740b782e113964844141831b22a6164c19f86ff0cb905be180921103820b942cf865d0c9205f2013c0270f3a19da02ac09103c20c040b782c72422070417580550d0d0b1e048811d03c205bc180921103820b1c2be817c858f0c0490881c105ca167c32e8bc302f9028623980a10ced07860f081f68503009c090878483ef02442c4816f81520bfc3c840a982de024405481e103ee0c0405040a99f9205bc04880090502048435180a908a50a06048800902de155c1cd84990d9105be0b7809103c20c0433b81f790da11ca0f0c09108ee1c2c23c416f81223f2417f86770aae126462085af082a1a0c2ba830d06bd0596341823a81230bfc048415b91b637d2054c59d08660174352839e812302a404887a9056203841af4131a41a0d5a03dc07b1a5902868a985d50b32113c173409181521ad404882e505d604c42cf82c70246310435b80a1071a1e3c0b7854081430244050823682672fd44288a9902b62f02050c0a9075e024417285a508a211bc2cf8c410d6a0b1c0f08131068216bc25b835f06b21a0c14081d51ab61ecc2bc85410a3202e41ff858281230ebc04882b30472195c0dd8ae703e2075452086e281231ad4054813300ba04c40fb86b5026202a41d7813300ba02440f881c30d561adc050854106de31041eb8003002e100c1a983ec8123113c17381310b3e1b943ce8091188104ce05486b5026611440988434826702a41d7846f0d6a12dc1af821d040204cc1dc80070f8e0eac620854107fe0594834413386be03ac1ac828302660d042bc85630c2219e428c85838f422c7c2c1456f871a10921d7c0a9075e15bc23c863109321a9431286568adf15bc1d7478b87720ffc1bf43af81520ebc3c541f783ee0e4435b43af88f2170c0548341075e160a35bc6e50d6d1dfe1158e2306bd1b0e833814b1f490bc617884eb09de434a178d06509d241aa021c0431c6213a471b40a981521b0c178865705fe48b417543a180b60e82361c0a905e208b471189b685e30bfc17880a915ce0acc5208239050e475a2b7cc8d04f50bc632b80a880f7201403d404389d6010a0b2cb1f21a20bc486f40a98ade02a4361877f08ee05943dc477f85fe454c6ab85990386013c172431396ca0e0c5a040a98ade0bfc36180a908ee1eea054c7bf0ade290417f86c30baa454c6468e270b2e166417282e703d207fc0f881270f6200c425b88bf0152068c3bf848f06251efe17f856f0d8611cc7e487bb82ca436a1cbc10f0f750c4e189884f16c60e5c5df4165831a05923ddc44716c915be2b785c30aae11dc0c687b985fe436a3dbc0310042049a3dac0bd018e071a3d9c5df032215023d8c2390f5f07541ab47ab8a1235da3d0c7a1173d1ea6027912d02460baa3cec44f0f0b0e343c2478b884a327c355c43508a2114c1c6811b0b93172435547638726109238ec53b0e310ebe1d7871c8e6f1e2c583471d985e2904583878b13a62c2c6108a52875f0c042ea83af185e157461783010772454c2cc82e505ce07fc22787a9225e310a265c76317010ebe6178e270d6a2e845c98b8b118e15445518c2504820c741d78a748993168c26484cb0d6f1adc1734675a3d623aa2b7c56f08b23f242ab456f8f3a2c2417f856f0f3a11dc33a871d0e6e1e8628d8b8c8e6f2d446698b8c8adf1e7423b82ff0ade290447b873715391e76180879d0f4232342ae878b21be0c046468e271602143458147a18f421e723d4ccb30f4f15142a38b968f430c046178e270aba1e843d3851b0a2a2e1a3d3d0df199e1e962a28b868f4315745a4851b2116437a3cfca69048222da3cecb07169e30bc7138b9311422e2a3cccb83035a20f23cac24111751e461aa8d8706bd1d8e8b48ba08ceb0d143b14583958a1e445cd4165964a2fcc330851502ca1c745f544d18cea0baa220c38709a2160c22047919732389c61785d10b3245040f4831397121dcc5c84169862605a454b478981e203d23c2c5c905cd1df60d688948edf04f468d46f5823e046437a476b84821544551476997ba2f546d38be08ec7157486e47618b5e335a102c2050a7a13742d1869c8dd314d4893469d840e1ba2051d1e1061e02ec0cc80a28c7318e434e475d827a47840818c848cc70e4c331472f8e5e06ac7388ad28e57073c1bb84508b9316942e442478bb21caa015c02b048d1d4e26287628e9f10cc59c474d8bb6099a03cc0d100f1022603f80888e8b0f1c7c44249851e0922123c01f048d06d606b81b48e833e8c8f0472f902e06cc421471d85fe130c10090a70ed219d602d86748adf0aa417f81f90ade1c72396d0eb1cd20f0487245f98b4a0b7c2fc472987d2316a38ec23b0ef632aa371cf1905661daa30ec1f103fe0b8c392433b81820cea2e5c5cb04ed17e659c85c88b97063423685ca8b930b1c35b81630dc9171e645847521b510d617f85a5086a16de21986aa8af306342bc85c68adf14fc2b7458985fe105202ac0550afb096c5de456f83f2147e15482628a2f14ec2b745138b2e16847e0450f8022165c5db86d6892b3eb40a58e4e82ef026c0bb4097812e05da235c5f90c39119600882010dd10fde5b8849516f909ee159823b04720a8c1438356822f09ec0ff81f1022d09ee17282eb023a1b9208bc1170dca)) (q (ReplayFast.packedGroup 6 0x312050c06b004e02841a141278022020c19b87c30a66199a071c3370f861b1438f87cb0f9214cc5b940a1824e18b4013806b024e0284004851901c615e42998337058e0e041b68373080a06dc220828119920dda220d0fb0a220ddc549440da1f643b41e38e6a880b00c42828f290a020b941948221027a0592163c0270af20cdc33b86e91aae146429981b7191611c487182c7213d0dde4768beb17e2326c51642c7870e126a140c97d1541049e071802700d61094093840d0ea60ddc1c08281080a128c16387370882146c2888be911d62a445158c9b17dd1016235857f080a14440fd42c7892a0b1a1bbc0e3084a01ac1bb8127004e0cdc3a9840d09920b1c24a90be899319dc2068027066e132439b83a1070e439484c85110a3619d45f444c9804e128e19b90be88831cdc1d082f30881126e5b2879514d512563d28ad90ed228821d0c3a116be2d72206c1f90d7110162bf8cc708d5049e071842509e201ac0138579066e07b428c8533080a049c1b6873f0cee322c2388301036e146c87a44058a0a3ca4172821d0c4e11e485990f721ea15ac5cf4377804e061a1bac4eb09d241ba071c06b004e038c1a1cf87022d038e071806b06860ee41b6867708e6174a1a1c06b01c60db433b8377024e009c19b85790a66123c1a1412781060dd408b40e3804e0cdc093840500061b2407141b795162f9c51281b711cd038e07181ed0ab9038e0138337080a000c0938c410af21ef405c853301c6103403580271b19038e035867708ea038a202c127080a1254222859322a512560358027024e020c08b857906de19dc29984050a6e0cdc23d8c8b1ae23102202c06b004e158c3de80b9051210141458c40880b10146c640a181421752236ca8515ae0c7c50e4461817a15920c9c5791591049e0138425066e049c00185af08c1049e0358083022e337401385af024e0b9410084390b620f442a181870bd62e748c08b8e830f064c0c34439804200cc041843907d511862ba85de824f01ac0418117024e0dbc33b802705e6118421380e50151118619b852e824f16640358083022e0dbc33b812687e716ec2f5419383260c9c49f8a3e87af38bc25243a196d6345c5b3437f96d2151c5b64363800e19a21a1c4711916127c18690f285c315fc0cb8343070e111a13bc27705c22d6a1a1c53308c2065a11bc23b06c608da19dc579068a2fc45728ded14590c4e871909f062609dc3cf82e187060e1c59f4277870a0e1c59741b799362f7a0b2c4952175057e0d681ab15a9049e8a9847481c7322c85d40b1815608ea035c46d00d5029e2948660813f09dc55589df06462cb2035ca4100d6009c058801b005202dc05f81c5013e0fcc09380a708de057a053c0b1004e02fc05b81c5014e027a058c0e305ce05940db80b081c705940718027066e0b84713820109a23fa46ad85790aba14cc1a2855721ed0b8607187b702ca0e842ea851901c61edc0b282e085d743bc84f852921ed0b8689a80a883e3438c73283cd21e9067e2bc853282cb059425b806a82cb07c417582e70b4a167c2cc85a3033e05920cbc19704e324bc48141f182ca07b41878e27004e0cdc2af83370a120d0a0cec533068a42fa0b2c47701c7038c34f80e3004e046c091819d08a205940f8839f0e0e0dbc2ea8579066e14cc43990b883e31e3c442419d8b4a16da0b2c38d0b91038e0358027066e11bc07182e7059204f42bc853302c1038e03584b700d611bc053c0270af20cdc1878533068501ae01381c900d602dc520833b05fe027c1f98c3f017e07242518343131231343868c2d0e45027e61f8d1a80d701ac0fc80e30b8215f2035ca4100d6027c01385790baa322c19b90bb11fe067204fc47300d7290401381c9066e027c2ea806b05d60b9c0ff85a505921b9435480a7027a18c424d406b813e009c0e4811b02ca47ec8b3806a82cb048c08d8271013e009c0e48b1507aa05940f886df0dae1aa41704165962a16bc0b242e19c2a01ae09d806a813f027c17082e6813f13240ff827106fe029c210809e86ff113c26481f103fe1adc36b8271004e072458a83d508f211148a985bf1c2a16541dc837f08060faa1eac33707760f541f683d702d60c2a284c509075d132617282e18b32454c23c4271948211b42c481f103fe1adc13881f103fe1b5c2b7845084e316240f881ff004e07241388d1b0b1208040f881ff0d6e1b5c2d7844f05c2164c2ca83290bbe1e2c2a043298b7e11e2170c58905c2009c10081f103fe09c42c186d703d20cdc0e48329068615fc235850915c50ca62d784c9065109c613886b68b1311b42be4583866e07242af457d86aa08ea071c2ff06ca038c130455f83f60d0a297c1fb2175142623585110afd126e68d822b044224643428e7910d112262af813c88db039417f4435848215442974403894a122a1d7ce5b2032051c7dc435387ee2e5a194c0130b4d0c3667a8ba2860323dc5f98a9d146a326c5fb42ff809e44b402682ea82c305847d642c791ca288c5f2876517b90a96473851b11ed04ce0998a30830b06141ea4275889e135a0fbc82115ea2bec19488a883c3120c741416f8bce053424d411d8af61084339810681530a942848da10f550246231846d1069015624484631175009e02a82ff004e1dfc175405585fe009c048811d245a09d489640278122) (q (ReplayFast.packedGroup 6 0x11e208dc2770d59038e0938bde817322ec597808d10690286017864481230c7c444407d8c6e3dca036ced71b82051c75b406b80ee3d22016c1b3005901962a6903a805b06ac3eb4005805a18b4002402d804e01ac1818a41000a00b410085790a663a1c2d184bb0a6a0a347f4833700da019420e8cb500fa024447d885515522d140468eec81230244050815d10a210d442640a182ba1f6a048c9b9050237b203ec57911362b945758af3086a2932036c2010d3a081c2328081032e1b12032c06b0606009c52085790a660cdc0328349036606ac42240658392226c5758a4d01220d32016c027005a29040358303033d00b605c802714820cdc002802d0a72038a016c57900d60c0c5d1806b060629042bc811b0172009c19b8005005a059c071853700ca27a437c89b90df6289443d8a31069206a40d88241068e2a8c47888090522154c16183d923360c52032c00500d60c0c2bc811b0ad204845c68349035206c416085bb068e17ac2f6827308361ddc032831100fa01b4050916e824301ac5208303022f15e453b40e38b5e31046898bb1000500b608d806b060615e4016815d0ff900b608d806b060629042bc8027005a0574428862f0fb502e608d802700d60c0c52085790a66001405c8bcf1506286c31788df03f214e452b40b98236009c0358303148215e4299914c815311b40e584a0814312f42dd85eb0eee1a3c27584d28123057c40c400580d60c0c2bc8b9f004e01ac1818a41000a080404880a1040a02a2050c027148201ac18180a10af20d14299915d06750286002802700d60c0c2bc8a410a6603dc05480b9014230541f9887a8143151c60a88f28123009c03583030af2290400282010122028429e8117004e290403583030af214cc0488120814315e42998121015102465208005040201ac181802709e2130c6ad80f701c6079c2bc8533015202e465a838109ae07dc0488c151112308443d4091815215e42a380910141048e5928af507b22c32090cd050675046e013806b0606064a08bcaa115e6295c51b40fb8af22e3205cc57915d6273444d8c9b149902a62bc8aa115e628dc55490f8814321441cb8b64813f057c423884480df01bc0a981491bd101be707814b1f2100b6405815d149900562cb8454800b009c002806b060629040504005822e01ac00a8365045a089c0028b1503020ba40df85990b4644b40108e4c800b009c0358303002a08b41138579005a0014299833703e20d9417482c90c4202e43de81c5027630cc3008f6f1f860504810402d962a00560358015005a027c0fc80a9064a0ba42cc85a301f601bc7e040fb8042026c1228e4c8153027c0fc802d002a16bc090839b0a7e02743a685de813f00b40358303004e16bc2bc80a9005a16bc2ec809e815314cc19b83bb013f02a42ef402d802a18e40358303004e15e452083370a3214cc0db4015805a200c00a81f904ce32ac2038f9a802b00b44018027013e045c2d7811b002a114c25b80a90ec20f542ef40a9880e150200ac02d03fe027c335806b0606200c344802705c6113c1878015044608642b18a41066e14cc62d816f026500b6013806b060607fc0f88117013e046c2288455096e12c416f80a9005a0c6c19b8533033900b6035830f05be0b8c18180270b5e44d4016831b066e14cc1dd81a501f60a8411a411b886644d428940a980d60c0c0ff809f004e07c42d782e305be048c08d8a41066e14cc071819d0776179429380a90896316c27c87a10cce04ca0f8cb2915562cb44ef9049164907b610b8234825f092c0a1808a813f07fc0358303004e29040f8839b1006101c623809f012204bc19b847703da43d20f8c02714820cdc035830303fe07c404f41ed83da0a92048c09108c62db455c8a6b03562d620f6c1ed17c6305456e42c5828e397a0f6c51b03d907fe03583030b9507c609781b788ee155c0f84015846a005428240a9815211442cb837882df0bac39388c8813f027c410815d1555045e2aa806b0606045c0ff81b682b705bc0ad8dda836f01ac1818479084a009c520833700d60c0c08b85790a660eec35d82c501c6187208bc06b0606009c2d78c8b08f6109424c8a41066e146488c8579036e14cc180851b022d0b1619b81c90af2038c29985f905d218c4187873083ff11e430441ed90a60574577419d833a1cb20e8c423009d06760ce8e5f078e43820cec3cd077e39820cbcc9121410596072804e814315742bc83370141038e2bc80c101c504be1858197021e0b82093ca8b0482239a08bc47b191643d2050c53306c501ae52080a1022e107401380a100d604bc10081f903fe049c0f685d4824f0cdc2bc8533024e04847ed412f80d6045c01385af0af20cdc172859f0d023d342cc91530a6625ec6b681278736146423b85570625045e520806b0142049c08b808102fa30fc05b8027066e0bfc0c384b702c9049e0ce81d1033a389c0138337024e2c54162812f030e0eec32e854122a6165c2ca84070f150b1681f819d824e15740138579066e06720f6c4b70e25049e520802703da01ac2bc8533024e0b9409782e702422214244833708ee2c540b2412783da01ac01382c5022e03042bc8563024d0b1616281ed00d6009c090855708ee0cdc0c390ba81c7158c07142c580d632a4010859f0b5e05fc17a8fda814301ac05082c5025e) (ReplayFast.packedGroup 6 0x15ea00bccdb083a14d400b84b1000a0fac0fa8ff70ea214ac25381a300060d0c38c83a7009e155c3a4401799b612c429a88b9000a10741f5849303ea16ac266856915360acc2b08a33094e00240f48ee7040607f42a1819f19ae02fc0c181a303420a34896821f09ca1d44335875f032a165c2029145020e042400b80671a7e1ce2033c2db05cd005e0368cbd002e06342909009203e40b4814820f0c161eb403344058de62c840a74403851a15ea1f9c9730aa226920fac535083a264429a85ab0bbe07d404a8c290af502c60588fe883eb16ac29a8d13083a07d2060c0c10acd0bc6178864086230c44512433b8676175c34043ed99163d8a031c54700c50f7e18790d70eb90f560cd87b51abe152a149cd3307260a4c0dd43978bfe1e0a0f7c10f021a241203ac17d03de037c03a438f809605f2068c36502f9033e06780d120150cc619882b686f700cc0108208865b16fc8228cca8547130421a429f860a355a142c2a305120a120eac5b503a9054625a842680eb102c03a8a60828b11f4388413988fa447a038c3bd01b900560389003002a38ac0a88071200612dc00a8d071a12352c1bd842a802b01c480180ab02722c5425b80150e0a11ea00ac4b708e600548a94139a0ce01c4801837b162a44b47a7801d028a04e20a8d0670d8605441968f4e827304e47d2407180e238ac14f8fa502822c547a7429f80e238ac1bd8523027901c603881a7029a3d3c187829e86f70394075823886f3320c64085de80c712fc03143778aba437a1b5c5bf08ed06160c283ec86d31cd404e8369000a0dac0188021071e1cfc25b837b19de05fa1b5c09d0a7a16ac2ef913b1ae50da66c38009062a39ea0bac61502e90d768e281e9068e0a3c79d406980d244e45744245834e09120fdd259051e0f7c34641f59dc6177a006c3fd223e0034212865f07363d6466f8a8083c715e42ff41d58b7a16e451b412f8452175203bc44f1dfd00ae0978077043e00140158935129226944cc89931342002474387ed0b46131c0ea841d131616cc1b5892683ab3fa41c080050fda255c3038bfb10c900ae10f8005005607541ae821f00ee00ac0ea8227000a25cc2ae866303c60aac10d41e3800a00cc0f181f5039e0c6c19b839706f1075600281d51d0e3fa4263914907263bcc10d41d581ba25c4288896e805701dc002802b12e200140fd8511132a24c4486832303a907ee002894b1256250c4808323000a07566128972805701dc10f800512e600ac68084df1fd2168c263855d06d607541cb8925122624cc6d588628057087c015821b0512088c24e821f00ee00ac10d8289017a075400289730446089c1b483770b4616542628319039e0de41ea8587062e17cc0fd851512e107ee39b81fb0dfa3dc21eac5a30056075410d828912e60c5c1cbc3970a2a252c42b891b03f62dca1cbc99b10be11ac5b9892086f3268c4898933132e03742a8832308190dde26e853b08510da64b089650a2a24ea1aec96f12e214344ba412f800a170c18380778af20d72035c12f00ee01aa0e6c01f03990d76002830512ed09fe62f8368835b15e451a417388fa127a06ec0dd06ed05c608681ad22a903761bc8aa502e22c0406e856103d209fa06ec35d16162c0c583854d072e0f540b9889f01ba2c1406284c10d96294a06ec379154a07040b88b01048a294c6bf817d199a0374457417387aa0d745818b0b160e15340b88b010d1617642ae8a5302e610ea1eacb0716162c241ae8d6f16050e5e40e875713a50d8e182807a82e30d8c1bc8aa5160a15e45848ab1063a0d745818b0b0aa205c42f54379960a0d745818b0b0aa205c46e889d286ef001449e435d86ee0d745858543185e2a946f689d286bb0d741bbc57916110d765828c2f154a2c2c1ae8b072092274a1aec35d1602001449e803906c71b3c44f435d961630bc55285bf000a24f4261850313a6082c774427f9496274a03fc27f10f5019e033807f082247d21acd05f08ad0d3672a8e59090637f21a1c005060d05260a4814b1c2d0c2e18583bf079a384a19dc59106350c7e1d883158b36291a188c1eb06210c4e19b80028623001448a426f81aa09bc3a2403b807620020a7cdd708b60c442ac814f1bbd0c4622d86051b9501be03787308617408c1e38e108607176419b818707750c0667183e885ff02d40e742f5805e007410442e981de08f42a680da85cf2604432895712e6267488d42e584aa420a170c4931d8e196a16fc1ab10750b3e1048f050b890b262a68be0858f07ac8b6406399a2018c2964077800201dc12b8f50816b04dc05a42c3821a1f6a160c1370e9d0a7608f866f08a906c60d8829c854f0e1c4a642a18a4e19ac207429d8862100a148c059041102060408264851b031c2b342818446140a139d243067d099e8c783588497164c3cd4245a06a2a5a103d1e902f5081687584f320e9080602c8659024907fe21687c483530a740d4835a83f3114c2438f9908a107de2eb91250c25077e00281de83e316a432841e781ca109a0e5c2cf19c50716153867906ad06ee2d086f508a906de0e08ccc836306843b641a983761bda056c2a90159069625b9018833f12e41ae81a3094d06761fb854d0995065e5d18a77031e281a0b7c0991b15057e2d185f682bb478c8f0819918c104ce0758426824f17641f14121883a))))) (q (q (q (ReplayFast.packedGroup 6 0x3eea11fc0fd000a2a6c2378b4b12e2044c16b8233800a25c415e8a008427084c5be82bd05ae44ac0848b4b0af201145ca42139e4a0372108c305003d08161ba8204841300140fec57912ed079e00b81e6834307a40028a1712cd01e603c81a083f301e469c41f580f246ea0e3c23f0d3507168e28a708387145c00b8478833f084c1c282a682cb118c692413783d622f209ac57916ed04c61298257207904ae64a824904aa411a091c21105c61af2081c3fd085d03a61e680dc81c7195408140d3800a25ca058ce351cfa13cc74640758a22037202cc11b18e9013e0848a3a8037006c1718129089e08b402786310931013e1718074803702c41718129039a006c02c86d708a2034c02740b185c6005c11680b100eb136403a40d385c604a409b80171c86087c89a85050f7a10a2058c21f016101d638c8128809f0b8c09481fd039a006c02c86d700ea1abc00b8137045a11642f982ff0e520f9c06983f9172a013c28a88f717e62f145a1885307b202340cf8dbe809f0b8c03a8459025201640fe83f90036005c0e686d70d5e15741a2804f1e25034e58383f9172a2c940918cba80eb0b8c094801b039a016436b89c9083a2c5410f80b105c6016425b8d23019e0824196802f025601d438c40cf87c61cd409440cd81a6033c76c40b18b26166c1d5828b031a140c1a284e680fb0e4c29d82930ea61db403e40798af21e348da800500f101ee084804480f314c432e404b800a24b200fc01f00963c6419989b701d2071c06681c48097007c78c8333136e005c4df81c30636107425b85a5038a07e40254023962a02ac22a401b8036180a00fc01f05661d9c098401f84f601e407e816506ca01ec03c82b3068202c4119801f004606341888c9501c6144452d82411649008e8568f07212a328c14c864f0c1a414c2bc88e70cfe008c43288a907e2059c08683851ece09d486340fd8af22e5203cc2b3191a0d8c13d81f506ca0ee406e8079118629cc5c88ca301fa09041df80ab211d01e606e880706ca0ee414488cb11060e74193807921a6455c85b40798d6615a41d48297215a3c1c84a8fb9026a01e214bc51109de230400a822101610a261b28ca301fa13a42778367002a33b414482e683eb0d941dc81f510e226b45018ca301fa09042778c95044200520fac365136a28a443b824102ca32520cdc5d9062505764148ab5035e2cea06cd22d225a03640be41498dba0c6a069c0d309e9030e65e814902b9012e09480110d323d9a00fca9b044e007c112835f01c20d5c143819b0186088403d804b0192004414b40c38156089c112801f06be14dc1ab819b050e030c3a3401f881a0894113800504422a6c00f80ab08ae07d420a81e31ec63d747b383c901b907d622b8a9b03ea115c54d8a3b06ca322c433840b07c107d60f183ec803f007c2068225044e00141108a9b042e108c20c8415064a15e40fa4325864a10420fac04b19163d8c53381f4883308842168579044a089c211804b003e085c2068227000a2a6c1a08225044210d40f184190022104221acc6f18e2177a216c221044a089c00f84230a8202ac6ad44238846105421244238ef6098220cc0251e0e42b484a8b1d10ca09b40868622803f106400f8225044e44bc1af4419844a089c3d743e183ea0f82208c45700a21c921f0c3e11ec5103611282270d61102e0c685c6880b23345d14297804a0a5a201c5791191040e86b81030b4d0ed605e842a82bb37d40a98f9c814704f40ae801d01450e9e2348e7283df07bc3fb81130fb90e76465855111890e0e2038424816b02d489a436da45a1152196c6bd226503fe07f831a862322a428888e6805b00b43be87ce82873e4c70881431e7d077e02e81de8617161426a42dd82263b4214bc5790d89074e13681d31819098e6178336837b0d1c8e2828f03d2098a0d0c32324a60d2414b82dc82a30c2c0d04103820604f208ec0e902a100a6014811c816f02dc0de42e79d86086a16ec2bd1bda340c52591470836062c69c428d896e361a142c1cf076e1314697426f8b7e454c29a875108320db41da426b855e1b82107cbf706422bba048c87b0122226a101cc311b260f046c241f590ca044c45d41d184d61f7a0d0d02b204e0f0470b417b8c2a358209fc31110f5041e086884481db16fc307406d827e478c1ad4067a1de42cc73290e720e2104413740178a6a005c2d58d12802f005c0fa810705ce019c23784b880cf14d41018e8703421074142806d17660a3416e8067002e07d4002820f01ba0f1c6ea8dcd09de0742036c1a103ea005c033841d17660e0c03681090c2605ec00280ec80db041c0d08535040601b4084841d073a019c0fa85ab029e346c00285cd19ae18ca146c41d0342041c03381f5051a01141964383a28a04f2196d145027a056a173c41d0a6a0b9a16ec535020e107416e82e78a5611bc19642dd8a6a0ee4033848519250a360d08017083a07d4002820f85ba12e2101c5ab0b3632220e8cb9116e20f6459a41a18a6a190a0cfc3c7079a43f20cac38301b9041e20e810710e6019c29a841d1322125c6494183878e0372083c1f5002e12e423b853500ce06341d5871880db295426e406783a202ac7f4404f9ef620f200bc4b10a6a129c00b80090baa293c29582290805005e20e83eb094e005c29a841d0b56068c14680031f8a) (ReplayFast.packedGroup 6 0xf46aa83c31ac500f606e8021007a354c1e48d628043015401085dd0af616a42d6847700aa00ec2d5858f0b1616a46d180070a06089c6ae403f807e015606a857900b200ec01085a90b5a16bc116836501a217fc02a82270e36033a06ac57900b200ec2d485ad0b5e0384116922d225a0d9402880cf23fa17fa067c5dd004209a42d585a906f231946368c750002133c12b88e680b316a42d6805908ea366c6ae4059807601640558d5280b316a402c85ab1ac6001c01d80e501ba00841df8d5509fa234a02cc5ab0b5216b420e80dd1ac60e6c6a9818d04ed00fe0108d9e807700ec2d585a90b5a016406e8de5007e35d41cd841d1916363c1e381f0807f379406e80590cd60a1401f40598b5216b414585a90b5a155a01ec5ad0b560e6c2ee803c80ab16b42d78128807b0cd4150403b8b5616a401d8021047616b42d78655007a10941cd8429019e15e40f1812900b100f601d8021007a16a42d58235000e08ec32a80dd1bca16b42ee85af01aa13f4106824d08120154134855700da078c6f887811b0d035601e85ab0b52001c06e8de5007600842c7858b0bba14040c68d1f01aa118c1348c2b066a00fa06ac0dd1bca00f401d80210b5616a468f82a508c633e46158d4904ae00fc2048c54819f037c3c9405598ee0f1c5fe403d807637946188cfd1b4600f406e80210b5616a42d685dd07960f146bc8d43073610241348c4f04ae0152053c37f16c900f606e866b050900ee01d803d043e162c2c7805d1b32141c2d48579172a1574042c34b07a500f606e820301ba00f46188285007e16a42d68279194a11ec25b814719c100f601e80dd079a0f24615827901ba00ec2d5858d0b5216b42d7847b096e050c0918129019e05bc214403d81ba16a42d68c1f050a360413c8c9908f6051c25b8cd4807700f460c8d5300ba02146b18d991aaa00ec27284e91e3e359a01dcd5300ba36646aa80211a7603542d585ad0bba16bc05383a306de356401d8dc50869029e0108d3b01aa354c1fe829918963562042c021047100f660c80e91ac500862d485ad004208bc06e80a7007a19ac14b8c1e807b0214053803d0b56163c2c585a90a0e15dc003408580420212053c021049100f6010803d010b08941118c18807b00f41dc803d047e03742d585a9010a001c1a582ad172a1474470408584820214010818d1861021601e80210b522e541dc8204807b163c2c585031e72177401085ab0b5216b4112821d186a30c4605818d007a0a841cd811b183d00f60c680210a4e309c2d585a9066a307c60984cf0a522f7a010c58f0b1609541dc80210502037405383cb04dd008606e80a7079a09542ee852704ea0a8419a91350062021439f825b007a16b401085af025a0d841dc84e509fa34641bc8cc30f1234d2053c2550bba149c13a82a1066a44d401880850e7e096c01e85ad004216bc0968361077213940538d2718ea32e427e80f101ea3432042c2550bba09d415080850511029e12a85dd04ea0a8419a85271afa02142d585a91b1236141448d27055a029a13ac5ab0b5a0e6c13a42999aa61024624426f8b52117212ac0dd0b5216b41378d93078a0952137c5ad01ba16a41e783c708ee363a11fc0dd0b56163c2c585ad0b5e093c11f837b045610f410e8e4d039e080a11fc24f047e08bc137866b0512307c06e85a90b5a30c414bc3c9051711dc615428984de19ac13a4285879e36ca13ac0dd0b5216b42ab8477007f36041e68da2807b00fc01e8cf084df08bc06e826f0c7e080e101820d84ea08346114275877e0f1c60f426f98b2313c1e38bf8845f089411782750b16163c28385ab0b5209bc6b1427581d60caa12ac4771b4509266188241845e358a11fc08501ba16ac2c7858b0b5216b42ee823f07360a841208249078e0954112850704df001c0c68b950aee0d2a12acc1304aa302a11fc08501ba177411f826f054209041df824884df16ac2d485ad02360634124ccfd04aa34d2120ccf304aa34aa11fccf104aa349a0fcc4ef0361050e0a183cd03f1050e0a18c1f029a31d2114c2290aa215145f2423397aa1e945eb422985922f72102cc0f184613cc61a41f998021a8460341bd864206f20ddc6ed06460bec0a083488267043416d412f86ca187c0c040799b4e01e2095c3430475041e2bc8b50818329c442280c122aa2eb2060c10712d902c664a812b0c9a3be2041d10d2222120c7fe406180c2005c2528061034609bc2d580830ea635cc1974083802e14d4213813317a5010e02180b080fb0814348406180c20ad429a807d010608a48a98595002e11cc69984268107005c29a84e30e7611ca03ec12f149d019e03b876e80c30184335875105090186030886100ce0184041801707fa11cc29a88b90a9e360c36b807d08a9018629a83e503f21bac26d80670af6153c00b8473018233b40dd8061084d07e629a857b002e07e4109cef30acd07e60338017072611ca033c5350af6005c29583190b2e33b4033842713920bca033c5350af614ac54d85d5149e087c8ab822d063216546978689076e019c15b818680cf019c87a418b900a13da06bcded1a06106c19182bd068e0d24525914701ae062c0fc41b183622b0c0028971042628020d8c00501fa28041198971153611641828211172608fc5be84af095644ac5c8855d15c20d4c5a587a70362)) (q (ReplayFast.packedGroup 6 0x6bc0bd40a78af2029a0b7c57902dd027e2bc809e828715e40a141978af2065a09ac579026906862bc81a0818315e406040b98af202e2188c579080905762bc815c841f15e4107413f8af204fa048c57901210c362bc83f2860315e41cb407f8af201fa161c57905850bfe2bc8dd285f715e418642f38af21e62176c5790cc90b9e2bc8344816715e405942e38af2107a164c579175d0b1e2bc8b9e856b15e450342ad8af22e0a153c57915dd0a962bc8b2e854715e44f442a18af222c214fc57912ad0a662bc8b36852f15e455a42938af22cea147c57910510a2e2bc8844851315e442942858af21f6a141c57912690a062bc892684ff15e448a427d8af2259a13cc57913ed09de2bc88ba84eb15e446f426f8af2226a134c57911f5099e2bc8bf684bf15e45a2425b8af22a8212bc579174509562bc8a36849f15e45b6424d8af2298a124c579111109062bc8a9c847f15e44dc42338af229aa115c579134908a62bc887a840f15e440c41ff8af221520fac57910c9072e2bc87ec838f15e441e41b58af21ff20d5c579106906462bc8b9a830b3b1c01e4175845208ca097c4310079032e00584ec815b124401e40818eda00f202fc53705da272c90886ff05060642005c00b0bb6147a005c5db001608ac040822d06be0d5c224805f0159002e00985d70016000c06582a9233d002e2eb824f06820d440be834f043e081c0c28099013a11fc005922f239e17d413f84e1008215a41f581f50826125a08dc31f0ce2046c154871503821afc09781750422076c1f585e3007a068c30941758d7e10a208dc75903820c1435f85790736034408d8481042205f404c842881db06ac086817481bf431486084831fdd012e3768a04807f01bc0e38697036a40a47ca814b1c2500ee565803f158e012c01d841d157d00ee01f8ac7138216ec002892d009607fc5608b3d112200e42a1803b0bd20cec8b0404b958a07fc560803f158e2abc02580ed11220ab4070874b03d2109c06f826081db27040ff8ac1000a2cf4496404b955e012c01f8ac703fe2b040768891044e064c2df8ac50c1e03740e58cd3156d03b60ff823e807f001449681ff1582037428d803f0d8e224201fc0dd007e2afc0ff8ac10a3600144968241155e15cc13e828f03d21a341d38812807f064c06e8005125a07fc5608249036203b401f8ab6849300144968241155e07fc56085e11122015456581871a0909060ff8ac101ba146c1c28cd1158907fe0c98241155e00144968ac51596092440981ff01ee16fc44889c1057a325c51f80c50c1e42020ffc19300c22b1c5628acb0a8e06c481b803d098216e42f4849312aa1d6c1e88a3f03fe1242124c005125a1d5c4e04241800a24b44e0908105261d5c409404f809e2a5a11fcac1167a27020e5c0dd0a360e1456382ad158a1d2c0f48f3a804300840e541df8042077a11dc0210ee108e60108300845f008421c422780421c2210ec0210da508460108d6c841b00843404205804218ca080c0210201080e0108bd083f7008436d41f18042335a0f2c02103c9076601086828367008412f419d8042177a0ccc0210b4d063677589fe82df269415f8aa082cb0084259409f8686027c0e49016828725dc41e817114ed04d64bb810d107902160cc817880cb49641288910807b00f40324073848e109201ec073026a00f404283f116de04de030842480e72de409a8027185e08440d8807316e900f601e8135060a1d6404283f1089206da042c085166204d401e81c1211a008409a803d026e10fc6bf8b6e826f070418289cb04ce1bfc091c24b0ba103e669185930ba1021609a829f004200f404284b31661021609a803d16620a4c6178305089203e409186c116f22dbc0428a7f177e2eec15188d4810b2de40138085026e348450788d1177229ec15e8c96826f2de41fb81370ee5048e01e859d119e2de424f855d225a13840ce84e681f317442c98444810b02144844065957a0014032896a810b21744b98c9b123d01960428065036612a407c82c703d6292c8e289ed02460e2c5094123807a091c4d7408580ca06cc5bc8cb700ca06cc07c81350716021203dc51501b9019607c8b79026a048c0a1807b141611bc06e852b00c901ee0a1812316f204d40b2816f00f61bb20b7c135174a2e9c0308da7175505965bc8143024604d40b28ba500c22eac8248ba882cb03b409a4143824604d40a1806116dd050e06e8165028627b20b2cb7922562d5c8248b548287044c2318c1c80cb04d40428a0f0a2a0192091c12301f207ac0a18b3d05b6044c4f6414381f207ac09a846f0632165c4c28416824703e40f58a4b141503e645e8143004200f45bc82d106822dbc0b2853f223210fc0fd824b0b3607640cd833702460f448a183bb1aa2255411380f882cb04d41a081651cf60fac0cd416593f62dd403c8b7882870c7c45e412d86420d72091c03d14fa07ec4b940f5804210fa078c1eb061503861c280dc81ab139406b40cf870e0372042ca0d00c2284a02cc1af0959015601083b2807f0e1c0b2403d800a25ac4fd8757107100ee0c385ea8043015401d85ab0b5216b401e803f0042014431d8f39044e15e40428b94804300f402a803b0b56163c2c585a9004201640034021807a00ec06e802100aa163c2c58d85077a364c1dc8059844e140a01ec0dd0042) (ReplayFast.packedGroup 6 0x30bc31281050037006c3f1803b107e06ec3fc401b9a62060c0794009803600241cc801c8013001402e83930036001c07b863f05563e8c1c88043002201bc07580e500fe00d400480910f260cfc0f891e109b203fc036409180860024075839300360aac0d4407f83e607b2004c04306860022037c01b00ba0e4c21440038bb21a24139800280bb03ec193801b058d010e00d8763003b03ec19382c68037006c02e807f100619ec003801b0cd60254021805b00a2017400e807f100604f40378223001101be002806d80d600fa021c01b073203ec1ca807f1c2a109c2528097000a0e04057812f015a0f4402183f50285006e048807f1006001c1c0866b0a1e006c00b80fb1eb2197c233819100de0bda00dc0070cd6143c048807f10060e0470a84a500da006c07d8f590cbe119c056819100df12fc002806f0886135200dcef31c2a0cfc252807f000e3fdc43080ad013e385400881e7055e08bc8f087430036053a04fc311021a061c16485ec80db024470a84a5000e19ac28780050022028c07d83911fee1d54085809f00220acc0f382af01fe01b4117814e813f01fc04f40a3800a0e042668f590cbe119c056819100de03040c94091800a001c1c0839307fa107407d8191097e19ac188850f13ea02b404884d50146049c085813f04ae3abc01d40a3832e0ab2048c0070cd60e4c07d8191097e0e340088381012200d45db85990d2618aa048c0cb000a0acc1c9841d00fe200c17a84790c62219c201407f80fe05dc02b811f000e004433580950432024406286d90301025628285770e79024603f8051000e02543358311032205dc02e8005041602442cb85a10a0215dc095409582ee015c08f83950d0e11e41ac407f802209440028007029a082c10c82170dae02542c985990b6213ec090836f071a0644108863f059e05ac15980a301560c6c05b81b71c2a0ca4318833f0d2e0bac03f826882d70c6c048c25101f612fc0d381db05b2024204ac007029a085c00280110cd6048400583730a01002e2ba86891cea08140cd8653012a002c31f817c824309441cf81210dcd053633580070a0a156c2ba9237033902be0c8806f897e1354742814280870c2c14f81f517f6072a01fc1f50586062a004c0af0299001e0218009007e1d8c0034009800a01bc021822b034a00240ff875704a905760b8825a821b07fc1c08393063e097c5fd826880df010c01f806f055901f6123822c80df010c01f806f034a0e4c3b1831f034a3bcc008838102ba01f4086826e82bb06947798297021b159c17e407d801203f42dc8bfb040e0bf41598543055e321c2f5406f800a0d04021803f034a0e4c3b18009063e01bc147829f054204340ae406f8086069401f876300120c7c8b88381038e2fec438404380860184037803f015602f403e803b16f645c45c74043807e1d8c02181b100ea2e2a0abc963085501be021806f140902f6182827a80df0184037404380f606c201fc349008a04240028043007d01f603a81b08087005c021806f836201d44ff4043836201d4376896e807f06c41a483ad05360114237914900f601d40218157007d010e1c98b8a807f01d403d830f162a10a42308963008600fc19984e903063a22021cbe515b6288c191806e807f291c31f830f162a001425483b7085202f4075846112c6010c26c8235043607340b3803e808701ec527821f008601f41958ff920523c44381816b03110d2607e81a500f6005c16341a581fa01d407d40af889e12dc0558d1b0f460a6c00884b7089e02ac68d81a501f60c9c057841d014204f2057c0ab1a3602bc0508fa30275069600b83930e8102be20480af02f20a220a6c0ab029a069472b81830cd643320d2c0ab029a0cac199866b1ca505360558e5b029a436c19d866b21a105360558e5b034a113c0a68f6682a711dc1b591528297435472a815302961c8480943478592095a1a2c12f015903761e080dc86770f1406e433587960372199c3c301b90cbe1df80dc865b118c06e432b879e0372193c51b01b90c9623e84a685f711f41f5403d891600f217cc48d00790bde247803c85cb10dc01e42d58bae00f2157cef309ed068603081a082070dbc08141c380c2070a117c017045d06de08d81b6803f001400f425180c20022014c537005108be0308478831f0df4117406380c60374292851b01f505ee5e38a8e82bb0a7c149828f052e05740bd4131831e04c477782511df904c609882e484d7187c22a4265a1623fb424190b482a3054406e42539e4e100a124c1eb045b0b540edc2bf057a08fa048c249057e08a404882f8834f09fc14081f51b560a0a0c7d03d1dc2094c825418b83ea1bb41144171821a2a5a0a1c29f03d60a82065c5390196046c157841d1d95032e29c82fb004e0304645847b0a72078c0948c7d0339030606581db004e0abc29c80c109da050c8af841d0e01050e00183eb058235ca060c027003e03040ed803d055e14e417b8265045a09ac2008b270c260f8a060c0cb100a318406087b50ddd030663080c70182267c0c540c198c2069c06581db007a009c0a180c1031e09fc0b881b4831f063c115817103fd050e013814314e10bee005819c8217124c08582fa83270c4c192810b0926064c1568059038d0c9617d82570326340c15a43138626095c0fe81bb05690c4e065803a835f))) (q (q (ReplayFast.packedGroup 6 0xacc0c8805d02160c4407d806512da0a4c14581eb011a17a4169825880cb17b418e86a706b501760c88043000a002407d8033053207f40f5805d047e192c0da405d832200cc12b8c9b022d010e0088005001203ec01981fd03d601f2004c01100361d440f38e150c4a002423c91e1018500ce00880c10805006e008801b0182100c02180330036000c10982fc80870014001801b01fa095c0c880fb002207542a885e90ed6042c08b4033803600440e181a501f6267c06080fd03221304002825300b9006e001819101fa006c008834709260d141e8895504ad006e12b82e701fa07542f44013818e1292008c2090022041c02181c7022a01fa008c0330026045c019804f006601940b3819101f6006c2b48011068217c48e280a700ee0a92032c371002100ce008800300660644032824f04ee326c13c40658be200ca02bc07b08bd00ce03581168037004416380cb0086006c0358057006609dc11991c503d207ac2b080fa8067015c089803280af001413f8043003601ac002828100220b1c06581f50456326c0c84033800a0b1c021803312da09f47e58c3b088e0b547a6820d05fe03ea019c043003601ac019401b800a04a400281e300360b1c0218475191631f4106401b8086015c00d847519160bcc7a2405780220b1c06580a5000a07f40028011058e032c02181e30602322c60e80b88087000c0084017848a2d62008c011058e082400b806f04a9005e0c8803b20920ad2008c00503fa005c0088043238a0afc12b8065080500460088089022d004600881071da6071a021c01105ba010400b80570465005e0028283156e0b74008c03b070200140088089002e08cc13e8057008609da02bc12d049d010e11980570a6a068427140178412004404480170a72010c0428389063e03ea021c3690085021612f81bd0499005e00880850112022c02180170389022e1c081e91fd203ec0f58402810b100c254806b070208b40f481eb1fd203ea008c011011602441c08403000a023c0fe8085038d024604580170085023e002896d051609d477d8cfb01f607a47f4408b8022001413b81ab01da09f2008c041022e00140fe8a97000a07f429c81bd002102262ec8f4d0079021608a81ae80ff322c60e4077954615b42b88243099e18a41fd406b80260312034d0cf1fe2120c8654041840600140fe801300d6064402080690de101ae035828880df44ac127406d85a20a8c0a18a4a80d707fc0da8079040d0046008824e80d30aec2c082bd02f6095202fc0e1198d01760c881f505020c343654057810e03ea020c2890eae06b201ec2b501f600f459e8208807b100c009c2b7007a068c1928012807b015c07d803d024e064402080e10531010602e86d5007a046c7e3829d00ae049c02f80050026010406c830705320bec1ec814b00ee037a020c5d900ba046c002804102fe0d940f881b304ba0cf4183823080bf0464050404180ba02ec0dc87350bb20844214403d80260b8c188805701f60a540c840138bb2015400982f9007a165c2d2823880270174009817d056e06fc02086d505ed004e15b805d02363f1c04d805f01320104009863c80bf00f417281488083017408d8fc700ae01542ec821101f60fa402081a31d7a0df4064831b00d20a1c2cc82670a161e1c173856c80bb0594101805f04ae2334036831d00ba1f4417c405d80be01ac198819104ae0f4475e856312aa03f402e85970b421402036c06b0322017c12b83170b4a0bdc02e83d112aa03f2035c2b700be095c034c191063616942cc85a305ee00f41e88ebd00b6191c4aa82870a1603f202fc203058e059412b805701f606442a3805f0da20a4a02fc191102a0a6202ec33105ee00f475e85631e520f5a02dc8a7056d015e2ec83b080a309041078005054e01a44ba401385ca0bda005c61f0025000e005800500060ad437681fc807f03ec16381fd064e1b1c01f4043819e03ea019c1db05ad002e1d68c2f060a0014001800b003a04a422480f9036d002e00583050066070408d80d10026067402f8540806b40440a38fb080670eb46178305000a000c00fc129003b3d9c00e8f5d076e3d7c0c180ab1b9d007619783b91ebd002e1d68c2f060a00140018017137e04a420e8f6707360ee47ae832f1ebd000e001800b000a078c182801f0016001400181e3185e036c18282e901de01ec1bb401b800a078a008c22b022a07fa005c1090e1d000e084870f0005001e74581e11c11000e1d680050269000600380090b7e183c00080610ec5000633580090036007400385bf0c1e004400085e509fe028420480030086361c0c04003810a057a000c0090036007402880070b7e02ac30784e5002214042838033000a30bc0019153001615a418c8577043e1b3401a868913ea0e7c2278a3b033602b41f8840901c60002024c08b030604c2000c33700d60fbc13280010092015c733818321d1015e0b382e10222120c84e8f0d04da023a024cfe31fd63b1413686188003000478e8f6d1ed23dac79680891ea9000e2b7913f000600d43738101051a02842048178806700cc0f281dd0e2e297c0244051800e00242df80110dae19ac5db401b8012001c2df85d10035010e2038bb50e8d006e00480070b7e183c18c80ab0cd60724002844f1006006a00ec009000e16fc307839500b619ac002805700a2) (ReplayFast.packedGroup 6 0x1c403c405b8b4a0c6c01e4057889e00040ad401980320042024c01702a100f601e8099229a00ea01fc005047500f601e809b007e01160228b15061e01c4045859708a20004061403f801e00f404d807100b2022c0228597002a114201ec07f007a015c0388045009200fa01ec0050076016c0378071170a00f44b6405b80fe0ee402d8071008a00fe01f8b15000239a487a833b21d5016e002803b13fa2e140dd896c80af2e144fe85ef17022a3c5bf403f962a00fa024c0710cd602b4052403d810e01bc01e809508b200e42a18ded11d227f201ec06f08b2002406a89ff031a47144d682cb02661fe201bc04f106100d60ca82dc805700ac2a88a02805700ac2a880d2805706ec01d40038056000a018d133000500be0448002804f088c0014015804e0e4c916802f023a04e400a402f8cda0202013c027245a11341fe80010cda001c17b4027a45a113447a82f7023a005600080078106001c19d80148043013c3e9401d8b3e0074051400f80de029c03784b70c4a01bc239808702ca009c29b8159005e0204010809d06ca067400781f68043001420783d1028a1d3c0108b15075615241978480805f009c03286530419009e146806e804b0124012401d831e35ca00bc03b01220b7a001c00323c2009c09e8031039e00bc063821b0362159c1784015a20a442c2418ffa800700ec01381b1002e002400e8a091742005c0048015084a01ec29d88b9076a000c10d8c16803b005c0048057140a37b42a88b98802f005c00a86251b0e14dc1258072802f009c00b83b9162a02ac01a801d201e0cbc80c401d804e005c1dc8b15006a02ac00e8faf065e3ee200ec017162a009c0a0801c806b3ec480881411ebd005e00280171a360bbc1ed8027077200f41d7401f81d601f200ac0b70772016c00a8005002e01c401a8129006e058404780a8802b005c0388005006a007c0f7823d00b6027c00a8061006a019c7d8409f86ca00141108225016209841ee4067a16e023c05481412021018606d84f31bda00ea00fc005002e01c401a801e80b7001400b8071006a04a400e823d03de0c8c030810f010900d600b80b300b612dc25880b7076e01c40028d1b00ce0ebc0818185006a0d3202dc0b7002e02cc04f8071000a02e4039859500b602ec68d90a3052208da05dcd0f09be21040be405b84220ec41ed801700e2157402d8338817312dc00b40b7802e01c40a940b3802e0d9425b817c80ef01d40678cc680cb023c032406380c617ec03b40af809e20ba056c43308a1000e001815680c3000c0e8400980c20022054c0030cf9029e00181d6814b185c00440a38006066a050c263001100b6001802c801b0034004409f80060c0a04dc003015102660018186812f000c39740958c1e0022048c003108d023e0018962811b000c138408b86320022044c5cd0011021e2df8008810b000c55b407f80060cda03ec003057101e600181c880ef000c49b4073a2a60022038c46f001101be295800880db013c416406b809e1fda034c323120d0196001879680c7000c2fe88b280bb013c3f0405b82ea033c1d0401380060204009805a80b30edc395403b800600ea022c045001101464fc800512d20af411e82d6809f27ac002875712b1010e06784468017067c10a40038012002c54d800308e5002e00483050015009e64680088017002400580ab00020eb40138d87227e47841d74027801230bc05e400b80120c14027835f001217442cb82b104d600242e8859708aa00242e880430b260c14617800b004e0eb40e6823704021c74008404f8012002c1d6804f01ce0acc89f404f8012002c1d687b50ba2165c617830506da152a021c009185e0c1400583ad05522b441ea880e80170024182800a80670594039400b8012002c1d68033088a07641238ef31c2a1de2019c009191a0ee402191530b2e115458a824b075a109489f83ff094a0d1401980de8017010c2ce84550892002a021c009024600241828009075a32342248d0b04f60e0a020c11302a900fe01f80411cc20cd4873404180e20374732403fa1c6397c19d90e0807b0cbc0748e52806b060c01a4033869a037403440178baa0022008c1370013004400b8009062a1a52004c005001200ec201803303fa005c12880ed038d00ce12b81fd058e01e415a401b85aa084200bc03d0012061c00281fd007e005c00d80fb0532038401980fb01e20d74201403f822e00f600281fd01f600f40048041003601b407080f0807b0024020803304d206ec11440178012005c020803d000a00fa00bc00503fa010c12b811703fa005c0194043838e0574019801b01f605a412682ed01c233440c8401b801200ec02181c70036013c1a380590559013e00280090022013c02081fd025e03ec5598402809f095c08b8009009e0c8401d404f8012010c00d803b038e173c156401b8412010c02780090082006c019404f800a013c0fe8043050a1d5c114404f83fa010c07d81eb083a1b1c16d83270165010e104804300120b4401e801101f60644027831300c60142027c0fb007a045c0438402808700f416880fb04b605bc027888f04d100ce004803a8037071c0b8825b037608fa004c00303220024163825700220c442a385e909260d1c04040098012006c008899f074a03ec0198005049207f2004c257002200cc00480050086)) (q (ReplayFast.packedGroup 5 0x2d82006c0011355002e000800f0006002c02780cf1da5002e003800f001600ec001801700020034412803700d603846f6874b0a8607ac01c8020801f0004005800300da003c01a8826801f0004009400b80020064005801500122124007800300da0cb43f38129012e01047a380e9088d0066000800b002701b40018115065a3072005c0070002002400580af019e000400480af0006036c768400b883a0004239806e8013002c009800100120212009c013002f000c089832d008500260048b528027002c008803b00122e3a005c00b002227fa005c077000201d44fc802b0b7201ac2f5805f011a03d44f14009805637b2001c0010076000c4b6861b11d1000e00080070012004c001805d002a002c6f08001088e017200ac41d000d000e003841d0026001c0048003043a25ba001c001000e0024005839b0026018c03f90e51ad6438c0178015000641b401f81f921c10056000800700fe018c004800b07360054007901d07be0e3c1628fbc802b001c20e8539044e08440f8808701420072008c009000d00360008050800f001400080070022044c5a980010022001c0898b4f000200440038113010a003482480011699004e000832d12b1001e0028007002325cc008897922c62a3c4ba401192f201a401d400b8002002a003c04b0022001c3768a030be20b5c4d682bb0b0205ea008c6ed001b00044f540078dda2822000c001000e0044043809500b61154013816d0ee9000600980bf002200340038087000a016c01e85d900020054160816308aa07ec36e81990052273a00ac0070026021c04a8e148027001c043809500220064045801500b6115405580131eb204ec02b4013801a016c0088455000e021c055808b000a02d400080150a6e10845da8cd900ad00060088007010e025400c800d000a005402d803d0bb20c2421283b507e201540b18455016a077c00f8635015600040668025005a3d1c8058fff1db2401c023809303a5004601e8011059a0c6a008c007010e022c01e8005001a113c04a8015006204940268053016a0544008842506aa0154012802c802300f42ec819d000e15d479e400d800e00f404380950065001e00a8045000e016c0114007877200f40198007002a00342278048801b0044009913f0e6600f4019801500b6006422a800d0002005c03040078026016c2298173000d00461dc801302e60054008805902720004030d033205e120c7ee4059807a091c00b4011807a091c00a8048800f0164009805b08a2000400383fd002223d2009c0130079005601e8061002a01c40194015801e016c00a4061801e016c030801588a2114c1db801480c3) (q (ReplayFast.packedGroup 2 0x4e001800901ae004a00bc08701161164003821d00fe005c00c841d003a084200cc1bb0025005e0f591c5003d005601d80030012035c00a400f802e0024007803b000606ec00c40178006002400b912b143d00060008b52804300045a3401f8002299200cc00113e5005600089f080270004437400f8002) (ReplayFast.packedGroup 1 0x140088003001e0004037845921090006007800b0002001c043808b08b2000c01d8009002a005c01080190596004c06b81eb238a003200ccfdf0035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32082 : (runProg 6 (evenMask 217) (s32082,get4 s32082 0) p32082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h85 h91 h94 h100 h103 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32082 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4966,(R Z7411 u85 85),(R u1 Z4 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5476 u43 43) u91 91) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1954 104),Z5962,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3328,(R Z6772 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5223 u100 100),(R Z7634 u85 85),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5565 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2308,(R Z6162 u116 116),Z2308,Z2308⟩,⟨Z3825,Z6871,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5315 u91 91) u100 100),(R Z7801 u116 116),(R u65 Z422 65)⟩,⟨Z1433,(R (R (R Z5674 u43 43) u100 100) u107 107),Z1433,Z1433⟩,⟨(R Z2660 u116 116),Z6400,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4372,(R Z6990 u116 116),Z4372,Z4372⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5395,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1712,(R (R Z5799 u43 43) u107 107),Z1712,Z1712⟩,⟨(R u57 Z2941 57),Z6614,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4603 u43 43) u107 107),(R Z7170 u116 116),(R (R Z4603 u43 43) u107 107),(R (R Z4603 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5000 u100 100),(R Z7459 u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R (R Z5495 u91 91) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2072 104),Z6000,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3427,Z6800,Z3427,Z3427⟩⟩,⟨⟨Z295,(R Z5251 u100 100),(R (R Z7658 u85 85) u116 116),Z295⟩,⟨(R u84 Z1209 84),(R Z5586 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6220,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z4104,Z6893,Z4104,Z4104⟩⟩,⟨⟨Z485,Z5335,Z485,Z485⟩,⟨Z1557,(R (R Z5701 u100 100) u127 127),Z1557,Z1557⟩,⟨(R Z2688 u20 20),(R Z6452 u85 85),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4418 u127 127),(R Z7051 u116 116),(R Z4418 u127 127),(R Z4418 u127 127)⟩⟩,⟨⟨(R u71 Z749 71),Z5415,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u100 100),(R (R (R Z5815 u43 43) u107 107) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2961 121),Z6692,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4644,Z7204,Z4644,Z4644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5034,(R Z7508 u85 85),(R u1 Z40 1)⟩,⟨Z1032,Z5513,Z1032,Z1032⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6048,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3506,(R Z6826 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5279 u43 43) u107 107),(R Z7742 u28 28),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5619 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2518 57),(R Z6284 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4244,(R Z6921 u77 77),Z4244,Z4244⟩⟩,⟨⟨(R u12 Z547 12),(R Z5357 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1606,(R Z5748 u117 117),Z1606,Z1606⟩,⟨(R Z2821 u117 117),Z6504,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4476 u100 100),Z7075,(R Z4476 u100 100),(R Z4476 u100 100)⟩⟩,⟨⟨Z800,(R (R (R Z5434 u43 43) u91 91) u107 107),Z800,Z800⟩,⟨Z1822,(R Z5833 u117 117),Z1822,Z1822⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6727,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨(R Z4712 u117 117),Z7262,(R Z4712 u117 117),(R Z4712 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5204 u117 117),(R Z7577 u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5538 u117 117),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z2256,(R Z6108 u77 77),Z2256,Z2256⟩,⟨Z3644,Z6849,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z365 71),Z5298,Z7769,(R u71 Z365 71)⟩,⟨Z1322,(R Z5643 u117 117),Z1322,Z1322⟩,⟨Z2611,(R Z6342 u116 116),Z2611,Z2611⟩,⟨Z4304,Z6952,Z4304,Z4304⟩⟩,⟨⟨Z621,Z5377,Z621,Z621⟩,⟨Z1659,(R Z5782 u127 127),Z1659,Z1659⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6560 u28 28),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨(R Z4540 u117 117),(R Z7131 u28 28),(R Z4540 u117 117),(R Z4540 u117 117)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5453 u91 91) u100 100) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R (R Z5859 u117 117) u127 127),Z1894,Z1894⟩,⟨Z3228,Z6750,Z3228,Z3228⟩,⟨Z4942,(R Z7309 u77 77),Z4942,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4975 u117 117),Z7440,(R u1 Z10 1)⟩,⟨Z915,(R (R (R (R Z5480 u43 43) u91 91) u107 107) u127 127),Z915,Z915⟩,⟨(R u104 Z1963 104),Z5972,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3357,(R (R Z6777 u77 77) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z262,Z5233,(R (R Z7641 u85 85) u116 116),Z262⟩,⟨(R u71 Z1174 71),Z5574,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6176,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3966,Z6880,Z3966,Z3966⟩⟩,⟨⟨Z440,(R Z5319 u91 91),(R Z7828 u116 116),Z440⟩,⟨Z1447,(R (R (R Z5678 u43 43) u100 100) u107 107),Z1447,Z1447⟩,⟨(R Z2664 u116 116),(R Z6412 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4390,(R Z7000 u28 28),Z4390,Z4390⟩⟩,⟨⟨(R u7 Z713 7),(R Z5399 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1729,Z1729⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6626,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R (R Z4612 u43 43) u107 107),(R Z7184 u77 77),(R (R Z4612 u43 43) u107 107),(R (R Z4612 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5010,Z7470,(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),(R (R Z5499 u91 91) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6008,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z3446,(R Z6806 u85 85),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z303 7),(R Z5256 u100 100),(R Z7691 u28 28),(R u7 Z303 7)⟩,⟨(R u84 Z1219 84),(R Z5591 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2454,Z6232,Z2454,Z2454⟩,⟨Z4197,Z6898,Z4197,Z4197⟩⟩,⟨⟨(R Z489 u76 76),(R Z5339 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1574,(R Z5705 u100 100),Z1574,Z1574⟩,⟨Z2735,(R Z6464 u85 85),Z2735,Z2735⟩,⟨(R (R Z4436 u43 43) u107 107),(R Z7057 u77 77),(R (R Z4436 u43 43) u107 107),(R (R Z4436 u43 43) u107 107)⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5419 u91 91) u100 100),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1771,(R Z5819 u117 117),Z1771,Z1771⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6710 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4660 u117 117),(R Z7232 u85 85),(R Z4660 u117 117),(R Z4660 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5042,Z7513,(R u1 Z45 1)⟩,⟨Z1046,(R Z5517 u117 117),Z1046,Z1046⟩,⟨Z2164,(R Z6062 u28 28),Z2164,Z2164⟩,⟨Z3522,Z6833,Z3522,Z3522⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5283 u43 43) u107 107),(R Z7747 u28 28),(R (R u71 Z333 71) u103 103)⟩,⟨(R u121 Z1271 121),(R (R Z5623 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2547 121),Z6296,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4260,(R Z6926 u77 77),Z4260,Z4260⟩⟩,⟨⟨(R u12 Z553 12),(R Z5361 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5755 u43 43) u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2828,Z6518,Z2828,Z2828⟩,⟨(R Z4488 u100 100),(R Z7083 u85 85),(R Z4488 u100 100),(R Z4488 u100 100)⟩⟩,⟨⟨(R Z807 u76 76),(R Z5438 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1832,(R Z5837 u127 127),Z1832,Z1832⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6732 u77 77),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨Z4724,(R Z7270 u116 116),Z4724,Z4724⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5209 u91 91),(R (R Z7595 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u94 94),Z5545,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2260 12),(R Z6122 u85 85),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3651,(R Z6854 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5303 u117 117),Z7779,(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1339 u94 94),(R Z5647 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2619,(R Z6356 u85 85),Z2619,Z2619⟩,⟨(R Z4320 u91 91),(R Z6971 u85 85),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩,⟨⟨Z653,(R Z5381 u127 127),Z653,Z653⟩,⟨(R u1 Z1677 1),Z5786,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2878,(R Z6568 u28 28),Z2878,Z2878⟩,⟨(R Z4551 u127 127),Z7138,(R Z4551 u127 127),(R Z4551 u127 127)⟩⟩,⟨⟨Z864,(R Z5462 u91 91),Z864,Z864⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5863 u117 117),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6755,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨Z4947,(R (R Z7332 u77 77) u85 85),Z4947,Z4947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4981,(R Z7446 u28 28),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R (R Z5484 u91 91) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),Z5980,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,Z6785,Z3378,Z3378⟩⟩,⟨⟨Z269,(R (R Z5238 u43 43) u107 107),(R (R Z7645 u28 28) u85 85),Z269⟩,⟨Z1184,Z5578,Z1184,Z1184⟩,⟨(R Z2347 u77 77),Z6192,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z4068,(R Z6885 u77 77),Z4068,Z4068⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z5323 u91 91) u117 117),(R Z7849 u116 116),(R u12 Z454 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5693 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2669,Z6422,Z2669,Z2669⟩,⟨Z4402,Z7018,Z4402,Z4402⟩⟩,⟨⟨(R u7 Z720 7),(R Z5404 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1746,Z1746⟩,⟨(R u121 Z2953 121),Z6644,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4620 u43 43) u107 107) u127 127),Z7193,(R (R (R Z4620 u43 43) u107 107) u127 127),(R (R (R Z4620 u43 43) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5017 u117 117),(R Z7484 u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),(R (R Z5504 u91 91) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2115 121),(R Z6022 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3471,Z6811,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z315 7),Z5266,Z7699,(R u7 Z315 7)⟩,⟨(R u84 Z1225 84),Z5600,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2485 104),(R (R Z6248 u77 77) u85 85),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z4216,Z6903,Z4216,Z4216⟩⟩,⟨⟨Z493,Z5346,Z493,Z493⟩,⟨Z1581,(R (R Z5717 u43 43) u107 107),Z1581,Z1581⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6480 u85 85),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4456 u117 117),(R Z7062 u77 77),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩,⟨⟨(R u12 Z775 12),(R Z5424 u91 91),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1790 u43 43),Z5823,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z3018,(R Z6715 u77 77),Z3018,Z3018⟩,⟨Z4686,(R Z7250 u28 28),Z4686,Z4686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5052 u117 117),(R Z7527 u28 28),(R u65 Z65 65)⟩,⟨Z1077,(R Z5522 u100 100),Z1077,Z1077⟩,⟨(R Z2183 u110 110),Z6076,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3547,(R Z6840 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z337 7),Z5287,(R (R Z7752 u28 28) u116 116),(R u7 Z337 7)⟩,⟨Z1288,(R Z5631 u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6312 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4272,Z6937,Z4272,Z4272⟩⟩,⟨⟨(R u12 Z561 12),Z5367,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1638,(R (R Z5759 u43 43) u107 107),Z1638,Z1638⟩,⟨Z2836,(R Z6536 u28 28),Z2836,Z2836⟩,⟨Z4514,(R Z7107 u85 85),Z4514,Z4514⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5443 u91 91) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R (R Z5849 u117 117) u127 127),Z1871,Z1871⟩,⟨(R (R Z3119 u116 116) u128 128),Z6740,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R Z4925 u100 100),(R (R Z7295 u77 77) u85 85),(R Z4925 u100 100),(R Z4925 u100 100)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z5213 u43 43) u91 91) u107 107),Z7601,Z141⟩,⟨(R u7 Z1137 7),(R (R Z5552 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6132 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3670,Z6859,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z392 1),(R Z5307 u117 117),(R Z7785 u116 116),(R u1 Z392 1)⟩,⟨Z1355,(R Z5651 u127 127),Z1355,Z1355⟩,⟨Z2629,Z6370,Z2629,Z2629⟩,⟨(R Z4344 u91 91),(R Z6976 u85 85),(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5385 u43 43) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),(R (R Z5791 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6588,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4580,Z7144,Z4580,Z4580⟩⟩,⟨⟨(R u84 Z892 84),(R Z5467 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1924,(R Z5868 u127 127),Z1924,Z1924⟩,⟨Z3318,Z6760,Z3318,Z3318⟩,⟨(R Z4952 u91 91),(R (R Z7355 u28 28) u77 77),(R Z4952 u91 91),(R Z4952 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4989,(R (R Z7451 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R (R Z5490 u91 91) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1996 7),(R Z5990 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,(R Z6794 u85 85),Z3386,Z3386⟩⟩,⟨⟨Z287,(R Z5243 u117 117),(R Z7652 u85 85),Z287⟩,⟨(R Z1203 u20 20),(R Z5582 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2423 u43 43),Z6202,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z4084,(R Z6889 u85 85),Z4084,Z4084⟩⟩,⟨⟨Z473,Z5327,Z473,Z473⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R Z5697 u100 100) u127 127),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨Z2677,(R Z6442 u116 116),Z2677,Z2677⟩,⟨(R Z4407 u117 117),(R Z7041 u85 85),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩,⟨⟨(R u71 Z736 71),Z5410,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1758,Z1758⟩,⟨(R u121 Z2957 121),Z6652,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4632,Z7198,Z4632,Z4632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5021 u43 43) u107 107),(R (R Z7502 u28 28) u85 85),(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5509 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2128 121),Z6032,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3500,(R Z6818 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z319 71),(R Z5273 u117 117),(R Z7735 u28 28),(R u71 Z319 71)⟩,⟨Z1232,Z5615,Z1232,Z1232⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6262 u77 77),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z4228,(R Z6917 u77 77),Z4228,Z4228⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5352 u100 100),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5724 u43 43) u107 107) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u126 Z2813 126),(R Z6492 u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4468 u127 127),(R Z7070 u85 85),(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩,⟨⟨Z788,(R Z5429 u91 91),Z788,Z788⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5828 u117 117),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3029 57),Z6720,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4700,(R (R Z7255 u28 28) u116 116),Z4700,Z4700⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5198,(R Z7537 u116 116),(R u65 Z69 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5528 u100 100) u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2242,(R Z6094 u116 116),Z2242,Z2242⟩,⟨Z3610,(R Z6845 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z361 71),(R Z5291 u127 127),(R Z7763 u28 28),(R u71 Z361 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5639 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2605,Z6324,Z2605,Z2605⟩,⟨Z4288,(R Z6944 u116 116),Z4288,Z4288⟩⟩,⟨⟨Z606,(R (R Z5373 u43 43) u107 107),Z606,Z606⟩,⟨(R (R Z1655 u94 94) u128 128),Z5772,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2850,(R Z6546 u28 28),Z2850,Z2850⟩,⟨Z4530,Z7119,Z4530,Z4530⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5449 u91 91) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,Z5855,Z1879,Z1879⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6745,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4934,(R Z7301 u77 77),Z4934,Z4934⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5218 u91 91) u117 117),Z7612,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5558 u43 43) u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6144,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3795,Z6865,Z3795,Z3795⟩⟩,⟨⟨(R u1 Z404 1),(R Z5311 u127 127),Z7795,(R u1 Z404 1)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5667 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2656,Z6386,Z2656,Z2656⟩,⟨(R Z4361 u91 91),(R Z6982 u28 28),(R Z4361 u91 91),(R Z4361 u91 91)⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R (R (R Z5389 u43 43) u107 107) u127 127),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u65 Z1701 65),(R (R (R Z5795 u43 43) u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2920 104),Z6602,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R Z4596 u43 43) u107 107),Z7155,(R (R Z4596 u43 43) u107 107),(R (R Z4596 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5472 u91 91) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5954,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3322,(R (R Z6767 u77 77) u85 85),Z3322,Z3322⟩,⟨(R (R (R Z4957 u43 43) u91 91) u107 107),(R Z7379 u77 77),(R (R (R Z4957 u43 43) u91 91) u107 107),(R (R (R Z4957 u43 43) u91 91) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4967 u100 100),(R Z7413 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1957,Z5964,Z1957,Z1957⟩,⟨Z3351,(R Z6773 u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5226 u43 43) u107 107),(R Z7636 u85 85),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5570,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z6164 u116 116),Z2310,Z2310⟩,⟨Z3854,(R Z6872 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z427 65),(R Z5316 u91 91),(R Z7813 u116 116),(R u65 Z427 65)⟩,⟨(R u84 Z1435 84),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2661 u116 116),(R Z6404 u85 85),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4376 u100 100),(R Z6994 u28 28),(R Z4376 u100 100),(R Z4376 u100 100)⟩⟩,⟨⟨Z705,(R Z5396 u127 127),Z705,Z705⟩,⟨Z1723,(R (R Z5800 u43 43) u107 107),Z1723,Z1723⟩,⟨(R u57 Z2945 57),Z6620,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4604 u43 43) u107 107),(R Z7173 u77 77),(R (R Z4604 u43 43) u107 107),(R (R Z4604 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5001 u100 100) u127 127),Z7461,(R u65 Z24 65)⟩,⟨(R u84 Z1001 84),(R Z5496 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z2076 104),Z6002,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3428,Z6802,Z3428,Z3428⟩⟩,⟨⟨Z296,(R Z5253 u100 100),(R Z7659 u85 85),Z296⟩,⟨Z1212,(R Z5588 u100 100),Z1212,Z1212⟩,⟨(R (R Z2451 u103 103) u127 127),Z6224,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨(R Z4108 u117 117),Z6894,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z486,(R Z5336 u117 117),Z486,Z486⟩,⟨Z1560,(R (R Z5702 u100 100) u117 117),Z1560,Z1560⟩,⟨(R Z2689 u20 20),(R (R Z6456 u28 28) u85 85),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4420 u127 127),(R Z7053 u77 77),(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5416 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R (R (R Z5816 u43 43) u107 107) u127 127),Z1763,Z1763⟩,⟨(R u121 Z2962 121),(R Z6694 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4648 u127 127),Z7211,(R Z4648 u127 127),(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5036,(R (R Z7510 u85 85) u116 116),(R u1 Z41 1)⟩,⟨Z1038,Z5514,Z1038,Z1038⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6052,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3517,(R (R Z6827 u85 85) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5280 u43 43) u107 107),(R Z7744 u28 28),(R u71 Z327 71)⟩,⟨(R u57 Z1254 57),(R (R Z5620 u43 43) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2535 121),(R (R Z6286 u77 77) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4246,(R (R Z6922 u28 28) u77 77),Z4246,Z4246⟩⟩,⟨⟨(R u12 Z548 12),(R Z5358 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1614,Z5750,Z1614,Z1614⟩,⟨Z2825,Z6506,Z2825,Z2825⟩,⟨(R (R (R Z4478 u43 43) u100 100) u107 107),Z7076,(R (R (R Z4478 u43 43) u100 100) u107 107),(R (R (R Z4478 u43 43) u100 100) u107 107)⟩⟩,⟨⟨Z804,(R Z5435 u91 91),Z804,Z804⟩,⟨Z1826,(R (R Z5834 u117 117) u127 127),Z1826,Z1826⟩,⟨Z3071,Z6728,Z3071,Z3071⟩,⟨(R Z4716 u117 117),(R Z7263 u116 116),(R Z4716 u117 117),(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5205,(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1124 u85 85) u94 94),Z5540,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u12 Z2257 12),Z6112,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3645,Z6850,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z366 71),(R Z5299 u117 117),Z7772,(R u71 Z366 71)⟩,⟨Z1328,Z5644,Z1328,Z1328⟩,⟨(R Z2612 u116 116),(R Z6344 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4306,Z6955,Z4306,Z4306⟩⟩,⟨⟨Z623,(R Z5378 u117 117),Z623,Z623⟩,⟨(R u1 Z1663 1),(R Z5783 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R Z6562 u28 28) u116 116),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z4543,(R Z7133 u28 28),Z4543,Z4543⟩⟩,⟨⟨(R u65 Z851 65),(R Z5454 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z5860,Z1895,Z1895⟩,⟨Z3229,(R Z6752 u85 85),Z3229,Z3229⟩,⟨(R (R Z4943 u43 43) u107 107),(R Z7311 u77 77),(R (R Z4943 u43 43) u107 107),(R (R Z4943 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4977,(R Z7442 u116 116),(R u1 Z11 1)⟩,⟨Z917,(R Z5481 u91 91),Z917,Z917⟩,⟨(R u104 Z1966 104),Z5974,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3372,Z6782,Z3372,Z3372⟩⟩,⟨⟨Z265,(R Z5234 u127 127),(R Z7642 u85 85),Z265⟩,⟨(R u71 Z1175 71),Z5575,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6180,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z4056,(R Z6881 u116 116),Z4056,Z4056⟩⟩,⟨⟨Z450,(R Z5320 u91 91),(R Z7830 u116 116),Z450⟩,⟨Z1459,(R (R (R (R Z5679 u43 43) u100 100) u107 107) u127 127),Z1459,Z1459⟩,⟨Z2665,Z6416,Z2665,Z2665⟩,⟨Z4392,Z7001,Z4392,Z4392⟩⟩,⟨⟨(R u7 Z714 7),Z5401,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,(R (R Z5804 u43 43) u107 107),Z1734,Z1734⟩,⟨(R u121 Z2949 121),Z6628,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4614 u43 43) u107 107),(R Z7185 u77 77),(R (R Z4614 u43 43) u107 107),(R (R Z4614 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5013,(R Z7472 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),(R Z5500 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6014,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3447,(R Z6808 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5257 u100 100) u127 127),(R Z7693 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z1220 84),(R Z5596 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6236 u77 77),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4200,(R Z6899 u116 116),Z4200,Z4200⟩⟩,⟨⟨(R Z490 u76 76),(R Z5340 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1577,(R (R Z5706 u100 100) u127 127),Z1577,Z1577⟩,⟨Z2738,(R Z6466 u85 85),Z2738,Z2738⟩,⟨Z4440,(R (R Z7058 u28 28) u77 77),Z4440,Z4440⟩⟩,⟨⟨(R u12 Z770 12),(R Z5421 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1787 u43 43),Z5820,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6712 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4664,Z7244,Z4664,Z4664⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5045,Z7515,(R u65 Z62 65)⟩,⟨Z1047,Z5518,Z1047,Z1047⟩,⟨Z2166,(R Z6064 u28 28),Z2166,Z2166⟩,⟨Z3524,Z6835,Z3524,Z3524⟩⟩,⟨⟨Z334,(R (R (R Z5284 u43 43) u107 107) u127 127),(R Z7748 u28 28),Z334⟩,⟨(R u121 Z1279 121),(R (R (R Z5624 u43 43) u107 107) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2548 121),Z6300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4264,(R Z6928 u77 77),Z4264,Z4264⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5362 u100 100) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z5756 u43 43) u107 107),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2829,Z6524,Z2829,Z2829⟩,⟨(R Z4490 u100 100),Z7084,(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5439 u91 91) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1833,Z5838,Z1833,Z1833⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6733,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨(R Z4732 u127 127),Z7274,(R Z4732 u127 127),(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5210 u91 91) u100 100),(R Z7596 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z5549,Z1129,Z1129⟩,⟨(R u12 Z2261 12),(R Z6124 u85 85),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3663,Z6855,Z3663,Z3663⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5304,(R Z7780 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1340 u94 94),(R Z5648 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2620,Z6360,Z2620,Z2620⟩,⟨(R (R Z4322 u91 91) u100 100),(R (R Z6972 u28 28) u85 85),(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨Z654,(R (R Z5382 u43 43) u107 107),Z654,Z654⟩,⟨(R u1 Z1678 1),(R Z5787 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2885,Z6572,Z2885,Z2885⟩,⟨(R (R Z4554 u43 43) u107 107),Z7139,(R (R Z4554 u43 43) u107 107),(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨Z882,(R (R (R Z5464 u43 43) u91 91) u107 107),Z882,Z882⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5864 u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6756,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z4949,(R (R Z7334 u77 77) u85 85),Z4949,Z4949⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4982 u43 43) u107 107),(R Z7447 u28 28),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),(R Z5485 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5982 u85 85),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,Z6786,Z3382,Z3382⟩⟩,⟨⟨Z270,Z5239,(R (R Z7648 u28 28) u85 85),Z270⟩,⟨Z1197,Z5579,Z1197,Z1197⟩,⟨Z2401,(R Z6194 u28 28),Z2401,Z2401⟩,⟨Z4072,Z6886,Z4072,Z4072⟩⟩,⟨⟨(R u12 Z456 12),(R Z5324 u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5694 u100 100) u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2671,Z6424,Z2671,Z2671⟩,⟨Z4404,(R Z7036 u116 116),Z4404,Z4404⟩⟩,⟨⟨(R u7 Z722 7),Z5406,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R (R Z5808 u43 43) u107 107),Z1755,Z1755⟩,⟨(R u121 Z2954 121),(R Z6646 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4624,Z7194,Z4624,Z4624⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5018,(R Z7486 u116 116),(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5505 u91 91) u117 117) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2117 121),(R Z6024 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3472,Z6812,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5268 u43 43) u107 107),Z7701,(R u7 Z316 7)⟩,⟨(R u84 Z1226 84),Z5602,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2487,(R Z6252 u77 77),Z2487,Z2487⟩,⟨(R (R Z4217 u43 43) u107 107),(R Z6905 u85 85),(R (R Z4217 u43 43) u107 107),(R (R Z4217 u43 43) u107 107)⟩⟩,⟨⟨(R u12 Z496 12),Z5349,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1582,(R (R Z5719 u43 43) u107 107),Z1582,Z1582⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6484 u85 85),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4457,(R Z7064 u77 77),Z4457,Z4457⟩⟩,⟨⟨(R u12 Z777 12),(R Z5425 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1791 u43 43),(R Z5824 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z3019 57),Z6716,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4688,(R Z7251 u28 28),Z4688,Z4688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5054,(R (R Z7529 u28 28) u116 116),(R u65 Z66 65)⟩,⟨Z1079,(R (R (R Z5523 u43 43) u100 100) u107 107),Z1079,Z1079⟩,⟨(R Z2185 u110 110),Z6080,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3548,(R Z6841 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z339 7),(R Z5288 u117 117),(R Z7753 u28 28),(R u7 Z339 7)⟩,⟨Z1296,Z5632,Z1296,Z1296⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6316,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4276,Z6939,Z4276,Z4276⟩⟩,⟨⟨(R u12 Z564 12),Z5368,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1640,(R (R (R Z5760 u43 43) u107 107) u127 127),Z1640,Z1640⟩,⟨Z2839,(R Z6538 u28 28),Z2839,Z2839⟩,⟨(R (R Z4518 u43 43) u107 107),(R (R Z7108 u28 28) u85 85),(R (R Z4518 u43 43) u107 107),(R (R Z4518 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5445 u43 43) u91 91) u100 100) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,(R Z5852 u127 127),Z1873,Z1873⟩,⟨(R Z3121 u116 116),Z6741,(R Z3121 u116 116),(R Z3121 u116 116)⟩,⟨Z4927,(R (R Z7297 u28 28) u77 77),Z4927,Z4927⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5214 u91 91),Z7602,(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5554 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6136,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3750,Z6860,Z3750,Z3750⟩⟩,⟨⟨(R u1 Z398 1),(R Z5308 u117 117),Z7791,(R u1 Z398 1)⟩,⟨Z1358,(R Z5652 u127 127),Z1358,Z1358⟩,⟨Z2632,Z6374,Z2632,Z2632⟩,⟨(R Z4352 u91 91),(R Z6978 u85 85),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5386 u43 43) u107 107) u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1695 65),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6592,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R (R Z4590 u43 43) u107 107),(R Z7150 u116 116),(R (R Z4590 u43 43) u107 107),(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5468 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,(R Z5869 u117 117),Z1931,Z1931⟩,⟨Z3319,Z6761,Z3319,Z3319⟩,⟨(R Z4953 u91 91),(R (R Z7358 u28 28) u77 77),(R Z4953 u91 91),(R Z4953 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4990 u127 127),(R Z7452 u28 28),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z5492 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1997 7),(R Z5992 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,Z6795,Z3388,Z3388⟩⟩,⟨⟨Z290,Z5245,(R Z7653 u85 85),Z290⟩,⟨(R Z1205 u20 20),(R (R Z5583 u117 117) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2425,Z6204,Z2425,Z2425⟩,⟨(R (R Z4088 u43 43) u107 107),Z6890,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨Z476,(R Z5328 u100 100),Z476,Z476⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R Z5698 u100 100) u117 117),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2678,(R Z6444 u116 116),Z2678,Z2678⟩,⟨(R Z4408 u117 117),(R Z7043 u28 28),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5411 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1759 u100 100),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2958 121),Z6664,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4634 u117 117),Z7199,(R Z4634 u117 117),(R Z4634 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5022 u43 43) u107 107),(R Z7503 u85 85),(R u1 Z37 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5510,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨Z3501,(R Z6820 u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z320 71),Z5275,(R Z7737 u28 28),(R u71 Z320 71)⟩,⟨Z1235,(R Z5616 u127 127),Z1235,Z1235⟩,⟨Z2507,(R Z6264 u77 77),Z2507,Z2507⟩,⟨Z4236,(R Z6918 u77 77),Z4236,Z4236⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5353 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1603 u127 127),Z5736,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2815 126),(R Z6494 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4470 u100 100),(R Z7072 u28 28),(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩,⟨⟨Z794,(R (R Z5430 u91 91) u127 127),Z794,Z794⟩,⟨(R (R Z1817 u103 103) u107 107),Z5829,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z3031 57),Z6722,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4704,(R Z7256 u28 28),Z4704,Z4704⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5199 u43 43) u107 107),(R Z7567 u85 85),(R u65 Z70 65)⟩,⟨Z1114,(R Z5530 u100 100),Z1114,Z1114⟩,⟨Z2253,(R Z6096 u116 116),Z2253,Z2253⟩,⟨Z3613,(R (R Z6846 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z362 71),Z5293,(R (R Z7764 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5640,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2607 u116 116),Z6328,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4292,(R Z6947 u85 85),Z4292,Z4292⟩⟩,⟨⟨Z609,Z5374,Z609,Z609⟩,⟨(R (R Z1656 u94 94) u128 128),Z5777,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2858,(R Z6548 u28 28),Z2858,Z2858⟩,⟨Z4531,(R Z7128 u28 28),Z4531,Z4531⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1885,(R Z5856 u127 127),Z1885,Z1885⟩,⟨(R u126 Z3197 126),(R Z6746 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4935,(R Z7303 u77 77),Z4935,Z4935⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5220 u91 91),(R Z7621 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5561,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6148,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3800,Z6866,Z3800,Z3800⟩⟩,⟨⟨(R u1 Z405 1),(R Z5312 u127 127),(R Z7796 u116 116),(R u1 Z405 1)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5670 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2657,Z6392,Z2657,Z2657⟩,⟨(R Z4363 u91 91),Z6983,(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z5390,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5796 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6604,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4598 u43 43) u107 107),(R Z7156 u116 116),(R (R Z4598 u43 43) u107 107),(R (R Z4598 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5956,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3324,(R Z6768 u77 77),Z3324,Z3324⟩,⟨(R Z4961 u91 91),(R (R Z7381 u77 77) u116 116),(R Z4961 u91 91),(R Z4961 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4968,(R Z7425 u85 85),(R u1 Z6 1)⟩,⟨Z908,(R (R (R Z5478 u43 43) u91 91) u107 107),Z908,Z908⟩,⟨Z1960,(R Z5968 u77 77),Z1960,Z1960⟩,⟨Z3352,(R Z6775 u77 77),Z3352,Z3352⟩⟩,⟨⟨Z247,Z5227,(R Z7637 u85 85),Z247⟩,⟨(R u71 Z1165 71),(R Z5571 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2313,Z6168,Z2313,Z2313⟩,⟨Z3866,Z6878,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z428 65),(R Z5317 u91 91),(R Z7821 u116 116),(R u65 Z428 65)⟩,⟨(R u84 Z1438 84),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2662 u116 116),Z6408,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4380,(R Z6997 u28 28),Z4380,Z4380⟩⟩,⟨⟨(R u7 Z707 7),Z5397,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R (R (R Z5801 u43 43) u107 107) u127 127),Z1724,Z1724⟩,⟨(R u57 Z2946 57),(R Z6622 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4608 u43 43) u107 107) u117 117),(R (R Z7176 u77 77) u85 85),(R (R (R Z4608 u43 43) u107 107) u117 117),(R (R (R Z4608 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5002,Z7465,(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R Z5497 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6004,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z3443,Z6803,Z3443,Z3443⟩⟩,⟨⟨Z297,(R (R Z5254 u100 100) u117 117),(R Z7672 u85 85),Z297⟩,⟨(R u84 Z1215 84),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z6226 u116 116),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z4112,Z6895,Z4112,Z4112⟩⟩,⟨⟨(R Z487 u76 76),Z5337,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1564,(R (R Z5703 u100 100) u117 117),Z1564,Z1564⟩,⟨Z2731,(R Z6460 u85 85),Z2731,Z2731⟩,⟨Z4428,(R Z7054 u77 77),Z4428,Z4428⟩⟩,⟨⟨(R Z754 u77 77),(R Z5417 u127 127),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R Z1764 u100 100),Z5817,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2963 121),(R Z6704 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4652,(R Z7217 u28 28),Z4652,Z4652⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5040,(R Z7511 u85 85),(R u1 Z42 1)⟩,⟨Z1041,Z5515,Z1041,Z1041⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6056 u85 85),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3519,Z6830,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5281 u43 43) u107 107) u117 117),(R Z7745 u28 28),(R u71 Z328 71)⟩,⟨(R u121 Z1268 121),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2541 121),(R (R Z6288 u77 77) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4248,(R Z6923 u77 77),Z4248,Z4248⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5359 u100 100) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z5752 u127 127),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2826,Z6508,Z2826,Z2826⟩,⟨(R (R (R Z4480 u43 43) u100 100) u107 107),Z7078,(R (R (R Z4480 u43 43) u100 100) u107 107),(R (R (R Z4480 u43 43) u100 100) u107 107)⟩⟩,⟨⟨(R Z805 u76 76),(R Z5436 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1827,Z5835,Z1827,Z1827⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6729 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨(R (R Z4718 u117 117) u127 127),Z7265,(R (R Z4718 u117 117) u127 127),(R (R Z4718 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5206,(R Z7590 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5542 u43 43) u107 107),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u12 Z2258 12),Z6114,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3647,Z6852,Z3647,Z3647⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5300,(R Z7774 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1336 u94 94),Z5645,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2613,Z6348,Z2613,Z2613⟩,⟨(R Z4312 u127 127),(R Z6957 u116 116),(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩,⟨⟨Z625,Z5379,Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z5784 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2876 u103 103) u127 127),(R (R Z6564 u28 28) u116 116),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4544,(R Z7134 u28 28),Z4544,Z4544⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z5861 u127 127),Z1897,Z1897⟩,⟨Z3230,Z6753,Z3230,Z3230⟩,⟨Z4944,(R (R Z7320 u77 77) u85 85),Z4944,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4978 u127 127),(R Z7444 u28 28),(R u1 Z13 1)⟩,⟨Z932,(R Z5482 u91 91),Z932,Z932⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨Z3373,(R Z6783 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z267,(R Z5235 u100 100),(R (R Z7643 u28 28) u85 85),Z267⟩,⟨(R Z1177 u85 85),(R Z5576 u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6184,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z4060,(R Z6883 u116 116),Z4060,Z4060⟩⟩,⟨⟨(R u12 Z452 12),(R Z5321 u91 91),(R Z7838 u116 116),(R u12 Z452 12)⟩,⟨Z1461,(R Z5685 u100 100),Z1461,Z1461⟩,⟨Z2667,Z6418,Z2667,Z2667⟩,⟨Z4396,Z7003,Z4396,Z4396⟩⟩,⟨⟨(R u7 Z716 7),(R Z5402 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z5805 u43 43) u107 107),Z1743,Z1743⟩,⟨(R u121 Z2950 121),Z6632,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4615 u43 43) u107 107),Z7191,(R (R Z4615 u43 43) u107 107),(R (R Z4615 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5015,Z7475,(R u65 Z30 65)⟩,⟨(R u84 Z1010 84),(R Z5501 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨Z3469,Z6809,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z5259 u43 43) u107 107),(R (R Z7695 u28 28) u116 116),(R u7 Z313 7)⟩,⟨(R u84 Z1221 84),(R (R Z5597 u100 100) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6240 u77 77),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4204,Z6900,Z4204,Z4204⟩⟩,⟨⟨Z491,(R (R Z5343 u43 43) u107 107),Z491,Z491⟩,⟨Z1578,(R (R Z5707 u100 100) u127 127),Z1578,Z1578⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6468 u85 85),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4448,(R Z7059 u77 77),Z4448,Z4448⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5422 u43 43) u91 91) u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1788,Z5821,Z1788,Z1788⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6713,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4679 u117 117),(R Z7248 u28 28),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5049,Z7518,(R u65 Z63 65)⟩,⟨Z1049,Z5519,Z1049,Z1049⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨Z3545,(R Z6837 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z335 7),Z5285,(R Z7750 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),Z5626,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2560,(R Z6304 u85 85),Z2560,Z2560⟩,⟨(R Z4266 u100 100),(R Z6934 u85 85),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨(R u12 Z557 12),Z5363,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5757 u43 43) u107 107) u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2830,(R Z6528 u116 116),Z2830,Z2830⟩,⟨(R Z4496 u100 100),(R Z7095 u85 85),(R Z4496 u100 100),(R Z4496 u100 100)⟩⟩,⟨⟨(R Z810 u76 76),(R Z5441 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1834,Z5841,Z1834,Z1834⟩,⟨Z3107,Z6735,Z3107,Z3107⟩,⟨Z4921,(R Z7276 u116 116),Z4921,Z4921⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5211 u91 91),Z7597,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5550 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2262 12),Z6126,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3666,Z6856,Z3666,Z3666⟩⟩,⟨⟨Z387,Z5305,Z7781,Z387⟩,⟨Z1352,(R (R Z5649 u117 117) u127 127),Z1352,Z1352⟩,⟨Z2622,(R Z6364 u28 28),Z2622,Z2622⟩,⟨(R Z4328 u91 91),(R Z6973 u85 85),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩,⟨⟨Z657,(R (R Z5383 u43 43) u107 107),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5788 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6576,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4566,Z7142,Z4566,Z4566⟩⟩,⟨⟨(R Z885 u20 20),(R Z5465 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1922 u117 117),Z5866,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6757,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z4950,(R Z7344 u77 77),Z4950,Z4950⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4983,(R Z7449 u28 28),(R u1 Z17 1)⟩,⟨Z943,(R Z5486 u91 91),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5984 u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,Z6789,Z3384,Z3384⟩⟩,⟨⟨Z271,Z5240,(R (R (R Z7650 u28 28) u85 85) u116 116),Z271⟩,⟨Z1198,(R Z5580 u127 127),Z1198,Z1198⟩,⟨Z2404,(R Z6196 u28 28),Z2404,Z2404⟩,⟨(R Z4076 u100 100),Z6887,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨Z459,(R Z5325 u91 91),Z459,Z459⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5695 u100 100),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2672,Z6428,Z2672,Z2672⟩,⟨(R Z4405 u117 117),(R Z7037 u77 77),(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5407 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R (R Z5809 u43 43) u107 107),Z1756,Z1756⟩,⟨(R u121 Z2955 121),(R Z6648 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4628,Z7195,Z4628,Z4628⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5019,(R Z7489 u85 85),(R u65 Z34 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5506 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2119 121),Z6026,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3489,(R Z6816 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z317 7),Z5270,Z7702,(R u7 Z317 7)⟩,⟨(R u84 Z1227 84),Z5606,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2489 104),(R (R Z6256 u28 28) u77 77),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨(R (R Z4220 u43 43) u107 107),Z6906,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨(R u12 Z499 12),Z5350,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1600 u91 91),(R (R Z5720 u43 43) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2809 126),(R (R Z6486 u85 85) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4460,(R (R Z7066 u77 77) u116 116),Z4460,Z4460⟩⟩,⟨⟨Z782,(R Z5426 u91 91),Z782,Z782⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5826,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3020 57),Z6717,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4691 u127 127),(R Z7253 u28 28),(R Z4691 u127 127),(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5056 u127 127),Z7532,(R u65 Z67 65)⟩,⟨Z1082,(R Z5525 u100 100),Z1082,Z1082⟩,⟨(R Z2187 u110 110),Z6086,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3550,(R Z6842 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z340 7),Z5289,(R Z7755 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5636,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6318,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4279 u43 43) u107 107),Z6940,(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z5369 u117 117),(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨Z1649,(R Z5764 u117 117),Z1649,Z1649⟩,⟨Z2840,(R Z6542 u28 28),Z2840,Z2840⟩,⟨Z4524,(R Z7109 u85 85),Z4524,Z4524⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5446 u91 91) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1874,(R Z5853 u117 117),Z1874,Z1874⟩,⟨(R (R Z3123 u116 116) u128 128),Z6742,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨(R (R Z4928 u43 43) u107 107),(R Z7298 u77 77),(R (R Z4928 u43 43) u107 107),(R (R Z4928 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5215 u91 91),(R Z7603 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1141 7),(R (R Z5556 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6138,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3754,(R Z6861 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z5309 u117 117) u127 127),(R Z7792 u116 116),(R u1 Z401 1)⟩,⟨Z1359,(R Z5661 u100 100),Z1359,Z1359⟩,⟨Z2633,Z6376,Z2633,Z2633⟩,⟨(R (R Z4356 u91 91) u117 117),(R (R Z6980 u85 85) u116 116),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5387 u43 43) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),(R (R Z5793 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2907 104),(R Z6596 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4592 u43 43) u107 107),Z7152,(R (R Z4592 u43 43) u107 107),(R (R Z4592 u43 43) u107 107)⟩⟩,⟨⟨Z897,(R (R Z5469 u91 91) u117 117),Z897,Z897⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z5871 u117 117) u127 127),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3320,(R Z6762 u116 116),Z3320,Z3320⟩,⟨(R (R Z4954 u91 91) u100 100),(R Z7363 u77 77),(R (R Z4954 u91 91) u100 100),(R (R Z4954 u91 91) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4993 u43 43) u100 100) u107 107),Z7453,(R u65 Z21 65)⟩,⟨(R u84 Z997 84),(R (R Z5493 u91 91) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z2070 104),Z5996,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3390,Z6797,Z3390,Z3390⟩⟩,⟨⟨Z293,(R Z5246 u127 127),(R Z7654 u85 85),Z293⟩,⟨Z1206,Z5584,Z1206,Z1206⟩,⟨(R Z2427 u43 43),Z6208,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z4092,(R Z6891 u28 28),Z4092,Z4092⟩⟩,⟨⟨Z483,(R (R Z5331 u43 43) u107 107),Z483,Z483⟩,⟨Z1553,(R Z5699 u100 100),Z1553,Z1553⟩,⟨Z2680,Z6446,Z2680,Z2680⟩,⟨Z4412,Z7044,Z4412,Z4412⟩⟩,⟨⟨(R u71 Z740 71),(R Z5413 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1760 u100 100),(R (R (R (R Z5813 u43 43) u107 107) u117 117) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2959 121),(R Z6668 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4636 u117 117),(R Z7200 u116 116),(R Z4636 u117 117),(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5027 u43 43) u107 107),(R Z7505 u85 85),(R u1 Z38 1)⟩,⟨Z1024,Z5511,Z1024,Z1024⟩,⟨Z2140,(R Z6040 u77 77),Z2140,Z2140⟩,⟨Z3503,(R Z6822 u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5277 u43 43) u107 107),(R (R Z7739 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R (R Z5617 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2509 57),(R Z6268 u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4239 u117 117),(R Z6919 u77 77),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5354 u43 43) u100 100) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5739 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u126 Z2816 126),(R Z6496 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4472 u100 100),Z7073,(R Z4472 u100 100),(R Z4472 u100 100)⟩⟩,⟨⟨Z798,(R (R Z5431 u91 91) u100 100),Z798,Z798⟩,⟨Z1820,(R Z5831 u127 127),Z1820,Z1820⟩,⟨(R u57 Z3033 57),Z6724,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4707 u127 127),Z7257,(R Z4707 u127 127),(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5200,(R Z7571 u85 85),(R u65 Z71 65)⟩,⟨Z1118,(R (R Z5531 u100 100) u127 127),Z1118,Z1118⟩,⟨Z2254,Z6100,Z2254,Z2254⟩,⟨Z3632,(R Z6847 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z363 71),(R Z5294 u117 117),(R Z7765 u28 28),(R u71 Z363 71)⟩,⟨Z1316,Z5641,Z1316,Z1316⟩,⟨(R Z2608 u116 116),Z6336,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4296,(R Z6949 u28 28),Z4296,Z4296⟩⟩,⟨⟨Z615,Z5375,Z615,Z615⟩,⟨(R Z1657 u128 128),(R Z5779 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6554 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z4536,(R Z7129 u28 28),Z4536,Z4536⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5451 u91 91) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R Z5857 u117 117),Z1888,Z1888⟩,⟨(R u126 Z3204 126),(R Z6748 u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4937 u91 91),(R (R Z7305 u77 77) u116 116),(R Z4937 u91 91),(R Z4937 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5221 u91 91) u127 127),Z7622,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5562 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z6156,Z2295,Z2295⟩,⟨Z3823,(R Z6867 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z415 65),(R Z5313 u91 91),Z7797,(R u65 Z415 65)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R Z5672 u43 43) u100 100) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2658,(R Z6394 u116 116),Z2658,Z2658⟩,⟨(R Z4364 u91 91),Z6985,(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5392,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5797 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2939 57),Z6606,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4600 u43 43) u107 107),(R Z7161 u116 116),(R (R Z4600 u43 43) u107 107),(R (R Z4600 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1951 104),Z5958,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3325,(R (R Z6769 u28 28) u77 77),Z3325,Z3325⟩,⟨(R Z4964 u91 91),(R (R Z7393 u77 77) u116 116),(R Z4964 u91 91),(R Z4964 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4971,(R (R Z7432 u85 85) u116 116),(R u1 Z7 1)⟩,⟨Z910,(R (R (R Z5479 u43 43) u91 91) u107 107),Z910,Z910⟩,⟨(R u104 Z1962 104),Z5970,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3353,(R Z6776 u77 77),Z3353,Z3353⟩⟩,⟨⟨Z261,(R Z5231 u117 117),(R Z7639 u85 85),Z261⟩,⟨(R u71 Z1172 71),(R Z5573 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6172 u77 77),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3868,(R Z6879 u116 116),Z3868,Z3868⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z5318 u43 43) u91 91) u107 107),Z7822,(R Z436 u77 77)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R (R Z5677 u43 43) u100 100) u107 107),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2663 u116 116),(R Z6410 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4388 u43 43) u107 107),(R (R Z6999 u28 28) u116 116),(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z710 7),Z5398,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R (R Z5802 u43 43) u107 107),Z1726,Z1726⟩,⟨(R u57 Z2947 57),(R Z6624 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4610 u43 43) u107 107),(R Z7179 u77 77),(R (R Z4610 u43 43) u107 107),(R (R Z4610 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5006,(R Z7466 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),(R (R Z5498 u91 91) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6006,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3445,(R Z6804 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z298,(R Z5255 u100 100),(R Z7690 u28 28),Z298⟩,⟨Z1217,(R Z5590 u100 100),Z1217,Z1217⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6228 u116 116),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z4192,Z6897,Z4192,Z4192⟩⟩,⟨⟨(R Z488 u76 76),Z5338,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1566,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1566,Z1566⟩,⟨Z2732,(R Z6462 u85 85),Z2732,Z2732⟩,⟨Z4432,(R (R Z7056 u77 77) u85 85),Z4432,Z4432⟩⟩,⟨⟨Z758,(R Z5418 u91 91),Z758,Z758⟩,⟨Z1765,Z5818,Z1765,Z1765⟩,⟨(R u121 Z2964 121),Z6708,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4656,(R Z7227 u85 85),Z4656,Z4656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5041 u127 127),(R Z7512 u28 28),(R u1 Z43 1)⟩,⟨Z1044,Z5516,Z1044,Z1044⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6060,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3521,Z6832,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5282 u43 43) u107 107),(R (R Z7746 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),(R (R Z5622 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2542 121),(R Z6292 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4256 u91 91),(R Z6925 u77 77),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5360 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5754 u43 43) u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2827,Z6512,Z2827,Z2827⟩,⟨(R Z4484 u100 100),(R Z7080 u116 116),(R Z4484 u100 100),(R Z4484 u100 100)⟩⟩,⟨⟨(R Z806 u76 76),(R Z5437 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1828,(R Z5836 u127 127),Z1828,Z1828⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6731,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨(R (R Z4720 u117 117) u127 127),Z7269,(R (R Z4720 u117 117) u127 127),(R (R Z4720 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5208 u91 91),(R Z7593 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5544,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2259,Z6116,Z2259,Z2259⟩,⟨Z3649,Z6853,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z368 71),Z5301,Z7778,(R u71 Z368 71)⟩,⟨(R Z1337 u94 94),(R Z5646 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2617,Z6352,Z2617,Z2617⟩,⟨(R Z4316 u91 91),(R Z6959 u85 85),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨Z652,Z5380,Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5785 u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6566 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z4548,(R (R Z7135 u28 28) u116 116),Z4548,Z4548⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z5460 u91 91) u117 117),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1919 u103 103),(R Z5862 u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3231,(R Z6754 u28 28),Z3231,Z3231⟩,⟨Z4946,(R Z7323 u77 77),Z4946,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4979 u100 100),(R Z7445 u28 28),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R Z5483 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1975 u110 110),Z5978,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3376,Z6784,Z3376,Z3376⟩⟩,⟨⟨Z268,Z5237,(R (R Z7644 u28 28) u85 85),Z268⟩,⟨Z1182,(R Z5577 u117 117),Z1182,Z1182⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6188 u85 85),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨(R Z4064 u91 91),Z6884,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5322 u91 91),(R Z7842 u116 116),(R u12 Z453 12)⟩,⟨Z1464,(R Z5691 u100 100),Z1464,Z1464⟩,⟨Z2668,Z6420,Z2668,Z2668⟩,⟨Z4400,(R Z7007 u116 116),Z4400,Z4400⟩⟩,⟨⟨(R u7 Z719 7),Z5403,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R (R Z5806 u43 43) u107 107) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2951 121),Z6638,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4616 u43 43) u107 107),(R Z7192 u28 28),(R (R Z4616 u43 43) u107 107),(R (R Z4616 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5016,(R Z7477 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),(R (R Z5502 u91 91) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2089 57),Z6020,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3470,Z6810,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z314 7),(R Z5264 u117 117),(R Z7696 u28 28),(R u7 Z314 7)⟩,⟨Z1223,(R (R Z5599 u43 43) u107 107),Z1223,Z1223⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6244 u77 77),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4208 u100 100),(R Z6901 u77 77),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩,⟨⟨(R Z492 u76 76),Z5344,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1579,Z5715,Z1579,Z1579⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6472 u85 85),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4452,(R Z7061 u77 77),Z4452,Z4452⟩⟩,⟨⟨Z774,(R Z5423 u91 91),Z774,Z774⟩,⟨(R Z1789 u43 43),(R Z5822 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6714,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4683,(R Z7249 u28 28),Z4683,Z4683⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5051 u117 117),(R Z7520 u116 116),(R u65 Z64 65)⟩,⟨Z1076,(R Z5520 u127 127),Z1076,Z1076⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨Z3546,(R Z6839 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z336 7),Z5286,(R Z7751 u28 28),(R u7 Z336 7)⟩,⟨(R Z1282 u91 91),(R Z5628 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2576,Z6308,Z2576,Z2576⟩,⟨(R Z4268 u100 100),(R Z6936 u28 28),(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5364 u43 43) u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1637,(R (R Z5758 u43 43) u107 107),Z1637,Z1637⟩,⟨Z2833,Z6532,Z2833,Z2833⟩,⟨(R Z4506 u100 100),(R Z7097 u28 28),(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩,⟨⟨Z811,(R (R Z5442 u91 91) u127 127),Z811,Z811⟩,⟨Z1838,(R Z5848 u117 117),Z1838,Z1838⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6738 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨Z4924,(R Z7288 u116 116),Z4924,Z4924⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5212 u91 91),Z7598,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5551 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2280,(R Z6130 u28 28),Z2280,Z2280⟩,⟨Z3668,Z6857,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z389 1),(R Z5306 u127 127),Z7783,(R u1 Z389 1)⟩,⟨Z1353,Z5650,Z1353,Z1353⟩,⟨Z2623,Z6368,Z2623,Z2623⟩,⟨(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z6975 u85 85),(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩,⟨⟨Z663,(R (R Z5384 u43 43) u107 107),Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5790 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6580,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨Z4568,(R Z7143 u116 116),Z4568,Z4568⟩⟩,⟨⟨(R Z887 u20 20),(R Z5466 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5867 u127 127),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z6758,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R Z4951 u127 127),(R (R Z7354 u28 28) u77 77),(R Z4951 u127 127),(R Z4951 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4985,(R Z7450 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),(R (R Z5487 u91 91) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1995 7),Z5988,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,(R Z6791 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z285,Z5241,(R (R Z7651 u28 28) u85 85),Z285⟩,⟨Z1202,(R Z5581 u117 117),Z1202,Z1202⟩,⟨Z2415,Z6200,Z2415,Z2415⟩,⟨Z4080,Z6888,Z4080,Z4080⟩⟩,⟨⟨Z472,(R (R Z5326 u91 91) u127 127),Z472,Z472⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5696 u100 100),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2674,Z6440,Z2674,Z2674⟩,⟨(R Z4406 u117 117),Z7038,(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩,⟨⟨(R u7 Z725 7),Z5409,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R (R (R Z5810 u43 43) u107 107) u127 127),Z1757,Z1757⟩,⟨(R u121 Z2956 121),Z6650,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4630,Z7196,Z4630,Z4630⟩⟩⟩,⟨⟨⟨Z35,(R Z5020 u127 127),(R Z7501 u85 85),Z35⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5508 u91 91) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2126 121),Z6028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3498,Z6817,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z318 71),Z5271,(R Z7734 u28 28),(R u71 Z318 71)⟩,⟨Z1228,(R (R Z5608 u43 43) u107 107),Z1228,Z1228⟩,⟨(R u104 Z2498 104),(R Z6260 u77 77),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z4224,Z6913,Z4224,Z4224⟩⟩,⟨⟨(R Z519 u43 43),(R Z5351 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5723 u43 43) u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u126 Z2812 126),(R (R Z6488 u85 85) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4464,Z7069,Z4464,Z4464⟩⟩,⟨⟨Z787,(R (R Z5427 u91 91) u117 117),Z787,Z787⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5827 u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z3022 57),(R Z6719 u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4696 u117 117),(R Z7254 u28 28),(R Z4696 u117 117),(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5196 u100 100),Z7533,(R u65 Z68 65)⟩,⟨Z1088,(R Z5527 u100 100),Z1088,Z1088⟩,⟨(R Z2188 u110 110),Z6092,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3609,(R Z6844 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z342 7),Z5290,(R (R Z7757 u28 28) u116 116),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5637 u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2596,Z6320,Z2596,Z2596⟩,⟨Z4284,Z6942,Z4284,Z4284⟩⟩,⟨⟨Z605,Z5371,Z605,Z605⟩,⟨(R (R Z1654 u94 94) u128 128),Z5765,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2848,(R Z6544 u28 28),Z2848,Z2848⟩,⟨Z4528,(R Z7118 u28 28),Z4528,Z4528⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5448 u91 91) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1876,Z5854,Z1876,Z1876⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6744,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4930,(R Z7300 u77 77),Z4930,Z4930⟩⟩⟩,⟨⟨⟨Z194,(R Z5217 u91 91),Z7604,Z194⟩,⟨(R u7 Z1143 7),(R (R Z5557 u43 43) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6142,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3756,Z6863,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z402 1),Z5310,Z7793,(R u1 Z402 1)⟩,⟨Z1360,(R (R (R Z5663 u43 43) u100 100) u107 107),Z1360,Z1360⟩,⟨Z2655,Z6380,Z2655,Z2655⟩,⟨(R Z4360 u91 91),(R Z6981 u85 85),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩,⟨⟨Z689,(R (R Z5388 u43 43) u107 107),Z689,Z689⟩,⟨(R u65 Z1700 65),(R (R Z5794 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2914 104),Z6600,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z4594 u43 43) u107 107),Z7154,(R (R Z4594 u43 43) u107 107),(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨Z899,(R Z5471 u91 91),Z899,Z899⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5872 u127 127),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3321,(R Z6764 u77 77),Z3321,Z3321⟩,⟨(R Z4956 u91 91),(R Z7367 u77 77),(R Z4956 u91 91),(R Z4956 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4997 u100 100),Z7457,(R u65 Z22 65)⟩,⟨(R u84 Z998 84),(R Z5494 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2071 104),Z5998,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3425,Z6799,Z3425,Z3425⟩⟩,⟨⟨Z294,(R (R (R Z5249 u43 43) u100 100) u107 107),(R Z7656 u85 85),Z294⟩,⟨(R Z1207 u20 20),(R Z5585 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6212,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z4100,Z6892,Z4100,Z4100⟩⟩,⟨⟨Z484,Z5332,Z484,Z484⟩,⟨Z1554,(R Z5700 u100 100),Z1554,Z1554⟩,⟨Z2683,Z6448,Z2683,Z2683⟩,⟨Z4416,Z7049,Z4416,Z4416⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5414 u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u100 100),(R (R Z5814 u43 43) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2960 121),Z6672,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4640,(R Z7203 u85 85),Z4640,Z4640⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5028 u43 43) u107 107) u127 127),(R Z7506 u85 85),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5512 u43 43) u107 107),Z1025,Z1025⟩,⟨Z2151,Z6044,Z2151,Z2151⟩,⟨Z3505,(R Z6823 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5278 u43 43) u107 107),(R Z7740 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R (R Z5618 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2512 57),(R Z6272 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4240 u117 117),(R (R Z6920 u77 77) u85 85),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5356 u100 100),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5741,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u126 Z2818 126),Z6500,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4474 u100 100),Z7074,(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩,⟨⟨Z799,(R Z5433 u91 91),Z799,Z799⟩,⟨Z1821,(R Z5832 u117 117),Z1821,Z1821⟩,⟨(R u121 Z3046 121),Z6725,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4708 u127 127),Z7261,(R Z4708 u127 127),(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z5203,(R Z7572 u85 85),Z88⟩,⟨Z1121,Z5534,Z1121,Z1121⟩,⟨(R u12 Z2255 12),Z6104,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3642,Z6848,Z3642,Z3642⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5296,(R (R Z7768 u28 28) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1317,(R Z5642 u127 127),Z1317,Z1317⟩,⟨(R Z2610 u116 116),Z6340,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z4300 u117 117),Z6950,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩,⟨⟨Z620,Z5376,Z620,Z620⟩,⟨(R (R Z1658 u94 94) u128 128),Z5780,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6556 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4539 u117 117),(R Z7130 u28 28),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5452 u91 91) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z5858 u117 117),Z1893,Z1893⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6749,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨Z4939,(R (R Z7308 u77 77) u85 85),Z4939,Z4939⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5222,(R (R Z7633 u28 28) u85 85),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5563,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2306,Z6160,Z2306,Z2306⟩,⟨Z3824,Z6868,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z421 65),(R Z5314 u91 91),Z7799,(R u65 Z421 65)⟩,⟨(R u84 Z1431 84),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2659,(R Z6396 u116 116),Z2659,Z2659⟩,⟨(R (R Z4368 u91 91) u127 127),Z6988,(R (R Z4368 u91 91) u127 127),(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5393 u117 117),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1706,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1706,Z1706⟩,⟨(R u57 Z2940 57),Z6608,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4602 u43 43) u107 107),(R Z7168 u116 116),(R (R Z4602 u43 43) u107 107),(R (R Z4602 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1953 104),Z5960,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3326,(R Z6770 u77 77),Z3326,Z3326⟩,⟨(R (R Z4965 u91 91) u127 127),(R Z7409 u116 116),(R (R Z4965 u91 91) u127 127),(R (R Z4965 u91 91) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32082 ok32082)
