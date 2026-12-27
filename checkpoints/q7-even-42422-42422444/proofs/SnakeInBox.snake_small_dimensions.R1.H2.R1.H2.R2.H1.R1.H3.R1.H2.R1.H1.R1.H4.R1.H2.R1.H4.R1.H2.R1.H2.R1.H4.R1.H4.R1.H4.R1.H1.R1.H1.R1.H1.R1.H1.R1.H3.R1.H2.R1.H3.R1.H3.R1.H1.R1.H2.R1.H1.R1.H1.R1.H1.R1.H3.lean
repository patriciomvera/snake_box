import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s17303 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117019159479009382) (lf 155653) (lf 155653)) (node (lf 35738356162593) (lf 7305793448880598712356) (lf 35738356162593) (lf 35738356162593)) (lf 2023603) (lf 136347495645224)) (node (node (lf 117108525670547) (lf 1130500273559961622) (lf 117108525670547) (lf 117108525670547)) (lf 7181393995) (lf 140203773386943) (lf 139650191573046)) (node (node (lf 55528357437477) (lf 138000118399018) (lf 55528357437477) (lf 55528357437477)) (lf 16711885013) (lf 3408193) (lf 837769593363054646)) (node (node (lf 1466419) (lf 5682263784414951669772) (lf 1466419) (lf 1466419)) (lf 15504007367) (lf 3219847) (lf 1144024264971305032))) (node (node (node (lf 1409359877) (lf 137997836353544) (lf 1409359877) (lf 1409359877)) (node (lf 14161600707) (lf 7969849215037097885734) (lf 14161600707) (lf 14161600707)) (lf 8121147495) (lf 139649520484396)) (node (node (lf 14564139157) (lf 1130507970409906202) (lf 14564139157) (lf 14564139157)) (lf 7449862223) (lf 3211529) (lf 139650862661696)) (node (node (lf 26940786647049) (lf 16845832266) (lf 26940786647049) (lf 26940786647049)) (lf 1826911) (lf 3391829) (lf 864793388808405050)) (node (node (lf 11437260579116744491030) (lf 7231817308207136849932) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 136354878750920) (lf 94568469331996) (lf 1008922871206690900))) (node (node (node (lf 145138219294724) (lf 1130534357481406472) (lf 145138219294724) (lf 145138219294724)) (node (lf 1026937276696404100) (lf 107764488159300) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 206716307161204) (lf 9371846803936382615596)) (node (node (lf 102265051635858) (lf 138003608223776) (lf 102265051635858) (lf 102265051635858)) (lf 119311307415701) (lf 3277079) (lf 136353669906516)) (node (node (lf 26941055082509) (lf 1130525565549002822) (lf 26941055082509) (lf 26941055082509)) (lf 123709958095064) (lf 3514795) (lf 102261695660090)) (node (node (lf 34638576050203) (lf 882786895388737556) (lf 34638576050203) (lf 34638576050203)) (lf 892973) (lf 12885426216) (lf 136347495645270))) (node (node (node (lf 1812111379) (lf 1103472078591655956) (lf 1812111379) (lf 1812111379)) (node (lf 48933166964745) (lf 8781623064364780814404) (lf 48933166964745) (lf 48933166964745)) (lf 2056381) (lf 9371972904725949218860)) (node (node (lf 990895282651824268) (lf 101166210785318) (lf 990895282651824268) (lf 990895282651824268)) (lf 103367511432038939215052822) (lf 3260715) (lf 126458870415456)) (node (node (lf 1958065) (lf 7305658325498614562824) (lf 1958065) (lf 1958065)) (lf 13134568224772871192612) (lf 3309935) (lf 105560230510656)) (node (node (lf 1564735) (lf 972868784883023904) (lf 1564735) (lf 1564735)) (lf 974947) (lf 1026930672914726952) (lf 1144037459110920282)))) (node (node (node (node (lf 548883) (lf 137999045009434) (lf 548883) (lf 548883)) (node (lf 106115691389105) (lf 8191246171619522560036) (lf 106115691389105) (lf 106115691389105)) (lf 1859795) (lf 139646433312808)) (node (node (lf 152835740327954) (lf 1130512368188047382) (lf 152835740327954) (lf 152835740327954)) (lf 614413) (lf 1148555359906676926) (lf 123157785346106)) (node (node (lf 125355869642914) (lf 1130507971886301232) (lf 125355869642914) (lf 125355869642914)) (lf 1117015867454554312) (lf 3162439) (lf 8412616117599299239990)) (node (node (lf 12550856883) (lf 6272559594774731063308) (lf 12550856883) (lf 12550856883)) (lf 16040911015) (lf 3441021) (lf 1117002666804461640))) (node (node (node (lf 9463472261) (lf 1103478674856214536) (lf 9463472261) (lf 9463472261)) (node (lf 5704851525) (lf 8191246172719034187814) (lf 5704851525) (lf 5704851525)) (lf 8523800663) (lf 837764094731173932)) (node (node (lf 118759605059732) (lf 1130522264061280282) (lf 118759605059732) (lf 118759605059732)) (lf 5839167571) (lf 3326217) (lf 123158724870216)) (node (node (lf 58827831877675) (lf 138004682702958) (lf 58827831877675) (lf 58827831877675)) (lf 69825364451415) (lf 3359063) (lf 7822320309438543102010)) (node (node (lf 105015777091735) (lf 891789696731185164) (lf 105015777091735) (lf 105015777091735)) (lf 61030076801067) (lf 125354795368476) (lf 1008922871206723668))) (node (node (node (lf 13422895236) (lf 137998104789004) (lf 13422895236) (lf 13422895236)) (node (lf 12027736546106405347394) (lf 999907981276201030) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1121531563521802424) (lf 94564040491052)) (node (node (lf 18143888236557) (lf 1103478676735262756) (lf 18143888236557) (lf 18143888236557)) (lf 9003002017000365523092) (lf 3277083) (lf 15301640278)) (node (node (lf 97318390292645) (lf 138004682096714) (lf 97318390292645) (lf 97318390292645)) (lf 15101296856) (lf 3457381) (lf 1008908578226700346)) (node (node (lf 105015911276699) (lf 828753600833699860) (lf 105015911276699) (lf 105015911276699)) (lf 69826438324327) (lf 737320) (lf 1144037459110920278))) (node (node (node (lf 10134659219) (lf 1130500273425743892) (lf 10134659219) (lf 10134659219)) (lf 5973286921) (lf 1941725) (lf 1144008871808679980)) (node (node (lf 158336117375009) (lf 1130507971215212582) (lf 158336117375009) (lf 158336117375009)) (lf 66526426882133) (lf 3260721) (lf 126459138850916)) (node (node (lf 1564839) (lf 882806691161735176) (lf 1564839) (lf 1564839)) (lf 15369543845) (lf 3424627) (lf 1144019866924957760)) (node (node (lf 69823216705591) (lf 999917870841004064) (lf 69823216705591) (lf 69823216705591)) (lf 1007699) (lf 1008922871206674472) (lf 1117019159478976602)))) (node (node (node (node (lf 1335429) (lf 138001863581764) (lf 1335429) (lf 1335429)) (node (lf 106115490054320) (lf 7969759143044550311974) (lf 106115490054320) (lf 106115490054320)) (lf 991349) (lf 116559775957036)) (node (node (lf 12215050386) (lf 1130525562327777302) (lf 12215050386) (lf 12215050386)) (lf 647243) (lf 3252619) (lf 109964048269376)) (node (node (lf 1368103) (lf 1130522265537675312) (lf 1368103) (lf 1368103)) (lf 50033349713947) (lf 3342663) (lf 1116992771199811638)) (node (node (lf 837769598262853778) (lf 7231790286609372577804) (lf 837769598262853778) (lf 837769598262853778)) (lf 9076870067985174806694) (lf 3359103) (lf 8486529204579442917448))) (node (node (node (lf 10000375941) (lf 1130507969201946632) (lf 10000375941) (lf 10000375941)) (node (lf 125907571876035) (lf 101166881521712) (lf 125907571876035) (lf 125907571876035)) (lf 7986667575) (lf 7379562415175108132908)) (node (node (lf 50031738724379) (lf 137999849668640) (lf 50031738724379) (lf 50031738724379)) (lf 14295916739) (lf 3211535) (lf 136352864600136)) (node (node (lf 1342130966965346338) (lf 1130522266477199422) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 17047486687) (lf 3391835) (lf 8486403096093294919738)) (node (node (lf 9076653869361651925142) (lf 882806691430170636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 109412288176133265261609002) (lf 837755298638151708) (lf 9150593983432754987092))) (node (node (node (lf 95118293049477) (lf 1130507969470382092) (lf 95118293049477) (lf 95118293049477)) (node (lf 126457260597442) (lf 7969885257028256448574) (lf 126457260597442) (lf 126457260597442)) (lf 1007707) (lf 1026915279752085548)) (node (node (lf 121506572230805) (lf 1130507971080994852) (lf 121506572230805) (lf 121506572230805)) (lf 52232775720983) (lf 3162407) (lf 17046683734)) (node (node (lf 130303739076749) (lf 5460866824533992112136) (lf 130303739076749) (lf 130303739076749)) (lf 6913024035) (lf 3408231) (lf 7822320312737077985344)) (node (node (lf 9224227824150619963546) (lf 882787995303313430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1648378493627318350) (lf 868392) (lf 1144039658134208598))) (node (node (node (lf 12013723795) (lf 137998642003988) (lf 12013723795) (lf 12013723795)) (lf 14564270279) (lf 69826975227967) (lf 116560447045686)) (node (node (lf 2886000675) (lf 1103500667102363686) (lf 2886000675) (lf 2886000675)) (lf 53332287332425) (lf 3522871) (lf 15435907174)) (node (node (lf 35737416605737) (lf 7969849198544423469064) (lf 35737416605737) (lf 35737416605737)) (lf 61029808365607) (lf 3375481) (lf 8412670170690432434248)) (node (node (lf 140200686117051) (lf 7969759141945038684196) (lf 140200686117051) (lf 140200686117051)) (lf 111830139851395718072385586) (lf 6040502312) (lf 1026943867457142880)))) (node (node (node (node (lf 1597603) (lf 138004682154094) (lf 1597603) (lf 1597603)) (node (lf 5033746499) (lf 101166210433062) (lf 5033746499) (lf 5033746499)) (lf 2007269) (lf 125355869110316)) (node (node (lf 12416376969) (lf 1130494776270176282) (lf 12416376969) (lf 12416376969)) (lf 5302214727) (lf 3449251) (lf 125357211287616)) (node (node (lf 126456052375714) (lf 134702926594110) (lf 126456052375714) (lf 126456052375714)) (lf 12765696388194831515674) (lf 3178833) (lf 1026920777712959542)) (node (node (lf 30239992635415) (lf 8191020978444014092300) (lf 30239992635415) (lf 30239992635415)) (lf 1892553) (lf 3473791) (lf 9150620998433449492552))) (node (node (node (lf 13221666949) (lf 137997836697608) (lf 13221666949) (lf 13221666949)) (node (lf 1026937276696404162) (lf 891809488209231920) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 17114783927) (lf 900814489514475564)) (node (node (lf 102814874558611) (lf 16844931104) (lf 102814874558611) (lf 102814874558611)) (lf 48933972254741) (lf 3326223) (lf 123159530176596)) (node (node (lf 26941055131685) (lf 1130534361507938372) (lf 26941055131685) (lf 26941055131685)) (lf 53332690018337) (lf 3277151) (lf 1116994970223034426)) (node (node (lf 16711622839) (lf 8191327223218675843084) (lf 16711622839) (lf 16711622839)) (lf 893035) (lf 94565113888808) (lf 1117009263874359380))) (node (node (node (lf 11544002701) (lf 1130534357749841932) (lf 11544002701) (lf 11544002701)) (node (lf 4899528773) (lf 7969885260326791331908) (lf 4899528773) (lf 4899528773)) (lf 1007725) (lf 8412724198492798189612)) (node (node (lf 846763051944411276) (lf 1130534359360454692) (lf 846763051944411276) (lf 846763051944411276)) (lf 52232641372183) (lf 3457321) (lf 868442)) (node (node (lf 8707709976289488437388) (lf 972852292208558088) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1035953273856082082) (lf 3391851) (lf 954868680159297600)) (node (node (lf 12685107357) (lf 7969732114849716273178) (lf 12685107357) (lf 12685107357)) (lf 1958065) (lf 102261695397928) (lf 1144050653250650198))) (node (node (node (lf 7748434236364146507923) (lf 134700240994326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 119310502109321) (lf 14093884496544902398014) (lf 125356540198966)) (node (node (lf 11476967587) (lf 1130500274902138922) (lf 11476967587) (lf 11476967587)) (lf 12691900403601495457864) (lf 3277119) (lf 17046683754)) (node (node (lf 167130062790696) (lf 891787497976676360) (lf 167130062790696) (lf 167130062790696)) (lf 13208400242012121219142) (lf 3473785) (lf 9371900862525073948744)) (node (node (lf 17114325179) (lf 891813892295540772) (lf 17114325179) (lf 17114325179)) (lf 2007219) (lf 136347495612456) (lf 9372063005305799114848))))) (node (node (node (node (node (lf 286725) (lf 9372063008604333998182) (lf 286725) (lf 286725)) (node (lf 175926223028272) (lf 7969876235535350530084) (lf 175926223028272) (lf 175926223028272)) (lf 2056419) (lf 1117015860944044072)) (node (node (lf 10537312389) (lf 134702523662358) (lf 10537312389) (lf 10537312389)) (lf 58829979639883) (lf 1148555360443678942) (lf 109963645616186)) (node (node (lf 125905692565667) (lf 1130522265135022122) (lf 125905692565667) (lf 125905692565667)) (lf 15101272265) (lf 3440961) (lf 9371783759039157452854)) (node (node (lf 3959873587) (lf 666609712812425228) (lf 3959873587) (lf 3959873587)) (lf 15504007335) (lf 3375485) (lf 1008916274136957000))) (node (node (node (lf 2483101701) (lf 1103472077786349576) (lf 2483101701) (lf 2483101701)) (node (lf 15235342531) (lf 7305793449980110340134) (lf 15235342531) (lf 15235342531)) (lf 8121147479) (lf 7822239236948668891180)) (node (node (lf 14564139145) (lf 1130511268944838682) (lf 14564139145) (lf 14564139145)) (lf 794697) (lf 3227913) (lf 116561655005256)) (node (node (lf 1333091880732508196) (lf 134704671424600) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 53332690034775) (lf 3424597) (lf 864793389076840506)) (node (node (lf 11437512784544503578662) (lf 7305604284502109274124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61030211084331) (lf 109961632350236) (lf 116555346788436))) (node (node (node (lf 145140366778372) (lf 1103463281961631756) (lf 145140366778372) (lf 145140366778372)) (node (lf 1630279) (lf 972885284000301124) (lf 1630279) (lf 1630279)) (lf 1693419988264583256) (lf 954857684774584364)) (node (node (lf 12483518610) (lf 138004682096672) (lf 12483518610) (lf 12483518610)) (lf 9003002018649834406084) (lf 3293463) (lf 139652204838996)) (node (node (lf 59926672416805) (lf 1130534361642156102) (lf 59926672416805) (lf 59926672416805)) (lf 123709958095064) (lf 3375461) (lf 1116994970223067194)) (node (node (lf 32439015923739) (lf 891794094777696276) (lf 32439015923739) (lf 32439015923739)) (lf 1941733) (lf 13422362664) (lf 1026943867054456918))) (node (node (node (lf 1812127763) (lf 1130494775867523092) (lf 1812127763) (lf 1812127763)) (node (lf 5973286981) (lf 999907975236239430) (lf 5973286981) (lf 5973286981)) (lf 2007277) (lf 9150620983040286703660)) (node (node (lf 53330676293661) (lf 134702523793446) (lf 53330676293661) (lf 53330676293661)) (lf 1777753) (lf 3457325) (lf 15033253984)) (node (node (lf 1400999) (lf 7969759126551875895304) (lf 1400999) (lf 1400999)) (lf 107598678076771388835266596) (lf 3482023) (lf 1008911876090445888)) (node (node (lf 35738356244535) (lf 972870983906312224) (lf 35738356244535) (lf 35738356244535)) (lf 974931) (lf 1117002666804314152) (lf 1035953265466703962)))) (node (node (node (node (lf 548899) (lf 137999716098084) (lf 548899) (lf 548899)) (node (lf 869299194305118384) (lf 8781541981979301953572) (lf 869299194305118384) (lf 869299194305118384)) (lf 1859763) (lf 100067101294636)) (node (node (lf 152837887811602) (lf 137998776221718) (lf 152837887811602) (lf 152837887811602)) (lf 5033730061) (lf 9408965512754617893054) (lf 125356808634426)) (node (node (lf 1026915284114751620) (lf 1103490772168654896) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 52232909905995) (lf 3227975) (lf 9150485880549023481910)) (node (node (lf 12282388627) (lf 6493920523659648335884) (lf 12282388627) (lf 12282388627)) (lf 16577781959) (lf 3473789) (lf 1144024264971337800))) (node (node (node (lf 10000343173) (lf 1130500272620437512) (lf 10000343173) (lf 10000343173)) (node (lf 6778593349) (lf 8781541983078813581350) (lf 6778593349) (lf 6778593349)) (lf 8523800631) (lf 8264979109117012951084)) (node (node (lf 118759605059720) (lf 1130525562596212762) (lf 118759605059720) (lf 118759605059720)) (lf 6107603027) (lf 3178765) (lf 125357748158536)) (node (node (lf 58827831861283) (lf 1130511271360757822) (lf 58827831861283) (lf 58827831861283)) (lf 12913288357932669026382) (lf 3490135) (lf 900822185827434554)) (node (node (lf 135802505339063) (lf 972854491231813644) (lf 135802505339063) (lf 135802505339063)) (lf 61030076604459) (lf 10469851164) (lf 116555346821204))) (node (node (node (lf 1155085) (lf 1103472078054785036) (lf 1155085) (lf 1155085)) (node (lf 12027736550504854519879) (lf 118759604551754) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 2056315) (lf 1026915279752052780)) (node (node (lf 15944730714125) (lf 1130500274499485732) (lf 15944730714125) (lf 15944730714125)) (lf 9003002018649834291348) (lf 3178785) (lf 15435874390)) (node (node (lf 97318390292621) (lf 1103503968992739416) (lf 97318390292621) (lf 97318390292621)) (lf 6913040483) (lf 3506533) (lf 9150593969139103825978)) (node (node (lf 105015911211163) (lf 7969759133148945661972) (lf 105015911211163) (lf 105015911211163)) (lf 61030076833871) (lf 15033172008) (lf 1035953265466703958))) (node (node (node (lf 10403094675) (lf 134702523645972) (lf 10403094675) (lf 10403094675)) (lf 119310502125765) (lf 1810621) (lf 9372062976718496792620)) (node (node (lf 1335331) (lf 1103490771497566246) (lf 1335331) (lf 1335331)) (lf 53332287348809) (lf 3309873) (lf 15301689444)) (node (node (lf 1958055) (lf 891813890416492552) (lf 1958055) (lf 1958055)) (lf 9003074083391570215076) (lf 3473779) (lf 954873077937373256)) (node (node (lf 1432179870104240182) (lf 828753601907441700) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 811091) (lf 1035944469373550632) (lf 1144040757645852762)))) (node (node (node (node (lf 1597573) (lf 16845283402) (lf 1597573) (lf 1597573)) (node (lf 1597507) (lf 7305703377987562766374) (lf 1597507) (lf 1597507)) (lf 958565) (lf 11543429164)) (node (node (lf 10134659209) (lf 1130534358420930582) (lf 10134659209) (lf 10134659209)) (lf 647239) (lf 3285391) (lf 116561118134336)) (node (node (lf 56628540153895) (lf 1103503966308384816) (lf 56628540153895) (lf 56628540153895)) (lf 12765696389844703002698) (lf 3195211) (lf 1144014369366687798)) (node (node (lf 1499191) (lf 7305577262904345001996) (lf 1499191) (lf 1499191)) (lf 1892581) (lf 3383707) (lf 1026930673317609544))) (node (node (node (lf 11074117765) (lf 1103489669972656136) (lf 11074117765) (lf 11074117765)) (node (lf 125908377182403) (lf 972878686393663536) (lf 125908377182403) (lf 125908377182403)) (lf 17114800375) (lf 8265006130714777223212)) (node (node (lf 1270046982634954770) (lf 138000118136864) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 14295916691) (lf 3244303) (lf 139651399532616)) (node (node (lf 102815948431523) (lf 1130525565012131902) (lf 102815948431523) (lf 102815948431523)) (lf 2080991) (lf 3440987) (lf 900822187169611834)) (node (node (lf 9076653868811560468630) (lf 891813890684928012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 109412288167125515646877738) (lf 9150539909450900865052) (lf 9371954912317672259668))) (node (node (node (lf 94568470126724) (lf 1103489670241091596) (lf 94568470126724) (lf 94568470126724)) (node (lf 15436677319) (lf 8191327250706466537534) (lf 15436677319) (lf 15436677319)) (lf 1007675) (lf 1035922479141044268)) (node (node (lf 121506572230797) (lf 1103489671851704356) (lf 121506572230797) (lf 121506572230797)) (lf 48934106488855) (lf 3227943) (lf 15033172058)) (node (node (lf 8707709976289488486564) (lf 7305541231908302716936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15504023779) (lf 3424615) (lf 8265042170506912530496)) (node (node (lf 9224218816401005428890) (lf 882790193923620890) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1648386740300103758) (lf 16643981352) (lf 1117019159478976598))) (node (node (node (lf 14161207443) (lf 1103500665894404116) (lf 14161207443) (lf 14161207443)) (lf 119310502125705) (lf 69826438225983) (lf 12214517814)) (node (node (lf 3422904355) (lf 1103503965637296166) (lf 3422904355) (lf 3422904355)) (lf 66526963769429) (lf 3359035) (lf 136354877866086)) (node (node (lf 1369129474381414440) (lf 7305793433487435923464) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 56631493189671) (lf 3408249) (lf 8486457146985404858440)) (node (node (lf 140200686117047) (lf 828759099465662500) (lf 140200686117047) (lf 140200686117047)) (lf 2023669) (lf 123151745466408) (lf 9150612004428334268512)))) (node (node (node (node (lf 106663500726404) (lf 1103458883646619656) (lf 106663500726404) (lf 106663500726404)) (node (lf 13356277955) (lf 972878685722574886) (lf 13356277955) (lf 13356277955)) (lf 2007253) (lf 126455380754476)) (node (node (lf 14564139159) (lf 1130496975293464602) (lf 14564139159) (lf 14564139159)) (lf 6375989323) (lf 3547567) (lf 126456722931776)) (node (node (lf 26940786663461) (lf 138001461477438) (lf 26940786663461) (lf 26940786663461)) (lf 15101305045) (lf 3244369) (lf 9371981917422762115126)) (node (node (lf 34638307581975) (lf 8781316788803793485836) (lf 34638307581975) (lf 34638307581975)) (lf 2040037) (lf 3506559) (lf 1117002666804592712))) (node (node (node (lf 13221798021) (lf 1103500665089097736) (lf 13221798021) (lf 13221798021)) (node (lf 954873085387358340) (lf 972874282441457712) (lf 954873085387358340) (lf 954873085387358340)) (lf 16577781943) (lf 8412616112101741101100)) (node (node (lf 102265051635858) (lf 134704670638112) (lf 102265051635858) (lf 102265051635858)) (lf 12544308436063486623812) (lf 3178773) (lf 125358553464916)) (node (node (lf 26941055131661) (lf 138001997447238) (lf 26941055131661) (lf 26941055131661)) (lf 6510338081) (lf 3318163) (lf 1008908577555562554)) (node (node (lf 16711688377) (lf 7231817312605183361044) (lf 16711688377) (lf 16711688377)) (lf 7315742765) (lf 1116987273641295912) (lf 9372062998708729348180))) (node (node (node (lf 2211918) (lf 1130485979774369812) (lf 2211918) (lf 2211918)) (node (lf 40136939708425) (lf 8191246189211708604484) (lf 40136939708425) (lf 40136939708425)) (lf 208915397509228) (lf 1008900881645305900)) (node (node (lf 990878240020267148) (lf 1130496976098770982) (lf 990878240020267148) (lf 990878240020267148)) (lf 65426780905495) (lf 3522857) (lf 16643981402)) (node (node (lf 1450155) (lf 7305649318299359805448) (lf 1450155) (lf 1450155)) (lf 1876069) (lf 3441003) (lf 8265096213702441074752)) (node (node (lf 12953559213) (lf 828753601236353050) (lf 12953559213) (lf 12953559213)) (lf 15973843120) (lf 1144016568389681192) (lf 1035951066443415642))) (node (node (node (lf 1220629) (lf 137998775877654) (lf 1220629) (lf 1220629)) (lf 13490495625) (lf 14093884496544365527102) (lf 126456051843126)) (node (node (lf 12013838499) (lf 1130507971483648042) (lf 12013838499) (lf 12013838499)) (lf 123709622493385) (lf 3309887) (lf 139654620758136)) (node (node (lf 1450157) (lf 7969885227341442498568) (lf 1450157) (lf 1450157)) (lf 13208400242012121219110) (lf 3506553) (lf 109957203279944)) (node (node (lf 17114325175) (lf 101166076215332) (lf 17114325175) (lf 17114325175)) (lf 2056439) (lf 139646433148968) (lf 1117018059967381604))))) (node (node (node (node (node (lf 548869) (lf 1144050653250650218) (lf 548869) (lf 548869)) (node (lf 175926223028256) (lf 891802891139465252) (lf 175926223028256) (lf 175926223028256)) (lf 2056403) (lf 1144039658134208552)) (node (node (lf 14295474325) (lf 1130507970141470742) (lf 14295474325) (lf 14295474325)) (lf 12175328519692063694914) (lf 1148555360443678910) (lf 12482953274)) (node (node (lf 125905692565637) (lf 1130525563669954602) (lf 125905692565637) (lf 125905692565637)) (lf 16711950553) (lf 3522881) (lf 864791190053584950)) (node (node (lf 3691405347) (lf 6051198665889813790732) (lf 3691405347) (lf 3691405347)) (lf 16577847527) (lf 3391869) (lf 1026930672914874440))) (node (node (node (lf 4630585349) (lf 1103473177297993736) (lf 4630585349) (lf 4630585349)) (node (lf 1017928977795809475) (lf 891803990651093030) (lf 1017928977795809475) (lf 1017928977795809475)) (lf 8121147447) (lf 9371765739143089799212)) (node (node (lf 101165137297544) (lf 1130512368456482842) (lf 101165137297544) (lf 101165137297544)) (lf 184724396556360) (lf 3260681) (lf 13422477384)) (node (node (lf 1333091880732491784) (lf 134705074077790) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 69825498701915) (lf 3473749) (lf 8486367067296275890234)) (node (node (lf 11437512784544503480342) (lf 7969687071156861091852) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 59930564976683) (lf 10469687324) (lf 1117009263874195540))) (node (node (node (lf 1188989886728839172) (lf 1130484879725854732) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 56630687899719) (lf 108863999787078) (lf 56630687899719) (lf 56630687899719)) (lf 206716307144792) (lf 954857685043019820)) (node (node (lf 1286173) (lf 1103473179177041956) (lf 1286173) (lf 1286173)) (lf 9003002018649834406036) (lf 3326231) (lf 737366)) (node (node (lf 59926403915789) (lf 138003205521482) (lf 59926403915789) (lf 59926403915789)) (lf 15101313244) (lf 3391845) (lf 1144016568389943354)) (node (node (lf 11585104751532957909034) (lf 972858889278324756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1941677) (lf 14227767336) (lf 123152416637014))) (node (node (node (lf 3422773267) (lf 1130496974890811412) (lf 3422773267) (lf 3422773267)) (node (lf 4899512329) (lf 8781623065464292442182) (lf 4899512329) (lf 4899512329)) (lf 2007261) (lf 9371981911925203976236)) (node (node (lf 158333969637404) (lf 101166210834470) (lf 158333969637404) (lf 158333969637404)) (lf 53332287348821) (lf 3178801) (lf 136354475212896)) (node (node (lf 1564843) (lf 7231916385199915925512) (lf 1564843) (lf 1564843)) (lf 13134604257418382180388) (lf 3359091) (lf 1144019866924826688)) (node (node (lf 69823350956091) (lf 972885277557686304) (lf 69823350956091) (lf 69823350956091)) (lf 974899) (lf 116554004594728) (lf 125351439925338)))) (node (node (node (node (lf 1161964990027153412) (lf 138000521404464) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 106115624304824) (lf 972867685371691044) (lf 106115624304824) (lf 106115624304824)) (lf 1728691) (lf 105564659515436)) (node (node (lf 1252047979033059346) (lf 1103500666028621846) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 565261) (lf 3187075) (lf 12483117114)) (node (node (lf 125355399856260) (lf 1130512369932877872) (lf 125355399856260) (lf 125355399856260)) (lf 52232909905947) (lf 3260743) (lf 8486457137089800208438)) (node (node (lf 12550824099) (lf 828743704692031500) (lf 12550824099) (lf 12550824099)) (lf 16577781927) (lf 3506557) (lf 9150593976835685220424))) (node (node (node (lf 11074084997) (lf 134702523547656) (lf 11074084997) (lf 11074084997)) (node (lf 55531042054213) (lf 891813892698193962) (lf 55531042054213) (lf 55531042054213)) (lf 7986798679) (lf 8486340038001930223660)) (node (node (lf 118759605043336) (lf 1130534358689366042) (lf 118759605043336) (lf 118759605043336)) (lf 6107619411) (lf 3244301) (lf 126457259802696)) (node (node (lf 1342104577746755618) (lf 1130512370872401982) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 1835231) (lf 3342681) (lf 900822186095870010)) (node (node (lf 101717107859607) (lf 828753600296828940) (lf 101717107859607) (lf 101717107859607)) (lf 58830516477995) (lf 136349911810076) (lf 1117009263874228308))) (node (node (node (lf 3020136461) (lf 1130494775330652172) (lf 3020136461) (lf 3020136461)) (node (lf 13423403202) (lf 130854232637514) (lf 13423403202) (lf 13423403202)) (lf 1040507) (lf 1116987273641639980)) (node (node (lf 18143888187405) (lf 134702523777060) (lf 18143888187405) (lf 18143888187405)) (lf 48934106587159) (lf 3244321) (lf 868438)) (node (node (lf 95119232770189) (lf 1130534362850115672) (lf 95119232770189) (lf 95119232770189)) (lf 7181475939) (lf 3539301) (lf 9371954898024021098554)) (node (node (lf 9224227824150620029098) (lf 882786895791685652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 69826438324303) (lf 15301640232) (lf 125351439925334))) (node (node (node (lf 14161191059) (lf 138001058529300) (lf 14161191059) (lf 14161191059)) (lf 13490512069) (lf 1126034063100707004) (lf 105565330604086)) (node (node (lf 2617548835) (lf 1130512369261789222) (lf 2617548835) (lf 2617548835)) (lf 66526963769431) (lf 3359031) (lf 136354743648356)) (node (node (lf 1958079) (lf 101164197167112) (lf 1958079) (lf 1958079)) (lf 1892455) (lf 3506547) (lf 954873078205808712)) (node (node (lf 1432213954964701238) (lf 7305658340891777351716) (lf 1432213954964701238) (lf 1432213954964701238)) (lf 811059) (lf 1117009263874179112) (lf 136347495776346)))) (node (node (node (node (lf 1335443) (lf 134704670924888) (lf 1335443) (lf 1335443)) (node (lf 4765294659) (lf 882806693175001126) (lf 4765294659) (lf 4765294659)) (lf 958549) (lf 11543461932)) (node (node (lf 12416376981) (lf 137999044313114) (lf 12416376981) (lf 12416376981)) (lf 778319) (lf 3318163) (lf 12885639232)) (node (node (lf 1324087979945549858) (lf 1130525564072607792) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 12765696389844703002650) (lf 3457357) (lf 9150593966940080570422)) (node (node (lf 34638307680295) (lf 666609715630997516) (lf 34638307680295) (lf 34638307680295)) (lf 15504023753) (lf 3408255) (lf 9150611991234194735176))) (node (node (node (lf 13221601413) (lf 1103490769484300296) (lf 13221601413) (lf 13221601413)) (node (lf 125908377215173) (lf 7305793455477668479024) (lf 125908377215173) (lf 125908377215173)) (lf 16712130743) (lf 8486367059599694495788)) (node (node (lf 1270064576834273307) (lf 16443179040) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 116562394103954) (lf 3260687) (lf 14227783764)) (node (node (lf 102266125508770) (lf 1130534361105285182) (lf 102266125508770) (lf 102266125508770)) (lf 1843297) (lf 3473755) (lf 9150485882748046737466)) (node (node (lf 12953526455) (lf 101164465602572) (lf 12953526455) (lf 12953526455)) (lf 1941613) (lf 837764092583575592) (lf 9150611997831264501844))) (node (node (node (lf 10470137988) (lf 1103500665357533196) (lf 10470137988) (lf 10470137988)) (node (lf 15436669122) (lf 8781623061066245931070) (lf 15436669122) (lf 15436669122)) (lf 2089211) (lf 94565114265644)) (node (node (lf 103914386137229) (lf 1103500666968145956) (lf 103914386137229) (lf 103914386137229)) (lf 47834326425623) (lf 3260711) (lf 15301640282)) (node (node (lf 8707709976289488486540) (lf 7305577260705321746440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15369789635) (lf 3457383) (lf 8412616123096857378880)) (node (node (lf 12953559227) (lf 891797393312579610) (lf 12953559227) (lf 12953559227)) (lf 17114718439) (lf 17046683688) (lf 1144040757645852758))) (node (node (node (lf 12013756563) (lf 1130534358286712852) (lf 12013756563) (lf 12013756563)) (lf 13490512009) (lf 14093884496544902529118) (lf 12214550582)) (node (node (lf 6644129827) (lf 1130525563401519142) (lf 6644129827) (lf 6644129827)) (lf 66526426865737) (lf 3391803) (lf 139653412798566)) (node (node (lf 167129056116776) (lf 7969876220142187741192) (lf 167129056116776) (lf 167129056116776)) (lf 65428391780391) (lf 3424633) (lf 954873079279550536)) (node (node (lf 17114341567) (lf 7305703376888051138596) (lf 17114341567) (lf 17114341567)) (lf 2056437) (lf 125351037157416) (lf 9150621011627589025888)))) (node (node (node (node (lf 1089541) (lf 1103464381204840456) (lf 1089541) (lf 1089541)) (node (lf 14161584323) (lf 999900283486847014) (lf 14161584323) (lf 14161584323)) (lf 2023543) (lf 11543593004)) (node (node (lf 12416360585) (lf 1130500273828397082) (lf 12416360585) (lf 12416360585)) (lf 7449731147) (lf 3383707) (lf 12885770304)) (node (node (lf 22542605918217) (lf 134703329247300) (lf 22542605918217) (lf 22542605918217)) (lf 15101304989) (lf 3342673) (lf 1144014369366818870)) (node (node (lf 65425170161703) (lf 7231799293808627335180) (lf 65425170161703) (lf 65425170161703)) (lf 1876169) (lf 3539327) (lf 9372062992111659581512))) (node (node (node (lf 7231862348606289805445) (lf 1103503963624030216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026930679425286276) (lf 8191327243009885143088) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2039929) (lf 900814490588217388)) (node (node (lf 10470252690) (lf 138003205521440) (lf 10470252690) (lf 10470252690)) (lf 12544308436063486623764) (lf 3162391) (lf 126458065109076)) (node (node (lf 59926672416811) (lf 1103500669249847366) (lf 59926672416811) (lf 59926672416811)) (lf 6510288929) (lf 3440993) (lf 1026922976333479994)) (node (node (lf 136352328261814) (lf 7305604288900155785236) (lf 136352328261814) (lf 136352328261814)) (lf 893029) (lf 1144008871808172072) (lf 125351037190230))) (node (node (node (lf 1204243) (lf 1130488178797658132) (lf 1204243) (lf 1204243)) (node (lf 5973286983) (lf 8781541999571487998020) (lf 5973286983) (lf 5973286983)) (lf 2056429) (lf 1026915280154820652)) (node (node (lf 990895282651873428) (lf 1103478676869480486) (lf 990895282651873428) (lf 990895282651873428)) (lf 103367511432038939215151174) (lf 3195179) (lf 17046683738)) (node (node (lf 1450151) (lf 828753600028393480) (lf 1450151) (lf 1450151)) (lf 13134604257418382426180) (lf 3457387) (lf 9150539929242110165056)) (node (node (lf 12953559197) (lf 7969759136447480545306) (lf 12953559197) (lf 12953559197)) (lf 974965) (lf 105559156588584) (lf 123152416637018))) (node (node (node (lf 1243008891726479364) (lf 1130494776001740822) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 14564270217) (lf 140204310388959) (lf 12214681654)) (node (node (lf 15235063971) (lf 1130511270018580522) (lf 15235063971) (lf 15235063971)) (lf 15101272277) (lf 3350935) (lf 7379535399074901999670)) (node (node (lf 1581233) (lf 8191246156226359771144) (lf 1581233) (lf 1581233)) (lf 13208400238163494748198) (lf 3539321) (lf 1008916274136924232)) (node (node (lf 1144019871287689398) (lf 972878685588357156) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 2023651) (lf 123151745499176) (lf 1144039658134257764))))) (node (node (node (node (node (lf 286739) (lf 137998105485324) (lf 286739) (lf 286739)) (node (lf 175926222913568) (lf 7969885242734605287460) (lf 175926222913568) (lf 175926222913568)) (lf 2056371) (lf 136347495776296)) (node (node (lf 1237015) (lf 1103489670912180246) (lf 1237015) (lf 1237015)) (lf 614469) (lf 1148555360443547838) (lf 12482986042)) (node (node (lf 94569074278532) (lf 1130534359763107882) (lf 94569074278532) (lf 94569074278532)) (lf 16711885001) (lf 3547567) (lf 864791191127326774)) (node (node (lf 3691405331) (lf 6124985642184786214924) (lf 3691405331) (lf 3691405331)) (lf 16040911047) (lf 3416479) (lf 109958277054536))) (node (node (node (lf 4630683653) (lf 1130496974085505032) (lf 4630683653) (lf 4630683653)) (node (lf 1613893) (lf 7969885243834116915238) (lf 1613893) (lf 1613893)) (lf 8523800679) (lf 7379535393577343860780)) (node (node (lf 118757323341960) (lf 137999044657178) (lf 118757323341960) (lf 118757323341960)) (lf 1728595) (lf 3293449) (lf 13422510152)) (node (node (lf 1400875) (lf 138003608961118) (lf 1400875) (lf 1400875)) (lf 69825498701911) (lf 3490133) (lf 9371810782835944980538)) (node (node (lf 105015777091751) (lf 882782497342226444) (lf 105015777091751) (lf 105015777091751)) (lf 61030076801099) (lf 10469720092) (lf 1144030862041071700))) (node (node (node (lf 145140367032329) (lf 1130488178260787212) (lf 145140367032329) (lf 145140367032329)) (node (lf 12027664488512367419458) (lf 972886383511928902) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 16711884985) (lf 954857686116761644)) (node (node (lf 18143888236565) (lf 1130494776941264932) (lf 18143888236565) (lf 18143888236565)) (lf 9002984002601856041108) (lf 3195163) (lf 15033172054)) (node (node (lf 11068532859376786243596) (lf 138003608223818) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 15101313240) (lf 3424613) (lf 8486511182484352008250)) (node (node (lf 11585104751532957909018) (lf 7969732111551181389844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1957999) (lf 704552) (lf 1117015860944044118))) (node (node (node (lf 5570256915) (lf 1103478675661520916) (lf 5570256915) (lf 5570256915)) (node (lf 48933166948361) (lf 999917870841004106) (lf 48933166948361) (lf 48933166948361)) (lf 2007229) (lf 1116987273641803820)) (node (node (lf 158336117121052) (lf 138001058676774) (lf 158336117121052) (lf 158336117121052)) (lf 48934106603593) (lf 3244337) (lf 139653010145376)) (node (node (lf 1958059) (lf 7305703361494888349704) (lf 1958059) (lf 1958059)) (lf 15369789605) (lf 3391859) (lf 9150593972437638709312)) (node (node (lf 69823350956087) (lf 108856617779232) (lf 69823350956087) (lf 69823350956087)) (lf 1007715) (lf 116554273030184) (lf 1117018059967332442)))) (node (node (node (node (lf 1204357) (lf 138001460928574) (lf 1204357) (lf 1204357)) (node (lf 106115624304816) (lf 8781623046772594769956) (lf 106115624304816) (lf 106115624304816)) (lf 9224480056518695862450) (lf 109962706092076)) (node (node (lf 12282159251) (lf 1103503964563554326) (lf 12282159251) (lf 12282159251)) (lf 1495254454881517580) (lf 3195139) (lf 136351925076026)) (node (node (lf 125355869642884) (lf 138000521052208) (lf 125355869642884) (lf 125355869642884)) (lf 52232909840411) (lf 3293511) (lf 1116992771199778870)) (node (node (lf 12550824083) (lf 7010429357724455305228) (lf 12550824083) (lf 12550824083)) (lf 15503777959) (lf 3539325) (lf 9371954905720602493000))) (node (node (node (lf 13221568645) (lf 138001058430984) (lf 13221568645) (lf 13221568645)) (node (lf 6778691653) (lf 891813893100847152) (lf 6778691653) (lf 6778691653)) (lf 7986798647) (lf 837764095804915756)) (node (node (lf 1269787) (lf 134701180551200) (lf 1269787) (lf 1269787)) (lf 5839151123) (lf 3162383) (lf 13422641224)) (node (node (lf 1342130966965354539) (lf 138001460576318) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 17047486687) (lf 3359067) (lf 8412616119798322495546)) (node (node (lf 9076653869361651925158) (lf 7969786150348663422988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 109412288176133265261609034) (lf 139648446742556) (lf 8412724220483030745172))) (node (node (node (lf 1206988891270258692) (lf 1130496974353940492) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 126457260597442) (lf 891817184790626366) (lf 126457260597442) (lf 126457260597442)) (lf 1007723) (lf 1144008871808516140)) (node (node (lf 86322065875085) (lf 101166076616740) (lf 86322065875085) (lf 86322065875085)) (lf 52232775721031) (lf 3277089) (lf 16643981398)) (node (node (lf 97318390243469) (lf 1130534363252768862) (lf 97318390243469) (lf 97318390243469)) (lf 7181492323) (lf 3359079) (lf 1144016568390074426)) (node (node (lf 9224227824150620029082) (lf 828753600967917590) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 69826438291535) (lf 15435874344) (lf 1117018059967332438))) (node (node (node (lf 10403111059) (lf 1130507970007253012) (lf 10403111059) (lf 10403111059)) (lf 110514274869385) (lf 2089087) (lf 109963377180726)) (node (node (lf 2885984291) (lf 137999849963558) (lf 2885984291) (lf 2885984291)) (lf 66526426882121) (lf 3408183) (lf 139653278580836)) (node (node (lf 1450033) (lf 972878683709308936) (lf 1450033) (lf 1450033)) (lf 61029808365639) (lf 3252619) (lf 8265096218100487585864)) (node (node (lf 106115691405495) (lf 7969741127546529169444) (lf 106115691405495) (lf 106115691405495)) (lf 679987) (lf 1144030862041055272) (lf 1144050653250650202)))) (node (node (node (node (lf 1597587) (lf 138003608412254) (lf 1597587) (lf 1597587)) (node (lf 5033730115) (lf 891813892429758502) (lf 5033730115) (lf 5033730115)) (lf 2040053) (lf 123156845821996)) (node (node (lf 14563860629) (lf 1130493676758532122) (lf 14563860629) (lf 14563860629)) (lf 909391) (lf 3350935) (lf 123158187999296)) (node (node (lf 1324114368224616482) (lf 1130534360165761072) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 12765696389844702937114) (lf 3490125) (lf 8486529194683838267446)) (node (node (lf 34638307680279) (lf 7969660049559096819724) (lf 34638307680279) (lf 34638307680279)) (lf 2040039) (lf 3441023) (lf 1035937872572366920))) (node (node (node (lf 11074183301) (lf 134699301814280) (lf 11074183301) (lf 11074183301)) (node (lf 125908377182341) (lf 7969876242132420296752) (lf 125908377182341) (lf 125908377182341)) (lf 17114783975) (lf 864785693569187884)) (node (node (lf 1270064576834265106) (lf 138001460477984) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1744981) (lf 3293455) (lf 14227816532)) (node (node (lf 1417261) (lf 1103490773510832196) (lf 1417261) (lf 1417261)) (lf 6510338137) (lf 3490139) (lf 9150539925943575281722)) (node (node (lf 136902151184567) (lf 972878683977744396) (lf 136902151184567) (lf 136902151184567)) (lf 7315742821) (lf 94564040146984) (lf 9150621005030519259220))) (node (node (node (lf 11543879812) (lf 1130525561656688652) (lf 11543879812) (lf 11543879812)) (node (lf 1646665) (lf 891820483325509700) (lf 1646665) (lf 1646665)) (lf 2056379) (lf 1116987273641672748)) (node (node (lf 121506572181645) (lf 1130525563267301412) (lf 121506572181645) (lf 121506572181645)) (lf 65427317907527) (lf 3309863) (lf 15435874394)) (node (node (lf 8707709974640019669132) (lf 7305586267904576503816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15369789603) (lf 3359083) (lf 9150485886046581620800)) (node (node (lf 12685107373) (lf 972862187813208090) (lf 12685107373) (lf 12685107373)) (lf 2089199) (lf 900822184887795752) (lf 136347495776342))) (node (node (node (lf 14161240211) (lf 1130488178931875862) (lf 14161240211) (lf 14161240211)) (lf 14564270277) (lf 14093884496544902529086) (lf 123157516910646)) (node (node (lf 11208532131) (lf 1130534359494672422) (lf 11208532131) (lf 11208532131)) (lf 66526963769417) (lf 3162431) (lf 16643981418)) (node (node (lf 167130062790700) (lf 8191237149027105013768) (lf 167130062790700) (lf 167130062790700)) (lf 61029808136231) (lf 3449251) (lf 9150539933640156676168)) (node (node (lf 140200551866551) (lf 7969786163542802956324) (lf 140200551866551) (lf 140200551866551)) (lf 2007267) (lf 7114244136) (lf 1117015860944126048)))) (node (node (node (node (lf 872488965) (lf 1130488177992351752) (lf 872488965) (lf 872488965)) (node (lf 15235326147) (lf 1071957877524906022) (lf 15235326147) (lf 15235326147)) (lf 8523817079) (lf 136350985551916)) (node (node (lf 14563844233) (lf 138001058578458) (lf 14563844233) (lf 14563844233)) (lf 7449731143) (lf 3178761) (lf 136352327729216)) (node (node (lf 26940786663433) (lf 134703463465030) (lf 26940786663433) (lf 26940786663433)) (lf 14832803997) (lf 3375445) (lf 7379562422871689527354)) (node (node (lf 65424633159703) (lf 675616914885754892) (lf 65424633159703) (lf 65424633159703)) (lf 2040009) (lf 10469310492) (lf 116554273046612))) (node (node (node (lf 1122313) (lf 1130525561388253192) (lf 1122313) (lf 1122313)) (node (lf 8412670170696942895236) (lf 891820490707484740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1693419988264583256) (lf 9150485875051465343020)) (node (node (lf 12483526811) (lf 134705073340448) (lf 12483526811) (lf 12483526811)) (lf 117112149942421) (lf 3227927) (lf 14227947604)) (node (node (lf 24741897609229) (lf 1103503967784779846) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401457315872) (lf 3490145) (lf 1035930175722438714)) (node (node (lf 1531963) (lf 7969687075554907602964) (lf 1531963) (lf 1531963)) (lf 7315693613) (lf 12214255656) (lf 7114276950))) (node (node (node (lf 1543675923) (lf 137998641659924) (lf 1543675923) (lf 1543675923)) (node (lf 4899528713) (lf 8191327254005001420868) (lf 4899528713) (lf 4899528713)) (lf 2056413) (lf 9150611975841031946284)) (node (node (lf 990895282651873420) (lf 1130500274633703462) (lf 990895282651873420) (lf 990895282651873420)) (lf 103367511432038939215151126) (lf 3244331) (lf 125359358771296)) (node (node (lf 1564849) (lf 7231871349203642138632) (lf 1564849) (lf 1564849)) (lf 13134604257418382426148) (lf 3285391) (lf 105559156768832)) (node (node (lf 12684992669) (lf 101166210138144) (lf 12684992669) (lf 12684992669)) (lf 1007735) (lf 1008916274136809512) (lf 1117015860944044122))) (node (node (node (lf 10537312403) (lf 1130496975025029142) (lf 10537312403) (lf 10537312403)) (lf 972888033719779464) (lf 140204310257855) (lf 136351656640566)) (node (node (lf 1351717) (lf 1130512369530224682) (lf 1351717) (lf 1351717)) (lf 14564368585) (lf 3375425) (lf 837769592289312822)) (node (node (lf 12953460909) (lf 5534689831825006821388) (lf 12953460909) (lf 12953460909)) (lf 16040911075) (lf 3187075) (lf 109958277021768)) (node (node (lf 1581121) (lf 7969849213937586257956) (lf 1581121) (lf 1581121)) (lf 2023635) (lf 7114276904) (lf 9372063007504822370404))))))
set_option maxRecDepth 524288 in
private def p17303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bf45538aef0b292bf636c83290d992bbe2c384f515dd2bee22a86f889bf2ae426f4af9836a06c2554c5770ae912de25b805a910b228408788848ed306d4106452b8a5615042cd45218b0e1482383c45508ae18bc33481e50c6d1c0644c88a1080e0fec22b88770366066c38387008e3b082444f470788aa1c1c0f181e90ed11c1e22a871d03ca1c1a279c203155213ca57bc66503ce05e223cc429064e11e257ac457026a2bce00a8aba95e3115c03580cf01812bbe0c181e9038d2bb62c9859115612bae44d83ab114d12460b68490950b2a1440f4ae98242231a573c06b1575217e42f8ae7108a031c4234ae7819a032442e485f90be22540658848892305bc274448d8112018c02f885c83fb016c259849109a612bc24684e508ae11540fe866495cb022443f4ae3899a2b862b784a295af047c56b41fd832607f40ff817895bf0a74477408d80b625340464add88aa0b6456dc33311e92b662c984f295af00840204ad591de0ddc49d449d893a05d253ec3f108b629f42b24abd895e016a548cabd08f1014e019805289a3134428746638b021372288c8ef15222b32287c02900a51346230845f0126037225cc29d053e24ea24bc51100b6125c25c449589a2135c2468495093e143c3314ad38966016a331c66300892b4610a805b049212cc567c56f0a152b360788116959711541994ac9853a243a563c04100020222560c94d00b5124e249805a957315bc25f494d897e15bc2594493892612d2494c05b096e05dc275c49509d5198e00282488c8315fc25e45b580520e6402444998046010402d8499093d13a622e83da89ab115c22a8209034e07f2095c12b02be245a249c49309820222095c4d50256118422e816f02ca054a26acab909aa03140198054872b0e5426844d59186115426a884109d2064c49481a90146224c4a685b5011212f424684cb01ce0cd419c866289d3115c22a81fd03fe0394265848d095e016c1fa864e89ab2ae4095816911ee053c48b845708aa13540fe81ff09d1135655c812b029e245c08f814d120e03c40c984d50c812ae6095815f08c211740b281548a1315fc284412b825624a255bc48d0996039a49cc0e500b61264265485988ae02fa2dec48d0b73127c020412b82560594483846108be115c22a816902be23dc48b81390276236442c803300a603142dc81fd03fe230c2748841020e027400a8abb01b913a608f80e5099e124c27481788b730594483812b02be245c09c88d902762164019805302d223dc0788193035216e444944d5822a1344246849f09aa000402045b98066041c00a8abb115a018c2dc84d5013a210226ac11f01120454260855f09a916e6230845f01b916de0448041097a0e562bf849e825704ac1ca816902be23dc48b811b021223622dac05d00c62b020b9c49509ad04ae2dc84570b6a0594483812b072a18641db834d0b6e11542de81e102e607f40c9816911ee045426984910966016c22583f5050611ec1d788198b2a15662c3855882e724a40ff85b90b6e082448b8173050625222ddc4d700b6125425b410f88ae16ea084c1090022043a332c0f10229198e198894e8c9f0ccc4a746419572224a2ddc06f018505ce0b9849d80b6139424cc57f095d0fd614d8948872b0e5440c8455089607840b4815f11ee245c1fa85bb14ea16f21fac11f10820fd41ce8048872b2adc24c8395088e24a224cc39d093a115433586670896078431f864110820e4c331834f084e193c2a984990b2e11da327c25f06f119061fa8048893b0e54171845508960784561849d0846193a1fac45d08060fd4016802f06d512760f0844b072a0b8c5618455073a1904334843f0ae212742a783930cca0d3c1bc825f1082096449c8ac5805e0122561c41f08ee29ce539843e872b0e541cd8667072a0e744a684550c7e19ac1c98663084e0d3c56185970932154c12e837895871154335844b03c211da560cabb11592afe23b8abd8b2212742c1c58308b50e5655c83949577115c061439583c2224c4a6881908aa112c53a8669157619041ca8665069e10842208571093a153c1bc82d30c9d2aee22a894d05de193a53ac41f14e92ae60d48928956f115c22a81fd037624a2278c3d50909126e24d84f0956b10cc180841703761122559c421087d2ac620f8aa28a7b14f4557c4990aea10fa556c42d048a0b720dbc435082e06dc2244aab81f6006a554c49d09fd042e07c803302152a9e215847889db164c2764aa5810a0372551c44d08f12a8608981a28ad315a41f845238aee148a54fc4550866121228fc51f0a5f164c2974a9d85ba147c294c5930a512a6e2078015002e0d6254cc42b03ce068a54bc41505ce0aa415d4a95839e05945474a9383e2073a548c17509a215fc27241d388ae075c0e94a8f88ae074a27bc57f09ed0e2e2af84c087030e041c5840e951b0cbc21c809086cb104c1b280fd88b6151c2bb858881f703ec07e840e80db01b415a4a8b882e10cc2244a8984f60122543c57f0a312a1641c830f107d2a0e22d82030b0a161c2804a8188a20a041dc831314ff116c2978a7d8b26160a53dc41108820d7c53cc5730a8b161c2a24a7788a20a0418c4a75888211dc539c57114e3164c2c8407780ee02f2537c411084a110a536c2b10566006a535c4530306078c0e24a698226048a21fc411087d) (ReplayFast.packedGroup 6 0xdd423982a306550dd60ad8904849703ac20183fb08aa090c149825f07b20e441ba893311d224d41bb805b0fd612bc259857f0ade146428582a5064e092a1bac29300b60f64259856f0a1612bc2bf8519093e0dc412f82931606204c1bb8af311e90dc622f834501d6115c4a788c302920cec1d4424b8486091c125821915aa25220f6c4b1096616042b784c70a16091c097c0eb0012086405b81c1161503d602d894d011503ae56580ea81df131c26e80ee81e70db42dd811f118d03be0e0844b08aa115c18883ab026204bc3a783c1000e03bc07a80f3026e11c405980c5009a29f440380531015067602d84b30ade142c1bb8b0c829312bc2bf849f120e058c47b889f0291050e0cd85b681d706740f6894f128e0a740758933028623d426a84e8828707b40b2890502be07f448a40eb833a07b44a7829d00b612c42c084dd01d6058c543890481d706740f6894f053a016c258858109ba23d4075890507560704078813081d707b447a819d129e0a74188815b122a047c02d84b30ade134c40b844b08ae127409b813501d603e42dd811511ae0dd41b88195028629f2579c6ff116124d6095893483db067418783f500b612d42af84f915e624040f6892f02d2057c477890f03fb047c0fe41ed88ba07b40ae83da83db0c3c0f6894895e711740ad83da8b7b11cc22f845508ae0d1445c833b0e990c3602d811d004616f20cec30d128e0c4440b8af308960a440b0816b02da059c48a88f51266241408f80f100b612c425985810ade1374269849d0262199409e83ad03392c3614882191027097c124430d82da0c3c497816b02c20c341878af310262c32584cb0900b52c4608f85ba9027112c409890f11de0a54078811f00b616ec25784b1096615fc2c0856f09ca13742698175026204541dd834f03392c3e000804295e72bcc587816d1265215e1448856961f07040b3890495e70c3c579816d125d2bce0e0816715e52c361878b0b82ce2402584c4b315c20112581c00500850e8e25a855f0a7223ec45989050746241a543c1c10896115422b83ab061e0c443a7812f0262205c2388a8696032244187888a95ff253c187894895fb224c14e888a95f7095c1264af992660c3c4974af392020c3c48243a388e60e8a578c05b095e15fc24f8aeb84be010a573c03f158f2bac456492787560a12221c33b0885135626a892695772b8428d4a8781ea03cc1e08a7c897312e44a182991291236607885ba91970a6c45345bd8b7a12ba463c38712190ea60e0873a87470cec19541ed8896115422b847303821d140f6874f061e0c341d483a311de204c0cec19d032a29f22ddc5bb022d22a62c387658ace0fc22c8c45508ae16440f181e70e891c1622a84570e0a1d940f487228e430ca4390489f823a008c020487782fe083a431c1c103d50526483814911b1217e02e84928f8b12d402d4761803e00844268af110c51c4e10081788dff0cec15245b7898614ec26b8115000e000c2db44c3894e130c56343f585420fd22c8c45508ae1c4c0f286fe8a0724240cd8880829303e40a444df8b021366258805a8887016c1528a87095d069e47c81c11211052622b81490269048e57180e48223018c04440c1855a0c8c18a403f81ba110c577810f080e0fec57e803f036605b4274403f8182110c2e88aef01ba140c57d846108ae02fc22f8abb00d603840a6805d007e1d840da87c50e0e1a742bc856309b204dc08781930222069c091859110f622cc45b81e50112137c09745918e0e15c42c985910822112c100888514ea2ac404482a115811c1e2088afe8887140c40580dd021e030457d8aef0ba200fc230840707f611743e2841f0e0e06cc088816302ae054c578816f014e0b8c2218b010af11c1e230845d02ca057c0a940c18a06037457785d1007e03043b081b50e0e069c463815f023e232a383c10f080e0fec0d988d10e0e057446581710d3915d655d806b01c1030606e80c115e6041a060c46108be115c007803700660302281cafb0f8a10442e8812101ba2bbc01f845715fe15d42bb85030ec206d4346869d03ca080a42ec15902b6055a3e2c0dd15de00fc3b081b90ded1d860878ae7014913d62c384f48e032ae426644e18abe138206ec0dd10ba1c043e2881e8e03174457780dd10ba1c0444a889d023e227c44c81b5014202540d388771142217c10087608f8b027444f417788be11540bb471d88be1f12380c7010e3a1c04577840707f62be438080dd16062172380c15f01ba2174577840707f605740d780950e01217e454845f08aa0b44455817786920cba06ec177113a118422f807b01ba16ac42f8b09112e2c2c0ae8aef113e06d42e888990e02047404c881e961705dc0af889c82ef118422f807b01ba16ac44a846108be01ec06e8aef113e06d442f81770d3a080445081a9014e1236014805482ef01ec42f889515de227c0c985d10136028c43b881f091a048408f84bd112e22642bf8033034e03dc27288a1020e080409b81769613053c0294b0788822c1622d85730b0e1612580c56309b2048a060c0e101812bbe33e8b0115de11540f486f89607118404a820c9603115c3464aef88ae1a34577867c95ff107c2204afd88ae030c05f846108be0054007806b15fa041a3e2c33905a20c841a187c495fb053c07045318b0e14c2577cafb0896)) (q (ReplayFast.packedGroup 6 0xfc22a8457011a04ac079829d15be0f2c1e68901023e176c0948510811b05b4003406b800a00fc033800700d605940b680f30256016c257857f093e0dd41d581fd11dd01ae003816502da0a12033c15f000f001c4978005000e00fc03388e902c623ec1d5816b1269019e10b8007121200144508457018601ac4378ad7093e15fc257845500b60a6c0974007800e019c0b1828508ae030c0358017011a115405b893b10e2008407c805b07ea0ccc4a340f9895e15fc24f80f8816f001c0338163050a115c061806b002e023422a80b700b60a6c14e864e816f001401f8163095e15fc24f80b7075623fc432802101f32bec02140b7895e15fc24f8875128600840218257071e0942033c217000e023407c810f09aa001c10b808d01f2001401f8195024e05e4033829d050602da0bccaf5026e115c061805d10b20314087805b095e12cc2bf856f0956127c25f819d02f21d84027884d00820534574419d91020b3c46f419585ae2b2c1b040f9800a22b4142889d114e229444c829d00b612bc2bf849f09ca047c22b80f9002a04d409b817481f3001444f8041112e007401280f90036086c451408d800e085c002803f011a058c079828508ae030c035824309720654438802115e1065602d84af0afe132c24f8005007e115c061806b10b203141b883ab1186080407240f3921e23e41d58916811b11541998007033a043c22b80c300ba090c25c805b096615bc25f8471000e085c0ce810f08ae030c02e840707f606cc12184b901e6023457a8179826e050e08f849c811b140c44081ed011903ce0ce810f048612e41d481a706c2243c0788ad51621001e0b584550666085c0bc800708ae030c00b80f311da04f61c3825481e7085c0bc8007021e115c0618167002e04f408f819506160954079814311150c2e0a1888881e703c41b680f3159a0a6c26b88910a76066c261413d842e243409e8254832b050c43f413d91f204f407880f2800f001422a88a711320ccc0028167113603c401f83a5075a227408f88090896115422b88ab119616ec02d8007096615bc269849d0cca04a421781950e8a0c2c53e417982d605e4087821702ce0ea426ac90f11de222c08f81428753086414c845701860174087805b095e12c4259857f0b0215bc24f848f097e134c1ba83a908e321f456e808a8753115c061806b00ba043c078800d004221a442d811f033619921bac457018601ac47c886515ae236a0bcc005114e05ac10b8005113a001444c811f02ce226c0788299007e115422b805b095e12cc2bf856f09ca134c0ba8179022a04a40f382810e890dc6432802115d5085e002803f07b20dc449a8217075624ba10bc21706e305741ec840707f611541b8810f03660ccc0ad8457021e001401f845506c20b5c480894711de222c239819b0e0604a40bd862485af115c061805d021e001401f829d07560b5a1b0c45701860174087894f06c20fd4560437182b60a120cec243097200144568899033a229a142c00515cd069e1fd840304860e444828285034d0d8644982cf11ed0b5e46d887f0336016c4a68ae4859f066c0444285920e0ddc46d41a788aa241c46d887f08e6066c38d41498a12127a09ec90f05362452097c333126503ae2c88704816f118449a890702c623dc10788c3023e08042ee40679592245a003c05b096615bc26984af0afe139408f8af6800b0524002845d07b605b40b5812f034e001c4748167023e23ec24e8137027604e442888d100cb00cc02b4007825e069c1e3800501d6112c22a845700b612bc258857f0b02127c26384dd050a07043a0874505ae02dc132800700ce0194096813d02720b3c39f834f084e0de42a785510b26161c2a1856706c20fc439e880b06d22042167c38701e623b2142c12f034e059c47f8285070e095c132824f043623f20d3c3c7000a03ac225845508ae20340b3890f02d623e40d388df01e21d043a280f300b60eb439f84b1084e16041bc84c70aa202dc2c3806700ca1d92097c00508ba0f6c0b6816b04be04bc02d84af096215fc2c0849f098e0b3c16b81c111d2047c02342d781d61faa167c00500b612c42c084c7095e15fc24f812701d6069c3f5412f825e097c0b3828580b612cc2b784d30962160426384af0afe139424f80eb11b623ec08f80450002000c05b811503c605e2097c00512122b2c097891483db245416c8880825f0f1c12f80eb08961154585805b043212bc258812f03da15fc2c082d7059e14642898285069e0ee415283b1064e155c3c58593073e15c421f87ee8497115422b81c108e61d12002c15d0009084e0bf8056825f12cc2b7850b096216042638b0d102604bc497414995960dc2002c15f159603ac1258371029223a4496892f07b224d402d84af096215fc2c0849f0a2613541098afb00090dc614a8291128d052612580eb07b216dc02d84b10b02144c075845508ae0dd4403814903821d142388370829312d42af853901d60ea40a4480784ae084c12643758962160426384af0afe127c075837503821fae58780b688e3249c2384375896a157c29c80eb08aa05241ba847306561e2c19b815b1202240c135828711f916de22a84571282250c23987450382056c47f44d5924e085e0ad88fa800b24bc1098005042e0114495811d11a209b41b4803b047911c623989468753) (ReplayFast.packedGroup 6 0x77c1e2846c847308e4009824089d3100c23644e786c20a0a272c5210a8a0d741f582ba846b08d40bb44e384860c441d944e183c2067a26fc325062d13761b0857b087d136e20f843e89af15cc21f44d583ae11b2269c2fd0681134617180850329133e17484c6899b0c4412144c982fe0f6a263cb05087d130e0608aaf0a6513061a683b2897f0aac18c426b843609ac12644bd86f60c2c10544b9806a01520a4c249029201120f5c20103d512d6012825b049212ce0a4804285f30c0c1a3402f805e2a22164c05f05a6022c17c82c9098912c601a8056895f008c02244ad852a0a4c5314395863e11b2111c2230442103a08ac395022912ae1348043094712a416382a4893b00c402a448f8066053c02b448b80d2024219cc33901cd122657180e6890f0b5c14744858436093211dc21b04750b4619c82d101ce1c0404544838436095223dc1c314f911e607e8362809f14bc1894041803e013c2568ae1008103ae063802101d511de10d823e88eb0cf4073421f850a0e8c102421d843e087420741518066054402b4471889a2a42230c2950dfd11762268a7488b7115c54a444b8526204a224c44d158511162268aa68883115c54943b3889e0eca1d8c44f07610ebe22783ae862f114418b431388a20c4a1b1c41306c50af620a82bc880f104422043fb889a11d20e2c45303890c662288318862b114418a41c788a6071a1fac41108890aee20a82ba87e3113423b43cd889a11ea1aec41306b90d7e209835e879715dc2b443ad8aee154a1d4c5770a8d092e2c3824a874b15fc55e43a38a0e14121bac50709b50dc62a0853e86d7150429b43618a82149a199c5410a2d0c462b1855c8617158c2aa42d78ac61452167c5630a9107f62c981fc859b164c2ab42cb8b26153a164c4fd0a590b1e27e851c858b14ec2b042c38abe14e214dc55f099d00362c0800c850b163c22d42838b1a116a125c58508b5090e2c5845a842f162422d42138ada0fc2105c56b07e107f62b283f0801b123c00641ed863e2a92060c451018107462268478839f115427841cd88aa122a0d8c4550911069e22a8484833f115c0e7419d88aa120a0ccc455090d065620d82c482f310641b5417788360b2a09dc41b058d04be20d82c28257106c1644123882e1122087c45703a103ce22b81cc800b001441540eb8246010206ec56309c5036e251856f09ce1c4a06cc0db08d60362059c1c1016604c427084c880b714ec27d403f864e1922003c05b124200fc06e805b015e101c1fd810f03622bbc230820b000e246a02dc00500b620c40518931007e22dc497812f10b1016e06e803f000a016c41c890f1172027410080a3128a043c445887100be22e442c80c501ca13342b784bf01160b440bb894680b70374075803f00b6028c01f813b08ae030c02e829101e605e404584c10abe12d40954179917a0b440bb88c081e700fc42c80c5027603cc100893881e703740b1891102d603cc38e8177122904ee06e803f021e04ec0b58afc80b7001441588210402001422a8859018a0394267855f096a016c14d8333107d03ae01f800501d620c449780a310b224c445b812f818a04ac19e8ab7095d03ae01f810f01ba0014075883911de243c45c888b013a066c1008871025e028c25e89450afe132c19e80e881d700fc06e810f080e0fec0d98461041e03ac057828115dd04ee087887b1102080402d84af0afe132c07280c510b104be02f808881bb057406e40f9800a20ba06ec03f01ba24bc0ad80af110a23a4087840707f606cc57788fb074a0eb4148805b096615bc25f891b000a20c4407844b013a028c437893100be02240458199033e0b3453e40dd807e043c20383fb0366118406e820d015e04bc57740dd81ba027409d8029009203e401482128277118422f80e110b104be003892081f30e7c0de40dd815e2bbc002883907b221041d5815b104d023607b810c80f3023c03c403f807e13a40b5808d114e00fc44e8461041e225427488a111320a4402d84b50abe13e4257857f09ca0804389892901ba059c44d40dd800a207c06e8457025204ec0f58847022616d4392408d811a24bc56580f8825b00b402440f9916e24cc187845f068a0cec36940b7862229f2046c03f09d2059c01f808d12020704487846108aa083c45c82010666115c39184550e4e1c844a340b5813206ca046c08d11b6070401f88df08c2115422b820f11620804391830f15b5023601f80b708c21154107808d066603e40e080f1025612c42c084c709ba04b409b850f09a2031405a80b300c62c02095c29100b503e622f834511f222cc4828201061e0cec3b1408d88c200fc107845f08aa037c199846108ba055422f8457068a02340e08857061e16c439d87230c5201340718848816f001441381c108aa0ccc05b40ef86060d2205bc45f068a001422b8a85107e208419d873a811b0a24427403f82b600fa035c2750091019e1568a80807f00fc1ec808d1596019c4978af9126a0eac49988b708be0d1419d87dc80cf2b2c04681c100ce01ac2de894680d7070422b829d075601ac3a0406795962bfc4a7845f068a019a046cac701b901ae26f80ee80cf115c0e0824b0e760cec461403f92020f64483829d1136016c22a8333120e0a74482830f0745001e14080ea800b001c0b4800702ca01ac0338007000a))) (q (q (ReplayFast.packedGroup 6 0x27b619383250d89275e3698a770dc52756208878a935707c410649a983b207b24d2c451089e1fb24d1c323150126760b381a6929f06240fb8439122e06ca4a6c1f1033125262c1852f14ed251e14084de8cd30ee41e0866892730c7c49c494588a2160c297831f01821e060578aa48a3b0bb417b87808a170d3c1e4850b0a39250e1dc83c10ccd22f609388bc89e30c7c0ec841908ae13c24a0c31f010a0bfc0bb493b810a0382487c3c10ca91d7e193875e8e7b02bc53b4557884a1cf226fc44f0b0614bc1218311064a137c2ab80af07d60f8c1d98471024e243a494c435031207644944939860224b249ac18903ee067a499c18903ee03ca465c451119524a60798163125124c6226841f077a228a497c32508e124b60428176820b0414081801a92570ab4189492983721c8a493c329064a1f1a490c3250d2d246e18f8724922f058c07949158842108c3ea49118822131a487c1e1021d243653c843e921300e411e490785fe0652270cab1015e138244fc1e7150520661e4889f10321472468c6b70d86184435c86bd07762342321c2ad0c85234619288d089930f142644513876e144c2b24905855a1e92481c421160d234644f881911a124061df824a91ff08b42b385418a82152a47ec2a90f8123ee07e856491f30e7c37188f785461aba47ac3bd11df08bc27348ed85461aaa474c6e711bf0a8c35948db87760a0a46bc0af024e2a3a468c3c9084e0fea465c2ab09cd231e2b984e5845e1392461c10114f522b611788ad0a4a0aea460c2e90f9122fe1de824a917b02bc08748bb824e130245cc34f0dc122de1db83bb0c311df617482f50ef9139e20a84e6910b221435048b387921b82458c433033915de1e385768abb0a3c2ae8362915b0b3c2b248ab833a0f1c1d748a78842101a452c44f1147104458348098772113c2088808914308bc1dc84150506085c403833307520a3c09f8648913b0edc44e489f869e0f241d7489d845e226e1a6844f0a652266117834d089e10542994897877a0f0432e48958782200a10fc0e3043d224e117870291231b94445c2a30d61222617486c6910b0f2434d488188e6080a2b6c22f077a15b243fc1f708720662418c3b9106121f6117858e90f7113c1dc824a90eb173c2ea85d107921472438c0af062d21be0de80a490d3113c1a683b710cb03f41af485b889e0d341db85768f7f0bb43df44d588ae135242cc429065211c229ec53d067d215e20884130dd92146211873c89830edc260484f8856079c1f8484d844e1592424c3610a95203640685968eff0ba417a877e908f01bc05e4841889a202241fc2e90d9920e62b983f489c70fac271479f864a0c9c3cf4831869e138a417c2ed05ee1daa28fc2ab097e147c15d482b83c21452413c4e50ae5145e28b896e9043004c086448b891602aa40fc3cb0ab60eca40bc4230da1204e1168a969023137415d480f86c215ec559480d95521c1a405c411082a1b02404c24b0ae61c1a271c44f09c51d3621981988e8f1d1c1e4874c86770cec19b833d117d201e22783b7069a138a401c44d0fd7107c263478b960a0fd23b2c6ed076e1bda346c453089e1a323b1c2f305ca1b3a3b0c4db0e8b29bc340433b91760cec4a5474185e20bcc358473f889a113c37c473d85da131a324c3b70c91159e1db856688bb104422e4511876e1442222c1e7088911060ea84408e7700a4024472786ee002a392c08502551c8e0c481ae8e4307cc2c0471d82020efc2814705802a003c086449581ee0462245c48b0159002e00584948dff12041984649845e1442293c6490a4e275a2eec42d084610a440145a9883e1bfa2d0c387049d16362c6811f0bb9167e2cf85a1020216a2120c31d04811c0e1de835c8adb10841a5856d080d045e1bb81168e030aac15d464f8ae60aac32746ff94e60fea332c10702f1193e29082ba8c93033406389a48c4b079428a45dd823a27d22edc25912d116f6211843e8b6f0c841a145158a2a1c1a059c0f1016516d61a683b706bd16c61a5835c8b3b16744ea80cb1351167606680c71345164e20f83fa829316444b5400b8016000c0a4421183b605fc108459184be099451f458f85520aea25ac215096916364f681211425162e0f38445040616261d1859c8b0f07c40ea820e8a1b1294286825f1606091a24ac495022d16160eb819e8b0310e40d3457f875614fc1e8457784860c441d7456f862214d22b6c5730a8a0d722b5c45703aa11b22b4c3d5086e06722b0c3bd0ac1159e1168565869a0d722b1c31d06891586115835c8abf0ebc40c83fa8abb0ccc2a54557864a0c4a0a3c3bf020205c40a3455583ce08122a9c3010245153e1438a14839f10dc0e7454985120a1c4ce4547860a048a267c423099d084e109854186c20aea0d8c32d036114fe16284b68a770d341af453985020c4a29bc28107650dfe1bf840e8a67090c167835c899b13341d844f589ea13ba296c3250629139e27382ba8a4f032c4d541c5877604a42c18ad90389147621383f08a2f0994521451595da15c2289ca79080d14461a683628a1f0a24143899089672c1453741a58966091a0d0c1a107ca069203ac075018500ee01d8369021910ee21d840e8a170ec4283c1e1024e03ca282c3e107f5140e1a5835e89fb0b2c2a144fb863611b227cc3a90ab513c61e1846c8483) (ReplayFast.packedGroup 6 0x130e2278948879b0c8454040c181821b8c0608617079a130c20f81cd839a172a261c0c10dc60304209844f076e130c36386d3055a26a40578a7f13ad130e06084cf0dcd0f36060864686c714ac16f4333855a10fc18ac5730ae214c453884e1062907361a683b71185030628580c105da184c36680c10a4a073409fc34d076e11442098a73044e236c10b833306d60ea409f8362839b142c06083190c99030629284510a16104c0ec81cd0c3a0efc141836b08a212cc33e86cd01821fac05789350df10736292850b03b219ac1e68673126a073405784c30c2519ce1db841303b2200c1db8413128a1b420e6c31f069a0edc228841303b224d40fb8933129e10e405783eb010a049c04d8195054e07321e6c3b70a16104c40183cc8cd7149432b850a8ccf0c7c30987810985195e2098657134619ca32bc3b708a2104c259464d85da1d8c35a45258a4a11bc28584130632185453a83bf10e1149629287f70db9149628583190c2a144653a87228a17142c18c84130dee268c367450b86321b6a26fc3b70a15130e17684c2862f144414085430a5e0c5a1e6c0b7099e076436182f30df2147c36e43a788220edc12585730e8902de292831906a6133c40287ff0fe61ed420a87fb0cbe0eec0ec87e709be0f341d380b70f9d149618c86e50632197420984cf100a0764292866b0cce195c1a684df016e1932292c3190dee0c64267865d0a4a076438c8413128e1b6a38cc45b0fdd19761df83b70ccd19660e581b28a4b0c6436044cf8f92149432e83530f5e19643f883bb089e104426787c28cbb1f2429283530d761c6432e844f0822192c44b84ce8e331f241a985250d76076444c87db100e1fdc38c480785e6104444b84b28fb72264179841107761f6c0fb8439126a24cc0578127099e131c1f083e3039a1ef23edc41107760bcc3ed47e18822113c1dd87db896619e23e4c52506a60ec618c86ec839b236c2c1836b059a0c540e683b08e470efc2098a6310fd073619083c70399149629286b90c8e104c37186c7089e0edc267464786321b92292c353112e149432387f70e451d36259867c8e47284c282ca6305e61412338c61f0db6116c37b46478a4a0c6436787630dee0aa44564557889e0edc477452586321b0429d87f70a4914ee1df83b70c8d149620985568a1710fc53c853a8a0b104c263404f809e150a18cc3190a4a0d4c36f43198a4a0c64371445b889e14121f5c189122e1c8a18cc5250632253437386d30d8e104c156832915010c6629281d907d6116c0c4892903c20c641db844f0826160c53882cd0a1619c442c86c68ce30e5c3ed4319876e113c20987e10f920ab42c182810a5e0c6222dc52508260edc1f586970dce1b4c33b86c703ce216218cc31911ae201a1f5c45b015e14941db844f0826160c1f586d28a5b0cb43a6445b9352076422d81810ce20d342278525073e104c36986770d8e1ae435482ad08620b9c1168212816f160c297824b0b2a10a40e880c1016e07840578181033d141614088a0879b0c9420a824b079a165428243cd864a092c2c185950a5e0b341e6852d0762078445e403f864a00fa3afc3250ebd18d61e4863491770d341d8489988a2113c3f2437b82260dea426c56f075d1496292839f06a623b2292c52503b2213435f8a85127121361a98897109a08ac227841311f521361a9839f0a4a225c2278413042e0ea4351884d127114961cf835311da225c44c88f68a3f0a0411787010a3e1494057831111762a3a4d1c2ad13452a46375822f1195225e1dc88968447088c12a4869882621a21f5c52f059a0faa324c44f082a03f43244487890e14d246dc44f11b5130e21184c295130f1c19088b0950f104440143eb850229dc18b83eb06420ebc1e388b0921f005400c82b48ce307dc494458b82e2162a1a9c39b06a5155e35f86710d6a113c2ab4805889a113c40248d184522a5a455c44f049521c640186dc905f0c8445544f18f8e200a1a9c39d06a51376190887086a713c41a984dd111613c41a984dd0e8220ba43fc4b30ce920be5328a6310160a8c259866e89c72c14537867089bb1d0435486770dca1ae43698229084a137209fc281051e0cdc09f84e30625137626e8700897f0f041dc864686a72994278874114c6202c0c481d908ae12fc49a80af10fe0c84468882f0db62c141a9482f94ca298c53f882e91a31a8c15186b8897f13c43a088d1121e202c5328a630312115c141824b06d615cc25f83530db512fe0ec84bf015e116a1a9c6a704522acc27383530dad29961dc83c10c3912fe29684bf05021be2487c6a90da6196c11488ca91a313c435b86bf05020e4c468482f85560c52408c2ab14ed1f76228844f0fb91fde196887e86a70a9c1a9443b87c6139a1a9c41906a610ea3e3c3b9121d14b6155852c8cb70ee41e0865a8f630fbc1f288108f57114422787aa8ef31ecc17b87788ea31d443ad477d82e2080a3a8c2f70ea11dbe3c687f90fee1f1c3fa8245079229923a0c76f0e8220bc543476f8ede1df4544476f8f421ec4177876e95131e3417387c6950f1e9417587768e37107c21284210e35199600c801306aa1992542c31f010a12c40704a7d8df20c9436c4a758db60bb4362494d88660cb44a64a73863e0b8c4964a6388a2113c36c4a13884a27d6211867293db27b436e83230da1)) (q (ReplayFast.packedGroup 6 0xe9c4908694874f10442f486230dc60ee440141ed863e0f0c20c84e902f1041e047831f0c9a00cc083810303da033c536812a820f00cc0838015018607b604781ed0353023c18f864d078603540ef812b081201940bc410f924e1f0419387de81671d4c114875a815b0a8c31f408f8166115c1e1841903b212cc3a080b30c9a030422b83c308320764259810f02f20d541ab830900a21cec04780ad01ae1352047c73b037a023c03f801a811f023c00d410f816619340608457078610640ec84b307260c24087414f87ea1c6c2b88a7109da21d40a5868115421bd20a5c45d0a2a188c369410f829a076439d810f029602b2087c14f029a1cec067810f03a60fd40c481bd092a25bc28b8a331436047c2f1410f8ae229c40a7814d03b2033c0e9810f031207840de849510ea25bc519811f1435052e0de80a7031206a407940c188ae0f0c20c81d9096600fa059c0b3063a030417183488183052c1c980c1074d14ae32a83c90ca50e9e37d86690e7e202c3c540c18e7e202c295856f12860e9c34f80c108e10e9e2ee83a68adf189420888948a570ec429540c18cae0794060861709cd0ec620f841114ca0ec2285c1af013606ca198c1e50cc9093e31186e48167137432683930c6a1c0405983c30c9a0e4c2858700816705bc1ec815f0e82093c19883090bbe1dbc05983250add177e38381950afa14941d1888114aa177c530450b87b60f1c3a0850b032a112418485250bbe27941008a368e03052c34bc53b0e7e19a4338c9d50df508160f282048ccb187c3be85d28c6b052c32683c30cc917f64f48a53040228f2059c51f03ca294a030c0610165052e32683c30832077c0a5831d0966100c0bc814f0c6a0f6a0a5c5fd06ce052a2fec741078619340bc8393029e17f444840c1818223f22fec6970bfa137438086708e17030447e87ac8e03065429289ed05521b1a369c8b30dc51b461bb84b48d2f23a426e81950a4a1ec42ef845d078e0f6a2efc2290bbd19ce15d85248ce31cfc20883f50ce2107c2b889ed03fa22e43714671832a23a2112c2530449188e53e832507921b5a2f4c6230bd21172311c45d0b52079419286868bfb1b9c30185fd0c4519ae0bd83da8ccf059c0a946478042010a2efc64703ca177a330c6c30e021b7232bc75d03ca1cda328c68f02521bda321c45b032a190a327c3090159192e17e83488c4b18942d444c78e36131a31ac64b08d9189631a86250c5b18b41e4862e8c6b18d431b464d8c9a12c2047c08f014d19361b4814a8c9705b400346478ebe1d4a311c2a30f3915be19387c08a4b1e7c292414b83be0f0c0a5817b02a506562d4851503ca15bc311414b82960654322c3c307b5190e442869c8c471d1c3a4456f889a107c28a81e512220a8c1dc8732832b077c1e1816707b2054a040c31f14da006c04081948a7715bc29d87788c2f185c39b450b8dca1b6c192850a8c2f08a439a46038d8608a435945fd87ea1b7432786c28be71e7415187f88bd30794344404192de01044db45df8e5a0ca439545938b261d5c3ae82f10ecd164e3a882f505e61d4a2b7c79d0f760bc43fc453b85ea0bcc3c7452b8db60ca436745258f420ca43d4421d8322087228fc74b05461cd2288c70b05461c52285c50b11be116c445450b8dca16a437344e3864a1386151878886a717a42fe85f30bbe0aac19482e706a5137634b82a30d21134630181130fe9133e20387071229130621087d489670c74236445b901a164a1fdc309014d0fae3bf877505de1e8a1d8ca63098d0e9e21387d2827f04fc01f8333863a0d22109c9f1141a0eac507413f807e0bf409f41cd869a0eba09fc213027e06241d881cc84270ccc09f818903020734227834d082608bc1d386150c160aac2128212874f116c3914333827e06240e683b7089e104c271413f827e1afc44b8a910db104fe19981d90a3e073409f83b7089e104c3f586dc866704fc0e683b70826200c361413f839a0ccc09f83a707631b64228861d08260efc3a643a78666076428f87230c2904fe35f8333039a0e9c09f8644866700fc0ec831d129e10e40fb833307d50e9e0e6853b03b21adc3d583a6827f0764311828114de15cc29885590982049c547813f0e790e9e20984b311b6085c121836b15520c441408ab309821c34093856909ba2a3a0e6c1cd0ce21b021b1c30506910d4e214836307f507e60fc83d7034d0cce04d8348839b00fc18e8349060a00fa09fc2ab0c8503061558904816f15bc53b403f816e0d4c36f8353016e1bac06080b706a6073409f80c1016e0d4c0ec83a7077619843258651007e107c1768332874f04fc0608411089e02dc1a981d906321ef44a387d0839b062430c81cd0d910c662088850839b0bb43f0413f8fee0304208844f016e0d4c33c88b709660bb436440c186a60ec405bc13f0dc6030420680b7063e1344060813f039a06240c08677084a1b4c1a6844f082610fc2b988a9055a1b1a0e6c319027e1b9205bc0b7027e03040c486170cee10940e6413f818210341d3831f09a204fc060861d077e0c6437b81890cfa104c53184b2874f04fc05b83a705e61afa1d3c0c1027e1afc05b84cf031218741df88c70ec104fe1d3850b03b204fc3338614827f0e9c28580c103120c64288813f0cad0e9e267850b076e113c060818908260c643268803074d) (ReplayFast.packedGroup 6 0x7f64d080cd13a507b60f689928193265c4df80c9138907be4dd80c9138107b64e180c9137907a608086ec839b19e4080860a8397008c02141c78706103a00fc01f008506d600781b4838b060c0e341b5802e08f20d5c019002e08720d4c31b0c950696191833e833f0c2c2cc4081869a0b3c188808106bd065e0ed887681670ba405984da832b0c3c4ed414f871e120a09ac301151504ce1de8910820f1624102410580be0abc16f40f9863e021448340eb86de065c0fe40df95c6010a069c2f30a7903460c181e3034503061db85450ab2140c040c08101fe049c0a940b38ae614842c740ad876e0732040c3b7117501fe1db856480db10d40dc854680c3099401280428003143412f838b0116002400081a48083104c480403d83aa26aa003c1e50d050016002806103be001c18f893a800f0e4c03081df000a0f0c20c80ad063a001c2f980d3000a0c243a0832f01820712003c06103be00141e18419015a001c18e8005007a0c243a089b714960a2c521403d80c2001c18e81df000a0f0c06283090e820da409b815702c600bc4b789fd0082047450d4007863a1d04003831d007a0e9c29d80de807b0c74474806103be001c0de818901a60c7400283c3010200f41aa83090e82133c2b982250a420a9c1ff822102f60554036807b01a20af40cf8525105501b618e832f099e15cc290807f02c615ec1b8806d016603640e585fd03120c740e581b3010e0264075847304020d4c4f0811f12b103ae22489711442294415086d0816702cc28a8201067d02ce2928325064e08a43bd407f8ce6297a036ca37135e0a2c51d403d80c2001c0de818901a6117c00283c3083200f403f8367081e0ad403680b901b101fe0c481df0356067c05c807e8103018400381bd0312034c18e81df000a0f0c2c984db00f201fc1aa8309065e0894153808101661d7c533828b137101fe082803c80f302e403f80d8807b077c0c4815702f204cc0b1840907fa00f400d80b900fe01e201ec189010600f404c865901b1037e083883881a701840ef800507860da442e408f8bba1302040c5730a420aec3ad8759064a0c52030c39308320f0c003808100c204ac4a181950df501960f2847080c30184208841907860204095866901d62c14267406188320f0c040812b01a60194003808f01f2018206bc41110810186171813503ca01841a1408f8822037c0a7408181a6020437d851d0dcd020601f800701a60b8c0328081125a023a040c03f000e034c04782370466034c0028081010a0362040c2e301860054040408f8b26023c06b40d3872610641e180d3025606a433480eb0ce106a600380d308320f0c09583b11286065634f868f03ca1b6c37986f70502206209ac411026a18ba0a7c4110c6e04d61dc88408257115c0ec84b281a7034c37d803f0cd22754075c453089e1d3a069c393007e001c069869f02561b9206bc943089a1a3c0f283310a0213fc1258a7107ba0fc41278aa281a7001c01f80d701f2104431280d303ca1124295832501d5035e208889501ad04ae34781e50cca13fc53881d10d9d03e620880df8782210206bc631054618ca069c1a90c55023e208853b01ae03e2032c31f01a6001c18e83930d2e13743a0880b011e079406f819508e6019206fc9430e6e185c465874281a70c7401f4007800a0f0c003831d01a5001e002800707860c7c069c41903ba02b606f846c80cb034c07c4007800a001c0ee83c302fe04d40aa40078e82001c0ee880b0726019410681e10159019640581b500ca07b42f9406590160192003c1dd000a0f0c01f817f0422055410781cb01b201ec050874103de078400385f307261c6c21f85730a42053c1f782bd0d85001e00281e1000e04ac1b486e509921bfc27181c593720a3452f414b8f820a043eb412b8726052a06fc57501bd03e632d884081a716a419287c7108101861908514800f0f0c00281dd000e018410681e10e82202c056c0d3011f202c047880b015a222a030c74100c1035e17984bf10810186002806107860774003880b01a71cfc334878b0be501860da8060815b145419284f080c30f0c00281dd000e0184405839300cb023c032880b14ca200a047c0eb0dc90196226880b00ca02b436d40658a3e07a42884061878600140ee803f000f05fc0ac4005811e07740028419078615ac0698065000e115c259839303c223a40a58890800f0f0c0cf820f081605fc2588178800b023c0ee873b07861064030831f08da100c06b8179006a001c002821100ad035e047841907860774030831f08da2a94202831f019e0da409540ad928602b4192851f08e20f9421381c51001018604781dd0786031403280f9063a035c069806103fe12c2030c3c30e7605e41ab81ff00c2193a0ffc17f02a604d60b2820e80c31cec09a8061041205b41ed4061841e0f640ae806107f507b6334873f098d06a63168629064a116a075c65b100501860ff809b00c21d040d489dd12c628444f189cb023a03aa0d4c73f101629943c581038ca2187a030c74113e227bc10989c713b201844ff40f98786077439d841908da03e40038005841212440024065811e0774032817f0206083a083c5210c061982081c16d0991030649384e10fbd023e3268107011e0c7c0ec80c100a207b40818a6d0e49041e047864d0352041c0f643a78c86)))) (q (q (q (ReplayFast.packedGroup 6 0x107c2e883210de21c741e786eb073a1abc5698ab90d9a2ab412282af01120b82075c1e10a5203dc37b84110642073c0d3858114c61b6436686f1083a19f415682dd01d60b7a08cc0f70dee03c408b80e50afa0e8c1ed83210b521be40be817b0d3a18742e8877d03c2073c2c086f10cfa06f40ae8113143d045e07b86f706420f1c08c834905c6045c08c834905c603dc37b832107aa1b6436686f1055a03942b88529155a0c0c357411981ee1bdc190831b0d7e1b6436682e901ca15cc29085310b1e0a1c49541178b521be207bc39f0d5e03dc1cd86ea81ef1b341cb86f1048a0d2c21685610a860b2c1be85d1022601b433e40f588d20d22078c6cd14c611a41da80f10dee108c07786af05de2442078c46906c503962de86cc81bf104c20a8770816f0a0405b83ae81b70d2c44940bb884a228a053c1e503a1005e0be801680e709e411c400185260002038c54913a101be13380df0671017610b83e706b9016e08787f8808f1b542e486150e3a1b5a022c3e714f500ee21186c480470c6c1a4401d86f609944bd401b85d221f200bc1dd041d00560de8447014d000e14f806f002a261c02e8951023e000c4c8802504ca2c22001c29f002e264c10d8ad30036005c4c9825106da000a00dc05d12a201bc00a898704ae011a001c29f00de00544c3805d12a2047c0014017802a261c149805d12a2097c037811f074a0d7a00ac06f00ba25440b581631336262414b805b1326097c011898501ee00541b6803b080a264200ac05d12a201bc0b5899b02c6262402d899304be008c4c2816f002a0a5c4c68017088e19141d0401582d6266c0378163131201744a88257004626140228257052e01744a88b0901ee01744a88015003a009400d899104620432022c06f00b6264c038804480b70e3c0ba4045932201744a8806f02c626240b4898f04ae008c4c28215008a016c24a404580ba25441b6844b159e102a011c0230242011425384eb027101c602e89510242261407b803a80b7016c4c1406f853e262c1248995131601bc038857f131101c60ad898a80df0f644cd815d130e0ddc4c9836d02e9017602e899b00de264c13a83fb0b4101be1c2897f076201ae149825d06a501764c1829700ba08644c9405d84ea100a02dc05b02ba262a02dc193131a016c02e8071008601ac0374071804a01be4c8814f132a0a644c9405d8402127c02e84f7037e07aa035c25704b6264c1c7825280bb005424f84a509ee0a6c43180e501762602023c11f15c2011a00bc99704c212540d6835312fd005600b8993088601744c38017132600544c7815f02da262c0ff899a802b00544bf805d130e066c035405d80ba26640ae898b02d2263c1d284cb130608041ee832c80bb00544bf801713260b6402e80f4802f00544bf806f01b6261c0cd898f002e2544039807106da057c0b2898b1312047c46c40db871e01c200bc275002e0932039c071052e0e1c4cd4071802e0952037c017049a01cc4a8806f07161294038407380de1314163826f04e6260c153899680e309b41f8406f802a25fc02e808880d7005442f897e802b005c035842f002a266c0b0898b02d6261c037816d131e263404c8951072a011c06d898280df047c1f2406b802a266c0398071108a210c1bf4015802a0a7426c401580de260400a898b02be263c0ad8989038205744c380f10cc604c41d58994802b01ac4c3801500e201cc4228843131a06b408c838d038d01ae0078117023e07fc4a8806b1325045e14b807300e2005c25b84eb02e6045c4c787131305045e0b2898901e2045c4c9884510860e0412a444385322652217c25513250a7614e8994881710240b5899a88130a5c56942a7854e0b944c942a793220cf413a840912a2266c01282a688130e1c0bac48302e9101612c8ad0880709341fdc21b02e90fc6030899087df12a41638460874f095c1d343e5870a25421afc49f008d0d4e169835282eb0d7c4c840038b760e9400185b880b708041d284cb096e016c0c981ad03d6218c4bf81bf1302124c072805d017504e609c817487bb0cd407443a7852a110a05dc0c501750a7e148899484930f644cd4219874a14641d382e5132d07fe1bb829f03fe25444c680a3132e260c172825d0a362b3c124821913290ec64cb83a7814626320ffc11f04be07fa1cac099013625441308996870b02644c6437f870a0dfa1c1c3d707b50dee12c825f12e90dbe469828d10950d9e146835f850e26521a2c34506110d5e04d882c85cb0a4c19e825d0549017e02f8492854f0a5c255424f854e105c20d824f05ca0bb4360424f882e093c17486e4846708e44294035806a08ca1aac419083608e21a9c0f5092e0024123433f8772130a198c31d01dd0af615482e90579032629380c885f70bec1a440cb81961112197c2810772213418943258826216a0f6c59d03d9015602a8156862b08bc360430f84be24f2153c41708361ad43b186c685170a2c1718465082e1d8c1a486c68517106c35a424f88361ae211ec34b0a6508de1db889a8467106420d8476844b11941a4421d885e0dea109c4531505084620d81df072900a60148056809f0aac1a6822f0e060a04027420d8ace0bd448642098b1e0aa454e4205855a14e20ffc29f0e4d0346217811301a107f653581e309e5032e2c48554818f07f406580c7134d) (ReplayFast.packedGroup 6 0x43c02d813f06461f62170c2e10c0d0c0e132825f14690bf61b3850f13990bee4ae825f142d0bce4bb825912f90bbe01c823e85d30ba417741bf837e16d2177c95f04b22582174c26504be288a16fc96504b2259a0a4c2df02910b86140860085bf16442ed42cf804e0b3c1dc8411115615cc4fa8406859f0b3c013405d880e15cc554854500b902ee22980ba82b31cec0ac421d85d204e20b3c34f079208720b2c40102ce05940d342dd85ba0bd417786b485bb1a9417486a2854f0a9c35a82ed0d710a3e140828e859f0ee421288a4838308bc0e042bd82ba05ac1ed42bb84ae0e8215bc5c10202183207bc45501ed0a0e22b828283d70bcc0f5404587be0112157c44f09990176209805c816f0ee405b404588b20112072c3c501c90a9e1798888853f00dc06c429d884a108438b4207840e0bcc460429787721fc2142c453089e17620c1c183052d09ce1f482ba8427108c21086ca83f707ec1eb8580840f1ecc17687a683fb0ee401341af83ca21620aac46901dd02d605a81ae8067054c019815483c707cc3b441c3889a2afa0a6c44d089e1ff2094c5b708e102061de828480470edc040401b803609cc55a8022822f104c2994023803604a422a811700460a0c35581c30d52168c348841314c6038c14283a3040e170c0b8860e804709cc00d83010045045e139801b025211541e280f703ae039403f86ab0d22104c0eb83c514c6168c354821f0486078454f83c707b2020408b412984e6006c0cd8691029a04a40e181fd0cde104c0f185c30c1e05c410941fd8826298c38f86fd0bae189c1df810102e20a14541837503c229a40e787308253053400d82730eaa1cbc31d85e1053a05c40fe81290f25053600d827308aa03dc0cd83970cde168c34186a701621a44356814d0b850a760cd8708852f04a440f427384e61ac2141c0f7007d09ce139807f877a01fa139ca6304621a92136c3190d49099e18f80e084c30984144828713610986520828d1369096e11381c484930c7c325401b80361a8a118c4231145082e15488f480ff0ee43c9401b803601fc21981f881bf154410e401b8d621aac06f8a63077a085c291801b0d4907ae11781eb07c20f8c2a08702827304e426b41c3877e0edc31e407f80fe037c118876d0ee21dd410583cd0502070c458423180fe037c1188249113a1e1a124c22f077a096c12483970f2d08c63c282ab046215a41908a810f2508c63c282ab0f221e4c1a78231079a22c2118c2810772298c2bb420b855a1daa03fc0df14c601fc3c2876d0f120ef410b852300361dea03fc23101be298c13083bd00fe1dd43bb828105060dac13387730ad20c8418983e3114501fe03f8569064208bc1de804f0f360fac465407f81be01fa0e1c3c7064901fe155822f077a298c1368281069a013c03f81c10642150c16783c7033a14bc166841d10220ecc0e1820a84db298c11e879683830a040e0426794c6240a130c23101be298c3b8879505561e4c1dc8281067e2a0419085690f2210841a7847b106108c639787350e5a1ca411783bd0462232a12dc22f0502013c54481c08493298c11e42418842228a11bc777045e1e5211ac893109221f2118c72b05d21ca20ffc3bd03fd086e2b9887b004d086608d88248423090402b4203804e0ee445141ff88a2085a0f5c3bd0a0907761de823c83a30c6c17d41c793e6111c4fb41c5863e05da0e0c07f037f13e405641ad80560122046c02d011a01220d2c1d701e502361ce808c80e31524038828d133d0236016808c833706e421a8552806700cc086400b84be002a0bac5d5020218820b9c65d0cbe0eec3fd414d829a13d40684161882608da0a7c1bd015105360f181c4827f043c3f74139877a1392037c02500dd04ce1ad813e82170534085413186060892044c43d011104661de8648811f0ef42ae4089883e023a03ec0371555007600e825d06f5007600e826304d225ca00ec01d14b1009e04486e3022e1bdc01386cd05da108c21f857b06e2069436c403d845e0462013c1170dee1b3421180270dd601f45318132804f0224371803d0d3a009c35f80e30b560c7c04288f705fe08d2013c6cd007a022437181170dee0adc01383230db1046641383f4822f022447c40f7878a0842065c327019503c621882450696044c1be403d81121b8c01e86eb073a23da03ec0f70d9900f6366803d0dee298c1de807c807b0e5c378811703760e7c01e86af0e7e03c208bc3970de21a341cf80f10d5d04161ea872081a707840cb407d81120c6437140278d7e1b34154842301121b8c179869d087e034c2b9857101c6148429482bd0b1e0b74082802700fa0a4c1d284ba81ef022437182ed05d61bdc1cf86ae81d70d2c2b040cb81c6032a059c34b04390226044834705c6022405985690de203ac357830505fa1bdc36686bf101e2342059c0f701661bda07bc73f01d61abc1cd83970dd61bc4078c41306960ef407e856081d70c0c044834106361afc1cf86f707320e74378856d0dd5039620d84fa816702cc35f831b0112134a059c0b3045208bc357839d0dd502ce37c80b30d99022607b86f70112039441f86be81cb022417180228113174408c80f70dee03c408b80e50afa0e8c2b885290ae615141ed816f064205f40bd869d0c3a080c075873f0df2162c044839300821baa044c6f70df2)) (q (ReplayFast.packedGroup 6 0x2552055c36902d60b7a004c09701520f6419a8a3912f2279c00480cf14ae28941b4811f09322812054c3c307b6057405480ab144a03541b4830d1409035619a800914ad02ae054809712f102a602c8563012e02a4144828712a612e44b940a987360d741708063063e0f0c1ed815d012e016405482f114520da408e8a0881530e4c1e183db02ba018c1cd835d063e0b8405586f3066a02a2055ca2b023a0994505836914b902a61cd814b096e1f1416282c3015202aa067c7c5053603a41008169149d02ae3f683c9065502a6194828107a5027e048886e812f00bc02c83470146018c034c73b04c1018e17c805987360d7402c83210db60e4c37986cf055a0a74013405980c6025c1ae839b07261bcc1ce825302f601641bb815d000101661e18419148a0164095815b020628b202cc059051226ca031c09702be0f1c1c9809f06ba0e6c0d481bd0de60e742c0831306ce0c840318069048a0b9c181409f82fa025e1e3864480df009c1e486fa80d31f5c1a780630fb2052c1dc83c90abd018e213842d0fb1017637985f9048a178a021c1cd0b7d00e60ba86ee806707a44664031849e20ea015c113000100961cf8049001e00ac04880a88043089c02e401f863a02c2000c9df14320a4400f8a1b0002272419e802106f62572010ca190a9e09ec1c38020803f0094018801f070e0bec010c73b1359007e0128a170002272400f895d0042010c24f8a1905320e9200fc01f070100c613b8380804b2864135854e803f09e4562400984ca128c03040018012285400084b9006500261c7800191ce238c0008009135a00c410840098002031419a828d142a00244ae89df004a122400f4025863a0d2413582fa8013277c000828d142a027c50d80c5066a009450b825d05260e2c07382d30012132a012c26f0909003615381e28003003450a8001143600e412b89df004a09bc0498a17139e0b4c14980090a320b92004c5090c82091c004808a804b009424e8033870e26b2012c95d13be000450d803904ae03141c389ad08ea0a6c25281cb13d602ac0348025143a003450a80f911c6239c06a8151151a0da4085810901f6123c019402593be0e9c01c400d8002286c1968a1d13be00944e7809312ba00340374025804a276c031800d05a100961c780cf0709000601c800104e2285a006c0c5071d000601c8277012e273c04f895d052623844728a15004a018410a84b5093e12845708641051a26b400089db019e1272000c00105aa0b6c0318111001a06141a88409097900e61c0819501f2286c3a08039142e0974352838d0246122a0cac0f906120e6c11c403981f200e411d40f98582065405580f9035906561608a1b032a09a4049895c832b0b0450d80f9065a287419b8085143228743c18847032903e607c83818702285207cc2bf070e26b407c849c85830b0450a8085071f12741c2438d85a60e2e04989ce870f0a2450c4385851a26b21c0c28714310dfe226889e86fb10e4167437b804212aa166c2ad059907a62e981e90c3d041e08380a686e306240d2436d88261aaa003c0070d2105e61ce83c3025a00bc0bc43678f321e741e4879a856f0adc34c435f810a0d7c07b873f077a096a1afc35b112e009c227825b80ba096c4ea43538fd21c440898600867f0e1c129432f8736006a03ac1c900e903ee48780fa864b05a40b58a9e824710d4091425184a2291a0c5c18b15350bce063825903d90bc6179825f04ca296a166c323065d0a761a7832e850b0d3c157421388461b22104c413117d04062e481010c2907ce11681ea83bb104c0ee41f185520b9c47f41eb85e2109c12283270411078e37287630d81051e0b08026817302e4547407d80fa006600c882081bf0efc06f40b1859e02c40fe8231028d02c6058835d1131051e0fe80d701620d7420887d10f9a113c2c188a3059a0f840f140fd809a051a058c0fd077a0b3c05881f7004e113c45181cf042503f61de80d701f9078e1f18439082200ec140882f150102c6013868d077a104445183e308461a1436280b1067d0176208805d07c20f7c29941d588a6043a05dc6e703d61b0a005c11f0526002a022c04506be02ec082c1f3032d02ee1af804506ba04141de80bb14261a34451410581761a2c33c8453084a080a05dc1f1032d01161af835d01760b3c082889703aa011414282410b9d011644b81050d1a0114120861a808b040402240bb86be0d7405d8105112e0c941a941d583aa078a05dc35d06be0a741ae86190cf21a2c1e080ba853b07c40e78897053a0d4a12dc2e304b50d7e1af835d0dde0ef407ec73f102e228a022c045082203f42da802680831c1c2b9844d008109ce17a822904e50d761c9835c86c7114422787bf0fb90d7e0fe80d684e710441398573087e0f7c21d42738a4209ca1aec1fd14c6084c45142df8b1a0b7c4ad4029813e00a21a9ca63114502c636280b10b490ce653189d484e709cc1254005873a0012181c22904110b7e2c689610236259a068c24b09de03420d1c11b0345037e080810e816f02c415680b681830d3406080de83bb08bc0ee41838776060a11bc30305bd04fe09f823683df104c23c40c7818e07bc0014325884610843e5423d882608f218fc79b05021e2218cc2e70b650c4e3dc87b707921eea014c02901c104fe11582290f69043e209886480b7) (ReplayFast.packedGroup 6 0xf6c1e3841907aa0e641c480070b9a105c20d80350bda07c4303403587e60fe420d82cf0366078422485ef02221822017c02908c60f6c20c8417083600d41ea83990712001c01785f50bf217942fb85fb045a107c2894035882e00c420c841b006a17d42fc85e5009a022409c40358052118c1ed803382d600ba018c46505c60d04127402f805e00c4411811f118900c60908218805f00a441488c9023a2372014c0310052106420b841b02f6042401c823906de01040f44029883204dc0848033026e00c400384650832119c20b841b006a00bc39d8853027e098c058802910a900d609b8033009600c420c841707b20e841fb83f31036010c0188035106e0a1c419404b8062001c20c841b0072099411940398062106420b83d907420fdc1f98039008705741c840398062015c009824c806700cc09b803108ca106420b841b06921d0440a88d5028a27540f44033883204dc0258043006600e446640438062105c20d84650832119c05080e1047202c40f4813f11a500e60a2804d01ae00e2018c17d02ba095c232841907e60fe40af817b0212010c0c9850b016a03bc018824f11e201fc46a40338832105c08480328087105c0de8419021223340f482b7008601340af803903ce246203fc0ed023a0454257400780fe0e5c356807f0736009c00383b9011e0f24054842706da034c0e14007804e03042e18551000e023c0b3866e818301fc1cd86ab0826298c45f4007811e109c054807f07361aac1b6834b0182009c1db82af000e070c09380d4818303a40474007800e070a047c08f0d6502a603f839b14c61aac2e180df0c1d023e197807f80fe02ac355407f8d62007c2b9835b0822298c03f824a80430084513406385ea018a026c1fb059d005e047843308720b3c21b86f302b60314006870b024a202c20e84010cfe1bb436d8027002e02a402681db099205fc1e380c10ba50136140861f009a042c0ca868f015e1102054c0270dda1b3c0f881550d61005e2b1847f002d023e2198439059e10dc379815b018a003409286cf0dda1b6c18a802703e20a0435880a9066207a4026808e81531bcc1e281bd00ba02a20adc00900190496219837d0d8100361be800c818b0d2c1a787fa801b003421986c108661b3c06784370de6031409286ec82571bcc092c34b04690036219800c820307f412540f1867e0f6a055c39307360d74379800901560e6c1ae80c5873a222a02ec5d3022619fa029c0f7005700ac1e18382805700ac00483d9065a0672015c101086e0ff41ce8253087210cc0de82cf07fe0024029843708661bcc21c83c708fa05ac062802b000209140788a4880a70e7412981bd059e05e402e83691236014c0c2405d8de604944fd8a45149a25b402e8377024200040ae8a30824b1bcc0a5831f05c209144fc896b023a0484000815d145d0316352879b069e0312080c00903ea0f5c0d840418c321844020861280c70bdc35c40478602009200dc12b02b6018c237801b06b60e5c34a86150212040402385c90a9a05c41ba812504d2071a0adc1f502e90526223814880c711bc0ad83bd078a006c182806d072e04ac1ed83c7035a19d436b822b00c506b6237801b0be217fc1a481f10636179a0adc46f003600ee15180ce8043111c000401b8dba008401d801b073e1b6a01dc39d065e1e22010c02100761b5434683930dae1084101403b8d0e114c1de803b114500860ad802114c6006c31c8009078209b43c14021873a0b3c0fb81cf112e008444c82410fc500860fb81cf14c61b5c30a81dd004206a435b415b82b60b3a078c6f306a603c4191802b8e1e00ac2fc419f80121d920cac3b9045e121c408404d8b5a013430f40c58f121e6c166878c803f007c1fa40818826020205dc30500490106211821c8043010401080c50b5e0d7c01080bb077e10f40068a86804300841df83388043033c06282ed0b4a033c1ad82f700360efc15380211281031606280b0830b06f413040df8696037a0c1c86b10da11b20bac3d7153d05a65038259140500960dd81b7091606dc012408582da083a00fc085003e0924058401f810a0b7400f80ee810b0a9c0b48085016105a6058836306ba05d444b825b02d105d61ae82e3038a089c1b1841103be099c0258175048608c412d82d70f9a0a3c3de417582ea0bb41de829682eb0ee41de87cc82d3084c451415b8872075c0fb899d126505461eb81a702be0f6a095c3d902be2a7a091c25302910446211820c8217113c0c141038e0a02f2078c4d10e29033e01380f10d5203e437283b9019e09cc35c40cf81561b8406780f90dca0d7c05840f981560e5c37040f181560e6437040e98792009a06ac1e106e102ae06a80f901d219dc013834f01e21b7c2b08543059602ac2e540f187360352074c0d50736009c1a780d50dbe03a435c88930a960d8407880f9873e1aa2078c6b910261b1a074c19b01a9039e1dc853681ab1b94208821b114d033e1c986de815703c436340a9857a000202fc6db00be1b3a04bc1ab1211018e05984fd0b61017e102802680130d7400440598792059c0cf884e80130e6c1c986f30012016412286ce80b30e6c03186b080130e4c031825300b2002414884ac80130e6c1c9835d0de6025c031805901520f641a38009063e0b84055823702d60524174809b0142047c089895700be))) (q (q (ReplayFast.packedGroup 6 0x27a016c45701ee007c07f802d081a10040c780b5044e08ac00382ff007a04ea016c1d70199003605180668017009c055844f008203140eb83c500de002c0a9816f00b9002e03780a303c2031407f800b03ee003401380ab0082113c02f81d708ae03140578091008a04340de8037005a0292005c05b00ea002a02dc0c503c2028c07f80270156025c020805f00de074c02d8051053d02be0c780b880bf007c40581190099016e055818d0219002e01380ab003e0d3402080a301fe01bc0eb8a8f015e016c02f801b00b6002c047405d90160172066c103151d013602686b880df02ac02080c50156215c037816f004e113c02ec1e11506021a000c05d0001032e115816080df009c227806f000e02ac00f8041069a08ac08b404d8d26087c02640b5869a0edc22781ee80df0e6405480ab10ae007c09383c50706009c1db806f0509028e0eb801b08a2002400f845701ca009c05a834d0146045a062c4c902da065a033c0270156215c033808880cb0224043807d019e0214214832700c9019e00d805b00cd017e00d802700be01f429a836b08520a04188859b1546141c1d940c18156010200fc01f0dd9018e00f8062817b007c062405d803e017205ac01f033d017e00f805e80df007c03740b1803e1b92054c01f0de5029e00f81e88147007c18a40a1803e1c2a02dc01f00b5026e00f8172812f007c4024095803e2692049c01f0591023e00f87a4811b007c39c4089803e1b3a043c01f0d3d021600f868e8103007c33f407f803e1b0203ec01f0df501ee00f861e80ef007c2d64073803e174a026c01f0b65010600f8764805f10e40fb81cf031211542c280ab00ee010405e401f86ba013400f8573005e05342088100805f007c554802e8043095c12282eb04a60082036c2e7000d01ae151800680c7073c0cc81a70de60c841e3829c80c30afc17740598452001a029c30500a5015e115800680a703d42198150809705a412e82631401011e00e827f000d0046008800f002600c40c882b50065001602980048007000c04b4045800603ea021c00304450106001818a807b000c03e4035800606aa019c003081d00c6008801306b100be00d841103fd006e018801b005e00d200dc03d006a19d403680330d0e033c01a801b0dba11341048595014e1b12019c03500361b7401982830d6e01041cb86d6808311340ee403d8b9200d400d86dd007a0164013403d8dae0e5c01ac0350dba013436d4035806a202436d4035806a00cc23780050fc900d649886da806700cc00486d5006600c401a80b108261b6c0368305003619d41cb86dd0dae11340f3842b03ba04a418d86b6806b02c4019803507360ef436a4035877a00d201cc22d000d00d600487e6806700cc1cd86d5003600d433a86dd0062033c2d380cb0d8900d6019839b0daa006c36e80cf03360e5c1cf86b70dae1b140f98006806300c434a403381621b6a018c031008a1b6a018c025060a0e7c003804701f21b1435b839b072e1b5436b801b045a07ac36e402f87361b52014c413077a0204541811706ca126c1f681a2801708bc18b4003805e002c0188003013a026404683f307f205b40d980348007000c005827d007200cc014841908ce105c23188d50cce07a201cc0030262093a001c00b0052119c231803902b2000a01cc12d0015000e005873b001600c404e80a3000e00cc2328467082e106c0708039000600f4457884b11aa033418c828a807b00cc20c841703d1000e014886110ce05040014039882e187a019c03300f600d4018800b01320fcc1fc816d02d606ca01ac00b00620264051802908ce105c042814e806700c40058465083600cc00380a3013a21cc1a48062806700e4018803510e600cc190841b009a0f1c232845b0692081a01cc27d001500d604e800a806700cc01880350146002a01ac33b019d00ce018800b08ca028c1a14031806200cc005827b123a09f44918275123e1194233841b08c622d419e86b90572060c049806b110500ce019800706aa096448e40318016089413e803100670cfc48f40318016089413e80070832106c12c807312390066131800680171194005801901de0cb2017c02908c60f6a00cc019005e20d4003835504b220ca00cc019005f00a423180f08033001c13280070832106c11c80188017002c018802f04ae00cc01a888f111a09dc443806109520b1c2308878806b00cc0178257006a09dc04d891d124a22d41f78060806b00cc01782570062248c4a58295012a0cec43982a51576191a019c00b006220741ab883a805f00c4014846307b6119420b841b067e00bc1a2883a805f001c232841708360d141874019926e097c419400b806200a423183db078e00bc07f800b0032105c20c87cf0fae052c0df401988321b2420d8019083e137c09c87a280330ef420d804d007a1e9a005c02908c60f6c20c802f003204f4084813702d600c41e38417083600cc41e8913127e23cc08f800b006a0dcc01c82350bd900d620c841b009a108c21f85730a8a116c2f780db0c0900ce16c8029121620d44758295028500be018802908c60f6c0178033010e105c20d80350072010409585ec808300a423183db078e021c01a803908360134044843f0af20c2c02085eb0bde0d2c2d482d906f101060268087006a022410e80398832173201ac02908c6) (ReplayFast.packedGroup 5 0x6040c480810856079c1e5801b000201f40eb8457125e0aac06780e500fd00060fd80230006000400a8017001a0e6c1cf82830472003c028801c8047000400681fb00060a0c00b839b0866003c22a80790046004c041803101b20ad429681c90065008e00081fb0006005c1cd800d05060e7c11c800f003b001c02482530039005e00b81fb0005008600f834b014e043a00bc001001a0764141801700420f14055800b003e02540d3802700820f1c1ec80231016090a010c001001a00fa00ac001001a00fc0014001804200540fd80030002003c1d0802b002e07e2010c02d002a001c01281fb001e00341cd8325019e19e4374811300421b22016c015000e08ac0a3401583f6000400a800f073a0e7c04d81090152007c05381bd0696233c0874025805a001c1cf8072802b07ec001817d0b0d00460138011003d00060078015080210e42198003001602a406281a502c6000200ac01503f2000a00ac0ab004a007c013800f015200bc1138014805f0edc227823c802b003400d80270156009400f83b710ae003c2278105006a0e8400a804705c60bfc05080630aae07840264015805e009400780a90156007c013800d08aa0f141d0886900ee03fc00d80bd04aa010c1388013044205943358055078e11ac00a80b7038204bc0474035805e02ac01280bf001e00d413a83a0806b1234055801f006a001c13e807704c2026404e8071018e0bf406481ed045e024a01ac0ab001e0aea012c0ab001e0e7c0038253033606e454582390079005634482cd011900460538868800700dc2198455001e0e6c0018011073e001c1298049003a115401a4003806e04d401b8045004a0e7c1cd800305660ac404880c300762b1403080148077003c1cf8253073624e40038047091a027409682f302ee012c234846b10ba167a001c037008a003c1cf8253000604ec04e8046800700dc2198025073e0e6c22a8ac5036a02440018014804b00dc0128301007500d601a823e807700dc01d804f07360094223873b04720982027c037073600ec11c8007001e00942238122808b0c0401b403d80d2052201dc39f006d00760a4801c806f02ac01b4001837a000201bc00f0152007c42b83bd006e029c062807301020214043845301a100de00f83bd001e02a41a581d5010900b6006803a801f0e5c00680b1073201aa006c01b00a6009c0068017001e06741908009003e013c03f400f80a6006c013800d002e0a0405080630012007c1e383d5090202b4054855b075203ac17c8006801b014c0138009003e07440658006801703141e281d700de002c01380ab001a07dc07b802d02ae0154246849d001e)) (q (ReplayFast.packedGroup 4 0x1112001c003000a001c015801c800f0094002c009000a001c0078019002a28fa003c0ab003e08e2002c0110012001456280491486004c003825080170ca400d4005800a00342418027148d00160058019000a25a2005ca43001625ba006c00f001a25ba001c1b90005005e00b8692806b005c34d4033802e1702018c0170d3100be00b86a0805b005c336402b860e000a012c3050005007e00481a90039005e001839f000602ec00e401580060e5c1294011872e000a004c39f0007000c004801d073a000e00a801b0112000c01280410022007c20981af0109000e001807b003e104c02080150022113400b4021877a00aa008c08700420314008402187260082015c0570479008605580c5000202a404d8097018a008200bc0770486037400b4027800a25aa012c025003e000c09982e306650096001803e80470164273401d80d6033a00bc0fd00e50056000807c800f0964003400f84ba001a006c25f000d002e1328006800b09a400340038002000c042801b018201f4062800510ae021c0f28859011100160018009000a202c06080c500c9001600480c5019e021403e8087000a01dc07181070111000e013844f0156007c42b83b7069a090c1888003024e039c00d40038002031442b844f003e0edc10b834d010e01f400581d701e6) (ReplayFast.packedGroup 3 0x1f000202ac00480030b8a17342ea844d0b8e01b410540038012007c00180ab00021aec377844d0d9207f40034003803e000400180090d8600e40a340038006007c1ad8005001611340048011001a079c427842b0b2e0eb405986bd007200a2006c67b089a0082005c001005e02ac00580110069002e00f80310066005c0748003005a02cc2a8854501b5001e154806d0045001600880e90dd203a42e78007077a104c21580e9089a002c0f3858306fe11c453884ed05422b4c29f8ab907a20014434811b153206840c3808a801703a401a400781d2004433d40058016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17303 : (runProg 6 (evenMask 217) (s17303,get4 s17303 0) p17303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h87 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s17303 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5864 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1614,Z7539,Z1614,Z1614⟩,(R u121 Z2957 121),(R (R Z5170 u84 84) u109 109)⟩,⟨⟨Z473,Z6192,Z473,Z473⟩,(R u38 Z1879 38),Z3257,(R (R Z5326 u26 26) u90 90)⟩,⟨⟨Z877,(R Z6472 u101 101),Z877,Z877⟩,(R u76 Z2284 76),Z3615,(R Z5427 u117 117)⟩,⟨⟨Z1235,Z6885,Z1235,Z1235⟩,(R u116 Z2642 116),Z3868,(R Z5679 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5972 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z1700 65),Z7601,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3020 57),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u76 Z588 76),Z6260,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u7 Z1997 7),Z3352,(R (R Z5351 u26 26) u90 90)⟩,⟨⟨Z982,(R (R Z6548 u28 28) u101 101),Z982,Z982⟩,Z2401,Z3708,(R Z5512 u107 107)⟩,⟨⟨(R Z1362 u28 28),Z6924,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4921 u26 26) u90 90),(R Z5754 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z6028,(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R Z1764 u102 102),(R (R Z7742 u28 28) u101 101),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z5257⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z6340 u80 80),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z2177,Z3427,(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z1088,Z6644,Z1088,Z1088⟩,(R (R Z2501 u104 104) u128 128),Z3763,(R (R Z5562 u109 109) u117 117)⟩,⟨⟨Z1461,(R Z7074 u80 80),Z1461,Z1461⟩,(R u62 (R u38 Z2792 38) 62),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R Z5794 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6114,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1827,Z7814,Z1827,Z1827⟩,(R u126 Z3199 126),Z5302⟩,⟨⟨(R Z704 u80 80),(R Z6409 u28 28),(R Z704 u80 80),(R Z704 u80 80)⟩,Z2214,Z3522,(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z6811,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R Z2583 u52 52),Z3824,(R (R Z5621 u107 107) u117 117)⟩,⟨⟨Z1553,(R Z7419 u80 80),Z1553,Z1553⟩,(R u57 Z2939 57),(R Z5132 u84 84),(R Z5822 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5890,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1637,Z7549,Z1637,Z1637⟩,(R u121 Z2961 121),(R (R Z5189 u84 84) u117 117)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z6208,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,(R u40 (R u38 Z1928 38) 40),(R Z3261 u128 128),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6500,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2289 u107 107),Z3642,Z5448⟩,⟨⟨(R u121 Z1274 121),Z6889,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u116 Z2646 116),Z3876,(R Z5685 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5986,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u38 Z1723 38),Z7615,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u57 Z3030 57),(R Z5227 u109 109)⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6280,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R u57 Z2086 57),Z3359,(R (R Z5356 u26 26) u90 90)⟩,⟨⟨Z1032,(R Z6568 u28 28),Z1032,Z1032⟩,Z2413,Z3716,Z5522⟩,⟨⟨Z1373,(R Z6939 u80 80),Z1373,Z1373⟩,Z2732,(R (R Z4946 u26 26) u90 90),(R Z5761 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z6044 u80 80),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1788 u3 3),(R Z7751 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z3120 u128 128),(R (R Z5277 u107 107) u109 109)⟩,⟨⟨Z654,Z6358,Z654,Z654⟩,Z2187,Z3446,(R (R (R Z5384 u26 26) u90 90) u107 107)⟩,⟨⟨Z1103,(R Z6672 u101 101),Z1103,Z1103⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3780,(R Z5568 u117 117)⟩,⟨⟨Z1485,(R Z7097 u28 28),Z1485,Z1485⟩,Z2836,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z5801 u107 107)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z6128,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u40 Z1836 40),(R u126 Z3207 126),(R Z5309 u117 117)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z6416,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,Z2245,Z3548,(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z6840 u28 28),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R u116 Z2602 116),Z3837,(R Z5649 u117 117)⟩,⟨⟨Z1566,(R Z7483 u80 80),Z1566,Z1566⟩,(R u57 Z2943 57),(R Z5150 u84 84),(R Z5830 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5922,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1658 u80 80) u128 128),Z7574,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z6224,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,(R u40 (R u7 Z1981 7) 40),Z3322,(R (R Z5340 u26 26) u90 90)⟩,⟨⟨Z917,Z6520,Z917,Z917⟩,Z2313,Z3651,(R Z5486 u109 109)⟩,⟨⟨(R Z1282 u90 90),Z6893,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2665,Z3880,Z5693⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5996,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1741,(R (R Z7691 u28 28) u101 101),Z1741,Z1741⟩,(R u57 Z3034 57),Z5235⟩,⟨⟨Z609,(R Z6300 u80 80),Z609,Z609⟩,(R u121 Z2117 121),Z3384,(R (R Z5361 u26 26) u90 90)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z6588,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,(R (R (R Z2451 u79 79) u103 103) u109 109),Z3735,Z5527⟩,⟨⟨Z1390,(R Z6993 u28 28),Z1390,Z1390⟩,Z2741,(R Z4971 u109 109),Z5772⟩⟩,⟨⟨⟨Z290,Z6068,Z290,Z290⟩,⟨(R (R Z1815 u67 67) u107 107),Z7778,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u62 (R u57 Z3130 57) 62),(R Z5286 u109 109)⟩,⟨⟨Z685,Z6368,Z685,Z685⟩,Z2196,Z3498,(R (R (R Z5389 u26 26) u90 90) u107 107)⟩,⟨⟨Z1121,Z6713,Z1121,Z1121⟩,(R u57 Z2522 57),Z3786,Z5588⟩,⟨⟨Z1497,(R Z7266 u101 101),Z1497,Z1497⟩,(R (R Z2848 u23 23) u56 56),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z5806 u107 107)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z6148 u101 101),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u116 Z1852 116),Z3229,(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),Z6434,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2253,Z3579,(R (R (R Z5408 u26 26) u90 90) u117 117)⟩,⟨⟨Z1193,Z6852,Z1193,Z1193⟩,Z2626,Z3858,Z5666⟩,⟨⟨Z1583,Z7508,Z1583,Z1583⟩,(R u57 Z2948 57),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z5839 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5950,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z1672 1),(R (R Z7591 u28 28) u101 101),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R u76 Z580 76),Z6244,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u7 Z1990 7),Z3333,(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6534 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2320 u46 46),Z3689,(R Z5495 u117 117)⟩,⟨⟨Z1355,Z6898,Z1355,Z1355⟩,(R u120 (R u116 Z2698 116) 120),Z3884,Z5700⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6008 u101 101),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1759 u102 102),(R Z7712 u101 101),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z3057 121),(R Z5250 u109 109)⟩,⟨⟨Z631,(R (R Z6328 u80 80) u101 101),Z631,Z631⟩,Z2151,Z3390,(R (R Z5375 u26 26) u90 90)⟩,⟨⟨Z1077,Z6628,Z1077,Z1077⟩,Z2461,Z3754,(R Z5557 u107 107)⟩,⟨⟨(R u76 Z1430 76),Z7031,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u62 (R u38 Z2780 38) 62),(R (R Z5069 u84 84) u117 117),(R Z5784 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6100,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u40 Z1819 40),Z7799,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u62 Z3181 62),Z5292⟩,⟨⟨(R Z699 u80 80),Z6400,(R Z699 u80 80),(R Z699 u80 80)⟩,Z2207,Z3512,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117)⟩,⟨⟨Z1128,(R Z6789 u80 80),Z1128,Z1128⟩,(R Z2556 u117 117),Z3803,(R Z5609 u109 109)⟩,⟨⟨(R u126 Z1536 126),Z7316,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z5111 u84 84) u117 117),(R Z5816 u107 107)⟩⟩,⟨⟨⟨Z436,(R Z6174 u80 80),Z436,Z436⟩,Z1859,(R Z3234 u64 64),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6452,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2266 u12 12),Z3610,(R (R (R Z5414 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R (R Z1207 u8 8) u23 23) u56 56),(R Z6863 u101 101),(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z1207 u8 8) u23 23) u56 56)⟩,(R Z2634 u52 52),Z3862,Z5671⟩,⟨⟨(R u87 Z1594 87),(R Z7524 u28 28),(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u121 Z2953 121),(R (R Z5163 u84 84) u107 107),Z5852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7542,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2958 121),(R Z5176 u84 84)⟩,⟨⟨(R u76 Z477 76),(R Z6194 u28 28),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1885,(R Z3258 u128 128),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨Z897,Z6480,Z897,Z897⟩,(R u76 Z2286 76),Z3616,Z5430⟩,⟨⟨(R u57 Z1248 57),(R Z6886 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u116 Z2643 116),Z3873,(R Z5680 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5974,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z1701 65),Z7605,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3021 57),Z5212⟩,⟨⟨(R u76 Z592 76),Z6264,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u40 (R u38 Z2041 38) 40),Z3353,(R (R Z5353 u26 26) u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6554 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2402,Z3710,(R Z5513 u109 109)⟩,⟨⟨(R Z1363 u28 28),Z6925,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2723,(R (R Z4940 u26 26) u90 90),(R (R Z5757 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z6030,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1765,(R Z7744 u28 28),Z1765,Z1765⟩,(R (R Z3094 u28 28) u64 64),(R Z5268 u107 107)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z6348 u80 80),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,Z2183,Z3428,(R (R Z5381 u26 26) u90 90)⟩,⟨⟨Z1089,Z6652,Z1089,Z1089⟩,(R (R Z2503 u80 80) u128 128),Z3775,(R Z5564 u109 109)⟩,⟨⟨Z1464,(R Z7075 u80 80),Z1464,Z1464⟩,(R u126 (R u120 Z2809 120) 126),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z5796 u107 107)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6120,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u40 Z1829 40),(R Z7820 u101 101),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u126 Z3204 126),Z5305⟩,⟨⟨Z774,(R Z6410 u28 28),Z774,Z774⟩,Z2242,Z3531,(R (R (R Z5399 u26 26) u90 90) u117 117)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z6825,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,Z2585,Z3830,(R Z5625 u109 109)⟩,⟨⟨Z1554,(R Z7430 u80 80),Z1554,Z1554⟩,(R u57 Z2940 57),(R Z5136 u84 84),(R Z5823 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5898,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1654 u128 128),Z7551,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2962 121),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z6212 u101 101),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,(R u38 Z1931 38),Z3263,(R (R Z5334 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z6506,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2306,Z3645,Z5452⟩,⟨⟨(R u121 Z1277 121),Z6890,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2647 116),Z3877,(R Z5686 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5988,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u38 Z1724 38),Z7617,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u57 Z3031 57),Z5228⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6284,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,(R u57 Z2089 57),Z3372,(R (R Z5357 u26 26) u90 90)⟩,⟨⟨Z1041,Z6572,Z1041,Z1041⟩,(R Z2425 u15 15),Z3722,(R Z5523 u107 107)⟩,⟨⟨Z1374,(R Z6942 u80 80),Z1374,Z1374⟩,Z2735,(R (R (R Z4948 u26 26) u90 90) u117 117),(R (R Z5764 u109 109) u117 117)⟩⟩,⟨⟨⟨Z247,Z6046,Z247,Z247⟩,⟨(R Z1790 u3 3),(R (R Z7755 u28 28) u101 101),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z3124,(R Z5279 u107 107)⟩,⟨⟨Z657,Z6360,Z657,Z657⟩,Z2188,Z3469,(R (R (R Z5385 u26 26) u90 90) u107 107)⟩,⟨⟨Z1105,Z6690,Z1105,Z1105⟩,(R u57 Z2509 57),Z3782,Z5570⟩,⟨⟨Z1487,Z7114,Z1487,Z1487⟩,Z2837,(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z5802 u107 107)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6130 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1846,(R u126 Z3209 126),Z5312⟩,⟨⟨Z811,Z6422,Z811,Z811⟩,Z2247,Z3550,(R (R (R Z5404 u26 26) u90 90) u117 117)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z6841 u28 28),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,Z2611,Z3839,(R Z5663 u107 107)⟩,⟨⟨(R (R Z1574 u15 15) u23 23),(R Z7491 u28 28),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,(R u57 Z2945 57),(R Z5152 u84 84),(R Z5831 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5930 u101 101),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1659,Z7581,Z1659,Z1659⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z5199 u26 26) u90 90) u107 107)⟩,⟨⟨(R u76 Z574 76),Z6232,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u40 (R u7 Z1984 7) 40),Z3324,(R (R Z5342 u26 26) u90 90)⟩,⟨⟨Z926,Z6522,Z926,Z926⟩,(R Z2316 u46 46),Z3663,(R Z5487 u109 109)⟩,⟨⟨Z1341,Z6894,Z1341,Z1341⟩,(R u120 (R u116 Z2693 116) 120),Z3881,(R Z5694 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5998,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1746,(R Z7693 u28 28),Z1746,Z1746⟩,(R u121 Z3045 121),Z5240⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z6304 u80 80),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,(R u121 Z2119 121),Z3385,(R (R Z5362 u26 26) u90 90)⟩,⟨⟨Z1054,Z6592,Z1054,Z1054⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109),Z3737,(R Z5528 u117 117)⟩,⟨⟨Z1393,(R Z6994 u28 28),Z1393,Z1393⟩,Z2744,Z5019,Z5773⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6070,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z7791,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u62 (R u57 Z3131 57) 62),(R Z5287 u109 109)⟩,⟨⟨Z687,Z6370,Z687,Z687⟩,Z2198,Z3501,(R (R (R Z5390 u26 26) u90 90) u109 109)⟩,⟨⟨Z1124,Z6724,Z1124,Z1124⟩,(R u121 Z2535 121),Z3787,Z5591⟩,⟨⟨Z1498,(R Z7299 u80 80),Z1498,Z1498⟩,(R (R Z2849 u23 23) u56 56),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z5809 u107 107)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z6154,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1853,Z3231,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩,⟨⟨(R u1 Z828 1),Z6438,(R u1 Z828 1),(R u1 Z828 1)⟩,Z2254,Z3589,(R (R Z5410 u26 26) u90 90)⟩,⟨⟨(R (R Z1203 u8 8) u23 23),Z6856,(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,Z2629,Z3859,Z5667⟩,⟨⟨Z1586,(R Z7512 u28 28),Z1586,Z1586⟩,(R u121 Z2949 121),(R (R Z5158 u84 84) u107 107),Z5841⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5954,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z1689 65),(R Z7593 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R u76 Z582 76),Z6248,(R u76 Z582 76),(R u76 Z582 76)⟩,(R u7 Z1992 7),Z3339,(R (R Z5347 u26 26) u90 90)⟩,⟨⟨Z971,(R Z6536 u28 28),Z971,Z971⟩,(R u126 Z2386 126),Z3691,Z5502⟩,⟨⟨Z1358,Z6900,Z1358,Z1358⟩,(R u120 (R u116 Z2703 116) 120),Z3885,(R Z5703 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1760 u102 102),(R Z7719 u101 101),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z3059 121),Z5252⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z6334 u80 80),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R Z2157 u46 46),Z3412,(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z1079,(R Z6632 u101 101),Z1079,Z1079⟩,(R u40 Z2463 40),Z3756,(R Z5559 u109 109)⟩,⟨⟨(R u76 Z1439 76),Z7060,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u62 Z2781 62),(R Z5071 u84 84),Z5788⟩⟩,⟨⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z6104,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨Z1822,Z7800,Z1822,Z1822⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z5294 u117 117)⟩,⟨⟨(R Z700 u80 80),Z6404,(R Z700 u80 80),(R Z700 u80 80)⟩,Z2209,Z3515,(R (R (R Z5395 u26 26) u90 90) u109 109)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6799,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,Z2560,Z3805,Z5610⟩,⟨⟨(R u126 Z1541 126),(R Z7322 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z5114 u84 84),(R Z5818 u109 109)⟩⟩,⟨⟨⟨Z440,(R Z6176 u80 80),Z440,Z440⟩,(R u116 Z1860 116),(R Z3235 u64 64),(R (R Z5322 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),Z6460,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2279,Z3611,(R (R Z5417 u26 26) u90 90)⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),Z6865,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,(R Z2635 u52 52),Z3863,(R (R Z5672 u107 107) u109 109)⟩,⟨⟨(R u87 Z1597 87),(R (R Z7525 u28 28) u101 101),(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u121 Z2954 121),(R (R Z5164 u84 84) u107 107),(R Z5858 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5871 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7546 u101 101),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2959 121),(R Z5182 u84 84)⟩,⟨⟨(R u76 Z479 76),Z6200,(R u76 Z479 76),(R u76 Z479 76)⟩,(R Z1897 u5 5),(R Z3259 u128 128),(R (R (R Z5331 u26 26) u90 90) u107 107)⟩,⟨⟨Z909,Z6484,Z909,Z909⟩,(R u76 Z2287 76),Z3619,(R Z5435 u109 109)⟩,⟨⟨(R u57 Z1250 57),Z6887,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u116 Z2644 116),Z3874,(R Z5681 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5978,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1706 u101 101),(R Z7612 u101 101),(R Z1706 u101 101),(R Z1706 u101 101)⟩,(R u57 Z3022 57),Z5221⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6268,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R (R u40 (R Z2055 u8 8) 40) u56 56),Z3355,(R (R (R Z5354 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z6558 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2404,Z3712,Z5516⟩,⟨⟨(R Z1366 u28 28),Z6928,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2729,(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z5759 u107 107)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z6032,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1773,(R (R Z7748 u28 28) u101 101),Z1773,Z1773⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z5269 u109 109)⟩,⟨⟨Z652,Z6350,Z652,Z652⟩,Z2185,Z3430,(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109)⟩,⟨⟨Z1095,(R Z6660 u101 101),Z1095,Z1095⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3776,(R Z5565 u109 109)⟩,⟨⟨(R Z1469 u30 30),(R Z7078 u80 80),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R Z5798 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z404 1),Z6124,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u40 Z1831 40),Z7829,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u126 Z3205 126),Z5306⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z6411 u28 28),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,Z2243,Z3545,(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6831,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R Z2586 u52 52),Z3833,(R Z5631 u109 109)⟩,⟨⟨Z1557,(R Z7464 u80 80),Z1557,Z1557⟩,(R u57 Z2941 57),(R (R Z5148 u84 84) u107 107),(R (R Z5824 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5910,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7553 u101 101),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z2963 121),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z6218,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,(R u40 (R u38 Z1937 38) 40),Z3318,(R (R (R Z5336 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6508,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2308,Z3647,Z5468⟩,⟨⟨(R u121 Z1279 121),(R Z6891 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u116 Z2648 116),Z3878,Z5691⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5990 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1726,(R Z7645 u28 28),Z1726,Z1726⟩,(R u57 Z3032 57),Z5230⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6292,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,(R u57 Z2095 57),Z3375,(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z6576,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,(R (R (R (R Z2449 u79 79) u103 103) u107 107) u109 109),Z3732,(R Z5524 u109 109)⟩,⟨⟨Z1375,(R Z6961 u28 28),Z1375,Z1375⟩,Z2738,(R (R Z4950 u26 26) u90 90),(R Z5766 u109 109)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6052,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z7758 u28 28) u101 101),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u62 (R u57 Z3125 57) 62),(R Z5283 u107 107)⟩,⟨⟨Z663,(R Z6362 u28 28),Z663,Z663⟩,Z2193,Z3471,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117)⟩,⟨⟨Z1108,Z6700,Z1108,Z1108⟩,(R u57 Z2512 57),Z3783,Z5571⟩,⟨⟨Z1495,(R Z7146 u101 101),Z1495,Z1495⟩,Z2839,(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z5803 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6132 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u116 Z1847 116),(R (R u126 Z3210 126) u128 128),(R (R Z5314 u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),Z6424,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2248,Z3572,(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R (R Z6842 u28 28) u101 101),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,Z2613,Z3840,(R Z5664 u109 109)⟩,⟨⟨(R (R Z1579 u15 15) u23 23),Z7494,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,(R u57 Z2946 57),(R Z5155 u84 84),(R (R Z5833 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5939,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z1663 1),(R Z7589 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z5200 u26 26) u90 90) u109 109)⟩,⟨⟨(R u76 Z575 76),(R Z6236 u80 80),(R u76 Z575 76),(R u76 Z575 76)⟩,(R u40 (R u7 Z1986 7) 40),Z3326,(R (R (R Z5344 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z6524,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,(R Z2318 u46 46),Z3675,Z5492⟩,⟨⟨Z1352,(R Z6895 u101 101),Z1352,Z1352⟩,(R u116 Z2695 116),Z3882,Z5696⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6002,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1752,Z7705,Z1752,Z1752⟩,(R u121 Z3048 121),Z5242⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z6310 u28 28) u80 80),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,(R (R Z2131 u107 107) u109 109),Z3386,(R (R (R Z5373 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6600,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2454,Z3738,Z5530⟩,⟨⟨(R u76 Z1426 76),(R (R Z6995 u28 28) u101 101),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2772,(R Z5059 u84 84),Z5777⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6086,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z7793,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z5288 u109 109) u117 117)⟩,⟨⟨Z695,Z6386,Z695,Z695⟩,Z2204,Z3503,(R (R (R Z5391 u26 26) u90 90) u109 109)⟩,⟨⟨Z1126,Z6741,Z1126,Z1126⟩,(R u121 Z2541 121),Z3789,Z5592⟩,⟨⟨(R u126 Z1530 126),(R Z7300 u80 80),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u120 Z2856 120),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z5810 u107 107)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z6168,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u116 Z1854 116),(R Z3232 u64 64),(R (R (R Z5319 u26 26) u90 90) u109 109)⟩,⟨⟨(R u1 Z830 1),Z6440,(R u1 Z830 1),(R u1 Z830 1)⟩,Z2256,Z3591,(R (R Z5411 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1205 u8 8) u23 23) u56 56),Z6859,(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,Z2631,Z3860,(R Z5668 u117 117)⟩,⟨⟨(R u87 Z1588 87),Z7515,(R u87 Z1588 87),(R u87 Z1588 87)⟩,(R u121 Z2950 121),(R (R Z5159 u84 84) u107 107),Z5845⟩⟩⟩,⟨⟨⟨⟨Z35,Z5962,Z35,Z35⟩,⟨(R u65 Z1694 65),(R Z7594 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3018,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩,⟨⟨(R u76 Z586 76),Z6252,(R u76 Z586 76),(R u76 Z586 76)⟩,(R u7 Z1993 7),Z3341,(R (R (R Z5348 u26 26) u90 90) u117 117)⟩,⟨⟨Z973,(R Z6538 u28 28),Z973,Z973⟩,(R u126 Z2390 126),Z3696,(R Z5505 u117 117)⟩,⟨⟨Z1359,Z6909,Z1359,Z1359⟩,(R u120 (R u116 Z2704 116) 120),Z3886,Z5707⟩⟩,⟨⟨⟨Z87,Z6018,Z87,Z87⟩,⟨(R Z1761 u102 102),Z7727,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z3071,(R Z5254 u117 117)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z6336 u80 80),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,(R Z2159 u46 46),Z3422,(R (R Z5377 u26 26) u90 90)⟩,⟨⟨Z1080,Z6638,Z1080,Z1080⟩,(R u40 Z2472 40),Z3760,(R Z5560 u109 109)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),Z7061,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u62 (R u38 Z2789 38) 62),(R Z5072 u84 84),(R (R Z5790 u107 107) u109 109)⟩⟩,⟨⟨⟨Z387,Z6108,Z387,Z387⟩,⟨(R u40 Z1823 40),Z7802,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u126 Z3197 126),(R Z5299 u117 117)⟩,⟨⟨(R Z701 u80 80),Z6406,(R Z701 u80 80),(R Z701 u80 80)⟩,Z2210,Z3519,(R (R (R Z5396 u26 26) u90 90) u109 109)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z6808 u28 28),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R Z2581 u52 52),Z3806,Z5615⟩,⟨⟨(R u126 Z1542 126),Z7339,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2933 57),(R (R Z5119 u84 84) u109 109),(R (R Z5819 u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R Z461 u12 12) u26 26),Z6184,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R u116 Z1864 116),Z3254,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩,⟨⟨(R u65 Z847 65),Z6464,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u76 Z2281 76),Z3613,Z5419⟩,⟨⟨(R u120 (R u87 Z1217 87) 120),Z6866,(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,(R Z2637 u52 52),Z3864,(R Z5673 u107 107)⟩,⟨⟨(R Z1602 u79 79),(R Z7527 u28 28),(R Z1602 u79 79),(R Z1602 u79 79)⟩,(R u121 Z2955 121),(R (R Z5165 u84 84) u109 109),(R Z5859 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7548,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2960 121),(R (R Z5188 u84 84) u117 117)⟩,⟨⟨Z493,Z6202,Z493,Z493⟩,(R u40 (R u38 Z1925 38) 40),(R Z3260 u128 128),(R (R (R Z5332 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6492,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u76 Z2288 76),Z3620,(R Z5439 u117 117)⟩,⟨⟨(R u57 Z1251 57),Z6888,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u116 Z2645 116),Z3875,(R (R Z5683 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5984,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1712,Z7614,Z1712,Z1712⟩,(R u57 Z3029 57),Z5223⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z6272 u101 101),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z2083,Z3357,(R (R (R Z5355 u26 26) u90 90) u109 109)⟩,⟨⟨Z1023,(R Z6560 u28 28),Z1023,Z1023⟩,Z2407,Z3713,Z5520⟩,⟨⟨Z1372,(R Z6938 u80 80),Z1372,Z1372⟩,Z2731,(R (R (R Z4944 u26 26) u90 90) u109 109),(R Z5760 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),Z6040,(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R Z1787 u3 3),(R Z7750 u28 28),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u116 Z3117 116),(R Z5273 u117 117)⟩,⟨⟨Z653,Z6352,Z653,Z653⟩,Z2186,Z3443,(R (R (R Z5383 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R Z6664 u101 101),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3778,Z5567⟩,⟨⟨(R Z1470 u30 30),Z7091,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2825,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z5800 u107 107)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z6126,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1833,(R Z7837 u101 101),Z1833,Z1833⟩,(R u126 Z3206 126),(R Z5308 u117 117)⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z6412 u28 28),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,Z2244,Z3547,(R (R Z5402 u26 26) u90 90)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6832,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R u116 Z2590 116),Z3835,Z5636⟩,⟨⟨Z1560,(R (R Z7468 u80 80) u101 101),Z1560,Z1560⟩,(R u57 Z2942 57),(R (R Z5149 u84 84) u109 109),(R Z5826 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5918,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z7563,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u121 Z2964 121),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R u76 Z522 76),Z6222,(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R u38 Z1949 38) u46 46),Z3319,(R (R Z5338 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6512 u101 101),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2310,Z3649,(R Z5479 u107 107)⟩,⟨⟨(R u121 Z1280 121),Z6892,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u116 Z2649 116),Z3879,Z5692⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5992 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u38 Z1729 38),(R Z7690 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u57 Z3033 57),(R Z5231 u117 117)⟩,⟨⟨Z599,(R Z6294 u80 80),Z599,Z599⟩,(R u57 Z2099 57),Z3382,(R (R (R Z5359 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z6580 u101 101),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,(R (R (R Z2450 u79 79) u107 107) u109 109),Z3733,Z5526⟩,⟨⟨Z1389,Z6988,Z1389,Z1389⟩,Z2740,(R (R Z4951 u26 26) u90 90),Z5768⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z6056,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z7776 u101 101),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u62 (R u57 Z3129 57) 62),(R Z5284 u107 107)⟩,⟨⟨Z683,(R Z6363 u28 28),Z683,Z683⟩,Z2194,Z3472,(R (R (R Z5388 u26 26) u90 90) u107 107)⟩,⟨⟨Z1114,Z6708,Z1114,Z1114⟩,(R u57 Z2518 57),Z3784,(R Z5583 u117 117)⟩,⟨⟨Z1496,(R Z7217 u28 28),Z1496,Z1496⟩,Z2842,(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z5805 u107 107)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z6136,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1848,Z3211,(R (R Z5315 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z6428 u101 101),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2250,Z3574,(R (R Z5407 u26 26) u90 90)⟩,⟨⟨Z1182,(R Z6844 u28 28),Z1182,Z1182⟩,Z2625,Z3854,Z5665⟩,⟨⟨Z1580,Z7497,Z1580,Z1580⟩,(R u57 Z2947 57),(R Z5156 u84 84),(R Z5837 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5942,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z1666 1),(R Z7590 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R u76 Z576 76),Z6240,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u40 (R u7 Z1987 7) 40),Z3328,(R (R Z5345 u26 26) u90 90)⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z6532,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,(R Z2319 u46 46),Z3677,Z5494⟩,⟨⟨Z1353,Z6897,Z1353,Z1353⟩,(R u120 (R u116 Z2697 116) 120),Z3883,(R Z5698 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6006 u101 101),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1758,Z7708,Z1758,Z1758⟩,(R u121 Z3055 121),(R Z5243 u117 117)⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z6316 u80 80),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,Z2136,Z3388,(R (R (R Z5374 u26 26) u90 90) u109 109)⟩,⟨⟨Z1076,Z6602,Z1076,Z1076⟩,(R u40 Z2459 40),Z3739,Z5549⟩,⟨⟨Z1427,(R Z6997 u28 28),Z1427,Z1427⟩,(R u62 Z2777 62),(R (R Z5065 u84 84) u109 109),Z5781⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6092,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1818,(R Z7797 u101 101),Z1818,Z1818⟩,(R u126 (R u121 Z3157 121) 126),(R Z5290 u109 109)⟩,⟨⟨Z696,Z6392,Z696,Z696⟩,Z2206,Z3505,(R (R (R Z5392 u26 26) u90 90) u109 109)⟩,⟨⟨Z1127,Z6757,Z1127,Z1127⟩,(R u121 Z2542 121),Z3801,Z5596⟩,⟨⟨(R u126 Z1535 126),(R Z7303 u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u120 (R u87 Z2860 87) 120),(R Z5103 u84 84),(R (R Z5812 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z6172,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u116 Z1858 116),(R Z3233 u64 64),(R (R Z5320 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),Z6448,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2259,Z3606,(R (R (R Z5413 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R (R Z1206 u8 8) u23 23) u56 56),Z6860,(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,Z2632,Z3861,Z5670⟩,⟨⟨Z1592,Z7518,Z1592,Z1592⟩,(R u121 Z2951 121),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z5848 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5968,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z1695 65),(R Z7596 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3019 57),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R u76 Z587 76),(R Z6256 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u7 Z1996 7),Z3351,(R (R Z5350 u26 26) u90 90)⟩,⟨⟨Z976,(R Z6542 u28 28),Z976,Z976⟩,(R u126 Z2393 126),Z3707,Z5509⟩,⟨⟨Z1361,(R Z6911 u101 101),Z1361,Z1361⟩,(R u120 (R u116 Z2709 116) 120),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z5753 u107 107) u109 109)⟩⟩,⟨⟨⟨Z141,Z6020,Z141,Z141⟩,⟨Z1762,(R Z7741 u28 28),Z1762,Z1762⟩,(R (R Z3092 u52 52) u64 64),Z5256⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z6338 u80 80),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,Z2171,Z3425,(R (R (R Z5378 u26 26) u90 90) u117 117)⟩,⟨⟨Z1082,Z6642,Z1082,Z1082⟩,(R (R Z2477 u46 46) u64 64),Z3762,(R Z5561 u109 109)⟩,⟨⟨Z1447,Z7064,Z1447,Z1447⟩,(R u62 Z2790 62),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R (R Z5792 u107 107) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6112 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u40 Z1825 40),Z7812,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u126 Z3198 126),Z5301⟩,⟨⟨(R Z702 u80 80),Z6408,(R Z702 u80 80),(R Z702 u80 80)⟩,Z2212,Z3521,(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6810,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R Z2582 u52 52),Z3823,(R (R Z5617 u107 107) u109 109)⟩,⟨⟨(R u126 Z1546 126),(R (R Z7413 u28 28) u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2938 57),(R Z5131 u84 84),(R Z5821 u109 109)⟩⟩,⟨⟨⟨(R u76 Z467 76),Z6188,(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1866 u104 104),Z3256,(R (R Z5325 u26 26) u90 90)⟩,⟨⟨Z864,Z6468,Z864,Z864⟩,(R u76 Z2283 76),Z3614,(R Z5423 u109 109)⟩,⟨⟨(R u120 Z1223 120),Z6884,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u116 Z2640 116),Z3866,(R (R Z5676 u107 107) u117 117)⟩,⟨⟨Z1606,Z7535,Z1606,Z1606⟩,(R u121 Z2956 121),(R (R (R Z5168 u84 84) u109 109) u117 117),Z5862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17303 ok17303)
