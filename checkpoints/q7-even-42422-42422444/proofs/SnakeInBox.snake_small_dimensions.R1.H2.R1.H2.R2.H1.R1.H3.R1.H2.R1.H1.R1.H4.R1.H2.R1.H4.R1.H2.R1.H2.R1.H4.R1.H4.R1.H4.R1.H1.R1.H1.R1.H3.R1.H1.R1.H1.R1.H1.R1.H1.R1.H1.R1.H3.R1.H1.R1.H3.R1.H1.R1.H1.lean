import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s17784 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 855785095276511268) (lf 155653) (lf 155653)) (lf 132504104607889) (lf 1108016365720846534) (lf 8855446060660679245876)) (node (lf 3288473613) (lf 869299194036617376) (lf 2007221) (lf 136354072559706)) (node (lf 87971467526284) (lf 5167939596) (lf 3309867) (lf 1130507970141470742)) (node (lf 11879637157) (lf 136354476007636) (lf 1966192) (lf 1130522265537675312))) (node (node (node (lf 2483101701) (lf 882809985133166634) (lf 2483101701) (lf 2483101701)) (lf 101716973625493) (lf 16175177957) (lf 8486421110491804434490)) (node (lf 3422773267) (lf 55531042086981) (lf 901214) (lf 1130485978969063432)) (node (lf 14966579351) (lf 1695947) (lf 3318163) (lf 138003608223770)) (node (lf 10994520702001000833058) (lf 123160269373598) (lf 116558702215196) (lf 1130525565414785092))) (node (node (node (lf 145136608681988) (lf 999910180299456586) (lf 145136608681988) (lf 145136608681988)) (lf 34088820293674) (lf 132507192058031) (lf 9150620990736868098106)) (node (lf 117108525670533) (lf 1468229558850871362) (lf 3227913) (lf 1130485979237498892)) (node (lf 1008911880453079196) (lf 1679505) (lf 1409068) (lf 137999715483684)) (node (lf 3288719399) (lf 811043) (lf 8265096202707324796972) (lf 666609712409772044))) (node (node (node (lf 918828892453732493) (lf 8191327257303536304202) (lf 918828892453732493) (lf 918828892453732493)) (lf 105565935583390) (lf 2056437) (lf 8855464088253328293964)) (node (lf 50031738724379) (lf 118760544960648) (lf 3277083) (lf 1130493676355878932)) (node (lf 12148056227) (lf 1744981) (lf 126456722931776) (lf 1130525563401519142)) (node (lf 62126769446957) (lf 1099008066820014244) (lf 7822257255745224917044) (lf 792710507210866700)))) (node (node (node (node (lf 548883) (lf 7969849213937586257956) (lf 548883) (lf 548883)) (lf 3959857203) (lf 1108016365720617126) (lf 9150620987438333214772)) (node (lf 9731940489) (lf 5033730115) (lf 8121024600) (lf 136354475212896)) (node (lf 4228128799) (lf 130305886871693) (lf 3260721) (lf 1130525562327777302)) (node (lf 11879637129) (lf 50033349713947) (lf 125359358771296) (lf 138001461477438))) (node (node (node (lf 4630814725) (lf 999917870841004074) (lf 4630814725) (lf 4630814725)) (lf 1098979476296204436) (lf 15906480301) (lf 9150539925943575281722)) (node (lf 14161191059) (lf 15369543875) (lf 3187075) (lf 1130494775062216712)) (node (lf 35736342749213) (lf 13893198023) (lf 3252619) (lf 1130494776672829472)) (node (lf 24741897609229) (lf 1843297) (lf 9150620974244193681436) (lf 138001997692998))) (node (node (node (lf 1187977) (lf 1071978769453793374) (lf 1187977) (lf 1187977)) (lf 16778748082) (lf 131957436039342) (lf 8412670166292385923136)) (node (lf 954848892909928580) (lf 15503777987) (lf 3260685) (lf 1130494775330652172)) (node (lf 2885984291) (lf 1843345) (lf 126455380754476) (lf 1130512369127571492)) (node (lf 4228243499) (lf 15504007363) (lf 119858310889516) (lf 666609713483513868))) (node (node (node (lf 647215) (lf 1071975465952804952) (lf 647215) (lf 647215)) (lf 1581121) (lf 2023635) (lf 9150666036628746534988)) (node (lf 10404368998033204142098) (lf 6107553867) (lf 3277089) (lf 138001058529300)) (node (lf 15369347237) (lf 48384216547348) (lf 125358016593996) (lf 138001460477994)) (node (lf 11216124835161333678096) (lf 61029942616103) (lf 7822284277342989189172) (lf 999876090070286348)))) (node (node (node (node (lf 1335429) (lf 999900283486847014) (lf 1335429) (lf 1335429)) (lf 12148170899) (lf 66528037642343) (lf 105565599039546)) (node (lf 10805715081) (lf 14161584323) (lf 136905708437688) (lf 136355548954736)) (node (lf 6375596059) (lf 1062962225558880396) (lf 3162439) (lf 137999849668634)) (node (lf 12416491657) (lf 137453853434058) (lf 131956831289446) (lf 138004682702958))) (node (node (node (lf 10000375941) (lf 101166881767472) (lf 10000375941) (lf 10000375941)) (lf 4161159206) (lf 925807) (lf 136351925076026)) (node (lf 1220629) (lf 15369609413) (lf 3252619) (lf 1130507969201946632)) (node (lf 87046201075363972919820304) (lf 16040714439) (lf 105563585773596) (lf 1130507970812559392)) (node (lf 130304007577741) (lf 15101321377) (lf 8855247897879028072492) (lf 1130534361910591562))) (node (node (node (lf 9887797112474236461060) (lf 8781532989073698357310) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 532543) (lf 62129856913457) (lf 131954281152576)) (node (lf 1237015) (lf 13356277897) (lf 3260687) (lf 1130507969470382092)) (node (lf 12013854883) (lf 6107603027) (lf 126455917625396) (lf 1130534359360454692)) (node (lf 7449600047) (lf 57731139018789) (lf 8412697176895033917484) (lf 7231790286609372577804))) (node (node (lf 1695889) (lf 4362584096) (lf 2056371) (lf 136353669906516)) (node (lf 18143888236565) (lf 120410416439491) (lf 3227943) (lf 1130534358286712852)) (node (lf 125906229436549) (lf 1098997070630109332) (lf 123159530176596) (lf 138003608223786)) (node (lf 16174686383) (lf 495453140528414758) (lf 119858847760436) (lf 1071957876316946452)))) (node (node (node (node (lf 1597603) (lf 104465953177642) (lf 1597603) (lf 1597603)) (lf 3557179428) (lf 7449698347) (lf 8486367067296275890234)) (node (lf 1204243) (lf 14161633475) (lf 2056379) (lf 8855473108646722584676)) (node (lf 10805829783) (lf 7449731147) (lf 3293511) (lf 138001460477978)) (node (lf 101166211170440) (lf 6510338139) (lf 7527109337371195686940) (lf 1130525565012131902))) (node (node (node (lf 13221666949) (lf 1071961177267748926) (lf 13221666949) (lf 13221666949)) (lf 16711688377) (lf 62129856897103) (lf 9150566947541339553850)) (node (lf 99516339626131) (lf 125908377182341) (lf 3318163) (lf 1130525561388253192)) (node (lf 123708011454621) (lf 1974479) (lf 136349911810076) (lf 1130525562998865952)) (node (lf 129753983254668) (lf 6913040483) (lf 8043645201829859950636) (lf 138004682096744))) (node (node (node (lf 112711552966797) (lf 8781623061066245931070) (lf 112711552966797) (lf 112711552966797)) (lf 106115691405487) (lf 132507124990128) (lf 123158993305676)) (node (lf 1237138) (lf 1777861) (lf 3227927) (lf 1130534357749841932)) (node (lf 55528894341157) (lf 14295916739) (lf 136351925076026) (lf 1130507971215212582)) (node (lf 12819226791) (lf 1099008066820260036) (lf 8855473077860397006892) (lf 666609717644263436))) (node (node (lf 113261375897744) (lf 106115288670369) (lf 9224480056518695862450) (lf 123159932829786)) (node (lf 88521223348365) (lf 119860459299010) (lf 3162411) (lf 1130494776001740822)) (node (lf 11745419427) (lf 66526963769429) (lf 1785946) (lf 1130507971886301232)) (node (lf 132504104607917) (lf 135805726941383) (lf 136351522422836) (lf 7969849211738563002400))))) (node (node (node (node (node (lf 286725) (lf 972878685588357156) (lf 286725) (lf 286725)) (lf 8855301943827497320592) (lf 1108016365720846502) (lf 8486529193584326639668)) (node (lf 2214731785) (lf 106115221553312) (lf 16712130791) (lf 125359358771296)) (node (lf 1302559) (lf 13758980293) (lf 3178801) (lf 1130511268676403222)) (node (lf 12416508069) (lf 1794139) (lf 2031736) (lf 1130525564072607792))) (node (node (node (lf 4630585349) (lf 891817184522125354) (lf 4630585349) (lf 4630585349)) (lf 1098979476296319140) (lf 16175177901) (lf 8043735281518988918842)) (node (lf 5570256915) (lf 11953868503918561476612) (lf 901182) (lf 137997836304392)) (node (lf 14966841503) (lf 1695943) (lf 3309929) (lf 16845176858)) (node (lf 1417261) (lf 1008928926708908190) (lf 125354795368476) (lf 1130534361507938372))) (node (node (node (lf 17716813828) (lf 999917876880851032) (lf 17716813828) (lf 17716813828)) (lf 34088820293658) (lf 131957436235982) (lf 9150666026733141884986)) (node (lf 117110136348821) (lf 179227241070663) (lf 3293449) (lf 137998104739852)) (node (lf 1008911880453079184) (lf 16175079629) (lf 119858310889516) (lf 1130500274499485732)) (node (lf 4228259887) (lf 15504023779) (lf 8412670155297269645356) (lf 5903624713299868942348))) (node (node (node (lf 918828892453707908) (lf 972888577166475338) (lf 918828892453707908) (lf 918828892453707908)) (lf 864796144299262110) (lf 2007267) (lf 9150611993433217990732)) (node (lf 50031738740763) (lf 1663051) (lf 3178785) (lf 1130494775867523092)) (node (lf 15369281699) (lf 46734814781461) (lf 116561923440716) (lf 1130534359494672422)) (node (lf 11215908654132681342992) (lf 1892455) (lf 8264979113515059462196) (lf 855785093665898508)))) (node (node (node (node (lf 548899) (lf 855785095410728998) (lf 548899) (lf 548899)) (lf 483379) (lf 9076870067985174806694) (lf 9150666023434607001652)) (node (lf 10805715085) (lf 5033746499) (lf 991336) (lf 126459138850916)) (node (lf 6375612447) (lf 15906480325) (lf 3309873) (lf 1130534358420930582)) (node (lf 12416508041) (lf 51683154083914) (lf 126458870415456) (lf 138001998348358))) (node (node (node (lf 9463472261) (lf 118754235842602) (lf 9463472261) (lf 9463472261)) (lf 4228276263) (lf 1080994217999302828) (lf 119859250413626)) (node (lf 12013723795) (lf 117111747289283) (lf 3195139) (lf 137997836435464)) (node (lf 53330676293661) (lf 14966972619) (lf 3187075) (lf 137999447048224)) (node (lf 26941055082509) (lf 53332690018337) (lf 9150666010240467468316) (lf 1130534361642156102))) (node (node (node (lf 1155085) (lf 130854232637544) (lf 1155085) (lf 1155085)) (lf 1564735) (lf 1080995317645164718) (lf 119859653066816)) (node (lf 954862087519248530) (lf 15503843527) (lf 3162383) (lf 137998104870924)) (node (lf 2886000675) (lf 1974417) (lf 136350985551916) (lf 1130514568150859812)) (node (lf 7449468971) (lf 15504007331) (lf 123156845821996) (lf 6493920523659648335884))) (node (node (node (lf 1216014783430770704) (lf 1071978764487688286) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 35738356162593) (lf 2023603) (lf 119860995244116)) (node (lf 10404369013426501156891) (lf 6107521091) (lf 3178789) (lf 1130507970007253012)) (node (lf 12148056197) (lf 48384216432660) (lf 136353133035596) (lf 138001863180330)) (node (lf 11216124835161333661712) (lf 57731273252903) (lf 8486367063997741006900) (lf 891813891221798932)))) (node (node (node (node (lf 1597573) (lf 101166210678822) (lf 1597573) (lf 1597573)) (lf 12550824099) (lf 66528037642341) (lf 8043645209526441345082)) (node (lf 1187977) (lf 15235326147) (lf 1121531563521802424) (lf 8855473103149164445786)) (node (lf 4228112407) (lf 1695823) (lf 3211591) (lf 16844668954)) (node (lf 12416589961) (lf 137453652033738) (lf 136355548954736) (lf 1130511271360757822))) (node (node (node (lf 11074117765) (lf 8191327243009885143088) (lf 11074117765) (lf 11074117765)) (lf 12953526453) (lf 7584211023) (lf 8412697184591615311930)) (node (lf 29139004465171) (lf 15369674949) (lf 3260675) (lf 1130512367248523272)) (node (lf 106113677910173) (lf 16040845519) (lf 1277980) (lf 1130511269347491872)) (node (lf 96768634421388) (lf 15101272225) (lf 7084387488397454164012) (lf 1130525566756962392))) (node (node (node (lf 9887797121270329483268) (lf 7453376422963449479230) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362592287) (lf 7584202856) (lf 8412697187890150195264)) (node (lf 152834129715218) (lf 1777863) (lf 3293455) (lf 1130512367516958732)) (node (lf 1351717) (lf 5704933395) (lf 136351522422836) (lf 137999849701414)) (node (lf 11879702695) (lf 57181383442500) (lf 8486484153190006341676) (lf 7305577262904345001996))) (node (node (lf 1433759) (lf 106115691389105) (lf 1859795) (lf 8486484175180238897236)) (node (lf 18143888236557) (lf 981897982156300482) (lf 3260711) (lf 137998775828502)) (node (lf 8412526040113556504708) (lf 1098995421161226388) (lf 125358553464916) (lf 16845176874)) (node (lf 132504104607919) (lf 131407143526599) (lf 123157382692916) (lf 972878684648833046)))) (node (node (node (node (lf 106663500726404) (lf 118759604551722) (lf 106663500726404) (lf 106663500726404)) (lf 3557179412) (lf 6644391979) (lf 8855301948771138011194)) (node (lf 1543675923) (lf 15235375299) (lf 2056429) (lf 9150621013826612281444)) (node (lf 12819112095) (lf 6375989319) (lf 3342663) (lf 138001863180314)) (node (lf 101166882275464) (lf 6376087631) (lf 8043618171436002656284) (lf 138001460822078))) (node (node (node (lf 1122313) (lf 972886383511928902) (lf 1122313) (lf 1122313)) (lf 136352328261812) (lf 909415) (lf 8855464078357723643962)) (node (lf 117108525670547) (lf 8412670172895966150788) (lf 3350935) (lf 1130534357481406472)) (node (lf 123708011454609) (lf 16175079631) (lf 98967589650476) (lf 137999447556128)) (node (lf 1062946280693858444) (lf 827491) (lf 8486421102795223040044) (lf 5460866824533992112136))) (node (node (node (lf 774704907479523460) (lf 999903577860980798) (lf 774704907479523460) (lf 774704907479523460)) (lf 106115691405471) (lf 811091) (lf 136353133035596)) (node (lf 1294487) (lf 1613961) (lf 3277079) (lf 1130485979774369812)) (node (lf 10773132750418740527108) (lf 14295916691) (lf 1572928) (lf 1130511269750145062)) (node (lf 16040452263) (lf 1099008066820260004) (lf 9150620983040286703660) (lf 8781316788803793485836))) (node (node (lf 1187857) (lf 106115624272048) (lf 2040053) (lf 125358956118106)) (node (lf 10738704532) (lf 119860593516738) (lf 3195179) (lf 137998775959574)) (node (lf 15503515811) (lf 15101272277) (lf 1835104) (lf 1130511270421233712)) (node (lf 12953460881) (lf 135805726941351) (lf 8265123228703135580212) (lf 999887085186564128))))) (node (node (node (node (node (lf 548869) (lf 101166076461092) (lf 548869) (lf 548869)) (lf 1466419) (lf 1071983720075411622) (lf 8855464075059188760628)) (node (lf 3288473609) (lf 1597507) (lf 16645021926) (lf 126458870415456)) (node (lf 2214846491) (lf 13758980237) (lf 3211569) (lf 1130512368188047382)) (node (lf 11208532105) (lf 52232909905947) (lf 125358956118106) (lf 138000521297968))) (node (node (node (lf 2483134469) (lf 972881979022753834) (lf 2483134469) (lf 2483134469)) (lf 1098979476296319124) (lf 15906676941) (lf 8412670162993851039802)) (node (lf 10134659219) (lf 13758931139) (lf 770110) (lf 1130491476527284232)) (node (lf 999903581619609750) (lf 1827023) (lf 3342697) (lf 138004682096666)) (node (lf 26941055131685) (lf 123160269275294) (lf 131951865233436) (lf 1130514570432561222))) (node (node (node (lf 17716871177) (lf 118759604682840) (lf 17716871177) (lf 17716871177)) (lf 137451705688242) (lf 131957436235950) (lf 9150503900445091135552)) (node (lf 117110136283269) (lf 1468229558850871362) (lf 3178765) (lf 1130491476795719692)) (node (lf 1008911880453062800) (lf 16174915729) (lf 123156845821996) (lf 138001058660388)) (node (lf 7449485359) (lf 15369789635) (lf 8855392013067104190508) (lf 6051198665889813790732))) (node (node (node (lf 647185) (lf 999917871512141912) (lf 647185) (lf 647185)) (lf 105565935485086) (lf 2056439) (lf 8855473095452583051340)) (node (lf 50031738707987) (lf 5302231115) (lf 3211553) (lf 1130500273425743892)) (node (lf 12148121765) (lf 48933972254741) (lf 1671244) (lf 138000520839210)) (node (lf 11216124826914795126800) (lf 57731273482279) (lf 8486340042399976734772) (lf 972878683977744396)))) (node (node (node (node (lf 1161964990027153412) (lf 891813892429758502) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 12550840499) (lf 62129454243941) (lf 7527136375461634375738)) (node (lf 11879456909) (lf 13356277955) (lf 991320) (lf 136354743648356)) (node (lf 2080595991) (lf 13758931085) (lf 3350935) (lf 137999446966298)) (node (lf 12416589989) (lf 50033282596890) (lf 126459138850916) (lf 138002266783818))) (node (node (node (lf 10000343173) (lf 855785096081817648) (lf 10000343173) (lf 10000343173)) (lf 4228276247) (lf 1957999) (lf 125356808634426)) (node (lf 14161207443) (lf 125907840311491) (lf 3219847) (lf 1130500272620437512)) (node (lf 10625612834976808796176) (lf 16040714443) (lf 3219847) (lf 1130500274231050272)) (node (lf 26391299260428) (lf 6510329944) (lf 7822230229749414133804) (lf 1130525565817438282))) (node (node (node (lf 42334217805837) (lf 7969876249829001691198) (lf 42334217805837) (lf 42334217805837)) (lf 4362592315) (lf 131407076245678) (lf 123158187999296)) (node (lf 954862087049461892) (lf 126457663250626) (lf 3211535) (lf 1130500272888872972)) (node (lf 3422871587) (lf 1080987069697327248) (lf 1474612) (lf 1130525563267301412)) (node (lf 4228243495) (lf 57731139264581) (lf 136350985551916) (lf 828743704692031500))) (node (node (lf 1302673) (lf 35738289045536) (lf 2056419) (lf 123159530176596)) (node (lf 10404369013426501148690) (lf 12175256455500821782594) (lf 3195173) (lf 1130512368053829652)) (node (lf 15369412773) (lf 117112149942421) (lf 1736788) (lf 138001997414442)) (node (lf 132503030849709) (lf 56631493189671) (lf 116560312827956) (lf 972878684514615316)))) (node (node (node (node (lf 1335443) (lf 1071957877524906022) (lf 1335443) (lf 1335443)) (lf 12550824083) (lf 1621357445551800420) (lf 8265006138411358617658)) (node (lf 1319057) (lf 13624729795) (lf 136905573990584) (lf 9150621011627589025888)) (node (lf 6375596055) (lf 5302214727) (lf 3227975) (lf 138000520839194)) (node (lf 101166882275492) (lf 1126021967331868874) (lf 94568469331996) (lf 1130512370872401982))) (node (node (node (lf 13221601413) (lf 972881985465417790) (lf 13221601413) (lf 13221601413)) (lf 136902151184565) (lf 7584210991) (lf 8486484160886587736122)) (node (lf 29139004465157) (lf 14295801989) (lf 3285391) (lf 1130514566271811592)) (node (lf 123708011454623) (lf 1695949) (lf 125354795368476) (lf 1130512368859136032)) (node (lf 129754184655012) (lf 123709958062240) (lf 102266124582956) (lf 138003608305758))) (node (node (node (lf 95118293082253) (lf 7969903271426765963326) (lf 95118293082253) (lf 95118293082253)) (lf 516155) (lf 7584202800) (lf 8412724209487914467392)) (node (lf 10604437650) (lf 1630345) (lf 3326223) (lf 1130514566540247052)) (node (lf 29140078338083) (lf 6107586627) (lf 105565599039546) (lf 1130500274633703462)) (node (lf 12819243183) (lf 57181383442468) (lf 8855464070661142249516) (lf 7453151215494289850380))) (node (node (lf 1695903) (lf 106115691389089) (lf 1859763) (lf 8486511196778003169364)) (node (lf 15944730714125) (lf 113263389532354) (lf 3309863) (lf 1130491477466808342)) (node (lf 1368103) (lf 1098997070629994644) (lf 131955623329876) (lf 138004682096682)) (node (lf 12953460909) (lf 131407143526567) (lf 125356405981236) (lf 999900282413105174)))) (node (node (node (node (lf 1089541) (lf 122058139484202) (lf 1089541) (lf 1089541)) (lf 29140413874196) (lf 7382777930) (lf 9150449853951027707962)) (node (lf 1812111379) (lf 8338874188302428700867) (lf 16779215084) (lf 9150666050922397696102)) (node (lf 14966595743) (lf 7449731143) (lf 3195211) (lf 138001997414426)) (node (lf 101166882259080) (lf 12913153249393756454942) (lf 8043645193033766928412) (lf 1130534361105285182))) (node (node (node (lf 145136608681988) (lf 108864000032838) (lf 145136608681988) (lf 145136608681988)) (lf 1531963) (lf 909391) (lf 9150611983537613340730)) (node (lf 117110136283283) (lf 1630279) (lf 3178761) (lf 1103463281961631756)) (node (lf 864779649745649808) (lf 1843405) (lf 102266124582956) (lf 1130534359092019232)) (node (lf 1433647) (lf 843875) (lf 9150503889449974857772) (lf 999873891047030792))) (node (node (node (lf 918820095555379332) (lf 8781650082664010203198) (lf 918820095555379332) (lf 918820095555379332)) (lf 864796144299262110) (lf 6577340466) (lf 9150593979034708475980)) (node (lf 32437539397651) (lf 14564237449) (lf 3195163) (lf 137998641610772)) (node (lf 10773348923200854310916) (lf 14698569923) (lf 119859653066816) (lf 1130512369261789222)) (node (lf 16040583343) (lf 1099004218327990436) (lf 9150666019036560490540) (lf 738667311682322444))) (node (node (lf 1140957193) (lf 106115624272032) (lf 2007269) (lf 126458467762266)) (node (lf 10738704524) (lf 1679437) (lf 3244331) (lf 1130500273559961622)) (node (lf 15503581351) (lf 16711885013) (lf 1867876) (lf 1130512369932877872)) (node (lf 16174817457) (lf 131407143297191) (lf 8486484157588052852788) (lf 90166933143588))))) (node (node (node (node (node (lf 286739) (lf 7231979450987862016036) (lf 286739) (lf 286739)) (lf 434227) (lf 1108012517094375590) (lf 8855473082258443518004)) (node (lf 3288604689) (lf 4765294659) (lf 2039929) (lf 131956428636256)) (node (lf 2214846487) (lf 112713566560397) (lf 3244337) (lf 1130514567211335702)) (node (lf 12416589991) (lf 52232909840411) (lf 136354072559706) (lf 1130534360165761072))) (node (node (node (lf 2483200005) (lf 999903577189629994) (lf 2483200005) (lf 2483200005)) (lf 1098977826827436180) (lf 15906676909) (lf 8855392020763685584954)) (node (lf 12013707411) (lf 14295802051) (lf 3162371) (lf 1130493675550572552)) (node (lf 1318945) (lf 1958095) (lf 3285391) (lf 1130493677161185312)) (node (lf 26941055131661) (lf 122610177917086) (lf 9150611967044938924060) (lf 1130525565549002822))) (node (node (node (lf 1122437) (lf 122058139566174) (lf 1122437) (lf 1122437)) (lf 16778772667) (lf 1080995317645164718) (lf 116561118134336)) (node (lf 810733704834072708) (lf 13893165251) (lf 3195149) (lf 1130493675819008012)) (node (lf 2617548835) (lf 1974497) (lf 125355869110316) (lf 1130507971080994852)) (node (lf 3154468903) (lf 15369789603) (lf 9150539918246993887276) (lf 6124985642184786214924))) (node (node (node (lf 647199) (lf 8781650096957661364312) (lf 647199) (lf 647199)) (lf 105015844126878) (lf 2023651) (lf 9150621000632472748108)) (node (lf 10404224882845128286226) (lf 6107537483) (lf 3244321) (lf 134702523645972)) (node (lf 11611185285) (lf 48384216547396) (lf 123158993305676) (lf 16845832234)) (node (lf 91882494649641645491191824) (lf 61029942616135) (lf 8855274923874838855732) (lf 7231979437793722482700)))) (node (node (node (node (lf 1204357) (lf 972878685722574886) (lf 1204357) (lf 1204357)) (lf 12148170915) (lf 66527500755045) (lf 7822284280641524072506)) (node (lf 1187981) (lf 13624713411) (lf 136905708437720) (lf 136354877866086)) (node (lf 4228112411) (lf 15906480269) (lf 3178821) (lf 137999715434522)) (node (lf 11879620745) (lf 137453853434066) (lf 131956697071716) (lf 138003608961118))) (node (node (node (lf 13221568645) (lf 972878686393663536) (lf 13221568645) (lf 13221568645)) (lf 4228177943) (lf 7584211047) (lf 131953878499386)) (node (lf 945853788350218387) (lf 14295867589) (lf 3227907) (lf 138001058430984)) (node (lf 10625756950164884652048) (lf 14966972615) (lf 94568469331996) (lf 138001058627616)) (node (lf 97318390243469) (lf 53332622901280) (lf 8486313016404165951532) (lf 138002266128458))) (node (node (node (lf 9887652997286160605188) (lf 8191237178713918963774) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4362592315) (lf 1974385) (lf 126456722931776)) (node (lf 954862087519248516) (lf 1630405) (lf 3244303) (lf 138001058463756)) (node (lf 11208532131) (lf 1728595) (lf 125356405981236) (lf 137999715991588)) (node (lf 7449468967) (lf 57731139264549) (lf 8265123224305089069100) (lf 7010429357724455305228))) (node (node (lf 1433745) (lf 4362584112) (lf 2056403) (lf 126458065109076)) (node (lf 1286173) (lf 120410282221763) (lf 3162407) (lf 1130514567077117972)) (node (lf 15369281669) (lf 1098997070630109380) (lf 119860995244116) (lf 138002265882666)) (node (lf 12953460911) (lf 61029808136231) (lf 8265096207105371308084) (lf 101165002719252)))) (node (node (node (node (lf 1597587) (lf 96764002959402) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 7449894987) (lf 8412580091001303466042)) (node (lf 1450129) (lf 15235342531) (lf 2056411) (lf 9150666047623862812768)) (node (lf 6375858207) (lf 6375989323) (lf 3260743) (lf 16845832218)) (node (lf 96768164659336) (lf 1826911) (lf 8855211860285916020764) (lf 1130514569895690302))) (node (node (node (lf 11074183301) (lf 999903583229689918) (lf 11074183301) (lf 11074183301)) (lf 16711622837) (lf 7584211047) (lf 8855419042361449857082)) (node (lf 46732801187861) (lf 15369543813) (lf 3293443) (lf 1130522262853320712)) (node (lf 106113677893777) (lf 1843407) (lf 126454307012636) (lf 1130514567882424352)) (node (lf 129754184654988) (lf 1859683) (lf 8043618180232095678508) (lf 1130534363252768862))) (node (node (node (lf 95118293049477) (lf 972881980096708670) (lf 95118293049477) (lf 95118293049477)) (lf 516143) (lf 16175194289) (lf 116561923440716)) (node (lf 10604437650) (lf 14564253833) (lf 3162391) (lf 1130525561656688652)) (node (lf 29140078338053) (lf 14698586323) (lf 1523770) (lf 138001058676774)) (node (lf 16040468655) (lf 55531914428452) (lf 9150611975841031946284) (lf 8191020978444014092300))) (node (node (lf 1695919) (lf 106115691323553) (lf 1728691) (lf 9150621005030519259220)) (node (lf 18143888187405) (lf 119860593524939) (lf 3326247) (lf 1130493676490096662)) (node (lf 1324114368627269666) (lf 1777753) (lf 136353669906516) (lf 138001058758704)) (node (lf 16174686381) (lf 127008828350631) (lf 131953475846196) (lf 122052770775066)))) (node (node (node (node (lf 872488965) (lf 12348882986) (lf 872488965) (lf 872488965)) (lf 99517816152213) (lf 7382777898) (lf 8043699252721969889338)) (node (lf 1812127763) (lf 1613893) (lf 7449862207) (lf 1130480481410842632)) (node (lf 12819095703) (lf 7449862223) (lf 3277151) (lf 138002265882650)) (node (lf 3959791659) (lf 123160269373646) (lf 112160655638556) (lf 1130514570298343492))) (node (node (node (lf 145136608681988) (lf 1071965575314260038) (lf 145136608681988) (lf 145136608681988)) (lf 34638576050203) (lf 909359) (lf 8855473085556978401338)) (node (lf 99516339626117) (lf 179225630400578) (lf 3211529) (lf 1130484879725854732)) (node (lf 1008894837821505680) (lf 1974477) (lf 116559775957036) (lf 1130494776941264932)) (node (lf 3288719403) (lf 811075) (lf 116559775957036) (lf 5534689831825006821388))) (node (node (node (lf 918828891648401540) (lf 1071961172301643838) (lf 918828891648401540) (lf 918828891648401540)) (lf 105565935583406) (lf 2023669) (lf 8486529206778466173004)) (node (lf 50029725442067) (lf 1777801) (lf 3244315) (lf 1130491477332590612)) (node (lf 11611185315) (lf 14698569875) (lf 125357211287616) (lf 1130514568285077542)) (node (lf 1450033) (lf 9003074083391570215076) (lf 7084387492795500675124) (lf 76972793610252))) (node (node (lf 2214731789) (lf 106115624206496) (lf 2007253) (lf 131956025983066)) (node (lf 10537304204) (lf 5167988804) (lf 3260715) (lf 138001058545686)) (node (lf 126455515504802) (lf 16711950553) (lf 1884262) (lf 1130514568956166192)) (node (lf 16174686353) (lf 135805189808295) (lf 9150566944242804670516) (lf 792723701350400036))))))
set_option maxRecDepth 524288 in
private def p17784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2214487c4190ea5243624c88de911f223c0f2490b914e1b223d4c3ef07d21ea2484c4970e221c7c1f786630e39241e04789058066016a481c1390505240619788ca91db126447648ff8ebe1ad44738085110123f621885d891f70414079806b00a223e6265852b098923de015805a91eb00ac01680fe914f0c8445348f386320c743d244bb8a3601ac25d84d4800b13bc27a84a9097212f428c800491e3133c03548ef80d6132c26784a9096212f428a8005800a0102475c06b0582133c2948514912b1ce444a878e91cf052c0bb48e5823e036a453c497114d238e47388e30d5a020c472872c91c704c447188e700f61ddc0158765093606440da88eb00bd23b60cf863e91d70c1420c877e91b3126446c48e985160b12473c13111c222143aa81cf11ce040c03584cf096213c43c283e902ee052c3b248e7910a1d540988765114601dc0a581cf11d21c5447081cf09e212c4267806b0222232c3c148e58932239412f48e3826223844428755039e1264366876511ce23ac471806b04ce01dc24b871502220e9c3c148eb8296073c26784b109e223a60bb83e90f09239e24c825f0d9a01fc39688e584ea1dda471c103023601ac03f872c91c3125c18c831d0efe198c3be48cb892e0e9a442c49903b2221445dc10304cd176621d85d8910b04c4465888503b2126445d88df8236099a45dc49911b2072c0ec84990306062c12f826704d2048c45d88df11a61b1436388c70d3d237e3968743118e1ab2469c1a70102234a45dc49706320c7c18e88bb11bb198c3d348cb83b204c424c88cb04cd236e04f87128a0b1c74331871e83cf079c03544c7809e078c263852d0a09235e1908078910b22140c1849911ae046c46cc28304bd235e0ec88a283cf134c0f388d58972142a002c0050581234e0e28890910b076424c888504cd2346389810d0df5233e07c888a919b14ac26b46e181de03c402d80310dc1231e0108083096b00f403584b50979221609881d9110a232c08d81230206126424b846d08ca097c0bf82690802198c46348cb8236048c08187650ee21cac0e2831f010e01ac26584a90a06071424c825f04d207a42288772916f149c27048858032004424d81d9036a04c424c849704be2214133826900b601d40818123023e046c07782fb118e22da464c4190e0d231e20c88ba916f22dc37d48bb83961dfc3a587370f5a0694043831f112122de39587650e261dc43b78087038a027c18f8387117500a60a4830d060a1e8c3d880290512003244cc3e30589224e24c88b6826304c43c384991132097a098c8930262126c0ef81b4912f070424c88c51121224e44b8103112604c43ba81af0f0e06fc09187b71112046c39e808700d6132c25485030346078c24c88c584d2097a44bc499112e22a60ec8266912f224c09881af0f0e231435d80850eea1d8c0a5889701de1c94019888500ba06fc0d1849904be09a40f1850309520c3418284a709f21e8c3d881a100460a2406e800c912f225c45488c50d7522a64498131035e1e1c24c825f04d222a2462c1910f21230629584ee91271b6409888c111661cf403f849b0eea06e44628123023e1edc38587251112224c456806b038e06043b148c5826223040ea84991132098a461c52d09b9230624d81b6917f0cac1d348bd8a56144245dc0e909ba12b445cc4cd00d522ce08d849903aa09dc131413182621e42456c09f115904c624c8131116a22cc3c388b784e6097a45ac499023609d413148b38eea04c439e8087112606fc4518123023e1edc3858725111222c604f88af80d622b626788ab89621364069413182621dd424c806f03aa1e1c0d281a70ea21b64019805b01de097c13482750e7a22a40c886ba9153021c449812d09ce229625884c10089227e26b852b097904c609884970b91226613987908263226c134889f1132125c45287b7114601bc03b81bd03aa04c43c348a5913609a444f88990932099c444849700ee06f40ea87870e4a22441c38081114a1ec2453c30505ed229617b83050db104c609883b10e79228e24c8266914312e427a489f892e01b403a812302361edc392873d070e22343d882f70b2a0c1407e489d89ea01ac25c84d29137126412f48999126225e39e8791112b126413a825e91270414392489183c6223e03585098a0612d629584ca8263125c04381e30a06142425484b5099613a403588890f6e0e8c1d481310e4a223607780f101e61bc436c888b8062016a444c49706360c5c443c7ab0cc61ec2442c49900da220e037826684c305b4330425f84c201cc12f42af88fe0abc1b7466988f608e4248466588f61242247c0950505091e23d848e8403126412341f3840207cc03c446388da118c24e423184a208c2331c329052a0bea330c4810466088a32fc65f0cc2103420986668cc319a420786648cbf198c33084110cbd22060f2887f89de14ac28142498932092243ec07100ea04fa43dc5170a4e136a43cc20d044521de11080c6892b0ccc03c414587060ec44384141828a01b40a0437f86fe125243ac47b092921ce0eb844a90e31ad41c386b8874312040b683e085e70a3c179439f874201d41cf43b1823a0ec419283a285e70c0c19082f287170b9c1c5438d885212721a4c2e707190cde19b834900f121be1ac835b003510d6219843500d521b6105824d0481) (ReplayFast.packedGroup 6 0xc00f802309d2040c03a806d00e607040f181e900d605dc0d1844f0872016c22486d889d301b436689750ef513260818083025a03bc274849904be049c110828309921c3c069809901361b7401b887689d30884041896d097a1304295852909ae141c26487150382247c0f144c98206027c06942218246020c08188930e2e1e3c04f82210e8a25b4116c4bd0a56135c06942218e2e020c0818075126e1d9c09688ad038e13a40358527062e0c6c26488e30f1904be09380d1024a0a240418499025e1c443ac822d12de1b2445580ef01e21b8c07b8753047e08842ec855484431c443ac8753047e1b8c3ab849b093209fc0da82210436177a4b8c74f0a0d22ae3888083020622aa4b7c7110106040c07988ab8dd608fc3a945d9820601d403989330ea61cfc0e4823f02921bac07886e301ee068c0fc81a1089213ec3b1852d0bb222e2375c09f09ca039a097c083020608bc38c809f025e03bc455812c825f08bc0974289893209a412f896f045e25c4097c9770e32027c09380d1024a020c03a8497051200fc25e852b094e003414282fb073e1e5c1d4812e851301b400e801f00461b444ba8792825f1c640418103007e12f4260852b0a52129c273800d025e0a24375879292ef052c3b446eb80da03c407986eb0da200c44bac30d00b925c624c825f045e1c6404f8083020603bc4b8812f115722ac2734971824e126412f80d1024a125c4b844e5892e137429684e512e704bc4b8c3a9073d25be134849904be09443ac496d804200f24b5c44d0f0d25a61fe896792a21e924b2c8a70edd258e497876492c307240df877892bf01d4039831506321e9c3db895d87fa11324adc7b712b310643d644b9892e12e24abc1d10ee9255624d844f08b20ff43b6877d0e6a1e540e4808512a709ac0f44951867e0bda4a7c2850581253603a84970e96198c17d894b0e91226603a8073092e1e5c33182fb11321e524a5c285057d252646387408f231d440c1879091330064142889902fd251e18f8888928b1cdc3318734928724bc3854941892e0c5c18d87070cc61c1249fc779045e1bf2280c4d303421484280493d8e4a08fc3ba493b85f61dfa28dc50d0a3523e647c806a92731d9411f8778926f03bc07989330d9d1ea63d4812c926b08fc0734933811a06bc48249318e12127c385492f88ae1122496c4d300d524ae104821a924f249c3ce492985f61e5a493c4510f3524960c187889247094413749218a52130401e491f834a1c4a48ec1e9089e110a48dc7890306061c3a381a50ef1245e1828796922b1e5c18c879c9227008c020491183ba242e0ea813c8487082c12a8242919f022c46748f78e26106438f487186a21172359c8710d4507ae0f586b291bf11b423288b5880e113244bc32700f1222e0df81c10ea51ace0ef813d03ba126444d88df050507ae0ef8499112e04f40ee88b5114601d40818123089a1124227888b03160ff4254825f04d207ac2838529098212a447681bf111e1acc02286b891db011435546b386360c5c35988ed0f49222e24b846d08ca1d4c3948761080e06fc0438663111e0c5c3af44b986360c5c25c46df811223da07bc06d111503d607a80f70d7e03c436140f781ee03cc36e40f58dbe1c3407a86c4912f225c47f81dd02ea11b423288a300ea113445dc2d5080d225e45d88ff03ba22d425481dd038205d42368465114601d4091844d0892113c20382bd112e223c47283170ee1225e0ee81c1112e0c4c226844907c6113c44088e6917723fc0ee8499117523fe0ef813c91fb082410c44f98a5613e2468c8d1122a1b2a476c305003e00f2472c4970ede198c3b648e3892e0bdc18282fd003e014246cc52909e123460d581a70e811ea6273874f8a52130234cc4190ebd176624b8319063a12e63af86630eb912c604f8710827b12c4442813d0ebe04c447188e5092e198c3ae831d0df2126412f826912261d4c469890a8963239409888e3038a126424b84b111b2097c48680770bb2198c17d82850d321c1437d831d07de239c27a84b90a320b0234cc4970cc609a43b3878b0e2e0c7408688d3114e1b3a2ecc4b1027a1e32258c13d0262238c0e28885093611b423284b10322116420185d90f5e11441f4876f11da23fa2ecc4970cc61ea42188590896304f447188850262126c236846508b2100c258874f08a20fa40da874111da23f2258c46d08c2126c1ed819711a212c40da85d908a21dcc0d288fc8bb317640d281ab0eda1b2c3b983ef011200ac34c805f07a20c1c3b544b1893612c40da88fc91a3125c33187af08a20fa434c83d105a21e7a258c1a50edd0ece04a83b3028512b603a8266860b125c33182f7060a1b4a254c087010a1a9209ec1310832246c48b891102620c6447181c5123a247c09e872b020e01ac26784b109e212a435581910ee61d041f4814702ed12a6083806b099e12c427884cb095212f401e80030ee60fa40bb413d8262238c4728319122e246c48e891f11b6071408d88b504ea01bc03b813d01de125c468871300d6133425684dd01d20e1c1d38770923f01ec043808501021cac35586cb023609d4015805f067a050a48ec91702620c6447288e3038a126c0d181b503221dcc3558451010a2344447491b8262239448cc4190df5245e09884190ecd24560d286c69227043438849118262)) (q (ReplayFast.packedGroup 6 0x249a219c03b01a201d40398449110a049c13f84c10b2e139c0818497093612642d984330e4a1dd449e85090c2606dc44882e9114e1ec2219c103086516ce081879d086710cc448459780ea01cc22480d108621dd40d287908983049c068807500e600ec224888504fe126426085970c36067c12a87688b2f09ac48d87688983034403a80730076112444284e7024e09fc081849b0b6609ac2608719009603cc07e81b70b2d16ce24c81e70c3610f449e879c898301d4135879d09820c6418e89168983040c447403b893600ec22c44b991e61eac18a87b0807712e406881030b6600ec0df81a70982048c36b8045114e12f43d6852b12be226e265806a898301142d9803b034e06fc068807500e611342278127020612f4260852b0a52132c283806b12aa254c18a86d110ef229c3cb403b8972113c01d87710246139c3b4895312e223b2394c003008116ce22781eb09ce079428580450a42130a284c26b047e16ca25cc0d100ea01cc24b84b9063e0c5c18d888912d2113225cc44f01a2040c25c84e700d6135c265852b0a06254c49244e792c2070c3b444d780d6223c265852b0a06254c3b481a50e8d12e6081889b04d209b40df850900d509b608f810300761bec46d822d11d90346081807500e609b4068811f0232135c224844f09ce21dc39487590ec212e4041806b099614ac281889d12a61d5244ec07500e624bc26b487789ae034408c826d10ee227439c8083025e1e0c13585df02961dc2469c7131157052c2644505892e0c5c18d8504913b139c03a807309ae11341f1844901a204640818497113a22ac45684c9062e0c6c4a248ad810a115c39648ab82961caa44ec87709ce01d403984d7089a0f8c2248103092e11b42328083080e0af4331889d0006052c47283170969227622784c902ee0c5c277852b08ae140c4a9877e90ff01ac13585098a1207a243bc4e700ea01cc26b844d07c6034408c811f04da040c39889770f32020c264875b892e0c5c18d87970eaf198c3ca44e781a2047c3ab81cd09cd1d5e068811f0eb207243a944d781a2047c26b84f589ea073c0e8875889eb1d8c0e6879c89af135c0688119023e09b427a87630e7a1e743db87750e4a040c444806b099a14b427d84dd00ea01b424b823f029606840d1888d01ce03ac00083870f620bdc17e88fb0deb229c36c44f589ae09b424b84f50ec21bd418c831d0df323743d646f58ee2040c03a849700d6133c294851508321eb433182fb0f4e0a1428846dd870e1dfa27ac31f09ae040c03a849709ea1c4c47b806b0832198c17d84cf12121c7414285290a2a0b0227ac4f501a2047c2dcc49f0ed113d618f84d7020601ac267852909e21454265852b098a034408c811f00ea125c27a866305ee0bec17e8285051e229c2dc86dd0bb21b4c07988e28dbb1d6c364802301e601422ecc3ef11cd16e639487350a230fbc16044f5893e13a620c8796845708ac22e44d781a20464041807d0e7a1b14453872b086b106439b40d181a210d437d44c9913a05da21ac0d104da1c244a086f9086a040c03a8073038e1324385844d08920f8c0bb84f50a42134c035808508ae1bf2264c0d10df2071c13687091282232421a86f3020601d424b866305ee0bec38282fd002e004c142828f07de1c0c01182c10a22144c28a852b0a5a14a428784ab099e0a8c006806b06c20274041807d0db61bd436080f9019109b6068812102461c0412880d102421be421a81230e02073403a8073092e09b40bb83e3089a1c2c1f787050cc62464383443582961bea136c0d10242048c38086f9023a1bd404181cd020601d403984f509de148429584d30a0609b449f81e9089e10d4224870a84db0484068811d0dea020c37c81230e02073408184f50a42134c035807500e610f44a14221892e0c6418e894481a3088411780d0825f01d4039892e81a3132438c812f0e6208844bb80d100e613cc26b826d0f121b74274879d0b7224fc04285de8b7301d40398449089a125c23684650932101c3318797070e184c0fb85b9033e1da2274c977039e13a40bb84f50a4214642ec86e38f2e10643b446dd92ee040c036813304f224fc04281c10bbe1e7418f889103461da446981a50da224143a345df838201d4039844d08920f8c227817710fe07a2264c073025e09b4110890d113613240e3872a899301d4039872f04e61cb404284c90e7a113422483e3089e07a4283852909e2239c39544c9885a04f2136c12f099209b4279c11d02461cc2136c073025e132426b82690442226c273897709e605dc27a85210a3217643cb831704d9176603a84970cc60bec3ca828506360b12279c07500e60f8c226879d09d30fa43cd426d8206134c035808504d9139e0e3876889af1e644868738899308bc11044b1847e1dc221cc1a30341088609780730e5224343ac825104421d4a144c497093209543094221825e1ca4039890d0eb21c4424c823f0c2201cc0978729121a1d640e4807504421d8c224844f023a1d8425c813305121d5413c87568513040c036808503ce068c0d381a50d92241439f4221825e1ca408e876100e6243424f8758825f04bc14482210962020c081822d00890886041822109ce14a426084d9007a040c00080d2844308840418103025a03bc26484d709b614ac29384bd0a061344279803d003a) (ReplayFast.packedGroup 6 0x40c03584cb0a56138c01d87690e561dd43818933129104b607780dd00760344081807500e6257439a876d0f2a03cc0e486d31266231c3a4412581ba00ec06881030932039426d8433024a165c09881cb00d6132c29584e3087e186c09687388c37034406e80e5086604942cb8131039600ec26d8103092e0e1c30d866311621c1a30dc0dd020622c4382443f81ba039421981250b2e04c424b861b087e1e9a30dc0e101de034401d80dd09b6040c0728433024a165c09881cb00d6133c29484d90a2a133429684fb092e0e1c30d86630e6e03c407986ef0daa24cc39480f68c37037c08180d30e09165e01d80d1024a224c06e807500e625743c544f3820612d226dc07500e6125c49789470f4e257c2d9443381ba039408f8497025e10cc3d384c18f6e10fe3318958886707441c3849f0583125c44341d1892e1e543cc8663070e1e5a072c8e5070e1dc206ec103025e186c06e87250e261bdc0e5806a81bb074409780dd0246130206ec49701ca037424c82c10b2e04bc15e846d08ca0494098843b080218d2160c0e501ba165c0e88103058210cc09184f30dd61c02219c0e50b2e186c0978103024a04c4219806b0396136c04f86fa88670b040728888858303942cb861b025e037c219812309b61bfa072c1d1025e046c26040dd81ba165c0e8861b025e040c07282c100d62314092843f02610b062cb81d10076040c266852d09ba03a404f82c10e01039606e859703a2186c097810301ca227403584db118b048c28bc76903961e7226dc10300ea125c092813103961bec3b8838701a61dbc26d82fb0a4e0a1428b82be913b07440818497099614ac271888912e613ca444c4cb0a56138c2cb803b0206126409288930e5e04b6462812c8b2f0744097811f09831da43ce84e90c36040c0e8812f0f3a1da40e5806b00ea125c17d850f051e1e4a06ec1d1025e034406e8889024e046c2cb87690f3a072c2604889825e10cc098843f0dff10cc08f803b1126186c081806b099e14a426c80d30dfd10ce07781d10c3604bc01d81030ed21e7439881cb01e601ac36884cd126614b43a384ab08651df63be80ed013e24c23bec93d0e8308fc44c4729834606840a487510832253237bc12f00ea125c43d82fb0a1e0a3c38d46e185fa0bda363c6fb0d821bdc07b8439829210e20e8c61b020604bc151806b099614ac27181d10eea227439587030efa132c29584bd007603bc499896d0e81074609781d110f6186c08182a300d6133429684fb047e1b840d081a30d8d1b86097861b02060a8c03584cb0a5612f439446c7911204bc0e8887b047e034430d8103025e0a8c03584cd0a5a1374265852b097a00ec03681810082000400f802101ce1c9c37086c69113047409781d110f622244ad48db893e1ec2444c23f092e126424f87b1070e18aa43dc8f70e491df644c86f38e26040c37947038e561c4c08186cb01e6127c3b886f382421bec375824d02590a8e0e4895683a3186c097810300ea125c17b82fb0606229c17e82a30eea1dac0e886cf8a1e01aa151c2850026005c30d812f0206072403582a30a1e127c3d1450f899614ac25e89128547186c08181c900d6132c29584bd054604741b0c9130f410a8e30d8103039201ac265852b0a1e131407e86cf0e661b1401182a300a20d8406480f48d9f072430d86cf02421c843d0877d0dad1b3e0e4824b0c36049436787030d821bcc3bec02311f51b3e068861b0206072403584cb0a5612f401d86cf12261c6a367c23f0dd603cc0c386ce8c3704bc15e8103063a0c6c25c87250eea04c43db88a70f3a047409086d9047e1cf438580f30dd504be097803a8b2f13cc3cc811b0e710b0e449878e8583224c37f403b81a2040c03a807300761c541608779023e048c44286fd0f0611344ae809f07c61df418d80d310f60b0a160c0d1007601d40398497058223843c3844912ba1df418a89510efd0b06068803b0eca01d4039849705821df4331877f12ba0bae20c8786801308fc00482eb01d90b0601d87650392040c03584cf0a52145403a84970f0a165c1608285051624ea2cbc07500e60f8c1f3896a80770344081807500e6165c226844907c60ff4227861b038600ec08c811d111223bc0e1810300d6133429684dd00ea1c743d3876d0e0a08fc04f80ed111e0e1c0d383050f49222603a849711121e9c18b8966911301d424b831b062a25443d6403b8c36070c03a80730b2e1124068844d07fa0f8c01d8103092e1cd4477831512a21cda30dc59701a201d4039844d07fa0f8c01d810309e6222439587350e7206fc30d4889807613cc2cb80d100ea01cc22683fd07c6040c08d84e70f2a1e6430dc31b09760b0a110c3190441165e068888509ce00ec0818075092e165c30d87250e7a24f408c811d0e161edc04f888900d61334267852d0a52137428a80ed070e1ec433182fb12961eaa30dc0d10076221427385970206236c20c822100d6133c2948515044201d424b849f0876186c08e87370cc60bec4a787348c3701d424b87ad0cc60bec4a787a68443125c110831f0c35236e395889d823a226624f87708c370c7408e86f88b67198c3d6459789e61e743b4879909831064081875b00d6133c2948515113110ce3b48075092e00840a4800d050a1064494403b81a201d4039803b08922214260843304d6))) (q (q (ReplayFast.packedGroup 6 0x1ac26584cd0a5614b425e84fb034212bc3c3822b034e0a3c36c830705f112be0148457864210fe04b807887cb0fac3dc40e58052126407283e511521da221cc1310f390f9601d87750ea6073c1f242a3914e10fa115c9130f450396071803b128e044424b80e5054601ac179850f0ed5039603e80f680a7007c02940e3870e039407183870076236a072c03b070e00a424c88db01c9038e4888796807700a424b803b0456038c19682fb0ee20a3c3d08023114e1b5c03e8361037a075c0ed87830ec2069c0a584d886c30cb406ec0dd0891038e11587ad01c606f40eb81db03ba1e0c3b087990ee202140a5810f08721e9c174806b099614ac16784bd06c110e618a84c907d61ed2071c32704561eb401484990892115c3c1877101c606fc042844d07c60e6c3d3895d0ec2052c17484c88737021418a88ee81c7043c07143858052228a115c111087206f40eb81db03ba08ac0e887790eb210f43cd422b8872076c0eb81bd00ee0e141c38111092e08ac33182f7114e0bec14283e5087e0cfc22183e3095e0e6c3ae44af863623aa21fc08500fa1b321f2c387022203dc472807d003e0c6c25a422b83b6075c0de876f0efe1d7c04287af087a1e94167879f0046010425e852b09de239c1f2822a887b021418d83eb11dd0e6e0a5844307c60e6c2644439870e0444014849908720c9c224844d089e115c1f180dd0f2e1dbc3bf8263010a06fc13481e90a0e142c294852109e2134c473806b0ebe0c6c4ae87a488730e1c014832708920374219c029064e112422b80790efe1dbc125849b09320254047873704fe1b540db812f834e142206ec49701b900ee01d812f03ba12c43cc412f8052126425880e384ce1e6201dc0e101c600ec09781bd03ae077409687690eb61de403e801f034e23e4027412f864e00a424b8449025e037606e82f6825f00ec1c3802909320396133879681bb0d1403c403b847e00ec072405187c6132201dc23f070e03840718029092e0c6c01d8095064e1dbc07b82f700fa007c03c82fd00a206f447c403b86360e1c24b83270ede1cac07b82f70106007c17e88fb037a070c4b1402980e601d4014808500fa00ec38a86c3114e24bc43d40d189d21e7201dc03b023a046c014807d092e1264068812f0a2e0374136c79d0da2229c274412f81a200ec08e811b005201f40968433025e09b2219c6f5093e0b9645386d684db138c3d8412f805201f401d811d01ee03441c384190f6d04b63cc86d1070e21da07bc7710d960e1c4b240d18076046c014808500ea01cc24b84990892034422b89390c55037611f862a81a300a4042807500e6112401d811d00fa01a622b86cd0f06229c36e403b8052020c03e86c5114e1cdc395803b08321cf201dc029010601d403988ad089100a6068807500e6125c06e80290e3a198c4ae887a8053037401d80d1020601d403980690052046408d811d087e136c03584cd0a5a137407b895d092e03dc33185170c36037e38580df0f3903de382876d0f2a037e04f823f01d900a603480dd01a2040c03a8073092e09b40918121087e04bc01480df0cc603dc09684dd0a5a133403584e5122a08fc375843d0e7904b607480eb013e08fc38040f780e601d406880dd024610fc081812d01ee01aa014c12f04da0484091806901ba03440818075092e126407784330872165c33184e5122a027c11f80ed087a137c39e82c10a5203cc17284af0db2187c01487908b2f1cd425c80f3060910e60778433025e01cc03a80d101ba09b4091843f024201a401d810300da125c03584cd0a5a137427d85970872198c30dc8c9013e03b411f84e888731e5411f8438886704bc039807501a203741368123087e04b4219426d81a2186c097807300ea037421f8131039609b230dc12f01a200ec06e84db00d2040c035861b112604c43638767092e198c20c878c8d8f03743c5461b899a14b427d84dd0206125c30d80eb0a2e08fc360c7950d821e7230dc10300da125c28b85970c361e54360c66309d1186e24b823f0872198c27e45978e7a1e74446823f034603b400381a08a2f1da426ac771024b127c3ba40f189aa01aa034c0dd0076034424b8069023604740e880e5025e03c4331812509fb1064271c49f0f59088638483870e0d04963db8387058103c60c3878a80d30374068810300ea01cc24b812502460484034843f0442138c06f866312ba245411f84e50dd603c2272c70b06321c1a06fc12102460374081873509ca037a271c76d12ba04b221fc43f0392072c3ca895d0f3910fe3b4876d12ba0a8a110c069024a048409180dd01a2040c03a8073092e01ac266852d09ba037c331895d01ee0884073809f11921c2a110c12500d203dc265852b09c6048c0818497047e25cc39840f7899614ac27181230ed21bcc39540df8e0a1db43ca809f126901a606f812f00d203c6110873c80d30374096806901c203bc01d807501e203cc21f8319060a1bbc36a893301ee1d2c0d18021029213660d0892109f910fe17482c0825b239418c877481bf0494091812d01be10d6151851681bf0494091812d01c203bc06e803b0206125c03584cd099e14b429484fb09b210cc21c866301be10d439e40df81be038407781210076040c07880f301a61b6c36089330d8d10e6077873501e203cc37686d3126603dc21c87488867) (ReplayFast.packedGroup 6 0x14b426e803b0052125c128828904fe0ec406d877c80b7098c050800900b6139c03584cd0a5a13ec26e81db01be03ac193844d09620f8c477879481d7076c01d8029047e03b400381a1034e0c9c1b0844d00f210cc1f1808f09620e6c36940df83b60c9c22684b107c623bc3b6405b84c6028424b824d09ea01ac26684cf0a5a14a426e84fb09e2016c07586c10076028c27a8263047e03b400381a1034e0c1406f86990ec5037e131803b047e03b404c802911ce10ec06f40eb80b6098c12684f500d6132c29584bd0836016c1268775057e0bb202dc263049a13d403584cf0a5213c4266852d09f61374265852b097a028415e81d100b608fc3ac85d90871016e232846d081600ec24b849901da03ac31a8007013a03bc21d81a10de208ac0d181a700721b64047805a83a31da43a9824d04c613d403584cb0a56140c05081d105fa119423682bd081600ec16183a388620bca161c0a105861edc21e87b883a3093419287750b720742126c26300120e8c126896100d6132c29584bd07da106e3ca82cf12261e4a1f6c06b099a14b427d84dd064e028401d823f01da03ac00380ef0342068c0d381a50836014603584cb0a56140c0288251123909363b48263064e02840e1824c84c7043c082851704c50e8e1d1800912c2028401d806b099a14b426e84fb07da1d6411f80ed01d6001c07781a10346069c0d2841b8d92241c39f43ed899e14a427884cb0a56140c19388e707c60fac221844f03d209443cd43a3857a028419385970ed2043c12640a18012028409e8385014300243bc810f01421d9217ec44f04a207a2050c00912c201ac266852d09ba00ec014893901da026404f80a0849b01ac266852d09ba132c2958503097a00ec3a987690c7e01041f18001088603b4227824d03d10bce24b843b0d250b963bc849f0f0d028606b86fc801300a400481d301420c4c21f412592020b92050c00903a600a4050810f0a1e22cc285826281470c9419380a3024a0bb624f82c0824b0c8c3ca40a3864e0c8c3d540a18012074c014849904ce00240e980a1005210fa050c0a101460c943cc40a3864e0c940e840a18012074c0148327086a02843b4843908ae13a2050c06b099a14b426e803b092e049411f86cf01da127c3d180a301420bcc46d841b08b90b0624b87a709821dc20e8c7b70ee207444ac4263821e04443cc41ed8052075424c826304e622cc3974009801200a40ea88a2801300ec01484970012025c16083130db624540f6875685830024014849705820a8c3cc42c18012025c01d8029092e044416086db087207b43ca86630dc507b621c8759092e11b42328499057a0fbc205863500f210c4349876903da067c2e942c180121d641908323064e1e5c3ca84f508720a2c1f788ea801300a424b800906260e9c16042e5892e0c4c01483a305ca12e2160c4970582251c3db831d063216cc30f42c186261b6a004c2bf0d861b6c36a810f0d861b6c27a806b092e0fb415e8663001213f444c4009821e01ac266852d0a3a13ec26e803b0eea0b0404b823f0296002417680eb03420bf402680ef0346018436c43ed8076125c23684650932102c30f86c7099a14b426e810f0076125c24c8775047e03b431a80a301420fb422e46db83ae24ba361c32709ea1b0c191861e8d8711b423282bd08161b0c36ac761093e1d8a361c03b092e126436186c787de1d0431a46c3821e01ac266852d09ba00ec3db87750642236c11f80ed0836028c050845c81bf035c06f463f80d6132c29584bd0082000c264461f8f4e127c3d5461b87ca1d8a1c2c1dd0709145e24b85168b2f11b423281bd1169145e1d887308a1f126408282670e61142e24b83b089cb125c17d44df893210c431f44db83a601e226cc49707621cb2269c49707621caa257c46d08ca12ba258c1db12b912be0eb88b4860f125c195802907460b9619e82f6858700a4465403b80760afe014849705470c941d341cb8eda072618a876e825b070c0e6875481c7125c01480e281cb125c071c333074d00ee24b803b01c6039433187a703920a8c0e88799025a041444a412d8f6e04b40e5831d02960fbc26441d18546043c0e842a380fa0b920e8c7b70396125c33187a7063a01ac265852b098a07443c188a70642014c36b41d1854600a43b0822f01b61c220e4c0e30ee1039607180e50f5904b63b082c31109039601d80e30f6e10643b840e3807600a407180e503a2072415f807d025a076422b8884857f039401d80e303a2072421c81cb128e044424b806b099614ac2628307110a1de415f812c80a7069c029430781c60744151c02903a6115a0e4c111060e074c151830703a6127c0e44307892e00a419082f705f30d0403c41c9928e072403584cb0a5613143c384970dea0afe0d3832100a71b8402941d181c600ec17c82bf03a201f409681d50545074601d80e305f20afc24b807705f60a140de8947022201ac26785290a2a242c01d843903a214443ac42bf892e01dc17d8285037a198c4a38111057e01ac03e849f0de90afe24f84cf0a5214544a382bf0f550be6071802905f2115c15142f981ca00ec17c849701c6198c18384af128e044421c81cb00d6133c29484f10bb204f43ac44af827a1e52183c4af01c50be601d80e301ca044411f849f05f201f437a42f98ec6052c0e48497128e)) (q (ReplayFast.packedGroup 6 0x344003812103d903a606e811701d1037e11f80de822f03740688497022e0a8c06e80d103a20a2411086d4857b127c3b042898e7a127c39c422184fe08840878087025a0c6403584cf0a52145424f82d506321e9c145851084431edc1c380ea822f125c3c3849f05461e0a06ac0090d76106435540d181ba0354068875f022e04640f841178ede052c3bf873704d6021c2ef40d181aa01d4039844d08da119408b81191176034208bc0d500ea01cc226846d08ca001c09088bb022d035606a82210ebd038e193809101c6050a110c22f01b61c1a074c76f047e1dfc13f873704d6037a071c46d08ca0b541a382bc81bf126430840d581ba125c236846509360c9c15f83b1012a03a416180df01aa00ac11082c101c5088624b83b101b6088206ac095092e0ec406e812d00121aa406886b30296038c050823f021e0024230846d0936035400a800f013203b4270852709fe06840d181a500be1a9c186823307b205ca06fc23f01ba04b40878497093612640db80df0512069c04085b7070e0ba43b0806b0296140206fc009092e126435980df0d3d0b0e11f8095092e0ec4004849b093211bc3568783070e038c0c881b50e8616dc0d486cd0056017c46782db05be0abc372877b0f020d9431140e9812a125c1d88327025a043c004846d08ca126c35587650ee20c5c1c380e301d200ac160c19105aa06d4203805f067e110a074c0090d56125c1d88771012a1b2c040806b09961334268852b0a5a149c26284dd0a3e03a409f83a9073903a604080ef01d2064400088d1009d0afe1938497074e001e06e827f025a043c02d812f057e08fc16182c1070e1ce404382e900d6133429684dd09f6001c0d2874d03221e3a160c27f08c2125c236849b0932038c309826b05b606441ef87330e4e0b0439d42c388c2125c236849b09321e0c1c380e305b606443bd83df0e861e14160c3d10c650afe025827f0eca1cac07b80ea825f126c24c81b701fa0afc11f82c105860e1c39c812f0dad0b0e24b84990c2616dc13581a70d890b0624b84990e5a1b343c180f3070e166a15fc4970eca1b2c395877101e609ac1c3859c80b7002424b84990d561ab435286b3047e016a15ec40708850a2624d81b7092e126436686d7070e16dc468819101c709ec05040dd81ba01f443d40dd81ba038c14482d5022d038e03e828901c6048416a81d085130a2406ec00901b90a2607182890ebe07c403a84af0f620484271428981c601d4257828903db0af40f6890e857b1d8c117870a8513038c03a84af023204840e8819304fa0144050426d812e098e1918078849b025c115c32500f1074600486bb093e1ae2071c00901b601f407180dd0456074420c822f0ec508861c38221045e1d8206ec0dd0d6108ae3af81f1845e1c1a0f6c22f03a1045e00486a9045e1a82071c0db0ed21d4c11786fa81bb064c3c440d180121aa4350822f0d6101461c3878e800f0684003814b01da1d7c1c38760805301dc13340098012244424c802904ce002201dc1d504cd00260048719022e0024014849700a2034409280dd0076125c33180090e3a002438a8725010a0c7403584cf0a521454190894b09c9037619681db01b9034624b8051001200a4068803b917e00ea068c49700a2198c004871d022e014409680d105c6002439287150e22242418e80850c7d034624b866300120cb4272828f0e361c5438e87110e26008c0428041097a14ac27780d111cd014602880e283a3246438541c98efe0bac3b2405180120c9c0e4805109621c72028c117064e04b40048029092e1c441d380090e26052c38a808500761c84282805083930c9c08b8009092e1c5438f81c30392076c22683e30736042401d83b10e19072608b80090e2a00a424b83a700121c440e1803b0e4210f4391412592c2139c3b2411780121c6408b8029092e0e9c03e80090e4a127c390411780ee00a422b807d01c7002443d40d187d61c8a051c8bd097901f619386da8077045c39040098052002403d803b00fa04f40ee889680fb00ec004808303d900ee00480850106038c01d84d905ca1e0a01dc1250052038c03e81d308ae0344014800900fa074c22b812500f608fc26d832509fa00a401d800901c601ec03e8499092e136c191846108da119424d8181030e0f6c3dc8401092218cc31a840f0c7101f6092800900fa038c13681250012038c041849703920af433180a3093e106416083b10e6d028e24b8029001201ec24c803b024a08fc0718085014601e40f884550c6d072624c84970076049411f80e308da1194205863508761d8c1f287aa8147126424b846d08ca0c8c051840b0c6a10ec30d41258ed2002404184d309aa038e19386db00120214014807b00f2076c3aa80db127d014e461851280130024029813d070a014a02dc26b0c25014e02983130052125c02d875b074e1e6202dc05b047e126401d84970c55037e0d385b681430944144405b80a6002401d802900b6251c05080df063a0c6409280e281d709ac14440e3892e1be206fc49708721edc1d8827f0e7a09ac2ae40a191c21e1a02dc05300b6239418b80e30ee1016e18d81c9060e1dc2029c00900a604f41c2805381d6016c13180a10012139c03584cb0a56131424b80df087210643cb88a70642014c36840eb8ed2037e02d826301420024273806b099a) (ReplayFast.packedGroup 6 0x8fe12884a2800302140e0823f115e12f4000803e89a3071c4734409878607b2202c40908ce1012051c14702ed000e00580030145133e2108130899b07e414144cb84a212920bbc1c1099100160028176898f051c262c1cf02ed130608b80cc897301c4037844c896f0e1c07644b3853611e2258c32d05360bd2257c54f0a6a02dc2b9445b893212721b1c45b06c60f5a255c0fd01f600c402f44a7878604c224fc42900b206da24ac2a9056e006a249c25104e112460b280f687bb10941ee447f877a1172237c20b04aa090200fc105003d11b6241866488c70dec08b4461840e086a22fc35702890a2e18a828a88af120424e444b86f2123221ec03500bd10e621d84a28483067c1204435874a01b41a64433812e0d3220dc317047d105e08d8078813f026c04f87c088170c741f382c48807013418043f9811a017a1f9c24d05050fb61dc83d487cb07d414143e1847221d2067c16501e9032e067800f01950f7e21884a287bb0ac409843db847209ec12584a287b30d5c08b43b1840e08621d4c35703950e8e1068248873b07f422c439582da03da1c9c39703910e4609c827c871f092c074438983fa0a0a1c2c3c7078a006a1bfc35701c90dd606181d086e705b407a4371811601e21b7c03500b90a2e14580a286c3008c042804081470b14051803e868700ac02e433380e201bc224431988be1272188c32507490b9600b80a701520b341f983f908f106c60d882e4860f119c33242fd84b601e2126c1d502460932079c12305f900f606480cf014e03d200fc01f01e600f2182c32f05990bf60ee849485e707041f48451110205da176c1dd08950bae05c81610035097611e825c85d30c8c16642e5861e017a161c33100f10b0600a80ab021205ca15fc2b1084a118c09842bd847a09a412e42a3811e0c3402f429185260a4423c4081810200940d584c685130c5c474424588f60dfa11fc52b113507c629581f08453143429242278a42148a110c52d0441089629684ec801b12dc006422389660032110c4ab001907c6253800c807b020c01e41ed88fa0f6a0e8c481044d072e23f83708393125c1c7414d892e0e420a2c497072504c623e83d8825f11f41f0412d88fa0f72092c47f06e9045e23f836e821f11fc1b941098902089207bc481045103d6240822281d711ec24940e989320912072c4970729013e171804e81c7120443c400980121ae206fc0090d6d037600486b481ab002435640d180121aaa050c0090d4901fe004869e80fb0024351403d8f5200f2035c0a501b101a60e1808704d6078a028c87d0749013e00388930e2e001c0ea849904ce01d412f846d08ca01440fe8449009d014600381d50932099c091889300a1013e20183a30261012e00486ae800f0024003804b0d46062c38b404b800e0024027804b000e125c24d807d00d201ac0c58185036a1e341d8823f092e12643bb878f070e16dc0d2874480d701a411f807d0096001c004806b00fe060c357407f80121ab424b849b09321a9c0da80e880d700240a24069800e0024355818b0ecd016e08c80788097012c0038009009f1ac40c58788809701f413f804b0efe1cdc3b7826b01bd012e03e827f000e126c24c805b0096013c0c281b50392106439e8751034a1422027c10f024a1d943ba872b0632021c0c2877308a2135a025c00700fa09fc02d810f024a126c0ed80d1064e1124227804b00d208fc06a8185014206d4174806b009e01fc39680810d8901fe043807f0d9901ae049849700be0d0c1cf404f80d6132c29584c501ba1cb43a186cd01e600940d4804e81bb234444740d5892e126c24c802d005623d401780f50622166c173859880d31d9439581cb010e21fa025c1db064e112413f8499025e012c050838701ee01a439c823f04d6037202dc009092e126435586ad0d4a016c11f80d504d6076c199861308920376173833f0c1901f6003800901ba01f4003818901a903760c486b481a30cc42584007892e03441d880d1000e037438c872101c6127c39240e381ca0c9c00486a301c60b5403988de81cb1c4400486a308c211b4232849b04f6064416d870f0e360f7c39182d507a21c7420383eb0d150346003871f01ba1c64096871504fe1c34068887b0e32039417480ea81cb0744043810910fd034606e80070e321c4409687150e1a021c08487210a0a01ac265852b0a06254c22780d10e4a114439140d1864e110c1f188d2800f037424b80070f2e03441d881ed022e047407241178f320e1c3c480090d621184236849b03220b6c3c983df0e8e1de424b849b0ed206d40d285d107a21e6a068c00701ba1e5c39880d1122a10e43bc8087020a1d640e0879b022e0fa41c484c9082e053422e41ed8f320e1c08bc4390ef211b4232849b08b2100c3cd845105e503463c487790e62021c3ac81c100121ac4068833303221d1c0a38117089e232c039844d07c605dc277852b0a0607940d28768822f0ccc24b811683a30ccc24b844f022f112403983a681a31cc40828799062e002435883270ef2021c0e0806b099e14a4278876901a2064426b40d18382113c22183e311cd001e24b80070762037400380d1022e0af408b846d08ca126c22c8403093e1ed41f4825509bd045e3b1822f0e16046406d40e9834a16da003c0d101d2001c3af88db0f5a04840f8400781d2)))) (q (q (q (ReplayFast.packedGroup 6 0xeb60b281b486df0eb430184110c090c3609c83b4811f023c186836e8b1b16442c684110b1d17b61bc858a8b23104c20785908bcb15f420985808bb3095425145d3846614822e7c5af033e17920f1c1e312d902261cc84a0805700ac04444258862107a204c427081104be212812e8b9702a40e444f784aa1862127c24f0ca113260ee844883c725c40f1437b86f6072a263c329052a0b32114c3e9098e13dc1148414897712ec162800b09910e76210839c8b93101416a819a89b7136c2a24459812204fa226c86f022d065e0fe822308b204bc193844d03b60b6c0cb45c187de0fa441e45bf901e08bc41a45b98566133a104c20908b916de21181f908b1129e21082b3094d13ee21384fa881305a42044131826214b424a4597812a225a2bcc07300ea11221fdc46908d602ba044c08900bd0ae615c861e86230fec23c410182720402068c039019901fe06a80d100fd07ae40d882f034e1f920a6c311029903460f581a701a115be10681088abb0a3c00d454f8b2e1a0210ac06d042914a60ee844c8a1b03ec08c80ae82af0d7c0e4815702890f1e128850c83db20bc40181a5103507460f68475078a0f1c0e8851f8172006a151c20f0422006a01ac035054514760ed817e8a1b095430e45098a1219b2274c43b0c811376437801b0176072a1d9c3b30af50efe12a860e8777029c054847885fb096417e43ad881e104c3034373893a0cf4215435184660e22132c1d504c90bae24c80f485cf08d413e421d8472091210ac071074d0306103821d0919027604e857d042a092423b82e706ee072c0608117054e0eb2173c48d077d0856175821505ce12cc2e085cf06a21372175c3bb042a092410682050bde0b9c43885fa843b0ddc28681ca842b0bac10a83bb0492081423b821d0a810bae124820d0a99085610a83bf049208141b984db091908561df8249041a0854175848c877f08542e684e9077e0eec124820508ee0872274c249041a13a21e5c3c907950aae155810e85d70bac2f644db86f216fa24cc16102d6006a1dfc4db077e08542e643bf89320e8c124820508ee0dcc10a83bb077e21c42ff44e9842a17e226dc09d042a1a3224cc671042b126410a809d0d05126610a85cb042a0e8c25985f2842b027410a82e70aba19ea10ac21505ce157425985c8842b08541d182e70a9e157429384e70bf9112e1cb84a481d708dc07543c1873219fa1d9c3990af1091e1cc864a842b092423582470492083410a837d07660d5c08d8200877f14740e443b387660d5a17cc33505f10dce0ac821886af03ec07e80310199027604e82e789d2174c124847701cf18340a240ad815a036204ec0e7013a0b9c1ab85f081cf157404e82e706ae039a04ec3a301390d5e106823706e50d260b6812c82e302fc0b881d08657004400a80cc85ff11ac33242e78b6e147c103821b043202c40a98623056e04b20abc32b05e9027604e85f9013a17cc1ab844b0bd9039e2dc84990c0102762db809d0d02039c0ab865b05ce0bfc1b2846082af039c26d829f0aba197417385b90a52135c34b40e786ae19c204ec09d0cf2112c07340ef880e061417040e786ae15ba04ec5b701ce112c32c85cb06a203bc11e820708ba086410d83c102ae0272111c4210811039e07382070432054c2ec829f0a3e04b2073c3570cad02761c5845d069204441df809d01ce22dc111462381f603fc045805e8c3f05bc097461b8a121282309c21301d1184605d810e8c1b0cac1d245df880e10040be84488a9f0e642f8418d84fa063413f44e1823603ea1d6c2490427084c10a801a86af0eb41ab84e10a3b051419585d307490eb615983ac87b710ec1c784a2875b0eb42a784990cfe10c434085c908aa077c0f083db0c950eb62ef8399075a0ddc08b84770a3a03a22a7c5df0af20e64252824b0a9e11dc07445df893216e434345d985ce0bfa24cc4210931174e091820089e31094278455d8732157425245d1830a10122dcc55d07bd16de23e842508b516ce0f0845487870f0c096459d884a04c22cdc399094913b614784ec8b330e6433d421d82b208722cbc3990d11157612582008a9f045c295c3770919087610e852b07ad14b61e3816303d914ae14f80b1021d14a620e869489bb0eec26e452788761282292c46b08ea1002291c32105ed146611385188a4307f413d451f88ea092228ec24b0949018e0198062896705641d84299853212ca20ec3bd0876107228bc03300b9145614a832905e914460b481b48a1f04ac2c4450d8162086a0ddc1f7037513c615884a689331264278432d865a112227ac1f509e9142e24184008a130e643354505886210ec303424f849e18ba281c0b708c1140621b84a289ff104c24544fd816e086a27dc169025d13d60b481ba89e311f424e44ef85a61012175c3790aa50b060b582ea814b02941604435864a10d2172c33105c912de08884b687db10341f6439584660e520d8c08f036113b619082f489d3072423b824889cf120c33444e588ea101a034c20d01d100160d280688007000c00244038542100a271c6770542199a1a1c089068513861ab81c887970f2c00d44df8492099a222c14f02fd110e221807708891376103845c898b0fbc26244db86a20d9a17dc1c905f5136642488410832207208ac11501a5135e21084a689ab067c43644d3886e) (ReplayFast.packedGroup 6 0xc9c03c81db03ba1f1c3e487cf09a2236428380050c19035e3e987d908a2181416d8286815f024c3ec809f07d60f9c3e387db03b6225a04cc0851149020e04f806701061f0c03d8099066e050a04cc0850f96020c13c87c280cf07343df808505161f2a021c2cf0fa21eec04f87c7038e010c3ea80670fb601143e58361097a026405787ce81a7035c3004099813e01143e58085064607742cb807905f20cdc3e1834b013210d43eb40998216106a033c0430faa10643e44053822617fc3df40438f8e1eec16787d100461f6402987db07d21f2426888c1097a010a029c2950f760b3c3e8809f008a1f2c1b084bd11821f2426883e30579011604b80d280830c4c04f8041074a027c19b404183b60774112400b8f8201143e981cd0f7e010408680670f8e002c3e58103010a0f8c02987d7063612ea029c0f10f9e040c03381cd07f601143e98053062a1f541a2840680a703c43e7800b0f96014c04f8085024201e40e687bf021a010404c88b91186099c11e80ed07060852005c00b0fb6027c0eb843f0243002c19387da8207002c3ed8327013e002c3ed8053097201e2078c0670f8e02be0e6860080a7002c3ed806705121f1a005c0670f8e07343df810d008a1f4c02083ef063a002c11781030f9d002e02287d300ce1f1c1f781cd0f7e026404f800b00f6021403c87cb045e0c9419087cf0f9a1f5c3ea827304ba014a005c0450fa60c7403387c707de07343df810d008224b407888a10a36131400582c480cf005403380af010a1f2c08cc1d302fd02be03380af039a1efc08680450fa6010408c87db0f9a062c3ec87bb07ce23ba08cc067002a1472057c0450fa6005418e851d0fb5019e0e6804500ce02bc0ec8119039a1efc0868099013e0c9c03c822d0241046602281cd03c6019a057c045039a027c03381db015e0c4c03c8095012e024c0e187c2815f0734022806703b6078c1f181cd0f7e043402287d300821f340c588ef0f75019e1fd8525080211cc0574045839a1efc02082e9008a019c3e383fd0fb61f643e0810d029624b446a81190f9e061c3e5825103d104660e687bf008a1af435f82e900ce1f1c3e0810d0082052c45c88c302fa026400b800f013e099c11e8213037a0d7c07682290cc60e9c08c414b85d2019c3e3817d013e01ec1314067839a1efc18881cd0f7e08bc3e7804105d20f8c0228103013e019c13687ca80cf019c3dd804505d20f8c02080850c7d040e0ea87cb0f9202144554067839a1efc033809f05d201140e687bf00b61f0c083810307c607540be87cb0f8e1f24042814a80cf1f3c117806582ee1f1a022c04505aa1eea022c06700ca0112033c09900ce073411687be85d3005c174432986c21f42188c10d0f8109ae0c387c684530cbc19487d7070e1f520ffc5fd0fb1078e04f807b112d073604f80da837b0fdc1ff8478832702543e141218126047e02287ba8207024c1314041820601043ed81c504d504663eb84b70fa901061938103037a027c03c87c9037e1f2c08c80410c1d04660ff8446822b0fd41884103838e1f1a069c1d7112d027e04f87cb01a6064c3dd409f8fb2034c3dd805b0f86027c3e381030382021c16a87d307d6048425d40d38fb2027c3e380d301061f0c08c822881a7045404f87c70206047c3e983eb097607343e780d3113e011208fc09f0f8e045416787d10046071c279411580ca047c3eb831b0fa604540aec4bd0089047e04f811f0f8d048604f87c706361f5c08fc1210246057208ac8c1013e1f1c08a83e309a21f2208ac09f0f8e047c3e781150fae0484300411f82461f5c08ac317098e1f5204fc09f04d5021604380850f86016c3dd409f8f9a062c0c187bb0f8a12fc26188d5023e1f3c04f87bf02321f0c00287c8813f1f340c581e30fae102c466809f0229047e20588cd01a7040c08f87bf013e034a205c4bd097e102a0f4c1c503d112fe13580850089078e091811d03c61f0a205c1770f7509ae0c387ca83c7061c0e1c7cb0f761f3c13581c3010612c43e281e3066306943e44187830e1f320f4c45103d10bd603c81d903aa1f243e387cb010a106428a87d4857b0cc416642878fa20a1c205405b80b605de0c587cc80b71f1c0bb809100b60a2603981dd0f9e08bc301405b8f8e0c9c2cb805b0453046c0aec15d0f7d05de16d87d90f8e1f6c114860502ed08a63ec84510a3105de3e282890451052e0a581768517074c0ea82258f8e057611787ce8083010404987ba808305240a983fd0fa61f641f1807b00e20084020828b097e1f5404b82250f9606940ae8289051e0c0c17a41a1837e06940f182bd0341183e3e681830f89183630287c4838f071c3e4411182221f0213cc2790f9914663e5819383261f320f2c1a503c9102e1f382890816146420a44ed860613b22fec3e90bf914561f487c90296134417988c1034a12f43e2851506061f441b087bb0c0b06443e6460381b61efa300c22f0f7d12c60c187cc868b0c743ed80f309620d1419945ff8206036a1d6c42303ee0eb229fc25104aa185a27bc25109ed14ee222819c877f09441df837904aa185226dc4db0a9514be29f852f016e14ea271c4e30d3517f60e7863e8bf705b411144f5884e13d22fcc23708d9139623584e48be30b7c43a459185b6045a144c7c507a21f42029c28900a612da2c7c35d0289)) (q (ReplayFast.packedGroup 6 0x103c0d6413b86f2186a098c3510466174c08d8459020707f40ce819b088a076413d400d868e003405a848d06ee04c405a848d001a129c081809d06ee153409d892b11fa02c41d481cb069e08241e7853f035504ee31684b30b69040e05a848d06ee0cfc006809d007e04a4058854d1256040a094c125087a03fa081c54d094e030431640bf8186013408480b3856a0a9c1514099816605ac0b08098816b0d1c03840b381ea03dc05f82a281330574151810880e3121c02d848c80a707f429082830236099c220817d0b9100fe037806d00e204dc1338098801b00342fd8347007e121c029403f816614c41a38487007e014e24683770206016a01fc0b300a612341bb803f016a092c09d84a4816b01a40064053816a014c24683770207132c1cb81030765014e05a848d1246113c265825103b6128c249831f038a021c094833f111e121c02985710806143a05ac0b3016a001424684a506ee04ee1cb8103048e193205ac03f091902ce00683510ba6046c1a3834b027d003600680b3016a0d1c253848d03e607a205ac00d0166135c15482b706720d2c0d084a7073a10b41a381d503e61232059c00d0446054c1d8400d8a9a00342d1800d09661652006c13b068e081c19f83e3089e030420a848d044e086c1bb80b1016602d410c83a9001a05542a3400d8ad216242c28399001a0d541c540c1840e08641e780c108b904ee0f2813b0b5a11bc2f081ff091a0d1c0f441ff840207e612d8259018907ce1bc85f283cb04ec246837903c904ee09d83b083d317a40ed85ee8277081c09d821a83cb0d1c2f941e3840e11fc060c34f018106de0db81b483b7132c12883ab04e105de1288176820315e41334035806a04020eac5d90bc1073e237863a839b04e404e41c7855a16720e1c3bb0191058e096811706b20d6c0b141c188ea0edc20f819f07b6179a0b1c16f02c6006a0dfc27d049a0ed2068c0a901a104b60968473022d06f60378077069906ee219848f069906e61d98842807f00fc326412b8a6e04ac2c541b78a2e06da08fc8611052106443340458b6e047c02241ad8b120de42b941ab8d0616642524159826612aa09dc4af02b214ba062c339069601e2044c6550112194a05ec0c5017a006a049c13b0125068617e8612832f09542cd41938ba60d440c3c11b110604fa0bbc271024e05da098c0c3026105de22583b4826304c40e541078272041c186416786e206ca04ac86f0395023604a813e80c3023403040f9885201640dc405d80ba03e406380cb01520aba0aec0bf0a3d053e2df87f2809b030c087847702110006026800082970b24292414786be0d7400d414390961704409413188ee0d641ad849906e903860708242825f057c0b3801a824315dc29c80b70aa5047e04a80ec823b0bbc2c741138842065a02ec0f900b9029600780a4822314ec0cd40f181e20272086c1fb026e0a0a028c11d00a1041e1f9839082070f64276837e81e310a422d40ed864e0072041c1630105035e21381f50a21034e218843b0d3902be02681ac808710dc021409f83b205fa04cc1f304fd024e0fd828281170ac40974037806e00cc07f405d811600c402e408585fe0422041c385025901ee21181670375019e098852d070a125430f40658bda19ba001c0030fc21f740d287de80b7160c2bd83790ad9014e2b1856706f215aa022c1f904f5010e20684528083072c16c810e8047048c1d240218a9e128200ec1dd082d002e16e84dc800b094412a85548007000c40b81a90ffd000e0d581a70ff9000600287c7030e000400187ca800b071c0004003837e1f22000c003012a000402d87c3003a1f4c021860f00b61eec02287cb000601ec037809f12da12f426184f911aa1f24002800b0f9d00760e687bf063a0c6c3ed80410fad00060328000801705240d0400180021f1c02287cb000601ec02d87bb096a0074011802100161f42000c1cd0f7e000c029800080cb000c0e687bf00a7041c0c94001808a1f2c0e687bf00b600043dd4045812e000a005c7c5029e000c037805b0f76002c0bf83e30036157414687d507361f4a01fc3790c8d000e01f80650fa6000c02287c70382016c3dd808500a623c43a78361059e1f42029c06700ca1f4c191809f00f2077402987ce80cf1f6c03287d3064600fc00180450f8e016c3dd8085013e02640ff87d90a0e0bd40f482530f9d00fe03287d3000601143e3805b0f7602143e480670fb60b3c3e88023007e12f43ec88c107d21342033c0670fae01143e381cd0c0203cc3e74067808a1f1c0e686010f9e027c18f83170fb61f540ee88d680cb000c02287c700b61eec04287d907d61f2426888c102b9011603287c903b61f6c001808500b61eec3ec845109621f1402284190a0e1f543a784ed0651019604f88d70faa019c03287d280cf027c1314065813e019411587d680cb1f64001805b0f76027c03c83270fb60f9c0e28111073501160df81e480071f2c3ec826b0006027c1f483eb0fb61f4c0eb82c2800709ac02287db013e000c03c87c900ce134446084bd00b6047a001c1cf00b61eec04f807706260194001826d0fa5019602d80830f75011604f804480b71464302805b0fb61f1403287d9010a051c19882f280b7024c04f805b064601e400581db03ba1f1c06987ce80b7024c02d87c3013e1f4c05780d70fb6) (ReplayFast.packedGroup 6 0x11dc1c080b3021d01060f7806e807f0e7c057401f84d2063c13b839f07661fa43de87fb003e1fda00bc1ad043e05b40b281610466120400b83890a42046c020815d0186027401f802904ce014c011801d1222040c16f83e100b6121414c814d023e153c0608162808308cc00b85210712046c0464017835a0594020809d035a05940b0804102ba05ac00b8035028e036a00bc2330082030c0d6816102ba02e400b821f02da120406f83e100b61214027827b00520bb409e8299073e047c0388844809f0f8402d839f009d037e1198041018602e400b8377070205bc13d81270496037c252850102a9037e09d83af0d0d02e60d6804102ca02740d680410582059405c835d006a036e07381c881730104095823308da12040d6816b043e02e4160805b0702022c1e5801702ca0e7c03381af0a9e1ecc419886501b611442348867022a04040a740db85920a4407740af8a9e210a03ac19b07fe0b82027c13b1085010611980170746055a01dc6750b3619ca00bc1ad02ca005c04e81ad002e0b04095818102ca08cc045804107c2016c0db80350076053a01ac35d01b600d2020c1ad002e0b0409581fb03de08cc1c0866508d20104027807905e20512027c1330392048c1734041846606b400b812b070205b4236808b058206041cf8041009e00ec03a807102d101d609d8168809f08cc0d6812b07020e7c0b6846d00ea04cc439858100e2013c14a84d8809f08cc332839f08ce1194234804f054a115c07e80a586120a72027c2f709b10106119839f030d005e0f78041002e013c13640698702016c0dc40178082005c119806908da04141664069835a010400b8499015208cc0b2816d014a05840b5812f030207ec0f7818f09020e0402d80df108a0b9403480af098e0c1407240af859601e42e58123029d01a602d83810cc60e7c006854f023d014632f805100d212342eb80af0b4d01a620684130b5202bc2ed4051891a16ac05785dc809f096c0344041835a005c119816d02c205ac0978933031e120402082e105760c0c185804f093901060d6804100a209340c6404187460102038c07102aa10342cc407182aa10343414041846606b40b0816b002e04bc1c0846d093202a4082887305f603941d984d8802f06b4499818f043e05ac2408017019201c4153804107c2057c1704041835a05ac00b80c906fa01c4240821f031e24cc0af823306ee01020afc2c9098e0a5c242804f08f1010600b80c9054e06040f7818f02be12140e0804108be071c010c00d01a600820e3c39f0912034c2a7886a838b115434841c18536012c23c41b7873e06e20d7c5dd08de190a0d6c23301ea11ac33281ab80ce160a0cbc53d0a8a065c2a1407f839e1752027c00701ba01fc0c0804e834f03d40cc820f02fd0416014887d05cd01f6082807c82c7218c0b1882a808b0114266406f80de0a020d0c87d050504be151812e830f0ecc423417788d20a720b8c17107d20fac41f4171901a0f9c40a416f846a0a0a0b4c8370fea08bc4084163883221a209fc03d01ed01be0378073027d057e1e48405065a0a72080c1dd0201056604f827a82af0a0c0c3827a82770f04343413188ea0a72097c0bd021100a603b84ac8047048c0148022807300e407b40db85de051206cc421074102ae06c80db01561432094c5350a1e157a068c36d01a1044e00b815681770f140e340b586b20aaa005c02f001500e601c803c811701ac06c82110211015e02b84628103016c1c0884480e308cc23b835b06b20baa033c00d0915015e15a82a7017a21bc1bd400d80ae019c006403580da0562006c07101160204006848d06ee10242a68461076202c40a983c3006a05dc2ad408b81160984246855b06ee05da006c00d082215fa047c5c508de189a045c475041e084424a8348811306bc1fc400d801a1602040c05701020ac42ce83c5076e022c0a9800d09e20d0419a808902de023c20883b10b5e141421285b30b9e06842f5408f82a60ec42d886070a0a0702040c0570102019e15980668103153404780b5091a11841d8843107be115411f8257010216841b283010b3d02d610384fd0ad9023e00685f70b4a140c2ba408980ae022427d808f09e90226044805702d213ec04781130366077c00680b50175044e02b8089084e05a410081b50496077c05dc00d04de193c2088650816b13dc208824e8113102402bc00d0bc901061938448801b0cfc00681f7016a108c0448057036a057c4378041017604bc153852b08990226006834b03ee108c0db407b85aa174202bc05700f5019e295816280cb18942e184d50c9100360448129001a10842dc82b3057211cc3088384801b0d1c094808908420034098817102da0742006c33f025211f4210845b001a121c24684db00ca0d2c033800f002e055c02f811304be08ec1df84a30fc620641f481a70352202c41681811001044e1ce8113085a054c09d84a3076209542f141558cfa0e64342413188ea083c1088495099d04a604480c1001a12341bb833f069604a4061813103561a2a098c40f0a9212cc2a8412b846602fa060c347001a05542464089868e01c4246837701120acc0b14089801a01c4060812b081e1074293843b05c60e5c11f837f011104ae2b08251025609c2060c00d026201c406081ab83c61532060c68b026203042a8415580ca))) (q (q (ReplayFast.packedGroup 6 0xa9c005401f83ea04f200ec03301110066159812c802f1a44346840d0d1d001600b83ad000a08dc033801908de152a00cc005046e0e8c0338558802f005c002823700ce0064002820d046e0e3c033802280330f1c0114013802200e2002c005068e005c0098005048a019c2bf855b09a61a42009c3a3003e026416480170bf2019c00980f5019e00641e3825f0ab6150434881e1105900660c08405066601ba009c01f009e0262002c01f000a0834067809c800b007c04c8019075a006400e801f00da02fc00b825f000a004c19f88750cca0ddc234846b090603d441c81530042009401a82a100e100d621c868a804b10ec2dd846f0c41008625283970392142200ec2a901b1004e00f801704be01b4002803500ce01cc009829f051e0a3425184e900420ee41e983e710a610644114013803e005c036801900ce02fc12f8005006a0d2c1428013067e097c039805f094613a400e8021077200ec15083d310420f5c3f38153004900ee32284d50b7900d605f82c9009a016c1c08040804311bc2ed401d887619da00cc019054a01b400c801f006a02ec0108017000a007401d843100fd00ee00b806d0032097c0028021003a02ec08e839f0076216c42783d1079a01a201dc13b085e055200ec0bb04be217c08e801d073e217201ac16501f1008600c806d003e0f2415282c90116142c02640198032005c12f803500760014028816500920082028c0350076005c16a8051037a09b40884049809203d2002c01700090126235803905ae03aa01dc2c9006b006401d804900ae00d4067816508d600e416e80ea806b00ec024801705b600d202bc01700ad012601d8293002e019c036850b02960f1c06783df035d00ee00f80bf009201b403a80f502da022c03d803b010a03aa01dc01f009201d407a8017019e01b404580bf02da01ec08480b102a60ddc002803b060e0a7201ac1bd006a044201dc01900260d3c0a38369007601941f6808e81170f240bb8400810b11a4233829c80f7005c03380d3078e097c03a8851019e138c28081ae80eb11dc098404980da0a6c03a850b00f6012429182f1069901ee1908433037a044203ac01f002e01b402b804d851e013414d84050296100407a8381030a060403a40738c7a11bc2eb407186d60d8c1b3406f83ae080a036c017085a00142514035812e080a012c067078e097c10b80f5100e08141e780250352052401a815b09d611741a981f080af019c06983c7094500e60ce8119033100d601a85c6803f0e8c01c8245002e007c0678477000a019c2ac853901c212941c98586803f00e41a3801f02da160c2c084ff0af9008e1ef86908043019c2218022803f005c010813f008e00e40ce8199003e074c19b40398746015c0428017007200140b2816b004203242ab80a900da112c0e4406d800a097c1cf83b3032e067c413406987aa00742524057874601b400b8021000a097c02b4039804203d401c806880db00841c0406988ea0d2400b80e304be11ac0a0806901d6001402d8809109a1fe442b83d1025101a623586650701015e02d88348043015c010816102d601b4084886f00d101b623b821f039500861d1805706fa005c0b2802080d302f4153811680af03d405980f508ee045c1be81aa80a301cc00f811080832154412841910b100d612086288047034c41c402180ce15641058067000a152c1208558803f01cc0368202803b01c409d4017803a0d1c00b401d8466005c240801d072a1244084847106e5007601081650466005c0498481003a240c0c7804b003d007600b80210466008c0c7827b0506046c00e8259066d0076010815302da00d400b82330042008c0c7827b0506024c014801d00f5008e0108233043e008c13d82830236137c0ec819a806b15fc2c083ed0af9008e00b823303de008c02081be8047008400b816d02ca08cc01181df048a0ddc0a9833d0b06014424440238042005c119818103be0ddc122802309dd008600b82330902198423b847108d611d410780570042070c02380350466067201ac017046600d40348277037d01a60f7827d008304d419b40358466005c240866108ea11dc107805708d611c401081c3008e07bc0ef81a704661984235866505a60ddc2928023885a12340e240218126240c0fa801f8272127407e830f0955005e11981ad02ca05b40b58017021215bc2358665003e0cfc0fe8389032604dc05f805300be040c16f805b108a03040f585cc803f08cc00b810908d619940d6816502d60a8c23a847108ee15bc0b08481008200a4037809f003e02fc1c0805b006a066c16a862301fe127415280a4803f010411980170ade06b4084816b054601bc011846b0cca11dc034829501ca055c4998021003d01a611980170ade055c11981ad02d6005c2b7810905460104014802308d6199423b818f01160e0403482e109da0392045c0b5086501be014847508d60b242ef40418466005c045810908d619940d6816502d60a8c23b8041017e0e0402d806f052a0b1c01a828102660e9407281b8806b07bc0fd8079006a06da037c38104f60604057404f88ea11ac1648525064e177a020c233002e022c084846b0cca06b40b582a308ee0584020804f00de05fc0e5808c815f063c17082a7011b016c0a7406f88ea11ac16484e50bbe06040d0404f8466005c084846b0cca) (ReplayFast.packedGroup 5 0xf8416f846d001e0024088401383560cd41f082df08da00a413d81b1003a004a007c3e5001e0434255400f83560034002827d000e087400b82bf08da000c1f080fb06ae0064007809f0072040416b801f809a15fa001c00303550056002854c800f001c00a401b89ce06aa00cc005065600360d5837d07c1002613b800c800f001c24d81f50369001e003818f03220a0c13d810d01da007a003c04b0012001c0fa8497093e148a004c497034609a413a80fd04e6060c01d805500b2035444588ff095203cc0048019089e148c0f3831701b9006613484c90626224200ac0150719005e078801588f606aa008c03702e5003608d8264801708fc265831f04a2081c1378271076208c40438050800708e400181f90a41000e029810303fa002c0ca82df0005002e005800d030a0b5419c804d0a521482006c0670d1d002e23685f10205000e0c5800303120a0c048827b03b2046c0228079067621f40e680288007000c005818903160014006817d05b60044141813505f10046141812507c2004409982f8802300d4024400d8006002c0c4818b000a06140be817b001a00ac07f8011000605ec005818b000a0f8400a86e70dd21272008c1850312062c002800b000605f40bd800d08560b6c1e1400d802e0084083801107c60f8413d828309c200340b38313008e0b2c020805b0fda200c3f9883b004e026c00c8285058a144c11081491035006600d8113007d005e1a181b280230f843f78011002b008401a401187c2041c0108080800705d41f080110006035c00b80670d1e00542c9401183160062001c067002206240c5818507c2000c19f80170a96201441881a5103d000e0088189031606141f0802b0006005c00cc0190a41000e001854a803300940bc818b0712046c0624011804a05e40058189031600140c283e10022019c13d828305a21a3c08d809100f2006401680330242013c19387ef07ce1fc2016c1ed0a9500960c4818b02b10086092802f0129002e0c4818b0506002c01680b1031200140c283e1004200f405480d1019a031c09683590266006c0bd8179049206cc0628057000600942c6892b0c6100f60c5802d030a164401e8133020e0f8401983e101b6019c01f400b805a001423b8151014e130401680a7019a002c063405780ce173200bc58d002d005621783bd07e1004600a801080a3042c051404f8fd603dc090404d82e2050a024c05b0fd9010603580ad015500961b78024807701f4050403580ce0482012c025000a17d2007c015001e05ca019c377020e016a018c6df00c2018c0ce40258c161034304402388ca0c62008c01101050086018805c8017)) (q (ReplayFast.packedGroup 2 0x60d580150012001c29980b70cd2119c002800d0196035c1ee8541006200042b24009801a15b2001c0030b01001e0d583e10cca003c09c82df08da000c0028023001206ec00382bf061e03fc00c8011007100260d583e10cca008c23582d308da01dc193800901d2004c07f801902fe007a004c1ab00ee) (ReplayFast.packedGroup 0 0x4002854d04a210e400540018ab606ac11c8003003615fc00080430af9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17784 : (runProg 6 (evenMask 217) (s17784,get4 s17784 0) p17784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h85 h91 h94 h100 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u3 := (R (R (R (R Z4013 u12 12) u43 43) u76 76) u107 107)
  have u67 := (R (R (R (R Z4014 u12 12) u43 43) u76 76) u107 107)
  have u5 := (R (R (R (R Z4015 u12 12) u43 43) u76 76) u107 107)
  have u69 := (R (R (R (R Z4016 u12 12) u43 43) u76 76) u107 107)
  have u27 := (R (R (R (R (R Z4804 u12 12) u43 43) u76 76) u91 91) u107 107)
  have u53 := (R (R (R (R (R Z4872 u12 12) u43 43) u76 76) u107 107) u117 117)
  have u63 := (R (R (R (R (R Z4875 u12 12) u43 43) u76 76) u107 107) u127 127)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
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
  have good : Claims4 f s17784 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7522 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1228,(R Z2660 u116 116),Z5400⟩,⟨(R u7 Z337 7),(R Z1657 u128 128),(R u126 (R u121 Z2998 121) 126),(R (R Z5794 u43 43) u107 107)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3524,Z6200⟩,⟨(R u84 Z997 84),(R (R Z2291 u76 76) u107 107),(R (R (R (R Z4873 u12 12) u43 43) u76 76) u107 107),Z6520⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7652 u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1328,(R u126 Z2809 126),Z5537⟩,⟨(R u1 Z404 1),Z1729,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z5964⟩,⟨(R u71 Z749 71),(R u104 (R u71 Z2007 71) 104),Z3756,(R Z6284 u77 77)⟩,⟨(R Z1044 u5 5),(R (R Z2450 u107 107) u127 127),(R (R Z5012 u43 43) u107 107),Z6620⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z7756 u28 28),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2858,Z5579⟩,⟨Z484,(R (R Z1788 u3 3) u36 36),Z3353,Z6036⟩,⟨(R Z807 u76 76),(R u104 (R u100 Z2069 100) 104),(R (R (R (R Z4775 u12 12) u43 43) u76 76) u107 107),(R Z6356 u85 85)⟩,⟨(R u7 Z1135 7),(R u57 (R u53 Z2525 53) 57),Z5270,(R Z6885 u77 77)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7837,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1602 u91 91) u127 127),(R u121 Z2950 121),Z5740⟩,⟨Z609,(R (R u100 Z1868 100) u116 116),Z3446,Z6116⟩,⟨(R u84 Z892 84),Z2136,(R (R Z4833 u12 12) u76 76),Z6440⟩,⟨Z1197,(R Z2612 u116 116),Z5330,(R Z6990 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7535,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1242 57),(R Z2664 u116 116),Z5410⟩,⟨(R u71 Z361 71),(R u1 Z1666 1),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R Z5800 u43 43) u107 107)⟩,⟨(R u7 Z713 7),Z1960,Z3548,Z6224⟩,⟨(R u84 Z1002 84),Z2313,(R (R Z4883 u12 12) u76 76),(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7682 u85 85),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1340 u94 94),(R u126 Z2818 126),Z5549⟩,⟨(R u65 Z422 65),(R u100 Z1741 100),Z3318,Z5980⟩,⟨Z761,(R u71 Z2016 71),Z3854,Z6300⟩,⟨Z1082,Z2454,Z5049,(R Z6648 u116 116)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z7767 u28 28),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R Z2875 u117 117) u127 127),Z5611⟩,⟨(R Z488 u76 76),(R u100 Z1794 100),Z3376,Z6052⟩,⟨(R u1 Z817 1),(R u104 (R u100 Z2074 100) 104),(R (R Z4779 u12 12) u76 76),Z6376⟩,⟨(R u7 Z1143 7),(R u121 Z2547 121),(R (R Z5277 u43 43) u107 107),(R Z6889 u85 85)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7851 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1606,(R u121 Z2956 121),Z5750⟩,⟨(R Z621 u5 5),(R u53 Z1885 53),Z3472,(R Z6132 u28 28)⟩,⟨(R u84 Z903 84),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4853 u12 12) u76 76),(R Z6460 u85 85)⟩,⟨(R Z1207 u20 20),Z2620,Z5342,(R Z7034 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7594 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1271 121),Z2671,(R (R Z5512 u43 43) u107 107)⟩,⟨(R u71 Z365 71),(R u65 Z1694 65),(R (R Z3119 u116 116) u128 128),(R (R Z5814 u43 43) u107 107)⟩,⟨(R u7 Z720 7),(R Z1975 u110 110),Z3642,(R Z6244 u77 77)⟩,⟨(R u84 Z1010 84),(R (R Z2345 u77 77) u110 110),(R (R Z4895 u12 12) u76 76),(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7695 u28 28) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u63 (R u53 Z2827 53) 63),(R (R Z5557 u43 43) u107 107)⟩,⟨Z440,(R u100 Z1750 100),Z3322,Z5996⟩,⟨Z782,(R u71 Z2022 71),(R (R Z4738 u12 12) u76 76),Z6316⟩,⟨Z1118,(R u104 Z2489 104),Z5205,Z6672⟩⟩,⟨⟨⟨(R Z269 u5 5),Z7775,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u63 (R u27 Z1560 27) 63),Z2885,(R (R Z5622 u43 43) u107 107)⟩,⟨Z493,(R u100 Z1848 100),Z3386,Z6068⟩,⟨(R u65 Z851 65),(R u57 Z2089 57),(R (R Z4794 u12 12) u76 76),Z6400⟩,⟨(R u7 Z1149 7),Z2576,Z5286,Z6893⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2960 121),(R (R Z5759 u43 43) u107 107)⟩,⟨Z653,Z1908,Z3501,Z6168⟩,⟨Z910,(R Z2185 u110 110),(R (R Z4861 u12 12) u76 76),(R Z6484 u85 85)⟩,⟨(R u84 Z1215 84),(R (R Z2635 u59 59) u179 179),(R (R Z5382 u43 43) u107 107),(R Z7136 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7643 u28 28) u85 85),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u53 Z2735 53),Z5516⟩,⟨Z387,(R u65 Z1703 65),(R u126 (R u121 Z3157 121) 126),Z5854⟩,⟨(R u71 Z736 71),(R u7 Z1993 7),Z3649,(R Z6260 u77 77)⟩,⟨(R (R u84 Z1020 84) u116 116),(R u63 Z2404 63),Z4968,Z6592⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7740 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1438 84),Z2831,Z5564⟩,⟨Z472,Z1758,Z3326,Z6020⟩,⟨Z800,(R u104 (R u100 Z2062 100) 104),(R (R Z4749 u12 12) u76 76),Z6340⟩,⟨(R (R Z1127 u85 85) u94 94),(R u57 Z2509 57),Z5239,(R Z6712 u116 116)⟩⟩,⟨⟨⟨Z293,Z7793,Z293,Z293⟩,Z1581,(R (R Z2926 u116 116) u128 128),(R (R Z5718 u43 43) u107 107)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u104 (R u100 Z1855 100) 104),Z3425,Z6100⟩,⟨Z882,(R u121 Z2117 121),(R (R Z4824 u12 12) u76 76),Z6416⟩,⟨(R u71 Z1172 71),(R Z2607 u116 116),Z5304,(R Z6899 u116 116)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1649,(R u121 Z2964 121),(R (R Z5789 u43 43) u107 107)⟩,⟨Z689,(R (R Z1922 u69 69) u117 117),Z3517,Z6184⟩,⟨(R u84 Z944 84),Z2254,(R (R (R (R Z4868 u12 12) u43 43) u76 76) u107 107),Z6500⟩,⟨Z1223,Z2656,(R (R Z5388 u43 43) u107 107),Z7457⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7527 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1232,(R Z2661 u116 116),Z5403⟩,⟨(R u7 Z339 7),(R (R Z1658 u94 94) u128 128),(R u121 Z3046 121),(R (R Z5796 u43 43) u107 107)⟩,⟨Z705,(R u104 Z1951 104),Z3545,Z6204⟩,⟨(R u84 Z998 84),Z2295,(R (R (R (R Z4874 u12 12) u43 43) u76 76) u107 107),Z6524⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7653 u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1336 u94 94),(R u126 Z2813 126),Z5543⟩,⟨(R u1 Z405 1),(R Z1734 u36 36),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z5968 u77 77)⟩,⟨(R u71 Z751 71),(R u104 (R u71 Z2010 71) 104),Z3799,(R (R Z6288 u77 77) u116 116)⟩,⟨Z1076,(R Z2451 u127 127),(R (R Z5023 u43 43) u107 107),Z6628⟩⟩,⟨⟨⟨(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R Z7763 u28 28),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z2872 u117 117) u127 127),Z5584⟩,⟨Z485,(R (R (R Z1790 u3 3) u36 36) u43 43),Z3357,(R Z6040 u77 77)⟩,⟨(R Z809 u76 76),(R u104 Z2070 104),(R (R Z4776 u12 12) u76 76),Z6360⟩,⟨(R u7 Z1137 7),(R u121 Z2535 121),Z5271,Z6886⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7838 u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1603 u127 127),(R u121 Z2951 121),Z5741⟩,⟨Z615,Z1871,Z3469,Z6120⟩,⟨(R u84 Z894 84),Z2145,(R (R Z4849 u12 12) u76 76),Z6448⟩,⟨(R Z1203 u20 20),Z2613,Z5333,(R Z6992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7588 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2665,Z5415⟩,⟨(R u71 Z362 71),(R u1 Z1672 1),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R Z5802 u43 43) u107 107)⟩,⟨(R u7 Z714 7),(R u104 Z1962 104),Z3550,Z6232⟩,⟨(R u84 Z1004 84),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4884 u12 12) u76 76),(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7683 u85 85) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1352 27),(R Z2821 u117 117),(R (R Z5551 u43 43) u107 107)⟩,⟨(R u65 Z427 65),Z1743,Z3319,(R Z5984 u85 85)⟩,⟨Z774,(R u71 Z2018 71),Z3866,(R Z6304 u85 85)⟩,⟨Z1088,Z2461,Z5054,Z6652⟩⟩,⟨⟨⟨Z247,(R (R Z7768 u28 28) u116 116),Z247,Z247⟩,Z1553,(R Z2876 u127 127),(R (R Z5617 u43 43) u107 107)⟩,⟨(R Z489 u76 76),(R u100 Z1797 100),Z3382,(R Z6056 u85 85)⟩,⟨(R u1 Z823 1),(R u104 (R u100 Z2075 100) 104),(R (R Z4782 u12 12) u76 76),Z6380⟩,⟨(R u7 Z1145 7),(R u121 Z2548 121),(R (R Z5278 u43 43) u107 107),Z6890⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7852 u116 116),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1614,(R u121 Z2957 121),(R (R Z5753 u43 43) u107 107)⟩,⟨(R Z623 u5 5),(R u53 Z1888 53),Z3488,Z6136⟩,⟨(R u84 Z904 84),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z4857 u12 12) u76 76),(R Z6464 u85 85)⟩,⟨(R Z1208 u20 20),Z2623,Z5347,(R Z7130 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7595 u28 28) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1279 121),Z2677,Z5513⟩,⟨(R u104 (R u71 Z367 71) 104),(R u65 Z1695 65),(R Z3120 u128 128),Z5829⟩,⟨(R u7 Z722 7),Z1977,Z3644,(R (R Z6248 u77 77) u85 85)⟩,⟨(R u84 Z1013 84),(R (R Z2346 u77 77) u110 110),(R (R Z4901 u12 12) u76 76),Z6572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7727,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1431 84),(R u53 Z2828 53),Z5560⟩,⟨Z446,(R u100 Z1752 100),Z3323,Z6004⟩,⟨Z787,(R u71 Z2023 71),(R (R (R (R Z4742 u12 12) u43 43) u76 76) u107 107),Z6320⟩,⟨(R (R Z1123 u85 85) u94 94),(R u104 Z2498 104),Z5222,Z6692⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7776,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u63 Z1563 63),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5626⟩,⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R u104 (R u100 Z1849 100) 104),Z3388,Z6076⟩,⟨Z864,(R u57 Z2093 57),(R (R Z4797 u12 12) u76 76),(R Z6404 u85 85)⟩,⟨(R u71 Z1161 71),(R (R (R Z2581 u54 54) u58 58) u178 178),Z5287,Z6894⟩⟩,⟨⟨(R u71 Z330 71),Z1637,(R u121 Z2961 121),Z5763⟩,⟨Z654,(R Z1919 u69 69),Z3503,(R Z6172 u77 77)⟩,⟨Z915,(R Z2187 u110 110),(R (R Z4862 u12 12) u76 76),(R (R Z6488 u85 85) u116 116)⟩,⟨Z1217,Z2651,(R (R Z5383 u43 43) u107 107),(R Z7253 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z7648 u28 28) u85 85),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u53 Z2738 53),Z5518⟩,⟨(R u1 Z389 1),(R u65 Z1704 65),(R u126 Z3197 126),Z5855⟩,⟨(R u71 Z739 71),(R u7 Z1995 7),Z3651,(R Z6264 u77 77)⟩,⟨(R (R u84 Z1021 84) u116 116),(R u63 Z2415 63),Z4971,(R Z6596 u116 116)⟩⟩,⟨⟨⟨Z141,(R Z7750 u28 28),Z141,Z141⟩,(R (R Z1443 u76 76) u91 91),(R u63 (R u53 Z2836 53) 63),Z5574⟩,⟨Z473,Z1763,Z3328,Z6028⟩,⟨Z804,(R u104 Z2064 104),(R (R Z4768 u12 12) u76 76),(R Z6344 u116 116)⟩,⟨(R Z1128 u94 94),(R u57 (R u53 Z2512 53) 57),Z5263,Z6713⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7794 u116 116),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1582,(R u57 Z2945 57),(R (R Z5723 u43 43) u107 107)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u104 (R u100 Z1857 100) 104),Z3427,Z6104⟩,⟨(R Z885 u20 20),(R u121 Z2119 121),(R (R (R (R Z4829 u12 12) u43 43) u76 76) u107 107),Z6420⟩,⟨(R u71 Z1174 71),(R Z2608 u116 116),Z5305,Z6900⟩⟩,⟨⟨Z334,(R (R Z1654 u94 94) u128 128),(R u126 (R u121 Z2992 121) 126),(R (R Z5790 u43 43) u107 107)⟩,⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z1923 u69 69) u117 117),Z3519,(R Z6188 u85 85)⟩,⟨(R u84 Z947 84),(R u100 Z2279 100),(R (R (R (R Z4869 u12 12) u43 43) u76 76) u107 107),Z6504⟩,⟨(R u84 Z1225 84),Z2657,Z5390,(R Z7486 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7529 u28 28) u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1235,(R Z2662 u116 116),Z5405⟩,⟨(R u7 Z340 7),Z1659,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z5797 u43 43) u107 107)⟩,⟨(R u7 Z707 7),(R u104 Z1954 104),Z3546,Z6208⟩,⟨(R u84 Z999 84),Z2308,(R (R Z4877 u12 12) u76 76),(R Z6528 u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7656 u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1337 u94 94),(R u126 Z2815 126),Z5545⟩,⟨(R u65 Z415 65),(R u100 Z1739 100),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z5972⟩,⟨(R Z754 u77 77),(R u104 (R u71 Z2012 71) 104),Z3800,(R Z6292 u77 77)⟩,⟨Z1077,(R (R Z2452 u107 107) u127 127),(R (R Z5026 u43 43) u107 107),Z6632⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),(R (R Z7764 u28 28) u116 116),(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36)⟩,(R (R Z1495 u85 85) u94 94),(R (R Z2873 u117 117) u127 127),Z5606⟩,⟨Z486,(R (R Z1791 u3 3) u43 43),Z3372,Z6044⟩,⟨(R Z810 u76 76),(R u104 Z2072 104),(R (R Z4777 u12 12) u76 76),(R Z6364 u28 28)⟩,⟨(R u7 Z1139 7),(R u121 Z2541 121),Z5274,Z6887⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7849 u116 116),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1604 u91 91) u127 127),(R u121 Z2954 121),Z5744⟩,⟨Z618,(R u53 Z1874 53),Z3470,Z6128⟩,⟨(R u84 Z901 84),Z2151,(R (R (R (R Z4850 u12 12) u43 43) u76 76) u107 107),(R Z6452 u85 85)⟩,⟨(R Z1205 u20 20),Z2617,Z5335,(R Z6997 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7590 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u121 Z1268 121),Z2667,Z5510⟩,⟨(R u71 Z363 71),(R u65 Z1689 65),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R Z5805 u43 43) u107 107)⟩,⟨(R u7 Z716 7),(R u104 Z1963 104),Z3613,(R Z6236 u77 77)⟩,⟨(R u84 Z1007 84),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4889 u12 12) u76 76),(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7688 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z1353 27),Z2825,(R (R Z5553 u43 43) u107 107)⟩,⟨(R u65 Z428 65),Z1744,Z3320,Z5988⟩,⟨(R Z779 u12 12),(R u71 Z2019 71),Z3868,Z6308⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z5198,Z6664⟩⟩,⟨⟨⟨Z267,Z7772,Z267,Z267⟩,(R u27 Z1554 27),(R (R Z2877 u117 117) u127 127),(R (R Z5618 u43 43) u107 107)⟩,⟨(R Z490 u76 76),(R (R Z1817 u67 67) u107 107),Z3384,Z6060⟩,⟨(R u1 Z825 1),(R u104 Z2080 104),(R (R (R (R Z4790 u12 12) u43 43) u76 76) u107 107),Z6392⟩,⟨(R u7 Z1146 7),Z2563,(R (R Z5283 u43 43) u107 107),(R Z6891 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z2958 121),(R (R Z5754 u43 43) u107 107)⟩,⟨(R Z625 u5 5),(R Z1893 u5 5),Z3489,Z6144⟩,⟨(R u84 Z905 84),Z2171,(R (R (R (R Z4859 u12 12) u43 43) u76 76) u107 107),(R Z6468 u85 85)⟩,⟨Z1212,Z2629,(R (R Z5373 u43 43) u107 107),(R Z7133 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7596 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1280 121),(R (R Z2689 u20 20) u36 36),Z5514⟩,⟨(R u104 (R u71 Z369 71) 104),(R u65 Z1698 65),(R (R Z3123 u116 116) u128 128),Z5845⟩,⟨(R u7 Z723 7),(R u7 Z1990 7),Z3645,(R Z6252 u77 77)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2347 u77 77),(R (R Z4928 u43 43) u107 107),Z6576⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7737 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1433,(R u53 Z2829 53),Z5561⟩,⟨Z457,(R u100 Z1753 100),Z3324,Z6008⟩,⟨Z794,(R u104 (R u100 Z2057 100) 104),(R (R Z4745 u12 12) u76 76),Z6324⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R Z2503 u110 110) u128 128),(R (R Z5226 u43 43) u107 107),(R Z6704 u116 116)⟩⟩,⟨⟨⟨Z287,Z7783,Z287,Z287⟩,(R u63 (R u27 Z1566 27) 63),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z5632⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R u104 (R u100 Z1851 100) 104),Z3390,Z6080⟩,⟨Z869,(R u57 Z2100 57),(R (R Z4813 u12 12) u76 76),Z6408⟩,⟨(R u71 Z1163 71),(R (R (R Z2582 u54 54) u58 58) u178 178),Z5300,Z6895⟩⟩,⟨⟨(R u71 Z331 71),Z1638,(R u121 Z2962 121),Z5769⟩,⟨Z657,(R (R Z1920 u69 69) u117 117),Z3505,Z6176⟩,⟨Z917,(R Z2188 u110 110),(R (R Z4865 u12 12) u76 76),(R Z6492 u85 85)⟩,⟨(R u84 Z1219 84),Z2652,(R (R Z5384 u43 43) u107 107),(R Z7254 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7649 u28 28) u85 85),Z35,Z35⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),Z5519⟩,⟨(R u1 Z392 1),Z1706,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z5866⟩,⟨(R u71 Z740 71),(R u7 Z1996 7),Z3663,(R Z6268 u77 77)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z2423 u43 43),Z4983,Z6600⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z7752 u28 28) u116 116),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,Z1447,(R u63 (R u53 Z2839 53) 63),Z5575⟩,⟨Z476,Z1765,Z3351,Z6030⟩,⟨(R Z805 u76 76),(R u104 (R u100 Z2067 100) 104),(R (R Z4770 u12 12) u76 76),Z6348⟩,⟨Z1129,(R u57 (R u53 Z2518 53) 57),Z5266,(R Z6881 u116 116)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7795,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1600 u91 91),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5736⟩,⟨Z605,(R u100 Z1859 100),Z3443,(R Z6108 u77 77)⟩,⟨(R Z887 u20 20),(R u121 Z2126 121),(R (R Z4830 u12 12) u76 76),Z6424⟩,⟨(R u71 Z1175 71),(R Z2610 u116 116),Z5310,(R Z6957 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1655 u94 94) u128 128),(R u126 (R u121 Z2996 121) 126),(R (R Z5791 u43 43) u107 107)⟩,⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z1924,Z3521,Z6192⟩,⟨(R u84 Z950 84),(R u100 Z2282 100),(R (R (R (R Z4870 u12 12) u43 43) u76 76) u107 107),Z6508⟩,⟨(R u84 Z1226 84),Z2658,Z5392,(R (R Z7510 u85 85) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7531,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2663 u116 116),Z5409⟩,⟨(R u7 Z342 7),(R u1 Z1663 1),Z3071,(R (R Z5799 u43 43) u107 107)⟩,⟨(R u7 Z710 7),Z1957,Z3547,Z6212⟩,⟨(R u84 Z1001 84),Z2310,(R (R Z4881 u12 12) u76 76),Z6532⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7657 u85 85),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1339 u94 94),(R u126 Z2816 126),Z5548⟩,⟨(R u65 Z421 65),(R u100 Z1740 100),Z3317,Z5976⟩,⟨Z758,(R u104 (R u71 Z2013 71) 104),Z3823,Z6296⟩,⟨Z1079,(R (R Z2453 u107 107) u127 127),Z5045,Z6644⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z7766 u28 28) u116 116),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z2874 u117 117),(R (R Z5608 u43 43) u107 107)⟩,⟨(R Z487 u76 76),(R u100 Z1792 100),Z3373,Z6048⟩,⟨(R u1 Z814 1),(R u104 (R u100 Z2073 100) 104),(R (R Z4778 u12 12) u76 76),Z6368⟩,⟨(R u7 Z1141 7),(R u121 Z2542 121),Z5275,Z6888⟩⟩,⟨⟨⟨(R u7 Z315 7),Z7850,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1605 u91 91) u127 127),(R u121 Z2955 121),Z5745⟩,⟨(R Z620 u5 5),(R u53 Z1879 53),Z3471,(R Z6130 u28 28)⟩,⟨(R u84 Z902 84),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z4852 u12 12) u76 76),(R (R Z6456 u28 28) u85 85)⟩,⟨Z1206,Z2619,Z5337,Z7001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7593 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1270 121),Z2668,Z5511⟩,⟨(R u104 (R u71 Z364 71) 104),(R u65 Z1692 65),(R (R Z3118 u116 116) u128 128),(R (R Z5809 u43 43) u107 107)⟩,⟨(R u7 Z719 7),(R u104 Z1966 104),Z3632,(R Z6240 u77 77)⟩,⟨(R u84 Z1008 84),(R (R Z2344 u77 77) u110 110),(R (R Z4891 u12 12) u76 76),(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7693 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1358 27),(R u53 Z2826 53),(R (R Z5556 u43 43) u107 107)⟩,⟨(R Z436 u77 77),(R u100 Z1749 100),Z3321,(R Z5992 u28 28)⟩,⟨(R Z780 u12 12),(R u71 Z2021 71),(R (R Z4734 u12 12) u76 76),(R Z6312 u28 28)⟩,⟨Z1114,(R (R (R Z2477 u46 46) u64 64) u176 176),Z5203,(R Z6668 u116 116)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z7773,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u63 Z1557 63),Z2878,(R (R Z5620 u43 43) u107 107)⟩,⟨(R Z492 u76 76),(R u104 (R u100 Z1845 100) 104),Z3385,(R Z6064 u28 28)⟩,⟨(R u65 Z840 65),Z2083,(R (R Z4793 u12 12) u76 76),(R Z6396 u116 116)⟩,⟨(R u7 Z1148 7),Z2564,Z5285,Z6892⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2959 121),(R (R Z5756 u43 43) u107 107)⟩,⟨Z652,Z1902,Z3498,Z6148⟩,⟨(R u84 Z906 84),(R Z2183 u110 110),(R (R Z4860 u12 12) u76 76),(R Z6472 u85 85)⟩,⟨(R u84 Z1213 84),Z2632,Z5375,(R (R Z7135 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7641 u85 85) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1288,(R u53 Z2731 53),Z5515⟩,⟨(R u104 (R u71 Z370 71) 104),(R u65 Z1701 65),(R u126 (R u121 Z3156 121) 126),Z5850⟩,⟨(R u7 Z725 7),(R u7 Z1992 7),Z3647,(R (R Z6256 u28 28) u77 77)⟩,⟨(R (R u84 Z1019 84) u116 116),Z2401,Z4934,Z6580⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7738 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1435 84),(R u63 Z2830 63),Z5563⟩,⟨Z459,(R u100 Z1754 100),Z3325,Z6016⟩,⟨Z798,(R u104 (R u100 Z2061 100) 104),(R (R Z4746 u12 12) u76 76),Z6328⟩,⟨(R (R Z1126 u85 85) u94 94),Z2507,Z5227,Z6708⟩⟩,⟨⟨⟨Z290,(R Z7792 u116 116),Z290,Z290⟩,(R u63 (R u27 Z1571 27) 63),(R u104 Z2914 104),(R (R Z5708 u43 43) u107 107)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u100 Z1853 100),Z3422,Z6092⟩,⟨Z881,(R u121 Z2115 121),(R (R (R (R Z4817 u12 12) u43 43) u76 76) u107 107),(R Z6412 u28 28)⟩,⟨(R u71 Z1165 71),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5301,Z6898⟩⟩,⟨⟨(R u71 Z332 71),Z1640,(R u121 Z2963 121),Z5781⟩,⟨Z663,(R (R Z1921 u69 69) u117 117),Z3506,Z6180⟩,⟨(R (R Z940 u3 3) u20 20),Z2242,(R (R Z4866 u12 12) u76 76),(R Z6496 u28 28)⟩,⟨(R u84 Z1221 84),Z2655,(R (R Z5387 u43 43) u107 107),(R (R Z7395 u77 77) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7650 u28 28) u85 85) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1322,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),Z5534⟩,⟨(R u1 Z398 1),Z1712,(R u63 Z3231 63),Z5956⟩,⟨(R u71 Z748 71),(R u7 Z1997 7),Z3754,(R Z6272 u77 77)⟩,⟨(R u53 Z1032 53),(R (R Z2448 u107 107) u127 127),(R (R Z5003 u43 43) u107 107),Z6608⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R Z7753 u28 28),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,Z1461,(R u63 (R u53 Z2840 53) 63),Z5578⟩,⟨Z483,(R (R (R Z1787 u3 3) u36 36) u43 43),Z3352,Z6032⟩,⟨(R Z806 u76 76),(R u104 (R u100 Z2068 100) 104),(R (R Z4774 u12 12) u76 76),Z6352⟩,⟨(R u7 Z1132 7),(R u57 (R u53 Z2524 53) 57),(R (R Z5268 u43 43) u107 107),Z6884⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7796 u116 116),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1601 u91 91) u127 127),(R u121 Z2949 121),Z5738⟩,⟨Z606,(R u104 (R u100 Z1862 100) 104),Z3445,Z6112⟩,⟨(R u84 Z891 84),(R u121 Z2128 121),(R (R Z4832 u12 12) u76 76),Z6428⟩,⟨Z1182,Z2611,Z5327,(R (R Z6980 u85 85) u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1656 u94 94) u128 128),(R u126 (R u121 Z2997 121) 126),(R (R Z5793 u43 43) u107 107)⟩,⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3522,(R Z6196 u28 28)⟩,⟨(R (R Z969 u67 67) u91 91),(R u100 Z2285 100),(R (R (R (R Z4871 u12 12) u43 43) u76 76) u107 107),Z6512⟩,⟨(R u84 Z1227 84),Z2659,Z5395,(R Z7520 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17784 ok17784)
