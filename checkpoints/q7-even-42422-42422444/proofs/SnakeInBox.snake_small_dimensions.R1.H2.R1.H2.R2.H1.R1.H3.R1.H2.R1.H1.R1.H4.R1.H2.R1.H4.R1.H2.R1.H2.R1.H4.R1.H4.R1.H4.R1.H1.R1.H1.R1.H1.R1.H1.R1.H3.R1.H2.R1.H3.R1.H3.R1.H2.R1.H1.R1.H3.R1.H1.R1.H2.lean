import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s24337 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100061329932328) (lf 90117) (lf 90117)) (node (lf 103365704237196) (lf 109958277054536) (lf 103365704237196) (lf 103365704237196)) (node (lf 6107586635) (lf 5682227753418909384712) (lf 6107586635) (lf 6107586635)) (node (lf 3195211) (lf 882809992917844030) (lf 3195211) (lf 3195211))) (node (node (lf 1155211) (lf 9150422824656682041388) (lf 1155211) (lf 1155211)) (node (lf 11585104749883086422042) (lf 8456585302) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61030076801067) (lf 7453367386077380771848) (lf 61030076801067) (lf 61030076801067)) (lf 3359103)) (node (node (lf 14295474325) (lf 8412616117599299239990) (lf 14295474325) (lf 14295474325)) (node (lf 8338874188302428700867) (lf 1130494775330652172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929)) (lf 1026930675263766600)) (node (node (lf 1297071879269613584) (lf 8412724206189379584058) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 7449731143) (lf 138000119136298) (lf 7449731143) (lf 7449731143)) (node (lf 3244315) (lf 891820483057057824) (lf 3244315) (lf 3244315)) (lf 8412535038512355262492))) (node (node (node (lf 1204359) (lf 1026926274868150312) (lf 1204359) (lf 1204359)) (node (lf 12550856883) (lf 1117002667207360584) (lf 12550856883) (lf 12550856883)) (node (lf 6510288929) (lf 7305577260705321746440) (lf 6510288929) (lf 6510288929)) (node (lf 3490139) (lf 891817187206545470) (lf 3490139) (lf 3490139))) (node (node (lf 1187975) (lf 954857684774584364) (lf 1187975) (lf 1187975)) (node (lf 864795044787617948) (lf 136347898544218) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69826438324303) (lf 7969660049559096819724) (lf 69826438324303) (lf 69826438324303)) (lf 109960223064104)) (node (node (lf 14563860617) (lf 100064014549046) (lf 14563860617) (lf 14563860617)) (node (lf 47834058006599) (lf 1103489670777962516) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056413) (lf 7305766418486741418004) (lf 2056413) (lf 2056413)) (lf 6040502283)) (node (node (lf 125905692565667) (lf 9150485886046581620800) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916691) (lf 1130512369261789222) (lf 14295916691) (lf 14295916691)) (node (lf 3408169) (lf 111061680865328) (lf 3408169) (lf 3408169)) (lf 864776897476165660))) (node (node (node (lf 9463472261) (lf 123151745466408) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578646) (lf 1008922871877861460) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1603340847750594628) (lf 909801896485847048) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3457383)) (node (node (lf 2214731789) (lf 8412724198492798189612) (lf 2214731789) (lf 2214731789)) (node (lf 7084410014100092207262) (lf 126452293779558) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2056437) (lf 891789696731185164) (lf 2056437) (lf 2056437)) (lf 864791188308672523)) (node (node (lf 10404369013426299748362) (lf 100064014712886) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1477229061188665352) (lf 1130522263792844822) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 3285391) (lf 972878684648833046) (lf 3285391) (lf 3285391)) (lf 1026943867054456843)) (node (node (lf 819750800901554310) (lf 1026926274868363328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9003002018649834291348) (lf 134703328297008) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3391797) (lf 828755801064947750) (lf 3391797) (lf 3391797)) (lf 1035913683047989276))) (node (node (node (lf 1122439) (lf 125352782102568) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925142) (lf 7114276950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007335) (lf 7453250292487068925960) (lf 15504007335) (lf 15504007335)) (lf 3375481)) (node (node (lf 12013707411) (lf 837769592289312822) (lf 12013707411) (lf 12013707411)) (node (lf 12953551032) (lf 134702523547656) (lf 12953551032) (lf 12953551032)) (node (lf 2007253) (lf 891789696731316236) (lf 2007253) (lf 2007253)) (lf 1116994970222805003)) (node (node (lf 121506572230805) (lf 9150485882748046737466) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233317385788735498) (lf 134701314785312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3244301) (lf 7969885237237047148570) (lf 3244301) (lf 3244301)) (lf 1008892084880736284)) (node (node (lf 102815948431523) (lf 954873078205808712) (lf 102815948431523) (lf 102815948431523)) (node (lf 53332287332425) (lf 1130522266477199422) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309887) (lf 909828291207708714) (lf 3309887) (lf 3309887)) (lf 1035913684658733084)))) (node (node (node (node (lf 155659) (lf 1035927976698888232) (lf 155659) (lf 155659)) (node (lf 12819226795) (lf 8486511190180933402696) (lf 12819226795) (lf 12819226795)) (node (lf 15101305045) (lf 630578717843881992) (lf 15101305045) (lf 15101305045)) (node (lf 3375445) (lf 891820490707484740) (lf 3375445) (lf 3375445))) (node (node (lf 1155085) (lf 8265006130714777223212) (lf 1155085) (lf 1155085)) (node (lf 105015911276699) (lf 123152416637018) (lf 105015911276699) (lf 105015911276699)) (node (lf 109412288176133265261609002) (lf 5534689831825006821388) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473791)) (node (node (lf 1252030384766599174) (lf 900819989488533558) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 55531042054213) (lf 1103490769752735756) (lf 55531042054213) (lf 55531042054213)) (node (lf 25233924184) (lf 882786895388737556) (lf 25233924184) (lf 25233924184)) (lf 1117002667811340360)) (node (node (lf 1297089473536073744) (lf 1026922976736215098) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 13893198023) (lf 138001461313598) (lf 13893198023) (lf 13893198023)) (node (lf 3490077) (lf 91270471352358) (lf 3490077) (lf 3490077)) (lf 819740902544556060))) (node (node (node (lf 1335435) (lf 109956934729768) (lf 1335435) (lf 1335435)) (node (lf 12550824083) (lf 1035944469373567060) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 828744803935240200) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 891820485741428804) (lf 3440993) (lf 3440993))) (node (node (lf 1302667) (lf 9150539918246993887276) (lf 1302667) (lf 1302667)) (node (lf 69823350956087) (lf 1026943868799320160) (lf 69823350956087) (lf 69823350956087)) (node (lf 1648386740300070990) (lf 738675010679554060) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 837764092583575563)) (node (node (lf 14564139157) (lf 100062672404534) (lf 14564139157) (lf 14564139157)) (node (lf 98531217821735768159698950) (lf 1130488178931875862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1810621) (lf 747680004065984534) (lf 1810621) (lf 1810621)) (lf 7114244107)) (node (node (lf 1026915284114751620) (lf 8412670166292385923136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972254741) (lf 134701315375142) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162411) (lf 108864000524358) (lf 3162411) (lf 3162411)) (lf 900805693153017884))) (node (node (node (lf 10000375941) (lf 8456421416) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957911) (lf 1026937270387376212) (lf 101717107957911) (lf 101717107957911)) (node (lf 195720318328900) (lf 101166076723208) (lf 195720318328900) (lf 195720318328900)) (lf 3457387)) (node (node (lf 3288604689) (lf 8486529189186280128556) (lf 3288604689) (lf 3288604689)) (node (lf 864796144030826654) (lf 1103463281693196296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2023651) (lf 909817294078165004) (lf 2023651) (lf 2023651)) (lf 864793387331960843)) (node (node (lf 837756402579759242) (lf 864793389076840506) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1646791) (lf 1130494776270176282) (lf 1646791) (lf 1646791)) (node (lf 3449251) (lf 855768595756744730) (lf 3449251) (lf 3449251)) (lf 1117015861950873696)) (node (node (lf 8486322024707295297670) (lf 105561572720704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839151175) (lf 138003205521456) (lf 5839151175) (lf 5839151175)) (node (lf 3522869) (lf 882806693175001126) (lf 3522869) (lf 3522869)) (lf 1008892084881145884))) (node (node (node (lf 1122313) (lf 136347898544168) (lf 1122313) (lf 1122313)) (node (lf 12953526455) (lf 1035951066443415638) (lf 12953526455) (lf 12953526455)) (node (lf 1108012517094375590) (lf 909801896485978120) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473785)) (node (node (lf 14161207443) (lf 837769593363054646) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 1103490769484300296) (lf 5033746499) (lf 5033746499)) (node (lf 8121147479) (lf 972878683977744396) (lf 8121147479) (lf 8121147479)) (lf 105558888153099)) (node (node (lf 121506572181645) (lf 954865382698156090) (lf 121506572181645) (lf 121506572181645)) (node (lf 113263322349706) (lf 16844718112) (lf 113263322349706) (lf 113263322349706)) (node (lf 3244303) (lf 101166210138144) (lf 3244303) (lf 3244303)) (lf 7379472334386467536924)) (node (node (lf 837765199746654346) (lf 954873079279550536) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12691792317210438565960) (lf 1103500669115629636) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3440961) (lf 107764488110128) (lf 3440961) (lf 3440961)) (lf 954857684640038952)))) (node (node (node (node (lf 548883) (lf 954865381221548072) (lf 548883) (lf 548883)) (node (lf 11215908654132547092496) (lf 8486529204579442917448) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6510305367) (lf 5534689829625983565832) (lf 6510305367) (lf 6510305367)) (node (lf 3490133) (lf 972886383511928902) (lf 3490133) (lf 3490133))) (node (node (lf 95118293049477) (lf 864785694911365164) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227824150619963546) (lf 125351439925338) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742821) (lf 6124985642184786214924) (lf 7315742821) (lf 7315742821)) (lf 900805696709787676)) (node (node (lf 10256777044238822162438) (lf 8412670160794827784246) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377182341) (lf 1130488178797658132) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056315) (lf 972867689398337556) (lf 2056315) (lf 2056315)) (lf 116554273030155)) (node (node (lf 11476967587) (lf 1116994970223198266) (lf 11476967587) (lf 11476967587)) (node (lf 1646737) (lf 134704671260760) (lf 1646737) (lf 1646737)) (node (lf 3244321) (lf 909818395200405542) (lf 3244321) (lf 3244321)) (lf 837755299711893532))) (node (node (node (lf 1597603) (lf 109959619084328) (lf 1597603) (lf 1597603)) (node (lf 20669939732) (lf 1008922871206723668) (lf 20669939732) (lf 20669939732)) (node (lf 7181459523) (lf 90169080545288) (lf 7181459523) (lf 7181459523)) (node (lf 3391845) (lf 972888577569128522) (lf 3391845) (lf 3391845))) (node (node (lf 1433735) (lf 94565114232876) (lf 1433735) (lf 1433735)) (node (lf 1432213954964701238) (lf 1117015860944126048) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 974899) (lf 7231817308207136849932) (lf 974899) (lf 974899)) (lf 94567060389932)) (node (node (lf 118759605059732) (lf 8486511180285328752694) (lf 118759605059732) (lf 118759605059732)) (node (lf 1035941177416278150) (lf 1130494776001740822) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523735103) (lf 891795194289324054) (lf 8523735103) (lf 8523735103)) (lf 125351037190155)) (node (node (lf 30239321546787) (lf 954868682575216704) (lf 30239321546787) (lf 30239321546787)) (node (lf 1531272257522401300) (lf 1130507971483648042) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3375405) (lf 891820489365307460) (lf 3375405) (lf 3375405)) (lf 954848888681562140))) (node (node (node (lf 13221666949) (lf 7114276904) (lf 13221666949) (lf 13221666949)) (node (lf 101717107859607) (lf 9150621005030519259220) (lf 101717107859607) (lf 101717107859607)) (node (lf 1099004218327990436) (lf 90169081184264) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309935)) (node (node (lf 1204243) (lf 9150620983040286703660) (lf 1204243) (lf 1204243)) (node (lf 175926223028272) (lf 1130488177992351752) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056403) (lf 7231871351402665394188) (lf 2056403) (lf 2056403)) (lf 954865381221548043)) (node (node (lf 18143888236565) (lf 864793390150582330) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646789) (lf 1130507970409906202) (lf 1646789) (lf 1646789)) (node (lf 3178761) (lf 972867689800990746) (lf 3178761) (lf 3178761)) (lf 125351439925259)) (node (node (lf 162730942472200) (lf 1026926275271098432) (lf 162730942472200) (lf 162730942472200)) (node (lf 103367511405016791359471638) (lf 134703329247300) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3473719) (lf 101166210727974) (lf 3473719) (lf 3473719)) (lf 85770363420700))) (node (node (node (lf 79791760605864921497911300) (lf 8412535047308448284716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136352328261814) (lf 1035953265466703958) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040039) (lf 909828288926007304) (lf 2040039) (lf 2040039)) (lf 3219847)) (node (node (lf 1220629) (lf 864791190053584950) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 1130522262853320712) (lf 13624713411) (lf 13624713411)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631)) (lf 105560230330375)) (node (node (lf 990895282651873420) (lf 102261695627322) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 182526178574404) (lf 134703328296992) (lf 182526178574404) (lf 182526178574404)) (node (lf 3195157) (lf 891806189405683744) (lf 3195157) (lf 3195157)) (lf 774704904928591900)) (node (node (lf 26941055131661) (lf 1008916274136924232) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101272277) (lf 134703462858822) (lf 15101272277) (lf 15101272277)) (node (lf 3211591) (lf 12348932144) (lf 3211591) (lf 3211591)) (lf 1026915279751708712)))) (node (node (node (node (lf 1138821) (lf 1116994970222805032) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 9150620998433449492552) (lf 1466419) (lf 1466419)) (node (lf 1576329145255411790) (lf 6124985639985762959368) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 3277145) (lf 7305793463174249873470) (lf 3277145) (lf 3277145))) (node (node (lf 774704907479523466) (lf 8412616112101741101100) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685107357) (lf 1117019159478976602) (lf 12685107357) (lf 12685107357)) (node (lf 7315693613) (lf 7010429357724455305228) (lf 7315693613) (lf 7315693613)) (lf 1116978477548142603)) (node (node (lf 10134659209) (lf 1008906378532274230) (lf 10134659209) (lf 10134659209)) (node (lf 8412670170696942895236) (lf 1130494775867523092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007675) (lf 882786895388868628) (lf 1007675) (lf 1007675)) (lf 1117009264881107028)) (node (node (lf 12013854883) (lf 900825484362317888) (lf 12013854883) (lf 12013854883)) (node (lf 5839167571) (lf 134702523793446) (lf 5839167571) (lf 5839167571)) (node (lf 3227943) (lf 93469495115818) (lf 3227943) (lf 3227943)) (lf 864776896133988380))) (node (node (node (lf 1409359877) (lf 1035944469373550632) (lf 1409359877) (lf 1409359877)) (node (lf 34638307581975) (lf 1117009263874228308) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789603) (lf 101164196823048) (lf 15369789603) (lf 15369789603)) (lf 3539301)) (node (node (lf 1695919) (lf 1035922479141044268) (lf 1695919) (lf 1695919)) (node (lf 106115691372719) (lf 1035953267077333092) (lf 106115691372719) (lf 106115691372719)) (node (lf 811091) (lf 693631315811188748) (lf 811091) (lf 811091)) (lf 1116987274648551468)) (node (node (lf 50031738724379) (lf 8486529194683838267446) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 1130507970141470742) (lf 40136939708425) (lf 40136939708425)) (node (lf 3219847) (lf 882787994900496406) (lf 3219847) (lf 3219847)) (lf 136347495645195)) (node (node (lf 10847144904496058220550) (lf 105560230510656) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9003002018649834406084) (lf 138000118693930) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244337) (lf 972886382169751622) (lf 3244337) (lf 3244337)) (lf 9150539909450900865052))) (node (node (node (lf 73735) (lf 123152416636968) (lf 73735) (lf 73735)) (node (lf 105015642742935) (lf 1117009264277127252) (lf 105015642742935) (lf 105015642742935)) (node (lf 13208400242012121219110) (lf 7305658325498614562824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391859)) (node (node (lf 3422740499) (lf 1116987274044571692) (lf 3422740499) (lf 3422740499)) (node (lf 106115624304824) (lf 1130494775062216712) (lf 106115624304824) (lf 106115624304824)) (node (lf 1728691) (lf 7305676342096147333132) (lf 1728691) (lf 1728691)) (lf 1008908577555300363)) (node (node (lf 1279039888305635340) (lf 900822185827434554) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1646729) (lf 1130522264061280282) (lf 1646729) (lf 1646729)) (node (lf 3293449) (lf 891813891624452122) (lf 3293449) (lf 3293449)) (lf 136347495776267)) (node (node (lf 10994736873683535806474) (lf 1116998268758081600) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 66526426882133) (lf 16845832302) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473723) (lf 891803993067012134) (lf 3473723) (lf 3473723)) (lf 1008892086894460956))) (node (node (node (lf 106507) (lf 837764094731173932) (lf 106507) (lf 106507)) (node (lf 32439015923739) (lf 126450951569494) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040009) (lf 7305766411889671651336) (lf 2040009) (lf 2040009)) (lf 3441021)) (node (node (lf 10537312403) (lf 9150449851752004452406) (lf 10537312403) (lf 10537312403)) (node (lf 14161600707) (lf 1130488178260787212) (lf 14161600707) (lf 14161600707)) (node (lf 16712130791) (lf 7305586274501646270484) (lf 16712130791) (lf 16712130791)) (lf 954873081225707592)) (node (node (lf 12819095707) (lf 1035930175722438714) (lf 12819095707) (lf 12819095707)) (node (lf 5302214727) (lf 138002265882656) (lf 5302214727) (lf 5302214727)) (node (lf 3227927) (lf 107764488110112) (lf 3227927) (lf 3227927)) (lf 7822239228152575868956)) (node (node (lf 95119232770189) (lf 1117002666804428872) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272265) (lf 138002266177610) (lf 15101272265) (lf 15101272265)) (node (lf 3342663) (lf 909835981346619440) (lf 3342663) (lf 3342663)) (lf 94566456066088))))) (node (node (node (node (node (lf 155653) (lf 100061598367784) (lf 155653) (lf 155653)) (node (lf 846771849111306380) (lf 1117002666804461640) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586587) (lf 630578716770140168) (lf 6107586587) (lf 6107586587)) (node (lf 3391821) (lf 891817192172601406) (lf 3391821) (lf 3391821))) (node (node (lf 1269899) (lf 837764097147093036) (lf 1269899) (lf 1269899)) (node (lf 105016045559963) (lf 136347898544214) (lf 105016045559963) (lf 105016045559963)) (node (lf 61030076604459) (lf 7453376393276635529224) (lf 61030076604459) (lf 61030076604459)) (lf 3383707)) (node (node (lf 14295408773) (lf 8486403093894271664182) (lf 14295408773) (lf 14295408773)) (node (lf 1613893) (lf 1130496974353940492) (lf 1613893) (lf 1613893)) (node (lf 206716307161176) (lf 7969687075554907602964) (lf 206716307161176) (lf 206716307161176)) (lf 1035937874518523976)) (node (node (lf 1297089471455658000) (lf 8486511182484352008250) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 909391) (lf 16443015216) (lf 909391) (lf 909391)) (node (lf 3277083) (lf 972885277557686304) (lf 3277083) (lf 3277083)) (lf 8486322014807327686684))) (node (node (node (lf 1335431) (lf 1116998268757737512) (lf 1335431) (lf 1335431)) (node (lf 12282388643) (lf 116554273046612) (lf 12282388643) (lf 12282388643)) (node (lf 193520556769312) (lf 7969660047360073564168) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277151) (lf 7969903271426765963326) (lf 3277151) (lf 3277151))) (node (node (lf 1302673) (lf 954857685043019820) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 8486529217773582450784) (lf 1564735) (lf 1564735)) (node (lf 69826438291535) (lf 666609718046916620) (lf 69826438291535) (lf 69826438291535)) (lf 9060401192)) (node (node (lf 14564139159) (lf 1008906378532306998) (lf 14564139159) (lf 14564139159)) (node (lf 56630687899719) (lf 1103490770289606676) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056381) (lf 7305793440084505690132) (lf 2056381) (lf 2056381)) (lf 123154362794070)) (node (node (lf 125905692565637) (lf 900825487046672448) (lf 125905692565637) (lf 125905692565637)) (node (lf 116562394103954) (lf 1130514568285077542) (lf 116562394103954) (lf 116562394103954)) (node (lf 3424553) (lf 118758262374448) (lf 3424553) (lf 3424553)) (lf 9150449837458353291292))) (node (node (node (lf 10000343173) (lf 125351037157416) (lf 10000343173) (lf 10000343173)) (node (lf 11437512780695877238806) (lf 9150593983432754987092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 195720318328930) (lf 972852292208558088) (lf 195720318328930) (lf 195720318328930)) (lf 3359083)) (node (node (lf 3288473613) (lf 1008900881645305900) (lf 3288473613) (lf 3288473613)) (node (lf 864796144299327662) (lf 1117019159881777254) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 2007267) (lf 909804095509102604) (lf 2007267) (lf 2007267)) (lf 900819990092513334)) (node (node (lf 102814874558611) (lf 7379562422871689527354) (lf 102814874558611) (lf 102814874558611)) (node (lf 1477229061188648968) (lf 137998776516630) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163)) (lf 1035951068658057312)) (node (node (lf 1035923583015338118) (lf 1035933474257322048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973401671) (lf 138001997414448) (lf 5973401671) (lf 5973401671)) (node (lf 3424565) (lf 101166210220070) (lf 3424565) (lf 3424565)) (lf 85769021210652))) (node (node (node (lf 1237127) (lf 126452293746728) (lf 1237127) (lf 1237127)) (node (lf 9076626847213796245654) (lf 136347495645270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577781959) (lf 855758700152225800) (lf 16577781959) (lf 16577781959)) (lf 3408249)) (node (node (lf 14161191059) (lf 8264979114614571089974) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 138001058430984) (lf 1597507) (lf 1597507)) (node (lf 2023543) (lf 909804095509233676) (lf 2023543) (lf 2023543)) (lf 102263037575179)) (node (node (lf 103914386186381) (lf 900822188511789114) (lf 103914386186381) (lf 103914386186381)) (node (lf 113263322349706) (lf 137999849668640) (lf 113263322349706) (lf 113263322349706)) (node (lf 3260685) (lf 12349374496) (lf 3260685) (lf 3260685)) (lf 1026906483658653724)) (node (node (lf 102816082649251) (lf 8265096218100487585864) (lf 102816082649251) (lf 102816082649251)) (node (lf 66526963769429) (lf 138001460871230) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 7969849217236121141290) (lf 3350935) (lf 3350935)) (lf 1116978477548781596)))) (node (node (node (node (lf 286731) (lf 100062672109608) (lf 286731) (lf 286731)) (node (lf 12819226791) (lf 1008916274808094792) (lf 12819226791) (lf 12819226791)) (node (lf 15101304989) (lf 828739306377019400) (lf 15101304989) (lf 15101304989)) (node (lf 3391829) (lf 909834889216999492) (lf 3391829) (lf 3391829))) (node (node (lf 3020136461) (lf 8412580083304722071596) (lf 3020136461) (lf 3020136461)) (node (lf 105015911211163) (lf 1117015860944044122) (lf 105015911211163) (lf 105015911211163)) (node (lf 109412288176133265261412394) (lf 5682263784414951669772) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539327)) (node (node (lf 1252047976952643590) (lf 954863182332723254) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 6778691653) (lf 1130514566540247052) (lf 6778691653) (lf 6778691653)) (node (lf 16712130745) (lf 891794094777696276) (lf 16712130745) (lf 16712130745)) (lf 109960223506504)) (node (node (lf 1335331) (lf 1026922978078392378) (lf 1335331) (lf 1335331)) (node (lf 1695945) (lf 134703329083460) (lf 1695945) (lf 1695945)) (node (lf 3522845) (lf 101166211170342) (lf 3522845) (lf 3522845)) (lf 7084387479601361141788))) (node (node (node (lf 1597579) (lf 109957203165224) (lf 1597579) (lf 1597579)) (node (lf 837769598262853778) (lf 116555346788436) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6913040483) (lf 693629111553441800) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 7969903274725300846660) (lf 3490145) (lf 3490145))) (node (node (lf 1433739) (lf 94564040491052) (lf 1433739) (lf 1433739)) (node (lf 69823216705591) (lf 1035951066711900256) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007735) (lf 6272586616372495335436) (lf 1007735) (lf 1007735)) (lf 900814492534374444)) (node (node (lf 14564139145) (lf 1116992771199811638) (lf 14564139145) (lf 14564139145)) (node (lf 927851487757353094) (lf 137998775877654) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 137455329837244) (lf 82466593570838) (lf 137455329837244) (lf 137455329837244)) (lf 9060728918)) (node (node (lf 125355399856260) (lf 8486457142587358347328) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531272257522516036) (lf 137999850258470) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195179) (lf 118759605174360) (lf 3195179) (lf 3195179)) (lf 8412616103305648078876))) (node (node (node (lf 11074117765) (lf 123151745499176) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091751) (lf 9150611997831264501844) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789637) (lf 891802895300214792) (lf 15369789637) (lf 15369789637)) (lf 3506539)) (node (node (lf 9731940489) (lf 1026915280154820652) (lf 9731940489) (lf 9731940489)) (node (lf 860289795624386718) (lf 1130484879457419272) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 2023635) (lf 972867688861466636) (lf 2023635) (lf 2023635)) (lf 900822189115768890)) (node (node (lf 837755303000948874) (lf 8265006138411358617658) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13490512009) (lf 1130496975293464602) (lf 13490512009) (lf 13490512009)) (node (lf 3482023) (lf 882790193923620890) (lf 3482023) (lf 3482023)) (lf 1117015860944044043)) (node (node (lf 26940786663433) (lf 8412724209487914467392) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151127) (lf 16442572848) (lf 5839151127) (lf 5839151127)) (node (lf 3359031) (lf 891813892429758502) (lf 3359031) (lf 3359031)) (lf 1026906483659063324))) (node (node (node (lf 40134926016521) (lf 7822239236948668891180) (lf 40134926016521) (lf 40134926016521)) (node (lf 136902151184567) (lf 123152416637014) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 855785093397463048) (lf 1892581) (lf 1892581)) (lf 3506553)) (node (node (lf 12013756563) (lf 7379562420672666271798) (lf 12013756563) (lf 12013756563)) (node (lf 5570650179) (lf 1130512367248523272) (lf 5570650179) (lf 5570650179)) (node (lf 8121147447) (lf 7453340366678639755276) (lf 8121147447) (lf 8121147447)) (lf 105559156588555)) (node (node (lf 846763051944411276) (lf 9150539925943575281722) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7315480645) (lf 16443179040) (lf 7315480645) (lf 7315480645)) (node (lf 3260687) (lf 882796790993436704) (lf 3260687) (lf 3260687)) (lf 7822194192156302082076)) (node (node (lf 837764100167843978) (lf 9150539933640156676168) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12691900407449987498056) (lf 138001863524420) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3522881) (lf 108863999754288) (lf 3522881) (lf 3522881)) (lf 94563771711528)))) (node (node (node (node (lf 548899) (lf 102260621656104) (lf 548899) (lf 548899)) (node (lf 1369121227708629008) (lf 1026930673317609544) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8523620443) (lf 5682263782215928414216) (lf 8523620443) (lf 8523620443)) (node (lf 3539285) (lf 108864000081990) (lf 3539285) (lf 3539285))) (node (node (lf 6346382602072256233604) (lf 7822320301741961707564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9224218816401005428890) (lf 1117018059967332442) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 893035) (lf 6272559594774731063308) (lf 893035) (lf 893035)) (lf 954848891969896476)) (node (node (lf 12282159251) (lf 8486457137089800208438) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276696404162) (lf 137998641659924) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1040507) (lf 828753600833699860) (lf 1040507) (lf 1040507)) (lf 1008922873824018516)) (node (node (lf 12013838499) (lf 102263037968442) (lf 12013838499) (lf 12013838499)) (node (lf 1843345) (lf 16845668462) (lf 1843345) (lf 1843345)) (node (lf 3277089) (lf 972868789983707174) (lf 3277089) (lf 3277089)) (lf 837755301054070812))) (node (node (node (lf 7158066364012550996100) (lf 116554004594728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2523156) (lf 1026937269984641108) (lf 2523156) (lf 2523156)) (node (lf 7181459491) (lf 747672307484590088) (lf 7181459491) (lf 7181459491)) (lf 3424613)) (node (node (lf 1695879) (lf 1116987273641639980) (lf 1695879) (lf 1695879)) (node (lf 106115691405495) (lf 123153758896224) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007715) (lf 7305604284502109274124) (lf 1007715) (lf 1007715)) (lf 94564040146955)) (node (node (lf 118759605059720) (lf 1008906379203444790) (lf 118759605059720) (lf 118759605059720)) (node (lf 1035941177349128326) (lf 1130496975025029142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 14093884496544902529086) (lf 747687708163620886) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 126450683035659)) (node (node (lf 56627600613411) (lf 105559156768832) (lf 56627600613411) (lf 56627600613411)) (node (lf 119311307530437) (lf 1130511270018580522) (lf 119311307530437) (lf 119311307530437)) (node (lf 3457325) (lf 972885282658123844) (lf 3457325) (lf 3457325)) (lf 954848888949997596))) (node (node (node (lf 13221798021) (lf 136347495645224) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669479) (lf 1035944470984310868) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892455) (lf 747672308155727880) (lf 1892455) (lf 1892455)) (lf 3342703)) (node (node (lf 1543675923) (lf 1035922480751755308) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028256) (lf 134699301470216) (lf 175926223028256) (lf 175926223028256)) (node (lf 2056371) (lf 7305658327697637818380) (lf 2056371) (lf 2056371)) (lf 102260353220619)) (node (node (lf 18143888236557) (lf 9150449853951027707962) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490495625) (lf 1130511268944838682) (lf 13490495625) (lf 13490495625)) (node (lf 3211529) (lf 90170289143834) (lf 3211529) (lf 3211529)) (lf 1117018059967332363)) (node (node (lf 1400875) (lf 1026926276613275712) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 134703463465030) (lf 1777753) (lf 1777753)) (node (lf 3359035) (lf 7969849215037097885734) (lf 3359035) (lf 3359035)) (lf 8412724189696705167388))) (node (node (node (lf 9740205152083120300038) (lf 819749697295401004) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1531963) (lf 125351439925334) (lf 1531963) (lf 1531963)) (node (lf 1892553) (lf 972878683709308936) (lf 1892553) (lf 1892553)) (lf 3375485)) (node (node (lf 5704425491) (lf 8412580088802280210486) (lf 5704425491) (lf 5704425491)) (node (lf 14161584323) (lf 137997836992520) (lf 14161584323) (lf 14161584323)) (node (lf 7986798679) (lf 7969885229540465754124) (lf 7986798679) (lf 7986798679)) (lf 105560230330379)) (node (node (lf 8117414155484147122316) (lf 1116994970223034426) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1495254454881517580) (lf 138001863180320) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 3227925) (lf 12348424224) (lf 3227925) (lf 3227925)) (lf 6863008536317934354460)) (node (node (lf 1351139265060642858) (lf 1026930672914841672) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 136903762026697) (lf 138001997742150) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227975) (lf 972881979022753840) (lf 3227975) (lf 3227975)) (lf 1035922479140667432)))) (node (node (node (node (lf 1204357) (lf 102263037575208) (lf 1204357) (lf 1204357)) (node (lf 450611) (lf 1035937873914544200) (lf 450611) (lf 450611)) (node (lf 1576329145255379022) (lf 666607514862911496) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 3359067) (lf 7969876249829001691198) (lf 3359067) (lf 3359067))) (node (node (lf 774704907278172292) (lf 900814490588217388) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953559213) (lf 126452293746778) (lf 12953559213) (lf 12953559213)) (node (lf 892973) (lf 7231790286609372577804) (lf 892973) (lf 892973)) (lf 85770362912779)) (node (node (lf 12416376981) (lf 1026920777310191670) (lf 12416376981) (lf 12416376981)) (node (lf 1026937276495052932) (lf 1130496974890811412) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056379) (lf 891794094777827348) (lf 2056379) (lf 2056379)) (lf 1117009263874179083)) (node (node (lf 15235080355) (lf 8265042170506912530496) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 138001058676774) (lf 6107603027) (lf 6107603027)) (node (lf 3260711) (lf 12349374512) (lf 3260711) (lf 3260711)) (lf 864776896402423836))) (node (node (node (lf 4630585349) (lf 116555346772008) (lf 4630585349) (lf 4630585349)) (node (lf 65425170161703) (lf 116556688998484) (lf 65425170161703) (lf 65425170161703)) (node (lf 15504007363) (lf 855758700152094728) (lf 15504007363) (lf 15504007363)) (lf 3359079)) (node (node (lf 7600842271574581133446) (lf 94565114265644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691372703) (lf 1117018059967381604) (lf 106115691372703) (lf 106115691372703)) (node (lf 811059) (lf 101164465258508) (lf 811059) (lf 811059)) (lf 1116987273641295883)) (node (node (lf 10404224881745549475850) (lf 1026920777712959542) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 48933166964745) (lf 1103489670912180246) (lf 48933166964745) (lf 48933166964745)) (node (lf 3227907) (lf 891795194289455126) (lf 3227907) (lf 3227907)) (lf 9060728922)) (node (node (lf 10847144912192706764806) (lf 1116998268757917760) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 9003002018649834406036) (lf 16443179056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260721) (lf 108862657904710) (lf 3260721) (lf 3260721)) (lf 85767947468828))) (node (node (node (lf 188423) (lf 1117015860944044072) (lf 188423) (lf 188423)) (node (lf 135802505322647) (lf 123151745499222) (lf 135802505322647) (lf 135802505322647)) (node (lf 13208400238163494748198) (lf 7453232278088559411208) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424627)) (node (node (lf 5570224147) (lf 7379535399074901999670) (lf 5570224147) (lf 5570224147)) (node (lf 106115624304824) (lf 1130496974085505032) (lf 106115624304824) (lf 106115624304824)) (node (lf 9224480056518695862450) (lf 7453250294686092181516) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026922976333217803)) (node (node (lf 1279038238836817932) (lf 900822186095870010) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663051) (lf 137999044952090) (lf 1663051) (lf 1663051)) (node (lf 3326217) (lf 909828290133966874) (lf 3326217) (lf 3326217)) (lf 8456585227)) (node (node (lf 10994736881380184383498) (lf 105561572851776) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 53332287348809) (lf 1130511271360757822) (lf 53332287348809) (lf 53332287348809)) (node (lf 3506491) (lf 972868786359828518) (lf 3506491) (lf 3506491)) (lf 8486529180390187106332))) (node (node (node (lf 221195) (lf 8264979109117012951084) (lf 221195) (lf 221195)) (node (lf 11585104751532957909034) (lf 1117019159478976598) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354878750920) (lf 7453340364479616499720) (lf 136354878750920) (lf 136354878750920)) (lf 3473789)) (node (node (lf 14295408787) (lf 7822320307239519846454) (lf 14295408787) (lf 14295408787)) (node (lf 15235342531) (lf 137998104789004) (lf 15235342531) (lf 15235342531)) (node (lf 16712130743) (lf 828747003763834900) (lf 16712130743) (lf 16712130743)) (lf 109960223178824)) (node (node (lf 12819095703) (lf 102261695660090) (lf 12819095703) (lf 12819095703)) (node (lf 647243) (lf 138003205521440) (lf 647243) (lf 647243)) (node (lf 3277079) (lf 108863999754272) (lf 3277079) (lf 3277079)) (lf 819740899860201500)) (node (node (lf 103915460010125) (lf 109959619199048) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950553) (lf 138003205701720) (lf 16711950553) (lf 16711950553)) (node (lf 3408201) (lf 972886377069330480) (lf 3408201) (lf 3408201)) (lf 837769590141796392))))) (node (node (node (node (node (lf 286725) (lf 1008906378532012072) (lf 286725) (lf 286725)) (node (lf 103365704188044) (lf 109959619231816) (lf 103365704188044) (lf 103365704188044)) (node (lf 6107521051) (lf 738667313829609480) (lf 6107521051) (lf 6107521051)) (node (lf 3457357) (lf 909831590682116158) (lf 3457357) (lf 3457357))) (node (node (lf 1400971) (lf 7822284272944942678060) (lf 1400971) (lf 1400971)) (node (lf 103916399583387) (lf 1026943867054456922) (lf 103916399583387) (lf 103916399583387)) (node (lf 58830516477995) (lf 891787500392595464) (lf 58830516477995) (lf 58830516477995)) (lf 3408255)) (node (node (lf 954848892909928580) (lf 900819988146356278) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5704851525) (lf 137998104920076) (lf 5704851525) (lf 5704851525)) (node (lf 25233924214) (lf 101165002129428) (lf 25233924214) (lf 25233924214)) (lf 109960223342664)) (node (node (lf 1297089473536073756) (lf 9150593969139103825978) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1695947) (lf 16845668400) (lf 1695947) (lf 1695947)) (node (lf 3375389) (lf 909835981346619424) (lf 3375389) (lf 3375389)) (lf 819740901202378780))) (node (node (node (lf 1597575) (lf 105561572507688) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 1008922871206690900) (lf 12282388627) (lf 12282388627)) (node (lf 15101305049) (lf 675614713043927048) (lf 15101305049) (lf 15101305049)) (node (lf 3318163) (lf 7453376426261984362564) (lf 3318163) (lf 3318163))) (node (node (lf 1433745) (lf 8486457131592242069548) (lf 1433745) (lf 1433745)) (node (lf 35738356244535) (lf 1026943867457142880) (lf 35738356244535) (lf 35738356244535)) (node (lf 1648378493627318350) (lf 675616912067182604) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 126450682626059)) (node (node (lf 12416360585) (lf 1026920777310224438) (lf 12416360585) (lf 12416360585)) (node (lf 98530627489893313900199942) (lf 1130514567077117972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007261) (lf 7969876226739257507860) (lf 2007261) (lf 2007261)) (lf 123151745466379)) (node (node (lf 94569074278532) (lf 954868680159297600) (lf 94569074278532) (lf 94569074278532)) (node (lf 1744981) (lf 1103500667102363686) (lf 1744981) (lf 1744981)) (node (lf 3457321) (lf 11006754864) (lf 3457321) (lf 3457321)) (lf 864776898818342940))) (node (node (node (lf 11074084997) (lf 7114244136) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503480342) (lf 1008922873220038740) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 195719848542276) (lf 765702105733611528) (lf 195719848542276) (lf 195719848542276)) (lf 3391851)) (node (node (lf 2214731785) (lf 9150593961442522431532) (lf 2214731785) (lf 2214731785)) (node (lf 864796144299327646) (lf 136347898544234) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2007219) (lf 972854491231813644) (lf 2007219) (lf 2007219)) (lf 100061598367755)) (node (node (lf 6862900449933387776138) (lf 7822284280641524072506) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13490512069) (lf 137999044313114) (lf 13490512069) (lf 13490512069)) (node (lf 3350935) (lf 7969849206241004863510) (lf 3350935) (lf 3350935)) (lf 123152416636939)) (node (node (lf 1035927981061849222) (lf 105560230543424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973401623) (lf 138002265882672) (lf 5973401623) (lf 5973401623)) (node (lf 3473717) (lf 891803990382477350) (lf 3473717) (lf 3473717)) (lf 1116978477548617756))) (node (node (node (lf 1368199) (lf 136347495776296) (lf 1368199) (lf 1368199)) (node (lf 9076653869361651826838) (lf 8456454230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577781927) (lf 882780298319101960) (lf 16577781927) (lf 16577781927)) (lf 3424633)) (node (node (lf 10403111059) (lf 8412553067204515938358) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 1130507969201946632) (lf 4765294659) (lf 4765294659)) (node (lf 8523817079) (lf 972854491231944716) (lf 8523817079) (lf 8523817079)) (lf 900825487650652224)) (node (node (lf 121506572230797) (lf 954865381355978810) (lf 121506572230797) (lf 121506572230797)) (node (lf 13826089098) (lf 138000118136864) (lf 13826089098) (lf 13826089098)) (node (lf 3162383) (lf 108862657576992) (lf 3162383) (lf 3162383)) (lf 1116978477548240924)) (node (node (lf 6862972516324592599178) (lf 8412670170690432434248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526426865737) (lf 1103490773510832196) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375425) (lf 7453376411968333201450) (lf 3375425) (lf 3375425)) (lf 85770363551772)))) (node (node (node (node (lf 548875) (lf 100064014286888) (lf 548875) (lf 548875)) (node (lf 35737416605737) (lf 9150593976835685220424) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803997) (lf 7305541231908302716936) (lf 14832803997) (lf 14832803997)) (node (lf 3424597) (lf 972885284000301124) (lf 3424597) (lf 3424597))) (node (node (lf 80999653353768227677749252) (lf 864785693569187884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9224227824150620029098) (lf 123153758814298) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 109412288167125515646877738) (lf 666609712812425228) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 116557292929035)) (node (node (lf 10256777044238822162438) (lf 954863182601158710) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377182403) (lf 137998105427980) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711884985) (lf 972858889278324756) (lf 16711884985) (lf 16711884985)) (lf 116557292945492)) (node (node (lf 2886000675) (lf 9150620990736868098106) (lf 2886000675) (lf 2886000675)) (node (lf 1843407) (lf 134703463301190) (lf 1843407) (lf 1843407)) (node (lf 3178785) (lf 882796797436133414) (lf 3178785) (lf 3178785)) (lf 837755298369716252))) (node (node (node (lf 1335443) (lf 1026930672914726952) (lf 1335443) (lf 1335443)) (node (lf 2523186) (lf 1117009263874195540) (lf 2523186) (lf 2523186)) (node (lf 7181475939) (lf 828747002958528520) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 909835983762571334) (lf 3514795) (lf 3514795))) (node (node (lf 1695883) (lf 1008900880974135340) (lf 1695883) (lf 1695883)) (node (lf 1432179870104240182) (lf 9150621011627589025888) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 974947) (lf 828747003226963980) (lf 974947) (lf 974947)) (lf 900814492802809900)) (node (node (lf 101165137297544) (lf 100064014581814) (lf 101165137297544) (lf 101165137297544)) (node (lf 8486430125394151096454) (lf 134701181485078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523800687) (lf 101165136347158) (lf 8523800687) (lf 8523800687)) (lf 8456421387)) (node (node (lf 125355869642884) (lf 954868681233039424) (lf 125355869642884) (lf 125355869642884)) (node (lf 1531272257522515988) (lf 138000118186026) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244331) (lf 12349374574) (lf 3244331) (lf 3244331)) (lf 900805694495195164))) (node (node (node (lf 13221601413) (lf 125351037190184) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091735) (lf 1026937271729553492) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789605) (lf 909817293809729544) (lf 15369789605) (lf 15369789605)) (lf 3539307)) (node (node (lf 1187981) (lf 1026915281496997932) (lf 1187981) (lf 1187981)) (node (lf 1581121) (lf 1103464381204840456) (lf 1581121) (lf 1581121)) (node (lf 2023603) (lf 6272640659568023879692) (lf 2023603) (lf 2023603)) (lf 900822184887795723)) (node (node (lf 837756402512576650) (lf 8412580091001303466042) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14564270279) (lf 137999044444186) (lf 14564270279) (lf 14564270279)) (node (lf 3514795) (lf 891797393312579610) (lf 3514795) (lf 3514795)) (lf 123154363039840)) (node (node (lf 162730942472230) (lf 9150593972437638709312) (lf 162730942472230) (lf 162730942472230)) (node (lf 47834326425623) (lf 16845226032) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408183) (lf 909828290939273254) (lf 3408183) (lf 3408183)) (lf 85769021243420))) (node (node (node (lf 9740061023700435124228) (lf 819749695953223724) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16711622839) (lf 1117015860944044118) (lf 16711622839) (lf 16711622839)) (node (lf 16711999717) (lf 882806691161735176) (lf 16711999717) (lf 16711999717)) (lf 3539321)) (node (node (lf 14161240211) (lf 7822284278442500816950) (lf 14161240211) (lf 14161240211)) (node (lf 6644392003) (lf 1130514566271811592) (lf 6644392003) (lf 6644392003)) (node (lf 8523800679) (lf 7305793435686459179020) (lf 8523800679) (lf 8523800679)) (lf 1008911876090232843)) (node (node (lf 990878240020267148) (lf 954865384040333370) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730061) (lf 16845832224) (lf 5033730061) (lf 5033730061)) (node (lf 3293455) (lf 891803990382395424) (lf 3293455) (lf 3293455)) (lf 774704903586414620)) (node (node (lf 837765199679471754) (lf 954873080621727816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709622493385) (lf 1130514570432561222) (lf 123709622493385) (lf 123709622493385)) (node (lf 3547567) (lf 111063023042608) (lf 3547567) (lf 3547567)) (lf 94564040146984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008908577555300392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381414416) (lf 9150611991234194735176) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8523620439) (lf 666607513789169672) (lf 8523620439) (lf 8523620439)) (node (lf 3359063) (lf 972888582535184458) (lf 3359063) (lf 3359063))) (node (node (lf 702640716170477700) (lf 900814489246040108) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953559227) (lf 125352782102618) (lf 12953559227) (lf 12953559227)) (node (lf 7315742765) (lf 666609713886167052) (lf 7315742765) (lf 7315742765)) (lf 85767946993675)) (node (node (lf 12282224791) (lf 954863183674900534) (lf 12282224791) (lf 12282224791)) (node (lf 954873085387358340) (lf 134701181468692) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1007723) (lf 7231871355800711905300) (lf 1007723) (lf 1007723)) (lf 1026937272333533268)) (node (node (lf 15235063971) (lf 1116994970625966138) (lf 15235063971) (lf 15235063971)) (node (lf 123159128375440) (lf 1130496976098770982) (lf 123159128375440) (lf 123159128375440)) (node (lf 3162407) (lf 882798996459388970) (lf 3162407) (lf 3162407)) (lf 7379562406379015110684))) (node (node (node (lf 1089541) (lf 116554273030184) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 1035944469373599828) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 765686706262507528) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 1433759) (lf 94566456410156) (lf 1433759) (lf 1433759)) (node (lf 106115691405487) (lf 1117015861346893920) (lf 106115691405487) (lf 106115691405487)) (node (lf 1007699) (lf 7453178237092054122508) (lf 1007699) (lf 1007699)) (lf 1008900880973791243)) (node (node (lf 118759605043336) (lf 9150593966940080570422) (lf 118759605043336) (lf 118759605043336)) (node (lf 1646665) (lf 137998776008726) (lf 1646665) (lf 1646665)) (node (lf 3187075) (lf 101166076837910) (lf 3187075) (lf 3187075)) (lf 7114276875)) (node (node (lf 56628540153895) (lf 1008911876090413120) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307415701) (lf 1130512369530224682) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522861) (lf 107763146276932) (lf 3522861) (lf 3522861)) (lf 8486457122796149047324))) (node (node (node (lf 7231862348606289805445) (lf 8456454184) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135802102669463) (lf 1117009263874359380) (lf 135802102669463) (lf 135802102669463)) (node (lf 61029808136231) (lf 828753600028393480) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 1812111379) (lf 1116987273641803820) (lf 1812111379) (lf 1812111379)) (node (lf 175926222913568) (lf 137997836353544) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859795) (lf 828755799320117260) (lf 1859795) (lf 1859795)) (lf 102260621656075)) (node (node (lf 15944730714125) (lf 864793391492759610) (lf 15944730714125) (lf 15944730714125)) (node (lf 1777865) (lf 1130512368456482842) (lf 1777865) (lf 1777865)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913)) (lf 125352782102539)) (node (node (lf 58827831877675) (lf 9150620994035402981440) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287348821) (lf 138002266783818) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391803) (lf 7305793449980110340134) (lf 3391803) (lf 3391803)) (lf 8486511165991677591580))) (node (node (node (lf 900799099506311300) (lf 819749698637578284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638576115755) (lf 1117018059967332438) (lf 34638576115755) (lf 34638576115755)) (node (lf 2040037) (lf 101164197462024) (lf 2040037) (lf 2040037)) (lf 3391869)) (node (node (lf 5704491029) (lf 8486367065097252634678) (lf 5704491029) (lf 5704491029)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 7986798647) (lf 909804097925365772) (lf 7986798647) (lf 7986798647)) (lf 105562445267008)) (node (node (lf 990895282651824268) (lf 102263037804602) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 182526178525196) (lf 134703462531104) (lf 182526178525196) (lf 182526178525196)) (node (lf 3162391) (lf 107756703318048) (lf 3162391) (lf 3162391)) (lf 7084369465202851627036)) (node (node (lf 1351139264859291660) (lf 1035937872303800392) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14564368585) (lf 1130522267282505802) (lf 14564368585) (lf 14564368585)) (node (lf 3260743) (lf 891820483057057840) (lf 3260743) (lf 3260743)) (lf 94565113888808)))) (node (node (node (node (lf 1335429) (lf 954868679756480552) (lf 1335429) (lf 1335429)) (node (lf 483379) (lf 1117002666804592712) (lf 483379) (lf 483379)) (node (lf 1576329144852725838) (lf 828743704423596040) (lf 1576329144852725838) (lf 1576329144852725838)) (node (lf 3391835) (lf 7453376422963449479230) (lf 3391835) (lf 3391835))) (node (node (lf 1216014781417340934) (lf 9150485875051465343020) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 12953559197) (lf 136347495776346) (lf 12953559197) (lf 12953559197)) (node (lf 69826438324327) (lf 7305577262904345001996) (lf 69826438324327) (lf 69826438324327)) (lf 85771236130844)) (node (node (lf 14563860629) (lf 1035927976699150390) (lf 14563860629) (lf 14563860629)) (node (lf 1026937276696404100) (lf 137998641790996) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007725) (lf 882806691967041556) (lf 1007725) (lf 1007725)) (lf 116556688949259)) (node (node (lf 12013887651) (lf 8412616123096857378880) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 1130507971215212582) (lf 6107619411) (lf 6107619411)) (node (lf 3309863) (lf 107763145932848) (lf 3309863) (lf 3309863)) (lf 8412580074508629049372))) (node (node (node (lf 1409392645) (lf 1117009263874179112) (lf 1409392645) (lf 1409392645)) (node (lf 11437260579116744491030) (lf 8412724220483030745172) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1035953273856082082) (lf 882780298318970888) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408231)) (node (node (lf 1187857) (lf 1116987273641672748) (lf 1187857) (lf 1187857)) (node (lf 105015911309487) (lf 125352782151780) (lf 105015911309487) (lf 105015911309487)) (node (lf 679987) (lf 855760899175350284) (lf 679987) (lf 679987)) (lf 94567060717612)) (node (node (lf 10404368996933625331722) (lf 1026920779055136822) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 48933166948361) (lf 1130512368188047382) (lf 48933166948361) (lf 48933166948361)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619)) (lf 8456454155)) (node (node (lf 10847144912192639614982) (lf 105561572687936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9002984002601856041108) (lf 16845832240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309873) (lf 111061681160266) (lf 3309873) (lf 3309873)) (lf 1008892084881113116))) (node (node (node (lf 319495) (lf 123153758814248) (lf 319495) (lf 319495)) (node (lf 7010591510958326464662) (lf 125351037190230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 108203214782563297027211302) (lf 765686706665242632) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506547)) (node (node (lf 10134659219) (lf 7822257256844736544822) (lf 10134659219) (lf 10134659219)) (node (lf 12953567420) (lf 134699301601288) (lf 12953567420) (lf 12953567420)) (node (lf 2040053) (lf 765688909849247756) (lf 2040053) (lf 2040053)) (lf 102261695397899)) (node (node (lf 86322065875085) (lf 8265042167208377647162) (lf 86322065875085) (lf 86322065875085)) (node (lf 7181393995) (lf 16443015200) (lf 7181393995) (lf 7181393995)) (node (lf 3178765) (lf 7453340374375221149722) (lf 3178765) (lf 3178765)) (lf 136347898544139)) (node (node (lf 96218878664867) (lf 1116998269160849472) (lf 96218878664867) (lf 96218878664867)) (node (lf 66526963769431) (lf 1130512370872401982) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522875) (lf 891806189405732906) (lf 3522875) (lf 3522875)) (lf 1026906484061798428))) (node (node (node (lf 352267) (lf 8486340038001930223660) (lf 352267) (lf 352267)) (node (lf 11585104751532957909018) (lf 126452293746774) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61030211084331) (lf 7969849198544423469064) (lf 61030211084331) (lf 61030211084331)) (lf 3506557)) (node (node (lf 117108525670547) (lf 900819986804178998) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161633475) (lf 134701181403148) (lf 14161633475) (lf 14161633475)) (node (lf 16577781943) (lf 7010456383720266088468) (lf 16577781943) (lf 16577781943)) (lf 109960491647048)) (node (node (lf 104464276209814) (lf 1116994970223067194) (lf 104464276209814) (lf 104464276209814)) (node (lf 7449731147) (lf 16845226016) (lf 7449731147) (lf 7449731147)) (node (lf 3293463) (lf 111063023042592) (lf 3293463) (lf 3293463)) (lf 819740900128636956)) (node (node (lf 103365704237220) (lf 1008916274136957000) (lf 103365704237220) (lf 103365704237220)) (node (lf 16711885001) (lf 5460866824533992112136) (lf 16711885001) (lf 16711885001)) (node (lf 3457353) (lf 108859033698352) (lf 3457353) (lf 3457353)) (lf 864791188308672552))))) (node (node (node (node (node (lf 548869) (lf 1026920777309929512) (lf 548869) (lf 548869)) (node (lf 11745452199) (lf 8412724213885960978504) (lf 11745452199) (lf 11745452199)) (node (lf 12765696388194831515674) (lf 6272523563778688778248) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490125) (lf 972881985465417790) (lf 3490125) (lf 3490125))) (node (node (lf 1663115) (lf 864785692495446060) (lf 1663115) (lf 1663115)) (node (lf 105015911276715) (lf 1035951066443415642) (lf 105015911276715) (lf 105015911276715)) (node (lf 109412288176133265261609034) (lf 909801898902110216) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441023)) (node (node (lf 1237015) (lf 9150485880549023481910) (lf 1237015) (lf 1237015)) (node (lf 6778593349) (lf 1130507969470382092) (lf 6778593349) (lf 6778593349)) (node (lf 206716307161176) (lf 855765297221861396) (lf 206716307161176) (lf 206716307161176)) (lf 109960491778120)) (node (node (lf 10625756967207516209168) (lf 1008908579568877626) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1695943) (lf 16443179172) (lf 1695943) (lf 1695943)) (node (lf 3391773) (lf 108859033698336) (lf 3391773) (lf 3391773)) (lf 9150404801462079504412))) (node (node (node (lf 1204363) (lf 954873077803057192) (lf 1204363) (lf 1204363)) (node (lf 12550824099) (lf 1026937269984608340) (lf 12550824099) (lf 12550824099)) (node (lf 15101296856) (lf 738672811387830280) (lf 15101296856) (lf 15101296856)) (node (lf 3342687) (lf 7969885260326791331908) (lf 3342687) (lf 3342687))) (node (node (lf 1695889) (lf 954857686116761644) (lf 1695889) (lf 1695889)) (node (lf 69823350956091) (lf 9150612004428334268512) (lf 69823350956091) (lf 69823350956091)) (node (lf 1648386740300103758) (lf 7231799293808627335180) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 136347495235595)) (node (node (lf 14563844233) (lf 1035927976699183158) (lf 14563844233) (lf 14563844233)) (node (lf 98531217785703672605851654) (lf 137998642298900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007229) (lf 7969885233938512265236) (lf 2007229) (lf 2007229)) (lf 126450683002891)) (node (node (lf 125355869642914) (lf 8265096213702441074752) (lf 125355869642914) (lf 125355869642914)) (node (lf 46734814781461) (lf 1130522264866586662) (lf 46734814781461) (lf 46734814781461)) (node (lf 3522857) (lf 107764488896580) (lf 3522857) (lf 3522857)) (lf 7822320292945868685340))) (node (node (node (lf 13221568645) (lf 136347495612456) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957927) (lf 8486529211176512684116) (lf 101717107957927) (lf 101717107957927)) (node (lf 1603340847750594628) (lf 90169080676360) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3441003)) (node (node (lf 3288473609) (lf 1008900882987483180) (lf 3288473609) (lf 3288473609)) (node (lf 864796144299262110) (lf 1130480481410842632) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2056439) (lf 101166076755980) (lf 2056439) (lf 2056439)) (lf 100064014286859)) (node (node (lf 711654513434574986) (lf 864793388808405050) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14564270279) (lf 137999716401178) (lf 14564270279) (lf 14564270279)) (node (lf 3416479) (lf 101165404782618) (lf 3416479) (lf 3416479)) (lf 1117015860944044039)) (node (node (lf 1035927981531652230) (lf 1116998268757950528) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48934106488855) (lf 134704670638128) (lf 48934106488855) (lf 48934106488855)) (node (lf 3506485) (lf 855785095410728998) (lf 3506485) (lf 3506485)) (lf 85770363387932))) (node (node (node (lf 1630343) (lf 8456585256) (lf 1630343) (lf 1630343)) (node (lf 9076653868811560468630) (lf 1026943867054456918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15503777959) (lf 891787497708060680) (lf 15503777959) (lf 15503777959)) (lf 3449251)) (node (node (lf 12013723795) (lf 8486340043499488362550) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 1103489669972656136) (lf 5033730115) (lf 5033730115)) (node (lf 8121147495) (lf 891813890684928012) (lf 8121147495) (lf 8121147495)) (lf 954868679756480519)) (node (node (lf 103914386137229) (lf 954865381624414266) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624688778) (lf 16442064928) (lf 13624688778) (lf 13624688778)) (node (lf 3211535) (lf 118758262374432) (lf 3211535) (lf 3211535)) (lf 85770363011100)) (node (node (lf 783720904639398026) (lf 8486457146985404858440) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526963769417) (lf 1130514570298343492) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408193) (lf 104465953177648) (lf 3408193) (lf 3408193)) (lf 1116978477951549468)))) (node (node (node (node (lf 286739) (lf 864793387331960872) (lf 286739) (lf 286739)) (node (lf 26941055115281) (lf 1008916276150272072) (lf 26941055115281) (lf 26941055115281)) (node (lf 123160135106716) (lf 7453115184498247565320) (lf 123160135106716) (lf 123160135106716)) (node (lf 3473749) (lf 909835988728627270) (lf 3473749) (lf 3473749))) (node (node (lf 95118293082253) (lf 9150449846254446313516) (lf 95118293082253) (lf 95118293082253)) (node (lf 9224227824150620029082) (lf 1035953265466703962) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 109412288176132714901618730) (lf 738671712144621580) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 900805696441352220)) (node (node (lf 1252047979033059334) (lf 8265096208204882935862) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 125908377215173) (lf 1130485979774369812) (lf 125908377215173) (lf 125908377215173)) (node (lf 1121531563521802424) (lf 101166076821524) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116554004594699)) (node (node (lf 11208532131) (lf 1035930177333149754) (lf 11208532131) (lf 11208532131)) (node (lf 1843401) (lf 138002266619978) (lf 1843401) (lf 1843401)) (node (lf 3211553) (lf 891803996690890790) (lf 3211553) (lf 3211553)) (lf 837755298638151708))) (node (node (node (lf 1597587) (lf 1117002666804314152) (lf 1597587) (lf 1597587)) (node (lf 20669939732) (lf 116556688965716) (lf 20669939732) (lf 20669939732)) (node (lf 7181492323) (lf 7453178234893030866952) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 972886378545872966) (lf 3375461) (lf 3375461))) (node (node (lf 1302663) (lf 1026915279752052780) (lf 1302663) (lf 1302663)) (node (lf 1432213955031851066) (lf 1035951068054077536) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 974931) (lf 7010456379322219577356) (lf 974931) (lf 974931)) (lf 954857684640038923)) (node (node (lf 118757323341960) (lf 8412724203990356328502) (lf 118757323341960) (lf 118757323341960)) (node (lf 1035937878814244998) (lf 137999716368406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523800639) (lf 882787994900365334) (lf 8523800639) (lf 8523800639)) (lf 123151745499147)) (node (node (lf 1368103) (lf 9150539929242110165056) (lf 1368103) (lf 1368103)) (node (lf 1531270608053633044) (lf 138001058709546) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326251) (lf 972881984123240510) (lf 3326251) (lf 3326251)) (lf 9150485866255372320796))) (node (node (node (lf 11074183301) (lf 126450683035688) (lf 11074183301) (lf 11074183301)) (node (lf 135802505339063) (lf 1035944469642133588) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369543845) (lf 972867688593031176) (lf 15369543845) (lf 15369543845)) (lf 3285391)) (node (node (lf 1187977) (lf 1035922479409578028) (lf 1187977) (lf 1187977)) (node (lf 35738356162593) (lf 1130485978969063432) (lf 35738356162593) (lf 35738356162593)) (node (lf 2056419) (lf 828753600296828940) (lf 2056419) (lf 2056419)) (lf 900822189384204346)) (node (node (lf 1286173) (lf 8486367067296275890234) (lf 1286173) (lf 1286173)) (node (lf 14564270277) (lf 138001058578458) (lf 14564270277) (lf 14564270277)) (node (lf 3383707) (lf 972862187813208090) (lf 3383707) (lf 3383707)) (lf 123153758814219)) (node (node (lf 162730472685576) (lf 8486529200181396406336) (lf 162730472685576) (lf 162730472685576)) (node (lf 5839052823) (lf 138001461477438) (lf 5839052823) (lf 5839052823)) (node (lf 3424567) (lf 972878685722574886) (lf 3424567) (lf 3424567)) (lf 1116978477548650524))) (node (node (node (lf 9740205138888510980100) (lf 819749696221659180) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711688377) (lf 123153758814294) (lf 16711688377) (lf 16711688377)) (node (lf 15504023753) (lf 891813890416492552) (lf 15504023753) (lf 15504023753)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 864791189785149494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 1103500665089097736) (lf 13356277955) (lf 13356277955)) (node (lf 8523800663) (lf 7969876222341210996748) (lf 8523800663) (lf 8523800663)) (lf 1026926274868150283)) (node (node (lf 990895282651873428) (lf 1008908577555529786) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7315480589) (lf 138001460477984) (lf 7315480589) (lf 7315480589)) (node (lf 3326223) (lf 972868784883023904) (lf 3326223) (lf 3326223)) (lf 8264916049926136627228)) (node (node (lf 1417261) (lf 109957203279944) (lf 1417261) (lf 1417261)) (node (lf 136904298930389) (lf 1103500669249847366) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162439) (lf 118759604551728) (lf 3162439) (lf 3162439)) (lf 1008900880973791272)))) (node (node (node (node (lf 1106053) (lf 102261695397928) (lf 1106053) (lf 1106053)) (node (lf 1369129474381381648) (lf 1026930674659786824) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8523571287) (lf 738671711876186120) (lf 8523571287) (lf 8523571287)) (node (lf 3178841) (lf 118759604731992) (lf 3178841) (lf 3178841))) (node (node (lf 774698310208405636) (lf 8265042159511796252716) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12685107373) (lf 126450951569498) (lf 12685107373) (lf 12685107373)) (node (lf 893029) (lf 828743704692031500) (lf 893029) (lf 893029)) (lf 85769020735499)) (node (node (lf 819742003734659206) (lf 954863185017077814) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1026930679425286276) (lf 137999716352020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007707) (lf 7305658332095684329492) (lf 1007707) (lf 1007707)) (lf 116555346771979)) (node (node (lf 11476983971) (lf 7822320312737077985344) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 137999849750566) (lf 1728595) (lf 1728595)) (node (lf 3211559) (lf 972870989006962730) (lf 3211559) (lf 3211559)) (lf 7822284264148849655836))) (node (node (node (lf 872488965) (lf 1026937269984591912) (lf 872488965) (lf 872488965)) (node (lf 34638307680295) (lf 116555346821204) (lf 34638307680295) (lf 34638307680295)) (node (lf 15369789635) (lf 74770012176392) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 1695903) (lf 1026915279752085548) (lf 1695903) (lf 1695903)) (node (lf 106115691405471) (lf 1035953265735155812) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007667) (lf 7969687071156861091852) (lf 1007667) (lf 1007667)) (lf 94567328989228)) (node (node (lf 1269787) (lf 1008906380545622070) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 138001058545686) (lf 48933166964805) (lf 48933166964805)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139)) (lf 9329000538)) (node (node (lf 10846928731713944436742) (lf 1026926274868330560) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 121510330671253) (lf 1130514568553513002) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178801) (lf 909835987386449990) (lf 3178801) (lf 3178801)) (lf 954848890023739420))) (node (node (node (lf 1105927) (lf 1026943867054456872) (lf 1105927) (lf 1105927)) (node (lf 105015642841239) (lf 116556689129556) (lf 105015642841239) (lf 105015642841239)) (node (lf 13208400242012121219142) (lf 7231871349203642138632) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359091)) (node (node (lf 1812127763) (lf 94566456573996) (lf 1812127763) (lf 1812127763)) (node (lf 106115691421881) (lf 137999716253704) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859763) (lf 7010528436916257636364) (lf 1859763) (lf 1859763)) (lf 102263910252602)) (node (node (lf 18143888187405) (lf 7822320309438543102010) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270217) (lf 1130514567479771162) (lf 14564270217) (lf 14564270217)) (node (lf 3260681) (lf 882806692369694746) (lf 3260681) (lf 3260681)) (lf 126450951569419)) (node (node (lf 10994520700901422022666) (lf 1035933475868033088) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 48934106603593) (lf 134704671424600) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440955) (lf 7453376409769309945894) (lf 3440955) (lf 3440955)) (lf 1008892085552283676))) (node (node (node (lf 1138699) (lf 7084387488397454164012) (lf 1138699) (lf 1138699)) (node (lf 34638576050203) (lf 125352782102614) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876169) (lf 7231979435594699227144) (lf 1876169) (lf 1876169)) (lf 3416479)) (node (node (lf 10182981046450943836164) (lf 864791191127326774) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624729795) (lf 1130484879725854732) (lf 13624729795) (lf 13624729795)) (node (lf 7986667575) (lf 7231799298206673846292) (lf 7986667575) (lf 7986667575)) (lf 105561572507659)) (node (node (lf 10671579287) (lf 1026922976333479994) (lf 10671579287) (lf 10671579287)) (node (lf 1695823) (lf 138001997414432) (lf 1695823) (lf 1695823)) (node (lf 3211543) (lf 108856349163552) (lf 3211543) (lf 3211543)) (lf 7379517370382741323804)) (node (node (lf 1351139265060642828) (lf 109958277021768) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 16711885013) (lf 134703731294282) (lf 16711885013) (lf 16711885013)) (node (lf 3293511) (lf 972885277557686320) (lf 3293511) (lf 3293511)) (lf 1116987273641295912)))) (node (node (node (node (lf 1597573) (lf 105559156588584) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 109959619362888) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 7231790284410349322248) (lf 1843297) (lf 1843297)) (node (lf 3473755) (lf 7969885257028256448574) (lf 3473755) (lf 3473755))) (node (node (lf 1187979) (lf 900814491930394668) (lf 1187979) (lf 1187979)) (node (lf 12684992669) (lf 8456585306) (lf 12684992669) (lf 12684992669)) (node (lf 61030076833871) (lf 7453151215494289850380) (lf 61030076833871) (lf 61030076833871)) (lf 102258474024971)) (node (node (lf 12416376969) (lf 100062672371766) (lf 12416376969) (lf 12416376969)) (node (lf 1630279) (lf 1130507970007253012) (lf 1630279) (lf 1630279)) (node (lf 25502367852) (lf 891813891221798932) (lf 25502367852) (lf 25502367852)) (lf 9060434006)) (node (node (lf 15235113123) (lf 900825485704495168) (lf 15235113123) (lf 15235113123)) (node (lf 14295916739) (lf 1130511269750145062) (lf 14295916739) (lf 14295916739)) (node (lf 3326247) (lf 108862657577008) (lf 3326247) (lf 3326247)) (lf 8486367050803601473564))) (node (node (node (lf 4630683653) (lf 116556688949288) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 8486511196778003169364) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 891787497707929608) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 1140957193) (lf 94566456442924) (lf 1140957193) (lf 1140957193)) (node (lf 105015911309471) (lf 1117018060370149476) (lf 105015911309471) (lf 105015911309471)) (node (lf 13651140118577370775602) (lf 882782497342226444) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 837769590141796363)) (node (node (lf 10404369013426366930954) (lf 1035927978309894198) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1477229061188665412) (lf 1130514567211335702) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 3260675) (lf 891813891356016662) (lf 3260675) (lf 3260675)) (lf 1026943869403299936)) (node (node (lf 127005338427555) (lf 1008911876090445888) (lf 127005338427555) (lf 127005338427555)) (node (lf 9003002017000365523092) (lf 138001460478000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375413) (lf 118758262554712) (lf 3375413) (lf 3375413)) (lf 1026906483659030556))) (node (node (node (lf 581639) (lf 1035953265466703912) (lf 581639) (lf 581639)) (node (lf 9076653869361651925158) (lf 126450683035734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007367) (lf 7305676339897124077576) (lf 15504007367) (lf 15504007367)) (lf 3252619)) (node (node (lf 10403094675) (lf 837769592020877366) (lf 10403094675) (lf 10403094675)) (node (lf 12953567416) (lf 137997836484616) (lf 12953567416) (lf 12953567416)) (node (lf 2007269) (lf 882782497342357516) (lf 2007269) (lf 2007269)) (lf 102263910383674)) (node (node (lf 103914386186389) (lf 8412616119798322495546) (lf 103914386186389) (lf 103914386186389)) (node (lf 58829979639883) (lf 16845668384) (lf 58829979639883) (lf 58829979639883)) (node (lf 3195149) (lf 7453376403172240179226) (lf 3195149) (lf 3195149)) (lf 85767678656540)) (node (node (lf 102816082665643) (lf 954873077937373256) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426882121) (lf 1130514569895690302) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277119) (lf 909820588183650346) (lf 3277119) (lf 3277119)) (lf 1026906485403975708))) (node (node (node (lf 614411) (lf 837764095804915756) (lf 614411) (lf 614411)) (node (lf 11585104751532957843482) (lf 136347495776342) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 59930564976683) (lf 7305793433487435923464) (lf 59930564976683) (lf 59930564976683)) (lf 3539325)) (node (node (lf 10537312389) (lf 8265042165009354391606) (lf 10537312389) (lf 10537312389)) (node (lf 15235375299) (lf 137999716286476) (lf 15235375299) (lf 15235375299)) (node (lf 136356019617974) (lf 7231817312605183361044) (lf 136356019617974) (lf 136356019617974)) (lf 1008916276754251848)) (node (node (lf 53330676293661) (lf 102263037837370) (lf 53330676293661) (lf 53330676293661)) (node (lf 647239) (lf 137999850700838) (lf 647239) (lf 647239)) (node (lf 3195163) (lf 891817184522125344) (lf 3195163) (lf 3195163)) (lf 8264961085922410414108)) (node (node (lf 95119165653132) (lf 1026930672914874440) (lf 95119165653132) (lf 95119165653132)) (node (lf 1117015867454554312) (lf 5534653800828964536328) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3490121) (lf 972888576092618800) (lf 3490121) (lf 3490121)) (lf 954863182198259752))))))
set_option maxRecDepth 524288 in
private def p24337 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f41618599046a06da162cef1058a07bc28d81f917722f3403e854902f605e45a18b5b16fa1dbc02d80c9013a15a429e859917f62eac5ec8ec50a9e0b3411a82c297b303240e58af317b23aac76f45499de215240a7804b1dd63ade04080949d5704945be8151164d2fee032820b031e3aac0e0454996fa2f340648ef504162eac02e854915e63b6411a8bd9049a04ac5a18bfb1d6e04242ba85350b1a10840c14ed99dea082c5d5805d1de20b145e680c903f22ee403e851b05860b340c0858d0a6a15943b7809c8a933bd41058bab179a146c2a482c3059a3b6a2a4cef1058a2f340e581f91772063411a8ed90a9139ce1088e73036d3bde33785949deb148c28d82cb058e3bce13482e09de33bb41624eef8ce215fa776c5230a360804102808504123ba2775c2c50a46146c04f80a5019a08041028ee9832207b22f7c66f0bdd3b9e04e857f1dc719c42b342c5858a2f62770c58d03053b7e06b805b1dc53b5e0c0809d1d82163276ac51b010605223fcc7f902a6020458642c5979a06b45dc82c5172607c4586804b01023b5428d8b7d1dbe2bcc770814f0126028c75f8149046a09341258b5b16862eac06b818d1dad3b8602c80c900fa3b840bd817916862d6c3b78ee581ae0274771c5650ace15a429a85390a7a16342bf8579030604f4208810a9dc3146c16582c704960b3476d8baa9dbf012c04085230a42032c0d28093005a04940b78edd82f23aca76ac2c5035a2ee429185210a36029405580b504162eac5e681f117262c340258093029e3b5416182cd16fa3b6c57981a5024a00b4759816e9db7072c06481810b2615042dd82169dab029405581ad17720b145e68b9303e22c34025809304162eac0c680b5046a093476a8b429db301740db85950a6a15440638ed7000601b276ac04b034a00b47598b5b01ae3b5476b812515e53b5e02e81cb021206dc2bd864f0b353b56291852102dd3b4e084806d1da315d433785509d9f163c2b8c6710ae10b1616281a7172506b628d808503593ade06880d71d6d3b362a1859c9d97101476546458cee1912765c36517f13b262ce809d0a8615b2763c51b1d8d06b610481e8834f069c00e81ac9d53020c763454f831a06da2a4cea916850b162a4854f05893b1e072814c9d8b0844761c09d0b6e3b0633785648ff3053c0a88153164e2c3402480928edf0dfc1bd8bf31cee2fe22a7c51b015e02c416542c5858a152475f851105461dbc1058bab179a153c3fb8e430ff1153e0e58af30a9e11dc03a476f8a92146c16581790ede2bcc7608bcd03962eac35c8b929d831fe43f684170fd51dbe5ec8b7d16b6148c290812b024a2fec2138b2702de10840a8876e9d7f146c75cc0a3014a0b2a757c06504161ae60c781c0858b0b142a4c5491d5e14345ec454b80ca082c0c781c28a9311dc2a588d911aa3abc28882a30d722bcc3fb846b11a210bc2768eb90c7e152434385329d733ae422c46b98d72153c291851b1d7d152e75783d30a220a8c74c854b09d222d275fc0750256028c05286bd85c20b1a2a7c4cf0982011402384508a970a8c2888eaf07a63a6423b889f11ae1af428186610cd2153c2a5863b0bfa11ac3fc88d3085e116475c8af3099e13041a180cf060601d402284509d73072c5e64e9989ca3a642994eaf9d5e11d475c88d49d7b019c177832e9d733abc23b8bfb113a236423588d109da10bc75c86870a9218fc22b833b066e2bcc5f58ebb808e395a75cc8d90a220a8c2994eb79d662d6a75ac4ed0d0314cc340854f0ce719cc28f4eaf9d523aba759c51b1d63020c0a64eaf85462d0c5fd85111c86235c757889f08de234c21784e70a0a19842a7863b08ae0f1c45a4eaf97f63ab61ef88b49c8713947214eab84962f62754c24d17b10b1628d82c304de2f62161c2c5016a0b0a744c0b7058d066e74485d2833306640cd84da8a9b15343354e999d321a02753c4e70a053a96078812e9d47198c750c6770b813a7e33185069d3b152433285029d3719942a485e905a13a662a786610a0d3a5e18283aa9d2b13ec26e826b0a1d3a4e0c980328bcb17942e5c6830b953a46080816e9d1f170c1698e8d8a9217a2745c6811d131a0c2df41958a3e06542e1465b87b60c8c717461b8cb612fa306c6670c19161630d86830b0918263048e878d06186a30ac6830c293a1633385c29d0708240f24e81840e079a73fc4f1055208fa73ec3d71cf70e641d54e79803600bc18a4e77810e0e2417b83689ceb084c739c5950cde16da149c51b052e0a4a738c51b052539be14d852a9cdb019c1954e6b8bea118e327857a88bf117c23184da9cd31124733c51f0c66065633386788327064c0ca84da9ccb019c1c4832a9cc7038c1d14e6180c2397e1ac80749cbb146c4c94e5580c2395272dc40515d90d8e04382f106c539661c38067068a0bbc1964e5780c2033c72ac35300e9394e030838706960cb21b1c38506c5394628f82d10cea19dc2f345478cf215242e186750a8e198c71d4e4f8d0619ca726c5050886392e33186318cee18c2724c517093607cc723c51f0b66195433d4e458a2e0d742034e438a0a14cc3308e418d061a02076c0ed028d38fe1f385089c7b13ac28343a1873e0e840194e3b8a0e12c41164e3987b638ca71bce3711fa0f9c48c4e3787ba0f7c47f4e35836a0732719c323067d) (q (ReplayFast.packedGroup 6 0x3e4634285d58cee17527c6c059018a06040848bfb0b212d3e0bc820b058d085610a8b11169e3e445684b4f908a25c410a8b11168a2d340e58b4f169209a4094811b04962ca45a88f8d059e26e27c8c125169d3dce2908f729f1f019c1c382ef06553e361e28b589e6b0d241984215969a148c29080f102de2d144b88b4f04d2144428d82150f421e441678f46842b2d14291852101e205bc4b88b4f04d213042688af9010208541dd8f8d059e2d44126812f0082032c04a421581e22be45a280c912e22d3c11a8845024604ac5948ad100b63cd40e58575168e2d24337804b0496063c2db8b51034a0b3c0f782149f1b03d44d64f8b8cca17a27c4c197040e07b27c3c5051f0b147c33186770ce93e0e1168f638b8a19542d281cc9ebf19542d2497192e23d7c7b182a30a460b727c0c01b00823dfe0ba814a8a0f141c7bec6631e3b19dc78e4f7b953e3de6540841115653dde10e8e5d045d3cbe790822e9cbb17242f6866d1ee915362a6861092e33cbc28d897b1cba105c4b84f7589ca1412782cb6903963b6c56a4ee39e0a2eb459b8adf03b203147714f7388420f142138a6a80ef01dc5cb461d8cee18727b7ca91082e29ca797c5111ede087c7974f718b7e08b27b7c9411edb24a420b891e8b5b2fec2d646658cce19927b5c56d01393da65a886bd167121164288867082e2112305c6770c153d9e10e822e9ec307b45d84f5f859a146c7b08f5f1cb93d8e28d8f629ecb146c43f88d7054e22327b1c9511ec33d8415282ab13b53d864a082a711ed3d7e15488e89ebb08741164f5b97be0df45f14f578106146c7ab4f5982f20b2a7abc1eb03d200b405a8eb28a8f151c28f46bd82ee1af27a9c0830a363d4a7aac0830a3600dc01c8b07163e3d4e06f815d02953bee5a5848316ad396e72d8ad096db016c5da8b6d1df53cc61bf837b1e613d4628d817b049a0b2a7a7c0cb1e153d3606f8edc95f33d347a78af702a22be27a7c15702a62c427a6cb13168a055457d4f498a363d227a5c51b04de09b41614f49859609a41634f47843a3cba79dc4691cee39d279ac10901ae034c5884ee3813a3b8c2d545a98cde16a2791c4eb1e452bfe79d8afe8a7b2edc73b8bb48a6b017404e85690a7a16642b285350b6e3cd22a4c0850412146c0f481ed03de062c2a44f358a363cd42a74f45831a11540de4f4380ba153c0dd845517693d0632f85989e7f04245994f3d83962b5a79dc1f117013ce62c88f2b8cbe155278fc05d03963c7a03bc2c5035a146c7998f3900ee3cac0bd86bd049a2d241618b63059a047c08d8ad9163201640a88ed69e5706b4778c0771e723caa03bc51b00ee01ec03e8b49172a05e47784f3981922d8a795c1ad1662016c1628f33013a15942b485350a7a16342bc8f39172a2d8c795805b0a360424085823505860b340c483cf082210545d08a9f1cee120c5d14f398a3602141048f3783da06445bf4f35846a0b0c16682169e670df41c08f31974639dc5d0411180b6027478181109e57034406b8f2a9e5f08b40cd827c9e5b1a0c2e94f2b9dba2d22794c0b705953c9e04383649e4b03240638ad49e4708b4790cea30a09025e04080969e3f00e40364f1d8b8208b278dcba308aa2fb22afc6710abd3b0e76182129e332d245ab84551cee2d52727c4bf0a3e393c32b4ebf8aca027229cc1ef00fe017428d85670ad214e429e857f0b3206ec0dc8235001e3afc165813d0156053c04580991605165e2cb8f178ce216aa780cf010b3139d65d18aed1e1a031c73a4f158aca19bc2ae4f0b8102010404941738a461484020804302e516561c28f0a8a8b0df41c08bec8a8717e404e85450add001e2ca859d0a6a150c2a885f7000d3c4e2b4809c800f001c0384f118cbe17ca787c18b03d93c360c681b89e1702041b24f0997863c1e17483cf06513c1628d807b00fa2d345d68ef19d660824772c02d03d93b1e10481ec966f0df41c08b0b978a39dc5e146bd81063b1a0d6c6bd1dda06b41628b0b166e2eba5b6c0d101ae3b745a54b37858a1af4585820b0a46146c03e8b6d05c20b0c163823504b205e459b4edf80da000c0844edb808a39825b6c2c50d7a2c2c5de4b17810e0e1405d4b0b9dda06b410580650a36092c16581c1015202dc0bc80310316063c1b48edb170a016c7758b8116163b7c0f88afe96172de45858b570192054c1c18ee48d7b082c0328b17031e3bc410582c50a46146c35e817b02f20b84161823516d93be6781809c8a83150404e4bfb8cbe15e25b6c08117f63bac5de8b37966e2db45a7805b01ae03240848ef91e0715e4780c65f0ad115062a0856a8d7b082c291851b0d793bfe04e856d042a16f62a185bc800f001c1934eeb80f601f45a54b178416148c28d8b17058e0b2c12582e09db319bc2ba4b179db2148c105808117f607f416280a302f605e4775807d170a2cbc5a38b5f01920e0c7728081029e05440498049162d3b9602d8ee49dfb01b4760c09d1d82154277dc3cf02213be659b805b0706027277ac20b00ca3bc612581c09dd7082c03281c104962eba2c1c64f0b053b7e03e837d090622ec0ec85ab0a72159c04e80c9080a2d1276dc17b165d3b66291820b01022fec0fe801d1d570204066809697f7146c0cb81ec97b30d1418b42c5858a2e4a2a0c5410af604222a4c05d0a3602747628569059a) (ReplayFast.packedGroup 6 0x2c442ba857b0cde193c2a885b70ad62c640368035006e085c05180a9012a2c1258cc0c501b201640e58b4d00f62c62588c0c50302062428d8b39046a0b0c29182e101b22c440e58b4d02a2108458e812917912c4606281890a362ce411a82c30a460b8406c80591ec210847988b590216034c0948b109ec3035c0858f318822105442a4f1584ee0ab22dccf2b0b712e7e28d82cd173e08d41618e8c9dc702d4054851b031606347b04e8d820e03640be4b9f818a036402c8b39169201ec2d6857b0c9e15ac798809c9673036459b8b4d166e031402c807b0b5a15ec327856b16312cde06281cb0af92c6604e8563966e2f320dec1cb178906be05b80a906c9036605b80b50152146c0bc81af037a2ce406c8b9d16c62e7c5ca8f5703da07bc016803102960da40a78ba300fe158c1678b968ac73b7c77181811f1a164c746864f1632158c7a9808d160103664228ed31f460362769c07d00f201fc751cb030b2a2eda06cc84500b203645b280c5013a06f44228b65018a05e45d88b390aca15a4337865f0b1a15e47cb82cf1759036657d8b39037a016406c80030a81036657d8b39037a02a402c851b01b2052c06885409c7f15ac04e4afb80d23b4a06cc0691da605e40a78b39037a04dc0a48059013a15942b4856b01b219bc32f864f1e2a16342bc85df03e207540878b69177e060c20a82b081b32ce40de81790d7a016426984c70aca15a42b5866f0cbe193c2a8858d0af201bc084810f01a6036457d8f9d03061054496826104da2a841178ea31c7d2bee57d8f5316253c5605f80591e2a023259cc1af016a02a428d8b39173e3cdc5ca4b9f835e3cc477181370292016403e809d0ad2197c2f98b9f1eab2e8c2418baa9dbf00dc01c8b011ea62c625cfc1af1e6206f405b80a900b239dc1b48ba105c60bc41e7832506722e7a59ccfa3167217cc32f8569108a01647aa8b65018a3b7c03f809c9eab2ce42f9865f0ad20164034807d1da60272787c2cf042d2ce659c8edf908a08d40de8179016e02d405780a900b2146c0e081c7005a00c40a58369029e2de45ef8bb7018a01f404e85650cde1634233818117da0aa415283cf12e92ce64228235037a04dc0a480b5015e016459c8483038e114c2338f0717691ae605a80af0d712ce611a81bd016a02bc02c81c708a63c1c2338bf28d830ce419341bd8d7a06bc5988845166604dc0a480b701522d0c2418365167d06be35e8179037a2ce459580c51eaa134c26381af04ce016429182dd166a072c16786c11f3506f603481bd1da703147928b68837b3d5435e817909a6131c0d78267026e052405a80591da6072c5df8b69170a06f4327857b0b263e747d08f969da73d542be459d816a02a428d854f036e3c3c5b2457d80b215f4312859d036e003c0028ed28afb01642ac857d1dbd3e8e1c1876e9e033c040dd4fa18a3624b415388e09f3f2de473b8b769f3b164c2bd80a900b2146c084810f01a210440a5814f03053e5e05480590a3604240c080d11f2d3d560bc8f9d04723d540e58bbe9f3b05e435e80590a46146c5958b39018a0b7477481cb059e3e6c36482ab0ded3e6e35e8b2b02f22ce41678f891f3302742b2866f0b6e085a7c4c37b06fe2cfc73b8b3c9eab05e402c82391eaa2dbc062806d0aa219bc2b285751f113e5e0a7814a9f1305e45b780c500b23e2458f80d302160f3c5ee8e7717be01fc7c9c37b01393e260bc8b6f018a02dc05480591ea62c1c03c809d06f60d945ef4ee9977e08e459a41bd831a01f42b5859b013a06f424f876e970b146c5c28bad010a3ba27bfc36917893d1e0c882008bf3178c2fc4f159e2a0272782c04b03f206440d24ef58ace0272771c0c516c53a3606a80d316921af45984845810a174a2e1cf39030117060c78ef48ac3016405f808d00de3cac2b045ad81ae04222d2c07d03ad052610a8f971d1a25c47bf81ab0d7a134c2638149015e02d40bc826708d6070a0a4c2151f2e25c442280690b863e247c98f4703de1af404180590a46148426984c70a22146c0a48eb301be05d40fc808f0b4a099c1518e4300ee072c7828bad031a3b8a2d2cf891f2e21144b882150b86148c041851b0292148475980df02ea07e406880691f2609a47a38f750cc619dc2e08f990cd219542d281ef0d7a08d402c81af049607340638f9b16562d945b7807d054e04242d681da9f3714441678f691762390c084807d07063be27ccc51b1eba25427cbc2150d7a3e24041897100d2148c26984c71f263e5c13385d303f93e5e29181791e9208240fe4f898b8608544b8884500d23e247a38f9304d23e5c1258b7f03962e127cbcf571702146c5c48f65170a08347ba89510cc609d478e4f959d66037c0ba4f89842a25c474681a51eff1af426984c7005a063c76e82669d1b020c29185210a36006c027804b1efd168e74685a29f07148c1024f478b8625c410a80691f2609b413485110a3627644c882a71e8d174e28d8f888b87146c4c9821d045a3e0c288884512e208540348f930a36264c13489db04da2b147a3821d0d7a148c2e485bf0b8617b434186670cda174c2f4828105aa074c10685091eca0f4c1008f53025d3e0e288884512e208540348f930a36264c13489db1e8e1af426984c71f2a099c0d7821d059e3e0a7cac51105463d1a7c9c6bd09a6131c0968f4d04c1))) (q (ReplayFast.packedGroup 6 0x2e125afc07b00b202742b686250ca22d7c5e1838700ce2efc5e68b898a6212a41a4845306612d7e0de8b5f108a2e245d64077839601da5d9c07b00b202742b386710afe06f401a8003000a00dc09e8ba7161a053c0f7809a974f01ec02c809d0ad2197c2cc81bd03963b140db82350ae92d7e18f84c7099e11a45df8b9716be2f325cfc3cf16692e265df859b179902b605c80ad0a3607b40f4818b03de39ca5c0cb811712166c5c7c38717b92e261c38bf297030e1c5da4b6d85d203625b4ca9f151210545304b63879e042a588cf0101391cde0428b110e6d2ce65d5853116722a6c1e18323174e0d545024b5f88aa14c454d4b598ce218025a2c059013a1594337855100e200141764b398a621072597c02f06cd2c6604e8f030215096612c82ca960b021c1b44817810a146c79b47fb847215f203bc077173506f60de86c1870a3c9a2efc2c517c50d9604383648adf15e404a851b059608d45b68b331ea22eba1b2c0b906c90abe02c8bab17e62f345f581cb00760ce403841bd880a3e8c03d81bd102e2edc1578bdf041615bc36042af880a205c5db8bf91f4601ec02c82770a622f14063809d0ad6193c2ef87fb055d205e7d1807b037a01642028bc5018e02ac2e98bf904122f7c29880b9016216b42298f351e3516b604e856d0c4a194425441bd880a3e8c03d8059037a02742b7c0c7178906f620285ad176e025402c851b0ad2197c2bc8599102e2f7c1658235037a15bc5d148178ad6193c2ef8bf904ee14c41578bc50ff70b3c5bc45ad880a16b2360cba3178a14d60e585348b5b146c36041bd80b206f42a7456f84b216b42b747f983960bb23b7c51b010a07b401185230a3602140f481ed017606443b746c1810a1b023b7c0cd04091b060f68191171d1ae623383308b772ec45998bb9079e14c4532409595f602522cdc51b04ee14c44bf456f880a2cfa2a2cb4306fa2cfa296c3cf05d7016408542b188d606aa0edc14902fb3bec5ad40d989060d82054c56f0139025604a817d015206b45df40a982fa158c06c8095108a3bac02c809d0ad6193c2ef80d902fa2d3404a80b7016a02bc0548bcd108a2eb413b851b0a6225fc1588405046a2f141b48031038105f60be8095035a2dbc0ed8095108a06b40be80d91dd60164291851b16fa2c6404e8569168a2d9416e865f04ee25544a885f3090614b20edc17d16fa016406c809502fa06b44228b6f1dd6076c5b28483163202742b4865f0be614b41758b448a5b2c6405b80a900b212745bc8e7706d22ddc17182f1064e0ce45b942eb84ee05f406c8095108a3bac02c809d0ad6193c2ef82b1046a1ae45af41db9dd608545b2827703b616ac3388567163202720edc51b03b6083440b423b8a8a2fcc1bc8bf882fb3e8c06c8095108a3bac05a80af00b206b40be809d0ad6193c2ef823b059e3bfc0f782eb17262d1c5c0853104ee0aba175c18f038611ac0d3423b97122f3c12886b8846f3bac5a5818d05d906be1bd837f17be39dc5ee409595f602540bd80b50152146c0d78bab16fa2f8c11b8bb903da06445c9423781b22d6c03d80590ede02742b386710b5615fc05b80a3015209dc0c681d703de1fe4765813e835f2bec04a817b00b2148c1c182dd035e08ec03d809d0ad2197c2f9823705d62d8c5ce8ba3172e100e298840289030b3c4e442eb816a120417581cb17091206291817b05ba02d4054851b03163b8c0f68b850a622d945db8403859e10144e442eb8706016403d809d0ad2197c2cc852302f60b7417681b708aa08d4240853105d6100c5bc84050ae9120622980b7016a02bc054851b17ba2ec40f6803106650bae2988403059e0bac2ba440380f60e0c4e48b0505d710145e2423b8a4602540bd82dd070603645a48b51168a2d3429881cb059e1bdc58241af812a05ec1c180d900fa06bc5a48b51168a2d340e582cf160908de05b80b50152016428d835b06d200c417182f103da2ecc5ca82370a7906be1c18afb00b201ec04e856b0c9e177c2b386710c0216ac04a817b016e02a41b281ae846f115436041af80f60e0c288851b035e2e747718bdf080a120c4bd81d9153e0d8413c852d05d506be288851b0a6209dc4bf82b113261014201848108fa2e8c11d82371c9d025604a80b50152146c0d78b3303da064459742ed9d9206e20d7c095168602545988f890b360364594807b00b2144428d81af167e10142418a9f12f614b413c8b2b018a02742b386710b5618040ec836105d7126c17582ed1c9d166e05a80a90a36062c0c681ed1665025604a85bb0b361fea58cc37d07023e7a3fdc0950ff62dba588c48317612c1602c80c71f311fee04a85bb160a03645a2807b16d2031c5be8b690706152429a8b648cb319dc32c84be8b3703642cd8b448b3b0a9c3fd459b847201642d6857b0c9e166c2ce8b0583962da22ddc09516c515d628d8fa1054a0aa44bf45558a3623c44e482ab129114ee20b8946812b3a345cf8095020e3bc45cb41b185de0ed418a4095818a036405b80a900b22ce404a85910b26197c327853b0aaa15e42cc856b0b7615d403681cb03622d3403d80d7013a00541bd82e31efd15d606280b700b20004001810b0aea072c04e837b1e4e2f122bac0c5016e02d4057805900e60cd42ba8b851e1a0f3c2298331178515d60628216812b031402c8181029e) (q (ReplayFast.packedGroup 6 0x62c0decb2f0299062e1ad800f00b22d6c5a68b491e320e0406381cb070a2c141788b5306722d14003800b037101de03b884503b6146c0418095029a037c068802f005a2bec35e818b00b206f45f68b3f164a2edc01c807d04f23e8c04e427980ca01642b285690cde197c2a8857900de042419a823504f106f603b884503b6146c0418095029a037c068802f005a2bec35e818b00b201fc7c9800f0292211403280590aca15a4337865f0aa215e40de8483176a2c6c79f8039046a01bc19a8279838202e419541bd8aca19bc2a8806500b22c9c5f9803900de0cd4233832e80ef062c2968afb0d7a01dc2b78b0a80ef062c296800f029209e40e981bd0ac60df41af8076837b3d5c0f7807f0a36020c04a814d01a23b540a78afb0d7a016404e85650ad219bc32f855d0af206f42408edf011a2c040fc8b7e890301fc2bf41bd80b22cd40de8b9684f3120413c452d801e2d6c0ed8b4d16ae2d545a4807f06fa031c02c809d0aca19bc2a885b70396031c042851b0a5a00b40f5855583de084a296c067010a003c02c806d168e00d401d819100660bbc5a9418b8316211457d81db0a36020c04a814d01a21af418f823b001e052402c855500fe02742b4865f0af214b40ebc1d71685155602c8bb7167e01f41e78b188a9f2f145d684831799062e2ba80830d7a2bec28d8095029a034418f823b00b2166404e85690cbe15e42aa85750d7a166428d8083012a053406884d3098e099c57d831f0476062c2a78f570aff07bc2bf4599898e0c7c267846900fe2fe459f8f1b079e1c9a2bfc1cb00b23b0a2a7cbc51dd22cd45cf807f0221062e2ba86bd15f60c7c11d80590a9e062c13c8bc500fa063478d87f88aeb0c7c26384cf08d2003c5ad8b4908aa003c5a681cb0a62218a2b6c56d167910062008e4e8adf2e8c59f856d83961fea2a7c2e906f201fc28d8083012a053406886bd00b202742b285670ad219bc338865f0aa214dc2bc85990a72153c2aacb631661153e28d8083012a053406f80d10d7a01640c6801500722c7458781cb0472153a29cc51b010602540a680df175a2c6c78f8b948903146c0418095029a034435e800f0292016403f837d09062e545998239021215ec327856b013a03145b242798a36020c04a814d01a21af402c8bb904f201f47d1857b0c9e15ac04e80c516f9076e00781da836f2ccc7c68b648317131c267831f08d206dc0c542af8472150213cc059168606f45d541d789062cca0dec239021106de5dc84551729062e5dc8b95166614c411c893e827f17bc2a840d981063b940a6400f95f6003a056c5750aa9003e7d1800e80ef148c2ef8bb9010a174c5d582dd16fa072c167881e801f06f413c800f058a06b4056807700b201a426784c70a36204c42a8851093a07542418f3b109d02b600781ad058a09e40de807b012a016426784c7015a1dbc5ca81cb10aa214424e884f08d20c7c29e809d0a723b0a056c07b00b2027404a800f0a3602e41658235058e0b3413c8387035a15a432f856f102e01640e580ac801f09e40de807b00b202742b386710afe16ac300818b027e003c2ef8bdd1cee2f7c39b848301b20044009813d03b2053c0f781f1160e033404c400f80f6003a09fc18b00f6016404e85670ce218040de813f0bbe2db43608bde827f062c03d805904f202742b386710b5615fc0de800f8a3609dc36b8141027e003c06a814f03ae07bc0f8859b164e2c345c9804f16bd062e0c58845037a2ebc0db8b81176a084603283490d7106de0c58845176206f429181b70aea0b742aa41b7908a09442dd418b84f206f403d8059013a15942b385690cde19c432f85510afe18042cc81b7031608445ee8b9d0bbe39dc0e58bdf1e1a036422982e71cb22f6a108c1bd03a62e0428d827712f63c9c7aa807b037a09dc0a0800300b2072c036418b836e01ec02c809d0aca19bc2a8827903162f745c78b9d1762019c0e582111cb22f6c01d84808423021428d84531671062e0db807b00b202742b686250ca2062c5d58ba100ce0e1c5c4418b836e01ec02c809d0aca19bc2db8279037a072c1088085055e062c05880b908a625e442a851b093a25ec153821692f309e40e5807b00b202742b2866f0aa22fcc5d9848180e20cd4198421184f206f42918bb90a620b742408b648317021404e85650cde16dc28d8b1105da08d40c5857503d607bc10842af810a09e428d8a96836f01ec02c809d0ad2197c2cc85670ce216ac2bf85650cde154413c831f036e0abc13b8b9d0bbe072c22a8f0c855f131c2678469037a01ec28d897b12fe1b5c0a0813f12f2003c06a814f093a075c59382af03de07c40288b0d16bf033404941b784f201ec02c851b036e2e745d885df0396021422a8b3985da062c0f581ef1d8506de0de84c7099e0c7c234807b00b202742b5864f0c4606dc59c48178172205a0dbc1bd098e133c18f846900f6016404e85690cbe16642b2866f0b6e09e428d81cb16be0214761821703de15d40f58235031606da5afc31f0a362ee47a1845512f20aac54d4a9783da07a40c581ef174d09e60de80950a362d7c5e68a9717862c2c1c3876f175a120c4bd8a9f04f22ef47a58a9d1cba08b23b7c2090edd2a5e0d68b97179a148c26784c70a360c7c22a8469152e25e45c281d3090607545e288b90b2a08025c2cbad0412) (ReplayFast.packedGroup 6 0x128606b810980b6042224fc40d1d2108461c38210890b02147404481810a3a0a04dc0810135070603281c086cf021c1b341c980ca07220e2c0650389070e03281c2838f01940e341ed810a07b20f2c08503c9079e04281e683d302140f441eb810a07aa147c51b051d0eee27083ba865b019c196411780c6045a049c08101250266040809888a3137c22843c189c20f021dec4e107790ee627083b8877f13841df407580c201d223fc4dd0a1d0a4628d8290851b146c14640ed810603b20a3c083028d051604181448297020c0a5432f80ce0cba198c0670661100e17b8e648803033c76d4369801e2bca1afc00f15e10d6e0078aec8667003c575432b801e2b7a171c00f15b50b160078ad884f3003c56a423b801e2b3a11bc00f15a1075e21b8300836f031c0a885c31e3d06be2e281738caa16ca0b6c0c71e3d05ae14d81fc829b05b4294816a8293019c19940ad8c4a178204ec415115502560078ad680ef02745ea8095013a04dc26984c70d7a09844b8852305b201dc5e7409d812a04dc007809d1ed22b945ef8b6f177e016c0d7409d8a460b7404a86bd001e148404e8aed178a2de459f82cf02562fd421383c5084226d204ec173108a019429182dd012a02b40db81250256052402d814d016a028c03a833506f602745898b7b01a60f1413c409d8a42109c42280ad03ae0324167805b00fe020c28d809d0296053c76b41d78a362f241e28421136a25bc1538a6e813b016c03f8065005a03440e081c3046a114c084857b0c9e15ac2fa809d01920d2c784414d812a148c16e8845015a052402d81b700ca020c290851b1daa05340ba80d1019601d419a823703ae08ec13cc10b0af6193c2fa8e5706962dcc5bb82e7064908ee1e28b7a846f0d2c11d41d7812a3b540a7814900b601fc0eb80c9059e3b5a0ebc8451792153c7b9414980fe148c16e80950d7a2cac59a82cf0292151411b4149908a075c37840ad80fe1af40078adf1e4a2b3c56a805b059e052456580d306f602742b285690cde197c2c68579031204240858235082202b20a4c00f15b62b7c29185110a363d4c563820103e23d94443889110ee11fc242814882e7025435e8137001e05cc13c8f6915ca2f7c5b78bbf035f049403f80c9163e034c0958be1035e0f1458c4279812a1af426984c704ce148c16e800f0a421304268827915da2e8c5e28b79167e06dc0928239059e2c9409583bb17ea23b41d48e5717cd09e604a86bd09a6131c133852305ba02b409b835d12e108de35e8b2b166a0324167809d0aca19bc2c6818908422d020edc0d3021106f60078ae2836f010c04185230a42146c7c0418b88f209c20b9c05b00ba2cc204ac18b108a02540c5884500ca003c29181b715ca2f7c5df8bb10bbe120c06781bd00ea010c022804102e607f457f8af90ee106f6007835915c906de29182dd031621140db8bc516f22edc16781bc836f062c29182dd046e06dc13b81db019e019472f4275831e06aa077c11301dd08de29182dd108a2ee44228bad08062d920edc51b008601040b98af90f1e0d743c841b7908a003c28d8adb15be076c56a418b8316003c56880cf1db62d1a0c5c1b717be01ec7ad8bcf177e2dbc0648b9d00ba02742b386710b56177c0078ae500c2033c1ac818b00ea2ec400c82368317003c57285230a42063424181d903de07c4583818b1e1508de06780610a46146c1ac8edb00ea0074020820503d50856030804500e906de29182dd036e2e8c5e28b7900ba0b3c0648b7917f201ec28d8fa30a6202744e489550aca04e4337858d030106f613b8214836f06f429182dd036e003c5798ad51cb60b3c29889c8837b148c16e800f037a2b7a10ac51b129214ec4aa41db84ee0b3c4a8835d129106de202852305ba134c26381b6837b134c2638405036f06dc056811f04cd06de29184d3098e097c16c80ac831704940b7417d8ee60aa43c541498a5e09d4200409582fa085203bc35d0159003e03b8afb035a052404380950a36003c0a6802f06d202e41bb81b6801f052473b8077001e016426784c716922d545a681cb058a11a41c08455046e1a942a4414980ee052404a851b04160b2c12582c70a460b820a4cafb00ee025428d818b010605340168ec7037a01dc007814900b201a428d82c50a9e0e041be8f33093e128429e81cb1036075473a41bd831601dc0db8209037a01f403f8bb6837b003c0a48077031606dc104854f058a016404e85650cde154429c84830a6a2e8a0dbc51b010602540a680d1005a3b540a786bd00ee016416382cb03da0b3411a81b700fa02742b285690cde197c2c6857903020424595418b80ee0a8c0078b4d16ae2d240c5837d0bbd062e0e5800f16ae01fc03b854903b501de00780950a3601dc5a88083029a00bc0c5836717bd062e00780770292062c5ce88451762120c2ef418b80ee2efc0078b510a36020c04a814d01be2c7c57d8f1f0aa219bc2b2807f00b23e4a03bc0770316211473b8087001e025428d8279037a2d5213cc087012a146c13c81bd001e01645a68b291dd62d6c0638381013a15a432f85f3070a2c1417182f116a60ce41e7832484f3003c02c86bd169a3bac5ad80c7070202742b2866f0aa20e1458282f116a600ec19c806e831701dc73b835b001e062c5858b551742031c35e856c831701dc04380950a36)))) (q (q (ReplayFast.packedGroup 6 0xbfe17f84da8b5f03a408b459f819601d2107c05f08aa01fc241818d041e06e45d9859e841f083c0ec85af17671514252420f841e2ecc2524cc58a5a15a42434cbd8a9e16fa593c295164d32a60318061025d05662c2815897f3146c14a852a97d7125c5f54bf5977208ba5f9c4bb04612fb625784b1173d2fae183844097cf12c42824be386122b925f0c56f0c6d2f7e296856506e92f7615482d28137013404d4bdb98aa372419c8dca97ab0fdc23f4bcf87ce21da5e6c49b060a2e225e4c3fb08fd12fe25f8bc58aea0eaa5d3c593174d2f0e6828cfb02a6325a5dfc6630a091ade24986b687db0fb41dc4bbd88862ee62ae85c4976f0a6c040808504012ed610d822e976714f47b54195832a3d725d8c503175f198c5d6cea11eb92eae0458ca8974f126c28f4ba387360eb25d0c35d09192e7e1d68b9d845e2e5e2c98612972b15a42ec4b93803200a40d547578eae12225c0c519033d2dfe5c08b7f1a0e055465e4b8f8baa17325c0cb811a912e2657683aa970b14a41704b8199fa055c6574b7f82a2054c64c4b7d82aa33125bdc207032e070a413c837060e209a5bcc513092a127475a419f892a07543398f2d04f506760ce819f09b52dde03e8f6a96e7063c0e14b6f9d560a7c75b4b6d81ae2c625b2c07f06f6169a5b1c0c30192300a5afc179051605125a9c4ed0a652d467258504888f10b42234b4d968202ec0418e70968f0c2c1828700848b3e1471e423d847a12c41224b4581ae04ea30cc03f0c312d0e24184a69683021410480ba967f034c06b8c8a81d703ac7584b1980b62c6259ec1f1031a169259cc053089e06aa21dc43b166b13f426d4b3382ee039408b432d87120cb2598cef9021d2cbe0bc828b04120b02240c28b09012cae24482a303a60a32594ce850bd12c9e159822105192c962048426963f06d46e34b1d8856110a58dc39907aa0eb2589c5490c5d2c461fd8b0f8816109a586c4090a552c2e20483b8960f0824164432d85ee0cb2580c5b30c8d2bfe26e8afb853e14aa18ec5130a590c4e189801f06392be6029831c95e70134178831495e3086c2c9822c95db15d429a4aeb81ea0ec2448c49111212b963058631088212e41d54ae386160dca56fc2a704fd2b6e24a86730a9e122a56cc21b0552090256bc52d0ad212322d8c54f0b612b561ec8ad195960eb2567c07b00fa0a02565c5750cd6140a563c4e50a052a5e10482c6936b0a5c295497987a625c608083ba8ad715ac0adc0f502b51d5e2b4852c8e671ccc24987568e671d5c28a807b00fe01f429a86730af2153c24684b9080e1cca4aac12902dd22ae28f84ab0a050a0610e8280912301fc03e881690ef3e14281485180f601e4427c17f02b1205e216848c90270e6c20347f984120a2c7ac45f780ba17dc7888ecd00173c4c00581b88f1f01fc1be85a68f17006c0d24773809a3ada038c327027e01c2086c05b079e177c735810c8edf055c04642ad859e0ab239bc4df03551c9e1678f6b015a0ab2378c40b02e91b5e01d8339064e04fc03746bd8d7a37ec19e8df48d7b0ce419d8df68d7305dc07281448cab023432a81828d4b011c72a41098472042221ec43d09b51a0e206852a8cff0bec17c84da83e714ec20d41af9eba06bc0f9467d80c605ec05d467b9db23b8233cc3830b4d19de05c83948ceb005c75b467180923ada337c2c9044239c2333c29f0405197e15b80ba8cbb0b94192465781ba045a32ac55f0b1d194e12d825709b5194679c81828c9f087413d46498aca0dca321c0cf1cc106c602881b08c830d24736463f870e39b231dc22d1d42179c1684635870e0e52319c1670a5518b60fd852a8c5703340b48eb68c4f0bbc18a462580620c5a311c4dd0a55188602080cb1cc1186e2d38ee08c330ea407b461180460692303c04b1d6d181628785be8c070e1c0a4460180823ada2ffc59b0a3d17f673384468be7012c0668eb685eb147c2cd82d285e70bd417984da8bdb053c75b45eb8b9616fa132c39b1d2d097612e84cd04c90bb602e82ec8bc70174588400780be001a2f0c05f1e89177e1bd8f068ac301e42b045dd8a26390a2e9c00f1cb5173e02781a48b93144c74c407180b201c2036c05900d901be02c806e80e70164039448f8a2a123a245c5150915123628a848c8913145424444878a2a121a09dc07b0275076603e81d8827b01ec09e414180f60502193c05f064d023603c808c864b017c192432980be0ca20dcc05d037106ee02e81ba8217016c085410d80b60432087c05b021d0d8603f836084f7146413d44078a2e101a140c519050109fe28c827e84fb146413e45338a2614ca2e1c6670c3516ee333863e8b6b199c2e745b38cce18ca297c6770a5d16ae33b86028b0f19dc2c345738cbe15ca2d3c66f1d7d166e2f685ea8b3317b42ee45938bda17222c5c5ed0b6916262f685a68aff17b42c5457b8c5a18aa2bcc62d0c4115d631686108adf18b4303456d8c5a17fa2b5c62d0b1115a632a86488acf195432045658caa18122b1c6550bf9157632a86348a1f1a0c287454f8d06190a2a4c6830c7515162f186528a7f178c313453d8c4a194229dc64f0c4514e632786188a6f193c2c944c18ce2130228fc67f0a3d14d633e851e8a5f19d428f452d8cf6147a288c6790a3d12fe32e84be8a1f195c25f40158a7e0052260c5370029) (q (ReplayFast.packedGroup 6 0x1dbc60740b381261554005800f0142005c1bc81fb16de0094069833501660284030839507e2160463283cf187a17b60648b188b03349c078806118060534182869283f719442aa800b066a02cc05083950b0210941f8852b00c2137c0fd8ae68b53138426e83fe8b0302c40578f4900ed00960598061004a01fc2c08b0506b516062c0833501660284030839507e21a8c346830515cd160603f807900c237ec607428580f601e403e80b1015e0184010802306423004603828503ca0a7c0a243218142005c5b7416d8aee05b477a42eb846a2cba0b6c3210215002e00580930672155419a806502da3b946b5416d8aaa3b8c00580930672003c0698d750b0205b2005c0930672003c2aa83350166028402b82eb00160e5406280d3004a005c20f83f10b520c54069855317f616440c1815719bd0b5e76b82d685d703140498339001e155406983351c860fc417585a98aa6107c06280a1002e2fec2c885ed03050bae20f800f01a6024c0328b4719a2055c33d855280170314069816d039615447958ed91dee0bac1918321001516062a88ed90aa515c61d184da8ab3055c0a88cb68aab003c0788ca885af02cc0508017072a2dbc16b852a8aa70f3c085428386120f5c713409380ce16046bb800f00ce018c2c08d3101a601946b68283015e00840b685510b523b640848d7f0aa6053c0498cc119662d7c0a28d7104e62cf2049c00f050616040338553029e01946b6816d0ab216f40e580c70142005c2aa80928aa7019c0318d3101a601946b6816d0aa615c401c833501ee0e9476a83051b01194600780f11ce5160619a80b301420e5400785810ca2019c030833301e2018c33a812f0d471094622467580ce005c011873717191946141800f018a00e42c88f2b00da163c2af80670ca21dbc0f786111cd6367a308c0170c211946033806519a605b46704581883e0a0c0628183015e053c0108067001e16040a38cb28b03053c33a44c180fa063426045738ae6160216bc025002e102418a42839dc201840338ae90666003c07883350166009400b8ca9084a0fc418a8c4518fe3034582836d1905043e26a83be801f0cd405980a1072a003c60f810f050601840948c148507043c00780611871043e141800f1dd2307c0338061021e06f45708c6f18da0dfc172842505ae19446228c0a8ca3015c03c80c101510b5e030806718de018c61483cf06fe17e4194845518e9043e0078c1f00ce018408781291841043e60f8425021d07ee19a8714821f003c60f81fb0542043c29542a1816602bc0318061004a008411d8b051d660f3c2e9871e83f701840948ac8821f018c030810f02523042087c3cf06fe0a840fd85290a4e148c0308057002e008c286812917fa069403c80c11cde38fc1388463046a043a0fdc017004607ec0d242a1879e0dfc050801716de0a84030812918350a8606482a1015e018401086b1053e0a5c160814517fa304c03c8b6c8543018460282990582305a141c00f183e01940308c5502523062007cc1f00ce0194351800f1b9604a468b400f99ee00ec351800f183e019c77084251a320a0c68f8bd30a560a84160c021002e0fc408242a1802e008c14f81a51cad0a0e0628425083e003c033806302522c8c67c852b05820a8468d81cb0ca2053c14142a185ae346c68a8d208507019c0508017012632740318cf9018a0a8468d81cb0ca21fec0a98d2105063402160c06700c633e459180c5001e02c40578e6f052e346c0e58b370ff608d41608d209a33019c68581291af5345611c8b368ca319440364cf78d463ba460f80671c1204a469146a3866a307c774833919ee04a43514cf780c633dc1e78d148d470ce4774806500c634f46e486a31bd134561bf800f00ca018c02b8d4d19ee34547218425188a346464d807900053ba67718c1e9dcb009400b8315016602841f883949dc70cd47638ee09a4f02bc0108eb10532051a611c5930465307e7718335004a008400b8ee10816102418a8c1f020a308a692c4e90a0515362a683aa983f008400b810500ce018460f8c21067a348a60fc33b066e307a611c06700c2308c69383391a49108e0bf84228007031c0e585a716321544001806c8d470f3c0e586a29dc7109c770c3351c853b7e0c682ec9d932ee42244e6b839639aa622c0a1002e3b22602c0b100c2008c0f781e5188a301276dcf2117690d0e2b18342988b07c46224ed7804a005c27084df06312d1e19a8ed48e2b2d1c18387149dab009400b83149d9712c41174ec996de14aa763c025002e0fc418a40098bea3c442318f130012042a762c5c51ebe073a75fc42d0922110a75ac56d0cd53a6621584409a9b009400b84e109be0c645904675814219d2659ccb31a9a05546604cb382ae05446594e8d89be14aa615cc03182a2ff40a98c1298073a34601815518553a360ab815118013a0e24c844880e3004c00280709d030a6c1704e758df203d43474e7380c60184096463b843618ea36bc2e50dad39ae03380651b1d39965dc822c8d170b442cd868a9cbf14ac20683149cbb2e5c7b34e5b8396366a72bc0671b5139560e58dea9c9711d40d54e43816602841ca4dfb816600945824007800e06e26e3c1ed03ce35261108d07852e0a3a682c2e5066e0c9267ec46716e50966105825899f7030c7894141880a05025d9c05b1ed5) (ReplayFast.packedGroup 6 0x3cfe1ce8a2c978b2f1431b4f3b8732298a79bc11702653cd67838aa89e6707042344c118872304278fc41318493c6e54f88d7158a2acc28b849907c6151a2a6ca9f158a2b0450f839b1882153278cc3e106120eaa787c13703a639c2786c4e710ed3a9e1cd8b889a571454695454d860a15347534f0b882e299a784c3d914dd3c1e54a8f03882229da618c17f18613c0624b852e9df722f420988c49df3124c601466f828e19bc148481783a6205a778cb9d07613bae1108b27056613ec13582af04bd3ba619183df1dd130d61eb839918693ba628186690ace115a772c42b09ce3932771c21b09ea143a609c42f093a304a62ecc5d1479301e6038b1a9dc30e6476bcc3517693b561ec83e513e13b2e6548e3c8a0f086c2834bbd977a34c2763c21b1d673acc2e2822c9d6710b42ae84429d3b139c2824e9b8a2a3e1a735c4930a2a300a17fc3a90e6d0bf617e82fe9847308c28f4e578a5a15a42434e4387b20f8c5334487885e12742434e2781160dca6fdc30b1b4310b428a85fc95e32bc428f4d75852a0884159828e9197125c24d88ca9ad7126c5a34d4f88a211dc18a4d4d81ea2d5269cc00b0d8534c610d822c85eb05fc17a4bed8616024a5aacbed16a934be00f8eb698630aa46184d2b8926151a694c51309ca348e24b8f869a4303d476d4d19856609a416c4d178b8e164c2ba851f096a0eba576caed0761316e62d8aa69a2b124c43b4cfb861639ea67cc2fd160933de28a8ce1892614ba337c1470cdd337e26f89b499a31454662c42d092232de73384429953086c7be4ca78a2a10b42488cc4994b2a24643c3dd14c126d628d89b4990302dc1644c7b882a2972634c5d709ca3a72632c3e707be29aa385c00b0e15318e00587088dcb002c3724b3d89d22cf2389c02d005e1c4c0f64c47816a02dc6234c61841205e41634c5d87ba289a40bc491102d316e1ea8a7498af12f41164c5389e20aa4299419b8336193a247c515085e13b42474c4d8aea18da358c67315ae3a1c3584c478d4607b2622c3d907ca27da620c3e307ca282a61ec21b0c0a2ed261dc261186f05dc072814696ab140c3318ea10c162d5261acb97075930ce7be850898633a3c5da4c2f8a26300a60ccc191589309e29785110cc63a147658504984b105c5354c2195da0eba528c413082a288a4efc3dd07ce277a304c39b102618241d547cd81ea1f3232dc9eb14a2196c5164a69882e29a260fcaa1183710445414c1988262a7256ac39915a9305e00f81aa813302640994c15804602c40f642818502170e0cd8f5c891f170c2474c138646115a247c42f093a123a608c19108a1303e1848e7c981702c40194c0987a611fa56ac0f515a92b2e56583aa95ab13a456a4c078c26164c5da4c05834611422e1c5c30c8d300e29786631ee92cc602d8b3095af145456b4c0187c20f8c50e4bff89ca39325bec0f516f91a3e005868e96fb0ec45cb823296df002c37c4b6380ea04b25afc197040e07b25adc3e107c60f544fc465b893a196a5abcf910a652d2628a849116912d561d68b4b897a08ba5a4c42d15ad2d1e28984e510ed2d162748876967b0f7443b4b3780f233ea597c0c50305155624885548edf00f43b74afb81923c3a2efc05f0bbd158601b856087db10241f647378922111a12cc17b04b11c8e0638b628e2b03345b741db80b6076a346c07b00fe2d5c73b8b5500fa2d2c4228b4916b6133c263868c8543018403382a106651ade24d86b68b3f01042cf462b809218aa389c0b916091ac625c84068ceb19d43a246a380622c12349cc4d03963682346c45508d21cca33dc5130a2e1cf233ac72908221cd232ac22104bd194624c8b1c8c2300b400d81aa8c03063c0e2458189b2098a2bbced100dd026632b813480e3033404c400780e2001a2acc04f0209155618584468983126c45144858ab22df46a7448189e613a42778ac2884b032c3004321832206a216bc2cb05920a5473842af832e1212142cd8f0396367a0fdc40b15f5079614e82da8127125c220408d811a1c4c1ee870c811b0f8c1ec872280af086c7274025892e3932007c4550371002e2aa8ee10016024c0078335004a0ce402b808d084a018c030823b0a5502360318ed71675015e19c803900c6018411d833500ca015c0468d2f1a520b5c1bf8ca51a5601e405f816d83963bf2050c55100d9023619c8335011a0284031801716de3b1c653408d818a00e420f806300ca055c0c186550b2207bc795806d0c2202340e58d32811b0ce419a80631d8e34e2012c06300c2002c11d8acd004a0c841428bff00c60184005809306fe3094007803d0182055c030806300ae3bd42af808d184e07bc308410987360eaa059ce9b0a11002e2aa8ee31bf6002a012c4250a55002e04985550016009400780d300ca018402b80b302da0de4174810918ae30f46328c7701920aba084c0d300ca018402b803f03ca30cc61b8c3b021208e42a0857716c6130461a8f051861079601f80d300ca018402b81e518c6314c08482390aee150426080c118ba30247828c4683cb034c1e785ec82db019403080571882316c6348c7b019208e42a08381190d02ce04985550016009400780d3016201940308057004602cc6208c5b190231a4172803f019205b4777855f0982318462681fb09020794617827302a22d120fdc1ef03f2))) (q (ReplayFast.packedGroup 6 0x103428b82990202127c1dd8137072e3eca39bc73707ea187c00a85171ca222c44658b448e6f187c24888aa87eb187c60c84e507ea22ec248842d1c990fd624c8c1b1832144c30f85110b662d1c1ee8ca51f5a0fd439b4c1b8c3e306427285131bf6306c45d849110ed306e60d8dfb87ba0f8c5114c1b893221da60ccf430c3e3dfc59e8a648c3f187c209861f055e306a30fc2af14c610541578aa087eb0c0c1fa42ff954e0abc14c8f7f18320f8c78d84910a3e14b42c9855d0c3e0bfc45f4c1999a2295a553cc19055e00545534c19855e30646fd8ab098330abc60c82af1bf73ea46fd8eea9f53126424888d49f430a2c1334eeb855e334452a42ff893208cc17f88aa9ca3126445548a7893212444534b3589e213dc53746058c72162471a42af802a2cd43028aa51182145424a82af1dd62bc449742af966a00543028aa51182125428a89cb1f42215c10682af1ca13e863028b35002a23045528495125e3e5c5424605966a309459a82990c0a088478784910a2a19cc2968e410a9e15745958fa1082e1cdc183847913e13e862388a869e1f124428a8a8d14de0e74339835d1d0e3c3a302cb35092218147d0851515e23e8e20b89189f43124428a8f808c0b18145464f0f880e3c3c5a44605885a145449b860514dd3e0657889228c0b086c1ce84f70c0a34c27acc413152115b62b686369e070f5467d4e8b841a392259ac015166a2f3c7c08f02979f3e0454a4b35966a104c5e74e4f882222d25e7ccd108222a0259ac0151efe2cd42a6852d0aba105453085550e6e288c1818f9e966b334454f409d88260272583ce8b1a6128262098fa2940310b424448179d0607d42c5c58b0c711d2e28b851515211d1e0da8458888f0ebc62684468c93145c500437186ba0dc230fc35d06160424304860f026e15a440b8e708a9b124c46545358cfe0522260c6490c3d10d605b8394886739c4583828e886313b44fa401588ea0052132c3051cf9078e7be8ab4802b11dc0f18014848b0e6c1ae83e1060a0eac1b8813b8aca183a079c4af10ed00f62758f86802b3ea459a80151efe00f47d5851f0b2603cc698892a81e703cc1f084c081e7104c510403d87c600f47d884e50a0e126c2498872807b0f8c7bf8245007a2d1c496403d87c6091475383050826242200acfa9166a053c4618f7f04e614d42b785750af2099449a8a0d156a1d2c3a38fc315162ac421a821b060a13c4727835d06e63f042198431007a03cc09d8583002909967bf854d04ca0f9462089fd06ba3e842358a0884cb14d42ba824511fe09944914b359efe30447a28b351476278451c84e5179d2cd67a28fdb1eb20f9c59a89ec9eb33dfc1228413122d3d1624d8493114d30465218a451faa30ba260c3051d4d078e26081e2886b3f0c5458e451561078e7d48f451f56088414c8f59086a3f247b4801d0062078c18a8c109f933ee429a85790aea04dc7ee8a03060a39f453144359f563ee429a85790442146c738828d026e0a8c7ee8a031f920c141f08435072e2e227eec41310260d745624f599f563ee4339854f15162ac41ae846b1eb13f6e2098a589fa3182c2978517096a14547e883aa9fb3145c28a8a889f6b12bc5c4443589be10d259acb4707ce104c4f04435886a2cd27bfc5151efd15365078a8d1fa60f9475344c1898211ac2a648ab9156164c7da822c8a9b3f5c7d8854d0a2a2f9e28f852f0b26198c5f34fd7985e230c7d2c4131e87124c7d248c38926126c46144c19f5211ac7a18c2f0982104c7eac49314813d0e7a18a56910f104c4434fd3860a283a5f3cbe704593f461828a00959712f42588aca9f9f145c28a8a369f9b13ac27389129f9729141f389ec9f932a8454e88bd16f22a627e3c21b09d608fa76aced5134d3f1610682d09f872a2c1cd8a429f830ebc5214ed587ce265a717ca0d156a2ac45368aad06461274717465b87fe290c52c865b14a92d6e1cc8b8893bf3b545ad89df1f813eee7dd828c9dab3f1476a8fc29f8b289452183df13c53f0e50683d714d93f0651683db13d53efe27284eb09ce24fa7dec28f052202147ddc227045200ca7dcc5170a2a2a727dbc5170a2a24a2455c66d11553ed625b84b110ed3b3e07b8ecf03053ece3398e871c893ec6249849b11ad3e7e2068f9e9f5f0f741f389fa9f5b2d1c1f389ee965710bc24e8b2b16a53eae249849b11a93ea6206829909be146c29543f5881a04041fa83c09f4f04040ba4fa5893622ea7d1c41513651a2e34585329f43144c72b42af854613ec1108299055d3e7e1fb8f929eff144c28b8a9e9d4f145c75342d58a5e179c16a42af851a0abc7bf4f9d89ca13ac4a04f9b9c9a198c25d8f1c9ccb12c47324f99892e2742612ca89184a2aca7cbc51715e13e4e08083c09f23068c0d080329f1b0f741f389f69f1312645a34f359e6a3e04533841715093e062098c7a9eff09b432a4bf39d0a2fca553ca93157e104c5534f7d882e104c5364f7389263e1a7b4ce71051e08240f34f65892210b45ff4f6189ce13a453e4b51860e2d427adc051062d225e44b83df11593d6655a848715593d561fa83ba97bb05fc5ee4f53841a39427a8ce851a613d2e26e851b044213ec26d4c119822079a7a4c4931d353d1651c8a590826290a7a1c515148a294c4f6849309ce2f3a31dc2a90c752d462488b51088d) (q (ReplayFast.packedGroup 6 0x221e02584df033610340ee83bf09a218b4755487d9efa298c20a8a8a833f08740cf45e1841a214a163c99b060a269a126ce8f0459066e0cd851b09be0a64553852b07fe05940b482990b3e3a2c138812f0442093414742778a12198c750823083c731cc6f781cb1b9d066e163819b07a62c3a0cdc2c70336077423584df0bc21144267843708722a9c0f5816303c609da407c8bb093a22e213bc27714b2288441283051b2909de7d888aa83c70cbc36082771efe3eac40781e30a3e2e242c98f5d1da909de0f5859f10fa14c46da8d531b7a31446dd8d99080a0ce413b895a90fb3dd43318ea10bba3d744b2887d09363f4212fc25f0246099a441c20b0385209678688d8901f396c454474d89e22b6239dc3cf16d90b1e16385e18096066c75542c78bc20b1c4a2465b910e2222163c1dd08d6066c2f080cd072a02e405b82c713be196c29883ff1b5d196e7bf865b1f5619cc7208b53054e209232dc5c907fe28944078d83059e37da2f0c19b08d6165e7328f7f11063ec42a38b7888fb0a9c169420f9f8a2ca47ae41ad951a29147e9810883370774235859f09be07bc14f899303362a9c267845106ce07e41ad807705c60da416181ad065e120c11a82c5066606342f0859703b1066e0cd844d033610e4047829f0e75066e4ef81dd08a206844c9846b065e07e4044847d06ce083c32d81e31296066a0f1c1e31e75083e619808f041d11f63a6847d16ad264e14f81dd08d6137c21b8993154e13441c6859506620c024c9c9df132517ae69885eb15b1264e0ee846b086e11440fc899296af30545508a59156a09145624acb88aa1b5a4c9c08f01121b0431a803106020e5c0cd820f183e252e10e8824841f0ffc23e8a251596203c2ee8383072a02e405b81c3058e387c6f98dd31c46083c6f1480f860a203a23ec4b11efe21dc10e899283370ffc7bf874d128a30cc11685c70b2615d428f894b17be38bc0cd841508fa29fa4a5c94b12cf0eac512495190a60914417494b9daa3d7415385bf1c822d4a4a2c9671eea198c7508f5d128a250c4a58949048a25423a6cb5718661d320eec4df03ba146c14c868303ba146c26f8299154e005402683151cf20774047851b09be0a64553859f089e14ac1ca816902ca07f405c80b71b8e146c72f82f31a0e10cc759c25b0259397e1ff8e5e9b8f00c428d827104420ffc6e382f304b604ba745c1690269397e11082711e6d396e4d7896b14aa07540cd49738926295a46dc2a711b520964c2841512e5206e24d81f6901f397c1538eb28ffb203440d82a510491676407859d0ff930066248e5b1b152de678689dd10d23a2c5504a1987c230045bc8a189d5b27341538f1b1d5a26124abc3e712ad3c6e4d782a712d53c3e05280a3058d3c3656281d513293c2e1ff81349dd73efc43b422384463baa60dc0650162306a0eec1dd1c9f013475548d3913a23141f088a890fb21f424e887e913f227c46c4883910623644698fb10a323c32463c113025d22fe4638e4f117d077622781dc9dd708940194d1595063454540480f85520aac4074e5f9412266a60aca1f1a562882001c05d00051d365628fb90e9907761b181dc944b2944512473b83fa19dc0f641dd853e07f4026829f09be077405c80b70e7607b20eecc15011e01342cf80811cbe103408081dd07760fc4047839483bb04041d083b303ba3bac05d49938926264a72fc04d011e0a7c26f8315006207b41048077154e0e525efc991093a26323a6c49317bd091624982448e7700c454b80771cbd1cae3a6873b08221caa07ec40d074200cc07e83ba9d5b0f844b04e3b8c2615d42c9866b1c7539967568e651f952d5e6198b56983f307c55a4eeb826a09c408a812e9dab3b544b54b5396a62a642098aac9dab0c144b04b5794420c1452c427f854e2d5c13f4eb392b6105c4ac48df854e0aa446f49cd9d6626844d783e113993ace76a83e507c6266a756ca2114b20f8455a4e6587ca0f8c5074a25944a105c518422b84560bca728c945055623b24b3c9c7082627324b2c965082e259a6fdc5b50d0d3296205862281c3038407184da988b20bc41e83d7108d066e7ae82a703352ebe5d78f74960f2c1c629484b836a39fa27fc4ff09b5127e24f884a984b216c0da8aac9837018c05782c704b92d362828f751ec12d162738a7c954f102c29549e182f625e61ff812e8cbf0ad432f489f9d5a227a449c89307ca0f6444a489391420f7c44948d7988a27a41ef8a2a9197232c1f283d913dd232e51183df13c1229e1848da08d57002c3554737871a0e4c5a6458b972e0422157c58b03ed078e1cd8f3e802b078c00a82af150a187e7858aa8855f078c15780150c3e2aec39b83dd14e51cde00a81e30c3e29cc00a82af03c6187c55d84e90e96232c43b461f83c6005430f8495013a233230fc61f0a2a078c00a8b3d14ba104c53b41e3855e078c10c82210e6e2d145588f2312651cde0f184d9114e10344bc8736914f2d140f18221154e235c1f188a7122a295c60cc51315e1235e0f18221154e2d1460c88bb0826235a60ccf7f09322bc47c48940968b078c10c82ff89223aca0f1c2ff03c630921face650885078e0f18f6507e9127e20b884087eb0bfc14c8f0e83c70bfc15781e315150bfe1fa841305fe187c39b83dd15010bfe1fa841309221cdc1e983f505fe) (ReplayFast.packedGroup 6 0x38ec43b86c1035a0584208848e82c333bc1b78e2a81ff03f414f818504e21204205804d040603fc21b83ff13be2d3436086630602182c1cb84cb05f208040b080f1075a28920b0c40b169a198c305896716f61b040b0820f029a0884205828b04ce047c3918279059e127c6b781cb188509e62e48c7d1ba6387c1c18aca841f28942098415060a27ba0b0cdf719ca0db46ff40ff81fa061413882210902102c290804d09be09e41ff80ff089a136c1d18e630286053207fc221053e0954127828f02c2050c097806101fd080e07e818504e21204205804d139a1b94563820301fe10dc3608301072e083c50482c686030c042c5c387066103fe14f82210ba63e4407f4203828603e40a640ff853e08842e9820308a207845bd84d5099203fc019814301f203ba07fc22101fe015408f8fa10299120607e829f009a113c102430d89022d1213cc29f0409083e331860b075606564d38413134903f623580fc82df0a9c2cb40fd81fa06540b783d3084d03f600a819501fa227c33b8faf155e17fc2738f2081fb00540c2819507a605bc07e8f93041d03f600a8185032a09e41078311061a065402680fd0202053207ec3d30106349c2c5802d01f9162e1e9815f1d62028c0bb8075025d09e600a8185032a05bc0268fa7041f09e44e6419588d606520d7c3f1084d06560c284df032a203c1078fb10b2a151c4ee88d910d22654412820d035d083e0c2819509be203c2c58fab041e173a40cc1d51eba32f4244420f841e144c4ec89d512a6271c0ea849d06ba2b6a2c5c185032a137c407804d1ad62b1c33185d51032162c735887e903339ac4464369843a0da22c5cf77043a162c1b4480f8a360a64553478b86462a0a0ecc49b1ea506560ec80150b2a3ec43c5819513291e2e00a8fb10b2a151a33bc9950936196e28c81948bff3d744c345958a2e14644bf41d988d60054289818503b2173c33b8fab041f144c2ca8513132225f41ae820e83b300540c28d6b03b2196a2cac5ff054e3f1410e859483b3076415385c9101e104c0c3467792a6223c5d38f5c8ba7020c0428e70841f083c24a86730a22153c74284871eba2632107c86513220a9c10745cf9102223c46888d5054e13b424e85978a662eb43424595903221941538b808b1704dc078814c886b368c66581f11b2d0da6153827c83b3076443d42f19c6214c471142e38a563e540b8419f814610d20b7c40d033e0614205846b0b2e25140b7827984f23ab41538c2f06d2230a0b7c16f054e3f5c7d5896b1daa3a9c4be4277841a07420cfc40b0029061602684df053a06142058aa702e205d47a682dc830b0a7402684df030a10342958277081a137c14e852b099e2fe4178819f08a109de77682dc845306440f5419f853a05c40ba88870b9d0616114804d030a067c14e820103420b8a0cfc9df033d09160528676847705e4758419f830a0a74235823b05b60a8c0cf423b84d2091411d819a846f00b43c5418584520a7402680151d02080416e85c105160534078812913be0acc0c2819b08d63efc28186630c1609dc25e83ad0436245a0c2c04d053a080415982a303a6162c2358237156224d410d8184846f08dc2098a9d153224ac24e81b51bb5163e531835d14fd162e2728ac70cc619843058e410a6611ac13b84bd04360eb4489849d1229123e502830514750bc6150817102ea020c44380df1e9a014403b82f100650efe7a18c2e86d30f8c4ab435f86ce10dc17884508453013414e820508d608a416d82a3002a067c7328279877e0da44698413143228e20cfc35f02df067c4618b47156226140b788c4833f3dfc13c819f1df508a64ef8228877f230c61788d3156226140b7cfc3155a2a2c0ea821d02dd0da61f18f45185d08a60268229053a08141afcf7f1f62151c0cdca5903362ad2114c26904510a4600e80311a9d08a6026829d040a08a4122c245030e162a122c24504f33e945a342458a263bec122819f882625f40cf8a9c848b104c4be82ab125508a6026829d040a00520dbc0d30215066e5628a21048a2a820c2cfc3155a2a2c0b7c35d091d01360cd829d009a137c5fc816502de0b7428d8aa708d605a4206859f07fe35d415a81c7059a277c6888c4f1b46364c6b381b71aa105be026819b09be2fe40b28d7502d2103414e851b154e167c7828e7105220adc4bc8229022d01360cd829d0b3e137c026840d0a5602540cd84df053a0134206852b1d221344206815d089e0efa026c19b053a06140b7840b02d2059413c804d062a00c41ad8e4e84f3167c228843906b609e4785435b83fa0b8e16e82d7841207b213cc2dd03d6135c0668395017202dc13482d684773ec47bf8eea846f20f44a8886483b3104c43c418791862d1a0b7c29d059a167c0a784df0a56133c0de845115e60cac13c8f2503b205bc11b811b0476035c1af841f030e163c77785d30279076657980771cf23b720c2c19b053a167c0a784df1e0a222455381bd05c611ac13c841f00960b3413481850c02163c1628eab0b2a3c5c0c6836903de0d6c24181d89113066c14e859f09be22240b4852b037a0d7e09489df06bd22260cd829d0b3e077404782dd0cee3a0413489e10595162e5218a0d15162614182858b1eb9221e018802d1d623b7405b8b0500ed07760258eaa8337066c20681dd02020efc44384d508a1))))) (q (q (q (ReplayFast.packedGroup 6 0x27562db85e3192105062db8c910282178e4eb8c948283160c0a08c9306ee16dc6488387193a328c22a85e28b0729b464641418d820394645807b06ee16dc648805d1c7e160c068802d193e27540a049dd86f22c1464f45b793ba16da4eac27303d916de01681c08aef03140374009801227520bdc401191d00260048c9100ba16dc64c817b02f232346448c8b167e031403d85771486327455d8f8f192a326c0e5803b1df92aee1c18ca2948716dc64c8179191601ec0bd8c89001232441bf83cf000632522bbc33506a20d2464d8c9d007615dc2a945b7992a290c6448c8d018a05dc645807b001232440e580091922017457d8ca30cf216da521c0091922290c556c1cb1929290e0048c910ff6031c64a419d833a07b24c7c3470b1500360648c8c80130024644898f0019002652180090019290e05a81c1003a028c730800c8013290c2338ca3193a08d4646800914db032464a4a43814602d40e1801d1cc11b5e5b98c8e801b323436b8c8e80130e041e78009166201f40068c930652114c5bd46d797fa031405a818f19fa2dcc64e845319460e0436b8b3919350bb611a81c081430bb42d380050141221e0bd8116855b0d2c4438e52830b114c1038c931946016c5bb853d0a6212a2056c2cf0b4e16347b580ad046a09441568f15191209cc64581850302034452149e1879e2782531c28b16bd29661398a43829e0512506ca0d145b048c64b4a0d95ee2bd44c7813504aa09245068c9d0cfe28661a4863e941b0e046514a09992e09446484a01992e094464449e1822e32224eec251192d092e1258c968bc701f476f41bb8376178c77b80010141275e0e589d5991e10045fe49cd992e047c0918bfd067632824c7c11f192d203e4078bc2913f227c4c782a5127d262e49e89d3054a262a4a6c9cd11e60aac4a649cd85520a9c47248e7913e0aa415388e6830303140c04993852e264a4dec0d30309269e02481048637014c18d49a580a204124cdc12915c10046008832493270a4c0bc828c91b70aa446d4975922e25b415289b0910325d449082a5137910c627784308dbf09b412e4087808e01d2042c39907b20eb2040c1d5010e020404280830116336c655835d02721b7a242c4851101199e04080850ccd0b560bf82d4932302140418221052526367508d3090f332cc43c418382a6060a118cec50461261e2488ec686230c4460249799e3a12ec22249718b72085a4b2c4dd09c2277a4a2c4eb11eb3c84698452783962d821bac96506ea25144b588f486eb03c44b283a90a4a137c29384dd02ea02244b883e306ea29d24b8c0f112ca0ea4293852502ea02244b884df09ba0dd453a83e5071e27ca1bac49706ea2f84224497189be13745338a6d12d7125c1fa4967897608b24b2c4df09ba13845168a2707ea1244515495789be01140d58191034e149c2cf820092a717bc30b413f827e11724a8c49907e9253e21585fc91eb137c47a494b892236824a2c4dd09c228b407a87c491eb03d43df474789ea1d1a341c4e1053e1a0a46ccae51d3d189600e862487ab06d41ea48d380b2031c71f4029806200a4011801d05323eea468c3f1078123160698ece8197010406548b980a20ee2434c2ab043e09ea407c8b9101e21a245cc15710d1227e4eb894f055623d2147c4f5036a0a3a358c5150d61055644f815502a232fa44fccb102ae352a43cc8791939222631f8887803e01d2440cca11a06054c686487b99fe054c68448799a16054c680486999760544656480f82aa351a085c0d702151dfe23084da8edf0f1c1f44761868a3e3a3a4c03700dd1d0e27584e911f91cfe20481ae8e47006c391427d843e09f2395c07d00f632aa391c02f062d08ae018802f04550e263bf8761036a1f520cbc197040e070217bc38905ee052238fc5f7064e004e006801305d90fd638f84ad07e91c7e7cd85048e3309a416f46ff85360b722f5c4f10bd519de24b8aba8bff0dfc682445d86f20ba4192413d81aa04f21e6c421165d090e22e83cd048517ee30585fa8b9f373c11c8e068b933d9c5cb8b1a879b0f34287459780c60184099459581e23b6a2a0c00b0df5127e2068970891f03d45da4481881a04047aa43d5843e08fa1b7c0250e561054209871e862b0f1c6c9430198a637ec73f42e380ca018c26b84c904c50b1e28c821d0a1d0a4662a845518dd00960128749001611e437f428f843e0a9411f402580161bfc23b873f051e1d0c21584e700490a3e00584730dfd043e0878450811b023438c83d50e9109e62488a00849f03043b7423b8a261652101c51b110d066e27d826d1791061602d85408013016c0044161901e005207fc051062903f662089e907ce2902047c08f040903e612784da8197032c04b40ab8156302a026c04d01fa0a7c07c840d1f4d03e623580fd053e013426f8201040a06440c280ff01f205820b8c2251d6103fe07f84df101e05c20c2c40b01fe05c643e819a81ff03f414f804d09be03fc101818501f32a9c378817105c603e411d80b7041f3c9c03b4185809a03f414f8185040703fc66f80fc835b10e414840ff81fe102c02681ad0d820ffc4ef8ce91c2a0db470641438066050c7de41ad81fe102c1ff89df089e36aa07fc40b01fe013407e829f030b08140d08161840209140f640ff8902102c0268f7f01fe39941ff830d1a2a) (q (ReplayFast.packedGroup 6 0x213a3bac1cb03751dce1698f8b1ee91d265bd81fe8e77125c125472b805e007c08247278a0209c236bc79301ea25b20bec17d0caf195c36b87a48e3f39e44d246d785561dd233fc2a504f9195e15382a50f11190626b80e4801b0c24006460398d20da2269c79101ea25a223ec15108f913364a6898a833b133426284d309b20672081c92b153a261c54940fb81f6040c019437d86fa2d0a2ffc07d11a517de14e808e869b10241a640bf817e1d222f2c3c30bfd04f60a8813c861b140418645e380f21caa2efc1771d5116ee066877282870a640a145b789d23ba20d7c40b035d16b624c881683eb12640fa430d89ca0c322c1c29b040916064f78a05082a27f22bec3450c6915b60278e92830703040c1454382f22d0229ac4cb0b01138e29885ac8417082c0e344a185de2f6224fc30b07c62362244c3031c7111be2b68e3888cb16d411f446189ee0c8c21581b508b50f5627a83d488bf0a8c37f444784de3a021f7c42b17d50d361f783ba865b16bc32b83ba864f10ac24b8e6717d50c962708b0c85db18f43188bea85d70a6c16c41f78116391c0fb42af893614ba130c59316950396130826304160392156c5e5047d09ee2d081ce84ab146410f865884a316ec3a3424b8a5a147c2ae859312ce110a124c3dd1a49081e1cc84e915a1070624888a6837f19fc73641bb904e06ec182882c83770c2c41341b986fe10841e1832512a60fa20ccc2a50556268a0c6c3490c6905b602c816c830b0c2c223418189122e5413d417b892e124c55e417181be051a0a4c14902e20fdc5414171829210240b883f708222a820b8c3f7156905260a48a9f08123de20a4cf7f09260f4c2a3414191be23ba088c49b092e22da086c49b11790346068823281d30abc22140e789663932068cbb9088902861a68467065901ce52f8415150d00ae14a82da804308840b8400d81ea39741d840098012132c010802b158e198c7508d31001900ae1e9849e804300247ba86630c1600ac0108417150a11bc518826513f900ae010846b14cd00862718bbf0012144c780401383aa21a2007c2a91f89003627e800d125e00247ba86630c162464007890f07b233ea007c4cb090213f4006892f09c623fc5a88932801b13e4237804c801313f449b8ca914de13f449b84cb1c7a0f4c1ec849f1489001e0648f12800b0a7416e40039d56007c1b34001957600240008c9104963abc64740018bc6003405e8c95000a0b344b885e3001a02f40bd8bfd00da000400140058bc600240078003992a178c0038c89001a02f4053817b17fa01642d38f131dfa000c2a88f41000a01cc0dc83350646114c1988c9c801f001c644800d017a05ec5fe807d00f6324c64582eb0af9002664a800902f62ff400981cb001e323c0c78c908027003405e817b17fa001c6448c9900261fec64840138012323c0c7800d014a0702007c00d014a05ec5fe81cb03823242004cc9900263244004807f193e01f4649800d014e2bdc57a8b7b192e118427e824719f2136a004c235001a02f40bd8bfd00b2169c789858d17f6001c644800d017a05ec5fe8059001e00246468c9509420b3c3938c8b14b20602009c0071912326400680bd02f62ff455687fa800f003c00481171412004c64e80e7192a05ec5fe81cb002632740078009022e283400680bd139a001a009ca2d001e002408b8a0d046a003405e80a702f62ff457b8af5026a325412882550492324429a81cb08a606ea006c02b193e01fc0068013193a0344229858a801b2aec64a8021192205ec5fe81cb001a016405040d180260342015c02b0027003c00480e90026283408b40e9804232440738c9502f62ff40e5800d001e00240098117046a06ea073c4551945004e6518c9500423244644800d0702004a068c349193900ae73b8c9c804300841088c9c804303440108601191d00860bd8bfd0056081c649820b1932008464640d18056328c1038c9300fa32540df80e7193e0d8c64d82e501a1039e6518c9300fa0ba4068c453070200340bd8bfd00b2323c59c8c9b0672150c193402b80ca002458b8c9f0056034464e402b80ca00241c380bb0056119c30140d1992a0ba41bc807f001a05ec5fe8059001e00247898f1101ce177c068832881cf114c36b40e58332070a068ca0113c102b606782ac804f033c4444021992a01f406280590012325c55d80ac801f00bc0728c9d001e0ddc4ee400f805a039c64880e904160bb40738c9101d2082c0078c8901ca32741e7802719160344010811100fa298c6494021805a0082074c58301d100860108453038503a664c80e5193a03440078c8901d20f3c0888ca30a621cb2074c0e7192232540068235001e322401681c5030a0702073cc95194600340078c8901ca3274009c3cf08aa275c2fb80130651009e0728c9d001e322403d8c95001a0dfc39d402181ca32740078c8901a200840138009017a02ec1c2810d193d03961c3802f0c81003e6518c95001e324401680e701d22bdc57a8c9704a20714232877e801f275c017800f0702286464e400f80ba00340a080e5191601ec07480e7005e3dac2de8ecd001e326457d8c8c801f02e41048c93031a003c64e8af715ea05220a0c0e901ce00bc57b8af5028216dc64e814988be05222dbcca313aa009c0108009028202ec05e85b7192211541c089cd0e3d) (ReplayFast.packedGroup 6 0x72c6d140818e0e1b3c356869101021bf210bc33d06763822036c0c70396085c2dc806c8b03235c53f8a5507ae287225fc4bf0b02209c5074189818a06223c2ca751526105c55f474386ba214a386c4ef182514b605c8f28895b245441d81b5149d11f6296855d0612110425c8b8888e70c1419f41c188e61c344a281c111ee12b43c289411eea198c75085d50cda166c1b488e90a361d0c24d8873052e0c9448a8d4d07ca11dc482436986d211f47b34743928a07043a1893a87e30fc448f4743892e1c360e089451f3a3edc7c344ad838225142398941123e06bc48a83d9158e198c3058265071e2412239c1c1128a247c49983f1882224a20e0c1c10a2a124c7c3846b1f7d07064a2847307e20e3c24985151f0e151c38684e90e86070448543f188e60fc424984090a2a309c07883c1060612b2049c8dd11c6024c4724473928a124c28a85110cca14142a38fbf08e638da1d7c4b9075d23ae280889691cf167c62a48db892a151a45cc42f093a1d1a333c38f0099023e333808f0175174e52683d914ed043e294810e844f1ec43da83230f4d03ee08082970ba6089c07d44af8a2a12ba113c22703c239c44c98170916f13ac74d489f848a071a44bc477009914860e58de681e7126c18280f2895f125429742878a3612ba049c3e30125039e25580e6833b01ec45b4175850e0672020c5230a42010402181748eaf14543ab489580b23bf20c2c497030905b6063816c86b70a6c1ad40e78a3a039a446ca2b082e28da030c54700c23f3a033c06707be0f9451744ad8a223e1c2d984ad09d213ac220891a90ff04cc43f88868e03144c380487f826a037409940859746021453246cb8d960f8c78447a989262a923d2c8e7113d1e567218c5c80e701cc2098a6889c70e0c27146a18d4207f224fc49b0926226a046c08d093d03ce39380f28e6f16fc2e58e7e8e4f12d41d5470d92020f9448845198a32145443f470996f607f2382c04b009e05d2381c49b09262232380c51510cd1bee1c9838d0cf91be62498a368dcb289441f46cb948a0f7451746c394ae1aae6a687e48d43181c100465f88222aba324c49306ba395a0d4c031003e06a2302cf8d14150e463ef808b11990e2e1c583910175165e45c83ba837f0e1c0df456d84420acc61d8d7483ef126c0fb402b856600aa2a7c39901ea2e7a2a1c4970a3d019e03389ec8a83281c20a89f2897f1604209841713e10e861d087a6833312fc47584bf0332250a25fc7a5054a236c4844267986e099a257c6830029062e24b818a893f126c44c415982b2101a13cc62f0a9e09e2131c1a5077507960f28262875b225c1ee889487431ebc1ec87a886df13a47c343158ca20834302400b80161e52160c00b0ad903ee00580fa81f3002c07c42a18016150a124c00b162d050e0058142845f002c32f422380161cda0f2c00b044502ee00580ba8067002c01941a580160e820c5c493142503ce0798b8881270c2c24f84ad095e2f1404940b18856086c7718f70811b1264248889a80cf0f644fd406393d60c2c50a40178a2a1922005c017001609bc005806706dd018625584b515a100967088dcf08aa385a005c90f18c600940c5890f0162005c00586fb1a4a198c75080610b2e39cc16080f103ca3d9c36582b3045e086c36140619a4a198c750800b002e09a469886c2804b062c487806300c200940d2808d07fe09245b786630732182c75283ac834b243c2a0418b8e7e0dba057c0f5180d025e1cc84be80cf0fec2cb406583f6025a011c4970885005e48780af031609b40058017004611ac3808cd10e09008e0058c6305421c0c23d8e9d0cc63a841198f5d0d960a5c0268e75064a0dba00bc0af0016062c1368c630dca1aac4a887010046005c0d280650d4208346c480671b3e11ac38184551b49062e0c5800b0df21c24361800b002e008c37d8e4b015e143400586a100ce019403184710e0606d46c783151a651c2e768810a893f125c24f418b831602ba37cc727015d1a3e24b894e815f02bc2cb83f906dd173e2e78d40815f39cc07880af18c6018c030868f16de04cc1e98b548d1f1b9437c80251ce6002c033806302021a3c37d817f1a5a0f3c6bd46f980c601841f8813285c70fc458540b181620f941ef870c81631bec1ec86f8815f019403180af0a6a0b8c7a58c1a815f1b9405880af08f20b244a9847112ce0aa43854967801601943818b1f0d41254e23c8d3889f313e423f494d9b52362c22a8dac8f2f1e5c6a246e58dca243e1c7836e91df139c2758808833b08240ce48d99b3614346d148d39a2e08bc25b84bd18411f663e487bd082e1f62158caeb01ea2e7213ac04504ea01d40528b73031e0ac245bc07900fe32d2453c29705191e7e03e807900fe336a3cbc3cf078a387a13ac47704e91e5607d83bc8caf01140d54275808a09d2071c0e30ab1111622284710f3d111627d826d11121e5c23f83fd0f2a11d43ce8657061210ac307855d0889222613684fb17a9195e3cb83fd0f2a303c3cc417d82fa195c3c9484f88561112413c413082227ea07cc22301f1205e2ef814c8ff701f403c8cd881d3126410680e88bf70f0c1e28d42867f0f5c73e85fb067d19fe14f82258f9e1f1420b87e681df089407742ad855a0b4a147c67f171e0a3a3d2c8db12c51e4615387728eff124c3db40898112))) (q (ReplayFast.packedGroup 6 0x3ec41868488810b042402a830d0a062d1c335857b092602145b484170f86108c53541098e7e0182042c085082e2712079c5130a2a2a02045c08b0cc6140c2558fb48117182c3934061861a0184282866301161b2c617810901e60f747ea410987c60f642498a6a81170c3403085050cc6022c15780f312e6124c20a8a4081e733dc515408b861a0184157808b01e6353424987e481e7124c6a684150fad022e2498d4d0f850186030850108ee0ae42498580810b124c4dc406181e60c3402a8085052e018408486f9040e022c09c877e8213018428186630c1604240d6830308a210a428186611a9a1ec41634207855e0b74045860312e506b617982070926134a045c49312d1021618685030cc203cc3848f7f00c20eb4228842904ce021437c83a112da28bc1ce82c6810b06b4228842900c2140c331860b0cc2042404580850dae0e9c163408b88a2132426b835f011607f416b825f06d60bc2133c0f3075a114426484d701161c2413382bf057a088a1d6c30d0a06198c0308f7f0c160c0c08486f912e60e8620b8a29144619245154109821239ec6a687ba85e735343c642dd89261e846a689ac81e711dc28080f311d2160428a8f8709d2139c4fa83e5145103ce079806180c2151c28b85150f9a3f3a079cf45093e14246a6866305ba182c07942b99efe3e1c27284e70fc2090452942af90ee2d1c28a86ab1f9d097605c8e8884b70a14625425989aa133c32040e5964e35d45bd80e4821f1274217881880ab11dc045809b00aa043c39f81cf02a630ba0e7cfaf039e283a0a9c8c307ce127a089c29d1de5043e280805513be022c02a83d31de614a421341078a020132072cc3704b901562358054813709a4740405580aa022c08382e10136148c08982df01ca3aec0a940e58a46137c228810f09aa135c08e80e482a7137c1da83b3025a112c329411380aa022c083809b099211441da8ebb1d660b7a04dc1071b550156280804d0116015414d81fd04d206b4175809585660b5a02ac5010116041c01581ad03d601541ff830d00e2140c21a86630c161da404a843509be114426a84cf09ae132407286b90fda0b7c12c85b90232121204ac5010116041c01581ad03d601541ff809b086a1464181830d055e140a040c2b30dfd01562808667012a022c228843904ae0d6c26f808b012a114426b84c9099e135408380e50226025422884cf0992137c26a808b09ae041c0728c370872095c21b871905c20cbc15c852900e20e4c0408055023a109a040c07500321bea02ac0550066020435b8b4702a61a7212bc2951a31025628086670e3e022c1c98087012a09a473c84df05be04b412b825b08960bca157c6630c1622ea0e7c3df14dd041e134808b91d6041c23582af1f9a022c7a489148117022c157810707e2022c157846b020e06b40e28c2f08d6294c52b81b514761b041ae8d90811711ac08382af1f9a141433085cb0382022c24983ac81170abc0838f45074211ac7e683f101161edc3da88f7036a10bc2e28f5f0ace11dc0e7845b06761e9a1f8c8b71075022e23b83a108d6041c0d681c50a021604449808b11961b041ae8692875b12b422f8fc6874311ac08382af1f9a141a158c49312090abe15883d907ca0abc23b88fc85630abc23582b108ee2d5407a83050eed0ac61d086630a0612c427382b10f050e86750860b18ae0eaa16ec4930ee1019e6178066855f041c765850107ca0abc23b83a0855f13ac690424181ea309a083c477055e070414d873f0b06167c1d682dd054638dc1e984eb0436141433085cb0482041c2ca812e875b070415783ad05361cfc284866305ba1fd44008cf707e1200667b89328feb142433085cb05463f1c0da846b00e50eb61d687f51006104440047f588d623bc47a43ad8e7e201427585050cc633dc42c42af8e7e11ac15787f507591a4e6648d911e9e1a4a3fac4890956139c49444898a0a198c750822d096e3e1a1d6c8ab055f1cfc157849b075a1cfc1f388c2855f127c24d849310e6142415786690ac6070424d87f5092619842e5846b09d63b6c07888cf036a3f1c15182dd1162122408747f58e7e230a157c46b11de0abc3808f86855f11ac47785050cc60abc24987f4855f1474157413b8276389a494c03d12620f9c48141998282066419187a4921f14a410248f79a621de2393c7270a5d099e1338d06917721dc24d8f450212124c45d48e9893e0f947a247f189ca144c2a68f868fdf125c24d87f08ed7178445e47698ed61db4132876884f309e475f47b393b20d744e3443d832610f233bc4930ced1ec63f787b1073a1eca43dcc5b14951fbe1cd83990f751a3e185868e8fdb1fbc3f684110fd51e2e09c828e8ae31e2c510406391ba018a000c15510f60002179c2f30ae1237e24b849b1199209e738882702e1079e05a81e7104d220650e835d1405209e14681791ce1072605c81c88a6702e464044f197be265222bc42b08ae2c4c221414182822202232c4f10a661194343414182820aac46f894680e701cc41348dd860e0c14525487d92ea394415382a911b901ce0398a9b082229f2413c073155d206e43e8c1e8e0f022c40d46fd8e8621920a9c87918560ce40aa80010dfa054c67f46fd9a120ce46854319805e0c62206c40d06251b3e79e82c48d5b152c16c4691881239ba2dccd93189e) (q (ReplayFast.packedGroup 6 0x1c2c2bb416786a201d2099c671199d01d60b38075024e04cc080872b023a34dc31f8dcb17b60f3c074416784522e6c124816702d2188a124c13304923722195c63517b5092666780bd06da067c12282491b9908a603a810107fd026610d8737176901d66e7810113be14046e781331b9202f46b48421065611c46e5832f066211fc00f80b709f601d404c4133817a01440998dcb0766373c1e18228876704041ff83af88ea0c4a1d6c3ad08f508a6074833b075d04ce08080510c4d021e0438132820308a46e486c11b9a02f4080867106da333a114c351017a15f46e583b51b9e0edc0288b991736067c12282491b9a0f0c2958715199e08a41d7c07518a908a619d813f827e02fa0f8c1ef03e237041148d8a875b113c6004381824234da05ec0bd1ba1093e1b68dc88353004408e8d36817b033466780cf18aa0e0c6e180bd1b9e06a46e48059166e3cac1aa824f17b6100c1b4c36d1b99093e05f8c54817b06a46e480cf18aa01640668ccf006e01e46b480bd067a15dc33c85508353033c62a8059019a333c01b80791ad202f43b08dcb070206a46e7833b1d8215da0d4c7611b960e040678c5500b2033466780791ad202f41a78ef50abe0eb4029844f062e06a40f7824f1a260ed41b443ad80f2315401b8c0111290e6e1cd80f518790e9e20488d087432a64561841714f5077e0ef8200872315d41d7438b818a186a1b5c49f1f090da6227831286bf28e41828a0286b717ec3cb432b87860cdc2f285f50a720faa159c37b00fe030471f40e5856609a4072420f8a3601d40538eb9041d0c9620b80e8805709ac0154311836a34c41068f6284f3125440c427386220baa0d9c2ab07a90606155818081d327dc07489f3064a27d400b847513f2139c7b940e981d2256419289f508563d742e2855d004503a6139832513f610c44fa842b13ee12742488829088609e465384570c5e18e40e9845d0a9216242f885f91172116478b855b11fa06cc59385a51332083407480bf03a10c9623589f313ee10b424889fb17fe11c44fc43218926121a18cc95b0826258a188c6ff04e100ce0d181a100650bf62008ebb08a10bce02f807f06f23c4a0f4c01503d10bc66388405185908a6178840b0452146c14c8e8d0e0a0c82178c01504510b761618076851310ac22d40eb851203aa008ced90bde0f3c1bf80110aa50b2e2ce87fc858f006c18c41e783ce051c7b442bf86fe372a0f2c1e5115104ee4d089af0f4626ec44787b302750af662282bc83cb22cc0f2889c857b20bc41e88470fee0e645e641f7841a07da15dc261034a0fb215cc001090a0cdc43c42af96f6070c05286a084cf2dec441828c84cb104c07e42618872068422841a589aa0c440d241e5860a2d6a09dc49b04ca0c1409d4045808a04840f2425f8fbe03d452640e581ca13f42b6418589320612120cbed189a3c0a11dc2fd06cd0256100820503220252117c30708de0fba104c499196d073e22084b5039e18da049c30b0125081e1fb8e9483c315c456141858a2606120e7c5751e3100a60f08028830b14445f98cb6807b00f45f7417b8062305a07ec4150f75022616681c0801303f4004836f011103f64b580550e9502260048c2f12d6015453b400981fa126c2498055030a05ec02a800912d627440e787dd01121ea20e7c96b00aa230420a88ae830b124c0c2851b12d60154539854d0fba2b5414b83251491061602a817b09ca124c0c2896b00aa14143ee8137826e26220c2c96b001201544e841378cc619b475085d50b360da2044c17f0f222624110817f052e3dd43b986630546161c6838205026e0222089c45308f503f600481c081270c1c4f3408f984e12ac25b8f2e80e31454324403d86722fa2004c03d00120154038817b07e901c63a58aa902f601c201ec96b0079022e41f886701ea15540c282610c7100f6004803d00aa218404781af001201540bd8a4d01160e3c50b408f80aa05ec3ef809309c210245fc808e81271d2c1208a4c80e32cf453b4009839e00f402a850102d601c42fb80090d06134426384cf108a0634234848108f5002600481cf007a17dc038816b00aa074c5db8f750cc6175475081130dfe0a8c104852d059619f43278093033e0d541ac8ea517690026103803d02d6073c2fb807100aa07840ef8287176e3dd433184e50a02044c37f8497056e0e2c31a847b1c9a10a42168f3301fa00245288be3097d081e0e7803d00e2081a0e7c4e50a26348c0e7820789ca144c7c380550f52124c7ac41cf807a160c5db86ff07260e3475b822f003a0d6a047c29b02d6160c1928b5f084a1b3c195407182d60a6c038800504120aec1c6808e80e3102c14d816b0dfe3a043fc8955161d00f602a803d00e2237c1fa40719a5200f601e811300aa00f40e7839100e209a466340e797723a0a01ec1cf040e01544a880e711be00f443a4207839e01544a2893c839f01543f841ad86161122084cebb024a0f02083c295045e0b62045c3e5060a022a02ac46b08ee041c02a40858a2e14546438fd880c3124c03040558212015423b830d039e144c7b9806198ca181202ac055061a140c335857b010a01847bf8f870926276c3f2842315650186042806108ee06b4103823b0a8e0c0c18685030cd2158c2498a81158238cc50f420788a2135417141ad810a018420484df136a) (ReplayFast.packedGroup 6 0x414085841f089e00dc01d806e820b01e403f807b19e2357c2f981dd02ca18b2037c0590b4e05b42a8858d1aee01bc0c48deb0d7a0b3409481230382346c69d82351379038e20f8055089e042c360803700b2113405e83330e7e11ac23a84df02322dec5b98601016a225c2f9879f020a091c12984db01c603b443c838b1b0a0db4660411980b2375c6b6807f0716053c2f9836d19a500de02c8e251bea3604714807f06f603243c7838b0b1a053c0c485f3059e33b470c8e09006e17040b68dd482171b0402a80bd1906113c63f8475112e041e2f9836d181904166738e0f06da382207bc30501d1037e50183251441035e3f1835d0f9d02f6200847505fa225c235838f01ae3aec3218043074e135c00d8019003a0e4c1c680550742167c082812b084e14a410281e7029603dc06f82b90179041602a838f02320414083810a8233081414b867f0296203a085cfb91f5604ec15e810503ce14a421383d303ca08346cd41058296203c11241019b0e0b3c71040ff91ae27a46a687ac81ef13c407b849d153a1f8c46a8139175503de55087e7104a04e414040df92c2287444e842f04f1035e1978e5901ad0376276868a81af0bec22840bd8f721f1405e847281ab148463540cb852a3ae2060c1b50021014e029831707e60c6a05ec7c506461eba05dc0f50fa502464438130810f0244100408398ea072c6f84065852231d2028c06500a228f2032c06508f23042032cc1113c611c451f8a450a260c9a028c475182100fe217849d007d012658e86390b2608b425b824a807f12540ea821f0301008614582d6802335a43608dcd0022344c0328dc9007e0084024833506ae0d1c62a8dcb018a01bc79582f2809301443608dcd00ca37240088d13007e0db466780831b9603041798f111e560c14037845d00923152041c0bd17322e6c31f801f0c6a3adc38a8aa680a3004468980651b9200fc3608dcd00a2355406a8151080a032c07b405180a203246e1405180a200840418d370242107c3608dcd06f601fc62a80590716053c61b408380a2107c0088d1300ca372401f86c11b9a0dec03f80bd01a623141b68b19029e333c1e78dcb1a5e18fa028c05100ca02f462a832b01fd014601086c11b9a167c667812100a100863608dcd00ca37240088d13017a373c06b8d550106037c06e8177004203a419b8dcb070e02ec1228dcf00ca37243608dcd0022344c06b8d5500fe0dec0438c5501ba30dc2ef82990c421bc206fc6c11b9a01fc0328dc906f6021c62a80111a260ea41738335069606e46e5402182ee2e645cd83c31666372c1c3863f06620be4010843a81af03540a884050c32032e2b9813c80cb00440328ebb02590196032833501be1b046e6837b00fe00446898b9917363aec62a8059007203140658d550ec2035c6e582e9186e177c14c889507160bcc2088f110652114c1d6852b08ea103206bc0651d763154062805901be1b046e6837b00fe1d846e580d706460e2c7b584150a7a12a46e840d78d8237341748ebb18aa031402c837b00fe0bcc77a80a91e222d6429f832906c2107424e8dd08197315406280111a2601643608dcd06f601fc2028ee70279019606b8dcf00ca032c07fc6c11b9a00446898059007203140378b650aa1019606b8dcf069e019407440d781be0044689842101ae00e42bb8f39165d037e0088d13029e055c2dd8cce81bb0044098408780b20cf40628ec1010d030606080c511ce333a065c12118a902fe21281fb019501d61ca84090625014669b8051049e019669b8761079e372a028c0111a26016c0db8463056501261e183cf0702373a008c0111b960e1c05f8e6d0022372c0288065009201d417c8b0b0e5502fe1c78074810f00ec2bb401180a237240328dcf00ea107c19b8087074a02fc69b876f0022185a05fc07500a201946e48dcf066e012420f80bd186e35a46aa811918aa00ec062806f0aae14dc0c18132810f02f40248671199e0c7c05f8d37057e021a05fc0651b9e01446e483370232315405f85510bde1792043c04900ca373c0288dc9066e01d420f83c70cba17d4231853902160fac6aa800901be1562028c7611b9601946e78ebb18aa0cec0328ebb18aa01242dd8ccf0ec2372c0288dcf017e15442ab8ed90a72021c1d2810501ba037c69b8d55078e042a043c0651b9e01d420f83c307d10196043806501fe06c46e440ff81fe333c1b4808700ca100a07fc0bd009219c2043c0650092021c6e483b50e3d021e6b4812718aa03146e58339007601bc0d4855080cb0fe403a404997362e6403a8087199e02f4024806481af3aec62a408781ae35540af8d69010e31540808dc900ea102c5cd80ff1b9e0ed41a7813e81ff053c3b08dcb067602fc2ab85370799035e6b4808718aa04046e4805100ea107c0c185911e562fec05f833501ae373c19d8dcb1cb211ac25040d7876a03fc08e82ef1a6e372c06b8552810f04046e480bd024e0d4c08c8086827f3a34189410186da1b046e640758202053c03a8335027e333c1ac8c551b8607c42b0413f82d20406080813f0e560d9a09fc15d199e040409f816702ba333c0b4c62b17322e6c319416781ba269a0aec16706d2372209fcdcd00ea0cd405e8d3706aa0d241ac8dcf1b9631541e3815d027e04ca0aec1671b9200ec03a833506da333c0ae8d691aaa)))) (q (q (ReplayFast.packedGroup 6 0x6d414a829b10221fa401f883a82ab082c16c408f81ea023c037813b01221d9a09dc4f91d2a04d60da801101d3082c16f408f811e02365c2808c811f03d4047847901d204d41f080910f7904d603784f91d2a04c4048875e826306d400880bf8c0236aa047c0f500de0e6423a8415011e024614e82e0811f144c05887d280df03c4037807188ea11fc2658479077a1c8c1dd8529011d01be23a8e9500de244423c88fb09f2244c48580f108fe131c26e8313060e08bc0288b0f0ef202445998135017e0552037c47508f23a54189806f01d205a448d406f88ea11e403784f91d2a01c44818169127101c607a81310eee01c4587842b048223fa098c0f502621e045878137882a24ba098c3d706123832037c47f01e2132c27c8e95124224fc23c8475121224f4098806f122d04c61a6822f02cd02460788130811f3a5404882da80c3018439f808e81e7018409b80f3006e060209bc1371efe0dba09bc3df09d21414249808f00c204dc37a899f0e0604ec7cc413780c2023c20484e1092e00dc0d78abd0fba15344da8136811f023c1ec8fcf0306125c1b74183811e0f647e781831492124c1b7408f8a02060c030808f071e1602047ce6b0ba628bc248894b0752023a0c1c03700c1021628a849317cd01860308187010a060c5f34061810a2f9c23b8060830f0f9c1ee80e908ee0f74042818183022f9a0c1c4970f510606249849714e502760c08ac70cc602740c341819efe22fc46d8f7a82f310443e8409d882a104c04e84af14c105de2d18e3482db0d0c307416782ce23fc0b4c307092e112431c8593045a12ec25b85fc82cf059c23c893482cf11dc4b5892e82bf10ac104415d88562ef20a5c0f501a308cc06883910b8d04fe3188978827b145c1cd4087853e021a09dc30f0575046626481188273138434840eb82f203aa084c12b021104662618258811b0fec213408990620c9441540719212004c23a8907002e0ac4601401380e2005c0098593011a147a009c0131a622402009c089133a01c404680128113285c2a080891202285c0388017011a14bc3318f7503362852044c071011a285c15480711132005c7a9882c8027004c4af8a17002e00ac6018a1480e301c44ce8139088e2852038c13b00e2022450a40719426285c4ff8071023104ee009895f04420a5c50b813b142213b40c58a13093a10bc09e82a3051a074c3ab413d942e005c340413b88e2285409cca131cd6285a08cc4711421004e0098119142e2c442a04013823204e400989008273285c0cd85408027004c4ce87ab023220b42388a110f1627fa009c1191eba16fc50b8013027224042e582ab08e228441ea882c827309ac099ce81034d004e08c8f5d0b7e3cb410e80131d2a0f4c10387ab13ca153c0744013942e240443481d302d6004c44c4119942e2ebc50a40139426285c0098f510bad042e6128934820f041c23a846b126a216c1d084f5043606d437f82a3047e17442b38ab511722ac2083c46b020e140413982a3128a24dc2ee849d1265041e4a28930820b0bac10580108203124c5d040ff852e077a071c0f500a1035e06b80e308ee2602071c0d708f225ac4c240d792ba2054080898501fe041406b898309ce140c3348f5f01c6074403586610c2a198c750822d046612ec25e84e7046a1b644b78323020e16da071c101130a257440a80ff01ae260c27385030cd2159c3318ea1045a12ec0718101130a257407f80d71306139c28186690ac625bc191834081c7072c071845a820f0f441c189bc81af11ac06b41058202261407f8ecb11c5040623a80d681ff035c07f8475130903fe4ae83df12dd038e191896e81af035c4c2895d13020c1c24b80e3089218dc2ba888912de39f402840e392ba26044718307092e3b2469840d792d6260205ec22b1eb501be6078c4d07dd019e23d8037871e1cfc01b803b00ce235c28480ff0cc63a84305822d097a1b0c74b888c80cf00dc69580370e7e0e3c2498066807711d444b40378e7e11ac23a838f074201bc44b80370fc61ebc3dc87cf01ae0c14190864b0ade00ea01bc38f08ea11ac39f803700de0e8405e8a1d064629fa05ec493074201c41af8a3901ea234a037c475006e11ac1c781e08077124c1b84037806e0e3c235858a806f00dc1bb8f27007500de23a846b006e0e8439f80bd071e1b04037810500b204046fc807f11021bf40718b7b1b8a0a140da844f1bd63c4c35e812317f604a469d81db1a35038e6fe8ddd0906038a080c10500b202f403786c1006e11ac23a81011b0a361c03f86fd03963dac6b28d6d0a7a152c5bd8d7f1ae214c41be4101820a016405e806f0d821cfc23a803708d60e841c7841f020238b40838dd7039620f4353882f10ca0c1419f8e3f093a07ca083cb7b1bca17fc29b8189059e36dc2a58e1c820301641d0841f00fe1bf40e58101020e3dac54e853d021504066dd8dd91c26152c300826902021eca083c07f00b212747b58e3f0a7a14ec08c81070835046654e849d0831042e2c78107882e0d742534105817a01bc36080370e7e11ac23a838f083e30fc6428c8300fe220407187430906317c5bd825b18b2113c02e8c7f0c36053c08340e394aa0c1419f858e80df01bc61f80c918cd00de08586c1007600dc037c0c7018a35da01dc37b070638b201bc0e309be02f419980550d82) (q (ReplayFast.packedGroup 6 0xb8c00a407b800a01ec03f8397080e1cd200ac675000b0054001c003000a01f43ad8f750cc6161c3a880370e8a214401d869680fb000c03e864701d71994030407d800601f4399851508d63be43aa407d80fe01f42178493091900160758003000a00547ba875a81d7000c0028f750eaa0014001846b1d3a1cca002c00501d603da080c07f00f2125c57140f78cc61874322800312d601ec03e87310ea2391425c810081d703ac12b86630c3a3a8403d807f1a621b1462b840681d703ac01b80d7026a1b8a075c6630baa2b3a06cc00300c3018428440159d7e2c04448400580060014376803712d61bba002c003000a198c00a83dd0dd100562848002800b33dc3794003800601ec03f8079002a1cf434d800502b61c72002c005002a1cfc3a74015800a005409b872e802b01ec03f807d002a00dc0b3807f00fa2d2439840158e6a105c39440058006001434d84130d290016002807b00fe01e400a873d0dee05fc0ac839d0e59005633d801510a215fc20981790a3d005600281548007000c03d807f00fa1d6424986b10e71000e00280f701b2005400140b982ca3812001c13b01d6000c0b1826d00f601fc03e8d5b1bc2318470282a70171058e075800301b201fc354816304da05966be82cf1bd9058e03d807f02c609b46ad416380fe01f40b18c611bbe083434f416380fe09b470240eb8006036403d807f00f204c4161818101d61b8c35f82a91aba33ac0b1816500fe01f474686db0a9a1b742168ad681d7000c0c082c3026201ec03f807901d61b1c152827d1aba33ac2ec816302ca15a4746875511221d6a075c00303020b0c098807b00fe01e41538d5d01d633aa0c0c1830ded055620a86e8827704ec364413588261b52001c00308e21cca001c0d9000604d405c807b00fa105427686d304fe1ba205cc07b00fa0a04371400382aa000c22982f701723b4c07540b980f201f43fd8455199a02e45a78cd68173061405c415582aa000a05cc5310dee1b8c15286c68007036400181e903d602e43514139870a033423c83948007178c06c8002826b01ec03f807d0dda1d3c06b86b50e8a2b7c24a8b95091503ae26e816302ca14aa06cc0d9027203ac0ce807900fe01f466d8135030233ac78782a0830301fc0758079027233d409a818081b304d409c80eb033a01fc03c807d19b602e405b80d881d7061c09c85e300f201f4581813509ba065c16180eb09f608ea0cbc079027201f466e81350302335a0c3c135030e2a5c0aa8135027201ec03c8cb9030232ba0c3c135188d060629881810e9e104439e41358d8204d20c2c07900fa09b466a4135827201e403f819d00fa336c1458ceb0a361a0c09a8ce319860b3c0c1c6eb08261bb20c0c6e90e5a0a9c369413982721a34341813508ea060424984970ea106060c0807b00fe01e40c1872f00a2204c18584c0830701fc03c84130e220c2c1b98565063906063a084130e6104d633d807b00fe1cf438e88131d0e04d4339417989261cd20b3c4930d6104e60b2813881ef102c07b813982722bfa0aacc470e263ac209cc68d0406146c769802103da0d9403b40f780fe01e403e80f70d1a3d5c75140f7871e0fec652807900fa0a640d7813902761b4436686d307ae03dc23686db061216b209cc07b00fe1abc3548acf0bb615e440986b281ef0a6436686d300f601e4399858b064633cc0b18d60800b03dc00283fb0061001607b81670eb203dc448864d0c9616640aa86bb159e0014370871b0a3604e20adc8130b0a056a002c0050d3201ec03c856a800b1d640bc800501ee102c14e81810ea622443268599159e1b8428d82b7056a39bc2628222830300dc07b41798d761d6407b815502cf00dc3a9415580f201f444885b103e904ee2e18ace81ef04ec07b875d027603dc209873881ef03dc39084150e7903de01883f707fa0f4c03d807f08221c3c07b860882771cbc3a78137882e1c9209ac4930eb504c628d82dc820b3d1c10240e990461d940bf885a81cf37ac70182cf1af500a60148014808f0f04023826281971f6420a81788183065c0fe408981ce34c2037c309029500c6137803080830b14020820e807f0554060403188ea01bc018803f10c2210c20a8856807f11d4018806f01d23a5409d8134806301bc23c80e9007e13e474a80890062032c424822f10b9032e0188e9509f200fc074847900de022421580cb10822164176870c8197061474084150fd500c674a84f9007e03a423c806f01960224018816719a208bc48f4031843606d40988011046200c410b4089811204dc4828a1f036a0614082889a826f124475f86390aba164c5da831d1211032e74a80cb10fe0b7a09ac91b026e24f2065c2e10d4a032c16f4031865e0cc401881c881d311d403784f91d2a03a448e893f082a24c2074c06f007e13e40748bb50b8a157475f8aab01d200fc5da85c50aba3afc27c8ac101d200fc5da85c50aba3afc20a84f914f103a603784f9154629c4046c415157101c653e893f14a6286c1cc83d71dad01be5c28426807f01bc01f84f900e202440714071811a01bc038803f09f2024420a808e81c71f8407a8a52811f038c3ea4071807e03c427c808f00e228a2047c4f9007e03d404887c080df03c4038403f81e201c4047806f09f23a5401f8135107d00fe170806f011e3a5427c80e90022) (ReplayFast.packedGroup 6 0xc4c05c4003812a137c2708313014e025402f80070196000c0098b6706722dd426f84dd09c211ec0dd84670a4d000e009833909be137427088dd00ce0e341c9841f00b202845f883830252000c5918b8d029e055c3038b088143137c26e801309c22374058838306f62fdc0508775175102c620f805909be000c0a780b10011019e062841f07a6016426e8bcb0706060429b818900ce02cc2298186819702542d4400789ba13841ff8007071a137c0588b8a800f2dc45e0805917ca0dfc0038bfb02462cec1e78129036e2c8204ac38f0129029e5b580cb071e0d545eb8421069213840288bd709be13745e983c3014e0dd40b240cb9776017c26f84e100260c4c5e8833917a608443ba801080c70f5c1ba405f8a4a137427080cb159a017c57783c500c6109c4ef406386ea137c26e84e1071e029c569842102ca014202fc0cb159a017c19a8347069e2ba457383cf06fe19742fa8463036e266c564405f959a137427083ff00c62ba41e7805e80c7138426e84df06262b9c031801307a60c7c0308eb50681017e574837f00be2b7426f84dd09c20e3c1898ad315ce0b940038f1102260ca2065cae10a4a1374270812302362bbc5698427159210841ba805107860ea44ef8ae9068a2b9a05ccadd067a2f02058c17b1cd9029e3ca887a812b137c26e881b12d63cd201fc1270b3e203a00bc453007d004e04a8013002e1cea051c4ed00ee06d410d82a9160e17ac31d819d055a128c06d8184812b11d404a409f885613b40da81b30b9a174412a85670792116a04ac0df012a005c1b58060812b02540198012812b037c0308663087e005c0c5852e810311d451340578856015a03bc0b10a3a057202ac4931275003e1068177001d013606580458fb209943e3403b82560112019c03b002a00cc01b847508ee11ac40d80f3061a01fc0758bb10c52035c0408411128d00ce2358055034200ec14b82af08ea005401b80b9014a028c0538f27006609c40e082c9002201dc200804c806702e405180a5013e0a5c28d803b002a015422681a308ee137c1108095006607e42cf8827052619bc61b80ed005e03e40964033812a02e4053846b08ee015428d809f09be0cc47938037089e00ec14b847504020a2c01980cd081e14aa066c0550342113c0d281b1001500ce11081a107fe06940d880fb0065025605c80550a36137c01b80a300760a5c00a84751a9205c40a384010a56231c04a840e817311dc01b819f00aa00ec30380ff08ee085423581a1052e0abc23a8015006e02e413881c1059200443608077009b30e46b981cb009902e602a80370a36264426f81a10d8200ec2278297031a14ac20781a50362002c01b803b081e005423a80958292206c7bf80f70cc614bc2498f1f16d1020618c83e708461e3420a879280ef01dc074405580aa11d40b140778742042c0da88f902fe1e1a026c8230dfa02e200ac01508ee020401d829b006e06541308245009a029c0f686a0809b11dc00a829b006e0e5437f80cd0129005623b8475002a013437f80770076137c14d852b002a11340ca826108d611d401b8bb702ea103c0d284fe802b0654130803b08ea11ac03b803708ee041c14d84df0b06114426a84cf09ae14ac315840f001209141de83a103da0524209892b10a6005454e41958076113c2dd858282d7167c2c14077853605ac100803b0be50136360804d00ee17cc77640e380e60e84030866319ee29e2039c07308ea29c2039c0e3032a066c0394195892e297c7cb891c82cf126c57840e38742018433186311d7e29e2038c0e300e101ae4d88195004701ac4d780610cc618c401b89a9039e26ac215802280d701ac23c899680d700dc4d4881d039e07440cd89ab11da06d40f7842b0dce03644c689b100d6168431e81cd0e8e128c0b341d1806e26a444281d1135e073c4d586510c72164c698819b11d907464d488850932073c77289aa839f26b44d8849308d626a4216847117fe26ba0e4c77b0f321d7c3b683110f8106e60da84f3043634c42e285bf0ace172c12141b1873e075a077cf5d0b2619b4030403381de00ca0d4c0610cc614bc617851700f904d61f0813508f906762f583cb0161000e001838a832f000c30d41878006138a003c003000d061600185ec8307000c5d940a9800602a20c0c0031c7d05e60018ec282cf000c77f40ab8156070a0b2c30b01a1058e01b881a82b711ac1d040c18c02030200ac493002905661fb803082ab104c7d1413b89322ef209bc48f01ea30d209ac309096614740e7410595262a747dc8cc482032a2c16a89c681ef03cc284407f8a0a198c7508f5d19ee25ea03ec07f154201f423c8a0480ff25ac54a807d08ee281203ec07f154201f44b58a9480fb01fc550807d0a12198c7508d3100fe2a8403e85090cc63a847ae897f125a19ac2bd833504ae272402680370fa2108c546407f88e22a6c23a8a9500fe24b40cd8a8d045e299203fc85508ea2a5454d898d0c7a01fa06cc1b5131a09ea03fc46114c901f603e8aa107be299203ec85500fa24b403f8a9514ca11c454d8461131a18f203fca6507b600dc546407d83362a341ed8a6480f7041432b4079806e19da00ac8b90c7a159c32286891655001628981f68007000c00280d90cc616ac00a81010e2d0056001849700fe01e42d5801506060dca00ac61d00f6))) (q (q (ReplayFast.packedGroup 6 0x4ea011c47500f200fc2388ebb015a0d642008643003a0114023803100e6008c044807b914a291c10680931b3901ce23a8079007e11c405683590802190c00e804500620714039807b00263aec48d81b5060a363203dc93911922ae44e7851305520762039c079007e11c405683590802190c00e80450062004c184807300d201ec24b8e990c72162404f827710d901ee03480d8808f00c4321801d038a0d64009804700f6038c04f808907c2299c48c83151159022651388a1062a242a03dc35900261fac41988431082126409a404d861236ca023c401015a038c6dc8dbf08aa364a022c1c5002601a41e9850d07ee0fec022894d01c501164a68475008a02340594045808a294c20a8050808b303c184816c807f01e423a847106b2190c200859f002a007400c801b0086243c7c1803515fe00fc0238ebb015a0134161859f084e067c0a2811716fe0d6c022404d802605040cc887d0506133201fc64300360d641fd850d033e051401f804c80f313ec23883590c8601e4200859f003a09b448781ff0e9211fc01a812105ae1b7a03cc04308ea069c27d8471015a09b423f83d3024223646d48d0f1a6a358c1bf80d3079e061201bc7f31012217c41c8309011100860fc81ab009e0082019c0bd001200dc019851700f2092a00ac29b002a01ec0b5403380661e1203cc03300f102f6019881a813b00cc3d1403b84ea00ea033c0c900cd01ee2cf807a80c31efc07a8a268067018401981a9017a11dc0a9809c817b00dc030c06112d639ac7b7406192d60184331874b19c22af205cc497035902ce23a8aa280430804010814c81630f5c00940af80fa06aa054c1690025029e12281c28147382c2028d5680af0e74279805681430c1c009409f9372027c66889b680570c1c015409f88ea26ec030866319ee26e2001c0030179026e00181be8133000c21e4095800607ea042c003058101fe00180e080fb000c0c940678706065a031c92f0826002202cc5130d1d0026004807d001b144c39d4009801a11d40048bcf150900260068b11001100f610d82a9049900ae23c8012801b01f40158e6b001900ae0158009112e2a42015cd29001b00340824017892e144c734400d8066000c004816102b622f44be810d00fa043c54e400980fa003401b802b002e2a4c0cd83fb08e221340048b2500fd005e03e8513002e092a004c0170056003400489c7033623c401b8471138205744e14017802e044400b84750056003445e84990079005e015800d00ce000c0068059002e26d4204819b08ea01f40318471092e01fe3e5892514662a3c07a806f836a026200bc02b0012271c24b801680b300ac0048059138e252400b8009001a00ac4e3819b11e201f4238881f1386027c4d94059805601640068067892e00f202cc47500b211c424b8a8e80b301f402c8063892e213202cc00d0336147403180590f96028c3be40638a3a2384051897680b300340cd8063092e0162031c4ed054e087414781b501320544156405f8612004a015c07d005625ac7358a90807b00dc5494035800626d2015c0370019005e23a89c0801b003423a8f35001a01f42898017111211e4009824b092200ac51b807d0612052c20a87c88057288c03787ba802f01f428980170b26150a00bc497002e34c43be4017801a005c03e85130a3e14442cd85b31f0201f45ee8471163a249a00bc00d08ea00243cd89bf138201f428989c509221444306801700d603d458d89b2802f00240068475138201f428989c50922147c2c988891a6223c2006c009001a271c0048085138900360068a8b010a2a22006c00d00561f3c0048fb9153a00cc45e84950069003601587cf00123ee45498a9d0922040400b897d0ed61f3c24882f50546147c2c9842d001a074c3ab853100f900d62f08100805700ac01983bf00f900ae7bf80610cc614bc03e8c7b09222da200bc0ef0cb6124c54e400d914e0864116400980ce005c006805f00c2198c750807d09ca0024116807f04320a545938191046e079a006c09502b211e4009801700620f4c015800d00fa294400b802b00620f4c0ac8479002600d403e8095001a0c240a580fc806b005c015803107a602540ac84790026003403180350136172407a803c813711d44bb400d8f92014406b8475001a2a1204ac19b002d017e02f80678136005a02fc01701ca25f4086865a802f017c00b896b128a249200bc05f002e040a02fc05f002e24ac00a810d1f722bc202fc07d002a251401b892310de35ac1f384770025005e01883fb08ea017c00b806314ba249405787ca80c7056423a8a32802f05641378063121a01f42898471146a057c451829b002e20d2031c05f00fa11e4009803107a60c245be80fc80bf056423c80130f92248c028813714b5016623a8924807b11d43e5403588ea2972013c5450a7a02a40c1805d0479001e06481788007000c1ac8027000604940038013007a0f4c321811f0b3e00d45c18afd00b22cb458a8b5d0186107c03181571189009e009803d0006009c5e983371d762f42013c027000500f6001840100062e1c0958b90800f255c001c4df09c2017c04a80130006001c189803d067a0cec5f2400780061494213800700060254009805f09be13843b0896517d2084479a8ba50612072c372405992ca2e42003c003012a004c26f84e1178e) (ReplayFast.packedGroup 6 0x9421f800b02f603845c9803b00e606f403e80a7001610fc0bd802501c22e4c01d81bd00e6012457c832f015e012c010807d0022047408a80130002006401480ed01f60e52014c0e7007e017c113402181c2088404c40138096069c00580e1053e021c40b80210ca90046005802502f603845c9803b037a1844096800b02320384042806d0a69002e01280730012002c0628013004a00b40088b33023a048401c8049005202c4017814d00e2033c041400b801600dc004400b818a004c012802d002200e402480b1003601ec0054037804a00e40098b33023a048402480c500520534017c0fd01660232014c32f066200bc05b81168027031401280730026019402c80b10052010c02780370376369a01bc28701a603dc2c58036809f02c402b8024808700a40328013016206f401281a702f607bc3418053037634f46368de9018e084c2de832f06ce38247058379030500a602c8065002602c444f807502f602c45c98059048a067c19780a3008600a40a1804f025901d6058802500ae004c068802480cb009402480b100b2031403a80790016020c00d802507a6086c0458c07016a0192045c06f017629da037c05100de038a041c02507a6006c05d893d0176019420a891a801700941e9801b0062002c289805f15da0ec424886130b262ed4405407980ea031402c80f100f20044038801b00f703d43af8f31071101c60088071003603d41c4877b082a1e22038c1b501c6023c20a807080f3071c0e280a5003a2d8a03ac073004901964978ee114cd016601c8024806f01ec6354025817a0094062858b0162004c1c68393006e01d421340438022035402180ee806f00dc04e40438022020c03284551ca9009600980250162031404584cb01c2162c01b889f048a02cc0cf86250e46004405180970b2e045c0d580cb00120164600823902aa00c2012c0c5017a004c2c5809d01160384021889f048a02cc0cf8025012e0cb405185cf1011010e05f81e2807f38046f482cf1af100de01b8c6f007e382201bc037008631b2011c411082e008a005c00b018500ce03c803281fb04e401940fb8016097207cc00b0261014e029803281ef002c16540f38016050200cc00b003103be00587a481db002c78740eb962200ca074c26d00650396285803281c313ec01940df8016274206dc00b104101ae005806a81b3002c3ce40d380160b0a055c00b1395028e00582c88143002c4e7409f801623ca048c50d0065022e23f80328103002c445407f8016274a039c3fd006501b6019818f009e180405584fb00fd01a653b841314cd015e024831280a3002c04f404987ee00ca018c849006201cc42e40318e020e3c0588861092e00c402481af107d012601980b110c20284433842d0336203410d884909ee01a201cc3fb006500c63b3808b006622244068849001200c42388862804700cc23a8aa9014200cc01c8a6f08ea2aa4444847110ba24dc557813f166a008c0da863d051100e601984751552014402f80b90c6e18e42ba85931a6208b449b84bd09f609b460483aa8063145c02b401b806600c401c8917003611d42388a4d14a601dc1ce8008807302b400d4031806600c40cd8050806300cc00d8471006611d420a8a4d14a600ae24b80488037006c0408032803728bc51585131989002e019826f001500560588842801700cc23a8033002a11e4062809100620f4c051813300160c0c75e82c71b522694687801b00461f6c5be8a46801700cc09980c508f200c400580d0802b00cc23c80c50122028c166802b01a6069c3088af9053600542ac8d1d18da1ab46f4803900da0042069c03308f200ac05183131b4d00ae015803281a3263c06940bb80be034200fc0bb00a1006e05180608027002c01940018036007c0a2832f000221e40098c2a81a736a46d38013189102d602f8ef081470564019408d811a028a016c1c7038a02d40168116819f06d404440cd819a033c63c803f1c3d033e01b801318f9033670d8c7700863862065cc6b1c0e010c01f8e031d7a3802059c3af0065023617880130119025e0198479012e002420480b30065025e2048009006611c423a80890c3e145c04b40b388e211d420980b2818b11c401940c38ec6208442b88071862218205ec479006502ce28b80890822025c53b40b188ea00ca04bc497012d02b620b8008813b31cc70680131c21025e050894e8127144c1cc84ef0a1d02366ac84051c1d022607184170cbd01360268d1c80f738040098e0280e7104400440698162025a02ccc291a82010c69f404d983a004c68f40458f7e1f4c20a87de80270ce400940438676004a01fc33d002500de19b801280470c8c0094019888a0272005c0cf1d7601e401f8471015a0d6432184010026167c00e8019003e010c022803100460e9c7cf83c1001614a41ca819f09b216bc076853308660ae40be835b0391008e75d8079007e11c405683590802190c00e80450062004c23a8069004600dc02c807311b200c403d804d041a36cc18489ce809b0134464407b80d608344524073802611d41eb807b00d50166018832300e636e41eb806b041a0162039c3231b3d016606c886a806f004c01b8323037636c201bc85f10720c241eb8db2804701e401f847106b2004c23a8023006e11d4039884300b22122039c4750fd21ffc41b80478856)) (q (ReplayFast.packedGroup 5 0x1f7a001c011000e00ac00d80130006018a00dc02b155200ac783400f8002006c01580b1001e004449e84f5001204f42178abc801f000400d802b0a26003c750852f091e00440588054801f004c058802b0d0a314c00880ad1235001e01580310162001c0088806800f02c406d8013160d0016000802b001e001400d80310162144c3b180f50fde308a002c02b016200144668081000e004443840058056003c05880110042008c002893c804708340588d310c7617143ef81730e0d0086008802b016201fc04f80510a26004c0dc801d885e037a002c0050f01003e008800f006200ac05888cd00fe0c4449e400f8056004c00780b101b600445838806801f02c400e800f002613b4015801110e205bc10688e501ba0a641518021045a0864146800903a63922010c513174d00660588018803b02c4015800f0033004404f400f8026144c015821b036a0c0405881670101001e0098003836a0aa462984650d0e12ec1284001817a025c0588001006a1cfc00480c50022008c044805100d2000c20981551082003c456400380a200440188921062a22d2000c011017a012404b8007083e000c000812f033e0cb2001c01d06c603e400c8002803b006404b800701a60ee41e084d109b2002400e8021082203ca010c09b0199001e062802101c61cfc02880d7123229bc59a800702dd008605e873f00460022001c0b10005007e00f8b06801b0314006801300422adc2498c188043003424b8c18803f0aa4009821b1a6216fc01e863b0706172c064802705fe1292006c013001a005606289388027127400380111ed9001e25184ed0a26086c00a842b003e004c154802100ba06d40034013802a01dc009801504360e5c016806b012e0eec1dc80f106062fd4427400780521d3401285e70cb20f2c003402d8732014200fc047002b086c24e8015005a007c425402d8162037a00ac0ad0029001e028863b09460144023802100ba06d4003803c805316d42f4802585a6001c168402184360aa4276823f003f26342e640018212000200ec12500010066072800080270244000401181d20002005c03d0bd62c1c31d805b00cd00060128039018a0094039804901660094039800b00020342005c033001500060588019004a0124039800b01c22be40d3817b17260cbc01d8011023a0134014801d0002088414b8267003d000600c800b004a05ec0708b93007601cc0248af900220474014804b003a045401080130002011200fc01d0026007a014c025001605ec0708b93007606f43088049074602ba00fc25f003e10540304019804a012421f861102f60e8c00c4021803a009403980a68033) (ReplayFast.packedGroup 3 0x5e80b1018a0014001800700160024008801f0001001e0018011000e2ae449f8d310b8a157405c400780220014006800f160e001a007c05f002d000600089128017000452340098002294a003c0030029001605e80a9000603140504003802200140058007000600ac058809f036a114c0098009071e003c03f4013853e002403f80c100820254007c4130155002e05880010016001c001806b0056036407a848f0b7e000410d806b08a601fc037801d0125002e001802b0031000e0588011001e00ac001841f002603ac00587808027000c007802b01d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24337 : (runProg 6 (evenMask 217) (s24337,get4 s24337 0) p24337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h15 h18 h23 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s24337 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5093 u84 84) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5683 u109 109) u117 117),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u47 Z2306 47),Z6715,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3663,(R Z7733 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5233,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2732,Z6857,Z2732,Z2732⟩,Z3880⟩,⟨⟨(R u76 Z479 76),Z5448,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1706,Z6052,Z1706,Z1706⟩,⟨Z3071,Z7061,Z3071,Z3071⟩,Z4490⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5566,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u7 Z1996 7),(R Z6356 u18 18),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3445,(R Z7461 u80 80),Z3445,Z3445⟩,Z4960⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5121 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1274 121),(R Z5707 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2461 47),Z6741,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3739,(R Z7781 u119 119),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z319 71),(R Z5268 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1547 u90 90),(R (R Z5837 u109 109) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2839,Z6897,Z2839,Z2839⟩,(R Z4142 u84 84)⟩,⟨⟨(R u76 Z581 76),(R (R Z5480 u107 107) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1770,Z6138,Z1770,Z1770⟩,⟨(R u126 Z3198 126),Z7138,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4591 u107 107) u109 109)⟩,⟨⟨Z897,Z5596,Z897,Z897⟩,⟨(R u121 Z2119 121),Z6424,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3509,(R (R Z7516 u18 18) u88 88),Z3509,Z3509⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5158 u84 84) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1364 u28 28),(R Z5770 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6787 u80 80),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3789⟩,⟨⟨(R u7 Z336 7),Z5292,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1600,(R (R Z5865 u117 117) u127 127),Z1600,Z1600⟩,⟨(R u121 Z2950 121),(R Z6939 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4319⟩,⟨⟨(R Z625 u15 15),(R (R Z5505 u117 117) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6220,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z3324,(R Z7253 u28 28),Z3324,Z3324⟩,Z4651⟩,⟨⟨(R Z964 u84 84),(R Z5626 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2188,(R Z6502 u88 88),Z2188,Z2188⟩,⟨Z3564,(R Z7568 u28 28),Z3564,Z3564⟩,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5182 u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1390,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1390,Z1390⟩,⟨(R u116 Z2643 116),Z6823,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3858⟩,⟨⟨(R u65 Z421 65),(R Z5423 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5990 u28 28),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6985 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4415⟩,⟨⟨Z685,Z5530,Z685,Z685⟩,⟨Z1897,(R Z6298 u80 80),Z1897,Z1897⟩,⟨Z3375,Z7379,Z3375,Z3375⟩,(R Z4914 u84 84)⟩,⟨⟨Z1054,(R Z5664 u109 109),Z1054,Z1054⟩,⟨Z2253,Z6588,Z2253,Z2253⟩,⟨Z3611,(R Z7646 u28 28),Z3611,Z3611⟩,(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5097 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1169 71),Z5688,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2386 126),(R Z6720 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3707,(R Z7741 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z247,Z5240,Z247,Z247⟩,⟨Z1485,(R (R Z5819 u109 109) u117 117),Z1485,Z1485⟩,⟨Z2741,Z6884,Z2741,Z2741⟩,Z3884⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5453 u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1726,Z6074,Z1726,Z1726⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7074 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4506⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5573 u117 117),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u71 Z2016 71),(R Z6368 u18 18),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3456,(R (R Z7490 u18 18) u88 88),Z3456,Z3456⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5129 u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1280 121),(R Z5756 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,(R Z6754 u28 28),Z2507,Z2507⟩,⟨Z3760,(R Z7802 u119 119),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z324 71),Z5275,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1560,(R Z5842 u127 127),Z1560,Z1560⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6918 u18 18),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z4199⟩,⟨⟨(R u76 Z588 76),(R (R Z5484 u109 109) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1791,Z6172,Z1791,Z1791⟩,⟨(R u126 Z3209 126),(R Z7189 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R Z913 u84 84),Z5611,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2151,(R Z6446 u119 119),Z2151,Z2151⟩,⟨Z3517,(R (R Z7524 u18 18) u28 28),Z3517,Z3517⟩,(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1370,(R Z5775 u117 117),Z1370,Z1370⟩,⟨(R (R (R Z2586 u18 18) u52 52) u58 58),(R (R Z6796 u18 18) u28 28),(R (R (R Z2586 u18 18) u52 52) u58 58),(R (R (R Z2586 u18 18) u52 52) u58 58)⟩,Z3806⟩,⟨⟨(R u7 Z342 7),Z5298,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1604 u127 127),Z5958,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2955 121),(R Z6953 u18 18),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4371⟩,⟨⟨(R Z649 u109 109),(R Z5513 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6244,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z3333,(R Z7298 u80 80),Z3333,Z3333⟩,Z4666⟩,⟨⟨Z969,(R (R Z5631 u109 109) u127 127),Z969,Z969⟩,⟨(R u47 Z2200 47),(R Z6520 u88 88),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3570,(R Z7589 u28 28),Z3570,Z3570⟩,(R Z5029 u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z5192 u84 84) u127 127),Z141,Z141⟩,⟨(R u76 Z1426 76),(R Z5797 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2665 u119 119),(R Z6833 u88 88),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3862⟩,⟨⟨(R u65 Z428 65),(R Z5427 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),Z6002,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3021 57),(R Z6997 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4435 u107 107)⟩,⟨⟨Z696,(R Z5547 u117 117),Z696,Z696⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z6308 u80 80) u88 88),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3385,(R (R Z7413 u28 28) u80 80),Z3385,Z3385⟩,Z4925⟩,⟨⟨(R Z1073 u117 117),(R Z5668 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2264 u12 12),Z6614,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3616,(R (R Z7689 u28 28) u88 88),Z3616,Z3616⟩,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5105 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1203 u23 23),Z5693,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u47 Z2402 47),Z6731,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3713,(R Z7750 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z290,(R Z5246 u127 127),Z290,Z290⟩,⟨Z1497,(R (R Z5824 u109 109) u117 117),Z1497,Z1497⟩,⟨(R u62 Z2777 62),Z6888,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4076⟩,⟨⟨(R Z519 u15 15),Z5467,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1758,Z6108,Z1758,Z1758⟩,⟨Z3124,(R Z7091 u18 18),Z3124,Z3124⟩,(R Z4559 u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z5582 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6386 u18 18),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3471,(R Z7495 u18 18),Z3471,Z3471⟩,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5137 u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R Z5761 u109 109),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R u57 Z2524 57),(R (R Z6779 u18 18) u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3776,(R Z7839 u119 119),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5281 u107 107) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5848 u117 117),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u57 Z2941 57),Z6924,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4218 u107 107)⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5489,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1816 u107 107),Z6184,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u47 Z3231 47),(R Z7195 u80 80),(R u47 Z3231 47),(R u47 Z3231 47)⟩,(R Z4627 u109 109)⟩,⟨⟨Z919,(R Z5616 u127 127),Z919,Z919⟩,⟨(R (R Z2162 u46 46) u58 58),Z6460,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3527,(R Z7539 u18 18),Z3527,Z3527⟩,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1375,Z5781,Z1375,Z1375⟩,⟨(R Z2611 u118 118),(R (R Z6805 u18 18) u119 119),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3824⟩,⟨⟨Z387,Z5305,Z387,Z387⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5968,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2959 121),Z6963,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4383⟩,⟨⟨Z653,(R Z5517 u117 117),Z653,Z653⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6260,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z3351,(R Z7316 u18 18),Z3351,Z3351⟩,(R Z4679 u117 117)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5639 u117 117),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2213,(R Z6538 u28 28),Z2213,Z2213⟩,⟨Z3577,(R (R Z7596 u28 28) u119 119),Z3577,Z3577⟩,(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨Z164,Z5216,Z164,Z164⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5802 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6842 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3868⟩,⟨⟨Z440,(R Z5435 u109 109),Z440,Z440⟩,⟨(R u65 Z1692 65),Z6016,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4453 u117 117)⟩,⟨⟨(R Z702 u80 80),(R (R Z5555 u107 107) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z6318 u80 80),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z3413,(R Z7427 u80 80),Z3413,Z3413⟩,(R Z4933 u117 117)⟩,⟨⟨Z1079,(R Z5673 u107 107),Z1079,Z1079⟩,⟨(R u76 Z2281 76),(R Z6650 u119 119),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3644,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3644,Z3644⟩,(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5113 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,Z5700,Z1235,Z1235⟩,⟨(R u47 (R Z2425 u15 15) 47),Z6735,(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨Z3729,Z7769,Z3729,Z3729⟩⟩,⟨⟨(R Z297 u102 102),Z5252,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u126 Z1536 126),(R Z5830 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2790 62),Z6892,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4115⟩,⟨⟨(R u76 Z574 76),(R Z5474 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1762,Z6120,Z1762,Z1762⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7120 u88 88),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4582⟩,⟨⟨(R u65 Z851 65),(R Z5589 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2086 57),(R Z6410 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3501,(R (R Z7511 u18 18) u119 119),Z3501,Z3501⟩,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5152 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1358,(R Z5766 u109 109),Z1358,Z1358⟩,⟨(R u121 Z2542 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783⟩,⟨⟨(R u71 Z332 71),(R Z5287 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1584,(R Z5856 u127 127),Z1584,Z1584⟩,⟨(R u57 Z2945 57),(R Z6931 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4246⟩,⟨⟨Z609,Z5494,Z609,Z609⟩,⟨Z1822,Z6200,Z1822,Z1822⟩,⟨Z3320,(R Z7240 u88 88),Z3320,Z3320⟩,(R Z4643 u109 109)⟩,⟨⟨(R Z940 u23 23),(R (R Z5621 u107 107) u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2183,(R Z6492 u119 119),Z2183,Z2183⟩,⟨Z3547,(R Z7548 u18 18),Z3547,Z3547⟩,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5174 u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1384,(R Z5788 u127 127),Z1384,Z1384⟩,⟨(R Z2635 u52 52),Z6811,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3835⟩,⟨⟨(R u1 Z401 1),(R Z5312 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5980,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2963 121),Z6975,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4395⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5523 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6280,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z3357,(R Z7355 u28 28),Z3357,Z3357⟩,(R Z4715 u117 117)⟩,⟨⟨(R Z1046 u23 23),(R Z5648 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2245,(R (R Z6568 u28 28) u119 119),Z2245,Z2245⟩,⟨Z3594,(R Z7617 u119 119),Z3594,Z3594⟩,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5227 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1464,(R (R Z5807 u107 107) u117 117),Z1464,Z1464⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6849,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3876⟩,⟨⟨(R u76 Z467 76),Z5441,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1700 65),Z6040,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z3046 121),Z7046,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4474⟩,⟨⟨(R u71 Z745 71),(R Z5561 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1990 7),(R Z6328 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3425,(R (R Z7445 u28 28) u80 80),Z3425,Z3425⟩,Z4956⟩,⟨⟨Z1108,(R Z5678 u107 107),Z1108,Z1108⟩,⟨(R u76 Z2286 76),(R Z6672 u119 119),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3651,(R Z7712 u88 88),Z3651,Z3651⟩,(R (R Z5072 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5094 u84 84) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1127 u118 118),(R Z5685 u109 109),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u47 Z2308 47),(R Z6716 u80 80),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3672,(R Z7734 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5234 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1476,(R (R Z5816 u107 107) u127 127),Z1476,Z1476⟩,⟨Z2735,Z6863,Z2735,Z2735⟩,Z3881⟩,⟨⟨(R u76 Z481 76),Z5449,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1712,Z6056,Z1712,Z1712⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7064,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4494⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5567,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R Z6358 u18 18) u88 88),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3446,(R Z7464 u80 80),Z3446,Z3446⟩,Z4961⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5125 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1276 121),(R (R Z5753 u107 107) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6744,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3754,Z7783,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z320 71),(R Z5269 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,Z5838,Z1553,Z1553⟩,⟨Z2842,(R Z6900 u119 119),Z2842,Z2842⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u76 Z582 76),(R Z5481 u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1773,Z6142,Z1773,Z1773⟩,⟨(R u126 Z3199 126),Z7145,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4594 u107 107)⟩,⟨⟨Z909,(R Z5597 u127 127),Z909,Z909⟩,⟨(R (R Z2131 u107 107) u109 109),Z6428,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3510,(R (R Z7518 u18 18) u88 88),Z3510,Z3510⟩,Z4989⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5159 u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1365 u28 28),Z5772,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u58 58),(R Z6789 u80 80),(R (R (R Z2582 u18 18) u52 52) u58 58),(R (R (R Z2582 u18 18) u52 52) u58 58)⟩,Z3801⟩,⟨⟨(R u7 Z337 7),(R Z5294 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1601 u127 127),(R Z5868 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2951 121),(R Z6940 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4322⟩,⟨⟨Z631,Z5509,Z631,Z631⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6232 u119 119),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3326,Z7258,Z3326,Z3326⟩,Z4654⟩,⟨⟨(R Z966 u84 84),(R Z5627 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u47 Z2194 47),(R Z6508 u88 88),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3566,(R (R Z7578 u28 28) u88 88),Z3566,Z3566⟩,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5186 u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1391,(R (R Z5794 u107 107) u109 109),Z1391,Z1391⟩,⟨(R u116 Z2647 116),(R Z6830 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3859⟩,⟨⟨(R u65 Z422 65),Z5424,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,(R Z5992 u28 28),Z1659,Z1659⟩,⟨Z3018,(R Z6986 u88 88),Z3018,Z3018⟩,(R Z4419 u127 127)⟩,⟨⟨Z686,(R Z5531 u127 127),Z686,Z686⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6300 u80 80),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z3376,(R (R (R Z7401 u18 18) u28 28) u80 80),Z3376,Z3376⟩,(R Z4915 u84 84)⟩,⟨⟨Z1060,Z5665,Z1060,Z1060⟩,⟨Z2254,(R Z6600 u119 119),Z2254,Z2254⟩,⟨Z3613,Z7656,Z3613,Z3613⟩,(R Z5052 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5098 u84 84) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1172 71),(R Z5689 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2390 126),(R Z6721 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3708,(R Z7742 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u38 Z267 38),Z5241,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1487,(R Z5821 u109 109),Z1487,Z1487⟩,⟨Z2743,Z6885,Z2743,Z2743⟩,Z3886⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5464 u107 107),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u38 Z1729 38),Z6080,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u116 Z3106 116),(R Z7075 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4510 u127 127)⟩,⟨⟨Z811,(R Z5576 u127 127),Z811,Z811⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6370 u18 18),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3458,(R (R Z7491 u18 18) u28 28),Z3458,Z3458⟩,Z4966⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5130 u84 84) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1282 u90 90),(R (R Z5757 u107 107) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2509 57),(R Z6764 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,Z7804,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5277 u107 107) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1566,(R Z5843 u117 117),Z1566,Z1566⟩,⟨(R u57 Z2938 57),Z6920,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4206⟩,⟨⟨(R u76 Z592 76),(R Z5486 u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1813 u107 107),(R Z6176 u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z7191 u80 80) u88 88),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5612,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6448 u119 119),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3519,(R (R Z7527 u18 18) u28 28),Z3519,Z3519⟩,Z4996⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5165 u84 84) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1372,Z5777,Z1372,Z1372⟩,⟨(R u116 Z2589 116),(R Z6799 u18 18),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3808⟩,⟨⟨(R u71 Z361 71),(R Z5299 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1605 u127 127),Z5960,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2956 121),(R Z6955 u18 18),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4374⟩,⟨⟨(R Z650 u109 109),Z5514,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u104 Z1851 104),Z6248,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3335,(R Z7299 u80 80),Z3335,Z3335⟩,Z4667⟩,⟨⟨Z976,Z5632,Z976,Z976⟩,⟨(R u47 Z2202 47),(R (R Z6530 u88 88) u119 119),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3572,(R Z7590 u28 28),Z3572,Z3572⟩,(R Z5030 u109 109)⟩⟩,⟨⟨⟨Z160,Z5212,Z160,Z160⟩,⟨Z1427,(R (R Z5798 u107 107) u117 117),Z1427,Z1427⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6839 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3863⟩,⟨⟨(R u65 Z430 65),Z5431,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1677 1),Z6004,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z3022 57),Z7003,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4439 u109 109)⟩,⟨⟨(R Z699 u80 80),Z5549,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u38 Z1930 38),(R (R Z6310 u28 28) u80 80),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3386,(R Z7415 u80 80),Z3386,Z3386⟩,Z4927⟩,⟨⟨(R Z1074 u117 117),Z5670,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2267 u12 12),(R Z6628 u119 119),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3619,(R (R Z7690 u28 28) u88 88),Z3619,Z3619⟩,(R (R Z5064 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5107 u84 84) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5694 u117 117),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u47 Z2404 47),Z6732,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3715,(R (R Z7753 u28 28) u119 119),Z3715,Z3715⟩⟩,⟨⟨Z294,Z5248,Z294,Z294⟩,⟨Z1498,(R Z5826 u109 109),Z1498,Z1498⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6889,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z4082⟩,⟨⟨(R u76 Z522 76),Z5468,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1759 u102 102),(R Z6112 u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4562⟩,⟨⟨(R u65 Z845 65),(R (R Z5583 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z6400 u18 18) u119 119),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3472,(R Z7497 u18 18),Z3472,Z3472⟩,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5148 u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5762 u109 109),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2525 57),(R Z6780 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3778⟩,⟨⟨(R u71 Z329 71),(R Z5283 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1580,(R (R Z5849 u117 117) u127 127),Z1580,Z1580⟩,⟨(R u57 Z2942 57),Z6925,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4223 u109 109)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5490 u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1817 u107 107),Z6188,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z3233 u64 64),(R Z7202 u18 18),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4631 u109 109)⟩,⟨⟨Z921,(R (R Z5617 u107 107) u109 109),Z921,Z921⟩,⟨Z2164,Z6464,Z2164,Z2164⟩,⟨Z3531,(R Z7542 u18 18),Z3531,Z3531⟩,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5170 u84 84) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1376,(R Z5782 u127 127),Z1376,Z1376⟩,⟨Z2613,(R Z6807 u88 88),Z2613,Z2613⟩,Z3825⟩,⟨⟨(R u1 Z389 1),(R Z5306 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5970 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2960 121),Z6964,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4387 u107 107)⟩,⟨⟨Z654,Z5519,Z654,Z654⟩,⟨(R u104 Z1857 104),Z6264,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3352,(R (R Z7319 u18 18) u119 119),Z3352,Z3352⟩,Z4687⟩,⟨⟨Z1023,(R Z5642 u127 127),Z1023,Z1023⟩,⟨Z2242,(R Z6542 u28 28),Z2242,Z2242⟩,⟨Z3589,Z7601,Z3589,Z3589⟩,Z5036⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5218 u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1447,(R (R Z5803 u107 107) u117 117),Z1447,Z1447⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6844 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3873⟩,⟨⟨(R u26 Z450 26),Z5437,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u65 Z1694 65),(R Z6028 u119 119),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3032 57),Z7018,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4455 u117 117)⟩,⟨⟨Z703,(R Z5557 u107 107),Z703,Z703⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6320 u80 80),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z3415,(R (R (R Z7434 u28 28) u80 80) u88 88),Z3415,Z3415⟩,Z4952⟩,⟨⟨(R (R Z1098 u18 18) u30 30),(R Z5674 u107 107),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2282,(R Z6652 u119 119),Z2282,Z2282⟩,⟨Z3645,(R Z7701 u88 88),Z3645,Z3645⟩,(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5114 u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5701 u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u47 (R Z2426 u15 15) 47),(R Z6737 u88 88),(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,⟨Z3733,Z7772,Z3733,Z3733⟩⟩,⟨⟨(R Z298 u102 102),(R Z5254 u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u126 Z1541 126),(R (R Z5831 u109 109) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6893,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u76 Z575 76),(R Z5475 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1763 u102 102),Z6124,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7121 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4583⟩,⟨⟨(R u65 Z853 65),Z5591,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),(R Z6412 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3503,(R (R (R Z7512 u18 18) u28 28) u88 88),Z3503,Z3503⟩,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5153 u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1359,(R (R Z5767 u109 109) u127 127),Z1359,Z1359⟩,⟨(R u121 Z2547 121),(R Z6784 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩,⟨⟨(R u71 Z333 71),(R (R Z5288 u109 109) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1585,(R Z5858 u117 117),Z1585,Z1585⟩,⟨(R u57 Z2946 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4247⟩,⟨⟨(R Z620 u15 15),(R Z5495 u117 117),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1827,Z6202,Z1827,Z1827⟩,⟨Z3321,(R Z7241 u88 88),Z3321,Z3321⟩,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R Z942 u23 23),(R Z5623 u107 107),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2185,(R (R Z6494 u28 28) u88 88),Z2185,Z2185⟩,⟨Z3548,(R (R Z7551 u18 18) u119 119),Z3548,Z3548⟩,(R (R Z5021 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5176 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1386,(R (R Z5789 u107 107) u109 109),Z1386,Z1386⟩,⟨(R Z2637 u52 52),Z6812,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3837⟩,⟨⟨(R u1 Z402 1),Z5419,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5984,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2964 121),Z6976,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4399⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5524 u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1871,(R Z6292 u119 119),Z1871,Z1871⟩,⟨Z3359,(R Z7356 u28 28),Z3359,Z3359⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R Z1047 u23 23),(R (R Z5649 u117 117) u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2247,Z6572,Z2247,Z2247⟩,⟨Z3595,(R Z7629 u119 119),Z3595,Z3595⟩,Z5042⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5228,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1469 u30 30),(R Z5809 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6850,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3877⟩,⟨⟨(R u76 Z470 76),Z5444,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1701 65),(R Z6044 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z3048 121),(R Z7058 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4478 u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R Z5562 u109 109) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6336 u80 80),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3427,(R (R Z7446 u28 28) u80 80),Z3427,Z3427⟩,(R Z4957 u107 107)⟩,⟨⟨Z1119,(R (R Z5679 u107 107) u127 127),Z1119,Z1119⟩,⟨(R u76 Z2287 76),(R Z6700 u119 119),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3653,(R Z7714 u88 88),Z3653,Z3653⟩,(R Z5088 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5095 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5686 u109 109) u127 127),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u47 Z2310 47),(R Z6717 u18 18),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3675,(R Z7735 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5237,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1481,(R Z5817 u109 109),Z1481,Z1481⟩,⟨Z2738,(R Z6868 u119 119),Z2738,Z2738⟩,Z3882⟩,⟨⟨(R Z491 u90 90),(R Z5450 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u38 Z1723 38),(R Z6060 u88 88),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7072 u28 28) u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4498 u117 117)⟩,⟨⟨(R (R Z781 u12 12) u15 15),Z5570,(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6360 u18 18) u88 88),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3451,(R Z7468 u80 80),Z3451,Z3451⟩,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5126 u84 84) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1277 121),(R Z5754 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2491 104),(R Z6749 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3756,Z7797,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z321 71),Z5272,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1554,(R Z5839 u117 117),Z1554,Z1554⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6902 u80 80),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u76 Z586 76),(R Z5482 u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1787,Z6148,Z1787,Z1787⟩,⟨(R u126 Z3205 126),Z7148,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4595 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5609 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2136,Z6434,Z2136,Z2136⟩,⟨Z3512,(R (R (R Z7521 u18 18) u88 88) u119 119),Z3512,Z3512⟩,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1366 u28 28),(R Z5773 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R Z6794 u18 18),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,Z3803⟩,⟨⟨(R u7 Z339 7),Z5296,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1602 u127 127),(R (R Z5871 u117 117) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2953 121),(R Z6942 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4339 u109 109)⟩,⟨⟨Z646,Z5511,Z646,Z646⟩,⟨(R u104 Z1845 104),(R Z6236 u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3328,Z7261,Z3328,Z3328⟩,(R Z4659 u117 117)⟩,⟨⟨(R Z967 u84 84),(R (R Z5628 u109 109) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u47 Z2196 47),(R Z6512 u88 88),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3568,(R Z7581 u88 88),Z3568,Z3568⟩,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5188 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1392,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1392,Z1392⟩,⟨(R u116 Z2648 116),(R Z6831 u88 88),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3860⟩,⟨⟨(R u65 Z424 65),Z5425,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),Z5996,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3019 57),(R Z6988 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4422⟩,⟨⟨Z687,(R Z5542 u107 107),Z687,Z687⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6304 u80 80),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z3382,(R (R Z7404 u18 18) u80 80),Z3382,Z3382⟩,(R Z4919 u84 84)⟩,⟨⟨Z1070,Z5666,Z1070,Z1070⟩,⟨Z2256,Z6602,Z2256,Z2256⟩,⟨Z3614,Z7667,Z3614,Z3614⟩,(R (R Z5053 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5101 u84 84) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1193,Z5691,Z1193,Z1193⟩,⟨(R u126 Z2393 126),Z6724,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3710,(R Z7744 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z268,(R Z5243 u117 117),Z268,Z268⟩,⟨Z1495,(R (R Z5822 u109 109) u127 127),Z1495,Z1495⟩,⟨Z2744,(R Z6886 u80 80),Z2744,Z2744⟩,Z3935⟩,⟨⟨(R Z517 u12 12),(R Z5465 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1746,(R Z6100 u119 119),Z1746,Z1746⟩,⟨(R u116 Z3117 116),(R Z7078 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4554 u107 107)⟩,⟨⟨(R u1 Z823 1),Z5579,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6374 u18 18),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3469,(R Z7493 u18 18),Z3469,Z3469⟩,(R Z4970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5132 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R Z5759 u107 107),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),(R Z6769 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,(R Z7822 u119 119),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z326 71),(R Z5278 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5845,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u57 Z2939 57),(R Z6922 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4208⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5487 u109 109) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1814,(R Z6178 u18 18),Z1814,Z1814⟩,⟨(R u47 Z3228 47),(R (R Z7192 u28 28) u80 80),(R u47 Z3228 47),(R u47 Z3228 47)⟩,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5613 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6452 u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3521,(R (R (R Z7530 u18 18) u28 28) u119 119),Z3521,Z3521⟩,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5166 u84 84) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1373,(R Z5778 u127 127),Z1373,Z1373⟩,⟨(R u116 Z2590 116),(R Z6800 u18 18),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3809⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5302 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1606,Z5962,Z1606,Z1606⟩,⟨(R u121 Z2957 121),Z6959,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4375⟩,⟨⟨(R Z651 u109 109),Z5515,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u116 Z1852 116),(R Z6252 u88 88),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3337,(R Z7300 u80 80),Z3337,Z3337⟩,(R Z4670 u127 127)⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5636,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2204,(R (R Z6532 u88 88) u119 119),Z2204,Z2204⟩,⟨Z3574,(R Z7591 u28 28),Z3574,Z3574⟩,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5213 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5800 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 Z2694 116),(R Z6840 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3864⟩,⟨⟨(R u65 Z431 65),Z5433,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1678 1),Z6008,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z3029 57),Z7009,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4443⟩,⟨⟨(R Z700 u80 80),(R Z5550 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u38 Z1931 38),(R (R Z6312 u28 28) u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3388,(R Z7416 u80 80),Z3388,Z3388⟩,(R Z4928 u107 107)⟩,⟨⟨(R Z1075 u117 117),(R Z5671 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2279,Z6632,Z2279,Z2279⟩,⟨Z3620,(R (R Z7691 u28 28) u88 88),Z3620,Z3620⟩,(R (R Z5065 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5108 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1206 u23 23) u56 56),Z5696,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u47 Z2407 47),(R Z6733 u80 80),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3716,(R Z7755 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R Z295 u102 102),(R Z5249 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u126 Z1530 126),(R (R Z5827 u109 109) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2781 62),(R Z6890 u88 88),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4091 u109 109)⟩,⟨⟨(R u76 Z525 76),(R Z5469 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1760 u102 102),(R Z6114 u18 18),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7099,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4566⟩,⟨⟨(R u65 Z847 65),(R Z5586 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6404,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3498,(R Z7504 u18 18),Z3498,Z3498⟩,Z4979⟩⟩,⟨⟨⟨Z35,(R (R Z5149 u84 84) u109 109),Z35,Z35⟩,⟨Z1341,(R Z5763 u109 109),Z1341,Z1341⟩,⟨(R u121 Z2535 121),(R Z6781 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨(R u71 Z330 71),(R (R Z5284 u107 107) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1581,(R Z5852 u127 127),Z1581,Z1581⟩,⟨(R u57 Z2943 57),Z6926,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4227⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5492,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1818,(R Z6192 u88 88),Z1818,Z1818⟩,⟨Z3318,(R (R Z7205 u18 18) u28 28),Z3318,Z3318⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z926,(R Z5618 u107 107),Z926,Z926⟩,⟨Z2177,Z6468,Z2177,Z2177⟩,⟨Z3534,(R (R Z7545 u18 18) u119 119),Z3534,Z3534⟩,Z5016⟩⟩,⟨⟨⟨Z87,(R (R (R Z5171 u84 84) u109 109) u127 127),Z87,Z87⟩,⟨Z1377,(R Z5784 u117 117),Z1377,Z1377⟩,⟨Z2632,(R Z6808 u28 28),Z2632,Z2632⟩,Z3830⟩,⟨⟨(R u1 Z392 1),(R Z5308 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5972 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2961 121),(R Z6972 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4391 u109 109)⟩,⟨⟨Z657,(R Z5520 u127 127),Z657,Z657⟩,⟨(R u116 (R u104 Z1861 104) 116),Z6268,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩,(R Z4691 u127 127)⟩,⟨⟨Z1032,Z5645,Z1032,Z1032⟩,⟨Z2243,(R Z6548 u28 28),Z2243,Z2243⟩,⟨Z3591,Z7605,Z3591,Z3591⟩,Z5037⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5221 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1458,(R Z5805 u107 107),Z1458,Z1458⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6847 u28 28) u119 119),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3874⟩,⟨⟨(R u26 Z459 26),Z5438,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3033 57),(R Z7026 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4456 u117 117)⟩,⟨⟨(R Z704 u80 80),(R (R Z5558 u107 107) u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z6322 u80 80),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z3422,(R (R Z7436 u80 80) u88 88),Z3422,Z3422⟩,Z4953⟩,⟨⟨(R (R Z1101 u18 18) u30 30),(R Z5675 u107 107),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u76 Z2283 76),Z6660,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3647,(R Z7705 u88 88),Z3647,Z3647⟩,(R (R Z5069 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5117 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5703 u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u47 (R Z2427 u15 15) 47),(R Z6738 u28 28),(R u47 (R Z2427 u15 15) 47),(R u47 (R Z2427 u15 15) 47)⟩,⟨Z3735,Z7776,Z3735,Z3735⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),Z5256,(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R u126 Z1542 126),(R (R Z5833 u109 109) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2836,Z6894,Z2836,Z2836⟩,(R Z4120 u127 127)⟩,⟨⟨(R u76 Z576 76),(R Z5476 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1764 u102 102),(R Z6128 u88 88),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z3181 62),(R Z7129 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4587 u127 127)⟩,⟨⟨(R u65 Z854 65),Z5592,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),Z6416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3505,(R (R Z7514 u18 18) u88 88),Z3505,Z3505⟩,Z4985⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5155 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1362 u28 28),Z5768,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2556 u117 117),(R Z6785 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3786⟩,⟨⟨Z334,(R Z5290 u109 109),Z334,Z334⟩,⟨Z1590,(R (R Z5859 u117 117) u127 127),Z1590,Z1590⟩,⟨(R u57 Z2947 57),(R Z6937 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4250 u127 127)⟩,⟨⟨(R Z621 u15 15),(R Z5498 u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1833,Z6208,Z1833,Z1833⟩,⟨Z3322,(R Z7249 u28 28),Z3322,Z3322⟩,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R Z943 u23 23),(R (R Z5624 u107 107) u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2186,(R (R Z6496 u28 28) u88 88),Z2186,Z2186⟩,⟨Z3550,(R (R Z7556 u18 18) u119 119),Z3550,Z3550⟩,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5177 u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1388,(R (R Z5790 u107 107) u109 109),Z1388,Z1388⟩,⟨Z2639,(R Z6818 u88 88),Z2639,Z2639⟩,Z3840⟩,⟨⟨(R u65 Z415 65),Z5421,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5986 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6981 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4407 u117 117)⟩,⟨⟨Z683,Z5525,Z683,Z683⟩,⟨(R u38 Z1879 38),(R (R Z6294 u18 18) u80 80),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3372,Z7364,Z3372,Z3372⟩,(R Z4731 u127 127)⟩,⟨⟨Z1050,(R Z5652 u127 127),Z1050,Z1050⟩,⟨Z2248,Z6576,Z2248,Z2248⟩,⟨Z3596,(R Z7636 u88 88),Z3596,Z3596⟩,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5230,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1470 u30 30),(R (R Z5810 u107 107) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2723,Z6852,Z2723,Z2723⟩,Z3878⟩,⟨⟨Z473,(R Z5445 u107 107),Z473,Z473⟩,⟨(R u65 Z1703 65),(R Z6046 u18 18),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z3059 121),Z7059,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4484 u109 109)⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5564 u109 109),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u7 Z1993 7),(R (R Z6348 u80 80) u119 119),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3428,(R (R Z7447 u28 28) u80 80),Z3428,Z3428⟩,(R Z4958 u109 109)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R Z5680 u109 109),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u76 Z2288 76),Z6713,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3656,(R (R Z7717 u88 88) u119 119),Z3656,Z3656⟩,(R Z5089 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5096 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1167 71),Z5687,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2320 u46 46),Z6719,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3677,(R Z7737 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5239 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1484,(R Z5818 u109 109),Z1484,Z1484⟩,⟨Z2740,(R Z6873 u119 119),Z2740,Z2740⟩,Z3883⟩,⟨⟨Z493,Z5452,Z493,Z493⟩,⟨(R u38 Z1724 38),Z6068,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7073 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4500 u117 117)⟩,⟨⟨(R Z782 u15 15),(R Z5571 u127 127),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z6362 u18 18) u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3452,(R (R Z7473 u80 80) u119 119),Z3452,Z3452⟩,Z4964⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5128 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1279 121),(R Z5755 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z6750 u18 18),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3757,Z7799,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z322 71),(R Z5273 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1557,Z5841,Z1557,Z1557⟩,⟨(R (R Z2849 u23 23) u56 56),Z6909,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u76 Z587 76),(R Z5483 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1788,(R Z6168 u119 119),Z1788,Z1788⟩,⟨(R u126 Z3206 126),Z7154,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4603 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5610,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2145,Z6436,Z2145,Z2145⟩,⟨Z3515,(R (R Z7523 u18 18) u28 28),Z3515,Z3515⟩,Z4992⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5163 u84 84) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1369,Z5774,Z1369,Z1369⟩,⟨(R (R Z2585 u18 18) u58 58),(R (R Z6795 u18 18) u88 88),(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,Z3805⟩,⟨⟨(R u7 Z340 7),(R Z5297 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1603 u127 127),Z5956,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2954 121),(R (R Z6949 u18 18) u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4367 u127 127)⟩,⟨⟨(R Z647 u109 109),(R Z5512 u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u104 Z1849 104),(R Z6240 u18 18),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3331,(R (R Z7297 u28 28) u80 80),Z3331,Z3331⟩,Z4665⟩,⟨⟨(R Z968 u84 84),(R Z5630 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2198,(R Z6518 u88 88),Z2198,Z2198⟩,⟨Z3569,(R Z7588 u28 28),Z3569,Z3569⟩,(R (R Z5028 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1393,(R Z5796 u107 107),Z1393,Z1393⟩,⟨(R u116 Z2649 116),(R Z6832 u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3861⟩,⟨⟨(R u65 Z427 65),Z5426,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),Z5998,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3020 57),(R Z6994 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4429⟩,⟨⟨Z695,(R Z5543 u109 109),Z695,Z695⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z6306 u80 80) u88 88),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z3384,(R (R Z7407 u18 18) u80 80),Z3384,Z3384⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R Z1072 u117 117),Z5667,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2259,Z6608,Z2259,Z2259⟩,⟨Z3615,(R (R Z7688 u28 28) u88 88),Z3615,Z3615⟩,(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5102 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1194,(R Z5692 u127 127),Z1194,Z1194⟩,⟨(R (R Z2396 u102 102) u109 109),Z6725,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3712,(R Z7748 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z287,Z5245,Z287,Z287⟩,⟨Z1496,(R Z5823 u109 109),Z1496,Z1496⟩,⟨Z2745,(R Z6887 u18 18),Z2745,Z2745⟩,Z4074⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5466,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1752,Z6104,Z1752,Z1752⟩,⟨(R Z3120 u128 128),(R (R Z7085 u18 18) u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4555 u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5580 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6380 u18 18),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3470,(R Z7494 u18 18),Z3470,Z3470⟩,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5136 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5760 u107 107) u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z6773,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,(R Z7829 u119 119),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z327 71),(R Z5279 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5846 u127 127),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R u57 Z2940 57),Z6923,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4215⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5488,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1815 u107 107),(R Z6180 u18 18),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u47 Z3230 47),(R Z7194 u80 80),(R u47 Z3230 47),(R u47 Z3230 47)⟩,(R Z4623 u109 109)⟩,⟨⟨Z917,Z5615,Z917,Z917⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6456 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3525,(R Z7535 u18 18),Z3525,Z3525⟩,Z5000⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5167 u84 84) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1374,(R Z5779 u117 117),Z1374,Z1374⟩,⟨(R u116 Z2602 116),(R Z6802 u18 18),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3823⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5303 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1614,Z5964,Z1614,Z1614⟩,⟨(R u121 Z2958 121),(R Z6961 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4376⟩,⟨⟨Z652,Z5516,Z652,Z652⟩,⟨(R u104 Z1855 104),(R Z6256 u28 28),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3341,(R Z7303 u80 80),Z3341,Z3341⟩,(R Z4671 u127 127)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5638,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u47 Z2207 47),(R Z6536 u28 28),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3575,(R Z7593 u28 28),Z3575,Z3575⟩,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5214 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5801 u107 107) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u116 Z2695 116),(R Z6841 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3866⟩,⟨⟨Z436,(R Z5434 u107 107),Z436,Z436⟩,⟨(R u65 Z1689 65),Z6014,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3030 57),Z7012,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4447⟩,⟨⟨(R Z701 u80 80),(R Z5552 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u38 Z1934 38),(R Z6316 u80 80),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3390,(R Z7419 u80 80),Z3390,Z3390⟩,Z4930⟩,⟨⟨Z1076,(R (R Z5672 u107 107) u109 109),Z1076,Z1076⟩,⟨Z2280,Z6638,Z2280,Z2280⟩,⟨Z3642,(R (R Z7693 u28 28) u88 88),Z3642,Z3642⟩,(R Z5066 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5111 u84 84) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5697 u127 127),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u47 Z2413 47),(R Z6734 u18 18),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3725,(R (R Z7765 u28 28) u119 119),Z3725,Z3725⟩⟩,⟨⟨(R Z296 u102 102),Z5251,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u126 Z1535 126),(R (R Z5828 u109 109) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6891 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4107 u117 117)⟩,⟨⟨(R Z545 u107 107),(R Z5472 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1761 u102 102),(R Z6116 u18 18),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7100,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4575 u117 117)⟩,⟨⟨(R u65 Z849 65),Z5588,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,(R Z6408 u88 88),Z2083,Z2083⟩,⟨Z3500,(R Z7508 u18 18),Z3500,Z3500⟩,Z4981⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5151 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1352,(R (R Z5764 u109 109) u117 117),Z1352,Z1352⟩,⟨(R u121 Z2541 121),(R (R Z6782 u80 80) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨(R u71 Z331 71),(R Z5286 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1582,(R Z5853 u117 117),Z1582,Z1582⟩,⟨(R u57 Z2944 57),Z6928,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4240 u117 117)⟩,⟨⟨Z599,(R Z5493 u127 127),Z599,Z599⟩,⟨Z1820,(R Z6196 u28 28),Z1820,Z1820⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R Z938 u23 23),(R Z5619 u107 107),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2180,Z6472,Z2180,Z2180⟩,⟨Z3545,(R Z7546 u18 18),Z3545,Z3545⟩,(R Z5017 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5172 u84 84),Z88,Z88⟩,⟨Z1379,(R (R Z5785 u117 117) u127 127),Z1379,Z1379⟩,⟨(R Z2634 u52 52),Z6810,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3833⟩,⟨⟨(R u1 Z398 1),(R (R Z5309 u117 117) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1633,(R Z5976 u18 18),Z1633,Z1633⟩,⟨(R u121 Z2962 121),Z6973,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4392 u109 109)⟩,⟨⟨Z663,Z5522,Z663,Z663⟩,⟨(R u104 Z1862 104),Z6272,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3355,(R Z7354 u28 28),Z3355,Z3355⟩,(R Z4695 u117 117)⟩,⟨⟨(R Z1044 u23 23),(R Z5646 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2244,(R Z6554 u28 28),Z2244,Z2244⟩,⟨Z3593,Z7612,Z3593,Z3593⟩,(R Z5038 u117 117)⟩⟩,⟨⟨⟨Z194,Z5222,Z194,Z194⟩,⟨Z1461,(R (R Z5806 u107 107) u127 127),Z1461,Z1461⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6848,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3875⟩,⟨⟨(R Z462 u12 12),(R Z5439 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1698 65),Z6032,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3034 57),Z7045,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5560 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1977,(R Z6324 u80 80),Z1977,Z1977⟩,⟨Z3424,(R (R Z7437 u80 80) u88 88),Z3424,Z3424⟩,Z4954⟩,⟨⟨(R (R Z1102 u18 18) u30 30),(R (R Z5676 u107 107) u117 117),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u76 Z2284 76),(R Z6670 u119 119),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3649,(R Z7708 u88 88),Z3649,Z3649⟩,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5119 u84 84) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),(R (R Z5704 u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,Z6740,Z2454,Z2454⟩,⟨Z3738,Z7778,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z318 71),(R Z5257 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1546 126),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2837,Z6895,Z2837,Z2837⟩,(R Z4135 u84 84)⟩,⟨⟨(R u76 Z580 76),(R (R Z5477 u107 107) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7130 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z5594 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2117 121),Z6420,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3506,(R (R Z7515 u18 18) u88 88),Z3506,Z3506⟩,Z4986⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5156 u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),Z5769,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,(R Z6786 u80 80),Z2560,Z2560⟩,Z3787⟩,⟨⟨(R u7 Z335 7),(R (R Z5291 u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1591,(R Z5862 u127 127),Z1591,Z1591⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6938 u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4315⟩,⟨⟨(R Z623 u15 15),(R Z5502 u127 127),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6212,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z3323,(R Z7250 u28 28),Z3323,Z3323⟩,Z4650⟩,⟨⟨Z956,(R Z5625 u109 109),Z956,Z956⟩,⟨Z2187,(R Z6500 u88 88),Z2187,Z2187⟩,⟨Z3563,(R (R Z7563 u18 18) u119 119),Z3563,Z3563⟩,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5178 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1389,(R (R Z5791 u107 107) u109 109),Z1389,Z1389⟩,⟨(R u116 Z2642 116),Z6822,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3854⟩,⟨⟨(R u65 Z418 65),(R Z5422 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5988 u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6984 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4408 u117 117)⟩,⟨⟨Z684,Z5526,Z684,Z684⟩,⟨Z1885,(R (R Z6296 u18 18) u80 80),Z1885,Z1885⟩,⟨Z3373,Z7377,Z3373,Z3373⟩,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z1051,(R Z5663 u107 107),Z1051,Z1051⟩,⟨Z2250,Z6580,Z2250,Z2250⟩,⟨Z3610,(R Z7637 u88 88),Z3610,Z3610⟩,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5231 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1471 u30 30),(R (R Z5812 u107 107) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2729,Z6856,Z2729,Z2729⟩,Z3879⟩,⟨⟨(R u76 Z477 76),Z5447,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1704 65),(R Z6048 u18 18),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7060,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4486⟩,⟨⟨Z774,(R (R Z5565 u109 109) u127 127),Z774,Z774⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z6352 u18 18),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3443,(R Z7454 u80 80),Z3443,Z3443⟩,Z4959⟩,⟨⟨(R (R Z1125 u88 88) u118 118),(R Z5681 u109 109),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2289 u107 107),Z6714,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3658,(R Z7719 u88 88),Z3658,Z3658⟩,(R Z5092 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24337 ok24337)
