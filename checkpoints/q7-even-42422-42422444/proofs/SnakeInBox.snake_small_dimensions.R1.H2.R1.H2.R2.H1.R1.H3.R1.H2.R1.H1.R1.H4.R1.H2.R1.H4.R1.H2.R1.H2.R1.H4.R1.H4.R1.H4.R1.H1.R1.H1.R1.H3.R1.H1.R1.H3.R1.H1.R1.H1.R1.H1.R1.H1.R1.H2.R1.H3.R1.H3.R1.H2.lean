import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s30637 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855464061865049227292) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 125351439925344) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 7231844327605877866504) (lf 57729259987013) (lf 57729259987013)) (lf 16712130791)) (node (node (lf 42334217805837) (lf 8412580087702768582708) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1130507969470382092) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8191075021639542636556) (lf 1728595) (lf 1728595)) (lf 3211543)) (node (node (lf 945853788350218387) (lf 9150503897146556252218) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16174817457) (lf 1130511269347491872) (lf 16174817457) (lf 16174817457)) (node (lf 12913153249393756454942) (lf 855785095008075808) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 1116978478555529244)) (node (node (lf 1286173) (lf 1035947767908483144) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 134704671424600) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16175177957) (lf 972888577166475338) (lf 16175177957) (lf 16175177957)) (lf 1117012562409111563))) (node (node (node (lf 1204359) (lf 837764095804915756) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 9150666050922397696102) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 972878683709308936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2105595)) (node (node (lf 139275) (lf 918833287144243252) (lf 139275) (lf 139275)) (node (lf 1062946280693907596) (lf 138001058529300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369429) (lf 882786895388688404) (lf 48933972369429) (lf 48933972369429)) (lf 3227943)) (node (node (lf 10537312389) (lf 8855473085556978401338) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 1130514568150859812) (lf 1482805) (lf 1482805)) (node (lf 15369789635) (lf 882806693175001126) (lf 15369789635) (lf 15369789635)) (lf 98963160465419)) (node (node (lf 2214846487) (lf 131948912394312) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744817) (lf 1103500669115629636) (lf 141300197744817) (lf 141300197744817)) (lf 7449960495) (lf 126450951569419))) (node (node (node (lf 4630683653) (lf 8043735273822407524396) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 134702523547656) (lf 12416589991) (lf 12416589991)) (node (lf 42336164282380) (lf 8191327221019652587528) (lf 42336164282380) (lf 42336164282380)) (lf 3187075)) (node (node (lf 1433759) (lf 98963160825908) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1130511268676403222) (lf 12819243183) (lf 12819243183)) (node (lf 14967054487) (lf 882786897804951572) (lf 14967054487) (lf 14967054487)) (lf 3162439)) (node (node (lf 10134659209) (lf 8412670166292385923136) (lf 10134659209) (lf 10134659209)) (node (lf 4161159206) (lf 137999850209318) (lf 4161159206) (lf 4161159206)) (node (lf 1892455) (lf 7453340386469849055280) (lf 1892455) (lf 1892455)) (lf 954868683179196480)) (node (node (lf 1318945) (lf 8412697198885266473044) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1130534362850115672) (lf 15235326147) (lf 15235326147)) (lf 7584202800) (lf 810733701947621404))) (node (node (node (lf 1237127) (lf 1035922479409578028) (lf 1237127) (lf 1237127)) (node (lf 58827026571307) (lf 1103463281961631756) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 8191020978444014092300) (lf 7449731143) (lf 7449731143)) (lf 3326217)) (node (node (lf 1187977) (lf 8043645209526441345082) (lf 1187977) (lf 1187977)) (node (lf 11216124826914795126800) (lf 138001460477978) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2040025) (lf 972859989864153110) (lf 2040025) (lf 2040025)) (lf 3187075)) (node (node (lf 14563942537) (lf 1080969471202246720) (lf 14563942537) (lf 14563942537)) (node (lf 105015911276715) (lf 1130507971886301232) (lf 105015911276715) (lf 105015911276715)) (node (lf 66527500755045) (lf 882809987549134910) (lf 66527500755045) (lf 66527500755045)) (lf 9060565064)) (node (node (lf 864779649745649808) (lf 1080980466318524500) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311429) (lf 5903624711100845686792) (lf 125907840311429) (lf 125907840311429)) (lf 2007219) (lf 1116978477548503068)))) (node (node (node (node (lf 548871) (lf 9150620974244193681436) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 1117019159478976608) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 738665112659066888) (lf 57729259986953) (lf 57729259986953)) (lf 8121024600)) (node (node (lf 95118293082253) (lf 918833285130944564) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299309604) (lf 1130514566540247052) (lf 26391299309604) (lf 26391299309604)) (node (lf 6107586627) (lf 792710504929165324) (lf 6107586627) (lf 6107586627)) (lf 3326231)) (node (node (lf 29139004465157) (lf 9150539925943575281722) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 1130525562998865952) (lf 1466419) (lf 1466419)) (node (lf 53332690018337) (lf 882793492593016864) (lf 53332690018337) (lf 53332690018337)) (lf 981879282806915079)) (node (node (lf 18143888187405) (lf 125351037239368) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935485086) (lf 16845832296) (lf 105565935485086) (lf 105565935485086)) (lf 15906676909) (lf 126450683084811))) (node (node (node (lf 1597587) (lf 864785692898099244) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 1103463281693196296) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416455883) (lf 7969849198544423469064) (lf 120410416455883) (lf 120410416455883)) (lf 2007277)) (node (node (lf 385031) (lf 954862083492184116) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 1130525562193559572) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547348) (lf 720657308937617428) (lf 48384216547348) (lf 48384216547348)) (lf 3162411)) (node (node (lf 14295408773) (lf 9150666026733141884986) (lf 14295408773) (lf 14295408773)) (node (lf 29140413874196) (lf 1130534359360454692) (lf 29140413874196) (lf 29140413874196)) (node (lf 1876069) (lf 999900283486847014) (lf 1876069) (lf 1876069)) (lf 1116991671687872523)) (node (node (lf 4228112411) (lf 9150539935839179931724) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119024) (lf 1130534361507938372) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132507192058063) (lf 131948912394251))) (node (node (node (lf 10000375941) (lf 9150539918246993887276) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 1103489669972656136) (lf 11879620745) (lf 11879620745)) (node (lf 112713566560397) (lf 666609712409772044) (lf 112713566560397) (lf 112713566560397)) (lf 3252619)) (node (node (lf 1187857) (lf 1026919678201331764) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 1130522263792844822) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060246) (lf 999880488116797460) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3293511)) (node (node (lf 12416458903) (lf 9150539929242110165056) (lf 12416458903) (lf 12416458903)) (node (lf 12953526453) (lf 1130500274902138922) (lf 12953526453) (lf 12953526453)) (node (lf 61029808365607) (lf 104465953521726) (lf 61029808365607) (lf 61029808365607)) (lf 105560230330379)) (node (node (lf 53330676293661) (lf 1026937269984690260) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 138004682096744) (lf 1613893) (lf 1613893)) (lf 16175194289) (lf 837755299711893532))) (node (node (node (lf 9740205138888510980100) (lf 1116987273641803820) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 137998104739852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958095) (lf 675616916899020812) (lf 1958095) (lf 1958095)) (lf 3260685)) (node (node (lf 1204243) (lf 864793390150582330) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 138002265882650) (lf 11879702701) (lf 11879702701)) (node (lf 51683154083914) (lf 999887084514967578) (lf 51683154083914) (lf 51683154083914)) (lf 810733698323546123)) (node (node (lf 972878685320429716) (lf 112156629106760) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 137451504287914) (lf 1130514568956166192) (lf 137451504287914) (lf 137451504287914)) (node (lf 66527500755017) (lf 104460584534078) (lf 66527500755017) (lf 66527500755017)) (lf 112157300195339)) (node (node (lf 2886000675) (lf 119853881753690) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 7453151213295266594824) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023603) (lf 9150539909450900865052)))) (node (node (node (node (lf 286739) (lf 7822230229749414133804) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 1035953265735155812) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745161) (lf 747672309632122888) (lf 57730333745161) (lf 57730333745161)) (lf 141303956054201)) (node (node (lf 112710479093893) (lf 1026919677798449204) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 1130534357749841932) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 7453340366678639755276) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 10182981046450943836164) (lf 981886980462428218) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187603) (lf 1130494776941264932) (lf 3557187603) (lf 3557187603)) (node (lf 6510280736) (lf 1071944679627227168) (lf 6510280736) (lf 6510280736)) (lf 1116987273641295883)) (node (node (lf 88521223348365) (lf 136347495694408) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738289045536) (lf 138001460543550) (lf 35738289045536) (lf 35738289045536)) (lf 7584211051) (lf 136348502524000))) (node (node (node (lf 872488965) (lf 981879282807144492) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 137997836304392) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263389532354) (lf 7969876220142187741192) (lf 113263389532354) (lf 113263389532354)) (lf 901182)) (node (node (lf 81605370723245044590002182) (lf 9150539922645040398388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1130493676490096662) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 828753600833699860) (lf 119311307415701) (lf 119311307415701)) (lf 3178801)) (node (node (lf 117110136348821) (lf 1026926274868215872) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319140) (lf 138001058676774) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 55531914428452) (lf 882796791127900198) (lf 55531914428452) (lf 55531914428452)) (lf 102261695397895)) (node (node (lf 6375858207) (lf 8486529206778466173004) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 16845176902) (lf 1597507) (lf 1597507)) (lf 1080995317645164718) (lf 1117024657037197323))) (node (node (node (lf 13221666949) (lf 9150566939844758159404) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275492) (lf 1103492968507588616) (lf 101166882275492) (lf 101166882275492)) (node (lf 15906480269) (lf 6272559594774731063308) (lf 15906480269) (lf 15906480269)) (lf 3318163)) (node (node (lf 2214731785) (lf 8855473082258443518004) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 1130534358420930582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 828753600967917590) (lf 1777753) (lf 1777753)) (lf 3342675)) (node (node (lf 14564139159) (lf 1026926274868412480) (lf 14564139159) (lf 14564139159)) (node (lf 2039993) (lf 138000118366250) (lf 2039993) (lf 2039993)) (node (lf 135805726941351) (lf 107764488405060) (lf 135805726941351) (lf 135805726941351)) (lf 1116998268757737483)) (node (node (lf 10625756967207516225552) (lf 1117009263874277460) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042054213) (lf 5903588682303826657288) (lf 55531042054213) (lf 55531042054213)) (lf 811091) (lf 864776897476165660))) (node (node (node (lf 1122437) (lf 8412553066105004310580) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 1130493675819008012) (lf 102815948431523) (lf 102815948431523)) (node (lf 16174932173) (lf 76970511777804) (lf 16174932173) (lf 16174932173)) (lf 3244303)) (node (node (lf 1812127763) (lf 981886979388538938) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 138004682096666) (lf 16174686383) (lf 16174686383)) (node (lf 137453853434066) (lf 738678304516898848) (lf 137453853434066) (lf 137453853434066)) (lf 981870486713761803)) (node (node (lf 50029725442067) (lf 116554675683400) (lf 50029725442067) (lf 50029725442067)) (node (lf 532543) (lf 138000521297968) (lf 532543) (lf 532543)) (node (lf 66528037642313) (lf 972885277557702724) (lf 66528037642313) (lf 66528037642313)) (lf 1026937269984591883)) (node (node (lf 11208532131) (lf 9150612001129799385178) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 7231799291609604079624) (lf 56629748359235) (lf 56629748359235)) (lf 1859795) (lf 8855419025868775440412)))) (node (node (node (node (lf 1106053) (lf 7084387488397454164012) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 1117018059967381604) (lf 11611185285) (lf 11611185285)) (node (lf 58829040083011) (lf 792708305905909768) (lf 58829040083011) (lf 58829040083011)) (lf 1121531563521802424)) (node (node (lf 918820095555379332) (lf 1116991671688036404) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577741) (lf 1130494775867523092) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 76972793839628) (lf 1728659) (lf 1728659)) (lf 3178789)) (node (node (lf 14295408787) (lf 1026922976736215098) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 1130500274499485732) (lf 12148170899) (lf 12148170899)) (node (lf 7181492323) (lf 828755801064947750) (lf 7181492323) (lf 7181492323)) (lf 918833285130780683)) (node (node (lf 10537304204) (lf 1117018059967332424) (lf 10537304204) (lf 10537304204)) (node (lf 106115691389105) (lf 138001460822078) (lf 106115691389105) (lf 106115691389105)) (lf 62129856897103) (lf 125351439925259))) (node (node (node (lf 1409392645) (lf 94565114118188) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1130494775062216712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 972852292208869384) (lf 1679437) (lf 1679437)) (lf 17249018049)) (node (node (lf 1695889) (lf 8855419039062914973748) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 134702523662358) (lf 7449468967) (lf 7449468967)) (node (lf 1098995421161226388) (lf 792714902975676436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309873)) (node (node (lf 1252017190627065862) (lf 1116998268757803072) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1098979476296204436) (lf 137999849930790) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1099008066820260004) (lf 101166479114282) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116994970222805003)) (node (node (lf 12819095703) (lf 9150621000632472748108) (lf 12819095703) (lf 12819095703)) (node (lf 5570650179) (lf 134703731245130) (lf 5570650179) (lf 5570650179)) (lf 1974385) (lf 9150359765465805717532))) (node (node (node (lf 188423) (lf 1116987273641721900) (lf 188423) (lf 188423)) (node (lf 101166882259080) (lf 1130525561388253192) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (lf 3211529)) (node (node (lf 10805715085) (lf 9150666023434607001652) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 137999849668634) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769417) (lf 882787995034877974) (lf 66526963769417) (lf 66526963769417)) (lf 3318163)) (node (node (lf 12416360585) (lf 9150611986836148224064) (lf 12416360585) (lf 12416360585)) (node (lf 34088820293674) (lf 138000118644778) (lf 34088820293674) (lf 34088820293674)) (node (lf 135255434215590) (lf 111063023288394) (lf 135255434215590) (lf 135255434215590)) (lf 9060483144)) (node (node (lf 10805813393) (lf 9150611997831264501844) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311491) (lf 630578719320277000) (lf 125907840311491) (lf 125907840311491)) (lf 2023669) (lf 1026906483658915868))) (node (node (node (lf 352267) (lf 7527136372163099492404) (lf 352267) (lf 352267)) (node (lf 102266259734699) (lf 1103478675124649996) (lf 102266259734699) (lf 102266259734699)) (node (lf 131955221430416) (lf 6493974566855176880140) (lf 131955221430416) (lf 131955221430416)) (lf 3178773)) (node (node (lf 12013707411) (lf 102261695512634) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 1130500274231050272) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 747685506053357600) (lf 1826911) (lf 1826911)) (lf 1035913685262712860)) (node (node (lf 85231410240267290920763402) (lf 1080980466318344264) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516143) (lf 16443179078) (lf 516143) (lf 516143)) (node (lf 60480320979018) (lf 111057654333510) (lf 60480320979018) (lf 60480320979018)) (lf 119853210615819)) (node (node (lf 11476983971) (lf 1080983764853407834) (lf 11476983971) (lf 11476983971)) (node (lf 12027736542807803314182) (lf 720650709317664776) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2040053) (lf 1080949679992864796))))) (node (node (node (node (node (lf 155653) (lf 9150611967044938924060) (lf 155653) (lf 155653)) (node (lf 29140078338083) (lf 1080989262411497568) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 720650711867850760) (lf 40136939708425) (lf 40136939708425)) (lf 2040055)) (node (node (lf 80999653353768227677749252) (lf 8486367063997741006900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1130511268005314572) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 720652913172807692) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 1220629) (lf 954865382027067450) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 134700912394272) (lf 16174686353) (lf 16174686353)) (node (lf 14967070927) (lf 882806692772347936) (lf 14967070927) (lf 14967070927)) (lf 1116978477548142603)) (node (node (lf 18143888236565) (lf 119853881704520) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935583406) (lf 134705074077790) (lf 105565935583406) (lf 105565935583406)) (node (lf 16175177933) (lf 999917871512141912) (lf 16175177933) (lf 16175177933)) (lf 125353386082400))) (node (node (node (lf 1335431) (lf 9150422824656682041388) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 1117024657037197418) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855918090) (lf 101164197412872) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056429)) (node (node (lf 253969) (lf 8855355988668131672116) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 1130507970007253012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 81368558288916) (lf 46734814781461) (lf 46734814781461)) (lf 3260711)) (node (node (lf 12147990677) (lf 9150620990736868098106) (lf 12147990677) (lf 12147990677)) (node (lf 29140480991253) (lf 1130525563267301412) (lf 29140480991253) (lf 29140480991253)) (node (lf 15369789603) (lf 101166210400294) (lf 15369789603) (lf 15369789603)) (lf 1080962874132037643)) (node (node (lf 4228128799) (lf 136347495776328) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 1130525565414785092) (lf 106115288670369) (lf 106115288670369)) (lf 7449927759) (lf 1080990361923141643))) (node (node (node (lf 4630814725) (lf 954857685445673004) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 138001058430984) (lf 11879637129) (lf 11879637129)) (node (lf 5167939596) (lf 972852293282758664) (lf 5167939596) (lf 5167939596)) (lf 3195139)) (node (node (lf 1695903) (lf 1080962874132398132) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 134700241305622) (lf 16040468655) (lf 16040468655)) (node (lf 16577716375) (lf 909808493555925012) (lf 16577716375) (lf 16577716375)) (lf 3211591)) (node (node (lf 12416376981) (lf 8486457142587358347328) (lf 12416376981) (lf 12416376981)) (node (lf 4161159190) (lf 1103512761730449446) (lf 4161159190) (lf 4161159190)) (node (lf 61029942616135) (lf 972874282441424944) (lf 61029942616135) (lf 61029942616135)) (lf 954868679756480523)) (node (node (lf 53328528793629) (lf 981901274113589332) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161633475) (lf 138003608305758) (lf 14161633475) (lf 14161633475)) (lf 7584153648) (lf 9150395794262824747036))) (node (node (node (lf 1368199) (lf 8855473077860397006892) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 1130484879725854732) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 666609717644263436) (lf 7449862223) (lf 7449862223)) (lf 3178765)) (node (node (lf 11879587985) (lf 864793389479493690) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 138001863180314) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1794139) (lf 1071939182069088278) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 14564139169) (lf 1116998268758081600) (lf 14564139169) (lf 14564139169)) (node (lf 1126004372998078634) (lf 1130511270421233712) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731273498697) (lf 8781532989073698357310) (lf 57731273498697) (lf 57731273498697)) (lf 131950455947336)) (node (node (lf 1335331) (lf 1117009263874359380) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 6124985639985762959368) (lf 125908377182341) (lf 125908377182341)) (lf 2056439) (lf 9150503880653881835548)))) (node (node (node (node (lf 155659) (lf 1116978477548781596) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 131948912394336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 828753600028393480) (lf 57730333745221) (lf 57730333745221)) (lf 991336)) (node (node (lf 112710479126669) (lf 954862082686779444) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309580) (lf 1130525561656688652) (lf 26391299309580) (lf 26391299309580)) (node (lf 12470404363979179180050) (lf 101164465569804) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3162395)) (node (node (lf 46732801187861) (lf 981886979791339578) (lf 46732801187861) (lf 46732801187861)) (node (lf 434227) (lf 134700912672800) (lf 434227) (lf 434227)) (node (lf 6510329944) (lf 882793494874718240) (lf 6510329944) (lf 6510329944)) (lf 94564442800139)) (node (node (lf 17594132414476) (lf 126450683084872) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015844126878) (lf 134706147819630) (lf 105015844126878) (lf 105015844126878)) (lf 15906480301) (lf 7114326027))) (node (node (node (lf 1597603) (lf 864785693569187884) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1130484879457419272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 855758702970912776) (lf 120410282221763) (lf 120410282221763)) (lf 140754267570412)) (node (node (lf 385055) (lf 8412670159695316156468) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 1130534358286712852) (lf 3288719399) (lf 3288719399)) (node (lf 46734747664404) (lf 7969714097152671875092) (lf 46734747664404) (lf 46734747664404)) (lf 3195179)) (node (node (lf 14295670933) (lf 918839882200711232) (lf 14295670933) (lf 14295670933)) (node (lf 3557064724) (lf 1130496976098770982) (lf 3557064724) (lf 3557064724)) (node (lf 57731139018789) (lf 101166210678822) (lf 57731139018789) (lf 57731139018789)) (lf 864793387331960843)) (node (node (lf 6375596059) (lf 9150566957436944203852) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119008) (lf 138002265882694) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 132507192058031) (lf 136347495776263))) (node (node (node (lf 11074117765) (lf 981879283209945132) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 1130511267736879112) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871693) (lf 5903624713299868942348) (lf 130305886871693) (lf 130305886871693)) (lf 3260675)) (node (node (lf 1140957193) (lf 8855464075059188760628) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1130525562327777302) (lf 12819226791) (lf 12819226791)) (node (lf 135254427451542) (lf 1071938082557460500) (lf 135254427451542) (lf 135254427451542)) (lf 3342663)) (node (node (lf 14563942551) (lf 981890278326222912) (lf 14563942551) (lf 14563942551)) (node (lf 1515701) (lf 138001058709546) (lf 1515701) (lf 1515701)) (node (lf 56631493189671) (lf 1071961177267748926) (lf 56631493189671) (lf 56631493189671)) (lf 1080969471201902599)) (node (node (lf 53330676293649) (lf 1035944469373648980) (lf 53330676293649) (lf 53330676293649)) (node (lf 42336097181763) (lf 5460866824533992112136) (lf 42336097181763) (lf 42336097181763)) (lf 16175177905) (lf 9150422815860589019164))) (node (node (node (lf 9740205138888510980100) (lf 9150666019036560490540) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 1103469879031496716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 765688905285713932) (lf 14966972619) (lf 14966972619)) (lf 3293453)) (node (node (lf 1543675923) (lf 8855301948771138011194) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 138003205521434) (lf 106114751783085) (lf 106114751783085)) (node (lf 51683154083866) (lf 87967909806106) (lf 51683154083866) (lf 51683154083866)) (lf 837755296490422283)) (node (node (lf 972878684649324680) (lf 1035940071326974024) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 1130522265537675312) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 8781650082664010203198) (lf 66528037642341) (lf 66528037642341)) (lf 1080976068271767563)) (node (node (lf 3422871587) (lf 1117012562409160794) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276495052932) (lf 666607518621007880) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056419) (lf 8412697168098940895260)))) (node (node (node (node (lf 548883) (lf 8043591158634331406380) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 8855473108646722584676) (lf 99517413499043) (lf 99517413499043)) (node (lf 468414498119122952) (lf 7969741112153366380552) (lf 468414498119122952) (lf 468414498119122952)) (lf 1153058410315284696)) (node (node (lf 112711552835717) (lf 1035926877187407924) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 1130485979774369812) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 882782497476739084) (lf 14295916691) (lf 14295916691)) (lf 3178785)) (node (node (lf 10182981059645083369476) (lf 9150566947541339553850) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 483379) (lf 1103475378200330276) (lf 483379) (lf 483379)) (node (lf 1859683) (lf 828753601907441700) (lf 1859683) (lf 1859683)) (lf 864790093561856052)) (node (node (lf 87971467526284) (lf 1035953265466703944) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362584112) (lf 1130514569895690302) (lf 4362584112) (lf 4362584112)) (lf 62129856929871) (lf 136347495694347))) (node (node (node (lf 1409359877) (lf 94564443029548) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 1103469878763061256) (lf 11745419427) (lf 11745419427)) (node (lf 119860593524939) (lf 882780300735184904) (lf 119860593524939) (lf 119860593524939)) (lf 770110)) (node (node (lf 1187975) (lf 981883681256456244) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1130494776001740822) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070630109380) (lf 747678906701889556) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3211569)) (node (node (lf 117110136283269) (lf 1035933474257174592) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319124) (lf 1130507971215212582) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 57181383196708) (lf 972868784883286054) (lf 57181383196708) (lf 57181383196708)) (lf 102261695397899)) (node (node (lf 10805829783) (lf 9150611993433217990732) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 134706147213382) (lf 4765294659) (lf 4765294659)) (lf 131957436039342) (lf 774704902646890524))) (node (node (node (lf 13221798021) (lf 1035922479141093420) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 1130514566271811592) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886822541) (lf 6493920523659648335884) (lf 130305886822541) (lf 130305886822541)) (lf 3326211)) (node (node (lf 3288473609) (lf 9150620987438333214772) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 134700912082970) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 747680006213517334) (lf 53332287332425) (lf 53332287332425)) (lf 3178841)) (node (node (lf 10805747849) (lf 105560230592576) (lf 10805747849) (lf 10805747849)) (node (lf 1531963) (lf 1130514568553513002) (lf 1531963) (lf 1531963)) (node (lf 135255904018658) (lf 118759604551750) (lf 135255904018658) (lf 135255904018658)) (lf 116553870278663)) (node (node (lf 10805829789) (lf 8486529211176512684116) (lf 10805829789) (lf 10805829789)) (node (lf 55531042086981) (lf 6124949611188743929864) (lf 55531042086981) (lf 55531042086981)) (lf 811059) (lf 9150449837458353291292))) (node (node (node (lf 1187977) (lf 837768493851426868) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 1130494775330652172) (lf 102816082649251) (lf 102816082649251)) (node (lf 16174915729) (lf 909804095509053452) (lf 16174915729) (lf 16174915729)) (lf 3260687)) (node (node (lf 3422773267) (lf 102261024423994) (lf 3422773267) (lf 3422773267)) (node (lf 132504104607919) (lf 1130493677161185312) (lf 132504104607919) (lf 132504104607919)) (node (lf 137453853434058) (lf 738678306798600224) (lf 137453853434058) (lf 137453853434058)) (lf 85768349646859)) (node (node (lf 50031738724379) (lf 1026937269984591944) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592303) (lf 1130534360165761072) (lf 4362592303) (lf 4362592303)) (node (lf 61030076801099) (lf 107759119417412) (lf 61030076801099) (lf 61030076801099)) (lf 1035944469373550603)) (node (node (lf 11476967587) (lf 1035947768177016922) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 675614715594063880) (lf 56630151028807) (lf 56630151028807)) (lf 1859763) (lf 9150566931048665137180)))) (node (node (node (node (lf 1204357) (lf 837764093523214380) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 9150666049822886068324) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 792708308187611144) (lf 58829979623499) (lf 58829979623499)) (lf 1153058410180837560)) (node (node (lf 918828891648401540) (lf 7822338320538517733428) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 1130496974890811412) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1071933684510670860) (lf 14698569923) (lf 14698569923)) (lf 3195173)) (node (node (lf 99516339626131) (lf 8855464078357723643962) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 138001058660388) (lf 12550824099) (lf 12550824099)) (node (lf 7181459523) (lf 828759099599880230) (lf 7181459523) (lf 7181459523)) (lf 981883680853491723)) (node (node (lf 87971467526284) (lf 126450951569480) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691389089) (lf 1130534361105285182) (lf 106115691389089) (lf 106115691389089)) (lf 7584211023) (lf 1080989262411497483))) (node (node (node (lf 2483134469) (lf 1080958476085690412) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 1130496974085505032) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 999873890375745544) (lf 42336231399437) (lf 42336231399437)) (lf 17248952513)) (node (node (lf 1302663) (lf 9150566944242804670516) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 138001058545686) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070629994644) (lf 792714905257377812) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3350935)) (node (node (lf 1237139) (lf 9150503900445091135552) (lf 1237139) (lf 1237139)) (node (lf 4228276263) (lf 1130514568285077542) (lf 4228276263) (lf 4228276263)) (node (lf 1099004218327990436) (lf 7231979454286396899370) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 105557948628999)) (node (node (lf 14966579351) (lf 1117004865827848268) (lf 14966579351) (lf 14966579351)) (node (lf 6644392003) (lf 138002266128458) (lf 6644392003) (lf 6644392003)) (lf 62129856913457) (lf 810733699665920028))) (node (node (node (lf 319495) (lf 1026915280154820652) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 134699302060040) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 666609715362562060) (lf 6375989323) (lf 6375989323)) (lf 3227913)) (node (node (lf 11879456909) (lf 864793387868880954) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 138000118136858) (lf 62125695672337) (lf 62125695672337)) (node (lf 1549291054346960968) (lf 882787997316579350) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3285391)) (node (node (lf 14563844233) (lf 1035933474525855808) (lf 14563844233) (lf 14563844233)) (node (lf 34088820293658) (lf 1130534359763107882) (lf 34088820293658) (lf 34088820293658)) (node (lf 135255904018598) (lf 118759604682840) (lf 135255904018598) (lf 135255904018598)) (lf 125353386082376)) (node (node (lf 12953329821) (lf 1035944469642133588) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182403) (lf 7453115184498247565320) (lf 125908377182403) (lf 125908377182403)) (lf 2056437) (lf 1035913683047874588))) (node (node (node (lf 614411) (lf 7822284277342989189172) (lf 614411) (lf 614411)) (node (lf 102266125508770) (lf 1130500272888872972) (lf 102266125508770) (lf 102266125508770)) (node (lf 131955221430416) (lf 828750301761896460) (lf 131955221430416) (lf 131955221430416)) (lf 3195157)) (node (node (lf 14161191059) (lf 1080966172667084858) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 134702523744288) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338139) (lf 828759099197227040) (lf 6510338139) (lf 6510338139)) (lf 1035913683047514123)) (node (node (lf 85232590831888008332066826) (lf 1117009263874179144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516127) (lf 16845832262) (lf 516127) (lf 516127)) (node (lf 60480320978986) (lf 999917870841004102) (lf 60480320978986) (lf 60480320978986)) (lf 1035947770123173978)) (node (node (lf 12013887651) (lf 1117012562409242714) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 74771488522248) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2007269) (lf 1116978477548699676))))) (node (node (node (node (node (lf 286725) (lf 1035913683316555804) (lf 286725) (lf 286725)) (node (lf 55528357404707) (lf 1117018059967332448) (lf 55528357404707) (lf 55528357404707)) (node (lf 57730333745223) (lf 720650714149552136) (lf 57730333745223) (lf 57730333745223)) (lf 2023655)) (node (node (lf 81000833945388945089052676) (lf 864790091615698996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 134699570216972) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 828753600296828940) (lf 5704933443) (lf 5704933443)) (lf 3277079)) (node (node (lf 29139004465171) (lf 8412670162993851039802) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 137999447277600) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967070879) (lf 101165807747104) (lf 14967070879) (lf 14967070879)) (lf 837764092583575563)) (node (node (lf 18143888236557) (lf 1080983764853276744) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935583390) (lf 138003608961118) (lf 105565935583390) (lf 105565935583390)) (node (lf 16175177901) (lf 1071975465952804952) (lf 16175177901) (lf 16175177901)) (lf 125351037239307))) (node (node (node (lf 1597575) (lf 864785691287486508) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 1103458883646619656) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 1071957875511640072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105589)) (node (node (lf 385041) (lf 9150503893848021368884) (lf 385041) (lf 385041)) (node (lf 1062946280693858444) (lf 1103489670777962516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 828750302298767380) (lf 48933972254741) (lf 48933972254741)) (lf 3309863)) (node (node (lf 14295474325) (lf 1080966172667363386) (lf 14295474325) (lf 14295474325)) (node (lf 3557179428) (lf 134701181108260) (lf 3557179428) (lf 3557179428)) (node (lf 15504007363) (lf 909828290939273254) (lf 15504007363) (lf 15504007363)) (lf 1116991671687872519)) (node (node (lf 6375612447) (lf 1117024657037197384) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695649) (lf 134703328591940) (lf 141300197695649) (lf 141300197695649)) (lf 7449927727) (lf 1117019160485757030))) (node (node (node (lf 9463472261) (lf 954857686116761644) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 1103486371437723656) (lf 12416508041) (lf 12416508041)) (node (lf 13758980293) (lf 1071931485487693832) (lf 13758980293) (lf 13758980293)) (lf 3219847)) (node (node (lf 1695919) (lf 1116991671688233012) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 137998776188950) (lf 11745452199) (lf 11745452199)) (node (lf 135254830153938) (lf 81370840350740) (lf 135254830153938) (lf 135254830153938)) (lf 3227975)) (node (node (lf 14563860629) (lf 954868681233039424) (lf 14563860629) (lf 14563860629)) (node (lf 3355754518) (lf 1130534359494672422) (lf 3355754518) (lf 3355754518)) (node (lf 61029942616103) (lf 96764003139632) (lf 61029942616103) (lf 61029942616103)) (lf 981890277923356683)) (node (node (lf 53330676293663) (lf 8855419056655101018196) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235375299) (lf 1130534363252768862) (lf 15235375299) (lf 15235375299)) (lf 16175194349) (lf 837755297430192156))) (node (node (node (lf 1122313) (lf 9150620983040286703660) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 1130485979237498892) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 8781316788803793485836) (lf 1695947) (lf 1695947)) (lf 3195149)) (node (node (lf 1319057) (lf 8412580091001303466042) (lf 1319057) (lf 1319057)) (node (lf 11216124835161333678096) (lf 16844898330) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909840411) (lf 882793492458504218) (lf 52232909840411) (lf 52232909840411)) (lf 126452897726475)) (node (node (lf 14564139145) (lf 9150666030031676768320) (lf 14564139145) (lf 14564139145)) (node (lf 137451705688242) (lf 134701986136112) (lf 137451705688242) (lf 137451705688242)) (node (lf 66528037642343) (lf 972881979022819390) (lf 66528037642343) (lf 66528037642343)) (lf 136348502523976)) (node (node (lf 2617548835) (lf 9150666041026793046100) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839618) (lf 7231790284410349322248) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2023651) (lf 8412670146501176623132)))) (node (node (node (node (lf 286731) (lf 9150666010240467468316) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 136347495776352) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 7010510420318724866056) (lf 48933166948361) (lf 48933166948361)) (lf 991320)) (node (node (lf 112711552868493) (lf 981883680853655604) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741830492172) (lf 134699570495500) (lf 24741830492172) (lf 24741830492172)) (node (lf 1745107) (lf 101164465848332) (lf 1745107) (lf 1745107)) (lf 3195163)) (node (node (lf 46732801122309) (lf 8412697184591615311930) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 137999447556128) (lf 3959857203) (lf 3959857203)) (node (lf 53332622901280) (lf 87967910117408) (lf 53332622901280) (lf 53332622901280)) (lf 94565113888779)) (node (node (lf 15944663597068) (lf 7114326088) (lf 15944663597068) (lf 15944663597068)) (node (lf 1581121) (lf 138004682702958) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 131948912312331))) (node (node (node (lf 873787397950718084) (lf 9150449846254446313516) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 1103464381204840456) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 882780298453483528) (lf 120410416439491) (lf 120410416439491)) (lf 7449862207)) (node (node (lf 647199) (lf 954862084163272756) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 137998775828502) (lf 4228259887) (lf 4228259887)) (node (lf 48384216432660) (lf 8191075026037589147668) (lf 48384216432660) (lf 48384216432660)) (lf 3244331)) (node (node (lf 99516339626117) (lf 954868679756546112) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 1130500274633703462) (lf 99517816152213) (lf 99517816152213)) (node (lf 57181383442500) (lf 1071957877524906022) (lf 57181383442500) (lf 57181383442500)) (lf 981886979388424203)) (node (node (lf 4228112407) (lf 1080976068271931468) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231053472) (lf 138003608223814) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 131957436235982) (lf 136347495776267))) (node (node (node (lf 13221601413) (lf 8486484153190006341676) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 134699301781512) (lf 12416589961) (lf 12416589961)) (node (lf 15906480325) (lf 6051198665889813790732) (lf 15906480325) (lf 15906480325)) (lf 3285391)) (node (node (lf 2214731789) (lf 9150611980239078457396) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 134700241584150) (lf 16040452263) (lf 16040452263)) (node (lf 135254830153878) (lf 720658408449245206) (lf 135254830153878) (lf 135254830153878)) (lf 3195211)) (node (node (lf 12416376969) (lf 981890278997311552) (lf 12416376969) (lf 12416376969)) (node (lf 1581241) (lf 1130507971483648042) (lf 1581241) (lf 1581241)) (node (lf 61029808136231) (lf 107764488126532) (lf 61029808136231) (lf 61029808136231)) (lf 1080969471201902603)) (node (node (lf 10625612834976808796176) (lf 116555346870356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 5534653800828964536328) (lf 46734412161093) (lf 46734412161093)) (lf 17248952497) (lf 864776895194464284))) (node (node (node (lf 1188989884648439812) (lf 7084387492795500675124) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90068884532267569981440010) (lf 1130491476795719692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 855760899175301132) (lf 16040714443) (lf 16040714443)) (lf 3162383)) (node (node (lf 1812111379) (lf 9150449853951027707962) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 138003608223770) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154018330) (lf 101166210138138) (lf 51683154018330) (lf 51683154018330)) (lf 864776894657298443)) (node (node (lf 972878685320429704) (lf 1117004865827602504) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4362592315) (lf 1130525564072607792) (lf 4362592315) (lf 4362592315)) (node (lf 62129454227529) (lf 1071961172301643838) (lf 62129454227529) (lf 62129454227529)) (lf 1117004865827602443)) (node (node (lf 3422904355) (lf 1026940568922259546) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172895966150788) (lf 5903633718300100444168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056403) (lf 8486484144393913319452)))) (node (node (node (node (lf 548899) (lf 810742497369554988) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 9150621013826612281444) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 747672311913824264) (lf 1663051) (lf 1663051)) (lf 1153058410315284664)) (node (node (lf 112711552966797) (lf 98963160629300) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 137998641610772) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794259) (lf 909804095509413900) (lf 1794259) (lf 1794259)) (lf 3244321)) (node (node (lf 10537312403) (lf 1026922976333529146) (lf 10537312403) (lf 10537312403)) (node (lf 12550840499) (lf 1130496975964553252) (lf 12550840499) (lf 12550840499)) (node (lf 6913040483) (lf 101166076461092) (lf 6913040483) (lf 6913040483)) (lf 864790088797028363)) (node (node (lf 10738704532) (lf 125351439925320) (lf 10738704532) (lf 10738704532)) (node (lf 4362584096) (lf 1130525565012131902) (lf 4362584096) (lf 4362584096)) (lf 62129856929839) (lf 1035953267681312868))) (node (node (node (lf 2483101701) (lf 1026915279751938092) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 1130491476527284232) (lf 15503515811) (lf 15503515811)) (node (lf 119860459299010) (lf 8781532959386884407304) (lf 119860459299010) (lf 119860459299010)) (lf 7382745150)) (node (node (lf 1302673) (lf 8412697181293080428596) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1130496975025029142) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109332) (lf 747678908983590932) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244337)) (node (node (lf 7822230220957683957892) (lf 105560230395968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 1130511269750145062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 125909316706469) (lf 91266445000742) (lf 125909316706469) (lf 125909316706469)) (lf 1080966172666970123)) (node (node (lf 12819112095) (lf 1035940071595622476) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 138004682096710) (lf 5033730115) (lf 5033730115)) (lf 1080995317645164718) (lf 8486276978811053899804))) (node (node (node (lf 1105927) (lf 94565114314796) (lf 1105927) (lf 1105927)) (node (lf 101166211170440) (lf 1103500665089097736) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062962225558880396) (lf 828743704692031500) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3350935)) (node (node (lf 3288604689) (lf 1080962874132480052) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 137999446966298) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769429) (lf 747680008495218710) (lf 66526963769429) (lf 66526963769429)) (lf 3277145)) (node (node (lf 12416458901) (lf 1116998268757999680) (lf 12416458901) (lf 12416458901)) (node (lf 34638576050203) (lf 1130522265135022122) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846502) (lf 12348883014) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 116557292929096)) (node (node (lf 106113677910173) (lf 1026937270387376212) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 6493884492663606050824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 679987) (lf 954848888547246108))) (node (node (node (lf 106507) (lf 9150422829054728552500) (lf 106507) (lf 106507)) (node (lf 837765199746654370) (lf 1103475376589717516) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16107815116) (lf 999876089398640652) (lf 16107815116) (lf 16107815116)) (lf 3293455)) (node (node (lf 5570256915) (lf 1026922976333332538) (lf 5570256915) (lf 5570256915)) (node (lf 12953460909) (lf 1130494776672829472) (lf 12953460909) (lf 12953460909)) (node (lf 137453652033738) (lf 828753601639006240) (lf 137453652033738) (lf 137453652033738)) (lf 1026906486007955484)) (node (node (lf 50031738740763) (lf 1035944469373550664) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 138001461477438) (lf 4228341807) (lf 4228341807)) (node (lf 61030076604459) (lf 1071964470836248644) (lf 61030076604459) (lf 61030076604459)) (lf 1117009264881107028)) (node (node (lf 12013838499) (lf 8855473103149164445786) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 7969669054559328321544) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1728691) (lf 1026906483659112476)))) (node (node (node (node (lf 1335429) (lf 8043618180232095678508) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 1080990361923174502) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 882806691161735176) (lf 58829979639883) (lf 58829979639883)) (lf 2056411)) (node (node (lf 918828892453732493) (lf 8043699249423435006004) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 1130500273425743892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 675621312663830548) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 117108525670547) (lf 9150611983537613340730) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 1130507971080994852) (lf 12550824083) (lf 12550824083)) (node (lf 7181459491) (lf 8781442903887011250214) (lf 7181459491) (lf 7181459491)) (lf 98965106982964)) (node (node (lf 1302559) (lf 1080990361923141704) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 134703328313412) (lf 141300197744825) (lf 141300197744825)) (lf 7449960551) (lf 1117018060974129252))) (node (node (node (lf 4630618117) (lf 1116987273641525292) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 1103478674856214536) (lf 12416508069) (lf 12416508069)) (node (lf 5167988804) (lf 7969903241739952013320) (lf 5167988804) (lf 5167988804)) (lf 141303889133760)) (node (node (lf 1433735) (lf 1026919677798645812) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 1130507970141470742) (lf 11879702699) (lf 11879702699)) (node (lf 14967054547) (lf 882786895523250196) (lf 14967054547) (lf 14967054547)) (lf 3195205)) (node (node (lf 1302679) (lf 8043735284817523802176) (lf 1302679) (lf 1302679)) (node (lf 4228276247) (lf 1130525563401519142) (lf 4228276247) (lf 4228276247)) (node (lf 9003074083391570215076) (lf 7453340383171314171946) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 105562176553024)) (node (node (lf 14966841503) (lf 9150666036628746534988) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1130534361910591562) (lf 13624713411) (lf 13624713411)) (lf 7584202856) (lf 8043591149838238384156))) (node (node (node (lf 581639) (lf 8855464070661142249516) (lf 581639) (lf 581639)) (node (lf 25841543503907) (lf 137997836943368) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (lf 3260681)) (node (node (lf 1187981) (lf 7527136375461634375738) (lf 1187981) (lf 1187981)) (node (lf 62126769446929) (lf 138000520839194) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711885013) (lf 972859988790263830) (lf 16711885013) (lf 16711885013)) (lf 3309935)) (node (node (lf 14564139157) (lf 8855473088855513284672) (lf 14564139157) (lf 14564139157)) (node (lf 34088820228122) (lf 134702523875376) (lf 34088820228122) (lf 34088820228122)) (node (lf 1108016365720846502) (lf 130854232637544) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 126452897726536)) (node (node (lf 106113677893777) (lf 8855473099850629562452) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 630578721601978376) (lf 125908377247941) (lf 125908377247941)) (lf 2007267) (lf 85769021095964))) (node (node (node (lf 1155085) (lf 8043645206227906461748) (lf 1155085) (lf 1155085)) (node (lf 102266259726498) (lf 134702523580428) (lf 102266259726498) (lf 102266259726498)) (node (lf 16107815056) (lf 7231844329804901122060) (lf 16107815056) (lf 16107815056)) (lf 3227925)) (node (node (lf 12013723795) (lf 1116994970222919738) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 138001058627616) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510338127) (lf 792721500045443104) (lf 6510338127) (lf 6510338127)) (lf 85769020735499)) (node (node (lf 85232590957989897477251082) (lf 119853210615880) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 134703731900490) (lf 106115691405487) (lf 106115691405487)) (node (lf 60480320782378) (lf 118754235842630) (lf 60480320782378) (lf 60480320782378)) (lf 1035947767908483083)) (node (node (lf 15235113123) (lf 9150666044325327929434) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 6493974564656153624584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007253) (lf 8486529180390187106332))))) (node (node (node (node (node (lf 548869) (lf 8855473069064303984668) (lf 548869) (lf 548869)) (node (lf 29140078338053) (lf 1080990361923141728) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964745) (lf 7231862342004387381256) (lf 48933166964745) (lf 48933166964745)) (lf 2039929)) (node (node (lf 81000834017446539126980612) (lf 9150449850652492824628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 137998105100300) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 747674508655378444) (lf 5704933395) (lf 5704933395)) (lf 3293463)) (node (node (lf 46732801122323) (lf 954865382698156090) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 1130514567882424352) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610177917086) (lf 101165808025632) (lf 122610177917086) (lf 122610177917086)) (lf 94567060275244)) (node (node (lf 15944730714125) (lf 1117012562409111624) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 16443179112) (lf 864796144299262110) (lf 864796144299262110)) (lf 15906676941) (lf 126452897726560))) (node (node (node (lf 1335443) (lf 7822284272944942678060) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 1130480481410842632) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 7231979435594699227144) (lf 113813212455107) (lf 113813212455107)) (lf 2105581)) (node (node (lf 647185) (lf 8043735278220454035508) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 134700107087892) (lf 1433647) (lf 1433647)) (node (lf 48384216547396) (lf 7231844334202947633172) (lf 48384216547396) (lf 48384216547396)) (lf 3326247)) (node (node (lf 12147925125) (lf 1116994970223198266) (lf 12147925125) (lf 12147925125)) (node (lf 3557179412) (lf 137999715991588) (lf 3557179412) (lf 3557179412)) (node (lf 15504007331) (lf 972878685722574886) (lf 15504007331) (lf 15504007331)) (lf 1116991672695062580)) (node (node (lf 2080595991) (lf 954875277631717452) (lf 2080595991) (lf 2080595991)) (node (lf 869299194036617376) (lf 138001863475268) (lf 869299194036617376) (lf 869299194036617376)) (lf 110620845065368920025317422) (lf 1117019159478976523))) (node (node (node (lf 13221568645) (lf 8855392013067104190508) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 1130507969201946632) (lf 12416589989) (lf 12416589989)) (node (lf 13758980237) (lf 5534689831825006821388) (lf 13758980237) (lf 13758980237)) (lf 3227907)) (node (node (lf 927837191354318982) (lf 8486529193584326639668) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 1130514567211335702) (lf 12819226795) (lf 12819226795)) (node (lf 122060287918230) (lf 909808495569223700) (lf 122060287918230) (lf 122060287918230)) (lf 3260743)) (node (node (lf 10805764233) (lf 8855392024062220468288) (lf 10805764233) (lf 10805764233)) (node (lf 12953526453) (lf 1103478677137915946) (lf 12953526453) (lf 12953526453)) (node (lf 57731273252903) (lf 104465953243198) (lf 57731273252903) (lf 57731273252903)) (lf 105559559241739)) (node (node (lf 53328528777233) (lf 9150566961834990714964) (lf 53328528777233) (lf 53328528777233)) (node (lf 1017928978064244931) (lf 134706147213416) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 17248952559) (lf 8043618171436002656284))) (node (node (node (lf 1188959098322862084) (lf 1080958476085968940) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 134699569856524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827023) (lf 675616914617319436) (lf 1827023) (lf 1827023)) (lf 3244301)) (node (node (lf 1450129) (lf 8486367067296275890234) (lf 1450129) (lf 1450129)) (node (lf 11216124835161333661712) (lf 134703730999322) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 50033349713947) (lf 87965628104730) (lf 50033349713947) (lf 50033349713947)) (lf 774704900767711243)) (node (node (lf 972865490509791368) (lf 954875276826345544) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 137451705688234) (lf 138000521019440) (lf 137451705688234) (lf 137451705688234)) (node (lf 62129454243913) (lf 999903577189695550) (lf 62129454243913) (lf 62129454243913)) (lf 1026932871938015243)) (node (node (lf 2885984291) (lf 1026940568519573594) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 666607516339306504) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023635) (lf 954848890023739420)))) (node (node (node (node (lf 548875) (lf 810742495758942252) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 1117024657037197408) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 7231871349203642138632) (lf 57729259970569) (lf 57729259970569)) (lf 8121024600)) (node (node (lf 95118293049477) (lf 98962489540660) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 137998105378828) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 7231979437793722482700) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 10182836931262867980292) (lf 8486484160886587736122) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 1130534359092019232) (lf 3557187619) (lf 3557187619)) (node (lf 6510329888) (lf 8781650066171335786528) (lf 6510329888) (lf 6510329888)) (lf 1116987274648551468)) (node (node (lf 17594132365324) (lf 131948912312392) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356162593) (lf 1130511271360757822) (lf 35738356162593) (lf 35738356162593)) (lf 62129856929895) (lf 136347495694343))) (node (node (node (lf 1089541) (lf 954857684640268332) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 1130485978969063432) (lf 6912598055) (lf 6912598055)) (node (lf 981897982156300482) (lf 7453367386077380771848) (lf 981897982156300482) (lf 981897982156300482)) (lf 901214)) (node (node (lf 647215) (lf 8855392017465150701620) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1130491477466808342) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 720657311219318804) (lf 117112149942421) (lf 117112149942421)) (lf 3309867)) (node (node (lf 117108525670533) (lf 105559559307328) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 134702523793446) (lf 101716973625493) (lf 101716973625493)) (node (lf 57181383442468) (lf 8191210143922015158310) (lf 57181383442468) (lf 57181383442468)) (lf 1026922976333217803)) (node (node (lf 6375596055) (lf 1117004865827766348) (lf 6375596055) (lf 6375596055)) (node (lf 1153027619828400288) (lf 16442523718) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 131957436235950) (lf 1117024658043895920))) (node (node (node (lf 11074183301) (lf 981879283881033772) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 137997836664840) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758931085) (lf 6124985642184786214924) (lf 13758931085) (lf 13758931085)) (lf 3293443)) (node (node (lf 3288473613) (lf 1035926877456089140) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 137998776467478) (lf 16040583343) (lf 16040583343)) (node (lf 135254830104726) (lf 720658410730946582) (lf 135254830104726) (lf 135254830104726)) (lf 3260747)) (node (node (lf 14563860617) (lf 9150566950839874437184) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 1130511270018580522) (lf 16711688377) (lf 16711688377)) (node (lf 131407143526567) (lf 972885284000301124) (lf 131407143526567) (lf 131407143526567)) (lf 1116998269764829248)) (node (node (lf 10625756950164884652048) (lf 1080980466318442580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 630578716367486984) (lf 55530505183301) (lf 55530505183301)) (lf 1153054011731837104) (lf 8043645193033766928412))) (node (node (node (lf 1188989885118226438) (lf 837768491569725492) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 102816082665643) (lf 1103472078054785036) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 882782497342177292) (lf 16040845519) (lf 16040845519)) (lf 3211535)) (node (node (lf 5570207763) (lf 954865381221662778) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 16845176858) (lf 12953460911) (lf 12953460911)) (node (lf 50033282596890) (lf 12348604442) (lf 50033282596890) (lf 50033282596890)) (lf 918820090991050763)) (node (node (lf 32437539397651) (lf 981901273039798344) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592315) (lf 134701986414640) (lf 4362592315) (lf 4362592315)) (node (lf 66527500738633) (lf 909834881834991684) (lf 66527500738633) (lf 66527500738633)) (lf 116557293027412)) (node (node (lf 6644129827) (lf 8855464095949909688410) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276964839556) (lf 6124994647185017716744) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056371) (lf 981870487788011548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150395803058917769260) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 1080989262411546724) (lf 12148121765) (lf 12148121765)) (node (lf 50032947060803) (lf 765686708141637640) (lf 50032947060803) (lf 50032947060803)) (lf 9445854497302812229816)) (node (node (lf 774704907479523460) (lf 1080962874132201524) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390243469) (lf 1130493676355878932) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 972854491232124940) (lf 1728707) (lf 1728707)) (lf 3277089)) (node (node (lf 12147925139) (lf 1116994970223116346) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 1103478676735262756) (lf 12148170915) (lf 12148170915)) (node (lf 7181475939) (lf 7231979450987862016036) (lf 7181475939) (lf 7181475939)) (lf 98965106786356)) (node (node (lf 10738704524) (lf 1080989262411497544) (lf 10738704524) (lf 10738704524)) (node (lf 4362469408) (lf 134702925938750) (lf 4362469408) (lf 4362469408)) (lf 7584211047) (lf 1035953265466703883))) (node (node (node (lf 4630585349) (lf 1035922479140896812) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 1130493675550572552) (lf 15503581351) (lf 15503581351)) (node (lf 119860593516738) (lf 909801896486158344) (lf 119860593516738) (lf 119860593516738)) (lf 17249018097)) (node (node (lf 1433745) (lf 981883681927544884) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1130500273559961622) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 765693307493105684) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260721)) (node (node (lf 1237015) (lf 1080969471201968192) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 134701315047462) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1099008066820260036) (lf 972868785957175334) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1116994970222804999)) (node (node (lf 14966595743) (lf 8855473095452583051340) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1130525565817438282) (lf 5033746499) (lf 5033746499)) (lf 131407076245678) (lf 8855211860285916020764))) (node (node (node (lf 73735) (lf 1080958476085887020) (lf 73735) (lf 73735)) (node (lf 101166882275464) (lf 1130522262853320712) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695823) (lf 7010429357724455305228) (lf 1695823) (lf 1695823)) (lf 3178761)) (node (node (lf 9731940489) (lf 1116991671688314932) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 137999715434522) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426865737) (lf 101165136936982) (lf 66526426865737) (lf 66526426865737)) (lf 3211615)) (node (node (lf 14563942549) (lf 1026926275271098432) (lf 14563942549) (lf 14563942549)) (node (lf 32439015923739) (lf 1130525563669954602) (lf 32439015923739) (lf 32439015923739)) (node (lf 130857387704486) (lf 130854232637510) (lf 130857387704486) (lf 130857387704486)) (lf 116553870278667)) (node (node (lf 12953329823) (lf 8855464092651374805076) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289283) (lf 7231754255613330292744) (lf 117111747289283) (lf 117111747289283)) (lf 6577340466) (lf 85768350007324))) (node (node (node (lf 221195) (lf 864790089333997620) (lf 221195) (lf 221195)) (node (lf 95669055742114) (lf 1130496974353940492) (lf 95669055742114) (lf 95669055742114)) (node (lf 13826097296) (lf 1071933684510310412) (lf 13826097296) (lf 13826097296)) (lf 3326223)) (node (node (lf 10134659219) (lf 1035930175722291258) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 1130496975696117792) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868874) (lf 747685503771656224) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1026906483658555403)) (node (node (lf 50031738707987) (lf 116555346772040) (lf 50031738707987) (lf 50031738707987)) (node (lf 516155) (lf 134703329247300) (lf 516155) (lf 516155)) (node (lf 58830516477995) (lf 972885278631592004) (lf 58830516477995) (lf 58830516477995)) (lf 1117009263874179083)) (node (node (lf 15235063971) (lf 9150621008329054142554) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 675614717875765256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9224480056518695862450) (lf 85769021292572)))) (node (node (node (node (lf 1597573) (lf 8486340038001930223660) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 1117019159479009382) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 101164197134344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056379)) (node (node (lf 918828892453707908) (lf 918833286473154612) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907620) (lf 134702523645972) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 675621314945531924) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 117110136283283) (lf 1035930175990972474) (lf 117110136283283) (lf 117110136283283)) (node (lf 837768498751226002) (lf 134701180829732) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15504023779) (lf 855785095410728998) (lf 15504023779) (lf 15504023779)) (lf 1026919677798285323)) (node (node (lf 2214846491) (lf 1117019159478976584) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 138001863196740) (lf 106115691323553) (lf 106115691323553)) (lf 7449960527) (lf 1117018059967332363))) (node (node (node (lf 2483200005) (lf 9150503889449974857772) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 1130500272620437512) (lf 11208532105) (lf 11208532105)) (node (lf 5167988748) (lf 909801898499457032) (lf 5167988748) (lf 5167988748)) (lf 3162371)) (node (node (lf 1695879) (lf 1035926877187604532) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 1103489670912180246) (lf 11879702695) (lf 11879702695)) (node (lf 16577716441) (lf 8191237155624174780436) (lf 16577716441) (lf 16577716441)) (lf 3227973)) (node (node (lf 10805764245) (lf 954868680561950784) (lf 10805764245) (lf 10805764245)) (node (lf 4228177943) (lf 134701315325990) (lf 4228177943) (lf 4228177943)) (node (lf 1099008066820014244) (lf 8781505956480817807402) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 918839882200645643)) (node (node (lf 999903581619609750) (lf 981901273442500692) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14161584323) (lf 134704670769240) (lf 14161584323) (lf 14161584323)) (lf 62129789796400) (lf 8412526031313100505116))) (node (node (node (lf 1122439) (lf 9150611975841031946284) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 1130534357481406472) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 7969660049559096819724) (lf 6375989319) (lf 6375989319)) (lf 3293449)) (node (node (lf 11879456905) (lf 7822284280641524072506) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 16845832218) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777877) (lf 82470351978518) (lf 1777877) (lf 1777877)) (lf 3252619)) (node (node (lf 12416458889) (lf 9150620994035402981440) (lf 12416458889) (lf 12416458889)) (node (lf 32438948806682) (lf 138001058758704) (lf 32438948806682) (lf 32438948806682)) (node (lf 62129454243941) (lf 7969876249829001691198) (lf 62129454243941) (lf 62129454243941)) (lf 126450682888203)) (node (node (lf 12953329809) (lf 9150621005030519259220) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289221) (lf 666607513386516488) (lf 117111747289221) (lf 117111747289221)) (lf 2007251) (lf 1080949679992668188))) (node (node (node (lf 42334217707533) (lf 864790090944610356) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 138001058463756) (lf 1417261) (lf 1417261)) (node (lf 16107798672) (lf 720652910891106316) (lf 16107798672) (lf 16107798672)) (lf 3162391)) (node (node (lf 14161207443) (lf 918836585679126586) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 1130507970812559392) (lf 12953460881) (lf 12953460881)) (node (lf 6510338079) (lf 792721502327144480) (lf 6510338079) (lf 6510338079)) (lf 1080949679992307723)) (node (node (lf 85232590957989897410068490) (lf 1026940568519524424) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 138002266783818) (lf 106115691405471) (lf 106115691405471)) (node (lf 58830449360938) (lf 130849266532422) (lf 58830449360938) (lf 58830449360938)) (lf 1117012562409111559)) (node (node (lf 8338730055520019054755) (lf 1035953265466703968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 828750301493461000) (lf 48933166964805) (lf 48933166964805)) (lf 2007221) (lf 1026906484061798428))))))
set_option maxRecDepth 524288 in
private def p30637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11940634009801208f4310861f1c7a06d4721c3af0705390636f868292bb25842ce895c9c7f188c31085ce9c7b0b2c70a4e3b8cea0b8c71cc6510d7138de71b8aed035e2ab271bc1a703562b2a71ac00707ed38ce1578df900b201745624e3180ee01e456d4e1995b6069c55a4dfb8dc219fa54bc1810306025c0248a969be7016401a80d1164f019c590c0b11be6195a004c2cb0012018c2f585e30aa608e2558c1b5037206f40ce8b4915b62ad45ab8af7055e01dc02c846301aa02c433686410d620abc30f8383071a0b94348c5bb16b1097e36d8690801300ac00e862305960fcc14f82610c42187c30e82350706379c1c5838d0136025c061819d037a06e40da8439030210dc1d782450b9e002412f8ab715622ab45638acb050215d4272884e84bf0164590857504be219c2cb886084bf15d422e861d04be0a0456b8b23164e13942dd89f884bf2be456e8a3f16da034412f400980122ad2590c2b500f22da45908b07176e0a0406a84631bf1002657b8b4915b62d5c5a980d5055e01dc078846309ca00221f9c61f1c610986311861f04c20fcc6fd82cb1c320a7c718c1f904f938b62a083fc9c47187c7114dfb87e60984311861f1c5a06746fd8b0f04ca0a7c717c2c7071538b67168b731c33187c70c83829c5b0fcc5a2826104fe188c169829f058e2bc403b8e2d1c3a03545878e21171938b630f82c704fa008c6f384571bd6031c0de8bc49c3b0aac02d861f1c5237e21f9c3f3033a3874130829316b601e414b8b73055206f45e28deb03722b4402c81b5161e0354058866d0c821ac413f82df1c57187c714c38d07050fce30f83f31c030b2c1c543f39c3a098414b8b731c52297c069829316b62d140f4805b07e60604578804b1bce0264154807904fe187c1c1838d05be1ac4320844f088e18fc3548ba9177a099c01b83b502de005a1f9ce0107e638a452f43f39c3a09841498b5b1c2a0b2c5a281e9052e2dcc15480790c3e0e0c1c683f29c53092c5c64e278dc21a7270eca9104c21b3c1328b0f019a01d43118e1d16b60a8c71381bd03722f145688af100b237ac6fd8e0f01620ac411d8b449c4f098436782c10c3e38641c34e258dc61a3270eca9104c21b3c1328b0f019a37ec160807504fe187c30e828f04fa2ca4015803b15e2061404186630c821a2c70e8387018606f40dc8437178a2b445de80f109ca05ea70ec2611c321b3e311861f05420a9416381f304f9193637086c0873f1b8c337400982f61a3434886450c9a19bc36780b10012107a132c1b50c3e0b041cf838684c309945c6425f81e2016403c861f0c3a383c058825f04c205e4488868b09f6190434981ce9c1f03c402c8e1c84cb187c7078e2104ca2dcc711c3990705388630f81b507360e1a132ce0516b609941408b291c1e2c3c1258a5f00ae03546fd82a900f238540de81b9178a2b445788deb01e2387e0588e1d8ce2385e32486830271383e1328e0516b601e430f80b7054e0b2c1608b4516e607a4140828316522a44025809703020e0c1c6839b161e0fcc1258a5e87e703546fd805b039a1a4c34a86410c9219b434e865b016208c403783f31769380e34286db0d4537c633f86e10cad1c26371867a84cb187c70783830c3e0e2c1c68e0516b6187430f8e17103a213c13287091c0601e406282c116e637c4587839b1719385e7028e1716b538661cc8b8c9c2f381c1c68e0f1c06187403c8e19178a385406282a705960b045a28b7300b6385a70cc0791c0e0e347078e030c3e0e2c6f5861d018a0a9c16582c1168a2dcc578805b1bf213940678e191779386e22384329c3310cc2238a909c2f37c46cc8b0e9c2b187c1c54e138ca21a92708c5170af1383e2f685e31c1b06f40dc84ce9c171a94704c0b10ca219d2703c61f0705381630f82c704f1380e6fd8e01961e2e346ffc61f1bfb0e6c1c14dfb833e2bc26fcc2df1bef02c46fac6b11be71b843364df18c3a035416f86b10c8219b40588deb0a0e2f126f7c181030606145558a911bdb012404b4deb88be2ed26f4c61f017602f41c54de78c3e02d46f2c0b707150e1610f8dc087070e1406083829bc713642b886089bc3077c17f83ae9bbf15a43044ddd85a60e4a0f0c0e503c1376e2fc86370c29184e2fc86370c2537660fb802c9baf17f424684df024a12d26eac1c90729374e1a585fd062a04ac1994dd18bf2184a182c61f06ca0d9c18d827685e70c1417980c69b9f077404581969b9b17ac2ee862a88ff0b1413b447588ea02e423f4dcb8bf612ca6e4c3710681371e00d802907cd07d60fa81f306d137161b2836903e6370e16382769b8317fc1a383309b7f0b846dec69d0dc21ac21b4c61f06d136ee05a80b90a0d36e63638db78db61a126dac315066136ce0db85069b6302fc01641f783ea07dc2fb4daf88d610da6d6c6030c2536ae23780c69b5317942f884c88c3718e430d4da78c0218626d2c4e31b3236726d1c0b3017607826d0c5f90c351336233847c898f13342f384c69b3f119c23e80b50a0d367652984e514b1366e2ff821f0a7d36561de8d949b3306dc6cbc4670a0d36562228465085d364e2ef862a9b23106c2744d8f859209e26c6c41b0af9362e2c5862a9b13106c27745958922124c01645938b2616540584d6b8626359e1b683589a5f35ac6b3854d1a5d361e0fc82c50471) (ReplayFast.packedGroup 6 0x1b3c13f8e991bfa098422e807b0142002431186210c3a17ac2f182c71d0e3a6c70e80d515aa173c2aa8b0d0b7615144fa8e79143a106c04a89b69d3706840d38ad49d3337f4130845d00f61a4405080090c3e3a6455a82c704f23a1c13f8aaf01aa2ab40cf8e1c9d3315d45674e978d5639141704acf8c4618842f585e30b9e15545678de78b76151450e46458d222aec7218e87018a06d432281af0c3a141c5c246458d22390c74382c70c3e178c1c1838d1bce37f4130845d00f60284157861d0bda2d2c7268a7f15be03c46cc8b8509ca19140698a431d2b0584264464580b63874058827f050219bc58d864500961a3404b818102f53a4e1408a709bfb00246fe8b309d2300cc0334e8f8c3a06bc736c507167937f6004861f1cda37f457a4e6d84c2002405086911566016422e807b055e187c06a81a1016219b432086b1168216ec7364e878c3e392a348c6911d0e3a3a332c6e30cc937de6fb82e09d1f00241308e8d9672150c5a04e8b819e3a2670d8a729d0f1a441308e738a9a15145d84e6d9c520b9272ecad91c7f15145774dbf8c3a03546cc8af496ab0e0c1c6859705c926d606e88618096025a40fce771cf91fb637186aa8f6b016c211469184c2028400486230c4217ac2f1855d0d221fb43da88610b9e207a430c28104fe01e472a82af0c3a16ec73d82db04c627cc2cd80dd1c362184058817515dd218603c8e550cde19c432286490d9a1a842118b3916762c441db84210096397240fc61f1cc628723dac7ed0d2201e40048e5504c2028415787b515b207a4211869f0c8a1aac13485751c362ba23dac6230d22096c3da829f0402086c3f680091caa178c2f5855d04c202841578e1b1c7e21844da8e791cee207a4dac5bb1775218630f861d0aea266c48f89f3143a28440b985bb0a6620141e780951369207e59d8a530846034c6df47b58fda1a4403c80090bc617ac2ae80a104c2187c30e884d103e21842ba859f1c362cec574817502e638743da80d501a639dc6d28b068fdb1a4403c80091caa178c2f5855d0372098405082af0c3e187436787ed032e2d547368283019e213440f87b502e62b6456a885303863872736c07914e629a4536842301aa067c7054b558c3a115c23184610a0e2eb23f6c61d0bda178c6cc86c182961312348c0091caa178c2f5855d04c20284157861d0d2239b45958b51147611840698e7314ee00c4360840708062d545a78d9516a6052c53b8adb1c6218740cb8af7030a3a14402841b0fd93a160cf81850162021473fc66d0dc2198a739ce7f0d2239b451d8b511ce6100c5a78e8381ba113c740c04d013539fe3488e6d14762d443678e7308062d3c06e844f1cb238be06284768d2306e430f8e2f0012178c2f5855d04c20284311862115b639dc34885cf1cf139f602280969cf7187c2c8891e9cf3187c30e89f5124205cc4034e77828e05040ca46c1806238d403582310cae005432086c107ed386e2328e1a9ceb11742308baa8cab1b2c05886550ced38d634e86a50c82194432b86c91c6939ce0048e6d1caa098405082af16562d4451d846101a639640628e1b16a60edc1fb86c10d92190432886570d4a01ac00282309ce31924737c671016139b60dc8e5e9cd702c433686710c82192432b86c51c6b38d40354e6981620fdc3388e678dbe1b12732c2c7169539660dc8e149caf1a9436c86c89cab016c02e8b389ca7078c13e4e4f961237fc5c2442383d208c2050c00904c22cb472a8e590142032472981b91cbe2d24727804503d22b7415c8e570d3e1a94322865108461b245b684671ca2016c70d8b6916ce39862a68e5a9caf0ae402d8e569c9f28fc0688af91bfe095a211ce510d561b347278e1b16d215d42728269084609fc72ec4390135386e30e8e1a9ca7396472e8a3f01a2394c57c4e5d8012098472a8e5d1cbe39640648b5f008a2cb45a486230bd6178c2ed824b0aaa2dc458c8539053e1514730809a9cc7098c4904e61889e111c5b18b690a5615d45084e5d956e396406480a11caa09847288009165a0ae406080c3036a2b7457c80f101a228fc721824b16e2151472e4e438c42187c7214e5d808a016c311861f16320794118869f0d4a191432886430d92397401583b104fa005c14f80430136113c5b14e5d8c3a10dc5b48b671cb70edc1fe4e5984c239440048b2d0572016c30f8e590182067456e8077016219c432486a116e2151411881e303d209f45a44e5980122cb41308e591cbe2d240f482b900b6395c56e8e510572016c30e86a10c9219c40588e5b0356397457c4e5f8c3e38ba72cc07715b9394e30f8e53070539561308e5100122cb415c805b0d9e29ec70280751692395472c80b11cb62be430e8add035639766cc8b6c9cb7067c56e4e5983d20ae402d86710c921a8472bc2310a8a2dc272ac61f070629ec0668af91ca70e6c5af4e5188c22d9a727c46308ca2da45b38df38aea0edc2728424956315341fd40098c3e0b2c004819d071500261308ab100120b2c30f8df31c9706d41c54df38c42187c72182b500f20b2c30f823d048a0e0c1c5838d037a06e47258e4f1c9a29b45328a711be6289a727caf9163228fc6f98ab69c9b01e414180cf1c65392e2318e4988c22eb2558c0090d9e381416582610c3e2ac41c54e4781e22b6a71dce3b0161391637186b29c7b)) (q (ReplayFast.packedGroup 6 0x3bee018818501053be65ad8ec716513bde2db8b729deb015c5934ef385660aa45b04ef188b22eb2777cbc51ddb15d45db4eeb80ae00dc20780689dd30aec5ad4ee79d7e16e45a88b67160a2e4415980d31dcb0e3c1724e2d8186030405d861d172610dc5c8802b076238b411c4b8d965208f45c64ee388060fda729ce5315ed3b862318dea9dbf0ddc3954edd9d462b4276dcecf14c93b6622f8ac49daf2d8419f8ab69dab3904347439f802e02c41cf86428d5f1b643574ed39da62bc2763c1f31d8d3b4e1aa8b5a9da310dc5b446bf8dbe1afa365c6bb0d953b3e30f829104f139fe73f80b09d9b19bc0584ecb96920d545b04ec98302061414b8a7e9d8f187c147827a9d8b19243334ec380f2099a760c36f07253afe30f8eba852f036c14b88609d7b076c0ca4ebb83f20b1413e4eb988062b8a75bc6af002e3ad636c864e8d831b042674ea38b9216ca73cc67501613886186832692b7256c5cd4dff886e2e4a4adc5bb1731249611e8b74905709f45a64821861a0d7a398c61f0e610fce41083f30c4220ac433c34d0751216e578862d15d920ae1f98ae10c3e3ac41f9837715c11cc61bb88e887e720843988add07e602847508e7887e70b9c750862307e6388411e829e90431cc4410861f07060e6456f482190420ddc49282d317320e4c2f585db048e188c29c885b0482178c415895705ee25842af855912b5216e17a834f0602219c42d856b10d12496410837716e9208630f882105ee0bd44748dff1d46187c49285db0bd6178c3118241048e14e448c83711732157c2ac891e8e6337fc3988e9d0bb617bc2f586230c3e2b8456f824715ae14e448c820910e637047584eb386e20e4a758c37111d13a8e1b88b748e632b7c56e8dff15c2187475180c1018a1cc456b828115b60b24578862d0a0e2bb2398ce9d1bfe2b8456e8ea30c3e09fc11e824b1462034c7538ad9018a2b8456e82ad0c3e1ccc3988adb05a207a413686ad0d561b7c37186a10d66108c1b885411d5f0b942dc85ac9d470ab430f8e9d0e661cc413f827915b60a047518ad7146208f40698ad915de07a413686ad0d561b7c37186a10d66108c1b885410a8a0b9457885b90b5d37fe6ff8ade9d5b2dd411e8241163a0a045b04eab9bfa2e4a754cb9308ba2e6a753c1f304f53a962b0860a9d4709341258add05022b5a750c2cf1d3f0b040504e9d86260ddc1ad4e9b889e026a33dc67b0dc6196274cc30d06b53a4e56d857515d13a3e24185d69b3b36745184e8b8c3a3662173c2e71c4139662f585e31cc9392e23480c69c6f11bc2834e2185a6028416786210c3e381c72583ae85cf3814169861f01420b3c7108e591c2a030c0ce81bd0b6e16cc71885b91d1609143228383071a0b9c35a86df0cb63a3c55a8a2f15960aa402b8e371bed3a3e32280591d220aa46fb8e37175a29647478bc29d23016451d8b5916a23a3e204806e9c6f117c22d8a4f1c6e2eaa745c5eb0bc61562744c0d71cf937b605a8dec9cf317ac2f18e151ce3030c732c5590b6d1aa637086a88d231a447498a769c6f37f401880669c6718742198dfd08722b2601880848d9f1b7c3504691850e0a0c58a46518d2a192636f865a8c83016c74840a18c3e0e0c32880090c822cec13080a10d222b243678b2b00f22ce423085e30bd615747458ab30c92188c310861f071a0e6c57a81a11c66173c5a082630b76150c4904ac996721184559861f1c860e0c0da8e87071a03141638e8f1656393474446518d22098405082af0c3e187402d8dff1c860e0c74380c5058e38dc21b83b1077a39945628ac1156a11842a684230d4a194436483f708060ffc5178161159139961c68b4b16f62b7c23081a71c9a386c53f4e379bfe19045bf4b55861a0c92367c61f0c3a38da324c61f07061904348861f0c3a19243678ac71c6e2ad2367c6490c821a44050800904c2187c30e86cf16aa2cac71bc2c704fa00ac21b8e1d81860e2a5aace1d1cca2d5270ec61d00b20abc1cd8b55018a0b1c21b8b5115ee0ec4230854d01aa06841fe86c51c6239c25aac61f0bda178c567c38b037a133a367c61f16a62cec16382791d0e09fc58380d503422ba41c58077037a38742318bb68c9319043248b7f0d2219247218e87018a0e3413080a10c3a386c6cc8e370d9e37f45d684631c991b3e2308e4d14fd192603c86910142002413086230c4217ac2f1839b0b9e15543678acf1bce2d540d080d50c9211845d84dfd8c3a10cc2238a868d9f2d042dd8b390a862872322c0d501a628d2320c0a1001209846fe86450d9e15d432080d51c0e0e6c5aa464184c21b3c2ba8e990c8a37f422e807b01420abc00486490342069c3208b550736188c31085eb0bc6173c2aa8e1905b238fc50e4e1992b6165c4ae464183d2187c13486a90c821ac471482de9bff187c1a6838296ab188c31085eb0bc6173c2aa8de71619192602d82af0c3e02c433686710c82192435886a116aa108a367ce990c8a37f402d826108ba01ec05082af0d9e381470c8dff15ee068405886710c921a8473c8a3b04962d6458a854503ca08c273cc05b034202c433886490d4219b4320865700ce00145ac8545046137fe6ff86449c33381406a80d315ee057c51d46cf8c8a37f402d826108ba01ec34880a1055e188c13f86cf053e092c5ac8a3b0b76034c70c8df68d9f) (ReplayFast.packedGroup 6 0x2b8c3628ee29c0b067406080570c3e09f476781e314d201d471f8ac8966b00040d981b9166a18b457f4b3588c616640ce805700ee02c4335866d0dc2198c00081b90c5a01dc060861f169a09e4767827f1df62a0254cc62d169919ae2318599033a015c03b80b10ce21b7c35086c50cde1b8c366866d0dc2198c00081b30372030c30e866b086610dc21c83b1077a386c54c8b351c0a2a1c0c28e32966b01dc59a8a73006e06140424e0580ae2d8e2a684229533015c57a8b0516022a4e2a68ee28cd701dc231861d0c3e18b45c984e50aea2444212835715250cee19d85d682ab187430f815515fd166600081b30372164c060861d0c3e034406980cb15aa2bfc5848b0f15f229b47678e1b15ee055658383550aea139448840018b2600040ce80c100ae2ab45598acb00ee166476c8155156a2a6456882b90cd62b2406980cb1db62ada54cc001155a164c56580c30c3e03040aa8ab5156609e476c859900ee067402b85b70b66150454c8ac905560bdc55b4ac99c1608c20aac0010b262b2c76c8ab30b322ab403b819d0186030402b82b102aa2b442db85b30a8208c435286d90cea02c454cc0d30b922ada0aac00115660ac42c98acb1db22ab403b819d0182015c30e861f02aa2b1c2728575122218b41ab8abd1d0e2abc06880b10cde1b8c366842515270ee41dd85d682ab16645568077033a030c02b861d086e2b141d883bd0a9a2b0401b840307ee1b0c36286e30dbe190c3388017016203b40688a93155e055455d4593800206ec0de8abd06e200040dd8ab30b3206f455e82b70186030402b8593046215042db8ad10cd7153456245998182187c0f181e904fa2ad22c9c057000206ec0de8abd155a2acc0db8aaf01a201dc15b819d0186030431086a50d3a1b6437086750d62166476b83ad05ca1cc42dc85930b662b422ccc1bb000206dc55780d1155a01dc55981bd157a0adc0ce80570d4a1b6433a80b10d421b7c356866b018603042cc8ab503d20d54136859f1db916660dd8aad00ee06dc55780d10182187c13c8ecf04fe3bec53243a388c22c12000c599067e00021c8c0c301823a8a000ca9900022bfc2cc813701822bac564839116ea0e8c5b18b9b0186030472c4b6395c201dc4158137033a030402b861d0572118c4308ed716c608c435286d90cea1b240588e1701962e4c54084e51d9e25342ba8b4c90c30ae402b80d3016219b433886e10dbe1ac435082e5046216e42c785411c310e8e57080771056067405a80c100ae187c0ea83a31dae034c1558dbd1736118c6fc827f04f22d3472682811502218458e4dbd8556030c06085b70b6615042dc82311b7a0b9254cc0c100020e442cc80c31d0e381c54c82ab05620ae457c8af7161e381417d85b29533030c06080570c3e2bf41cc8af901a62a6458785b70b6615042dc82e50d6a1b7c35082310846394a54cc58d01410e4600080c115322bac1c88ae11d0e2b52575c1b7037a2bfa1c8c0c1026e000454c8ac9071a1664061861f1c0e0e4415582b105722bac76b43919056015c70782310d4a1b643648e171726116c1c84e178186187421b8b910762117c1fe4e0f818603042a085b717362d8e2a28b98872301dc0ce80570cea02c4069839095d72d345cd827905ee16ca564cb951d0e2c2254cc33f0b312a5657681b715a921b630e861f06ee23822ccc00115ea06dc09b832f8bc617b426741d18c5a2cca000cf01065e00040e88e231661074619780c3018217ac2f18e6501410006068805700021a5436f865b0d06019c0ce8057000604e2000c86d01a2067402b81cd0302074433f86850dc21b6c32b86b10ce61a8c033802f000200140188037152a067406180b501820aac16f82e5016208c413f85b90b32025c2d98a90952b02d453d8f0916c507460ce80d103a2188430f8383038221b41d781bd00ae2a64576850915d604e4075815d15292a660ce80f1027121b60de80d1033a015c7118adf170a03c44368b1b1e1a0dd2436cadf00ee03440ce80c300ae3b1c7648b4b039a383c158869701621b6c22d845f0cd238cc5bf437580ae3bf2197c1c11e0203440ce80c100ae2b2456c8b3300ee03c419e8f0514e60dd40c08183153237b413f8f0b16560acc1aa832f052e2c440f382671c2e1ab2197cad916662cac1aa8a9916621884311861f075a0a7c197832710d93c2e13f80571d9e0a4c5968b11055a00d416f80671e0f192435a43759e0a29cc56c8f0101a2067406080570c3e073477f869706ea0d5436d8b2b0d6e09e4767827f05be2cb2782cad900ee3c04068819d0182015c30f8185039a3bfc34b83550db62cac334827904fe00c40414eff81e201dc77f4ac981a2067402b833f15c203c456481811e0e0732564c33f15913c0630f838d07063c0419f8f0515932b2457080f101a2067402b8f0b00d23c3632b86e10cfe04e2785c0b5005e00c401b8a811e122e3a415c0c10c3e078c0f4882a95932b245c7840317212b2657080f100ee03440ce80c3016a015c09c867f0dc2198c78584770872113c5648a809e1702d40c1818515462a040248f09889e0262783ce170d293c160e081970c3e0e0c19f8ae101e2067406180b500ae04e433f86e10cae3c145c8840308ee113c5c74f0581a23c0e02b806e9e030e3430f838306e22cca77fc1791c2e1a3a77ec03500cd))) (q (q (ReplayFast.packedGroup 6 0x19bc371868d01862b945d68b51158a0d54078817f1bee13941418dfd17550eee31180011d7e030c30e861f07762b945d68b511762116c1aa8bab1bfa386c6ca828305422e7c207881a8777188c0008ebf0c3e117c22c8a9516ae2f0c5db83550812386c54582a1077519561d182ad018603041ab8623000216dc2a0806f1d7e38c40ce861f15aa2bdc5868b0506aa10241dc8459160e386c1508a6d07770a0c40d43b980ae39aa1d1c3570002030c06085b70a8201bc75f8e31033a015c57583b915ee2c345828b0905520e8a1dcc06f15d60d5c00080c3018216dc2a08ebf1c62067402b81b51c162e645c88b950747102422f865507f50d5e03780011d7e38c40ce80570012382c1ab83b900023afc0048e0b00de38c40ce80570c42187c4b083a30162256c3388ad515ee0eb436f835511d21b142ba83ba92b706dc037800100123afc70583b912c238c40ce8057016219b437086b10c5a2d5c5c2823d12b62c8a4b0c0011d7e38c40ce8057161e2d6c0db8bc51bd602c433686e10d622e344adc28105bd23ae1fa840317510ee602b800100de002475f8e0b06e20ee2415c3b1077a3ae41fa43bb8746030c02b861d0c5a16741dd81b7160e10dc58283b1077a0fdc2018b008777030c02b861d176e10dc5d683b1077a20aa1d1c3a308c60eea19ec33d0bad1ede0db865b8c5a2d5a1ddc461036e2eb21dccebf1c6206741abcaeb15fe2b845cd8b4d172a06cc0e88abd016203c433786e30d1a1b3432d857509ca10941dc817f07760d5c2eb465b833a074405886710dbe1b14716459980023afc5a68e310186015c30e803503ce005c13483b10aea37fa037c0010186030403785b30012166432d838f12b5196e0378001018603042d980090c4207041d685990cb63afc7058e31033a015c30e86230c3e23ac3db8af116b63b4c49288e111d20a846fc841d1c362ef23dbc0011d7e38c40ce80570f6d23ae0008ebf1c62067402b8b9b0f6f166c6fc465b818603042d9895b05b21cc406180c10b66000475f859116b60a045c645998c42070400080c3018201bc2d98009075a3afc30f85990cb623ac4b0826306ee2d3232dcebf071e3ab45a6459980023afc06180c100de16cc0048e0b0c4207041d6819d00ae188c32d838f0b322b8403e8185032e0a843db465b9c62187c71d88eb12c2167c7698b9a8b33030c1c78b9b0b3211742308eaa8b33000475f8e31033a015c6fb42e79cea2ed422c8bbc85c72e540dd8abc80df16640008ebf1c62067402b82e304fe0b9c15482830cb606f45e18a8b00de386c32b8bb70dc23bc440cc66d0161196e17182e7050609fc00085b91d7e38c40ce80570cb601bc5d88df5151e116470d8bba8cb70b8c1738283055200042dc81c11d7e38c40ce80570cae196c37086df0cda1ad40588ee71dca116454086b39c362e4a037c0b500ae01bc775806708122e7c0178e9b150d0b9e00085990b723afc0328b57037a06ec7058b4d156a3b947838e9085c7188c00085990b723afc718819d00ae0b9c1508e1b05c62d5c5a88b53037a11647058df685c7188c0008ebf05ce0a8470d85990b7238c40ce805705521acc0de8b3505c60e3c5728ae908b238ea359c0011d7e38c40ce8057175a2edc22c8df685c70aa4310862300023afc17382a11c3616e40e08e31033a015c30e861f075a2cd41c783551c760b8c47088e90d6a1acc20e86df0dc62eec5d5865b0d561024133800500d50b9e00085b903823afc310861f05ce0eb47058b35071e0ddc40c4b3580ae2e645c8840905c21ae403786d90cbd24961c78355103116660e080011d7e030c30e86230b32116c22f8b3516a22eac5d88e1b1b2a37f40cb82a1173e0614141840f0f6516662dc80011d7e38c40ce80570b32382c0588e070cda1b843588ee51249382e77982ad1699381e0588df70cda1b843588ee5169a0a0458e459980023afc718819d00ae381c1c68e0b055216640584e0b800206e475f819d00ae019455a8e471e1a3a426facebf16b20aa4058866d0dc21ac477282e51c562e626f7ce3115b607a45644b3588be2b92430c0d30b922be2000c0c301823964000469981620e3c2cccdf505c9074622f8b90800300040dc81d10b27164c15c82bb1665164e5a282b7173507462cc8001036606e42c9819d0182015c30f81d1168a2bc45878b9b178a37ac03b80b10cda1b8432b869910c22d6c13e827903c607cc13f8b29006a2b24035820b0ac62f22430caf100ee067402b8deb016219bc37186ab0d1a030c05a861d06aa07a4133827f1bde05e40be800309ca2ef421984391d0a19ae70d8a9083a3166400081b90b26074459e8b9515da19ac5ab83551c9219ac5ab81e915da01dc0ce80c300ae1874058866f0ce21b8c36f86ab0d8a09b42ba8bb7086e2eb41d883bd0a9a20ae7718ba28cd72bb403b819d0186030402b861d0c3e09f401581e3086e2edc22e8ac90a9a2eb20e8c599000206e459a866b10c2074470581b90c5a20aa705c463033a015c03b80b10cda1b8435881b9159218b4060861f169a2d8413c827f0b2e0b82702c4e516d1218600081b90c5a2b82335c621000206e40d98b35075a118c0ce80790cd62b645708ad515ba07a41c78860966b118c2cc819d0186015c30e8b3507e62b647028e311d2602c421b86711cba2b941d883bd0dbe) (ReplayFast.packedGroup 6 0xa5e0bb816f150602740ce8057052e0b8c0de8eff15790b8e0bb8a830caa0e440008ebf1c62067402b81bf04c20b8c05882b50d0603c455a42e3852e05dc54b429782ee2a0c32a839102e20a5c0de86830b3105de541895a82df05bc541809d0caa0e440008ebf1c62067402b817705c602c454d832e85c72a0c04e806f00023afc718819d0cde1b8c346817b01e20d5c55e417782de2a0c04e86550722000475f8e31033a015c0bb82e301621a0c54dc1bd0d0b2d3415a8b9a8d07000475f819d0186015c30e81bf04c20ad455a8b5709ca09ac5a98685086e1b6c1d883bd0d8e0fd42018b4e85c702740ce86710dbe1a0c54b84f9037a09ac1714a978cda1b843498a8300de067430f81bf1c462bf471481cc9507027432a839100023afc718819d00ae04dc0dc82e3169a2e6c15a80b10cde1b8c3668a7f1be62e4a53fc0011d7e38c432a819d00ae02741c88b9b169a0ad405880c30c3a10dc56083bd171d05be2f185ed02de29fc0d981b7099d29fe14b81bd052e06e41974599852e06e403780011c46195475f8e31033a015c05886710dbe1a0c1358aba852f060404e8655072201bc0008ebf1c62067402b8b4d17362bfc15a8183030a02c45518a810cde0a5c6f686e3163a09fc32186ab0b3129c60d9895b836e0cba3dbc0b10cda1b8432b806a8cb70e44061861d1c5610dc56083bd15c5108621c843284d7015c09c409d80023afc7188655033a015c1c88b35016219b43708693150638ac04e8b5b0f6e2bdc6f5865b0cda1b8432b806f00023afc02b818103060a5c54d8b15009200d47078a7f169d02761c88a831c56000475f8e310caa067402b8b35016219bc37186ab06aa09ac133827f013909ae1c880011d7e38c432a819d00ae2cd4058866d0dc2195c037800508421024035409d813a0e445418e2b06aa0004037826b081210861208b8884d7000475f8e310caa067402b8391166a02c433786e30d1a19b4370865700de02d411d806b000600c401a817915e62a5c53841ef80ae2ab204ec391150638ac1aa80011d7e38c432a819d00ae2cd4058866f0dc61b34355868d016a06cc0db81ef161a2e8c5658bc5176e0ed4078857502f209ac210818104fe10e4040809d151507be0db81b307222a0c715835500023afc7188655033a015c59a80b10cde1b8c34681ef00a201345868acb15522a2c078818702f107be0db81b307222a0c715835500023afc7188655033a015c59a80b10cde1b8c35581ef03c609b45868eee83df06dc0d98b0d07222a0c7158355033a000475f8e310caa015c59a80b10cde1b8c34680bb03de00b407481790302383c36686ab1c5a2edc54583b71c6507be1c88a831c56000475f8e310caa067402b8b35016219bc37186cd0d561a342f585ed003e0ec41e38b8d06aa37fc71681ef036606dc5658bb701e215d40f6817e83df0d540008ebf1c62067402b80b10cde1b8c355861d0c3e256c0dd81ef176d256e1aa80011d7e38c40ce8057016219bc37186ab0c3a187c4ad81ef158d256e1aa80011d7e38c40ce8057016219bc37186cd0d561a3407881790302383c4ad8a6d160e38ce2ba826b010210824adc06f0002067402b895a9c5b0d540378001033a015c5e281b703762c3c568895b1dfe06047074dff8bc617b427c8dff0366133a715c0011d7e38661f98e9315e137fe1b5819d1bfe06047078e19030a05545874e1995122a442728e178aea1092707c0b51e1137fe1aa817d09ca37d63168bbc971b17ac54185ed078e007c0008ebf1c6219540ce805707222cd4058866d0dc21a4c05a8b5b0f6e2bdc6f5844f0132060432dc65b00023afc56d819d00ae2e326f5c0011d7e2bdc56d819d00ae29dc0c2862d16ae2e360dd8ab51dfe0db40e64b3585663ba2541c6550722000475f8e31033a030c02b861d0866111470d843915062d6c5a782bb155b2b040584a838caa000475f8e31033a015c15980b1155a2b045718a8300622c3474281b316012c3627c832e958319b4370865700ae2baa556c0011d7e38c432a819d00ae0acc058866d0dc2195c55681b715d62e8a556c0011d7e38c432a819d00ae0acc058866d0dc2195c5568aeb16012ab6159865500023afc7188057155a06ec5768ba3166a2a2a556c2b30caa000475f8e3100ae2c345608a65155a2cd601b8e84961b000475f8e310caa067402b82b3016219b4370865700de256c5718aeb806e29fe201806892b70d5477f8185048229fa32ac39100023afc0ce805708c2117c1738af116b609845e28e1b173606dc0dd8a9106aa2c3c56881851dfd0e461c8806e877710dc5a943a39c462e121abce23157501be000819d0186030402b806f15ba0d5c5b081b9037a002455b8b6d0b6e03c42a08b7116ce102422f81391b720fea1abc0011d7e01bc5a48add0c3e0d541ab8b7116ce102422f845916da2da40db8e1b15f2065c53d81850f890d5e037835716cd07be2ba891103db09b427381ef03da175a1abc0011d7e38c40378b490566067402b80b10ce21b7c36280c30c3a2dc4204835707ee0ec41db8ed086af030c06085410a863bda037c0011d7e38c40ce80c30182015c30e806f06ae16dc2d985410b720e8c1568655036606dc1dd80b10ce21b7c362895b12c2396c5dd83fd076210da4b0c4090771256e0008ebf1c620ab40ce80570162)) (q (ReplayFast.packedGroup 6 0xcee2b985d685c70aec30f8df704fe09ec0f18ac90a920cea0b8c66f0dc6190c33686e10cc6074403b80570c3e0af4767827904fa2a2c13f81e300622a8c041841702e2005a0e8c1550002074417188eb0cd62a4c065867705961edc0044a9385c605540e888eb0cd6098415a8ee1035601dc02b861d016219b43708663155200245b08a930ced10861418420955307444758a9780020afc3db466b835601dc54b82bf15e62a5c15f866a952f2a5c0008063019238f254bca970cd718b477082b300ae02c433686e10cc62dcc30e866b15270a0c232842188422a8a475c1d102aa2aa44758a93019619dc1608af2952705540e88aa911d618740628437077a0ec41538ee1035601dc02b80b10ce21b7c3628e9f02aa098402b8b9116662a4c5c748eb8c3a031421b83bd07620a9c77081ab00ee015c47580b1019618b433548eb8c5a19c436f86c51dc2015c4758bb4955307440008aa90f6e2bca554c2e302aa2aa45758b351dc201dc0d58261056a015c05886710dbe1a845b180a116652cd60508b9095d72a5c0e847b78c3a1eda554c15503a20b8c0d5807706aa18b455480cb0cd52aa65a281e9056618747708057016219b433786e10dc6195c3558267152e2dcc5608283077a2a442248434952f187400087b788ca039c54b84368777151c5e442e38002187c17183bb1d7e38045a643bb82aa0b8c13081d11dc206ac03b861d07761edc06282a7058e0af421b8b9116662d841de854d01a62aa45c747b78776074430e861f162909861308b9a87770b8c5a68aad02aa2d6c59582b903a218740628437077a1eda171c1d10776031415382e3057a2bac579ce1b15e52bae0aa861d03a210dc1de8ee1035601dc02b80b10cda1b8432b862d1583015c5da8aeb17510b8e0aa82e2877707440aa8ee1035601dc02b861d17120eec75f8b51166a02c46ca8ac1169d2e26000861f0192032c32d827d004638f21ddc15506d6164c0e88ee1035601dc02b80b10cda1b84331862d07752c5613e802b161b119421b4aa38062021a1ddc0770c3a187c5ad827904fa09fc01581f3086a2ca421c8447006a021c54841d189ca0eec0e884e502aa37d21ddc15509ca000430f8df5077507467508b9282ab01dc00080570c3a055455181d108da23fc21b8bad16ae0ef45d180370806386c54580cb14e20a9c16182cd16da2cf414181e904ce01ac32486ac94e311b430e8437004a29c42d941d1954601dc02b8bb703a20a9c16182cd059e0b245b68b3d172a2d5c06981e903522eb422c8ac90a8e2f0a0e8c46915462edc03b80010c3e16cc2e48b6d12b62f0c5ab81d1055216dc2a08bad1603034c22c896083a306a40e84acb87322e12556c0011c292a8e55180c509ca06ac0aa80770c3a2b2c2198445155a2c045cf840f17612c062048403174d2bce06980cb14f51ede0d5807700ae196c5a88b4f019600c422f87b695970b3416182a716d22cec5dd8bab1577034c22f854712c11ede20187b69553100c1dc4aa389ca06ac03b800100ae187c55484690b6616e42e4895b15462e4c5a98b69070e034c154838d05ca1ae436c86750162117c5d54aa38c3a2a8a556c61f09f623ca554c4e50002187423485b315362a8e21b802514e12a6e00084690b6617244ad8a9b018e018c72c495b8c3e09f4011895a95372da45a9836b0c42188c30f80e501ba2c1c1d68a8995120a84541c283124929c630e8a7f0865256e311861f04f209f406381f312b505d600983f482ab05540ba80bd059e29c45ca41758002187c0ba81d187162e520bac61f06aa29c45ab802304f905560b9817500ee015c0aa8a83054e0b0c16782c90cee2d340e88b61019600c41418e7f01052a0e23480010c3a16cc5418433086e11cc54bc025018d2a0e0aa84e50002187c1ddc38b17250556272861d0c3e0d540aa8023004a02f405f827d077529c600086230c3e0d545ab82c904f209f40f9846914e129fe23980c682ab13941aa815516a223fc5d54a718b66031c2e4895b81ba0a9247fc61f059209f4015861d08da10da430c541159105561aa84e502e605d403b800100ae187422f815501ca11a43598b530cb610cc0658031018e10e404282a71cfd055622f84e500ee015c30e84690d662d4c57b865b0866034401884391d0a0a9c15681550b651ace23485eb0bc63afc1648e6480df0b2413e40018182030c03780d30196000456e8a691c363a8c71546858b6617245b3400194e20002341ce1b151519de5ca8a8109ca1aca32dcb5714ee139470d8b528cab172453d8b6d1c3638120aac5c91691000603780d301a22be40008e2315f9000603780d1019629b470d8b0700023afc57b8655161e15d430e861f15fe05541aa83b512222c0420b844f11fd055603780d1019629b470d8b0700023afc57b8655161e15d40698af9014a38c457f815506aa2c240dd8aaf01e2196c11d8af28cb7015c01a81e71d6e09b232ac06f01a2030c06088610b6516663168eec85c718b45ad409d8cee02c2037c09d00de0b8c00043918c5a2eda0f6c3550aea07b21abcacb09ca2b1a171c24116f50a5e36f864682ef2cd4342416f8c5a2ed204ec0011d7e38c40ce80570722195404e8af115b6196c15a80b0813b02741c880011d7e187430f817702de0a5c48882e3037a2d345cd8a7f0aea2e4a171ca83065d) (ReplayFast.packedGroup 6 0x2c433686e10d6205d43428a930bc617ac2ae80090c3a21842a689f502ed218603b8175166a2f1455d8bc88d0b0994359807700ae164c058866f0dc61b340ba861f018a119c430868504f121865ad8a990cd5099635980f304ca29cc7798b9100ee015c058866f0dc61aac346846902ea00241aa817f02fa00440c0826704fe0a0c14089b500ae02c433686e10d6221841b88eae94e71acc132846901e62ac45a846b38352067c7028e2284cb09940798ef302ea002403b8057016219bc371868d0d561acc599835502fe05f4008818104ce09fc1418281136b29cc4da8b108d6719c436f86a10cda1b84358846900ae108c2a085470b5a16e41728371173109960ba84690d66383c5a681a904ca10245ac468584fe2ea20bac0f302ea0284556817581e605d4554857682eb03cc5b081a908d22a7475f82cd0d0a2d240ba840916e12a760798b61035201dc02b8677016219bc371868d16ce03cc5b081a9001201dc3598b491d9605d40bf840701da03c45b58a9d028a2ada6ffc27916992ea603b805706e237e2558c00103a12a4e2dc837105c927d62c889f28aef2d842a5cb730c5a2db20bac07700ae03cc77980b10ce21b7c362866f0dc61a3412d80091d9605d2132c07700ae02c433786e30d1a19b437086b10cae00245958b4d1c9201ac2a080030b5a05fc2dc81ef86da0b920bbc61d13f216744fa40f38002152c03182bf01e6115c55840f38a960afc00080f3035237fc1328e8b1c4503ce2a582bf0002187c1c580f30a960afc0318001156203d623380f5172218b45d640f588d22ed2079c54b057e000430f838b0a960afc079806300022ac2079c54b1d7e01dc02b80f308d205dc05880f508ce2e5207ac66f0dc61b34234854b1d7e119c33540f38a960afc75f800900ee000402b846902ee02c433786e30d9a03cc5a682610f6e385c5c940f380ee015c058866f0dc61a34004861d0c3e2a4c1aa891103de05fc3168ba901ea03cc6ca8df50aee175a335c00900ee2f145ab866b176e385e1db8e16952718b45494e23835206ac5ca454b8002187c711854a909b0004160861f070e0e641328afc8a970024000854b01ce38cc22b884c9c67152c0738009000238cc5ca8467109938ce2a580e7001200040d58e33109b05545c8877b84c22ccc30e85eb0bc6187c2a6855d0ef627cc48780c70b220af44fa8b4d05da098c4264e338a962ccc03b805708ca11a45c98b910b2609841db854d016219c436f86c507ee10245cc454b800218742a584570a0e38cc7708bc508c205ba719c45702a9152e5548e5902aa38cc0d4807700ae39640aa85930a9602c2723c0e71c99152e00480010c3a17ac2f1861f0aba05bc2a5854d0ef627cc48783550c5a16445ab8e4713e9152e33786e30d1a06a400480770c3a187c549835502fe243c07a80f30a96175a72cc4690b2605bc2f585e30aba38cc004861d0c3e39642a68377121d39660d4807700ae02c433786e30d1a002430e861f178a2a4c2328df506aa24440bf857701ea03cc2eb4e538d86393e37186cc9c9b0af4063417582ea05fa723c2bd1c8d392602b80b10cda1b8432b806b000a2b22723c61f04f238fe17e80c69c672cf43168b449c5b013404c416f82de2eb2715cb2b05c629ca714ca8105c62d32556c2cf1559388e160838a9c0b18747024e0f8bd6178c1538e649c0b366457f4dff8c3e067c1c58afe9be7187421b4de99bd2031a6f6c61f1cf624826f5c063057e031a5ddc61d1b322be25d8c61d1b322bdc1718a6c974f2d6c1718a90971b17ac2f18b8c974711ac2834b9f859a29c2582c36b0c3a188430f8b671b322c141d6838f11d12e6e30e800108ae141a430c05710c12e3e025809e971b0b0c7324b4f8c3a11ac21b83bd00020dac3108b51169e11842018b5b1c3629c46cc8a77032e0b0c57b83ad030a2d241c787cc971311ac59ac00115e718742834aeb8cda1b8432b80570c3e09f40f98efd16212b2e0f18ac89563039c063468380ae1a0a004c0091553000454bc61d1b2d2a4e33686e10cae0dd477c48eb82e21acc5a8417188b205c233bc2ad056e2cb20f6c33f15690746164895a82e31acc5a9415585863a8a004c15503a205c45d681ed0cee19ac5ca8009033e393a004cbc500120ad4230807700ae07a4341c54d159119ae33b8077035219aa33bc0cb0d0519ae5e282b50c3a2eb42308057016219b437086630cd62db470d846508422a2a335c66b178a2eb423082b500ae02c433886df0d8a2a5c5e28bad08c2015c5588b3c83db05540e88bc502e22eb4230807716ae3afc59e82b90a9a23ac0f68b95035219da475c1d116ae05c40698b89057a2db233bc66b07722eb2335c61d175a100c6ca8ba282e305540e88bc50bd6178c30f8bb702e2034406980cb16122db45458265172a0b8c5ab857506aa2eb42a98bc30a93150c48f4417967a2f142f585e30c3e2eb42ae83a38a9a247a171c2bd1d9d05c60e88bb702e20b8c5ca4009967a0e8c00442e382aa074405080010c3e0b04565838683db000472f417182aa07445e2845d00ee015c0d482bb016219bc37186ab02e23afc0f68b5682e305540e88bc508ba01dc0d48057057602c433786e30d562cf40b88b570aea0d540f4826c82e3074459e8155178a117403b81a900ae0aec05884e702e22db417185bb1785)))) (q (q (q (ReplayFast.packedGroup 6 0x105c260866b0aea247c7398e8c8cd7178c2f5855d0c3e2d145da8bc1179210142a388f6882f0d5433585750c5a105a335c5e30bd615745da8bc509ca19aa07ac68301e6119c07a47b7923e05cc73b880481eb03d45c986859bea2eda07ac0f5172a2f141aa8575082d03d62f185eb0aba139407a866b0d0a15d4130466b8c3a187c1aa862d0cd6243a366c0010bd6178c30f8a39148e294c52f83550aea15741d18a4e8d07000451d824d1695176e518824d15bd099e2728b8482df2cf4050c4e504c901ae133801103d205fc59d84e5167900262378b8c80030024750861f00020e2c004c00915c2176c00480010c3a1a0c0358ebf0d662e7c0b78ba3014105be0048ae50012015c56e8e3115e2034c23080b10ce21b7c3628465105637ca035c683001201ac050846b109901ae0048ae50bb61a0c33b806b0012015c5788add15b2397423080d308ca37cc1de8ae30806392471a800d046101ae004805708da23fc6f983bd15c62b745728ad915b600dc20180d300d6195c370869d02de108a341c8670d9a1edc75f868292170e3c0e641b183622b42436cb69169215d45b947b78bb61b342c982e7001218745788ae915b21edc2a6807b00122b74069896115dd1b36366886780122b9242dc0dd0335213600480010c3a141c05046cd88d2176c004861d15ba2ba4156807b0d9a0b342db854115de2c043dbc1a30142366456a46cd8bb6002456e80010c3a141c0048ad900f60ab40508aed15762bba359cef31c162d222edc00915c2176c30e80010a0e03cc004885a8d07002470c45db8bb603140798ebf00120fcc0008af10f6e3a4a2edc00908ce2b9406280010f6e002405080f30b26115c062800907e6187c5788ad915d23a4c03d82e304fa29a40f180cb0d05166659d8577867e2b1a1ddcad103db0cfc5a241d183da2caa0d8c575156905be2a38aee82ab193432b40f388d20552050c1b115d9002600080f3019200240b780a1059e11a46f4416f801203cc068884c801303cc06980d103a215dc0b780010012074430e85eb0bc60eec15f87b70b3209845c98b910aea2e642a9854313e51666000800901e60eec15f87b702de032430e861f06aa24446f584670b3200240e883bb0c3e18742ed85eb0bc61884311823b048214e45e485530c2a2434487856112250eee0b7800901e6032c0e883bb1502098470d8b930aea1a1659982610c3a17ac2f1855d172215344f943bb8c3e1874004816f06aa074448885eb0bc61574487859d168a0eec5da466b87762d120b7c0f301a60744068816f0aef2eec2bb416f81e6032c0e880d1174e2ec4714816f1d7e2a645ab416f81e6032c71580d1176207445d3800903a217ac2f1855d02de1534335862d08122f0a335c61d13010746234815501e6034c0048b610c42219c13241719c4a1b0a079c0f302e20284556817082eb0e3c470417183a22e4407980090c3a1884335817103a22eb20b8c17106aa187c004861d02ea13f448541d183a205c40ba84570002187422f86850a0e2e52342c17508be1164079800906aa2e6c12d861d0c46187c5db8e1b05422a2c141881c83a303cc0e88b668cd73664210c3ad04cb0dc443641d182ea03cc22c845f16d22e245b6417182ea03cc00481711dc20744132846117362eb2132c61d0c4209845e28d99075a2c3c0f7c38f10d907467288b7282e305d4079800102fa2d345a8845f02e22d3c5ab417d88ae07420bac0f302ea0284556817582ea03cc004807700ae1acc0f78ebf1c1602c433786e30d1a1aac132866b08422e4407a8e0b0d6601dc30e861f06aa24440bf817d002203b40c0826704fe0a0c1408dfd0d0a15d45d544218cd60994359807700ae05d407981ef1d7e382c058866f0dc61b3433686e10cc6002430e8a7104c2385c5c98e1b08ca10845404a718cd60994359807700ae05d407981ef1d7e382c05886710dbe1b1433786e30d561a34004861d0c3e0d54488817f02fa004c00880ed0302099c13f828305021a142ce83fc8d0b2aac5488b29009e2182335c1ef1d7e2d440f78ebf169a09945ad86b300ee015c0ba80f31c1602c433786e30d9a002430e862106e221b41d68d990c5a19aa132c6b300ee015c0ba80f303de3afc70580b10cde1b8c355868d059a099434284690b6e15045c8896117311a161668063001201dc000835502fe0044133828308d229c42db80c71536150406e8a8f16022a1a132c2cd1d7e11a42db854116a225845ac41ef8d6601dc02b82650b2602c4336866f0dc21b8c32b868d0d0a07bc5c886b300ee00241aa817f13eb000c033c05700cd07be3428b910d0a2ce434286b300ee015c1328593016219b437086b102ea002453989f5176a187430f859d0b2e07bc4884a738d0a2d424fac0b10cda1b84358861f1592078c1b8827b04fe0b7a342c6b300ee015c1328593016219c436f86a10cde1b8c355868d0cda1b8432b81750d0a27d41aa8b3316c609824fac5e30bd6157400480770c3a187c488817f02fa243c00880ed030216741338aab158209fc14180511522218606e80968d0b178c13285eb0aba164c3598175001201dc02b861d0c3e1a145998b4d04c215344f98ac903c6164413d827f1bed1a1613286b300ee015c2c980b10d0a2d145958861166a26d63168b3c90c30314575468584ca1acc03b80570b26) (ReplayFast.packedGroup 6 0x5be5708ad907e605bc20e81ee82df03540d1807b02ee16e40b7417781aa068c02d869882df016c23485b30b5a0b242a08dee80d701ac0b78b750002057c523416f80d600245c98aff02de3aa41308b6101aa067c59982ab00b601dc2f585e30c42188c2e78555173205dc2a28de709ce2b242b981eb0bad05de1308b610bd6178c31086230b9e15545cc85bb02ed05be5ba8b6115fe035459982ab00b60004523861f02de11bc1258b1d03ca07b42dc8af3018216dc2a082310d3a1b8435882e104fe0a046ff4267859216da0f6c61d1b3d05be57f819f0002291c03b8b9508b611a40b782c912b605340df416f8002291c2348b6101aa016c15580b10ce21b7c3508b4d02de092c703416f8556016c2dc85ad0a82108a035c61d02de366403541d18c3e0d5413340a189ce175a035c06b0d0a074403580090142152c3168b3d0bd6178c31086230b9e15545e185bb0a8a25741b78dec814302845e241d18c4200241d4816f00d607444da81d10bd6178c31086230b9e15543168bc30a8a0ddc6f641d18002057c52f41b1850220720b7c06b03a205bc59d8df5176e06ec2bb416f83a203043108009075a01ac30f816f037606c413c81ed04fe09942738677035201dc1c8838f01aa1cc420e832f0ae60b4419e8ab2865f2d14168c05b1bf106c631083ad01ea06c40f6c3bb15e906c61c78731036207b42ba833f165505be3108009075a05bc19741d1801201ac33b81a900ee18740e88b3b16d22c1c1c780d505a237d45db850708ae105a168cb69160e0e3c0008a5300be18841d682d116a60a5c1aa80d70f6e0d5a0e8c0090c3a07446cb816e882f016c30f80c504f209fc6fc416f8c4200241d6806b0842105c0b74421961e18b458444178c420eb420b81a900ee035402d867708ba02c433886df0d8a18841d680a108ba016c7308bac882f2f1427281ee83a318841d6861d0142365c5b6417d80b608c207ac61f10da3b2c758406b8012188c30f806b059209e413e802303e60a9407a80d91c9603d42f185ed036606dc74a81b30ef503d6004806b059217ac2f18e710c460b2430f827904fa07cc152802304fe05f433b81a900ee074407a8001147228d4322805b071e37e20e8c001147e03d606b8e4a80d7002407a806b167607440d9857683a32d4c0f4805b16d22c1c1c780d51b7901ae07a85e30bda01ac0d981b71d2a19aa035c0f5018603042d985b90b6e15040048677035201dc310861f075a01ac0dd826503a20d541c8841715ea36fc559838f1dca016447486b9083a382220bc355035201dc02d81e908461a9435086d90dbe19d4356826d083a02c406a83bb867e2aba0e8c1bb03a10e4676b8b2c85cf188c150800114760b9c51f406b801201ac59e84e5072103d600480f507760004529815f16fd0eee5a9835516d2187431083ad160e0e3c71b83578c3a187c4708bb709f6238a14bcb5316d2188c30f8a8881eb00241dd80f5052e18746cc814706ad03d630e8d99001200043358d9d029203d21ddc46900121874310861f075a0eec5958b2d15ea0d541c788e109ca39b21ddc4690c3a141c03543a384fe207a173c0010c3e28d45418a2682eb19cc058406b80b6188400483ad0cee06a403b861f02ea0b8c1738355065e0e442728b09071e0354474841d016219bc371868d0d5601ac1408b2304962e121c8c62108410cbe0508b6c85cf01f431083ad16922bdc32d81ee85c7188c30f82a1032e0b8c1aa82e7065e13945848a8315150cbe30e861f11c220741c7828314d90b9e30e861f15f229ec5b6818509ca1f1a171c61d169229dc57b8b57030a0e3c27287ce82eb000430e861f147628fc51a8d9d06aa05d214bc15f01eb18841d48264801300042f1861f0bda002406080b50186067407a8ae115d228c456c807b00b60adc0798e1915e23b1c171827908ba2b5c534827f00760a5c20b80cd152a2b5427c81b31d290a5e21c82f708f1099e2ba8eb081eb099c00080f484cf00241338b3b0aee030c5c68bbd03760e42133c00901862e342c982e71caa01dc0ce80c10c3e099c19781b707760e8c12d8ec705c609e413e827f03c6152459c8ab315ea38ac58883b701e2061401d80cd002e0a5c0414549867e2b145578a650a9a033456443a38bc617ac2ae861f07462ce45958b4106aa15d42a4432f865e099e00480c3171a18840d981bb0d0609341d5826704c90e8e19f83a306aa2ad2004c0090002176a004c00904b61b347148ec7163a00ec599805b01e63aa41308b9300ee187c15e827d03c62e441db854d0b322af407880170c861b8c3618e5a8b33000452380090c3e0af413e802310561662366c61f00120af413e802310560cbc30f8009057a09f401186cd1057039c3dbc467018d1b3607985990d07000452f862d14b10a5e14b86668b33178c2f6814f0989105e73f808686af13941ab833f16790026000800901eb1a0c523400981ea166436680091c322a5c20b43a38c3e0cfc5628ad103620e8a3bdc00114720cfc51746cd81ea07445a6400981ea0022341c24d16e919ae0008a39145e0cfc52340098bc617b400484ce81eb1a0c0798e1901ea178c2f5855d0d9a037c30f866b17262ccc5c882610ef615342ba87b68cd7178c2f5855d01be01841aa866b16762eac5de854d1bda0bc4063466b86aa178c2f5855d0c3e)) (q (ReplayFast.packedGroup 6 0x2a4e30e862a952318dc3154a8f89a612b2545c07500f22a26104828c87df174c29843e587ca007c1f74a87888e11d22e1c56d0b852a0e06e809a950301342248a7b877a0f9a53bc30b064929ce2f9842294e3123c25a4a6d891e0fca534c36f06b9299626c860c94bf18ec18085ce94bb087c19c4a5986161d7e1b883428df71d7c37d860c8ee717c427984b900a60efc1f346fb8df6134426b877314af123425a4a5389f218ca527c3dd08451bee37d8788949715ac3054a478b2215f237dc6fb0ee6290e26a860c947f148425c46fb820601dc03a8125031a1bea51dc523005928e603b807b09db13ec2764a3780ee01ec2774a358c760c041d74387858e0e1a518c63b0c55194e2918652945f123c1c84a2b892a13c2513c2ed1c7d27ce268860c936b049425a495d85b20a2a4adc10b031924962fe862a921f01ec03a843e91d701ec03c88e291d30bd41d4418b80ee01d40e4818a8f2f01ec03c85810f2e1e84471c5170afd238609884b489df120c277400d80b61b247338e131cde00340be48dd80f611742f6486d876e102440c4867836e03943db484d8312020a40fc03701a6103c034481d806e100c40cc3f70f8f0554034477b808a02623a5c50309cd1cc62c584548dc702e405b85b28cff0a040f3867e8dc302540cb46df8062061404246dd8cde0f9a36dc48d082d114614c84508db301840dc80c68dab3b1404246d188720212366c5cd0b9618aa362c0cb0062019a35ec4e302fd1aee1aa81a902f11ae61bf80c68d670b040de882a8d5b160c31546a1837a1a82355c3b307e908c60dc806104611a9633783ea8d430b3c6d5469d8c2a199a34dc1391b6e14fa34cc30d06b11a5e32b81ea85370a6c315469180560fa2346c4a502211a2e09c8ed502f519ae335867887030d4c1c0468583ee08aa228c45101351a0e0d380f1027119fe1548e9704d119f60d381388cef0d4c1c683808ceb1924033467380ce195c6fd826a8ce3390409c466f87820efc2fb466d859e0e22335cdfb0271196e31b8da08cab039423b46538a4200b2327c483079a129a325ce5707ed191e02d8ac88c8b01ec580464385562aea320c05d1c6918fe1568ee48c43116c72d461b8bf236b230cc61f1b8909ae0d0826a8c2f01d4551406d80ae01b2034c05700d105e603b8178810f01d4043426980f209a20bdc07702f505fe03b817e87f301741fc43f780ba0fda041c07501050fd602e83f487fb01741fe43fb80ba0fea09cc0590271107e03d841e810b01d4042426d80f209b2212c07b084914f636f853c8c2b1b7c33e45ed8dc2206229cc6e10a71122e35d848a8bb71b6436e45998db61b522c9c6db0d2d14ee371853a8aef1b8c35e454b8dc61a6a245c6d10915005e32980168a93193c00b453f8c96005a29ec647002d14ee32180168a7318fc00b41ef833e07ba29bc5f91b4d13de2fc861a89eb039426644f38bf614e219ac5ff06690cde2ff83368473018c11c43658c3e0d9225ac5fd096913c630e84f089cf187427944bb8c3a13d225cc5fb0a6d12de2fd853e896717ec29d44238bf614f2210c5fd097510762fe84b6882f17f425943f38bfa12e2199c5ff06650ce62ff8338866317fc19843bb8bf218521d5c5f90c310e8e2fc861686cf187c1b343638c3e0d8a1c8c61d09ed0d5e3008612867b17fc6da432f80c6361a173c00114b10b8e0008a5685a300045274297800228ba132c001145509860008a4684630b3c72541ef80ee03b40c1817883db13f431741eb81a619020e8c58b053d06c615680d5071e0b7a0bbce450d5505be370867f04d503d6370868a8163005c75a86a480d70004521403b818611f2004c001001200ec518824515bd00ee004800100d600ec0048ebf0c4602c407a816f048a08fc14f8b7f1d160d5430e861f16be2e14272881d05022c6a0b7c0f506aa02c401d80091d7e00040b78177047a290a0bbc001147e1874311861f146e0a7c0d8416f8002369207ac0091d7e000451d8245169502c6004824300020904521403b80760024000806b948e09145ba403b8c4201ac1d680091d7e000401d8a53160e0a5c75f8623016208fc14f403b8c4201ac1d680091d7e188c30f816f007605dc11f829f01ea07445878b29050224920bbc1a90c420eb475f86b31c62188c5a48b5b15ee117406a838f047e173c5ac85bb0e96381a01dc00900d618841d6816f03523afc3598e310c460b3423485b30b7205dc0f58355048a08fc132829f03da07bc058803b04622be40678a6c846303540668a7a83df116420e8b0483db01745bd40b181c2178c2f68e7d032a39dc0ad84ca807702c433686e10cc607b457c8b1914f6061401d8285010507b63488df683d72d2457b88eb16a2035402e869882ef0b3423485b30b7203840d48621075a3afc3598e3100c60b8c03e80c7037e0994272865516122eb4778838f01aa01741d18e3a82df3afc000861d0c3e28ec51f8a3505ce0d541c788e911c2293c20d88dd14ba113c46d8401149501ae004800102de0024000806b01e60024121800114be000475f8a3b0c4209041d581d082df090c523406b8486294a004c00900d62b7c000815f146100260358ad900b62ba403d800915c219dc56e83f30c42187c1d68ad503460e3c06a816f1c322bc422e80b10cda1b843588df91dca09fc2c78acb04f5) (ReplayFast.packedGroup 6 0x393c20f84e517bd31161318d6a9887165c620c3710c61113661e8ba104ca02fc059806108ee11140ae8c9d198606bc22d805f05a202fc059847702ba113c62d8075089a0b9c3158061193a018c659805f17ce02fc059847d00aa17344fa8cb8987b0b9c05f80b300c6017c0358c31979e11f260ec5f5178b17a42674bc39786307c2068d4c9787101c1ff8c1c974309945c2c4f9157927d606982ab0f6b17b4556865713e91e1e3c38d71082235ca3c3c40d19911d3e0f486468e03082419546ad85ce2e8223cc2b10f69113605f80b3089a2f1423c455b80c61d3a173c025003217f42fd83ea84cb1c04308879105ce13441328ddf0f0d0996173870104ca1ab4308855a8f07308c2008c1c8ab71e4402f815d0ab6308a356c025003205745f084b1170a0faa173c2e70e0218443c88d7b0f0e15a462242e785ce1c04308879100be1dbc26b86ad0f0630c42008c428f071c0430887910ede135c02f86ad18820b9c012801907ce10e402f8445187a018c02f8c1318862f0c2a387868d5b1c0430887910ede135c173860f8812183a173c7010c221e44132805f0d5a1e0c3b784d705ce30e46b88cc9881e35f23c1c4df0db61ab638086110f2209943c1876f09ae1ab4173c15d05cd1ab630887911afa1ab42b487868f071c043088791154a0f743c1856f188b1c04308860b0f212a9605f80b308ed09961328701198a18443c8855b8ad23112132c05f04ca1c0405f80b300c636642018409154a330465a8cc908fa11dc5c98439088a331c5e187870a9a156c6654d998c22017c0318be30e021e445f58547188b15bc3c38b850f051c06380850a80171b1c7338db71cde002c09c47018c2202fc05d806109a213642698775098e141c538861100c2017c28584d109b2134c2878775038204940b6834d0e0130d662284011869361e28f84f28f2b15a42b787949b0717c42f284ca8e9f017c12947018e0207243a74d8191ba195a6bdc605174d35de05f80b30806101c6bb8d8308ee10e42228bc31b011ab66bd86050d59355631d8b669aa301540d08b2697870edc22c80bf0176150428384e317860ff22adc5c70c55155e2ad85e50aad2a9601280190bfa17ec1f58aa499cf00c45934c71880e35525f0cbe1081e100c6aa4be19a9a10246a842e785ce02fc059847d00c62de402f8bcf8d9a095a34ec1890d392f265e48ce7030e31fa5e4c189030631c25c2c60517092dfe0f28b7e978b009400c85830b020fa25e1ce53083d2f061b78632977b0edc20f47278906129a173c0bf0176017c30e850705cd1c3e387872704121e725ddcbb717c22f2c0c28bde976f2edc5e8818717f12ede0c48183179d2ed610485328d3b021434e81109033160c2184005802a001440c4bb18b0212e25d6c6570c9a0fd25d5c5890c552ea630183a2972301845c884c6903b0ecc40e4b9f9e0e0b82308cb9f0c061844356c0bf017601843568506974f018424684ca973f018430884c6973716cc2ad4b998b2e18ba5c8c0bf0176018428386030d5b125426546118d5a02fc05d8507097e17e45c886110c3a2e563158b93817e02cc23e858308ed1ab630186ad172302fc05983bb0c6e11f2356c05f05ce17e405f80b30c2211f43568476971b0dc43194b8985a6094a539ca7306612e16031851f0ab12dfe15586468c8319040be4b7b87660ffc1fa4b7583ca2dce15c817c96e302e405b85b6885f11241de842e96db13940bf4b6b892e0f142fb474b88521d2a345c1a701e2060c3454b6983820e525b3c61f0c552d8e1e88b618a2e14b25afc1b515652d6e5a585d10af1128e2e884a30a610e8e1a783a296b3065c0ca804901352d5e28f84b896a7158c5a8c5150a5929ee27984b900a629ea5a7c5911c212d3618c811f066d2d2e27d84e89693162c04a82a0968b0dc41ca4b4198162cf66908b3b8806348a59ccd191a4a15d46964b35842e0ce2599c5190bad2cb61898b2b86ee0d62594c60307752c8e2c0862a963b042c1934b1b86160c9a58cc10303312c4628b852e961f123c25d4b09806221b622c886c960f147c2fb4b0584c615ea1adc31306b52c0624184fb1b212bfe12483ae95f317fc315435b82e60d6a57bc4fb09d52bd624a84ba95e715ac3044aef8c060e8e270863907452bb62ce863086b3098c1ac41fb83f607f42fb4aeb8bee07f41b4442588b20edc1fe8e53084914e602d81e50a712b8e22e83b70a9a0ff2570ca2b086d2b7e03d845b0bd9033e06780d517a12b761a48ad7824e0ce256ac0db0522026a568c0e3155d2b2e0db80c684eb0af414781f304e92b262b7860a958f15bc2b5899c958b15942b48561132d2b0626b860c957b018426348e1891a238255dc5170a612ade24184a8956b0b641c946d1819600c40f0847703021b42346c0410d192ace16380c68cf71034252867b00d12ac607580f1189119ee33d8110955f06d40634aad80b2387a555c0eb030e2aa60d386710d1e05e2551c1e7050a3b0a0bbc2a905be05dc7614a9d88c2150c1fb4a9b8102110a54cc57b06d6096c1b142998532036c04d4a97812a066a54ac5150a5d13de1a784f68f4f048c19947a3842e0cc23c4c12b06920cca3bec5910c611bee3c4807b00ee1bec276877c8f430b1c1c44797891e105a37dc61d00f601e43d086fb148e1e8a37dc6fb0f4e17e431b87970c55))) (q (q (ReplayFast.packedGroup 6 0xab435646e580be0cfc615460f80be183a356c1a10de90fc616880870ce602ac5c980bd0176017c1f8862b073a0e22339c0bd0176385400445cb8b9601ec02f8aa5088e183e6178401187d172e03a805f17ae10045ee40b18d0204e202ac0ab010e0b440ae805f083e172461a80630aae172c1a8805f01d6018c02a82f7048e0d2c25b860f182a30cc604854d076601040f286e501622dd2307c05f08021e543878c0687e3296c2008a4885c702f4059834d060d07ae02f8c0108023012055c001010e058c168840308120b8c05586971a1502ae17182d108120004043816300c633e417182d102ba00cc000808701d607ac2048163190602ac1238cf283d70b8c000808702c60b440ae81eb0196034c63c41eb954a10e40b181eb07e114e62dc847c87e3102467f41eb8812320c0f586590cca10240198085030e33aa171c2e302b902ae0f2807501960dd432b8dfb1c4e14e409c83f1015605f2171c0eb0ce500065c282d10c1e0b8c308840708061ab42048001017e02cc0318b9308fa18ac69b8d770b8e1e942a68d848c1f0b4417184070c1d1dbe03084c7017e02ec538850685c70574171810300c2131c52b84f90c221dbc26984d70f211bd606a8aac85c7017c52a82e3017e02cc23e86f50c762e5237ac05f00c6304c05e80bb067e0e24614408780be021c0318a4100d602fc0598c308da3068421786718ce2199a34bc0bf01661a1a043c2d1017e02cc204808701962f846468687889e11da043c15d0066019c168840902ba00cc05f80bd0166018c0308055004619643328be11a56335c0758477087211142278d59191a0edc043877504fe09dc69c43cb83420e960758138873706bc09c42d1874a0b445f083a502ba0b4401980bf016611dc21c844f1916032c03386590cca02140c38cee85a30e9416886f50736350c2088d4487371bd41e5815d074a0e6c05f80b30d2e11da1cdc783017e02ec05980630f0e1a1c2088d3503d61964332833f1ad20e6c3684687817e02ec05980631a661a1c0f5839b0cb219943684ac3888a365453883e68f0f32642088c968f07018466e841119bd1bd60b183ca8d0f018c0308cdd1a660cfc6b242d18d0e017c168869d817e02cc366847c8d2f113c3c3468785ce1a5a33ac40f17390f2e1d2815d0d0e341434e8cfd07962a9437a8d0c8797018466680eb00c633dc0198055004a006463f807501962f2433a8667010a10e41238cf106ea079432c853b0e120f2c0888d09093e0f9a33acc7f019619d234ec15d0d0e0e9434e8bc902ba0e94343869d03020184666806319ee07ac19f865f1c720aac06980b30032025c13f839505bd1bd6207844f1a111a760308ccd01d6018c67b81eb0cb21c2433280d30066044424f869d1a12103c686469d804a00641f38439089e021463f467381a200cc33946878d0e06841d2815d00c2034401980bf016611dc21c8cdf081e3364033844f0cb2319c332842e8d0f0e940ae80d1006602fc0598477172611f421c87830d0e1a7437a4675806619d237ac43901a200cc02f82d100aa18ac36685c70dea103c03386570cb219942178c891936324c155844511ba325237ac033193235142178ec503d51a7608180610bf60b9c5618b9d150a066c07581890d3a0f4437a4687817e02cc23e8b9308ee113c22386870d2f2e742078bae8d0f0344019805f05a2015431586cd0b8e1a1c15c8697081e35bc6c080668d2f0ae406880551af2351446e86968f0702fc0598477074a05740318783190e113c698840f1a691e0e030806319a603ac05f80b308ee10e4019842f0cce390413546879aea103c6bf43a580be01845f9815d183e0e9460181a101d604e43438e390d02017c60180bf016611dc23e85b90f062e4401c804117b2113c6164b918872199402f806117e603ac0318c1100aa10bc5ec844f185a111c5c88c37182e0ed43ba4b918166006404b827f00c6017c608829118320aac06a82e0885f062421747838872199402f806117e6300c07580631822040c05e80550046060454b866b17b2113c2238c2d186e01041da877504ee305a3bac07903d214ea335c039085f033404243a580be0e940b18c38874b0e9426b84d309a22e443c843a580be2fec02f81030eea19ac5ec8a4d05a202cc00c842f0132025c3c1858b0c560e946d1478380be0184268810302cd10be02f806117e603ac0d381390d021c24712866b17b202fc0c0811102f60104616842f186e139461d80bf0176141a335c05f00c22fcc0758bfb034e19ac3c1477589a2018453884c709f218443b7c76f09b21dd23c1c039030e0442226c4b904cb17c41f9415d80be2e84132844d0f062f8c0ae8be697c7017c5f1815d17c92f8e02f840102ba2faa3c1c44d04ca017c3c18c1e97bf018c302855896af2fc42008bf6889b2d5c207844d04ca2e845f0815d19892d5e132844d1a9a2e840ae8cbc95c716045ab444d84ca2f845d08265080610240ae8cc0883f02fc059847c84cb2a9461e8ba102ba09942268c3d1742107c204841f0872117c05f80b300c6018465a8c9f088a113c23e81af198e318c03d803101962f7c5718ccb0b9232ec1558d5102c632ba5efc0cb00f6018c65a80bd00aa008c3618e670cca39bc30b82b104fe09dc65b441f80be10e422f806300aa2f8c2228be9076e2fac2a386210d86) (ReplayFast.packedGroup 6 0x12a22bec57d156e2f5c5018a4711c62db255bcab713c2278c52589d4956f2fac4fc8ab710162edc3ff4ab782162f1426a8ab715e627b25e2cc0913f515f62be88d7119223544608bb711590a3e232828e831f07240c749f9981227e25d0c48309552e4e184836496e70bd45c94b6d981227ba3fbc7f713c10a3e51581bf086e0f14574827104de253423e80e104720d4414749db8392143a4a9c32f04a10a3e12b828f04a9253630085528fef165c4ed47f586e221da3e8c5910b3a26723afc5910b3a27720dfc471037d1b66016831d07e312642fb41bf85ee06fa133c3f1141906fe5158437077a0f1425c8a2b086e0f0c0128c11037e11cc1378bc5018d06fe1498437003e187c5488029026a0ef41e28025146209bc12d841508e6031c13381bf0db2238c3af89c913ce1fd450289890906042c26b84a88ebf105412d88e3086e00a400f81350ebe1f944e081c909f63204674818719591d7e20a825b11c609bc21b8025018e2f443af836b1baa254a36cc25b17d2253412d8bd104b6301a0dfc7d1037e27343fb8a01141a263408583d109ae12b20dfc1bf06d61b62564c9e313aa2b244bb46d99baa202c3ff8ac90fb90fc627d89fa837f09c4137861f06ca06fc2f085e90c56171c2a9823907e2270c36c89da87e32f341f887ef100a1b6627d83711a5d0fc65b9815116d9099e30f8a911462304c20a825b1462300c600826f086e009406383c50786187c12d84150ebe0d8436c83f10bee099c3e187bf0f76145c2b78ba08ebf0d940df8309026e1d7a609c8ad0f82221446088d7039213542884bc596be06cc5e283649823111c1524c0f89f62e32133c25b0392238c30288b504ce231c27d859d1a1d30360e4850c9813120c5a54c0791c618344ac4c0589a21312601c8e31101254e3068802929b251447189408fa31f444a98957128a253449a810b09f60f4465f4a918bf22a4257bc48315ed300647188bc946309bc2388437004a187c51885e108e61ae41b24bfd8b2218ba5fdc1f3084515f6471857c97f30bd415246738ce62682465c6990f9115f62be859111952fde1f0822708452fd62e9832697e7203408589e497e3165c3184bef82162c6a5f6c2010655280e4718a4714052fae5008a0d1496282a5f4c8e30afe27243fa85d316392f9e2b489fe97cb144c2bf4be382160caa5f0c1c917bb0dbc1ca4bdb80021c5a5ecc21b096d2f5e4718a4713ad2f563f0856b0fbd2f4e26984d513312f4626984d511c626625e6c4d309aa268a5dbc4d515e52e862bf860b11ad2e561e88aba9727086c1524b91821612b23aac0010ea92e162b68b6296eb0b242e74b73821607246524b6d821607246554b5b9156238c4564b5789522bc62ea832695d30b242d9435f8afe174c28b835f10e12b9626984d511312b6e46c8a4711ad2b661e78b5295a303440e74ac78b222d6a562c1ab16d92afe2b08ac695530b0456840f181e22aa2426c039109918fe06a863e8c430174310442f807210ba552c1b91c012a2e2af8a948cdb06f43364a5d836e078247fc34714b9114606e84508c2f032c30b471980ee01ec5748ae500f22b6c75f8ad911fe2bc42f585e30e311e9618a83628f3310cc218848f077a0fca3cac54d00091e4600f878788ca10c23c1c4f10bea0da23bdc07700f220823b5c46f0592031a3b4c5190afd1c662a6855d0df51c3638c890f00f601e438685810b0e1c863b48a470ed51c3638687670b061e6c3cc871f80f601e4523470d95161c342c5871e8e1b23ac386471f91d61da238cc90f0e32161c39088eb0e3d0e8e30083a28eeb034c002470f862a0d9237cc3b307f1190614081b0800b001432046f588de06f428346e59ab235742ba8d388da30f4c55d469d87a62a6a34bc56d0ace15c450a46738b2e16444cd460f912225cc08587d88b5f157c2b6856b133d16b64cc8ac5132511fe06b877a85cf123c27842d18bee19bc14bc527005907ae0fc847e82bb18142a940cf83720e22058c1f1047102ae2d680c50b5d021e76a817e810b0c2c2eb40558a9a2dca000c06105a2000402a8085080e1024670408580c2017c5fa840517ed0156030805f0002021c1688055010a058c5f64085881201840b18cce80ab0004168815d02060704042840308120154055819b00c2017c14b80bf0166018c5c9847d0c56171c6348cd519c6155c0c4854d0df102ae201840900c21a5c66d408582ba0004030805f010a2f340c481c105a2040c05f80b303362e4c23e805f00c2018c5f78a2d052e18ac2e38bf70aae151c37c408580020b4402f80610d2e2d5a02ac06105ce2afa000c2d102ba021c00080ab00aa07ac307867305ce058c55284390d3a01f402f867117fa033c04281a717f1021601c807d01d6017c0588665176e0212338c03901d61b42307c67302c603ac031805f0d2e2f6c5e88bd300f61164338860f17a919c6173869c8cd703ac30741eb83d60152307c2ab0d5907ae2228aa480ab02ac000808702c6057407582d1017e02cc02f805503d6068423b8439088e183c5eb81890ce219aa307c0bf016611dc2238439034203ac02f8041080202c4332842f17b9172e2ef83f18bb2133a02ac2d1000202ac2e58055010e058c0ae806300be0fc430784590dca303c19f8c268dcb017c2008c050802017c60d840101d6018c02f86e5181a)) (q (ReplayFast.packedGroup 6 0x28ac44180f0900330f445f44ef8b3a18ba254c3cd0943134c39340f1909e28ac20a84a1095203c4463851709de1fae241808489df18ec708858d0b3a37344fb8d550bb2154a078c41501e2105463f40f186a61fac2418c0909de30f407889ff0c0a0c2c2eb83450a2608b42ac44a9882a32e420a8c87082a12a2250c1bf1456105465d84a1100220a46048954905325446048c691051254660489509003120c4008c1b118d20062418c091002145c60f8cbd0c1920063068c3d18f2200265fc4a30bad128620a84a110a230d446344a18fd6145c60f860d094232f62eb8323894a0c8c55d4cbb9976120c60488bd1837145c2bf85d704b6306a65dc8b3148622ea64ac4d512f932361c4830499170c241b14a0189ae2622427ca2b109e220e3df843708e210d2427c1bf110628ac500810b082a213a500c41506be22da427c9ed0e031c044278c0910a906fe51581bf180927b64f68c09140132263df8b0c918f281460489f0812f036404b488397de220a45aca2b1809220e51588c7180a220c45a84151c2216346aa8c8b0bb217742a948b59456231c6028883082a32dc2544883882a22d42548e110b1a32ec2328437078a220c4a68c891929220e6468882997718dc65cc8c5181222ea463c415118e321e4718e1104b6163464389e706d132de2fd8d54980b119421949e78bd217cc2a948c79456105446384a9116b1efc4f344a9895222d2463c435077a0f141e18415097230f44638605180a183265ac38906cd10fe20a843e996729944bb4a3b896e13cc1f08a3a995f0dac6ee4cad86020ea2655c9c90ade25c2652c4d91115327e26a87d6993b10a43c184f10be217d430c836508460b1c2248277032e022c0118b5e993717cc30c4c99840213ca30dc4e10c35184e30186128f830dac319408b81161f025b6cb6d0651325e0e083969917187c5488c8a992b221c649c4e106ad321e30684d5190d32362c685cf05a63aca645c59d11a5322644c88c50392134c2884c878b3a22fa641cc35109132062c6857898ff30ec7084c798b1a3102634c2090e0218342528aba98cf0f4c4718441050a1b4261fc2011b0d307e305832b064e14ac60f47878f7e1e1a583c605160d30f628c859d0af130ee2c68a5e9873020421f4c379b2613c261ac20914ed1d863b08276986702042204c318616305a617c1c9168930b617b829e98570804169829e98530bdc5db48838b3a220a613c3d31801307e2ea84aa98370c241b44c1981ba026260bc2010649305624e84f0982701f41524c1187a610f2603c61f1521300e1e7843c9803042c578caf109552fde3068a1897d717d41b24bb784360a7a0dfc1bf06d217845db429b8c3e18ec17d829f05420a6c5f4c5e106d12f5e0008758976f187c5db4bd187120d8a5dbc4470d9a0a825bac07700ea256a5adc63d16cd2c5609f84c695e7119423e4adb89be270a55bc34d04a1270e24689c29407165420b84b5077a047401649f989be105a4f7c56b0ade225a4f4c4fb0c65279e238843693c3030c1c449c3888a105a48fc56b0ada268a48cc5fd1525245646b89119182299444a490d89a21834483c0010ec91cf6000873c837f06fc04a8199032e241609f8157098d0a3e06080c3051d23e60818e208fcb0c2c1944025804a1f92465c09503b6065a439c4970059201626c8972900327fc26886050fff13142f8815c8fd7290c4f347e793f6290c4f441d383a6031a3f2c0bf086d1f2608a81988f8303940cb44a9981222f21afcc09118106fe51581bf04b610541af87e50f921f9c3e088e3148e275c40084a912351f9e12d84150f82238c52389ee8f9328ac0df835f04b61f9c3f587c906ee232a3f5c25b0f821faa3f7c60309891fae40289071232120c08584ab07a223e23f3ca2b037e1fbc1af47e584b610543e087e711c61fac3ff8905100a1f923ffc7c10fce105412d88e30fd61f7475d87ff0ed2155c3fe47ff882a096c47184a9082a302448a47eb93821fac438890c8fcf096c3f787ff120e1f9c402c17310411ffe3e087ef0fba3aec43989110ffe202c30585610aae2012488c4150952249c48c860b0ac2155c48f48738c6e1f742e782bd16291fbe48887ef138621c60858e208fbb11b4164828e86bf28ac0df835f0f8315f413e80c5086e1efe1e28af28ec30af45ba457d83fa07cc279435f84b610545ad857d11c60d7c43888b502e61efa2bec873116e1f04254c17309dd0a3e13e802b086d06fe13781bf051e15f412d841509521d843ee8a4712ee260e2b8860a8fbb291c4f14761956e096c20a89e10ed22edc4ee44a995b606fc515828f0afa09c412d8415095227e45238bd10a3e2fdc30684d109ae260c3ee876114052f4630684d713362f162b2860a931b135426b898c93f310544fc8bc50a3e2fdc30684d109ae1f7c4c287631407042c2418a02978b183426b87691339282e26a84d7131d27e64fc8a0a895309c412d84150952291c5f7880a976f147c0ae47af86d618c2254c415144627f4406848302161da451084a909a21ebc28f8bf71407131c09d8605140600b256dc1bf04b6105456d88ad148e22ba56dc41504b606fc1478adb176e291c30684d7112d2ede20a825b15b6183426b889496db17542544a038786280a579c3bd097115f614781bf1456096c20a857c956f11b42d94a03980a) (q (ReplayFast.packedGroup 6 0x193e64d81f507b202ec05e838919bd14f664e84f90c2207d62c38c9b07c207d228ec57301090e7603f8dd7073a14f43c7851d11b2193c46b4a3f85320eba4dfc8af1bc6222a4d3c627075d226e65c889a887f01f421f84ba92d30c2c4d3850e8f1f2b6c4b4878e934f325c1934969873a01fc5158cb909f2143c0e0889b96b202dc64647bf85b216442e0478f8a3a0e746eb807f0a7a21644aa8a0f05b232aa29ec581145614f42fa84bb0f7e1c0623584308a7b0da41b282c70e01147603f839d0a7a1474306898d1416193e3278a2a8a3b33dc6eb851c8eff13e4273453d99ee375c29e851d1966183426c8a2b12f2193e27c8bfc8a7b375c67b89710a3a260c4e7451d8b02146e53d8773097513fe666889a895708d42ac41798b02361a086c581096d01fe1ce807f1bae2b9408688a5113222c432788ba821b01fc6eb8ae50c1901fe1ce807e8143160464c407f9bae269c0bc8a430142261c4fd877f0f0221444d584d3079a0c2c25384ad0886142c21e85d1090a121c086807f08b613fc1928203050a14f42bd85a11cdd028657b80a109522c044d140a193762d2c27d830b014215cc317444189f6142a0bccdd7134e06041a98969135e26443c9878f194a27ac5068cff06160f346c885d70836110425581ab0a3a146c01c810702f2097c29f49698c1a135c4c6896912fa106c4e0830b187a263c192898b0b0230fa4d3c9a7137e25bc53289c6937f28fc4f18ccd1351269e4d389d112e226fc4e6841b0c1a182c205843c99ff26bc65289eb1b12283267eccf70c32321c00e802b07ce12ca679c1950332036404d4ceb8b2216f2380c70104ee336600e802b07cd33060238252996b33dc30c84f2947f183426c896712de33344bb474b844212da0faccf70b0e12e427983d903ea336220fc4d913950e8620f848f147e33621ceccc11b9e17ec2c38d55073a1d2c23e439d99822c3467b8cb50b0e12e427983d90c32337c66a839d074233aa586c587003e02441f08b0c9983161c66083d907c2337c67b84f30c3217d42f483e107b233ca67bc5f30a46321a677ccef127d337e1b283670636337a679c5fb0c3e17dc66a80bb017a0e22652c9eb09062742255c4ab13a12b965728899118a134c4584ae599e22b946524cf1911e135c4544cef89b224b2675c05f00c6095a64ec587193a139a674c57d19bd338e66a83628047008c0ff8273018d337e66f8cd899c314642c7857a91ab15642a982370b65228e45188b9199a235266fc0bd04ed33762b8889299b733541b24cd9990e335618d831d0059334e0ec819b01ae059a586cb0d08a9333e1de8430999b106c5a54ccb8bf6187c18d85230bed332620d8ac6998f08f41dd4a998a32167454c8630998b1f041b24cc38b022a424e0c5911b1a27043be4cc18b0e326e25c8c9b096d322e6458324997b106c21e4cbb84b60d8c1b5877c997303040de8304996b17ec2c38b66969713ec5a585d10afe18cc4e0c25b13812c662e98324851b0ca4146807d163114de270853699570c2c1938397192f040c0e08194991330d442a4c678a3e12ca56dc1db180e06524f9c3bd086925464a8856b0ae226524a8ca170ade26824a6c3dd037e17c44f941bf87ba03c62c384b8804b00940788c6715b610d41e2843308da1efc4a888d7129a06fa078cc6715b603c421a83bd0786322256dcadb01e1322660383f2980b12343ff47ef8b0a2d9a168c60505a1123e29184b8804b123c0788025180a10d41e187ee980b18dc2fe858316cd123e0788025091e1fbe26e87ee804b319c0128c049813090c2ab4bfb841230225e8c371129d27e6607882c914330d4428402581e2319c4508c7f082a238c12d80250922322421b4025882a31fc471825b004a27e41ef83bd086e03140618bd117f522860788c7f12a2319c45089f1140a303c4ac4c898186031465a47e78fce321e1b48dc306c931fe2fe8c698b0635524a8cc6712a231a263cc5d5169531a621a83bd078627cc078444d98d20d9a092c12508992f4618d8bd098d3096c2bf495181e225443064c6785ce03c260dc30b18130ca445a8530980f040c58d4ac98a46084427949f393e6105a3c3c5810f0d28c6291821509e527fe1f983c91575270e30285f692a313444e148cf80a20fa245ac3c902060fca422c60d06161344193810314e11ffe58d860d0206134425a40f19456228445a8583180e03c214dcc35108903c6078829b15911efe2c087be853722d414d861f11051c06380827685371ffc14d88b4918f17845b3429b9456160c14d802508ca11cc21b8d5500561784463837d06c9231e063827706fe0d8a14dc58314620a6a3ffca2b114203c45158415119e145c4638949187a250c2bc858d0ffd231e4638951082a27fa5fdc0c50186109c0168389063a0d8a4ffc5170afe096c4f68cab0c1527b627d863313830dac1b347ff8c0a183426887fe92a326fc30684d912dd233e51580f11382250460789c891930b4c64b48c7938e303c4e848a18b023222441c58315210d7e1e1835e81e303c451585831809176e2ed86c8909f076c0cd47e78bd2154a078cc0701e10d7e27084c4837f232445088cf15b22252078c0f1145606fc441835e8e03148c5fd435f882a27b43f3835f1812283442a87010412183425283ef87de0c92078cc0701e120a663388a481e3) (ReplayFast.packedGroup 6 0x135414d88ac8647375c3f58323104e1dfc45384d5186a21040ed84fb108d1fae6eb88270efe0b4418a88a709aa20443f581db115d229e306877e86471dfc168831b0bd217d451584bb0a06229c191812f0c1a13445d38a02914f28ac27c896905a2209c3bf831510f613540ed8c3f137d21ee16883150efe178441381db032a04840cb8609069a27bc634863b147e3552413cdd7104d21562b78876904f0b44048877f10aa21ec4ff84fb0c1a1354413487b90aa0b44184853c90ab0b4404883150efe229c30684d5181e21ea425c1db187d1e762b688988f33145c5fd477f9bae022a191c3f3033211243cc42d186460b443bf879d138221523cec323091a1e74168877f10960c2c419856f16c222d4193484b8646123443e82d08f3b0b443bf887f10b22704191471d8c0a17dc14bc525052d0c8e168877f19121864191808b05a21dfc54a864f03b630fc52588568c9f08245ac43238efe0b440458cb30c32145c327871d0906175c1918c1e8e3b0c84575884a8c9f1dfc54a82d08957149c25546198c1a022a168c77f0c321c7432785fd0f3a2c0430f89c509a2123452b8417025e0b4447046198c32193e3bf864f0f3a33c44e2c60d0f39238675288be8f831344470479d8efe21fc462877f10fe022c50681310f3a0cda3bfc77f0f81211e5fe8846904f2e344134847987e211a457cc3f115d1fae2c88b108f83375c3e080230fd62d2c26a81db187e292c4e24b4b8c1a1faa453ca43114d27e631d8cac8f831fac4fc87c11bae27fe61a8a43108127e63f5864f0f82290c6eb88a68f831f0451549c1891a21f244ec7c105cd1fae3bf87ea90fb0824414c32b064a040c2e9887d07e51fae045887f0c9e1fac01188bb10a227ec1048517091a306a3f5c08b091a17f443f836905ae204c12d8cb90c0a0b9c4fb89fb0fcf16743df47c18a0a0b5a3cec201091a27fa30cc1310c320cda28ec20f043a00b20fec389059e0b2c2ab408b90fe01fc0fe8a0513b2286404585f5061217cc18d830513e2120c5a5833b11390c1650c84f109f213bc3178a150b1a1f9a045c07f10fe07f44ec8a19140a022c4f88483193a23345a5851d1139022e0fe887f00fe022a146cc0f13e1022e3ce836506d2321c0158a2b092a32e428184bb1566022c21841fd90fe07f442c8ca5186a23120fecca510fe320c4e0828d102e21a428b81fd0bea17a42f983050fd62142182c87f10d213c425d84f9082a30f443287c1060a0d9c16481eb0ab907f643f80230efe2142011c3690c32321c0f5836903fa00ac1b2837f1456125428184bb0046373c218428d9382320c652828d0bc20c242fa853d10fe235c28b88291d1e22ea414c87f11ae13c425d84f9082a27e44144c3f869a28d2146cc83194a21fc1468c3f0efe27ea61fc517187e08241858cbf065130fe43f88bb0eff13ec662428d86ca0dac3bf88d704120a323bfc36904b60d941b588e3082a1dfc31949f998d22ff446c49c190fe32344fc887f194a30fc43f8c83194a323428b8c97090613ec4e04c8d996602462fa85e909e212ec2818505191a02f405b80910862007c679809b032e20560ab881499670b5c65c8a2a9957125c29289c299370c5464d49f993f22142652c3150c320c540918336851b0c2c146863304b613e43c14c9d89f61f043874c9b8c323702641c87f1936320c4584c9b862a193a5c4c341072608b45c44c999096145c3f54b118ad62c4264bc8a1117530fe61a88d69727080455d4b11962216fc14087be912b163444a4b59957612941954b01804e321a575cc3511652a5661a8842812310ac04848b9820622e24e0c6330bae0dac5c948b989ba295a45bc31d190d228e31b861a913f180c26e8dd0913b13ec317489b89f62ff244ac25b0f7d21fe270860306a20eaa43ec3c90a6121e62c887be902b04fc265409181223352409c61f15d6321a048c12101220662400c56d0b791efe28b857a8f1f106c708453d84120c9228dc563152913fe26983d10e4d0e761e48bb080ff01fc27f839d0a7a13fc03f839d145632e428d82d70bea17a425d846b0862007c67984e10996050c1d5451b97520e7227fc51b09fd1c5e06184768c9f0d2c3d3435786921e9a0fac21f096501fe0fa807f06ae146e2c383151969128638486c28743186419843579bae07d403f831519f907d628d861f17520d5c5868cc307420f6432781f5118221fc40a87bf118507d65d48357161a187c66183a107b2193c28d8dd703ea204445688af0f7e21ea0facba906ae2c3430f8cc307420f6432783c90a3607d445b881311721efc43e41f58942146c38b81f48c9f161c674831506d10d5e1ab851b0c9e13fc44f464f86ae146c32784ff1139193e1ab8ba90a3613fc607887886af2ea428d8dd708720d5c27fc3151bae33f2114c12d04520cda1abc4ff111e230445488b3079a106c393880109a227041ab88c289ff10e427f88b7102621f430d86370f7e228a27fc4390c9e13fc456464f8952333444a451b86421e3c5d4851a8c2333cc02681988a370e746eb864f145613e465c861103ea0b5c2f4851b0c4e226c1dd81631ba11e861a883ba8c9f1e84327847495ef1644620464f961a193a1d0cb0d0b0e0e823d0c7a10739193e2c3864e8f43187c66142d786d21e841b242d585ae0b540ba451b99ee146a56dc4f91719)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac014831f0cdd342e15482e49a13113c23f4cff8b1212e267ec1bb1b2d33de00683f719e7003c323c0150c8d176e1de87008b4f176c2d34cf18b02297a677c627053d33a62c2829e8b370d344fc41ed8b3607b266fc4f1097611ac1de86b919b52e7e0698b9f00d132fe1a58cbe99a7237c0168117066533362928558997f160410f8ac91b3613cc19a83c100a2045c0164cb98be213c425d83c50e0132ce1a08345035a04e236bc5f50bd21322280c50102f6389436b4cad84b61a6255bc3010c7605e42e784690b6e0b3455b43a387460d3c4a947bf8a2e1efc2974c9d85f618ec1d64c978c3a2be2641c5851aa92f5e0308cda8eeb0aac3ba486790ce13125acc3b5008614fa3b9c03301da060c068817b0ee601a2580c1af07492af622f8b7a82271a04384811294f70b140634a4f88b20edc1fa474181da067c0bd47138a120694568467b806619ea325c0e1116905ae06980688033180c0b584d100322f5c48384d50c961c4c3a08c070edd192e0b584d10bcf2b6c55e416b8c1a05aa0b6c46103ca192a00cc01902d7180c483401980322f6c2f387fe8033293c030805f02da018402f80210032076c09a834d02d505b61a6816c949f180c4864a3186260db41a047bf8f7e080412d829e9407161431d82fb0b9d209e28f8063104d27d62c48265084527360de866d1aaa0e2a4e2c0950e6126362c48bd892ef161c527484d819a213243ec5891461002e02c800a8f8f1f1c1fa464b8a9a192c02a42f985f20bac06347878436361a3aac05107cd1d2e0728e4a891f26344bb84d9139904562c08115043e0d2c4df412596aa23ba08ac48f0b0204541ee8124822b0454483857d8eaa183208ac5810afa12e429085f30be22b2424783e1005a0454580415d8b52057236ec5e70bd204022bec48f07c2160456483d9005a0454227819887c316041f0874a891f160456485fb091e086c17b8c29096e13cc15285eb0be61794290804d01121b74501802113ea15f206bc0d70135154629083db097114d625b84f30a420f9a25fc58107c61d2a247cdd70046160425f848f0e962b8c25b84b90a4215443c382010a691e1e31d8b588ee7389432c45518b0212fc3a584b7060212e429082010046123c29acc97193a320c43e44c38aa217da25fccad1972080464b8581195a008c65c853514f61dcc2fd8cb3070600246e38211063e17dc10083c910fa1e1c26184bf040222d466981030c1a12b44e24cb98bf616046c384f30bd617cc2f285230dba0134023805104a6066c11c81d91c5d32ce31d88bd03ba03740cb4cad8b021dcc0118301195a080429a8c9714f612ec43e4cad86063a042c085fb09e617ac2f985e50dba01440cc4ca588ca11da43ec60d10f927d666a89f4993b29dc5ed4c9981c2095a64bca7715c932361c381b5032d27d62ca89f50059322607d8198990727fc0164c1f816e38ba60dc497078d2c0609d8100952b0a8c15282ed04f91d660da82d68eab1d5400084d50eb10fc630283f090fb204443e8a9516020dbc4f44bfb8b0213ca5fbc1bd06c91e1e2c087730f0e0e425b8c0b50e2d2d6645e8b710b9d21f6484887d0e4e244a5a5c31506652c46131882092070ef401648ef91de23cc26b890291df135447742698aea09a2580c8c516aa245a575cdf300112a5645d8b55122528fe16785b6940736c423b4a01893204024ffc49d09e21c0425d49f5913a04744eac1010296065245ec8bd0b9d27164848b55116122be1b888ae93830dbc186835891df136447744bd897a12fc0fb49bf89e617cc198496989e617cc2908523066e046e08d802c91c320cc26a882e91bf0c5c18c802c918720f442c84d3109122f62348476916b119c23b48b380b627d2456c2cd047115f62be88ac915f0ddc47648ad9c5e09f2454cb4d066e0c5c01648a7924e1674491489d8b2a00b408e84b4902320444aa487d921224041e688fc90f7048c19c485390a624e44a484d312a9214e67784d709aa24ba423c37711bd21064a784fb12a903e607c80fb0bed209e300855883a707640e948119276253c4a484a9127120161b78bf08fd702240cb47c1837a0e2235cc37d0d711e7630285548f3302dc05a83888eff219410488d286471e7446c43058ac62882168c34714690a6e28e8330812321ac10488d880ff0dc455a4023914e0a6c03f802310fe281404887c1051b301445e4091914e0a6c03f802310fe281450089c880470a6c43f807f0046286404884d51bae2752048c07f10fe0a6c5fb80239bae008a045c5190af5008e011829b00fe183426a8804804701fc14d887f0116024401185f50be60c6c146829b00fe21fc182402381220a6c43f807f0116008c146c9f109f633344d98c7f17fa286a048c29b10fe01fc4ac828d06e202444f489f0851b0a6c43f807f12b2022c44e828c85370a6c168831506463224460432385a217d4191877f0c1a21fc14d82d1062a23142fa832310b20c243cc432386460a6c3f58c351932210a3f5c323186a0b442fa84bb082a17a428b829b0be615e461e858d0aa6214a191c51705360b4418a830911520c8c74788b286470a6c16883150a2e17d404884bb03b6105461f85790b22230a14dc2d10bea0a6c191877f89a226d2191c60d10f60c8c43f886905360b442fa887c8c33183446b429b86460b4418a808b0c32) (ReplayFast.packedGroup 6 0x37ec0dcc19d037237146234df58cae37e46fa486d855e21b26fccc631bde034c6fc8f029bdb06f40db8ded189537f62308c5a9bf3102462d4df59bc62f2a6f9c62d18c137be6f38c529bdb379c0608deb98a637a65e58c57071e0ab40688d8d189a0b7c13f828118a207e60fc82769bcf090462a486d8b760b923e3c409015e029415383b710da15040588c4d006a1f1a436c0a510da00d46e74de3848a31526efc2bf05821886627854b867e315a105c20b086303845e5420b83ce080462d8c630a82032405c8035081201a4436865918ba039c2a58c530502082c31083bd088a10c233bc2a905020b7c33b8ec29bbb10246314dd181ca312a6e7cc55047a31326e6c6a31b6e371655881389b87092c6264dbf8026005409c8e0302f936f622284768d931b1c3648db71c2604e4008817c9b6b068c15685ec8293052462a42b185560ac46298e4718a136860d08da09b5b130462f4dab8a8e318a0afc15f18a9369e6298da5849a3152170c28105c1368e2a1857508491d3e03c874e9b4313046234d9f8a9a118473386cf07ee005402a4d9d98b2333e2228cce9b33017c07086a09b2f01dc624424b849631526c9c33f188d36466be8c549b1b08f462a4d898982361662f840518c5360662a8d7f829a05445e5840718bd35f66be8149189535f60cf8c489af7015462d466b8b0a0bdc33548e586e20ddc47248e786e2239a6bbc0b104b135ae4a487d30216221a5d9cbc7175e153459f4b4380a60fb209ac05102692cde59b85450a8e2eca59bcb430a862cda44fc071145114ae29589728a3b18dc44f43358a3a0cd267ec02b07d5331e24689c29947106c4714b738b122dca61fc2f70b9d2f265e48ca2973b16042e74b0b8a3e18042ac8cc71b0d1886626852b18b105c6310817115892c0e30183aa9477161c51d4a91842e21ea533c585152109961ee826512ed1e6624d84ba8da7148c10a89768cd7085c14f431186220414193461785223a2227acec50c2d132632686d2891701b40aac155149d07665a888d2802f122c00b407183b2132403884f50bfa17ec1f583bd170e09340af8245029a2ebc5dc8b6f16162cfc566807b08b219aa27ac1d909ea2e941ff8bae899333f46bb84c903b21e642068ba48f3333f46bb84c909eb07642fc85fd174a1294305897a89931e646b584d10bb2177c533814909ea1322533c5fd0bf60f9422784390792299c2038b9d16062a1432c8665085d299e2fe85fb07ca113c081819b0bf217fc61f8ae51ae6299c26a87d49ae725c408587d6973b17ec2fe806d00ce101c0658b9d1ae62a126bbc1d9170d35ce22783e49ad707646b54d6f889e38b26b5c03314b535a611c824e9acb06b41d24cfd83b2296a61fc5f90bfa17fc4bd889902161f82433c02507211e660ec879890b71fec08589d08f3317f42fc879909a2040c4338c3f1616214c6b48d650bb2189431485df19fa216c09e8b6f0b9e13241c786a1172d33f66b28cfd018d35a6312862905e22dbc2e7838f1ad1219e312862910ce0bc46b585cf028e0b341678acd167e0cfc5cb48679aca17642ef88669ad7189431482f10b9e0b341678b3f04ae2e5c19f8149159935a61678b96971327645e98a048f3317e42fe8b890f32214a208c4d708211e663cc8371172d2e260ef8c3e939326245e9897283b335bc0ec807301ca30fc2fc85fd10a617fc5c48ae483b313446b781d9139233f62ec85df1aed272626885d90bbe272467e813d0a0a132267ec5fd09a235942ec85e10c4a18a42ef80c705e2173c16482cf06c6131447784f91af127262ec85df099633f4262485b827a35a46b5824d02d1104626c89c883b335bc0ec84050822293426885d90bbe132c0a68b7883b3040c2fc85fd0bfe25ec44c810b0fc235cc0ec885a9ae713442ec85df1ae635de23384c49ae717e42fe84d11aca178431286291ae635f417888b50b9e0b2416789a306c62d2447e8b2d118535ce26885d90bbe13126b7c4d1020617ec2ec85f90bfe177c6b98d6f1aee269444c89990b5e042c3f08d7b09f213126bdc4d10bb2177c26284d11aca17742ec8d7b1afa11bc2a94d7d83a606526bdc5f90bba178411b879d05920b3c1b188fd1af30ddc3194d779ae635bc2fd85f909a628142fc8d758ada283a6b7c5fb0bf217f46b74d738bf617f46ba8d730ade15c44eb4d758bf6135c26a89890ad6263a6b9c5fb0bfa35c64b9856b12f135be4ec89e50ada25ea6b5c5d90bbe06dc0d984c897130c2c1b88a7704022e226b4c5d90bbe04f426481b702cd35962ec85df00c2132a3a5c5ab0e9535261bb863099af34ac66b833f1a9132be1a389f891d30d3c47447a5853e32bc3d2408981120a926acc51701091efe16987be9aa309c41b44691803a1a426a6c20916a9351e10d8d458b1213ca6a1c3dd082d34e618783269a3b0ad415882a91a390b7e16f837481af011406b4aeb95d60ef40044d3780a2105a672c5910af51e1e2c4878698fb161c25b4ad385921d2a535cd470a8e347a473c37711cd1e56230879494cf29ac569818914cd29ae0c3818314d531be6378187030631f2637cc6f03123392651cc5b1952061465140838062020a69ac1bd07150b7e78382de9a670edc22c83f69a6300c40344ccf88ca333a687c01b1a1d34be03c807718d505de0f3828102ed343e01483e88cdf)) (q (ReplayFast.packedGroup 6 0x318462e8399070205c202acc5b08c20404627854d00b6311c0d3807700b2082c73c809d1c261b2c02a4101804e04040b781f918a60afc11c416f820205bc02d8c47034e01dc62d820b02ee319462a824518c62f2c2a1896082ef040401388ac82df316c0138461115a3192080c05b020205dc165817f00b6311c0d38c5b01d200840d8846918c6031c18180e10cae05bc5e5417f80b61b0c080417798c6016c01081b102020b340bb8457018e039407380e11bd6312a0bbc05b02020b34361854100b6311c0d3807718b6082c62a824512c22f2a080c6dd13ce154c2f8810081ff0b041638c5318a207e43a740b99bce313a02dcc5b017203fc63282cd189e0b2462881e90416016c6d5817c80b702e407f8c65059a313c02d8c49059e315c1648c5106aa0b0c62981f905ca031403b820b01d200a434f86cf1c4a298c73740ff82ee1a7c05c80ff18a60afc62782bd077105de62480b901fe314c1608c57057a31441aa82bf189e07a417280c5041603a401487ed1c4a09b40bf85750d6d03fe62d80ff189e05dc5e58057189202e41658c5703f20b9403b820b08c239e471c8431071e130e0a48c4a886307e44368c6282ef312405c80ff189e0b2c62b82c518a20d5462b815f18960e3c0fc8177047e313207fc1f901fe318423182e500b6312403b820b0a9d0156261805481ff37f402d81f905ca02e46248077041639e471c8e130862315c07f8bcb02be312c31f85bb18c503fe172805b189201dc1058e6f18b603fc6cf4431858e0ee662881e91af50b9605c80b71892082c01080a30356067c0d48c611896315c350815f059631945e58c4f18b61e5407fc4071b5902e601081b10172031c6e880ff18ca37f4624819f0772313c02d8c4900ee082c01081b10172031c064817504be10c462e82e518ae03a401486bd0715130e00a83fc8863316c07f8c650772313c2a6843081ff02e41728c5701fe00a45308a3f0b66150462d843118ba16d440c89cc886300840d880b9018e03241728c570772313c624820b01d211642188c610986067c6e844c39b1233da218c05b00ee06ac0ba825f0cf909a67338a4e817309a42188c5108ae02e41728c570772313c624820b0462119c62d8c6518c215340d5874e84d30ee46278c4901fe1b0c632846708ca316c630839118ba153427284c317960344625814b18be101c1348980898731940af8c4b01aa314c124800b189910c66c88465189201dc10584570772313c02d817504be10c46328e6f1cce03a40138c5d04fa0d4c5628c6118b615341db8d8907ed10c6074802708de11b4630843118b90b9662480fd01d2009c1b5864705ca097c261846f08da1a8c63044c385ca097c32386c318920dac1dc8c4f01fa009c2db854118b6130c0d4820b01d200a41aa874f14c705fc22c86b789c610dc62e45b78b6e191a351cc5d158a0d5426145b589e210da172c0fd0c8e31240d4807704160ee4627805b0d8605d401081b108ae031c6e28c610d6e1a8c1b5802701ca20ac6258c53071e0b942dc85b50a8211e426146c3804206c40648e4a8c8f00840d88c650c8e032406384671be5130e2618c508c8f319462481a90772313c02d8077041637f42a7ce6f1cce316c2a6864707f9130e1b2827c8773316c5308a6301fe03f40138239098631942a08c490772378c5e5846101d2009c232846718ba318463183b709ca10241fb8da30d8631447128431958a0d4c13e43b9804206c40638431004206c406380c901fe03f401382391892082c5308a6309863194230854100ee318c2048d9107710c0e0708bcb08123c0a105ca7b041631941578dee841711a453d82a70042009c0d880c70a9e09f462882a918a60c0c1058dce86070c0c2d8454f854e008453d80290036009c5318a6119aa126411c84c38a9e130a53dcc4f00420ac615c8c65036211a4158467d958a0d4c1c5400b989e079462d80550d461a9c6db86cb08c215341fe83fb002619f40058c608cfb0e6c623814f1b09192e1618e4a8a73034403442698b1a155a0d9c2b504d1002e6d38c6318b619f4632854308c2017c23380e10362031c153853918be192c0af8c4b1b420b4c06a81b30802316422284c118ba311c1db800b07f919f602f846701c206c4063853918be057c6258da118b60b341648c4f18a2151c23c84c10cf914e6070846718b6057c625805f0362318c20280c71b4a314c06a81b31b320b341648c57189e31441c7854708f21b3c35a85391a1506ce6318c5b18ca150c629805f01c206c406382a7036629ec11f823718a20a746268281106d06ce6318c5b18ca150c230815f1896314c06a8c4f049633dc12881a1029a311a0d8c1b118a606cc6d28bca8cfb373462341b98a8e316a0d8c1b1189e06cc5e5824b05a609440af8c4b01aa0aac02d819d029a311c0dc8c4900ee37d473741b99c8219f20d9cc630362313c0dc80d1189606cc0da8dec837337d40d88c4f033a316c2a3840919ee0adc62b81b91be23c0a33ecc49156219f26fcc1fb04f937d66fa8dc518c137d60d88c4f037606f46f6c54b188d1af621b83530d79371622f8c5a836306c46f741f981aa034c625815f179506c60608c55048a08f45e58c4d1bf2197c71c8dc518ae37b462381b3189619040d88c5104fe07e26f6cc55048a37b46308df51bf62ac41cd4dc59bea) (ReplayFast.packedGroup 6 0x3622a5c0751a5d14be2f185eb0ab202aa06ec0dd1add13262c28a948987162461444799aee095a237c04f1bb1115e0eb83a681070a0c0414431808e34242278e8304360fa41f283bf13690fee09580ae87f315844cd4381870224521d5c56706e90e0630184e107010e3e19f802287030eac1c7838111090fde17f81dd075d0e3e488838e85630ac450143b98bf62c8a1ccc1f300dd0e3e5d488d687030dc45c688c1072a14241a88618832b040c0ca43758b2e16f219fc58b16cd0cd62fd8baa804311a4010430587922a6a181c58905ea2eda172c26b065e0d8a170c05319fa08aa164c2c91442167451142c98b22165c50f42c580ea015c0658ce6857f181426542b188d227e451a80e500410aae27083aa84db34641aa8d1e84d70b2c11c424b891a295c0a184ca848b14241ca420b963214ba0fcc3d1095907c62ce808a83d311bc2d941b988de28fa0d8c637187d06be02886a482ff117c28483f50992136a0bec0ed0cf505de1318ce081f703ec4394171869604ac25a85f50922124c19a416f8b0a2462024c0491831036606c80490131001e003869702de15bc2b48a1282df1a5c50d85290d2e0c120b5c02b04f5057e1a5887a829312cc2f98336820314942a940ff8b160a92074c46b1595038e31383a88193039c26640b9861a082458882631512061c19440b3891a350a057c4df14ad029e2c48422813b0f2420a89c480db0a941e48b9280b7162c01140558c4e00d64308454805f187c4924021859e2aba00ac44913e5003e06a80fe801b0b0c2e483068017111c3c88a82800f16b455f85af1349001602689028007001c6278de7000e313c0058bcb000a02bc00180c918a60aa46288c5b18c60cbc3e3854118ba20746ce4007800a000c05982b0800b001c62d8005188e000c005846108be0394632805b18c1001e010800f189e365c0068c53000603240058bcb00ae2c9c0178037006a001c62c400f800a311c0018d97002a003a010c003000a311c00ac1a11ba1003e0078c53000a311c00588b31795003e6cb800d800a311c00180e318960684064800b1796015c3da4007989a07c400180b70166002c5e58021047215044818c5d18b6191463140058006039c62d8c53000e313c155800d0cae193471380051b5605f400a83f8800b003432b8c53000e313c155800b1796101c62f8dab09820014630400d80162f2c00180c91b023c0a003cc5b000603240058bcb000e195c6ee8f02800f314c00180c900162f2c3268c551afe08f45278c4d18ba0dd404e85410df23672002c45f0c9a000c064800b1796015c1fe800f01ca029c2f6400398b6000c05680068007002c5e5800303f201b462782ab1b5600146314007801a018402a845908be31740038c6080ab000c0368c4f055607e402a400788ce002c5e581b11c7a001c20180e8800f000c0368c4f0556002c5e581f90f2a319463182c90a8e314423c86a71c4e1b2c32b83f9000e05aa006c00300da313c155800b179607e46238c55017215040068c6518c6001422f8c6100b60cfc62b86a102c6360c5ef400d800601b462782ab03f2003205cc00300da313c15581f901723194006c461001902e6623800300da313c155800b179606c463184690a8e102437d87750c8a190c62e8c6100b602e462884791c4e195c40f80e99b7a316205cc75d15a501b603682c518a20b34632800303f2002c5e58c630b763634626867f017215d435a8c5d0c92333c40f8c5880db018c0d88e3d18ba316c03181b100da1edc630406d80c6318c001800b179606c4063846918ca150c157864500da315205cc2a905c101b66be81af188d000e6298c63017206e40058bcb00da01840318003189e316c2048c55048e31340f2803500d2195c3268e2702fa02bc1fd406d81720404632800b179606c415c806d018e03a462d8461000901b615c800b1796115c0368c5b000b1024002406d80162f2c0368002820306c404340ff855e39ba005cda701c2057c625805f0362316c07f800b18ca11a406382cd05920b3c6278c5118ae11e436786b50c82370a005c24b189a378c00540ff81c2318c02f81b10a8e150c6278c65059a392a053c1a51895027632b86a9013a315c11e8c4d0cbe38e41978c5101ca1904625409d816e08f462680c9036208e419781e30cee3142036c0d10985000e62381f918a606c403280e918b6102405380a3014a000c630882b00c6313c2a38dbf0d920fda001cc4700ca03a462d8409014e000c04e83fb00c6151c627400388121b1c3658db70cc20e6c001806c81d32f2c0688c4b0292311c0fc8ddf18a502760d880c903f2314c3258c65018e316c232809d076e317204ec4091539021e073864a80b7312c5e5805b0362021c161882a80b7016c0d88063013a313a043cc4b1796314c0748c4f010e016c6f4408798962f2c0d8805b010d03a602d81b1013b0cfc62b808787160d4c5588c49015a1bd4271808704d5016e16682cf0c4100860108c48801b153400640559b5600360068cf307f9008604e8c5700aa00840d8805b0052006c1c58cd5140102760808c4f00b6364a02ac05518ca0404627805b188e0b3c2a540558202313c02d8c47034e316c105854d08c2015419f80ff18ad015662d8101189e153402d8c4701d200840d88055019207e40638c53067e119c2328c5718aa))) (q (q (ReplayFast.packedGroup 6 0xefc64d47b381f6270a1f9c3f306851b0e35c88ac87e718344e48789180a22421dfc315068e1e8a1a1c3430c16001c36183bf07e60c8a361c93111220fce1b8830b12050d0e1a18931077e182a1a1c31306860dc41f9860b17aa15ac6ea898e87e70dc44cb8763156a20d21a1c34307e6182c2b583bf06e21b0c42289848d870dc42b589e9131d0fce1a1860b122a35c21a1c9310686224418583710c16240c003434392620dc44cb8ab50b6e20d21a0c37713d10c4e0b8899111fa0ddc4f48633056e261a173cc9512dd05ce52f85830ca905c60b8817305ce0c4c1a08343121a1a943c4888d186a0d34158883086870ddc4c489e9121a25fa1a0c8f511e61e244378c35103605bc47883f313d10c4e0b8895102e60b9c3ec87890f760d341588c350f650b9e306873d13920c4c1bb84d10d860d0c1a08ea50c6618c409b822d05ce25d2361c31306ee134426a834306823a943198631026e08b44c582e789f21b0a0b9c95111ae249430684d10f8a0c4c0b98961126105ce4df8a53072a072474e817305ce25f24dfc7d7072a142431947c591b61f146ea88f2936b327c3ea49618c16158446f893292a305c44258dd7124b235c492895112c2214c306496192c225c431984f909f628ac4b749698b0a30b24b0c6330c1a135426884f9062628c41a18ea50c6208b409b86c3131525463988972924b1cf4306490d86ee211631984f905cd179e1bb85e682e305c447e89a513320ddc2f3898715ea10545a789a28bcf27a44c84171921a05c44a8860b0bce24941918bd50ad61a94422898492a3375c4864171921a18342688170921b24344d288fd1a9216444d14925924a265c5e2899306ee0c4c48149258bce182a48fc3770ced243630585e71ae2243448ac56b1223282c306490d86ee265c3be8794878716441e149078a2e268a481c60d11df134446fc63309f20d041a18631045a04dc361c58d0d85235e1b8837711b523264498c35106d23061a682b087e70dac2cd422396aa23f2109cc351131017e1f9805f092612441118213005919be33783e88bcf179c47e40f994862622000c00101f11d3e000874e8ed700043b546d980021b6224ec00109391b2600086c888df0004237469780021a5a072c00101c900860008020856300041584171800205c2074c00101d103ee00080fa852f000414b471d80021c72459c0011c7900160008004810f000404346538002194a3a5c0010e9522b60008ce285f3000417c48a98002337a44ec001197d22160008cd283a700040e94873800225a2436c00112051ae600086b890c3000444e482b8002237a413c0011151207e0008cd4903b000466d4819800228ea3f5c00116bd1efe0008e4c8f070004559476f80022aa23b2c001144d1a8600086a08d67000435942f380020bca063c001018d00b6000802c8b2b00042ca4763862a0d2c3d1475d94ee2c6c100810301fe232454b475b812a0662398c7310c191cf647788fc8e632f4c4c447078412082a2f3c8f50ad623ea2bec5ff1b15156e2c5809505450f0e3df85be877f24dc2b58938836316140d843bb97d612ea06dc0db060d0cde26f8a708537000414d42e385a60d341d3424784e2025412383bf07861cc2123c001191200b2112c0010f0613c4138849c82370f5c20b4019800204b408d4001800200641a7801915de000205dc3b307a9006600c890680c708942c489be803300642be40618b06249200cc4df00321dba02fc3370bea0fca000c0bb0002017c1a8876480bf02ec2ad83bb01760b8c02f8061048e2fec30684d11b05017e000875b0002018c02f8a770402082412982f70e0d156e1a58bda85c700043b182e314961d6a0b3c4df02cd0b8e05d834b17b630c405d860b00021d8c031805f0aca094c3ae878705c50eee618855a81ff025407f40bf814601a200cc12b003102f609883f30bea0cca05dc0bb0bce1cf205dc90d017a02ec1c4873d000202fc031875b06e2209c40c87ea817f018c05f80010ec60dc431b87eb0776180440cca6b0eb902fe2dc80bf00021d742af87ea817f02fc05e80630c022e6a3f5c06300c2335a3e3c5811b35163e2c785bc83bb07743f5478989be1e223dbcd7513211ed61a68de08f1304ac3c485f509691b662388a7e88df17ec30f8ccb0db103e62fe80f9095e11ba3cccebb053d1e564a88a19123e288a3c8c9f109f628123bac5871b0d1dce03a807b18e51d3e2ca83f28e830f4c22146dd940a286c50c8ac713e11b3e02e84611cd11b26072841c893b127424d802c8a9b3444686854d19f11b0e6d4879c807702d401d46bd804a28ba35bc4d709aa20ca033c03301a2019a35ac6191ca6293a354c103015d1a9e234847c8d4b05cc74e46a384360bdc086869f81ba0a9234bc20d043200b2191c9ef064519fe1e684d3095a14440c484428cfb28242778a0c8cef18cc15bc4f914550ace15b82b31a31006600c8ba68cbf060c5ee464b84360432324c36f1d3107ee2f485e10bde17d46fc406f8be617a42f785f503f63aec037855481cb0464094802c804303940104647833e1dca322c5fd198d190e21587988c83034c78146218b022ada30cc459177905be31d816e8a6f0d4429b41018c0a0402006c0e7001916de1a58a908b6b032c69845ad85f633a22bac6051999153e2368ae88323060c3a040d98322) (ReplayFast.packedGroup 6 0x1604564855101c9028620f80170bfa047c3038125014204540b8824519060c2c240813a8143005c0508017083e047c122849308310496092828d024a107c08f83f90ac223041a143f9918204ea122c11f07f2265209dc98b126609143064125802e0494050c5810aa212fc564860d005a134409d8a771b060282092c1250ac2107c00b899509270c2c240cb3309021ffa092c41f002e047c4cd88370fb60c2c20c8581024a25ac30684d1064e040c53889811206106c1e48c32824b047c20f81250831107e08f84930ad2107a249cc05002d04964a6801681f3047c532888c802f047c3038017024a03e419184b3037e086c5f783f3091e0b4c17a84930aca268449b87d11881124e08f8eb31265123e2c4848e81f3049408f860701f2124c4ba8561022a25ca249c607022a047c30384930ac21cc2249ca43131503e600b8125023e03e44ba856112e60a362c286a281f3005c2c28125023e25842b082f7051a03e2247c0ff054a023c29a428d97b2086c34f4017851a008c00b407f933a20dc03f8932883323244c940178c1a181c57281250c1a134408f860711c2123c4da8961186a0c2c28c856513922ccc1938b1d01de04244bc87530eae29dc100820317f6360c09b813b068a20642a289670af2106c20c8016883f299445f43f38fb615943ef42e791a2159447b428d823e181c09281710c1a2384572873d091e0a344e08853109606fc50584d50aca262a146c2630c0e2b9418589b512c20d6458e85650a320db44bc857b0266214a0dfc9750aca25e2099c58d19e1049608f8569083e183208fc2e7023e1e1c092828d023e181c1918171026618143e287b30b1a080453b8c4107e504ce146811f0c0e0c8c0928171140631fc2c685a90caa1ebc64e411f823e375c092411f837e1834268828d0c0e04cc1918125023e187c28f8605091a19146e58ccb063a0f8c1ed802c837f0a3409981250c0e0c8c30684d109260a3409981250c0e0c8c0df83c90f7630140924133826605e410f8133051a04940bc820115c60f8c2c085510a3e29dc1c0880f165a1814246846f10dd04ce146860702e2187c09280230c1a134425a83430faa0c54322852702650d0e498837106851f5614687d50fb209165c6837104891f664198c35111d1f564128c3507e50d0e3ec8343131112d6146860702e2204c2cd411f8a3e087c0a483e307b6209c415811f046a07fc6c7879c837f147c0df428d851a1e1c14681250a3e06fc25a85710c1a102c26c87d482bf087c0af47f9829223fc1c283db062e047a3eac857135a375c54d87f88f8b18143d9820d020203923d9c2f70b0a0a7c15282711bae137c327847f04960962327c4df1061039607280ae89af0944129816502b2295a25ac28d024a05e424684df096a16042a8811911110a3614682e787f60492146c1250ade183426c828c824b193c3c3864f09ae087c0af84d705ce0494327851f03ea087c6c3858712ce0f243e2882e89af0b9c092888b18620b9c092888b0616193c6338d870792161c26b8967105e183454d87b31369135e1e4888b09ae20ba3e2ca9b0fa9135e4b3860d064e2a6c22189b5020601f44274125824a0b9c2b88a65139d0b9e26b864f043e2b0426b864f18ce361c2c38cd91b8e0d2c1e48331067217d4081805110da12ec2568ba105cd1dd610f87748f67181c247885311c2008c622873c89af1834327860709ae2b946188c671b0e161c1e48af10206184226bc60d0c9e181c5728c3109ae135463383c91ae62bc2092c64f02f2087c306812509a2181c4298ae5061623ea092c64f0b0217ec6aa864f02f2087c306864f0c0e05e4100812515c9193e32787b30c1a181c42a89c90ae2135c3e289d690ab181c2b783230f8b17fc10b8763069619ac03783308f67193c303860d0f661f14191857109ae275a3e2c7b309a223043e2837110aa0dc426888aa8f8b250426b89308f671ecc30387c515c91ece303856f06462304429464f8c0e193c3d981710ade104430648df965a246a3d9c34b0bfe187c18a833d1696083c10e8297822e0a5c3d9464f91de0dac30684d10c9e237c42ac8551121237e268836b1157135c45588558616237a327c6070ade193c19181711027181431d87b50d7221542f885f30bba204a477c6070c1a25bc191859b0c9e224449887c586160dc4477464f8c0e2b94268830b11f61f14412864f126925be268856f0ae2135c45589d70616166c47d87c48aab0a5c2aa48fb86e2237a468c9210ad223ea41dc5690aca20ea44bc3d901e120662c38818896712cc2b28cdc8967225c2b488d08293087c0a444938966105c248849311130884108802c896712cc2f88416829312cc0a485210a46047a353c6e30d4d1eee407888915361eea4b0c98b12a3290c4ba441f89ae107a492c701004924565b881e09207154425c85f10a461b2247ac4b709e60f8c32948f38c760ee2478c02d0ca60f645d84819896e0f6440c48ad89be02ca446c56f17cd220624e839081c718ec07185ce90ab16a42a94845809a066a41ac271053d04ce2f88525096a047e099811e906320c425a841707ae0392418c4910b2a03941ef8420903734dc25a47c5925a15bc4a0456b80a633021f9c8551101047e08f802c8687375449843238c160fcc1898343077e0c8c185856b122a25e43548326877f)) (q (ReplayFast.packedGroup 6 0xe24b81f500420fec01d821f171e0f944578313043a083c10083830bfe18142ba823f078e09845b58297122a0c240ef800305a2200c55d880a807706bc19883170be60c2419c8127022e040c01083fb070600ec5fd831303ea22bc13d81df04d6037c1ad825503f20a6c2698b2d122d09ae1f2809f05a2345c6478d5f04d634ea168c3cd07a226ca13ac3cf07a226a201dc331062e0c2419c8127022e0fec0fa803b08ea197c442403b804222bc01d426b850a0a6a12ccb2d1431095648e835910bd077e12c8848835f0cc419c815b03be0ce40ad8331062e17a42fa8127022e0084135847501be1dd40d7825484d70fec19c8117024e0cc418b81f5004222bc184803b862611d406f803b0a6a01542b6864916c609620d7c26b0a0e36ec06281ae84d7030405a81ae84b3278c1ac8908847307d445741df8bde17fc33941bf91ce158c47241af860e35a206fc643005901ce2f485f51c1900ee4358a23165a24a2010c34700e60b4401d815300420ce2039c03b01be09240398b4b066617d42f4847d028e05842654073807601cc0ad8141099a131a06fc33100760ce42f485f502a60cf406f8251074e05261658aa5159d037e198803b0672037c0ad8141099a1b5a01dc14906ae00ea0a4c1af029103ee07d885c835f0cb475e803a82930d1c43d803a81f7237c50b403b868e01ac1a38aef007503265768a1480ab200c4f886a5123900ee0ef803b0c76160c64b834705a232bc0da80c91696015436040c9920a11c46d940558aca141a01dc789077e077c1a3814906660cc4027820f037e015401d825708f209ac0628643074e36cc360403b868e05241988333009e0e140df820f01f61e8c2e882ff05de17940038347062609d401d80f311660f1c1e485470206134430486e50d3d01561a381df0f120efc0a483310666013c1c281bf041e03ec3d185ff035e09545b580550192181a0a4c347062e05240df86430472095c23c826b0182031436942398bd217d411c821f000e0d1c06480f3098a134430482c91ab908e61a3823904b10efe1a386a705a20c0465783bf036a380412b46d3874e141c36046a7868e1b4c107821d052e0ccc35389e6852f17fc19682968da70efc302834706720cc42fa881504aa1b4c17781e913cd1b4e12783a7046e34d211cc2ef0471077e0ef847484ab1b4c26742398662095418b823884b30d1c12c46d3828a13120efc30103bd1b0648283330bea17a436041df8c760d1c1d783a903be159432a41df8c760ebc0ef8b4b02ae04fc35bc8b5098d000e5e48bbb080631bc00186b7030a3282089c0eb02260e9235bcca7080632a2351c02907d519ce36682588ba30c5464345478ba2356a29ac80b124e1a944fd452d8fa219ca1a4cbc30a5905ce0b985450a8e355a0b9cd230a8634b2010c3490c76092429a83af07522d2c0eb802102e603141c5447d88fa0e9a1adc80b124e0d6c4fd469f895a278a23ec5650076379423e465f8b0e0f64539464990922d8c42f4645806600c4001460784ae09ac1d445d198e2308a2d4c3dd08e915c673188628a5b14b46a7456984c621222b2c0c51c3915861648d488ab70f3454d453582a62bfa296cc210806354a28cc3d10a03129c2e8852c8993192432f8e2083f707ec04c84c884cb09944bb81190252194a26ac3c9096912fe13283dd0da6089c3a744b589be1b6a044c7650112031a259c65319fd124e1f1865317f5120601582f70d2e161441a44278f1a0bf60c586fe825f36bc012411d825e047432941fb8b0a02dc17e81fb053d107e3c3821b0b12254c14f4419942e310c50843238c0e0c8a037c5e100dd020e065808287f318e447443f3805227fa1d0c521112d0d7e03b8772868706ac2804319879a10f2174c0d51b690b7e06982de85cf01ec5ac429b8536230a151c60306bd0a6e47086b709b2210a122c2a5048a0a8a13ec55b01fe0916174827c8453087456b41bf869620ac0df41ff884e23520fac0170c1504ee11a813a837f2214013829a82e3149460d4149843a2b7209dc27103fd04b60818a6c823f12ec27385f517ed03e63cc825281c700a400d881c8163009427340a18602096412b80b1059a0b2c071401981420874107801881430cc419c812d1055006600c882b066501fe18a83a080c717d41c840178c0e047c00b80a1000e018c08f80a1002e181c003815f014201fc2b2883b014203e408f80171342181c003821f027624dc62282e706960cf209dc0f9002e047c30380a1000e1fe448881be80ff047c07c80a107e6181c0038017133620dc03f896b18722a6c20a841b079226040fa85f1097501fe07c80a1023e005c3038007043e206418c838500fd03e608f80a10c0e001c00b80f900c70d2c03140f9823e028400b8607000e057c2b880a10ad2047c4318607000e005c4038a070ae215a407c89b70cfe2a6c4ee83c9029103e62b88569043e31f41ee8ac113b9028600b813b002e02843038171062a047c1228a991316374c4a840a1802e028407c8581043e21cc5fd85f304510496335821705ee0cbc1a582508143028400b80f9043e16045a688f48143047c0508125002e04ee10f8bfb0be62272092c5690ade274c3fe89b10cfe2232050c58301f2005c1f08ac911e20c6444e4017802e028408f8c0509650286050841f023e224c2b08891002e) (ReplayFast.packedGroup 6 0x45450a405f943e0d644dc805f13be028449180230da201bc12d88e3082a106c57a89f680df08044b4405f943e0d644dc80a11246008c2c2808112be045450a835b11c6096c13a87a5026201bc02f42758142248c1c289f704ea1af41b58a52870b282405089ed12450d6e20a841b161e27da1acc0a11246008c16ac2d501021d744af435796aa08041c9869905a6096c674434b91f22da454b40a185aa02044af80a1032b2f740e0819484eb02044af83650bea2b6c27840a190120204264895e810309d404080a1140611a451f42758b3602820ecc26f0541028623a80810142000c469880914420c2c58e89df064e0b2408185bd097e001a050c1d9010209d4050892304de0d9a13ac08104ea02d406181d50dc211ea13aca1f04ea076451080a1124602045048ac713ee0d942fa81dd09e2140c063427583b228840508923082a0eec50f89f7113628220ecc36b06ad028613a8a2103b2020414680a084eb16e42b041d9814204542b040a18142288446080808143028450a89df143e2e144cf40a18ac22824040837702de27a44fb4081941209d404080a1137231fc4918341121a27da050c439010218ec0ec8a150b020d3418088bd01c202820ecc1d9079e267a0ecc86506962a6c4044081869609d40ec8865101226e404084d50885076613a8359142a000c0ec84b486b322b413ac2d5069609d458d4357859218c21a5c865143e008c5968922868f2fd42bd42d58006234a144c00307010976334845b00f603344268175039a080c12e82d505110d0e44389db0f8505b61a18243049205cc68a8d2b02da35721a1cc250a86308a19ec0ed09ca0d0a19cc26b102d0cce199887f002e2692199c87f0c162692113c34f05610856113821500590cc63228068865b017403d84591cdd09e60118278862f008c75343078da2080450188950b5905662f58d4680130e0c004411b903e0b5a07cca570206000c4628bed091a000c4628417079202cc50280f910b2082455d8a0c81f3123440d830714ae046c0168417079202cc502858b141a2d843db807f05ee096411a80f902b20942183c11914ad0bfe3ac836485e7006c35142ef9a46117c6944125824a1b72168c87d005a089c40c42ab8b022b241f083a100590a5e27d897e84fb202c08589e284eb277c085880884d7212408587b884c31644400409d96c202742bc403b807611d20ecc5290792001c0ec406f879208040374259890200b20ecc1d916a2219203fc07f132107665da81d88457267c1e789b8809f013c11541f9869a07e20cac1951c4109563488d0f000908fe1048288847708ec3ce413b8a4e04ea08dc491023508a6001868482770c6c09d421f869a115a10ec2f30d720ea210bc86d1101083e090884483ff123426f86c883f7360c5fd41f983b60eba0efc2f5083d06fe40f88610b2a00b425889d4823b029c08e89f482e31274454416b89ea1b120afc151099d04964d989f108362862044c5850111045e50288030392256207dc56d0a3102f61698c1280ff158c504406f8a622aec28a8a1e80ab096c67040038696000a01dcaf308a9000e03f8002803303144f040038006006401d80550f4619ac037812480ab0084001803b022e0454189805503ea22bc1c180bd079204040b880fb114e2d4c0b540fb9ada158c0b58922817b00ac13d802103ea0e0c05e87c7022e0c4c457817101f60404453815f07a205ac2b18d60822f045c6ed416b90ca2cb450f415f93c616744ef40fb9ac634fc1e8820e807700ac02a8021000611d40af81f9074200ec1e4816b037e03ec29682170ada158c50e8863165a24820b5c8e711ca077c2b188d681f707fc07d403b80aa11d4001803b02be00841c183a1005607e40b580fb03fe352a0b5c0bd005607e40b580210706087429681fb07a2358469d85630ada15c450e421d804206fe1c18d4a8077000c05e84750742057c01088d711ca00ec47383d1037e2d4210bc533040221ea107c9e30ad224220ffc5910832255a0fdc75f0fed07e610b827c83bf23945a888e682bf015408041178bd21e9a02ac0210706057c02a8009022e160c2e38af882e3247412c885e824712b425184a6822f000c08b80ab0c0202ac00c84690a4a235208bc02107060154004800302be18f457c80ab022e114c0914117800605c400c405582be015408b88830bc6376a08bc0030042057c00c81f50856163408b40558006006423685b301560b340ef81f90c0201520fcc0210c7a14bc57c41df8896048e091819882bf000c0af87a703be07e42f985f5078e00620fccdd707c9077e00181230b6e006400f846d150619540cd41af939210445c441178c5e31044204003800601fe3b1807e8007000c3d185e90556045a093c59113c9045e0018b35042e1e8c2f485f5022e0bdc3358ebb049e056c0a084ca822f000c3d185ef022e008431e857c822f000c10b87a3062e08a40fd847481bf09d416889d8819314cc55d879480770dc44234003800600ec58140558a4a07fa01dc4e1000700ec10e821f041e080401083fb062607d4457800300aa190c442405586b601545ca89d1138e0d04484400380420fec01d8201043e0c4c0fa88af0192087410780030a4a2212001c02107f600ec100821f062607d445780c9043a083c00188848193037c0648a1881bf09d428d8abb143d)))) (q (q (q (ReplayFast.packedGroup 6 0x346a008c0ad1a3e068c0078d2500f602ec658858d057600446428039019a062406b80371a4601741db86cf11ba05b4349834b1a3500de02b803681af020c693836d1a4500de5908538802300446908d2901ce119c34340118106349c05d8cb107921294008803708421d4a01bc083039900460418d2702ae003c692807b0106349c0568d1f03460aec01b8c0b017632c425283c90022033406a8c851a3601142288d2b0492344c25b84210a5500460078d2500f6068c15d803718160ed405d8cb1094a01047378ecd11ba185435f87ed0d260f5421c843b190a011423f80d7030209fc1a5868d1a36004456a81b31a3100de02b840d01a22c8401b40ad9a5206f407384670f0634640418d27001e349469183b71a56101435086b31a5a2ce468e81731a362a742dd85a6814718fc17486b08107020c69180a31a42100469540a39a52119c07384770106003c6928d23089e321408782751815020e6948d23001e349405d8cb10982293c0518cd0801f02b4642808319ea02ec658818903423484020800f070a10e40cf8c0b16820362056c4470709028e6dc83ca8107020c6428465088e1952041c00f02c201f460580cb18160684690800f017632c46918b410662195c3268dfb0d5602b417783a5047d00561cd86890d961aaa007c083190a055402280e7001e111c04c400f801e34a46938d23017632c467680ed010632140c082d5002a3482007c083190a111c007801f0e01003e0898d2108d602ec6588ced01da020c6428d2701ce02640c0868d0cf203d40078cf50866138c0bd80a3034e19ec66881471815003e05d8cb11a4e33b4076868d0c2a003c0dd835a8227020c00a8c84810733b40418cf5035234a405d8cb10312349c1ad81bb001e1854136400f8d2a003a041cd27017632c40898c0b0196348c20385b519da061c0be8083072e3482089c0bb03de348c693814719a20ffc6958d23076602ec65884a500ba070401c807501ce03ac0d58d29036e073c5bd86f9015a05cc089869b0ed60c3c68c81e70649073e25286c70b32143c26d41ab960236e455e41a9882a06a405d8cb11a4e03340d281890a12073c1d386951a42399c55e8d22835334940aacd271816039c2328477017632c40198439088e11146428d21081a03640c38cec80d30554034410f829e043a00ac1a90176295c073804d08920ef41f68e81035600542c48c15042a194c27941ab8892176a0d4c0e7089238b4540825509ba045454341a1888a0e12088c1731a55020e05d8cb1030e03b432b865901ea19940bd80bb1962061c07381ab035234a468f846b0fd61dbc041410f99a201660d080bb196203ac02c8189007201ec07383cb0d0239046db86650e121a542178111021e10e421d849f1a42011c1f388b5076234a412e853e833f067c3338e4119da1a0c0a78cd085870f2c66842c18176019c658426d817632c40c180ed1a4e0e643468c0b03df0e9c690419f817632c421c8447085e3212007c0e71166119405d8cb10d1e07bc0078d1b0f7e0b04136400f833e039c45982c31a5a348c0cf807700ba118400742c385860b3c68d834b1a3d0e9e1de804715850e6605d8cb101a205f46908d951a46138c2038646872f138c6ca435b838202ec26881688697035448542d5957a128434641cd9a4e055e2058d2a806f00dc29c415381ba3212041cd190106346a09ccd2d055e346a06cc5b501961b52009c64d1bf60fd40098138817702ec06c8d2102ae056c0a28cf518163344068803702a601a432b8dfb02ff1a0c67641538176056c60580d9167904d658d88988177040c05d8b031a4e000c0bf40d982a602ec06c815b039a0f942708475022a04d20e6cd231816113c2228c85030b349413a82d481b3348c6938185181603642278445190a0d2c69240d99a46101c05d80e70eaa0ef4692834b149e321436380d91c5a164c67a81810e2622d469441858282131c05d80031a4e040c07384cd0c2605fe58d8ae482a7348c05d80f71b8e334467681a70d0639046db869502fe349c26384f906b6302c0a98cf5089e32140c280cd171a07321adc65d080e16d42278c8482ff03dc6688ced0d061a0433280bb1b8e10e40ab815b19ea302c068844f0dbe321209ac003026902ee07380bb06b634841cb8d25076a22d426f8d291a46127c69383ff02fe2c5467a439781760e160738ca486b702ec07384b108ea11dc2348d2b0cb6155c0b9801700bd0d66143816a817710e41ac8157017633d21acc4b51a4e10e424f844f095e11141ee8d2506b2054c0a08cf51a4e348c1ad836d880a34aa1adcd271a460edc0bf86b51a52132c27184670bd2180c2838bf706250d666428c0b1a460d2e20382d5876e11645d685b48177127c0ad84b11816348459d80d1006e01a432c85770176348a168cc0b1a4609d62048d2a81cf039c64c423f8982334204ec517013908ae1b6834a831f03fc1cc8b4882630e844448818817b0dbc3be40a197e62362040c081012a1f24168408187b2148467f406f83920e5c05e818e80bf2824040895f00be30bc404405f8142248c098808112be017c510886505b201bc50a800311a61dfc11f839304b60dac64541318006234c16a89b90262287c221843d00fa0d6c4ef819902062bc2098c06f04562852037c05f0142248c01185890bf602045ad405f80be) (ReplayFast.packedGroup 6 0x47e1a0891c823720a444c41138b8e11d2088ca9f154218aa087c6b906c903f607e83f081db03b468740f98abe158c19940f580060342029c053045103ce001887681db009c41882f281d70e4c5aa82d3040232b414f40bb86e23acc1ca82dd0175012e025892481cf068c1a5402588d6009206cc51f1a89035e106813a81a307d446c40c98a520322037c20100dd03362c08ac90436192c06e8244817f033406880bf1262008431d889106160c9c307830103f10346066851d03ea2662066c0bf12620c8c5d48998817f26245c684f914560a5a05dc30b18822e3453b8dc908c606945bf40ad83ae1d2a054c2f50606086c1d140a583ea21fc462409d85da0762046c6270f41019e0fa887f122d01665d784031749012e00e812e808f16441c040458006226201ac59d070100b62908422803b023402386370006011431d8023005a160c0fa8035003a047c22a85cd0db23a24025825303d60b2c11b805906c500760238035008a0294046800300460aac01286370c760074643830909f21054319836b06ce096c0fa809d11c6019a01ac003006902764ac811716890236001802d14da04a401ac02d008a008c2c1809d006900b6054804707ae0f7c001881f0d7a2fdc022863b0046029401686370c4a18742e686d90466135c0fa84f9097a0232054c0470c6e000c022863b0046189430e8ccf023e02a400e86cd0db215ac11b81f505ca01662fa805909f2219a054c047008a029415586370c76008c2e383eb005607d410b84f902020162052c027116d0276023863b004a1414215811a812f17ec583409383e61d82046ca5701f2040c58d8342810f1ae41b1405980be19f42778058808f011c30e858317d218aa033c80b07022c744f140599016278c4b18bcd1819011e0228583008e1d8413985050db1011e30e8c36808b019c2c1861d008e18ac08f804500b20bdc2f0858305420d8c04686a10b9d011e3128067008e024c041c4bb0bea354424e4067808a160c30e84290106019c31540838bc22fdc1b2836908e61e0a033c2f700ce10ac2c1869700d30a94677809304e200b2033c045063a2fdc1b4805984de1b62022c045182a0e442ef849b008e024c12c4047823e160c30e86cd03b21b62022c003004901062c8809c8073160465b40338a0628aa009c26f06fa0d9a008c0110026004401c80330a6e272a01cc61b002100de2dc84748067004431b8c43139d00560ac88f280272ea449f401183ea2742007c01119ea004c0a38d23181609d405d8cb10066003c692848b1a45004e009800f1a4a348c01c86811c9e186400a8d2909ca33b200acd23001e34941db845919a2004c01b83fd00721a04727861909c638942a08015002233d407381b7008e1dac68c8059008206e468f8ced0a82004467a80bb19620d545558c85008a025c15880aa80b3004467a81b701ce1dac68c80bb196203ac0c08ced0d761bd468f40479a46003c69283b708b2334401b811107f901060088a5d19e900e60078d251a46334401b83b708b20ff405d8cb101d6039c1cd8d651a52347c3508110806f1b1c6db817e802b3344691800f1a4a02ec6588c0b00660b4401b8a4e802702ec6588cd1001e3494691845908720054690843b190a004c6058b4100821aac01bc6c70d9636dc33080bf0749004e05d8cb101d6003c6928459002233d423f8161030233b469381a707fe1a340098678802b10e4691801119ea039c00a8c85006e302c0b086b6806f003c0c240158872004467a8b2f1662005401b8bcf08e900de0b0843104a1005636684748023016401c8037002206940078d25017632c46918015065a019c72080471681019e01c8011034a003c692801504d20cb200ac059006e34840078d250022116c05d8cb101a2302c0a78cd11a5603ac200801480b300dc69080bb1962349c252842102ae0044693850912e100e605280bb196200dc6908041001e349401c8c0b1a462d040344039817632c401c80ed19d900e601c8cd101ce019c68c82b3056a0162033c03919a2019c68d80371a42004405d8cb11a46020c16a814f1a4d020e05d8cb10302062430b8c8480cf039c15682af00b3347c1188d2c807302a4153800f1a4a00dc69083b5017632c40208011034a01ec07583cb0d3600e46058059190a019c68d82a91a32094414983171d11019e0f182491a26079c68c829104ed00e66db865d058100de05d8cb1006e33441e58db70cba00e40338c0a807300dc6688039001e34940738059190a113c741847508ee0bdc23481388073004401b8cd1017632c4075800f1a4a116c0d2807b155a1ab40668d1b190a113c74182f708e900de01c82d1006e003c692801108b602ec658814f1a4e142419e8cec807333b401c8d270022003c69280bb19621394323819118161a3c7208047829e0b0a01cc08301ce113c05d8cb10022069401b85090072302c38b804709a210c40078d2b04a2021c56a8b39181205cc4cd4083838202ec00880370a12064c3eb4039806614e43288ad0806f02ec65881810312054a008c00f1a4a004422c8d228023004469680ad1a3e020c69481c10176039c06b80d9006e0acc01c876a81b3017469140d79a52020c0e080bb01aa346c0438039837605a201bc0111a5a02b468f80bb196200dc0c18cec806f068c0078d2500f617b4349834b01e6)) (q (ReplayFast.packedGroup 6 0x17c6c38c670b0e1842099c169107902c64d18353005e0ccc18980558f0e0c0c02a805e805f011409980b1130e0c2c0178e8f12f504ce0998907017d00be09c863b02ae05b42c2802e82db04cc05f883d0006084a099c1390162261c4c884fb026618ba09cc9910162261c27d813882d3353405f415791fa02c42f38986816301140588157004602c441e8169017e08241114169822a055e0ab87e0816301140588169022a0c4a0b4c0b10fc223f41868b1d12f613240b7893881630c844d1804d02d224e456d80b082d302fc0b4896d02de0c1c4bd4169803a033418941598a0614140b481590fc105a600981dd018d0566010889902af2c6c5f78103066e25ea0a9c5a502590336026808985ee086c0668dd7091d0136067804d0b122fdc32584c305ee086c13782a508ce022406e40cf8be6351a026c0150b12192c17b8d47043617c42f28521053e0a94137804d099e033c5eb412f98822e34231837106160e4c1ca8a771b9203540d2812e828f051c4a3892d10fe260c4a4414782a6051c4a184ef1289054e00884f909f628ac49e414783ea324c4a4411f8c021e82073c1a3055a039c2c9811e805b0f6c016405394ee22ea027c5fd03ee014c027841c8177000c61888b08017002c05d40a38016028a0a0c00b1de904fe005839e825f002c5bf412d80161ab2095c00b15590486005853a823f002c0ba411b80161522089c00b1bed036e0ee8081197216241818b73043609c40478171084501fe08f8a0480f70f44578407980f20a141438b4680f32c4c1418b1680ef105457a40758612174c035ccbb19c90146081875a80770454146400b8016005c305800b800600ec03b812b001500ee005806b0076062c385403b80ea01e44ae800300760144451872280a300ec1a8800b00a21e3428e86131bb630d400884d10bca2e441ce878480a3062c005c00b00061ba402886ed00d61b9c03f8a7705b21bfc03d80790402082437b8bfb17ca1bf203fc00b00d6046c37340778016014403b80750dda01fc38a406b81b601ac0898121002204ae01d807700ea22e40c64121946e1de2089c0db00161bca06dc06b001601dc03d80db09da1bc206dc18b00d6014403b807b09da1d1203fc95b0e8501ae035807f00a201dc03c812b031604ba03fc00b00a201dc03c86eb14d21bb2035c00b00d601fc06d81130e3e1e2a089c90f03161bba06dc07f00d600ec38c80db14ce1ea206dc0db0076044c38c8a670e3201ec03c88e3066a1e6a089c6370f19036e01d800b01b618dc17e40db892a00ec30185f90e3201ec03c88eb0ed215fc37d85130bee0c54386891916161d9c05f83190ee101fe0358051121e1cfa035c03b0e32014403d8079110601ac3a48a470e9901ae38c803b110601ac005842680d7002c38f86fd03161e2a01dc00b0e0601443a8818b0f25002e0058113001600ec388800b00f601e43d688e30f3e0204487876c8077002c03b807900fe09fc011400b80a200ec011800b007601ec03a807900120e0c0a3806b0e0a0dc469e8c9102421cd416c8d41057a036a090c07b00f218dc1dc872f11c61cca005c07702822b6c005406b80d601dc03c835c80d70dc476f400b8076002c13c827b018a00ac570400b8076002c2a5403b80d60d7c035854b007604843ee813f070e04b4035807700ea31d463b862d18d904fe01d8121051d04b6035812d036e065a096c12100d62e8c1af403b824201ac096835f00762e8c09f403b8c3e220c1af805b016a030c21b83bd007504fe035812d0dc2066416b813f183904b6035835f024210cc235812c824301ac03b807500f2054c0cc835f032e31ac138826f02ae0fcc0e98121085a36c20abc1970852074a0a9c06b0c3a299c03b807500f20d7c635854f191a31dc636862d02ae16440a9874c82af1ccc5e0874882a70dbc39a414780ee050603c812f8e562084001871482571d1c03b807914d2019a035c06b0c6e0254095412d854610d2095c90f00f601e4390406b8bf21c64035862a823701d403c828a80a3046c028812b14721e02095c003147218e42fc871b0e1a1dec5b3872c823701443c9877909ee137451b801080a32ea4028406b80061c32028c0030e5201ac3d6800300a21c0c03b807b0046004c0ee871f0f62320c05885e115ce2fdc23580c680a30144089c0030e51014603b807502261c444ad8777031a0144096411396ea1ddc03d807902de1ec452387ac80ff208439c406b8ef61ce2028c3c900f601d403c8a890f3e30cc1ee876c809307d402f40098c3e002201ec03d1bae245201ec03d015e04ac6eb84df0286012424685fd0496131c15f85e309f211d42c282f70c560a84152832f040207d402f805100d6044c2a6850f00fe04ba028c11b017d00f601e8153015e12c46eb848d0bfa051c095805103ea01ae08b815515b2017a028c8cf0782014430282bf028201ac33784750fde044c2a94153807a02bc6eb84df0f2e054c0a341558fc624ec0e489ae82a70d240a084c71b7622d20a3c1f513221f840e48938807b34140248c7b015e09fc0a3803d0062340c5ff81410962054a0a3c47516e2307c1c48d01028e056c0a0815381c21ada0a3c5fd17fe16e457e86cd19f6341c1568409173d04ee0fa87e282732e3449c40499bae0124057403b812a00ea097ca05022e143a094ca0513e2) (ReplayFast.packedGroup 6 0x1e1c02f891300aa20144a7400d801a000c45d885100a6244c00d89fd027227ea029c0230019006e08a800c802b003400d89fd002a04544f8401580a6244c0068065129e0054428822b00b101960298913003627f400689fb00ca2cb4428406585f6063c501401580a600544894053801a006c4fe802300060bdc07f820100a5006e006801b13e202042c38b0d00ca0f64037881f196901be4fd88511226000c45d830d165501964fd8591001a006c4f8808110a2019428985f30a46321c582891280cb006c07889f080bb29dc02c401b803601062b6802e80370034020801a80b3000c45d405783aa065a020c04113f500c61e8802e801f02c4097400d8062228c00680571296003c4a7405780ae07d44f54057801e1fcc0068bd11ba900c643f800d006207d44a78c2f13d500c600187bd001a1f3c00587f0802f001c19f40158006353445d400d805e00540068ba9002e27c4014c26113f5006e00188bb0e0e214200bcba9001a00a44d58015002e214400188bb005e0e84098801b12260c2c59589fa8037006c30f881f0756126404b805e805300345d4801710a21fcc54d83c90052271c24684df1b9500a62ad802e802f0d340ef400d801a00565d4801503ea27f200ac1f5002a005c5d489f111822ea44504015975207d44fe80311752005442885810c760aac1f086210052024c239847113f62cb4361891280632ea44f587f3135600c44e3867f005d00c600a88511356160454d862104220f242a881fe802f000c5d481f51175003e30684d9005d00364c1802e800f001c0078165029a0032007cb87005e001c2fd86250bfa18a45bc840508022e045bb815b02c2053c1f2811115f62ae421c867100c9001e2ec800709a2177c017800f080e132c0388aa702862de2007c007001e28b40388a2902862902007c137000e1344006c5d90bbe132a003c00d005e003c00685fd0bf618a41f28a55149a01740038a3d00ae005c2dc86250b9e11142398a510d42116452280a31482058c519400d801a00bc2fd85fd07ca0162006c02f00b210e400385fb0bfa17fc0068b65089e2a140b5827f050e0b8458f400d8c5200bc2048bbf00ae130400b80070c4a11cc222844f011a173c5b7800d159a2ee4350803108b22e5c15681ad0281015e2ec85df098a015c2ef85d902bd015e05f8afb1706172c037801700f200bc0d2800716ba034c02b85fb0c4a17f43148145027a04445bc840316ee0f94222843900ca1b645be842f054e2b7c3314079805e01bc03c8b80817f01bc2e5814b170200bc03cc40716f101be03785ca801f003c52d406f948205440a1889f14a9005e05f802f001e01bc00380bf0bf6094c01785fd0c520f9422782a5002e07ac065800700f229e4537828114e902fe52d806f017d032e2fd85f90bfa21a44358849170a217a05fc02f000e17ec2fe8b6f164a01641f2844f08720d6454640ab824e278a046c00701a6032c53c406f80de08f42ec85dd0ab217e40fa805f01562cdc5d9406f80de29040468b8716f202fc2a08543171611a416685b0817f2ddc5bc8409000e2d742fd85fd017e2d0c1de8b7d1a661b2c3308640817f001c5ae80d316ee11140328b0916f90236003825680df29045c3840f005d01965bb844f14f901660328059001f003c33a8a4c801f10042048a48801b2a3454284091449001e03780070bba17642ac4007801e003400385f901560b245e3400f8c16001e00685fb0bf2001a006c08d049a00345c3800f0bfa17ec2fc81af0c19003e2b7802e801b01bc046824d060217e402f82f7001e2e1c2a2800d171502362e4806f05e200bc0468b3f14b62f1c15c80590bf617f41f28445089e1b645dc8a8d033a1174162408d8bf22cdc024406f848609040178a41170e10245bc404586de03aa017c0450a6e00ba02dc06f0655011602d80451266000c097889280b7023402d8541005e089c1fc852d0f5d016e2a080ef066614b45f8836b11ae016c12d808b188624d202dc08d0a8214b4199805b06c617cc6a380bf01f22a2c61585be81df023401785f90c6e06c42c686310fde235a046c02f11460ccc621808c816314540428c4116360dc452c83951d6603bc2d285a3025902360228825011a02fc0018c3510ed0236079802f11460ccc2cb805b0c6229dc46b820109e617cc54c893480b7000c04680b100b60e0444987f515d902360178601011902c63138623023e02fc19a805b016220940178cc3066624d41858b2b11b629dc10182070b2218c41bd83790b0e24ac39d892f004607b43e685c115360c4461c82db076a04fa058c02f0c46047c05f8cc30161047e61a805b023e20e4412830b06e218cc6ac8b1b1b922964620812f07260e5423180ef045e04b208fc05b0c4600bc5338333023e002c49a411f823e00bc3118a670161047e017862314ce016c313813301f2047c4994133805e188c5338ceb0665016e017834f0c4e2ca40174045975200be0fa8045005e016c49c80b18666002e621800a80b7016c3f08021113202c44bd810b004204d2058c02111321aa458d405b805e0ccc4c880b111fa268c011813300b6025417a8bf9169208641238bfd09f213ec2788986826702c447e802313462644017833312da33244c38159145502c6017833300422264058883d0266268c09cc30d064e2d54081820102ee))) (q (q (ReplayFast.packedGroup 6 0xbe269802e801b13c400641138976003207dc429001903ce216800c81bb140c00640cf8a0a003205dc495001902a630e800c80ab02a402a409d914602ea031c5850139012e03180d1009603fc010806301a2230406785a10b3e04141b7827f026e02945ee83930396071408940cf80c6034446080dc80c716e402380cf004a008470884150a2e03cc5fe8d4909f203fc031806a81e70084067800d004a1644708841b0252162c02083c2819f1e1c07980210092033c54c40f9950212ca079c0f3123e03fa079c00d01e6034403d80a481e703fc4608115020a02945f0805e81bb310408240d597c203fa049c021165a03fa03dc89b0041012e00c804b07760034460810500ef303c052404b8032008402680250a2e105402583c5187a0d9402485e91902154a039cb1b025101b6547802e80b304240e480de805704a4104812a80330dac00c801d80922bb4010401980320da4460807303f90066010825b009a009400c800d00ee238a00cc8c106d6096c010801900060134012802b0fce0072015cca300b10076271804d004a23040108dd70272328c0978128803300bc00c836b0dc2000c00e800d11820134015802500da0294008814d00f501b601284ff028e375402b405982960e54093403b96c2008200cc2f7118200ec0da838900320b1c5a48654807706d446081e0805700ec6eb8021004a01b402c804b0056193a036c0dd0969016630f858508aa01640364021812609fc01080fb01e6000c1c0837101f20e4c1ca86330c62002c09780d5038a13f42d28112829b07d442d40ab83ea02aa012c1f5004902ee0fa80ba80ab07d402a414b83ea05520a2c1f5067102860fa80a0812307d4048414383ea09aa0a0c1f517e504fe0fa82c8827b07d46b5413983ea204209bc1f50e4904d60fa88ec826707d44aa413183ea2592096c1f5135104ae0fa883e825307d4452412783ea24ea092c1f51379047e0fa89ae822f07d43fd411183ea2032084c1f50f7104160fa888681ff07d443a40fd83ea22c207dc1f512c503e60fa8a0c81e707d43d540f183ea2122077c1f510d5039e0fa885881bf07d441640db83ea283a06bc1f51201034e0fa8822819307d449440bf83ea2422059c1f50e6d02be0fa87d2811307d43e5408383ea205a02fc1f50f85015e0fa87e8806707d44f2402183ea00840068033141a017c4dd802f0952015a02fc093119600ca02bcdd713c500ce0fa8a0d03ea202c0108033001a13ec02b81830a1d00ce0018381061600cc193405780062c6c1c0403383ea000c1c0880b004204140848a0d04ce143c0fa830b001a1eac50682670386071c4f4862f06f229dc27584ed0912117409f812b03ca0d12010c1f500ae00cc4058021004a02bc02f89e3010626ec0448c270701022618a8dc0810707d402f89e300420094057801d141a02fc511405f83ea02bc049816f1446020c4dd802f0756017c06b864e810707d43c48381012605bc01080250616020c0fa8a2300420094271809304fe0e340178795079e0eac60185c30b7a109415782df0825020e194810314da0f24064405783ea024c02b816f04020084012879509aa14ca02bc03304020a240fa89e317c6202a019c0af0126004c0ee8083011e015c01980c6810702bc049808303ea024c0578013011208940f484f903ba288c235810f1732279c02f4021815e024c06d802101260bd45b9821b06061e1c23f832f069a093a010c09300420e0458d81f50102040c25f827c815f07d405780d3000602cc1c040d383ea249c0698021012601441c040d383ea024c05789e3124e26ec0ed80030702034c03e84430e820f244c68024815f07d44868926812707d4057809303ea18cc27c8a2b04cd02ce13e8e21124d02be14481f50046202c0578bef13c502be0fa830b0046202c434848d09be02bc08183290412009405989bb060a105a065c563005d02fe0178bcd01f5011e02380d081473054006409781aa039a042c4e7001901fe1c8800c804b0094042807f001a200c48e80a3012e23e419b4085804a02fc4ac80cb02510096012800301bd00960068a05004a1e4404289d881db13a419d862e812f000c04b88cc81bf037c40188cd012e137c4668c0714e1037e06580bf12b1032e06f80cb0046247206fc8cb136612540ed843f032d022631d808881a723e40cd40cb86ee0d4c33b8128817f0dc450289e90163003415b8b8c804b137c30f848d0f22009425a864f103603b418d806f00be13bc50c4025940a375c3c8850f022e049401088cd0b3600944258802804b18ec190837f06d602c44ec863309f20d343da8791043a009451740b186d6127c3198791005e06bc00e80df172102162418a1909d227a4317836b0ae61c3c04288cc8113161404440a38006233204bcbef13b1024e1bb892680a301447104007800e19ba046c00701f902260038a9280f3001c6554071800e0e3a037c0070e3901960038c6880bb001c5b34059800e1b32029cec10502359a014c567005d00561b78356801b21fc0fa805d005e005400689f1005227f200ac015135600344f883cf0402014c2c282f7054a01f42214053800622ec00a89ab001a27c4428801b84120c942e98531079e00ba006c003001a006c02689fb13fa01544a7800d003601344fe800b1175006e4fd800d003602244fe401b801a) (ReplayFast.packedGroup 6 0x412007c0090016003c00f8039002a000c0234015802a0dbc31a84f9000601da01cc02100721644085832b0c620dbc1b980b3163a30041888d39068e174c0218579076a0b9c08d825f0d5e2a8c4ad8ac50c5d00e601080bd0111003e004800f017e000c0a3800b00ae132407e401f8012003e00e801a801700ac11c8009001604c431885910041002e0058195001d002e00780090192002c09a4015800603fa007c04d0012000c09540098006007c00480a5001e00ac07f83410161003e052804b00be006c06a400980122d5400483530472003c00f8e990d3238841ca83930502039c1a0868b14b1002600f8009005600ec05f4009801e006c0048045017d003e00f800f002a00e401dc03b00cd01166008088807708e45c68c41163629640978eb3072a13f408381528073007c0078585047203aa00ac00f003e005405f401f803e04d40998341005b00ec6bc401f801e006a004c003005a041401c80df001e04d400f802d0072037c0a38009008a049a01cc02d000604141e48053005604d401c8b5480a7000c016810504fe051c0578871003604d2016c3c9000600b40158053017e03f400a80f1017e01ec2c0809d096d014e0168031022a0092022c3c907a6192c01240098102002201cc20104120434012402d808a01641e4805b0006018401c8031005e0094086820116da006c085802c8073006c01c402d811200b4186805280c3017c03b81c909f200bc286405b800602940a68e210036019a02cc0450006015c07e84c9003602fa022c00f0006012c2c2804500b201bc02d808880b3000c00a804a808b003c001804b0b0a0114033403d8682004201cc0d301be039c02c8bdc806b0804016cb5500de0caa011c8710221007e09e8e2080330104280401781122fbc05f400d81421f92002c00f001a02d4061810f0bea0bd41bf83670042096c18d85f301c60304089841500320eb431382a5000a029c4718024801b005c05b800f05d609bc0e88013053a026400f80c5001a021a00bc023005a003600780170bea044c380800c805b008c2fa802d018e03cc089402d801e230437180210be617a42fa8113082a30f42a98048802f005c2c5831d0bea01a417c80fb0225008e00180230026003c460800101420232011c02100460364012851700d5008e010800f1182012401180250052162401085910b7e0b4c031829e804701242d7858e801f000c0118001004a004c025808b001e012a011c0cd003b000c00e8021000200cc57b8146803b004c0258bef00c2044200dc023006a00b4000801d00ca00e40128073007a006c078403d87a600f4104814300da039a039c321010601ca032c03500ca007601a802d064200041858095028604f41b8853d004a30c40bc801c812b2c6c0164035806a0004049c02d02822c6a045c13d1635018600580ae806b018401a802080c301840104083825a042c09d4061805a00040a68bfd09f600ee05d84f9001900d603a8327005b000c0168061000203f402f80830076163401a808b004a30ec2c1869d0251022e31d81790a3e08ec5ce4035806a012201dc02d00c21ebc2cd402d805a01840e080d1008e18c42e0836b05c500b60528511005a000626f887f0076123400084168077022c25a83c910fe00ec012408d9636012a045c4df14ae12d41ed8119111202340458093096207ea049c10d011b099423a406384b6018a045c08b0b5212d2045c0f7092612d2030c10500c2294c03b407b9a9a0092031c063009101c60418353012501be044810b017d018e010813f011501861b8810480bb0104105404d8006041201ec3d307dd00b601780fc8057004c0114019818e03a40da8beb0019004e01680250042145c015801300320d942fa8113082a1132009c02b002600ac31e805d007a0d9c1b2826f052a17d40cb8113001a11ac0e9403d805600f414a836105fe065a01ec02106d217d42f485f30226003420a804d0cda30f4165855d009100ae015802d004a008401e88c100321c3c02580610836003c09340618a2e113201ec0210056018406d8125083600b4012851718f200f2015c0710056018a030c5b900c201c4031c8cb0c79018601680250042164403d878f023d00f62eb84831bae00ca009c01303ba02ec01e800c809f000c025404d8f820d9a016c04d005a187c31e8334807b033c06e80c6805b00f410d82f5005900f610d82f5091d00b62c482a5011e0a7c138811d005a06fa015c09500c61b6406181d30dc1009e04f83f7013500260188024800f024c04140018002032c30284750956193a000c00300020f8c01283df079200240158ccf000d0026460803c800f123408940018006032c0048605004e00042f5851f000d0006004802701961814246800302ba00041f480070aea052457540018196057400480270c0a0f6c0bc8b71183e195423b8889071603845758001011a059a013c0cb0c0a123401383db0a3e11ba013c61f091a032c68783e900de04042e385c5118d002606583d7001208d407240098196181422283d7004e15542e3804f00120182027c0cb0c0a0f741eb80270aaa16ac36c85c9091a000c460834d09be02b410f82511c86013a013c02701c900ae01085170a6232f4015413995760082065c87f01960f6c2d4858115920392065c04901960092095c047188101de03b80bb0019)) (q (ReplayFast.packedGroup 4 0x64010800f165a03c2007c0190042003c59680e6801f003c0158321003a147c004802f0a1613e45ab8103003e0884108802309720f2439380a90146222418f80788047076c1a686270b0e009c0cd401f83b60d346c38c670b0e269c0cd820f05310076005804900520dd200cc00b0056060405f8067016600bc288850b09fa00842c8877d012e1702007c00f00160174012400f804a082400580f1002a039a005c009069a002c007801d006a0062005c00b0012230400d401d8012212c00540198012002c460801b000603fc0058009118201c2007c00b0012188400c800f004a00c4001800900162304572829b041204e200cc00b0012230400d884b0006009407e80f100ae02fc05c8020801f002c0048621004a00c4460884b00060c0425681450246129c01f8209040a17542428487026e04841288681045a32ca006c109165a0222005c03301b6002c00684fb0906331418480ed00410036005801b005600141008003001a0342005c0f5019200cc01180c908ea002c02880f48017002c01280c9000603440488b54801711d40648081000603442c38b550402361c024802101de07c413180188013002400780f5003e002c004800f0282388400e80c8803f0024005800f0125006600d80c8802b00bc0188018801f002c00780030116) (q (ReplayFast.packedGroup 3 0x160048013001a0014069800b017e008417a8055004a005443c820104b60a740e8807d0e82035a002c00f000a00445f78116800b005c00d800b004201d460b8004802f008444d800a802709fc00d8012802b003405f800f17c60222009c00d001e005a006c30d001a0c9c007814c801b003401e802c801b003c009887106a6003401040138032009400585b9002a010405585bc801f00240078013003a019c05f801f16e6023c01784410a1602ec27c807f014603e200fc00f0026007405f8067004a007c06b802f0a1613e460884fb082a021200fc00f1196002200ec00f00a200dc00540198012002c02a8020801f) (ReplayFast.packedGroup 0 0x10fe000400180050012006c0034009809e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30637 : (runProg 6 (evenMask 217) (s30637,get4 s30637 0) p30637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h77 h84 h91 h94 h99 h100 h104 h107 h110 h112 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30637 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5044,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5839 u112 112) u117 117),Z864,Z864⟩,⟨Z1821,Z6785,Z1821,Z1821⟩,(R u121 Z3046 121)⟩,⟨⟨Z267,Z5346,Z267,Z267⟩,⟨Z1077,Z6068,Z1077,Z1077⟩,⟨Z2083,Z6943,Z2083,Z2083⟩,Z3424⟩,⟨⟨(R Z436 u77 77),Z5540,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u84 Z1226 84),Z6320,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2423 u43 43),(R Z7444 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4114⟩,⟨⟨Z652,(R Z5682 u100 100),Z652,Z652⟩,⟨(R Z1600 u91 91),(R Z6554 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2809 126),(R Z7838 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4643⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5231 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),Z5866,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1894,(R Z6844 u28 28),Z1894,Z1894⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z302 7),(R Z5369 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),(R Z6132 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2140,(R Z7060 u77 77),Z2140,Z2140⟩,Z3501⟩,⟨⟨(R u76 Z477 76),Z5578,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1288,Z6380,Z1288,Z1288⟩,⟨(R u121 Z2541 121),(R Z7589 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z710 7),(R (R Z5702 u100 100) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1641,Z6614,Z1641,Z1641⟩,(R u63 Z2840 63),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5269,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R Z5990 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6878,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3318⟩,⟨⟨(R u71 Z330 71),(R (R Z5399 u112 112) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z6204,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2222 107),(R Z7150 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3642⟩,⟨⟨(R u76 Z574 76),Z5611,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z6444 u116 116),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨Z2613,Z7699,Z2613,Z2613⟩,Z4430⟩,⟨⟨Z758,Z5762,Z758,Z758⟩,⟨(R u65 Z1695 65),Z6700,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5303 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,Z6030,Z1027,Z1027⟩,⟨(R u7 Z1996 7),Z6898,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3359⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5513,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1205 u20 20),(R Z6260 u77 77),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7288 u116 116),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3866⟩,⟨⟨(R u76 Z590 76),(R Z5647 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1484,Z6500,Z1484,Z1484⟩,⟨Z2668,(R Z7774 u116 116),Z2668,Z2668⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R Z808 u112 112),(R Z5783 u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1757,Z6733,Z1757,Z1757⟩,(R u121 Z2953 121),(R Z5000 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5049,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R Z5845 u112 112),Z882,Z882⟩,⟨Z1828,(R Z6804 u116 116),Z1828,Z1828⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z287,(R Z5352 u100 100),Z287,Z287⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6080,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2100 57),(R Z6985 u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3430⟩,⟨⟨Z457,Z5549,Z457,Z457⟩,⟨Z1235,Z6340,Z1235,Z1235⟩,⟨Z2461,(R Z7461 u99 99),Z2461,Z2461⟩,Z4221⟩,⟨⟨Z663,(R (R Z5687 u100 100) u112 112),Z663,Z663⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z6564 u28 28) u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u126 Z2816 126),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5240 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,Z5958,Z910,Z910⟩,⟨Z1899,Z6852,Z1899,Z1899⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z312 7),(R Z5375 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),Z6160,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7075 u99 99),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨(R u76 Z481 76),Z5584,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6400,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2560,(R Z7594 u28 28),Z2560,Z2560⟩,Z4307⟩,⟨⟨(R u7 Z719 7),Z5715,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u94 94),Z6628,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2857,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5275,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z5998,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1957,(R Z6885 u77 77),Z1957,Z1957⟩,Z3322⟩,⟨⟨Z334,(R Z5404 u117 117),Z334,Z334⟩,⟨(R u71 Z1171 71),Z6220,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2238 107),(R Z7170 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3649⟩,⟨⟨(R u76 Z578 76),Z5615,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1432 76),Z6452,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2626,(R (R Z7739 u28 28) u116 116),Z2626,Z2626⟩,(R Z4455 u117 117)⟩,⟨⟨Z774,(R Z5768 u112 112),Z774,Z774⟩,⟨Z1712,(R Z6712 u116 116),Z1712,Z1712⟩,(R u104 Z2914 104),(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5308 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1046,(R Z6040 u77 77),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6915 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3376⟩,⟨⟨Z387,(R Z5517 u117 117),Z387,Z387⟩,⟨(R u84 Z1209 84),(R Z6272 u77 77),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7304 u77 77),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4059⟩,⟨⟨(R u76 Z595 76),(R (R Z5656 u100 100) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1498 u77 77) u94 94),Z6512,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2674,(R (R Z7780 u99 99) u116 116),Z2674,Z2674⟩,(R Z4539 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5819 u112 112) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),Z6742,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2957 121),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5198,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R Z5853 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1838,(R Z6811 u99 99),Z1838,Z1838⟩,Z3116⟩,⟨⟨Z291,(R Z5357 u100 100),Z291,Z291⟩,⟨Z1105,Z6100,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z7003,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨(R Z462 u12 12),(R Z5562 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1245 57),Z6352,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7488 u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4247⟩,⟨⟨Z689,(R (R Z5691 u100 100) u112 112),Z689,Z689⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z6576 u99 99),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R u63 Z2827 63),(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5250 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z5968 u77 77),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6859,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z317 7),Z5380,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z6180,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R Z7097 u28 28),Z2177,Z2177⟩,Z3545⟩,⟨⟨Z485,(R Z5592 u100 100),Z485,Z485⟩,⟨(R Z1336 u94 94),(R Z6412 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7605 u99 99),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4405 u117 117)⟩,⟨⟨(R u7 Z725 7),Z5738,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R (R Z6648 u99 99) u116 116),Z1659,Z1659⟩,(R Z2874 u117 117),Z4723⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5290,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6006,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1966 104),Z6889,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3326⟩,⟨⟨(R u7 Z339 7),Z5409,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,Z6232,Z1177,Z1177⟩,⟨Z2242,(R Z7217 u28 28),Z2242,Z2242⟩,Z3706⟩,⟨⟨(R u76 Z582 76),(R Z5632 u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6468 u99 99),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2657,(R (R Z7746 u28 28) u116 116),Z2657,Z2657⟩,Z4463⟩,⟨⟨(R Z783 u12 12),(R Z5772 u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1726,Z6716,Z1726,Z1726⟩,(R u57 Z2945 57),(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5334,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1054,Z6048,Z1054,Z1054⟩,⟨(R u104 Z2059 104),(R (R Z6925 u77 77) u99 99),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),(R Z5524 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z6292 u77 77),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z7404 u99 99),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z4091⟩,⟨⟨Z606,(R (R Z5665 u100 100) u112 112),Z606,Z606⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z6528 u116 116),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2683,(R Z7799 u99 99),Z2683,Z2683⟩,Z4567⟩,⟨⟨(R u65 Z840 65),Z5826,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,Z6756,Z1768,Z1768⟩,(R u121 Z2961 121),Z5033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5222,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z5858 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1877,(R Z6832 u99 99),Z1877,Z1877⟩,(R Z3121 u116 116)⟩,⟨⟨(R Z295 u69 69),(R Z5361 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1118,Z6120,Z1118,Z1118⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7020 u99 99) u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3488⟩,⟨⟨(R u76 Z470 76),(R Z5573 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),Z6360,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2518 57),(R Z7568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4271⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5696 u100 100),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1637,(R Z6596 u116 116),Z1637,Z1637⟩,Z2831,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5254 u100 100) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u91 91),Z5980,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z6865 u99 99),Z1924,Z1924⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z322 71),Z5394,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z6194 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u110 110),(R Z7121 u99 99),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3550⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5596 u100 100),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1340 u94 94),(R Z6424 u99 99),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2608 u116 116),(R (R Z7650 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4415⟩,⟨⟨(R u71 Z748 71),Z5745,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1677 1),(R Z6666 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2878,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5296 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6020,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352⟩,⟨⟨(R u71 Z362 71),Z5415,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,(R Z6244 u77 77),Z1197,Z1197⟩,⟨Z2259,(R Z7265 u99 99),Z2259,Z2259⟩,Z3756⟩,⟨⟨(R u76 Z586 76),Z5641,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6488 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7757 u28 28) u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u76 Z795 76),Z5777,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1744,(R Z6724 u99 99),Z1744,Z1744⟩,(R u121 Z2949 121),(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5341,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6058,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6935,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3412⟩,⟨⟨(R u65 Z421 65),(R (R Z5528 u100 100) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z6308,Z1222,Z1222⟩,⟨Z2401,(R Z7421 u116 116),Z2401,Z2401⟩,Z4102⟩,⟨⟨Z620,(R Z5669 u100 100),Z620,Z620⟩,⟨(R u63 (R u27 Z1571 27) 63),(R (R Z6542 u28 28) u99 99),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7821 u99 99) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4623 u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z5832 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1789 u43 43),(R Z6764 u77 77),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5039 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5045,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z869,(R Z5840 u112 112),Z869,Z869⟩,⟨Z1822,(R Z6786 u99 99),Z1822,Z1822⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z268,Z5347,Z268,Z268⟩,⟨Z1079,Z6072,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z6944 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨Z440,(R Z5544 u112 112),Z440,Z440⟩,⟨(R u84 Z1227 84),(R Z6322 u99 99),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2438 107),(R Z7445 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4115⟩,⟨⟨Z653,(R (R Z5683 u100 100) u117 117),Z653,Z653⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6558 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u126 Z2812 126),(R Z7849 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5233,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z5869 u117 117),Z907,Z907⟩,⟨Z1895,(R (R Z6846 u28 28) u116 116),Z1895,Z1895⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z304 7),Z5370,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z6136,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,(R (R Z7061 u77 77) u99 99),Z2145,Z2145⟩,Z3503⟩,⟨⟨(R u76 Z478 76),Z5579,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1296,Z6392,Z1296,Z1296⟩,⟨(R u121 Z2542 121),(R (R Z7590 u28 28) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4303⟩,⟨⟨(R u7 Z713 7),(R (R Z5703 u100 100) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,Z6620,Z1649,Z1649⟩,(R u63 Z2842 63),Z4699⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5270 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z5992 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6879 u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3319⟩,⟨⟨(R u71 Z331 71),(R Z5400 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z6206 u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2234 107),(R Z7152 u99 99),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3644⟩,⟨⟨(R u76 Z575 76),Z5612,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z6446,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨Z2619,(R Z7714 u99 99),Z2619,Z2619⟩,Z4431⟩,⟨⟨Z762,(R Z5764 u117 117),Z762,Z762⟩,⟨(R u65 Z1703 65),(R Z6704 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5304,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z6032,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z6899 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372⟩,⟨⟨(R u71 Z368 71),(R Z5514 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1206,(R Z6264 u77 77),Z1206,Z1206⟩,⟨Z2295,(R Z7292 u116 116),Z2295,Z2295⟩,Z3868⟩,⟨⟨(R u76 Z591 76),(R Z5648 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1495 u94 94),Z6504,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2669,Z7775,Z2669,Z2669⟩,(R Z4502 u100 100)⟩,⟨⟨Z811,(R Z5784 u117 117),Z811,Z811⟩,⟨Z1758,Z6735,Z1758,Z1758⟩,(R u121 Z2954 121),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5052 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z5847 u112 112) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1832,(R Z6808 u28 28),Z1832,Z1832⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z288,(R Z5353 u100 100),Z288,Z288⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6092,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2105 u43 43),(R (R Z6994 u28 28) u99 99),(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3441⟩,⟨⟨Z459,(R Z5559 u112 112),Z459,Z459⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6342 u116 116),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7466 u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4227 u112 112)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5688 u100 100) u112 112),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6566 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u126 Z2818 126),(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5243 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,Z5960,Z915,Z915⟩,⟨Z1902,(R Z6854 u116 116),Z1902,Z1902⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u7 Z314 7),Z5376,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z6168,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7078,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R u76 Z482 76),(R Z5587 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6404,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2576,(R (R Z7595 u28 28) u116 116),Z2576,Z2576⟩,Z4371⟩,⟨⟨(R u7 Z720 7),Z5730,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u94 94),(R Z6632 u99 99),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2858,(R Z4713 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5285 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),Z6000,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1960,Z6886,Z1960,Z1960⟩,Z3323⟩,⟨⟨(R u7 Z335 7),Z5405,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z6224,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z7172 u116 116),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3651⟩,⟨⟨(R u76 Z579 76),(R Z5625 u112 112),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6456 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2629,(R Z7740 u28 28),Z2629,Z2629⟩,Z4457⟩,⟨⟨Z778,(R Z5769 u112 112),Z778,Z778⟩,⟨Z1713,Z6713,Z1713,Z1713⟩,(R u104 Z2920 104),Z4977⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5310,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1047,Z6042,Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z6920 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3378⟩,⟨⟨(R u1 Z389 1),Z5518,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R Z6280 u77 77),Z1210,Z1210⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7305 u77 77) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4067⟩,⟨⟨(R u76 Z596 76),(R Z5658 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,Z6520,Z1553,Z1553⟩,⟨Z2677,Z7795,Z2677,Z2677⟩,Z4543⟩,⟨⟨(R u1 Z825 1),(R Z5821 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u100 100),(R Z6746 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2958 121),Z5030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z5854,Z895,Z895⟩,⟨(R (R Z1841 u40 40) u164 164),Z6814,(R (R Z1841 u40 40) u164 164),(R (R Z1841 u40 40) u164 164)⟩,(R Z3118 u116 116)⟩,⟨⟨Z292,(R Z5358 u100 100),Z292,Z292⟩,⟨Z1108,Z6104,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z7009 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3469⟩,⟨⟨(R Z464 u12 12),Z5564,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6354,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2507,(R Z7491 u28 28),Z2507,Z2507⟩,Z4262⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R Z5693 u100 100),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6580,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2828,(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5251 u100 100) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z944 84),Z5970,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6861 u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z319 71),(R Z5390 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z6184,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u110 110),(R Z7100 u99 99),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3546⟩,⟨⟨Z486,(R Z5593 u100 100),Z486,Z486⟩,⟨(R Z1337 u94 94),Z6416,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7614 u99 99),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u71 Z736 71),Z5741,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R Z6650 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2875 u117 117) u127 127),(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5293 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6008,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1969,Z6890,Z1969,Z1969⟩,Z3327⟩,⟨⟨(R u7 Z340 7),Z5410,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z6234 u77 77),Z1182,Z1182⟩,⟨Z2253,(R Z7220 u99 99),Z2253,Z2253⟩,Z3725⟩,⟨⟨(R u76 Z583 76),(R (R Z5634 u112 112) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1447,Z6472,Z1447,Z1447⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7750 u28 28) u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R Z4473 u100 100)⟩,⟨⟨(R u76 Z785 76),Z5774,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1729,Z6718,Z1729,Z1729⟩,(R u57 Z2946 57),Z4989⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5336 u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1060,Z6052,Z1060,Z1060⟩,⟨(R u104 Z2072 104),(R Z6926 u77 77),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3386⟩,⟨⟨(R u1 Z404 1),(R (R Z5525 u100 100) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1217,Z6296,Z1217,Z1217⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z7409 u116 116),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,(R Z4095 u112 112)⟩,⟨⟨Z609,(R Z5666 u100 100),Z609,Z609⟩,⟨(R u63 Z1562 63),Z6532,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2731,(R (R Z7801 u99 99) u116 116),Z2731,Z2731⟩,Z4571⟩,⟨⟨(R u65 Z843 65),(R Z5828 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R Z6757 u99 99),Z1771,Z1771⟩,(R u121 Z2962 121),Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5223 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z5860,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,(R Z6837 u116 116),Z1879,Z1879⟩,(R Z3123 u116 116)⟩,⟨⟨(R Z296 u69 69),Z5363,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1121,Z6124,Z1121,Z1121⟩,⟨(R u121 Z2126 121),(R Z7021 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489⟩,⟨⟨Z472,Z5574,Z472,Z472⟩,⟨(R u121 Z1279 121),(R Z6364 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2524 57),(R Z7578 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4283⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5698 u100 100) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1638,Z6600,Z1638,Z1638⟩,(R u63 Z2833 63),Z4683⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5255 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z5984,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,(R Z6866 u99 99),Z1931,Z1931⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z327 71),Z5395,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z6196 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u110 110),(R Z7126 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3613⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5606,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u27 Z1352 27),Z6428,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R Z2610 u116 116),Z7652,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4421 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5748 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1678 1),(R Z6668 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2885,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5299 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z6022 u116 116),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z6894 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3353⟩,⟨⟨(R u71 Z363 71),(R Z5509 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,(R Z6248 u77 77),Z1198,Z1198⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7270 u116 116),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3823⟩,⟨⟨(R u76 Z587 76),(R Z5643 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6492,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z7764 u28 28) u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u76 Z796 76),(R Z5779 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1746,Z6725,Z1746,Z1746⟩,(R u121 Z2950 121),(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5342,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6060,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6936 u28 28),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,Z3413⟩,⟨⟨(R u65 Z422 65),(R Z5529 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z6310 u28 28),Z1223,Z1223⟩,⟨(R u63 Z2404 63),(R Z7434 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4103⟩,⟨⟨Z621,(R Z5670 u100 100),Z621,Z621⟩,⟨(R u63 (R u27 Z1572 27) 63),(R (R Z6544 u28 28) u99 99),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7827 u99 99),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4630⟩,⟨⟨(R u65 Z854 65),(R Z5833 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R (R Z6772 u77 77) u99 99),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5040 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5047 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z871,(R Z5841 u112 112),Z871,Z871⟩,⟨Z1826,(R Z6791 u116 116),Z1826,Z1826⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z269,(R Z5348 u117 117),Z269,Z269⟩,⟨Z1082,(R Z6074 u99 99),Z1082,Z1082⟩,⟨(R u57 Z2091 57),(R Z6961 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3427⟩,⟨⟨Z446,Z5545,Z446,Z446⟩,⟨Z1228,(R Z6324 u99 99),Z1228,Z1228⟩,⟨(R u107 Z2440 107),(R (R Z7446 u28 28) u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4199⟩,⟨⟨Z654,(R Z5684 u100 100),Z654,Z654⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6560 u28 28),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u126 Z2813 126),(R Z7851 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5235 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z5954,Z908,Z908⟩,⟨Z1897,(R Z6847 u28 28),Z1897,Z1897⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z305 7),Z5371,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),Z6138,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,(R Z7072 u28 28),Z2151,Z2151⟩,Z3505⟩,⟨⟨(R u76 Z479 76),(R Z5581 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6394 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2547 121),(R Z7591 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4305⟩,⟨⟨(R u7 Z714 7),(R Z5705 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1651,(R Z6622 u116 116),Z1651,Z1651⟩,(R u63 Z2843 63),Z4702⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5273 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z5994,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1951 104),(R Z6883 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3320⟩,⟨⟨(R u71 Z332 71),(R Z5401 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z6208 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R (R Z7156 u99 99) u116 116),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,Z3645⟩,⟨⟨(R u76 Z576 76),(R Z5613 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z6448,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨Z2620,(R (R Z7716 u99 99) u116 116),Z2620,Z2620⟩,Z4439⟩,⟨⟨Z768,Z5765,Z768,Z768⟩,⟨(R u65 Z1704 65),Z6708,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u104 Z2907 104),(R Z4967 u100 100)⟩⟩,⟨⟨⟨Z141,Z5305,Z141,Z141⟩,⟨Z1038,Z6036,Z1038,Z1038⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6900,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3373⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5515,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1207 u20 20),(R (R Z6268 u77 77) u99 99),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2310,(R Z7299 u77 77),Z2310,Z2310⟩,Z3955⟩,⟨⟨(R u76 Z592 76),Z5650,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z6506 u99 99),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2671,(R Z7778 u99 99),Z2671,Z2671⟩,(R Z4506 u100 100)⟩,⟨⟨(R u1 Z814 1),Z5786,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u100 100),Z6740,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2955 121),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5054,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),(R (R Z5848 u112 112) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,Z6809,Z1833,Z1833⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z289,(R Z5355 u100 100),Z289,Z289⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6094 u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3443⟩,⟨⟨Z460,Z5560,Z460,Z460⟩,⟨(R u57 Z1242 57),(R Z6344 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z7472 u99 99) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5689 u100 100) u112 112) u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R Z6568 u28 28),Z1606,Z1606⟩,Z2825,(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5245,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z917,Z5962,Z917,Z917⟩,⟨Z1908,(R Z6856 u99 99),Z1908,Z1908⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z315 7),(R Z5378 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z6172 u77 77),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7079,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨Z483,(R Z5588 u100 100),Z483,Z483⟩,⟨Z1322,Z6408,Z1322,Z1322⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7596 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4391⟩,⟨⟨(R u7 Z722 7),(R Z5735 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1656 u94 94),(R Z6644 u99 99),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R Z2872 u117 117) u127 127),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5287,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R Z6002 u99 99),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1962 104),Z6887,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3324⟩,⟨⟨(R u7 Z336 7),Z5406,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z6226 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z7195 u99 99),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,Z3663⟩,⟨⟨(R u76 Z580 76),(R Z5628 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6460,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2632,(R (R Z7741 u28 28) u99 99),Z2632,Z2632⟩,Z4459⟩,⟨⟨(R Z779 u12 12),(R (R Z5770 u112 112) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1723,Z6714,Z1723,Z1723⟩,(R u104 Z2924 104),(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5327,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1049,Z6044,Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z6923 u77 77),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382⟩,⟨⟨(R u1 Z392 1),Z5519,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z6284 u77 77),Z1212,Z1212⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7322 u28 28) u77 77),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4071⟩,⟨⟨(R u76 Z597 76),(R Z5661 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u27 Z1554 27),Z6524,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2678,(R Z7796 u116 116),Z2678,Z2678⟩,Z4547⟩,⟨⟨(R u1 Z828 1),(R Z5824 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1763,Z6749,Z1763,Z1763⟩,(R u121 Z2959 121),Z5031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5201 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z5855,Z897,Z897⟩,⟨Z1871,(R Z6816 u116 116),Z1871,Z1871⟩,(R Z3119 u116 116)⟩,⟨⟨Z293,(R (R Z5359 u100 100) u117 117),Z293,Z293⟩,⟨Z1112,(R Z6108 u77 77),Z1112,Z1112⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7016 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3471⟩,⟨⟨(R u76 Z467 76),(R Z5566 u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1268 121),Z6356,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2509 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4263⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z5694 u100 100) u117 117),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6592,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2829,Z4674⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5252 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z5972,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6862,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z320 71),Z5391,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z6188,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u110 110),(R Z7105 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3547⟩,⟨⟨Z491,(R (R Z5594 u100 100) u117 117),Z491,Z491⟩,⟨Z1338,Z6420,Z1338,Z1338⟩,⟨Z2596,(R (R Z7616 u99 99) u116 116),Z2596,Z2596⟩,Z4411⟩,⟨⟨(R u71 Z739 71),(R Z5743 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z6652 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2876 u127 127),Z4932⟩⟩,⟨⟨⟨Z88,(R (R Z5294 u112 112) u117 117),Z88,Z88⟩,⟨(R (R u84 Z1020 84) u116 116),Z6014,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1975 u110 110),(R Z6891 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3328⟩,⟨⟨(R u7 Z342 7),(R Z5412 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,(R Z6236 u77 77),Z1184,Z1184⟩,⟨Z2254,(R Z7225 u116 116),Z2254,Z2254⟩,Z3729⟩,⟨⟨(R u76 Z584 76),(R Z5636 u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1461,Z6480,Z1461,Z1461⟩,⟨(R Z2661 u116 116),(R (R (R Z7752 u28 28) u99 99) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4474 u100 100)⟩,⟨⟨Z787,(R Z5775 u117 117),Z787,Z787⟩,⟨Z1734,Z6720,Z1734,Z1734⟩,(R u57 Z2947 57),(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5338,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u69 69),Z6054,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z6929 u77 77),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,Z3388⟩,⟨⟨(R u1 Z405 1),(R Z5526 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1219 84),Z6300,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z7413 u28 28),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z4098⟩,⟨⟨Z615,(R Z5667 u100 100),Z615,Z615⟩,⟨(R u27 Z1564 27),(R Z6536 u28 28),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2735,(R Z7802 u99 99),Z2735,Z2735⟩,Z4582⟩,⟨⟨(R u65 Z845 65),Z5829,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z6760,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2963 121),(R Z5036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z5863 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,(R Z6840 u28 28),Z1885,Z1885⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z297 u69 69),Z5365,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1123 u94 94),Z6128,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),(R Z7046 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨Z473,Z5575,Z473,Z473⟩,⟨(R u121 Z1280 121),Z6368,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2525 57),Z7587,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4286 u112 112)⟩,⟨⟨Z705,(R Z5699 u100 100),Z705,Z705⟩,⟨Z1639,(R Z6602 u99 99),Z1639,Z1639⟩,(R u63 Z2836 63),Z4686⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5256 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z5986,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6870,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z5397 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z6200,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2216 107),(R Z7145 u99 99),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3633⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5609,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u27 Z1353 27),Z6440,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2611,Z7654,Z2611,Z2611⟩,(R Z4422 u100 100)⟩,⟨⟨(R u71 Z751 71),Z5750,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z6672,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5300,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1024,(R Z6024 u116 116),Z1024,Z1024⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3355⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5510,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1202,(R Z6252 u77 77),Z1202,Z1202⟩,⟨(R u107 Z2271 107),(R Z7274 u99 99),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3824⟩,⟨⟨(R u76 Z588 76),Z5644,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6494 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2665 u99 99),(R (R Z7768 u28 28) u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4494 u100 100)⟩,⟨⟨Z798,Z5780,Z798,Z798⟩,⟨Z1755,(R Z6729 u116 116),Z1755,Z1755⟩,(R u121 Z2951 121),(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨Z247,Z5344,Z247,Z247⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z6062 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6938,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,Z3415⟩,⟨⟨(R u65 Z427 65),(R Z5530 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,(R Z6312 u28 28),Z1224,Z1224⟩,⟨(R u63 Z2409 63),(R Z7437 u99 99),(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R Z4107 u117 117)⟩,⟨⟨Z623,(R (R Z5680 u100 100) u112 112),Z623,Z623⟩,⟨Z1581,(R Z6546 u28 28),Z1581,Z1581⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7828 u99 99) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4631⟩,⟨⟨(R u65 Z856 65),Z5835,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),Z6782,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 (R u121 Z2997 121) 126),Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5048,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z881,(R Z5844 u112 112),Z881,Z881⟩,⟨Z1827,Z6798,Z1827,Z1827⟩,Z3071⟩,⟨⟨Z270,Z5350,Z270,Z270⟩,⟨Z1088,(R Z6076 u99 99),Z1088,Z1088⟩,⟨(R u57 Z2093 57),(R Z6964 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3428⟩,⟨⟨Z450,(R Z5547 u117 117),Z450,Z450⟩,⟨Z1232,Z6328,Z1232,Z1232⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7451 u28 28) u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,(R Z4206 u100 100)⟩,⟨⟨Z657,(R Z5685 u100 100),Z657,Z657⟩,⟨(R Z1603 u127 127),(R (R Z6562 u28 28) u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u126 Z2815 126),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5237,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z5956,Z909,Z909⟩,⟨Z1898,Z6848,Z1898,Z1898⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z306 7),Z5374,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z6142 u99 99),Z1129,Z1129⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7074,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨(R u76 Z480 76),(R Z5582 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6396 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2548 121),(R Z7593 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4306⟩,⟨⟨(R u7 Z716 7),(R Z5710 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1653 u94 94),(R Z6624 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2848,Z4703⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5274,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),Z5996,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1954 104),Z6884,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3321⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5403,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1169 71),Z6212,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z7161 u116 116),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,Z3647⟩,⟨⟨(R u76 Z577 76),Z5614,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1431 84),Z6450,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2623,(R (R Z7734 u28 28) u99 99),Z2623,Z2623⟩,(R Z4443 u112 112)⟩,⟨⟨Z773,Z5766,Z773,Z773⟩,⟨(R Z1706 u99 99),(R Z6710 u116 116),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u104 Z2912 104),Z4971⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5307 u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1044,(R Z6038 u77 77),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6910 u99 99),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3375⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5516,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1208 u20 20),(R Z6270 u77 77),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2313,(R (R Z7300 u77 77) u99 99),Z2313,Z2313⟩,Z4055⟩,⟨⟨(R u76 Z594 76),(R Z5653 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z6508 u99 99),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2672,(R Z7779 u99 99),Z2672,Z2672⟩,Z4531⟩,⟨⟨(R u1 Z817 1),(R Z5817 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),(R Z6741 u99 99),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2956 121),(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5196 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),(R Z5850 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,Z6810,Z1834,Z1834⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z290,(R (R Z5356 u100 100) u112 112),Z290,Z290⟩,⟨Z1103,(R Z6096 u116 116),Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z7001,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨(R Z461 u12 12),Z5561,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1244 57),Z6348,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7487,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4246⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5690 u100 100) u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z6572,Z1614,Z1614⟩,Z2826,(R Z4665 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5248 u100 100),Z35,Z35⟩,⟨(R u27 Z935 27),Z5964,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1919 u69 69),Z6857,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z316 7),Z5379,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z6176,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z7080 u116 116),Z2171,Z2171⟩,Z3524⟩,⟨⟨Z484,(R (R Z5591 u100 100) u112 112),Z484,Z484⟩,⟨Z1328,(R Z6410 u28 28),Z1328,Z1328⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7602,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4399⟩,⟨⟨(R u7 Z723 7),(R Z5736 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u94 94),(R (R Z6646 u99 99) u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R Z2873 u117 117) u127 127),Z4722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5288 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R Z6004 u99 99),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1963 104),Z6888,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3325⟩,⟨⟨(R u7 Z337 7),(R Z5408 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z6228 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z7200 u116 116),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3666⟩,⟨⟨(R u76 Z581 76),Z5630,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 Z1438 84),Z6464,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2652,(R Z7744 u28 28),Z2652,Z2652⟩,Z4462⟩,⟨⟨(R Z780 u12 12),(R Z5771 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1724,(R Z6715 u77 77),Z1724,Z1724⟩,(R Z2926 u116 116),Z4983⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5328 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1051,Z6046,Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R Z6924 u77 77),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384⟩,⟨⟨(R u1 Z396 1),(R Z5522 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),(R (R Z6288 u77 77) u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z7355 u28 28) u77 77) u99 99),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4079⟩,⟨⟨Z605,(R Z5664 u100 100),Z605,Z605⟩,⟨(R u63 Z1557 63),(R Z6526 u116 116),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2680,(R Z7797 u99 99),Z2680,Z2680⟩,(R Z4562 u112 112)⟩,⟨⟨(R u1 Z830 1),Z5825,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1764 u100 100),Z6751,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2960 121),(R Z5032 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z5857 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1876,(R Z6822 u99 99),Z1876,Z1876⟩,Z3120⟩,⟨⟨(R Z294 u69 69),(R Z5360 u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1114,Z6116,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7018 u99 99),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3472⟩,⟨⟨(R u76 Z469 76),(R Z5570 u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),Z6358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2512 57),Z7531,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4266 u100 100)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R Z5695 u100 100),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6594 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u63 Z2830 63),Z4675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5253 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),Z5976,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6863 u99 99),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z321 71),(R Z5393 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z6192,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,(R Z7116 u116 116),Z2186,Z2186⟩,Z3548⟩,⟨⟨Z493,(R Z5595 u100 100),Z493,Z493⟩,⟨(R Z1339 u94 94),(R Z6422 u99 99),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2607 u116 116),(R Z7628 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4413⟩,⟨⟨(R u71 Z740 71),Z5744,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z6664,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2877 u117 117) u127 127),Z4934⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5295 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6016,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1977,Z6892,Z1977,Z1977⟩,Z3351⟩,⟨⟨(R u71 Z361 71),(R Z5413 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,(R Z6240 u77 77),Z1196,Z1196⟩,⟨Z2256,(R (R Z7255 u28 28) u116 116),Z2256,Z2256⟩,Z3752⟩,⟨⟨(R u76 Z585 76),(R Z5639 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1464,Z6484,Z1464,Z1464⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z7753 u28 28) u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z4475 u100 100)⟩,⟨⟨(R u76 Z790 76),Z5776,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1743,Z6723,Z1743,Z1743⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R Z4995 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5340 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6056,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z6931 u77 77),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,Z3390⟩,⟨⟨(R u65 Z415 65),(R Z5527 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z6304,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2347 u77 77),(R Z7416 u99 99),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z4099⟩,⟨⟨Z618,(R (R Z5668 u100 100) u117 117),Z618,Z618⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z6538 u28 28),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2738,(R Z7813 u116 116),Z2738,Z2738⟩,Z4583⟩,⟨⟨(R u65 Z847 65),Z5830,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z6762 u116 116),Z1788,Z1788⟩,(R u121 Z2964 121),(R (R Z5038 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5230,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z5864 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,(R (R Z6841 u28 28) u99 99),Z1893,Z1893⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R Z298 u69 69),(R Z5366 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1124 u94 94),(R Z6130 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,(R Z7051 u116 116),Z2136,Z2136⟩,Z3500⟩,⟨⟨Z476,(R Z5577 u117 117),Z476,Z476⟩,⟨(R Z1282 u91 91),(R Z6374 u99 99),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2535 121),(R Z7588 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4291⟩,⟨⟨(R u7 Z707 7),(R Z5700 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z6604 u99 99),Z1640,Z1640⟩,(R u63 Z2839 63),Z4687⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5266,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),Z5988,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6872 u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3317⟩,⟨⟨(R u71 Z329 71),(R Z5398 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z6202,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2221 107),Z7149,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3635⟩,⟨⟨(R u76 Z573 76),(R Z5610 u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u27 Z1358 27),(R Z6442 u116 116),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2612 u116 116),Z7659,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4427⟩,⟨⟨(R Z754 u77 77),(R Z5761 u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u65 Z1694 65),(R Z6694 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5301,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,Z6028,Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z6897,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3357⟩,⟨⟨(R u71 Z366 71),Z5511,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R (R Z6256 u28 28) u77 77),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7276 u99 99) u116 116),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3854⟩,⟨⟨(R u76 Z589 76),Z5645,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6496 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2667,Z7772,Z2667,Z2667⟩,(R Z4495 u100 100)⟩,⟨⟨(R u76 Z801 76),Z5781,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1756,(R Z6732 u77 77),Z1756,Z1756⟩,(R u121 Z2952 121),(R Z4999 u100 100)⟩⟩,⟨⟨⟨Z263,(R Z5345 u112 112),Z263,Z263⟩,⟨Z1076,(R Z6064 u28 28),Z1076,Z1076⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R Z6939 u99 99),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,Z3422⟩,⟨⟨(R u65 Z428 65),(R Z5538 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),Z6316,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u63 Z2411 63),(R Z7442 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4111⟩,⟨⟨Z625,(R Z5681 u100 100),Z625,Z625⟩,⟨Z1582,(R Z6548 u28 28),Z1582,Z1582⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7832 u99 99) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4641⟩,⟨⟨Z859,(R Z5838 u112 112),Z859,Z859⟩,⟨Z1820,(R Z6783 u28 28),Z1820,Z1820⟩,(R u126 (R u121 Z2998 121) 126),(R Z5043 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30637 ok30637)
