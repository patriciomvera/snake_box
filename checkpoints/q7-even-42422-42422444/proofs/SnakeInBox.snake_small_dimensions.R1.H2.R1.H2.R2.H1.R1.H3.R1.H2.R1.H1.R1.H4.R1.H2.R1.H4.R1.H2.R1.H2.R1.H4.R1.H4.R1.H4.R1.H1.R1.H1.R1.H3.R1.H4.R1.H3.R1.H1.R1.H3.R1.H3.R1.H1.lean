import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s39129 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178845) (lf 7305649318299359805448) (lf 155653)) (node (lf 53330676293657) (lf 1035945571368353878) (lf 108863999901766) (lf 53330676293657)) (node (lf 869298094524989600) (lf 9150548925446248644652) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1876069) (lf 1026938369496268886) (lf 1876069) (lf 1876069))) (node (node (lf 13490135177) (lf 1026904284635267083) (lf 720652912099065868) (lf 13490135177)) (node (lf 15503581351) (lf 131950724382826) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 8855473082258443518004) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317645164718) (lf 1117024657037197418) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812111379) (lf 963869285364187188) (lf 6272631657866327261206) (lf 1812111379)) (node (lf 7449468967) (lf 8412580072309605793816) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 9150620988537844842550) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 1130494776270176282) (lf 2056381) (lf 2056381))) (node (node (lf 101715631349911) (lf 9060565050) (lf 909828290536620064) (lf 101715631349911)) (node (lf 11437512780695877238806) (lf 1116978477548388380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106505241) (lf 8486403099391829803072) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195173) (lf 1130512371275055172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3457387) (lf 8781415865796572561416) (lf 1597575)) (node (lf 1008911880453030032) (lf 9329000538) (lf 8781560015069509140550) (lf 1008911880453030032)) (node (lf 14161600707) (lf 1116987274044571692) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 1117010363788755030) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887652990688889487364) (lf 85765799510027) (lf 101164465717260) (lf 9887652990688889487364)) (node (lf 96768164659336) (lf 136348771008632) (lf 96768164659336) (lf 96768164659336)) (node (lf 5973286921) (lf 100062672142390) (lf 5973286921) (lf 5973286921)) (node (lf 1153054011731837104) (lf 1130514566271811592) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339626131) (lf 100059450884103) (lf 7674737329858134196246) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 8855401009271242670104) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595529) (lf 1116998268757737530) (lf 132505178595529) (lf 132505178595529)) (node (lf 3195139) (lf 1130511269347491872) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 105559156588551) (lf 7453250307880231714852) (lf 85231410240267290920763402)) (node (lf 106115288719513) (lf 8855337961075482624028) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690034775) (lf 1116998268757950528) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 1130534362313244752) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 891787498916200456) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 123154631311456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495621) (lf 8265006135112823734324) (lf 13490495621) (lf 13490495621)) (node (lf 8121098341) (lf 136347495776346) (lf 8121098341) (lf 8121098341))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 6051207677487115059220) (lf 1187975)) (node (lf 1417261) (lf 7896017195049270280216) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063694858) (lf 8412616117599299239990) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056371) (lf 1130514566540247052) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 1035927979182309430) (lf 7305658335394219212826) (lf 84023517438318590189256710)) (node (lf 132504104607889) (lf 1026904286380720152) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 123151745499194) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 1130496976098770982) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 1080969471201902603) (lf 891803991590617126) (lf 10477894764999764770828)) (node (lf 3959775259) (lf 9150593952646429409308) (lf 3959775259) (lf 3959775259)) (node (lf 15034212558) (lf 1080969471202246720) (lf 15034212558) (lf 15034212558)) (node (lf 3162431) (lf 828743704423596040) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1122439) (lf 819738704125280280) (lf 6493929530858903093260) (lf 1122439)) (node (lf 15369281669) (lf 1117018059967332363) (lf 15369281669) (lf 15369281669)) (node (lf 118210990497987) (lf 98963160776756) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941677) (lf 9150666047623862812768) (lf 1941677) (lf 1941677))) (node (node (lf 5435957257) (lf 94567328989228) (lf 6494019607249497178132) (lf 5435957257)) (node (lf 103915460010125) (lf 819738703521300504) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1080963973643976758) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 1130534358286712852) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346069) (lf 109960491499578) (lf 7674737332057157451802) (lf 48929945346069)) (node (lf 169328347856932) (lf 810733703289798684) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511432038939215151174) (lf 1117018059967332410) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 138000118513706) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 1035937872303685643) (lf 8781559999676346351658) (lf 2214846491)) (node (lf 8523309111) (lf 8412535047308448284716) (lf 8523309111) (lf 8523309111)) (node (lf 123709957996704) (lf 8412724213885960978504) (lf 123709957996704) (lf 123709957996704)) (node (lf 3195211) (lf 6125012661583527231496) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 6272640657369000624136) (lf 286739)) (node (lf 87046201075363972919787536) (lf 1117010364392734806) (lf 114361558040656) (lf 87046201075363972919787536)) (node (lf 1153027619828400288) (lf 9150593961442522431532) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 129757741859012) (lf 117656200626262) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 221195) (lf 1080947482513244184) (lf 7305658327697637818380) (lf 221195)) (node (lf 11879637157) (lf 8456585227) (lf 11879637157) (lf 11879637157)) (node (lf 5973286983) (lf 1116991671688314932) (lf 5973286983) (lf 5973286983)) (node (lf 1974385) (lf 1130480481410842632) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1026919680415924276) (lf 8191102048734865047574) (lf 12013707411)) (node (lf 16040468655) (lf 864774699795087384) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 100064014712886) (lf 1712209) (lf 1712209)) (node (lf 140754267504828) (lf 1130511268944838682) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 101715094446217) (lf 131948912001035) (lf 7305793446681575456800) (lf 101715094446217)) (node (lf 135801968320663) (lf 864776896402423836) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 963875879414054976) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 1130534361507938372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3482023) (lf 8781442887394336833544) (lf 1335443)) (node (lf 2886000675) (lf 136347495645195) (lf 1071965570348023878) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 8855256909476329340980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 1117015860944044122) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11611021453) (lf 864776899690758172) (lf 891789697939456012) (lf 11611021453)) (node (lf 1400875) (lf 8264843990133075312664) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 7379562420672666271798) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011597390000) (lf 1130534357481406472) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 99516339658901) (lf 864791193073483830) (lf 936831191771381782) (lf 99516339658901)) (node (lf 132503030849709) (lf 1026904284635807768) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 1026930672914726970) (lf 16175079633) (lf 16175079633)) (node (lf 3293443) (lf 137999447425056) (lf 3293443) (lf 3293443))) (node (node (lf 10470252682) (lf 1008911876090232843) (lf 999900283352629284) (lf 10470252682)) (node (lf 136901614297241) (lf 8412679153700431380508) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701903) (lf 8855446067257749012544) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375413) (lf 5534653800828964536328) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 8191264170624869285896) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 1117015860944044043) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1876165) (lf 9150449850652492824628) (lf 1876165) (lf 1876165)) (node (lf 1621357445350457416) (lf 136347898544218) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1695883) (lf 810742500255236140) (lf 675621313871790100) (lf 1695883)) (node (lf 26941055082509) (lf 8486313005409049673752) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415693) (lf 9150485880549023481910) (lf 14027415693) (lf 14027415693)) (node (lf 1126035161941164210) (lf 1130485979774369812) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 100615582834835) (lf 1080963975187660854) (lf 7305676349792728727578) (lf 100615582834835)) (node (lf 3959857203) (lf 83571340296216) (lf 3959857203) (lf 3959857203)) (node (lf 14161584277) (lf 131948912263226) (lf 14161584277) (lf 14161584277)) (node (lf 3326221) (lf 1130512369261789222) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 1116998270033264704) (lf 8781650069469870669862) (lf 86322065875085)) (node (lf 12953559197) (lf 8855464061865049227292) (lf 12953559197) (lf 12953559197)) (node (lf 6510338129) (lf 1116998269160849472) (lf 6510338129) (lf 6510338129)) (node (lf 3408193) (lf 8191020976244990836744) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 83572212318232) (lf 675616915825278988) (lf 1122313)) (node (lf 8412526040113556504708) (lf 125353654730852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 8412724202890844700724) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929871) (lf 9150621013826612281444) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 891794095985967124) (lf 9731940489)) (node (lf 8707709976289488486540) (lf 83568923983896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 8486511180285328752694) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 1130494776001740822) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 9060433978) (lf 8781559990880253329434) (lf 18143619751945)) (node (lf 99517816152213) (lf 8412535038512355262492) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 1117019159478976570) (lf 135804653068487) (lf 135804653068487)) (node (lf 3408153) (lf 1130511270421233712) (lf 3408153) (lf 3408153))) (node (node (lf 253979) (lf 1117002667811340360) (lf 1071957878195994672) (lf 253979)) (node (lf 11732696719620319854622) (lf 864785690750566444) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 1859683) (lf 8486529204579442917448) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 693629115311538184) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 747672310840082440) (lf 1106053)) (node (lf 123708011454621) (lf 117657073336406) (lf 1071978769453793374) (lf 123708011454621)) (node (lf 5033730115) (lf 9150611975841031946284) (lf 5033730115) (lf 5033730115)) (node (lf 129757741613220) (lf 1008923972731666518) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1269899) (lf 1116976279532273688) (lf 7305676342096147333132) (lf 1269899)) (node (lf 11879637129) (lf 1117024658312331376) (lf 11879637129) (lf 11879637129)) (node (lf 5436416069) (lf 1116991672091082804) (lf 5436416069) (lf 5436416069)) (node (lf 7583965233) (lf 1130491476527284232) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161207443) (lf 98965375500340) (lf 792716003695263766) (lf 14161207443)) (node (lf 1071953480082866342) (lf 8486403077401597247512) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12396644407632502259728) (lf 900825483422728250) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018081) (lf 137999044771866) (lf 17249018081) (lf 17249018081))) (node (node (lf 828746454143238280) (lf 136348770959418) (lf 8191246169420499304480) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 864776897476165660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107521051) (lf 8855401031261475225664) (lf 6107521051) (lf 6107521051)) (node (lf 3195179) (lf 1130525565549002822) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3506547) (lf 936849886690279432) (lf 1089541)) (node (lf 11476967587) (lf 9329164378) (lf 999913472794493008) (lf 11476967587)) (node (lf 13490495683) (lf 98962086772788) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720617126) (lf 1080989262411497562) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6346382602072256233604) (lf 85771235835932) (lf 8191264172823892541452) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 702645113209454616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514207752328) (lf 8412580088802280210486) (lf 110514207752328) (lf 110514207752328)) (node (lf 679987) (lf 1130491476795719692) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 963870384875814966) (lf 6272613645666841002010) (lf 99516339626117)) (node (lf 12953460909) (lf 8412724187497681911832) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 109959619084346) (lf 123709085524113) (lf 123709085524113)) (node (lf 3514795) (lf 1130496975964553252) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 1035933476472012864) (lf 7305676356389798494246) (lf 18143888236565)) (node (lf 12416622745) (lf 1026906483659063324) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 1026926275271098432) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506485) (lf 6272523563778688778248) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 8781650052977196253192) (lf 11074183301)) (node (lf 15369281699) (lf 123154631475296) (lf 15369281699) (lf 15369281699)) (node (lf 47833655337027) (lf 900818888634728500) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630363545429098538) (lf 9150612004428334268512) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 927837190414745734) (lf 864785690750451723) (lf 6493947549655459119124) (lf 927837190414745734)) (node (lf 1351106279510409228) (lf 819738698957897752) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15906414733) (lf 8486466144289054965814) (lf 15906414733) (lf 15906414733)) (node (lf 8121147479) (lf 1130494775867523092) (lf 8121147479) (lf 8121147479))) (node (node (lf 819738705199775878) (lf 100064618856502) (lf 8781415875692177211418) (lf 819738705199775878)) (node (lf 3959840803) (lf 774704901707366428) (lf 3959840803) (lf 3959840803)) (node (lf 14094467220) (lf 1035951066443415610) (lf 14094467220) (lf 14094467220)) (node (lf 3260687) (lf 1130525563401519142) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638229) (lf 963880280480464968) (lf 792726998811541546) (lf 103914654638229)) (node (lf 864795044384964764) (lf 8855473069064303984668) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332689952801) (lf 9150548940839411433544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 6272568599774962565128) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 900803497418096664) (lf 6493947545257412608012) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 1080990361923141643) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 9150593965840568942644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324303) (lf 9150666049822886068324) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715081) (lf 819754091852234763) (lf 7305604289999667413014) (lf 10805715081)) (node (lf 3288719403) (lf 83569997725720) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1008906380545622070) (lf 7449862223) (lf 7449862223)) (node (lf 141303956299961) (lf 1130512368188047382) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10330573015638421454868) (lf 125351036928007) (lf 8781650062872800903194) (lf 10330573015638421454868)) (node (lf 846777897163571364) (lf 864776894657544220) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1108007568553951382) (lf 8456585274) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277083) (lf 138000521166896) (lf 3277083) (lf 3277083))) (node (node (lf 778271) (lf 117657073041494) (lf 8191291214212866113584) (lf 778271)) (node (lf 175926222913568) (lf 94565114003500) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 8855473093253559795784) (lf 7181459523) (lf 7181459523)) (node (lf 3342673) (lf 7231844327605877866504) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 828755799051681800) (lf 1597573)) (node (lf 864779649611399312) (lf 125353654517850) (lf 8191246189211708604484) (lf 864779649611399312)) (node (lf 13624713411) (lf 1080958476085968940) (lf 13624713411) (lf 13624713411)) (node (lf 7449927719) (lf 8855473100950141190230) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740152582149) (lf 774704907143184412) (lf 8781415867995595816972) (lf 24740152582149)) (node (lf 12416491657) (lf 131950724497520) (lf 12416491657) (lf 12416491657)) (node (lf 4899512329) (lf 100061598400566) (lf 4899512329) (lf 4899512329)) (node (lf 132507191877809) (lf 1130500272620437512) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 29139004497941) (lf 1116991672963498036) (lf 101165136805910) (lf 29139004497941)) (node (lf 62126769446957) (lf 963853889181499416) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448521) (lf 1026926274868150330) (lf 14027448521) (lf 14027448521)) (node (lf 17248821441) (lf 1130494776672829472) (lf 17248821441) (lf 17248821441))) (node (node (lf 50029725442067) (lf 900825487650652224) (lf 6272640672762163413028) (lf 50029725442067)) (node (lf 12416639157) (lf 7896107269240841109532) (lf 12416639157) (lf 12416639157)) (node (lf 745501) (lf 1026926274868363328) (lf 745501) (lf 745501)) (node (lf 3375405) (lf 1130525565817438282) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 7674728314962298044424) (lf 4630585349)) (node (lf 12013854883) (lf 1026943869671735392) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 1116991671687921716) (lf 15369543875) (lf 15369543875)) (node (lf 6913040457) (lf 1080990361923141722) (lf 6913040457) (lf 6913040457))) (node (node (lf 647199) (lf 1035913685531148316) (lf 999876089399148556) (lf 647199)) (node (lf 783720904639398026) (lf 9150359763266782461976) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979639883) (lf 864791192469504054) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 1130500272888872972) (lf 2023635) (lf 2023635))) (node (node (lf 6641530511650192507012) (lf 1026920779659116598) (lf 6272631660065350516762) (lf 6641530511650192507012)) (node (lf 132503030833297) (lf 1008889887871205400) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 1035945568885194810) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 1130514568150859812) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 105560230330379) (lf 999900283486847014) (lf 18143888187405)) (node (lf 136902151184537) (lf 85770363420700) (lf 136902151184537) (lf 136902151184537)) (node (lf 105785658223678075989245982) (lf 1035933474525855808) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391803) (lf 630578720528236552) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 702645114081869848) (lf 666609716570521612) (lf 73735)) (node (lf 11611185285) (lf 125353654567012) (lf 11611185285) (lf 11611185285)) (node (lf 98530627489893313900199942) (lf 8265105214304626065460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974509) (lf 1035951068054077536) (lf 1974509) (lf 1974509))) (node (node (lf 3288473613) (lf 1008900883859898412) (lf 7305631310497920057364) (lf 3288473613)) (node (lf 103915460059301) (lf 8264961083723387158552) (lf 103915460059301) (lf 103915460059301)) (node (lf 129755929673868) (lf 963870384271835190) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986798679) (lf 1130512368053829652) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 105557411708939) (lf 101165405241370) (lf 963870385950048390)) (node (lf 12282388643) (lf 810733700873879580) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 123153758814266) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 1130511270018580522) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228692) (lf 1008916277022687304) (lf 999900283755282474) (lf 846764701413228692)) (node (lf 8523358263) (lf 9150666010240467468316) (lf 8523358263) (lf 8523358263)) (node (lf 123710025113761) (lf 1035937872303833160) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227975) (lf 7453160220494521352200) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10268778629) (lf 83571944144920) (lf 8191048000041778364428) (lf 10268778629)) (node (lf 11745419427) (lf 1117019160754192486) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 8855464075059188760628) (lf 1646665) (lf 1646665)) (node (lf 132507192058063) (lf 126452293779558) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027071633) (lf 864790093561856052) (lf 828750302432985110) (lf 14027071633)) (node (lf 3154468903) (lf 7379562404179991855128) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 9150611981338590085174) (lf 16040730831) (lf 16040730831)) (node (lf 16712122552) (lf 1130525562327777302) (lf 16712122552) (lf 16712122552))) (node (node (lf 88520954929301) (lf 126452897726522) (lf 765699903489130528) (lf 88520954929301)) (node (lf 846777897163456660) (lf 1008892084880883740) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332287348809) (lf 7896107289032050409536) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 138002266783818) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777241) (lf 1026938371845161046) (lf 107764488273988) (lf 53328528777241)) (node (lf 106115288670369) (lf 864785693569187884) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 9150666034429723279432) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 720650713075810312) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 7453223270889304653832) (lf 286725)) (node (lf 87045020344130017658339344) (lf 117657073172566) (lf 999907981276201030) (lf 87045020344130017658339344)) (node (lf 1153027620096901296) (lf 963864886713696300) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778806309) (lf 1035945568885227606) (lf 6778806309) (lf 6778806309))) (node (node (lf 7379382255801213173892) (lf 1026904287253135384) (lf 6272631652368769122316) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 136347495776267) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 9150620987438333214772) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957436039342) (lf 131949851967594) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1812127763) (lf 98965106933812) (lf 6493992586751244533782) (lf 1812127763)) (node (lf 909359) (lf 8486367048604578218008) (lf 909359) (lf 909359)) (node (lf 16040714439) (lf 1035927978309894198) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 1130496975293464602) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462601) (lf 7114014731) (lf 936849888300892192) (lf 101715094462601)) (node (lf 101717107957927) (lf 85770363158556) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 8855337980866691924032) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227941) (lf 1130517868833275972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3506539) (lf 828759097586614280) (lf 1204363)) (node (lf 1335331) (lf 131950724382810) (lf 936857580050448454) (lf 1335331)) (node (lf 15235342531) (lf 7084369478396991160372) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 1026943867054456922) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887652997286160605194) (lf 85771235573788) (lf 1071957875780075532) (lf 9887652997286160605194)) (node (lf 101166211170440) (lf 6641530511643681980440) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912455614661) (lf 1080963973643714614) (lf 114912455614661) (lf 114912455614661)) (node (lf 1085498367919390896) (lf 1130517864806744072) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10537312403) (lf 100064618299446) (lf 891795195497594902) (lf 10537312403)) (node (lf 91882494649641645491191824) (lf 9150548914451132366872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101206729) (lf 105561572507706) (lf 15101206729) (lf 15101206729)) (node (lf 3227907) (lf 1130512368859136032) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 105562176700480) (lf 765702102512386084) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 9150485866255372320796) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701915) (lf 105561572720704) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 138003608223832) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 8191246156226359771144) (lf 9463472261)) (node (lf 1351717) (lf 1080987065200279648) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 8412580087702768582708) (lf 15369576645) (lf 15369576645)) (node (lf 7584129097) (lf 8456585306) (lf 7584129097) (lf 7584129097))) (node (node (lf 1433745) (lf 1116978478823964700) (lf 6272568606372032331796) (lf 1433745)) (node (lf 26941055131685) (lf 810731501850624024) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 8486403093894271664182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 1130517865075179532) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 100064618692662) (lf 747682206444732442) (lf 84023517546404981246148614)) (node (lf 8855301943827497320592) (lf 8855473066865280729112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 125351037190202) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 1130500274633703462) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 1080969473014235200) (lf 8191246172719034187814) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 1008892086894460956) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269340878) (lf 1116998268758081600) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211583) (lf 7305577260705321746440) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1237127) (lf 819738704393715736) (lf 828744804203675660) (lf 1237127)) (node (lf 125906229502117) (lf 1117018061242564708) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520195) (lf 1080962874132348980) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 1080987064327864416) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 1080958477897957420) (lf 765693306419363860) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 864774695634288664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 1116992771199811638) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 1130488178931875862) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768329) (lf 117656804573242) (lf 891797394520850458) (lf 18143619768329)) (node (lf 169328347856916) (lf 819740897981153308) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215151126) (lf 125352782102586) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 1130525563669954602) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1035937874786959432) (lf 891813893100847152) (lf 2214846487)) (node (lf 8523309103) (lf 819749697295401004) (lf 8523309103) (lf 8523309103)) (node (lf 140752589668512) (lf 8855446071655795523656) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260747) (lf 828747002958528520) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 828753600028393480) (lf 548883)) (node (lf 106113677893785) (lf 1117010364661170262) (lf 999913478834339920) (lf 106113677893785)) (node (lf 9445602263833815416992) (lf 1008900882987483180) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129757741858980) (lf 8412724221582542372950) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 352267) (lf 1080947480969019403) (lf 747674509863337996) (lf 352267)) (node (lf 12416508069) (lf 9329164394) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 98964503085108) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211025) (lf 1130484879457419272) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161191059) (lf 1035926877187244043) (lf 6494019608349008805910) (lf 14161191059)) (node (lf 11745452199) (lf 7896107267041817853976) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 9150666024534118629430) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735135) (lf 1130512368456482842) (lf 8523735135) (lf 8523735135))) (node (node (lf 101715631349897) (lf 131950724382778) (lf 7453376406470775062560) (lf 101715631349897)) (node (lf 828762948696850582) (lf 8265006121918684200988) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526426767385) (lf 8265105220901695832128) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 1130514570432561222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3539313) (lf 882806691161735176) (lf 1597587)) (node (lf 3422871587) (lf 136348770959450) (lf 8781650087062056714310) (lf 3422871587)) (node (lf 1613893) (lf 9150404814656219037748) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 123153758814298) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10537246853) (lf 900805696441352220) (lf 8781541968785162420236) (lf 10537246853)) (node (lf 32438747504683) (lf 8412417942723020161048) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362699792580) (lf 7896071254737473241142) (lf 114362699792580) (lf 114362699792580)) (node (lf 974947) (lf 1130484879725854732) (lf 974947) (lf 974947))) (node (node (lf 10537345173) (lf 864791188308672523) (lf 999881586957287446) (lf 10537345173)) (node (lf 12953460911) (lf 1080947480969560088) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 1035937872303685690) (lf 15101206673) (lf 15101206673)) (node (lf 3318163) (lf 1130525562998865952) (lf 3318163) (lf 3318163))) (node (node (lf 85772310036618) (lf 1008911878976176192) (lf 1071957877390688292) (lf 85772310036618)) (node (lf 12953526453) (lf 8855401011470265925660) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 9150593972437638709312) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 5682227753418909384712) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 936823495189987336) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 1117015862219309152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613957) (lf 7896107282434980642868) (lf 1613957) (lf 1613957)) (node (lf 1621361844068057160) (lf 8486529217773582450784) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 1433735) (lf 819749699509993516) (lf 8191029990041315360788) (lf 1433735)) (node (lf 1351106279510458404) (lf 8855247886883911794712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13624713357) (lf 900819989488533558) (lf 13624713357) (lf 13624713357)) (node (lf 2023543) (lf 1130488178797658132) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 1080963975456096310) (lf 7674611231267590848538) (lf 118207768879251)) (node (lf 3557187619) (lf 9150666008041444212760) (lf 3557187619) (lf 3557187619)) (node (lf 1720516) (lf 136347495645242) (lf 1720516) (lf 1720516)) (node (lf 3162383) (lf 1130514568285077542) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186389) (lf 105562176995392) (lf 828759099868315690) (lf 103914386186389)) (node (lf 12685058221) (lf 9150611967044938924060) (lf 12685058221) (lf 12685058221)) (node (lf 6510338081) (lf 8265105225299742343240) (lf 6510338081) (lf 6510338081)) (node (lf 3440961) (lf 5682272789415183171592) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852209157) (lf 864774700399067160) (lf 5903651734897633214476) (lf 40133852209157)) (node (lf 1368103) (lf 126450951569419) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 8486511179185817124916) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574823) (lf 1035953267077333092) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 94566456066059) (lf 8191246162823429537812) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 1008889885857628184) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 1008906379203444790) (lf 7449731147) (lf 7449731147)) (node (lf 1117028512710705334) (lf 1130496975025029142) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48930482233365) (lf 6040272907) (lf 936833390794637338) (lf 48930482233365)) (node (lf 103916265447573) (lf 8486322014807327686684) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 126452293746746) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490073) (lf 1130512369932877872) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 1117002668079775816) (lf 891809489148756016) (lf 6375596059)) (node (lf 11732696716321784971294) (lf 900814488306401324) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 6913040483) (lf 8855464086054305038408) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 8191047997842755108872) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 8191102041038283653128) (lf 1138821)) (node (lf 123705863905425) (lf 123154631229530) (lf 7453376426261984362564) (lf 123705863905425)) (node (lf 5033746499) (lf 1026915281496997932) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 8486529212276024311894) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 1116976279800709144) (lf 7453250294686092181516) (lf 1400971)) (node (lf 12416508041) (lf 131949851967495) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 864791188308705334) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657386792661942320) (lf 1130493675550572552) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161240211) (lf 1080962875944468532) (lf 882806692101259286) (lf 14161240211)) (node (lf 1450033) (lf 900803495471939608) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540187664) (lf 963875879145439290) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249018049) (lf 1130525562596212762) (lf 17249018049) (lf 17249018049))) (node (node (lf 828750302635278472) (lf 9060728890) (lf 909815091565248544) (lf 828750302635278472)) (node (lf 1107986675685179542) (lf 8855301932278463594524) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909840411) (lf 9150548936441364922432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 1130534361642156102) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3539315) (lf 101164197281800) (lf 872488965)) (node (lf 12013838499) (lf 1026943867054456839) (lf 1071971067906162768) (lf 12013838499)) (node (lf 13490495683) (lf 1008905279020417076) (lf 13490495683) (lf 13490495683)) (node (lf 9076870067985174806694) (lf 1117018059967332442) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 1008892087766876188) (lf 8781559983183671934988) (lf 253969)) (node (lf 90068884532267570048622602) (lf 7379472332187444281368) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114362699792520) (lf 8486367065097252634678) (lf 114362699792520) (lf 114362699792520)) (node (lf 1666396739890462770) (lf 1130493675819008012) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312389) (lf 100064618561590) (lf 6493974574551758274586) (lf 10537312389)) (node (lf 11879686289) (lf 1008889886529028120) (lf 11879686289) (lf 11879686289)) (node (lf 132505178546321) (lf 117653784674362) (lf 132505178546321) (lf 132505178546321)) (node (lf 3383707) (lf 1130500274499485732) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 1035933474257109003) (lf 8781415882289246978086) (lf 18143888236557)) (node (lf 16711622837) (lf 1035913683048022044) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 8855464081656258527296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 828739306377019400) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 83571943604235) (lf 5534689831825006821388) (lf 13221666949)) (node (lf 125905692565667) (lf 1035953267681312868) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834058006599) (lf 8855337974269622157364) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545428901930) (lf 1026943868799320160) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187857) (lf 900814492534374444) (lf 693635712381304852) (lf 1187857)) (node (lf 97318390292645) (lf 7084369463003828371480) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756332376260) (lf 963870382929657910) (lf 129756332376260) (lf 129756332376260)) (node (lf 8121147447) (lf 1130496974890811412) (lf 8121147447) (lf 8121147447))) (node (node (lf 963853893275631750) (lf 100064014286859) (lf 792718202718519322) (lf 963853893275631750)) (node (lf 12282405043) (lf 810733698726395932) (lf 12282405043) (lf 12282405043)) (node (lf 1605780) (lf 123152416636986) (lf 1605780) (lf 1605780)) (node (lf 3293455) (lf 1130534359494672422) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638221) (lf 963880280748900424) (lf 8781442906086034505770) (lf 103914654638221)) (node (lf 4362559543) (lf 9150620974244193681436) (lf 4362559543) (lf 4362559543)) (node (lf 53332287299617) (lf 963880279876485192) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195205) (lf 6493929528659879837704) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 900803497686532120) (lf 7305604284502109274124) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 1080990363735162982) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 1008905281033994292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291535) (lf 1080989263351119972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456905) (lf 819754097556504628) (lf 693636811892932630) (lf 11879456905)) (node (lf 3288719399) (lf 1080947480969297944) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 8486529194683838267446) (lf 14027448523) (lf 14027448523)) (node (lf 17181909238) (lf 1130514567211335702) (lf 17181909238) (lf 17181909238))) (node (node (lf 10330573011789929414664) (lf 125351036928011) (lf 747685504979615776) (lf 10330573011789929414664)) (node (lf 846777897163571348) (lf 900805692213379100) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1108003719927611542) (lf 1117024657037197370) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293467) (lf 1130525564072607792) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 1008923973335646294) (lf 1071953475720118320) (lf 1318945)) (node (lf 106115557171377) (lf 1116987273641410604) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181459491) (lf 9150620998433449492552) (lf 7181459491) (lf 7181459491)) (node (lf 3359063) (lf 7305631303900850290696) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 7305676339897124077576) (lf 1138823)) (node (lf 1008894837687255184) (lf 126452897726554) (lf 8781541999571487998020) (lf 1008894837687255184)) (node (lf 14161584323) (lf 1116987273641803820) (lf 14161584323) (lf 14161584323)) (node (lf 6912794663) (lf 9150621006130030886998) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 810733704162213916) (lf 7305703363693911605260) (lf 24740957921293)) (node (lf 12416589961) (lf 136347898544135) (lf 12416589961) (lf 12416589961)) (node (lf 5973352521) (lf 1008906378532044854) (lf 5973352521) (lf 5973352521)) (node (lf 132507057660081) (lf 138001058430984) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29138736029701) (lf 98965107228724) (lf 999900282413105174) (lf 29138736029701)) (node (lf 62125695672337) (lf 8265105198911463276568) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206735) (lf 1035933474257109050) (lf 15101206735) (lf 15101206735)) (node (lf 1157561459784024256) (lf 1130496975696117792) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 50031738724379) (lf 963875882433953856) (lf 6494019616045590200356) (lf 50031738724379)) (node (lf 101717107974297) (lf 900805693421453340) (lf 101717107974297) (lf 101717107974297)) (node (lf 794653) (lf 1035933474257322048) (lf 794653) (lf 794653)) (node (lf 3440941) (lf 1130534361910591562) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 882780299661443080) (lf 1409392645)) (node (lf 15235080355) (lf 1035951068658057312) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 98964502691892) (lf 15369543875) (lf 15369543875)) (node (lf 8121098343) (lf 1117019159478976602) (lf 8121098343) (lf 8121098343))) (node (node (lf 647215) (lf 85771235967004) (lf 1071933684510818316) (lf 647215)) (node (lf 95669055742090) (lf 810731499703140376) (lf 95669055742090) (lf 95669055742090)) (node (lf 58829979607107) (lf 7896107283534492270646) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 138001058463756) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1026920779927552054) (lf 6493992588950267789338) (lf 1237015)) (node (lf 12953460881) (lf 8486529178191163850776) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 1080981565829988410) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 1130517866685792292) (lf 3260681) (lf 3260681))) (node (node (lf 2214830101) (lf 105562445267008) (lf 1071957877524906022) (lf 2214830101)) (node (lf 16711622809) (lf 8412724189696705167388) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162959) (lf 8855473088855513284672) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440955) (lf 8190984947447971807240) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 774702701744422923) (lf 5682272791614206427148) (lf 188423)) (node (lf 15369347237) (lf 1080989263955099748) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 1008905279020679220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 1080987063388291168) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 1026915282369413164) (lf 720657310145576980) (lf 5435957261)) (node (lf 95119232770189) (lf 8486322012608304431128) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756332327052) (lf 1026920777310224438) (lf 129756332327052) (lf 129756332327052)) (node (lf 7986798647) (lf 1130514567077117972) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 105562444922938) (lf 999900282681540634) (lf 1253401)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1035953265466703930) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 1130512369530224682) (lf 3227925) (lf 3227925))) (node (node (lf 846764701413228684) (lf 1026930675263766600) (lf 8781532978078582079530) (lf 846764701413228684)) (node (lf 8523358255) (lf 1080949680932519964) (lf 8523358255) (lf 8523358255)) (node (lf 141302345490593) (lf 1080973869248626760) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260743) (lf 675614716802023432) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490004101) (lf 83572212580376) (lf 8781343810401557757964) (lf 13490004101)) (node (lf 12282290339) (lf 126452897923174) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 9150611980239078457396) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058031) (lf 9150666050922397696102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202705) (lf 864790088797028363) (lf 7305631311597431685142) (lf 14027202705)) (node (lf 385067) (lf 7896071238244798824472) (lf 385067) (lf 385067)) (node (lf 13893198023) (lf 1026920779055136822) (lf 13893198023) (lf 13893198023)) (node (lf 17181909176) (lf 1130534358420930582) (lf 17181909176) (lf 17181909176))) (node (node (lf 84122774184073) (lf 126450682773515) (lf 8191120068630932701216) (lf 84122774184073)) (node (lf 1499191) (lf 1026906483658801180) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 900825484630753344) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 138002669437008) (lf 3244321) (lf 3244321))) (node (node (lf 35736342732817) (lf 1026938372113596502) (lf 999906881764573252) (lf 35736342732817)) (node (lf 141300197695665) (lf 9150449846254446313516) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 1080973870188331080) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 8191075019440519381000) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3293535) (lf 738665111585325064) (lf 548869)) (node (lf 87046200935750735069642768) (lf 1080981567373705302) (lf 1071965575314260038) (lf 87046200935750735069642768)) (node (lf 1153027620096901280) (lf 1116987273641672748) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 6778560549) (lf 1080981565830021206) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 1035911484024225803) (lf 738667310608580620) (lf 1138699)) (node (lf 127005875298467) (lf 136348770959466) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416071) (lf 1035926878798266420) (lf 5436416071) (lf 5436416071)) (node (lf 1080995317645164718) (lf 136347898544234) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 98965375369268) (lf 7305658333195195957270) (lf 10134659219)) (node (lf 11879702699) (lf 8855301930079440338968) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1080963973644107830) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 1130500273828397082) (lf 2105533) (lf 2105533))) (node (node (lf 88520954912905) (lf 9329000506) (lf 101165807894560) (lf 88520954912905)) (node (lf 101717107957911) (lf 7379562406379015110684) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 9150485886046581620800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 138001863344196) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3285391) (lf 7305703361494888349704) (lf 1335435)) (node (lf 2617548835) (lf 136347495645191) (lf 8191291226307494019142) (lf 2617548835)) (node (lf 14161633475) (lf 8264961099116549947444) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 1035951066443415642) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652997285959254020) (lf 864776894657298439) (lf 7305793435686459179020) (lf 9887652997285959254020)) (node (lf 101166882275464) (lf 702645108646051864) (lf 101166882275464) (lf 101166882275464)) (node (lf 110514274869385) (lf 1116992771199549494) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445818464107209818288) (lf 137997836812296) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147925139) (lf 100059450884107) (lf 8191246163922941165590) (lf 12147925139)) (node (lf 11216124835161333678096) (lf 963853891597418520) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16174948553) (lf 109957203165242) (lf 16174948553) (lf 16174948553)) (node (lf 3252619) (lf 1130514567882424352) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 105559156588555) (lf 8781415881189735350308) (lf 85232590957989897477251082)) (node (lf 12416639129) (lf 900805695837372444) (lf 12416639129) (lf 12416639129)) (node (lf 53332690001999) (lf 8412724209487914467392) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260721) (lf 138004682096728) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 8781541966586139164680) (lf 10000343173)) (node (lf 55528894341157) (lf 1117015860944044039) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495621) (lf 8486367063997741006900) (lf 13490495621) (lf 13490495621)) (node (lf 8121000009) (lf 1117024657037197402) (lf 8121000009) (lf 8121000009))) (node (node (lf 1695889) (lf 85770362912779) (lf 828744804740546580) (lf 1695889)) (node (lf 26941055131661) (lf 8264952076524132401176) (lf 26941055131661) (lf 26941055131661)) (node (lf 113263322349706) (lf 900819988146356278) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 1130525561656688652) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 100062672109579) (lf 6494019610548032061466) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 1035911485635477528) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 126450683035706) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 138001058676774) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 1116998269764829248) (lf 8781559997477323096102) (lf 88521223397517)) (node (lf 12953559221) (lf 8486529180390187106332) (lf 12953559221) (lf 12953559221)) (node (lf 14967029966) (lf 105561572851776) (lf 14967029966) (lf 14967029966)) (node (lf 3309887) (lf 7674512142180183867400) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 83571943882776) (lf 7305586270103599759372) (lf 1368199)) (node (lf 125905692565637) (lf 125353386295396) (lf 125905692565637) (lf 125905692565637)) (node (lf 118211393167559) (lf 1116991671688183860) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856929895) (lf 1117015861346893920) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 1116987274648551468) (lf 936849887495585812) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 900803493190123544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 100064014581814) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 1130491477466808342) (lf 16577781975) (lf 16577781975))) (node (node (lf 48930482233367) (lf 117653516009483) (lf 8781541976481743814682) (lf 48930482233367)) (node (lf 1387137825643986964) (lf 7084369465202851627036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511405016791359471638) (lf 126450951569466) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293463) (lf 1130534359763107882) (lf 3293463) (lf 3293463))) (node (node (lf 270367) (lf 1080973870792310856) (lf 909828291610361904) (lf 270367)) (node (lf 8523309087) (lf 9150404810258172526636) (lf 8523309087) (lf 8523309087)) (node (lf 1153045214564843680) (lf 9150593976835685220424) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293515) (lf 7305604282303086018568) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 7305658325498614562824) (lf 548899)) (node (lf 123705863938201) (lf 117656804900950) (lf 122058139484248) (lf 123705863938201)) (node (lf 1597507) (lf 8486529189186280128556) (lf 1597507) (lf 1597507)) (node (lf 125909249589412) (lf 8855446079352376918102) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 614411) (lf 1080947482781679640) (lf 6494019602851450667020) (lf 614411)) (node (lf 11208532105) (lf 1117024658043895920) (lf 11208532105) (lf 11208532105)) (node (lf 4899528713) (lf 9150666023434607001652) (lf 4899528713) (lf 4899528713)) (node (lf 7584210993) (lf 1130485978969063432) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403111059) (lf 1035926879670681652) (lf 765694405930991638) (lf 10403111059)) (node (lf 16040452267) (lf 8265042148516679974936) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 1080963974583681078) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884563640414) (lf 1130514567479771162) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6789122479188201341064) (lf 136348502523962) (lf 7674737335355692335136) (lf 6789122479188201341064)) (node (lf 1107986675685277862) (lf 8412580074508629049372) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6376087627) (lf 8412679173491640680512) (lf 6376087627) (lf 6376087627)) (node (lf 3309863) (lf 1130517868967493702) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3359091) (lf 891813890416492552) (lf 1597603)) (node (lf 6644097059) (lf 9060728922) (lf 936859779073704010) (lf 6644097059)) (node (lf 1459205866317692932) (lf 864790088797077556) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1071983720075411622) (lf 1035953265466703962) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11610988677) (lf 900805696709787676) (lf 7674755338759085572108) (lf 11610988677)) (node (lf 58827831877675) (lf 8855139800492854706200) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 864791190053584950) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974899) (lf 1130485979237498892) (lf 974899) (lf 974899))) (node (node (lf 10268876933) (lf 864791193341919286) (lf 1071939182068957206) (lf 10268876933)) (node (lf 16174686383) (lf 1116976278525394968) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 1080973869248479290) (lf 16174948497) (lf 16174948497)) (node (lf 3326211) (lf 1130534359092019232) (lf 3326211) (lf 3326211))) (node (node (lf 10403070090) (lf 1026926274868150283) (lf 891802892078989348) (lf 10403070090)) (node (lf 106115288703129) (lf 963856090620674076) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825364451407) (lf 1008911878103760960) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424565) (lf 5903588682303826657288) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 999873890375893000) (lf 11074117765)) (node (lf 11611185315) (lf 123154363039840) (lf 11611185315) (lf 11611185315)) (node (lf 15369543813) (lf 8265042163909842763828) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 1026943867457142880) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 94561892663303) (lf 6051225691885624573972) (lf 1695879)) (node (lf 1351106279510458380) (lf 9150395792063801491480) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15906513093) (lf 963870381855916086) (lf 15906513093) (lf 15906513093)) (node (lf 8523817079) (lf 1130491477332590612) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782161559) (lf 1116992772206690358) (lf 765696604954247194) (lf 118209782161559)) (node (lf 3557187603) (lf 1080947481909264408) (lf 3557187603) (lf 3557187603)) (node (lf 1720468) (lf 8456454202) (lf 1720468) (lf 1720468)) (node (lf 3211535) (lf 1130517866820010022) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 105561572507659) (lf 7305703380186586021930) (lf 103914386186381)) (node (lf 12685058205) (lf 1026906485403975708) (lf 12685058205) (lf 12685058205)) (node (lf 53332690018385) (lf 8412679177889687191624) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473729) (lf 5903633718300100444168) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133852274697) (lf 864774695634010123) (lf 6051225687487578062860) (lf 40133852274697)) (node (lf 30239724199971) (lf 126453166194790) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023109831) (lf 1008905279691817012) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574799) (lf 1117018059967381604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456909) (lf 94567329153068) (lf 999880487445659668) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 1026904284635545624) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 8855446061760190873654) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 1130500273559961622) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 9328869434) (lf 999883785980543002) (lf 48929945329673)) (node (lf 101716973625493) (lf 8855256896282189807644) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 131948912394298) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195163) (lf 1130514568956166192) (lf 3195163) (lf 3195163))) (node (node (lf 253975) (lf 109960223506504) (lf 909823887658270768) (lf 253975)) (node (lf 1581121) (lf 94564040261676) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 9150611991234194735176) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 6051252706886319079432) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 8781397851398063046664) (lf 1204357)) (node (lf 123708011454617) (lf 125351037190151) (lf 7674737355146901635140) (lf 123708011454617)) (node (lf 6644392003) (lf 1035922479409578028) (lf 6644392003) (lf 6644392003)) (node (lf 7449927779) (lf 8855464093750886432854) (lf 7449927779) (lf 7449927779))) (node (node (lf 1663115) (lf 83571944439832) (lf 765688908372852748) (lf 1663115)) (node (lf 12416589989) (lf 131950456062064) (lf 12416589989) (lf 12416589989)) (node (lf 5973286981) (lf 900819985864540214) (lf 5973286981) (lf 5973286981)) (node (lf 132507192107217) (lf 1130494775062216712) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 1116991672695062580) (lf 891813891356016662) (lf 1220629)) (node (lf 35737416622125) (lf 9150485864056349065240) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078771728) (lf 105559156588602) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17248952545) (lf 1130534358689366042) (lf 17248952545) (lf 17248952545))) (node (node (lf 828750302635262088) (lf 8456192011) (lf 999887084515426336) (lf 828750302635262088)) (node (lf 1107986125593821334) (lf 9150449837458353291292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287405265141786) (lf 963875881829974080) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260715) (lf 1130517869235929162) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 999900281473581064) (lf 1409359877)) (node (lf 15235063971) (lf 1026943869403299936) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 1026919677798334516) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584145509) (lf 125352782102618) (lf 7584145509) (lf 7584145509))) (node (node (lf 385041) (lf 1026906486276390940) (lf 936825694213242892) (lf 385041)) (node (lf 90068884532267569981440010) (lf 7895981166252251250712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699776136) (lf 864791191127326774) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056439) (lf 1130494775330652172) (lf 2056439) (lf 2056439))) (node (node (lf 12147990677) (lf 100064886997046) (lf 7305631313796454940698) (lf 12147990677)) (node (lf 16174686381) (lf 8855446045267516456984) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 1008923970718318650) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178761) (lf 138001058660388) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 1035933476740448320) (lf 891813892429758502) (lf 15944730714125)) (node (lf 12953526425) (lf 1080949679992815644) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 9150611986836148224064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359031) (lf 7305541231908302716936) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 94567060045835) (lf 5682263784414951669772) (lf 13221798021)) (node (lf 125906229436579) (lf 1035953265466703883) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 9150485879449511854132) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 8855473106447699329120) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 963864887586111532) (lf 6272613642368306118676) (lf 1140957193)) (node (lf 103915728511147) (lf 7379517368183718068248) (lf 103915728511147) (lf 103915728511147)) (node (lf 114362766885004) (lf 8855401025763917086774) (lf 114362766885004) (lf 114362766885004)) (node (lf 8523800679) (lf 1130500273425743892) (lf 8523800679) (lf 8523800679))) (node (node (lf 7896026202252887867526) (lf 100064887291958) (lf 909828290133966874) (lf 7896026202252887867526)) (node (lf 12148170915) (lf 7084360458003596869660) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1080987063388209210) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 1130500274902138922) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 109960491647048) (lf 909828291207708714) (lf 103914386137229)) (node (lf 4362559519) (lf 1035913684658733084) (lf 4362559519) (lf 4362559519)) (node (lf 12986944728738332016672) (lf 1008916274136957000) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162439) (lf 828744803935240200) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205143287027277830) (lf 963853892201398296) (lf 7453178237092054122508) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 1117019160485757030) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486466157489772093574) (lf 8486529193584326639668) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 110621361578709332567638062) (lf 1117018060370149476) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14026940553) (lf 98959939239947) (lf 8191048005539336503318) (lf 14026940553)) (node (lf 401455) (lf 1116976278525132824) (lf 401455) (lf 401455)) (node (lf 14027448519) (lf 1026920777712959542) (lf 14027448519) (lf 14027448519)) (node (lf 140754200477880) (lf 1130517865746268182) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10330573015638421454856) (lf 125353654517818) (lf 8191102054232423186464) (lf 10330573015638421454856)) (node (lf 828761849185206420) (lf 963856087936090140) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108007568553853078) (lf 131949851967546) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3391773) (lf 1130534360165761072) (lf 3391773) (lf 3391773))) (node (node (lf 53328528793625) (lf 1008923970718318603) (lf 8781650074967428808752) (lf 53328528793625)) (node (lf 106115557171361) (lf 94566456180780) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 1035937873914544200) (lf 15504023779) (lf 15504023779)) (node (lf 3408215) (lf 7453205256490795139080) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 765686709349597192) (lf 1204359)) (node (lf 1008911880453062808) (lf 126450683035659) (lf 936856480538820676) (lf 1008911880453062808)) (node (lf 15235326147) (lf 94566456573996) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1035945570495938646) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 819740903148535836) (lf 792710506137124876) (lf 80999653353768227677749252)) (node (lf 828759099600830600) (lf 136348502573176) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 1026920777309962294) (lf 48933703852041) (lf 48933703852041)) (node (lf 141303419117745) (lf 1130511267736879112) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10182728842672787832836) (lf 98964502642699) (lf 7305793441184017317910) (lf 10182728842672787832836)) (node (lf 62126769446929) (lf 8412679151501408124952) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948559) (lf 105560230330426) (lf 16174948559) (lf 16174948559)) (node (lf 3162371) (lf 1130500274231050272) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 963875879145439243) (lf 828755800930730020) (lf 50031738740763)) (node (lf 136901614297269) (lf 8265042150715703230492) (lf 136901614297269) (lf 136901614297269)) (node (lf 191321466421276) (lf 105560230543424) (lf 191321466421276) (lf 191321466421276)) (node (lf 3457325) (lf 138002668650576) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 7453376393276635529224) (lf 2483134469)) (node (lf 12013887651) (lf 1035951066443415563) (lf 12013887651) (lf 12013887651)) (node (lf 1646789) (lf 7379562419573154644020) (lf 1646789) (lf 1646789)) (node (lf 7584145481) (lf 126452293746778) (lf 7584145481) (lf 7584145481))) (node (node (lf 81605370723245044590002182) (lf 1080949681804935196) (lf 5682272796012252938260) (lf 81605370723245044590002182)) (node (lf 94569476931722) (lf 7084360455804573614104) (lf 94569476931722) (lf 94569476931722)) (node (lf 12175256455500754599946) (lf 900819987072614454) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056419) (lf 1130511268005314572) (lf 2056419) (lf 2056419))) (node (node (lf 47832447000599) (lf 1035927978913873974) (lf 7305649328194964455450) (lf 47832447000599)) (node (lf 16174817457) (lf 8855464059666025971736) (lf 16174817457) (lf 16174817457)) (node (lf 5839151171) (lf 1117010363385823290) (lf 5839151171) (lf 5839151171)) (node (lf 3293449) (lf 1130525563267301412) (lf 3293449) (lf 3293449))) (node (node (lf 2214830093) (lf 1080969471201902599) (lf 7305793449980110340134) (lf 2214830093)) (node (lf 9150449853405433594008) (lf 8486511165991677591580) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123160269340878) (lf 9150620994035402981440) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473723) (lf 5534689829625983565832) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 774702708119928856) (lf 6051207673089068548108) (lf 319495)) (node (lf 12148056197) (lf 1080989264223535204) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768226848774) (lf 1026919677798596660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941733) (lf 1117015860944126048) (lf 1941733) (lf 1941733))) (node (node (lf 2214731785) (lf 1035922479140667403) (lf 6272631656766815633428) (lf 2214731785)) (node (lf 103915460059277) (lf 819738702179123224) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1035927976699183158) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 1130517865612050452) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768341) (lf 109960223064122) (lf 7305793443383040573466) (lf 18143619768341)) (node (lf 819754100241744018) (lf 8412526031313100505116) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 47834326425623) (lf 125351439925306) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 1130514568553513002) (lf 3162391) (lf 3162391))) (node (node (lf 846763051944411276) (lf 1026930675532202056) (lf 891806190613872682) (lf 846763051944411276)) (node (lf 8523358239) (lf 1116978477951549468) (lf 8523358239) (lf 8523358239)) (node (lf 141302345375905) (lf 1117002666804461640) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293511) (lf 8191029983444245594120) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10268844169) (lf 1008889888475185176) (lf 6272613637970259607564) (lf 10268844169)) (node (lf 15503515811) (lf 126452293746699) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 1026919679543509044) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436235982) (lf 1080990362862747750) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1204243) (lf 900818890580885556) (lf 720658409657204758) (lf 1204243)) (node (lf 7449468971) (lf 864774697379168280) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1035927976967716918) (lf 14966972619) (lf 14966972619)) (node (lf 2105595) (lf 1130491477735243802) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462613) (lf 126453166161978) (lf 792721501253402656) (lf 101715094462613)) (node (lf 30239992635415) (lf 1035913683047759900) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 8265042170506912530496) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277089) (lf 138003608961118) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293661) (lf 1035945571099918422) (lf 1071964475802632260) (lf 53330676293661)) (node (lf 141300197695649) (lf 9150485875051465343020) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 1117002667207360584) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 6272631650169745866760) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286731) (lf 3318163) (lf 8191093033839028895752) (lf 286731)) (node (lf 87046201075363972919820304) (lf 1080981567642140758) (lf 936859785516154954) (lf 87046201075363972919820304)) (node (lf 1153027620096835744) (lf 8855446056262632734764) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1603336999258325028) (lf 1117010363385856086) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 106507) (lf 83572212711448) (lf 6272640659568023879692) (lf 106507)) (node (lf 8486322024707295297670) (lf 9060728938) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 1080962874132480052) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407076245678) (lf 1117024657439916144) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 1008905281906409524) (lf 747680007421476886) (lf 10403094675)) (node (lf 11879702695) (lf 9150449835259330035736) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 1116992771199942710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941693) (lf 138001058578458) (lf 1941693) (lf 1941693))) (node (node (lf 101715631349909) (lf 131948912001031) (lf 999900283084193824) (lf 101715631349909)) (node (lf 101717107859607) (lf 7896071240443822080028) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 900825487046672448) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 1130525565414785092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3309935) (lf 792708307113869320) (lf 1597579)) (node (lf 2885984291) (lf 136348502523994) (lf 999907975236354118) (lf 2885984291)) (node (lf 15235375299) (lf 819754095341912116) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 1080987063388209242) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293082253) (lf 864776894657298443) (lf 7453376395475658784780) (lf 95118293082253)) (node (lf 101166882259080) (lf 7084252369413516525592) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912455614601) (lf 100064014319670) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153054011731607728) (lf 1130525561388253192) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 86321931657349) (lf 100064886734902) (lf 8781541974282720559126) (lf 86321931657349)) (node (lf 11879702701) (lf 1008889885857890328) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 1008916274136809530) (lf 14027399313) (lf 14027399313)) (node (lf 3260675) (lf 1130517866417356832) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 105562445135936) (lf 792723700276658212) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 8265105201110486532124) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 8486511185782886891584) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 1130534363252768862) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 909801897425715208) (lf 11074084997)) (node (lf 55528894275589) (lf 1117015861950873696) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 864790091615698996) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121098313) (lf 131949851967578) (lf 8121098313) (lf 8121098313))) (node (node (lf 1433739) (lf 85771236130844) (lf 7453160227091591118868) (lf 1433739)) (node (lf 24741897609229) (lf 8412526029114077249560) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415749) (lf 8855337975369133785142) (lf 14027415749) (lf 14027415749)) (node (lf 1728691) (lf 1130534357749841932) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 100064887128118) (lf 828755800259641370) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 1116976278525526040) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 7114276922) (lf 14430134419) (lf 14430134419)) (node (lf 3293453) (lf 1130511269750145062) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638235) (lf 1116998268757737483) (lf 999890383050309670) (lf 103914654638235)) (node (lf 12953559213) (lf 1026906484061798428) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1080969472141819968) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 666607517547266056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 83566776221707) (lf 7453160222693544607756) (lf 1630343)) (node (lf 125906229436549) (lf 125352782102539) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486189767) (lf 98964502954036) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826572574827) (lf 8855473108646722584676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 101165002588180) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 963853888912834584) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 8412724203990356328502) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 1130493676490096662) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 117657073008698) (lf 909811793030365210) (lf 48929945346057)) (node (lf 169328347742228) (lf 7379517370382741323804) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215052822) (lf 1080990361923141690) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326231) (lf 138001058758704) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 1080973871060746312) (lf 101166881636400) (lf 2080595991)) (node (lf 11732417493144888000542) (lf 819749698637578284) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 140752589553824) (lf 1008916276150272072) (lf 140752589553824) (lf 140752589553824)) (node (lf 3342667) (lf 7674539163777948139528) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7453232278088559411208) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 117656200593419) (lf 130854232637528) (lf 106113677893777)) (node (lf 4765294659) (lf 1026915280154820652) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 9150593984532266614870) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1155211) (lf 1116976278524854279) (lf 828755799320117260) (lf 1155211)) (node (lf 12416589991) (lf 1117024657037197323) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852101) (lf 1080962875072053300) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856716849) (lf 1130488177992351752) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 98965107064884) (lf 8191120063133374562326) (lf 12013723795)) (node (lf 16040452263) (lf 8412616101106624823320) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078771784) (lf 1116992771602710582) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 17249018097) (lf 1130517866014703642) (lf 17249018097) (lf 17249018097))) (node (node (lf 720660063086346376) (lf 136347495383051) (lf 891800693055733792) (lf 720660063086346376)) (node (lf 1107986675685277846) (lf 8486367050803601473564) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6376087579) (lf 8486466149786613104704) (lf 6376087579) (lf 6376087579)) (node (lf 3162411) (lf 138001997561926) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 909828288926007304) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 8456454155) (lf 1071967769371279434) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 900818886352912436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108012517094375590) (lf 125351439925338) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11611119757) (lf 963856091224653852) (lf 909804096448970764) (lf 11611119757)) (node (lf 90067113590792198824411146) (lf 9150287705672744402968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936859236700815496) (lf 8265006136212335362102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811059) (lf 1130488178260787212) (lf 811059) (lf 811059))) (node (node (lf 12147957909) (lf 900819990092513334) (lf 6051252716781923729434) (lf 12147957909)) (node (lf 132504104607919) (lf 83571340165144) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 1117002666804314170) (lf 132506252353737) (lf 132506252353737)) (node (lf 3350935) (lf 1130494776941264932) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1026926277485690944) (lf 6494019617145101828134) (lf 1286173)) (node (lf 136902151184565) (lf 1008892084881145884) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451359) (lf 8486529200181396406336) (lf 69825364451359) (lf 69825364451359)) (node (lf 3473717) (lf 6051162634893771505672) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 1071931485487562760) (lf 13221601413)) (node (lf 12148056227) (lf 123153758814219) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 8412616116499787612212) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 8855464099248444571744) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695919) (lf 94567328596012) (lf 6272586620770541846548) (lf 1695919)) (node (lf 1351104630041640972) (lf 810731504266543128) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027366541) (lf 8265105215404137693238) (lf 14027366541) (lf 14027366541)) (node (lf 8121147495) (lf 1130493676355878932) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782145171) (lf 1116992772475125814) (lf 8191120065332397817882) (lf 118209782145171)) (node (lf 3959873587) (lf 1116976278928293912) (lf 3959873587) (lf 3959873587)) (node (lf 14094467220) (lf 1026943867054456890) (lf 14094467220) (lf 14094467220)) (node (lf 3244303) (lf 137999850078246) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 105562445430848) (lf 7453277332776530870314) (lf 88521223348365)) (node (lf 12684992669) (lf 1035913683316555804) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 8855401035659521736776) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 6051207670890045292552) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9739988966106397196292) (lf 864774700667502616) (lf 6272586616372495335436) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1080990363466727526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7896134315035445444742) (lf 8855446060660679245876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324327) (lf 125352782151780) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14026940557) (lf 819754097288069172) (lf 6272586621870053474326) (lf 14026940557)) (node (lf 1433647) (lf 1035911484024504344) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9150593966940080570422) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 138001058545686) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233353) (lf 123154631229498) (lf 1071941381092212762) (lf 48930482233353)) (node (lf 103915996881045) (lf 819740902544556060) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 136347495776314) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244315) (lf 1130517867491098672) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 117656804606038) (lf 936845485422542896) (lf 6375596055)) (node (lf 4362477601) (lf 1035922479140782124) (lf 4362477601) (lf 4362477601)) (node (lf 7181492323) (lf 1026930674659786824) (lf 7181492323) (lf 7181492323)) (node (lf 3293521) (lf 828750301493461000) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 6494019600652427411464) (lf 1335429)) (node (lf 123708011454609) (lf 125351037190155) (lf 891820484265033796) (lf 123708011454609)) (node (lf 13356277955) (lf 9150620983040286703660) (lf 13356277955) (lf 13356277955)) (node (lf 7449927751) (lf 1026938371241181270) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 83572212875288) (lf 8191120057635816423436) (lf 1155085)) (node (lf 11879620745) (lf 131949851967499) (lf 11879620745) (lf 11879620745)) (node (lf 48933166948361) (lf 963870381587251254) (lf 48933166948361) (lf 48933166948361)) (node (lf 141303419363537) (lf 1130496974085505032) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 29138736029715) (lf 1116991671687872523) (lf 936849887629803542) (lf 29138736029715)) (node (lf 35737416605713) (lf 900803496814116888) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901350691461298454544) (lf 1008911876090232890) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248952513) (lf 1130493677161185312) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269787) (lf 9329164346) (lf 1071944679627096096) (lf 1269787)) (node (lf 106115288719541) (lf 864776898818342940) (lf 106115288719541) (lf 106115288719541)) (node (lf 794715) (lf 1008911876090445888) (lf 794715) (lf 794715)) (node (lf 3309867) (lf 138002265997386) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 7305793433487435923464) (lf 2483101701)) (node (lf 11476983971) (lf 1026943867054456843) (lf 11476983971) (lf 11476983971)) (node (lf 1614019) (lf 98963160514612) (lf 1614019) (lf 1614019)) (node (lf 8121016421) (lf 126450951569498) (lf 8121016421) (lf 8121016421))) (node (node (lf 253963) (lf 1035913683047514123) (lf 8781587004781436207116) (lf 253963)) (node (lf 783720904639398026) (lf 8264916047727113371672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 1130496974353940492) (lf 2023651) (lf 2023651))) (node (node (lf 12147925125) (lf 1008906381418037302) (lf 720660608680460314) (lf 12147925125)) (node (lf 132504104607917) (lf 9150593950447406153752) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906933904) (lf 1026938369496236090) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211529) (lf 1130512369127571492) (lf 3211529) (lf 3211529))) (node (node (lf 1946378253) (lf 105560230330375) (lf 101166210547750) (lf 1946378253)) (node (lf 16711688377) (lf 1116978477548650524) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 1026926276613275712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359035) (lf 7453115184498247565320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 702645113813434392) (lf 6272559594774731063308) (lf 1105927)) (node (lf 12148121765) (lf 1035953267949748324) (lf 12148121765) (lf 12148121765)) (node (lf 56630687883331) (lf 900818889976905780) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177957) (lf 9150621011627589025888) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 94567328858156) (lf 828750302298767380) (lf 2214731789)) (node (lf 97318390292621) (lf 819738701105381400) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756332376204) (lf 9150548930943806783542) (lf 129756332376204) (lf 129756332376204)) (node (lf 8523800663) (lf 138001058529300) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386017198214) (lf 105557411708935) (lf 936849887898239002) (lf 963870386017198214)) (node (lf 12148170899) (lf 7896017197248293535772) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1117015860944044090) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 138001058709546) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 1008916276754251848) (lf 101166478983210) (lf 720662262378037388)) (node (lf 8523358267) (lf 1116978477548781596) (lf 8523358267) (lf 8523358267)) (node (lf 141302345490641) (lf 1026930672914874440) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 7305586267904576503816) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9731907717) (lf 963853892469833752) (lf 693631314334793740) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 1117019159478976523) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 1026919678201331764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110621361578709332299202606) (lf 1117019159479009382) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 98965375107124) (lf 6272613643467817746454) (lf 11879587985)) (node (lf 7449485359) (lf 83571339903000) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 8855464076158700388406) (lf 14966989007) (lf 14966989007)) (node (lf 140754200477880) (lf 137998776336406) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10330573015638421438472) (lf 126450682773511) (lf 7305676353091263610912) (lf 10330573015638421438472)) (node (lf 846776247694688404) (lf 85767947239452) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798001593970114710) (lf 136347898544186) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 138001998348358) (lf 3178785) (lf 3178785))) (node (node (lf 35736342732825) (lf 1008923973604081750) (lf 891820490707484740) (lf 35736342732825)) (node (lf 106115557105825) (lf 8412580083304722071596) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 1117002666804592712) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 7674566185375712411656) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 8191120055436793167880) (lf 1335431)) (node (lf 1008911880453062800) (lf 126453166162010) (lf 909835982286176326) (lf 1008911880453062800)) (node (lf 13624729795) (lf 9150666019036560490540) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 1080981566769725526) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887580933094851559428) (lf 819740903416971292) (lf 909828289194442764) (lf 9887580933094851559428)) (node (lf 101166882275492) (lf 136347898544139) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436416009) (lf 1035927976698921014) (lf 5436416009) (lf 5436416009)) (node (lf 1153054011731837136) (lf 1130512367248523272) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10268876947) (lf 98965375664180) (lf 882787996242837526) (lf 10268876947)) (node (lf 11215908654132681342992) (lf 8486466127796380549144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573321) (lf 1080969471201902650) (lf 123709085573321) (lf 123709085573321)) (node (lf 3187075) (lf 138001058627616) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 963875882702389312) (lf 7305676355290286866468) (lf 50031738707987)) (node (lf 12953526455) (lf 8412616103305648078876) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1080969471202115648) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 1130525566220091472) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 7674737322161552801800) (lf 2483200005)) (node (lf 15235113123) (lf 1035951068926492768) (lf 15235113123) (lf 15235113123)) (node (lf 15369576645) (lf 7896071253637961613364) (lf 15369576645) (lf 15369576645)) (node (lf 8121016393) (lf 131948912394330) (lf 8121016393) (lf 8121016393))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 5903633724897170210836) (lf 1187979)) (node (lf 95668988559498) (lf 7379508360984463310872) (lf 95668988559498) (lf 95668988559498)) (node (lf 12175328513094792527882) (lf 8265042165009354391606) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056403) (lf 1130512367516958732) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 1035927976698888203) (lf 6272640667264605274138) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 9150611964845915668504) (lf 16174686353) (lf 16174686353)) (node (lf 1761491) (lf 117656200593466) (lf 1761491) (lf 1761491)) (node (lf 3326217) (lf 1130534359360454692) (lf 3326217) (lf 3326217))) (node (node (lf 1946329101) (lf 1080969472745799744) (lf 7453376409769309945894) (lf 1946329101)) (node (lf 3959840811) (lf 8855446047466539712540) (lf 3959840811) (lf 3959840811)) (node (lf 15034212566) (lf 1035933475868033088) (lf 15034212566) (lf 15034212566)) (node (lf 3522875) (lf 5903624711100845686792) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 810731505138958360) (lf 6272568601973985820684) (lf 581639)) (node (lf 15369412773) (lf 1117018060974129252) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 1035926877187555380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 123153758896224) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 1035922481624170540) (lf 6272640663966070390804) (lf 3288473609)) (node (lf 97318390243469) (lf 8855256894083166552088) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 100062672404534) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 1130525562193559572) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 109955995090955) (lf 7453376403172240179226) (lf 13745439023113)) (node (lf 1482805) (lf 8855247889082935050268) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1080989262411497530) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 1130517867088445482) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413179532) (lf 1035937874518523976) (lf 8781541985277836836906) (lf 846764701413179532)) (node (lf 3959873583) (lf 819749696221659180) (lf 3959873583) (lf 3959873583)) (node (lf 140752589668560) (lf 109959619231816) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342663) (lf 5903651732698609958920) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490069641) (lf 1026904286984699928) (lf 7305631306099873546252) (lf 13490069641)) (node (lf 12282355879) (lf 126453166358630) (lf 12282355879) (lf 12282355879)) (node (lf 4899528773) (lf 1035926877456089140) (lf 4899528773) (lf 4899528773)) (node (lf 131957436235950) (lf 1117019159881777254) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1543675923) (lf 900818890849321012) (lf 8191075027137100775446) (lf 1543675923)) (node (lf 385063) (lf 8265006119719660945432) (lf 385063) (lf 385063)) (node (lf 16040714443) (lf 8855473083357955145782) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 1130493676758532122) (lf 2056429) (lf 2056429))) (node (node (lf 88520954929289) (lf 7114014727) (lf 891813892027105312) (lf 88520954929289)) (node (lf 3691307031) (lf 1080949679992553500) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882121) (lf 8412616123096857378880) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178789) (lf 138004682702958) (lf 3178789) (lf 3178789))) (node (node (lf 35736342700049) (lf 1035945568885194763) (lf 936857586492899398) (lf 35736342700049)) (node (lf 141300197630113) (lf 8265105209906579554348) (lf 141300197630113) (lf 141300197630113)) (node (lf 1035953273856082082) (lf 1008923970718351446) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490139) (lf 828752500516749320) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p39129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e40d98ecaa7cb3b3477e81b51d614f56767815d1dcd4cee99d805d0ea21e2c05e867304ed4c4605e93110f214ece9ea93b31d6d4f8e7ae92951eb54f861f68324a7bf4ea4019809ea7bb017497682750c3a3d6a9edceeb1da63a5c9ecc15f027d4f5e06f80d91d114f5616482c51e614f4e3bd8739906a1ce29d7c05d275d4f463268f4aa79f13ac27793cd9e964a547a453cb80b602f49a08146a79315542af85c51ea14f1e3cf8324a78b039c05e53c390961eda9e0c1671f2d4efe2458f96a77b106426d53bb810e0b2405053a9a52a4ea29dcc0e301be3a429dbcdb91b8e19ac6e253b58106148c11053b385863aca940c04525014ec66848d050cd633f29d7c03500dd4eb67a5861d1f154d1e9a380a0a75721143a152e7a5ce0c829d4cf8d09923afa9d3c37b25d94e967808f0d0c3a4a5478553a381c6039c78c92531e994e8630b8f48a4df4dec937539f9f1a4d547cf539d9d7e4d54762539b8856152a9ccc66b0cca390a9cbc0ef272b01340585393894e4dea9c8c08b00ba08a49b1938f85621e1c9c6c8450f214cfe99f8788a71701749b153558a024d529c4c6671c794e1e2458f60a70b07840d99383817a027c9c0c74b10861d029bfc08f008602c29becd6b0cce35929bdc0630e024de4041817f02f607629bcc701008601140ee471f80661cac03982710e6a003438f87d508b54dde27584ef1f154ce63ef872f817a1cbc3aa472b8f0a1e3438f872b0e6a1f7499c53758e9e02f29b9d33305ee4cd47818f5b1ebe3a5c277868f1c72359c0ce8725817a1d2c3a7871f0e4a1cd43ec9339a67201ca9b8c0bd08b61d3c9b7c8350fb14db616d82baa6d71e3440387dca6d3017402f8f48a6cf09c49b2c223057d4d8e1148270a6c313dc9a9805d09923db42e293550aaa4d7e7b5935d8c3a104c22f535b8826157c22f535980520afa9abd31f1e394d562b585c4a6a713ac27793519eda4a547b5534fa52a3e429a6cf0b252a3c329a5c06f000204fa191c0e709ca0c8a3d3c7a709ca3a8a9a4c31f268f1d0c42287a0a67b4cf405e5345906a1d826e3cdc71b8219bc6dd53438dfe1bf435053418ec24cfe41a874ea67b1d4499dd27f027d1e9e17b93331d460c8e05e868f0ea60c8c39587a6a673001422d53378c9a3bca99ac08901163c0a999c0e701be3a8a998c4390c114cbe9978f34a5bb023c0e792dca65f0b0c7ab532d90861d72995c05b006e03740b1932980de02f4971d2e30e694c9e4128770a64b08dc15f53238ada054a990c1e7027d4c7e0e2930ca63b210c3c2531b908a1db298cc2ed262f08c415f5265a52a132c2648f931f123e8402f84e1081e11ec9898fa709fa17042e285c70aaa499298ac8430fa94c4e270805f03d602f43a5874f0e3e1c943f487d90a22168422c5311908a1d32987c0bd25c61dda986c09103514b7e96f81b3011e3b1a985c71f0e6a01ba984c10502a14c1e13793058ec620943c55303827e01bc980c75d10861cd297fc8450eb14bf60ab808325f7129c2b652f99f421324763527b812a49ea97bc765045209bc97ac72b0f194bce10885e4a5e3213440ec84710394bbe3c680bd0e561d4a975c09125d54bb6114826ea5d704340d652e9863e4b9e05e92e58f3e4b8e421874aa5c3039c18f879f0e3e1d2c05e84df09c24b6296fc1af036206cc7708ec725bb012c05852db89da13a496ccf93252a3e6a96bc3a70de94b562248608a5a71af435a82830c554b46221854aa59f097c94952cd812206b2965c5010bbd4b2635086a9253f13e43434849a53e1eda11cc23904761b22399c73310914b1e0a68390a58b04540c752c386924b063778363257f20e43d5c8470f551cce39988370ddd4af636c84550ac14aee1a98372a5730ea437c52b7887a152a95ac11506c54ace1b192b1822a1532957c6e30e260e8c37b52ad8e1e1bd2955c70f0de54aa636686eea54f08cc01752a58a7e04d42a647b590961ed2951c53f254304ac2a6529f90961ea294ec34706c51dae04084b28e631cc43b547f38422179a3d6c84b0fe50d0641e87ac865f0d0419780d0a5370c2c15c52998cba112426952978e221bca15bc23105b20ada94ac09509f6107c262529387564a461e28370a51f05e4946c105027140fe81f904b090a4102945c7110df540fe24d8489207d4a26421879e8f83210c3e05287878e1c22942c0c504354a0e03384710dca11ba940c06101e20614041527f904a1d8a11ac0c9019a00ba119c233046a1b222b7c6e50ade019c27d8470a4fb019c27d846ea4f713f4262527986da04e293bc0670de61b7c3708476a1d703c40bf8218a19743b4865855b21d549d638986faa4e71b7c37c527189be1452937c0f102fe086a936d25324b549ae060821ea4d313dc29b526781ee0d0a932c4590a22498e3ea926190861fa22bac5750d7215ba92fc5dd0e1149762eb8708a4b73a842c98ea6a4b3086410d87190e11495e2b8856f0dca495627a80670946105c23852538bb213dc2e0525180c203d42548082a49f13d4253846ea49b099c12a802ea4971b4c924c5890ddd491e1e78708a48b0f2438452438d7e490633087088a3f147c29880d0a47f212c424523d8da2160c377523b8d7248e638883a90ded48de36986eea46b15042a1802e999f08dc1858286997748d465d8585199d48d62bd857f197d) (ReplayFast.packedGroup 6 0x2b741478395252630de65a83d3186d32d668483d71969306e35e82950dfe182c60d828f0d6a2fe46d88335064e370431a83511b71306e19883b7067a3064607864118352b7697582ab0d821ad41c78add25270cc46a9cc1d07c22f8a56ec6c10d6a0e3c1558add196a30de1f08dc495bb1b0435a838f05560f5c1e98d0885571b0435a8d7117e20cd419883271ada347415592eb15ba0e3c4bf4add9ada1af435a86ff051e0a543058d5d0c6a35941a8c62b0c5e140c34142ab9ae21af437f83d919423c1c14a83a70c1635bc3208d5c83530d441558d710d821af437f81a91e0e0a5477f860b1aba091461b929307322b72669c289071906a66b886c10d6a4bac669838f194206a41ec8d1c835326044c28d471ae21c0437e86ff080a0cac19d81a9263e03441088d530b463df4675c4f709fa135a669d2eb1ae21b0435e86b50dfe0a3c14a83950c1632846ae83d91a3a0edc19e8d6f0c8235b21a8c2ab1ae21b0435e86b50dfe0d449758cd319d64b2468e83d919420e541cc828b186e3ccc30582451ab94b2616083bf1eaa4bac7768cd30e021bf41cf84071942502c1bf828b1e8533ae66982c1077e261438086fd19d634741cf83b707560ed42038ca11ade30dc578834703524c7c10893b31aa6090c9259249a57e0d82675d2eb1ae21b0435a86fd0dfe0c646b683d919420e54141827f2591334e9758d710e021b0435a86fd08060e3c56ecd1d12ff0f6465043519e0e3c1415589851ae20b0438086fd15ba030c06783511dfe0b0c1648f031d5e0af418680171e2a02c43858f130b8225fc6b683191a3a0844203497f8dfa1bfc29486a486a30aac7828add130a0b0414582991d1e037c1a88f01019e3c1417a898312fe35c4781831104520ad43c98791106a21143c487a125da4d8c1ec861316930c94344867c95bb0bd41558983130a25fc6b882c105763c0c16194051dfe3a3c14580df1e0208a415a87930f2220d442287890f424bb49b183d90c2618641928f150d1219fa25fc34906c10efe04884be86a308c415e42ab85821c0437e82ab06a20dec1a783e107a62a2c5438dc5077e3c0c15e82bb005208dc1828f0108060dfc1da81511dc50efe54582c10d8233ac9498c8b077e12fe15e802925990efe35e86ff15ba3cc21a8c2ab16921edc42587a905821c0436086b50dfa0d4492483d7097e0efc04892eb071e32d4201832b05763d5a1dfc2c11e060efc0498cd2a4930aac1608a8b28124bac78183bf19a7088c15e44bf8d7a1bfc25f839f0732311c1b082430c16503a25fc6bd0dfe32d4a0083610486334a1a8c2ab0d821ad41a884be96931b0435a82ab07860d441a784bf86920efc975940907ae12fc5a4828b28020e5465a4b49a5d6024438086c10d6a0e3c6138373020e06b225fc6c10d6a12fca009293071e309a25fc7010d82311c65a839906e10efe16086fd0dfe3c0c04982bd057600b41188237019e0bbc182830d098a3bfc7808f051e2a3c34164805d04de02342758eaf0f1a201c3a987e5097e104478484cf1e1e1a94073868f017a0f9474142ab85560efc9248b4907ae5044783940505160a547478f011e0a016406f92ed058a1e343c28eaf100e210c39e879f064a1a4478784cf1e12126401c8072a8233bfc78386bd0dfe182ca078cb519ea0914a00540f873e0e6462382451b612d2635e86ff1a12503c77f941107322d22a08c7010d821af437f83711691503e78386fd0dfe0a541cf83a51e0a3714162831907de3abc7418efd01d61aa42948220a4930efc16086bd0dfe0dec1f083d3150e37149248f0705160a541d583b51e023c141bf82c51dc63abc0a8804d00524b5413452498d821af437f8eff25262d266458add848a182c73743bf877e2b741f083d31b8a33ac5a49248a81b19047374b49876a2d24360929319164bac04886bd0dfe06b4083940b0c1639bc12293d51e2d502e15483f9263e4ecc75c82c71e65492638086fd080a4c7c75d82c71e6933ae72180910e021bf46628405035208442cb8e5e998b090c04887010dfa0a541db83ab076a101c7428c8b169206a41b082110f66397c3e8884124952b769758091077e1c0436086b50dfa50241eb8cc50486502c1458295072a32d4a0083b7076a101c6838add06c21b340d487b304221f4467588412491502e97580910e021b0435a86fd2815331697580910e021b0435a86fd198a502e1c78cdf196a10140d482110b2e33aa662c6c1198a0e649498cb4998b4baca0486bd0dfe502c6138cb5076e0ed46838add0d9a3314669c2450c1633d2662c6b50d7e3b9c1b087b30fa2210491e86ef19a6059c2c585731d263314252854aa8171b0435e86b50dfe0e541cf83a70506370c3058db90c6e36c2a04c6c10d7a1ad437f8d09071e0e541d3828b05063a143058e79280f18dc737540585360a6478282c31dfd07d607280bd03ea1442a01c091020e07240d55401873e0eac61352dd81d64b729ffc16302be3b3498f8eaaa7fb3c0c3268f0ca4b7496c74745af89ba13fc27c85050b5e4ba40738f9f1f2a164c78745af833a16bc78953fb8dfa1bfc929850527f31aa434153f78d7a1ad49fac62f0d0d4fce27c80d0a7e34da47a08f5b0c3609d29f7c5050b814fb6209800ea7d713b427493cca7d303a49bf53e7820e4b329f2d3e527ce3aac0d88eaea7cf)) (q (ReplayFast.packedGroup 6 0x139c7cd54458e9602f25f4c3ef07822fa2a21c49f0a2d510699a8f03287f08a4977534d89d213b49a6543d817a0fbc972d2e5064950ee2438516a8730f046a05437866a0aeaa1ac30305fe3d4a9a7d34f1f3150ce1f78da2a84b1cd4a1254318c5611d2a17cf5d0e16164c71e542d8e160f042c78d4ca85719346a354298ae211da977d2ef04e1509e77d86bd0d6a0ad46b287910c66211494a874d1de613ac05e538f89d613bc9c7542588e211e4039482f908e20bc3595395a72a508e1e983d91a9950866568da307c23452a0cc0592831507e1e083e68f471ce43d1541d8bce16faa0dc5550b8e16faa0cc03700dd505e0b180dd05e64c0aa0ac6130d0d504e7b28cc51e7d27d635a86fd0d7e022c043808d1e363adc7ae93e3252a13242af85770bca3d7c2e889f4a617016498554118c4a1a1aa07c64d1f31503601980351d6a500c768540b86063d92a04ccf50dfa1bfc34486a10c4a3d6c7b58f2305f6037ca03c3ef06495016246845aa803123422c53b78ba2145a981c0592696201c3c6826f0012000c981534b80b21cf43b2934aa5b713c496d533fa67e09d29cacce527230f5c64c538f9e4a4a5479143e98e160fa2985d30b0e954c9627484ed1de64a54778531789d202f2971c37f1dd94b2608181e701160f041bf81a1182a4ace9a2876ea5270ac468e52898ea60abc767c8070f2d3aae7998f5501264c5a73cce791e2933161188cc49d071f6422c4e7987823d92737c3051e8137063e387de9b73023c16b82ba9b634e0405e4d5d817a145c930874a9aa70c2434f4cfd87823d5267ac09306150c8e19183f0998b024c16982bc8b5f19cc2d74cb599fe0f8473e43518d7a1ad41a84c1b80b2035460d4c1d806600d47678eab0f963b5260dc09d00e2306639c8744982b040c09f4bf987820aba5f1c08b055d2b763c780bc951305b40b38ec8950f0c1415f47b9908e1ee24dcc05901ba078c101813f268a1dea4bfc7c70e911f2e04780ed05be4e52191c3230f951cbe39787f0861708dc18582be928b201c39449439df21c2c77d48e1890e20ee05e92e300e11fee00a804303be06aa3dbd30f040d1e3e41287508ce719cc772816f1d1919ce0b381651d2116be77b8f2902c63a9228fc6990d050f5642387fa864720f441d42ab8ea602f2135c34906c506a60d482ab04d64bac2d787010d7a1ad437e86ff064619cc1ea851f0806101c1db83ab035a4c7c01482e905da0afc145825b061a18ac3c787b7191634241a48cc48f6f1e3c1f08d0719ea18dc67e478f9ade357431b8d648ce716bc38086c10d6a1bfc1ca838f04fe4c94145839f05ca250a191c5af0e021b0435a86ff07da250c1588395071e09fc9928adc84d719cc13582b187da30dc4bf8d7084d706a433983d505563c1417a87010dfa1bfc28f840304d63c0c99a88e105ca3c0414c82291d1e0ac406f878f25120c7a135c6fd0e020aac339851f080e100c1da826b01963c140d486bf06160c347808f1500ba2a1c1918d0906fe3b8c0a881050a990c8e17a83e107ca1c2c4a28f130646494c787467384d60aac78282f503521b0435a837b04fe3c041c6839500ba0e7c1cc867305520c3478a87b71dfa07941f780e313723714974870b09de3c4c9aa8f0a8f6f3c5478282f5150e1edc6e283e50e163c4c9298f0f13720c8a543cf151e0a1bf437f8d710e163c4c9298f0f0d4a260e3478d6c8f6f1afc1eb8c8b06920f0c3db884b0f524aca4a1cbf1183a0f5c5fc467380ba3c0c99a8229271e4bb2135c2ab035219cc1358f008ce716bc38086fd264a23843398bf1183a0f5c5fc839f080519ce38086ff0ce5238638086ff07aa19ce172828b1e0d147e61b8d1c87ab354c5f8426b83520aac2d787010dfa09ac1ea83ed0806101c1cf83b7076a147a2d7c7010dfe024c04782e911c1147e02e82ab1e0a0bd40d4851f0ce6250c684894519be303c3c288430f3e0c7c06980e701a23c3c2d792531e2a1c2c78946738a3e0aac78282f503521c0437f83e106fe30745438e851dc6054401482bf1e060b949c8825b280d147e1558f0505ea06a438086ff17e226046508d6f06fe3b8c0a88029057e3c0c172939104b618dc6ae43d59e020aac78282f503521c0437f86731dfa0f546b88bf1130a260c68e83d91942303c7838789074a20d43c982b31e060afc11882ed01d602bc10c43d58ce63bf45f180631e020aac78281a90d821ad461b838d074a0f5406980df01ce036410c82211d1e3c3c757937b011e147a1eacc3706f6017417a8c1507ae0f545458c0f0f1a1e1440388430ea61e7c190868918322a2405e4c1989ba034434180f91e2a13947874c0f80ba303a60ac05d13760c7c3d188350f12303e976826f26ca3c0a339cbe31e0201741558f0505ea06a40f283ef01c634744dc8d9d1b8a0c7c97483e10f4613742d688351e261e249aa827527ee19cc78a4be39e021b0435a8ee3072a0dfc61b8ca095bb0a2c17242ab83520aac36086bd0d6a1bfc5f18335066230dc56e83d71d06303c1c682890506182c73c86351cdd303e35e86ff052a0e9c305940d1d092b761558add17c60cc461b8327066a1b0435a8c0f0506306c1c64c0f8cfe4edc78a4be385561b0435e86b50dfe30741eb83e117f22f8c19e839f18320e3414482830c16305431a8c0e95bb0aac36086b525d6) (q (ReplayFast.packedGroup 6 0x3d247ad8093061a4d9aa61c5050b8a155402c949d0826117c22c861309161a1c1868f60a93b113c7ae94a32939525628285c50aaa17040f480890d7a1ad437e831306121a0c34386990c5e019c9aa85e701ee03440498f5d1e82524477582ff09be3e1e081858f86fe4f2a0cec19d0b1e530c17e94d692f308a4392c61d25dd0bf6392808903d20f0417e472581aa0384a4a42fd9f4e0bf47c392951f2213bc02c80bd0e96210c3a089791ee61c94a778f9f0992536476254ef8dfa1bfc284868f0d4a35d4a66c66f1ad925e694a8f871f4e3e4427782fd00b202f43a588430e6a1d3c41a87d90f1225e43a688450f221fa418394db1f3e5334a76c617297d533617e800d056a5334333851292f33e9c17e8f9109de016435e86b51ea218cc114861d04ee25e422d845d06f60dfc00285551df201c4a75c15b02ad535e0ce858f1f4e530c94a8f9109de02540448f6306163d44180861d29ae07a4a7554d78b1e3d8ca6180df29ae0c147b954eb9f0e4a543928f909f0f4a547c88481090e3e1c2638f9ea9d33d447d386bd0d6a3e44a73c63329cb18746b24db9860a36e2a6cc2c529a919d6a6c868f0cea538e24394e10cca144aa70c48700b211742d08510a9b70254a6d54df8832537607684daa9b713cc07d945ba8b61312a6cc4870b4614425e7c6670cd64df40cd8bcea8bb01647c9945d1f11533694a86fd0dfe1a7ca6654d7812a034c06f80d501c2524c15f801f01a213cc7b78db91d85535601980a0a9a7187439254d18aaa055aa67c753100e209c7cd82fd25b60f0438584f51f163e6ca6686890c2e19daa66cd710d7a1ad46ba86650c5235aaa65cf9b0d7a1ad431993ad1ad5531e7ca86fd0bca3c942e88d58a84b0164049830b057e3d2c00f802d044608c41808f39017a00dc3a592ef1086184ca1293ac833b022402c819d0b1e530c04a929509fe529c2628f911ec6103420c8f8700721204a638f9f09923b1406a94c905de0c241878f731ea20b1411482af00e61ce43c954c9812a13fc2628021295752ac34154c78112016407084e1298e0bbc0f49472a98f138407086830d0e1a24309851324c652faa62c0df09ce5132a61c58f0b223e62a5ec4df00b2104ca5e54c18d0e184c26f80e10112016417d80bd0e9a1d3c42288350eda1e443ec878928a252fc7c8941126c63d42a5fc059297b121c22d547180b20c2c15f8f5104620bfca388f3ca977037c06a8eb8a973037c276861b289952de2e8896ea96b13e43418699295252cca5a80d100ca019c9fb54b59eda1c0437f94b4a953024c15f801f295152d60478ec105d20b1446754b39eda3d7438086fd0dfe03e40778f25080e52c676082e9295f0b145f454ab812a5292a54c7010dfe024c15d82bf01a208c4a54531388b201c40cfc55502b6054a0cec19d033e4c4ca5580cb27d952b63448324a9570f049f68f63003e006c15f545b80420342989c59307824c4c00f801b0042032c06682bf28b54fb604487010dfe0f047b1809306160c3415d94a7057e3d447cc822304620bfc79e803727da3e7c27c94aaa7db016407084df25de02f4309874d0d0e2114281872127da3e42a52c52d01a14c4e2c9819d01121c0437f83c1262651d4049830b061a0aec15f82230462529c7c594a509ea52ae34180d10d3252a607782eca94f024c18682bf005a13fc26254a580b23e2c7ca8f4b0a06038427182ff29431a1ca4fc61325dd4c4e1e08593033606740448059089e13b4a4f93130a1203e427c94a31eba524c04a80d50066034404f82ef1b614c4e276859301121bfca4e809509fe1314016840d0832136ca5080eb262603441868f5ea93b01647ae8f9501260c2c18680e12939527e276844f01120164a4f850909f2528c78d949301ba00cc9c282ef05ea524434154a389f21af435a809306160c349fa549f89da164c04486ff293e025427f84c5005a103420c84db012e52849899493061a0afa989c08901c2121c98954a185de0bd406882bf01da3d52a4fc0591e4a3d747ca80dd01260c2c186949d857e121c7a5823105fe3ce4a38c0bd006e51c2a4dc68328223dac34c8f8ca9333e9c2af8efaa92f1afc35a844f0aee3bac7b18f650abe1c2c70454959d8a13247cf54939ec63adc7af859309923d72a48cf550d323d7aa47cefb020652361e081a6a9173e4c791937709ca06cc9d454899de6521ea289462a90b12f49f1540f8e16503a96fcf2d25be0f0416081a700120abaa41c7550179520677c85931de551fe7d3859325b151f677d84eb1de551ee67a8f5b282251daa3cc2fb19ea3d6ca08940aa8ef4f8c2758f64a8eb4f8c2c98f6292874cd4a3a8d4d034e040c4a154759cf20f047758f630e16157c2dc5473817a51c63a588430e6a01caa37cf1b03623b4aa36c48702be01c2a35c15f028151a602c81630281517e02c945ea8cf06a49fe8f14a8cb3b04763859328c7193426154618e16164c5dc540b85f6502aa2fc0bd0e96210c39a805928bb00e424080728fdb1fb43f888350f8e1f643aa845b017a103420982fb28b713147ae54599086515e3f48512a8ab06cc5b954538c9a511aa28c2fb0782002c00681a709760ad2a27c55f0e1634faa26c48d0e4b0164392544b8b320682a24d2951f31511e2c88d468cdb157c9e546698cd219b46e249b982c626e29bbd3771f26) (ReplayFast.packedGroup 6 0x3d2a159c19d13724f049e984dd0b82171c1e082fb03d2022403484eb09be12e44c089852a4654749bb95191f424d543ae876324a614a42958843104a3cb42d78d6d01a21ddc3ca830704120acc18c8f74aa3b0c3ca4d83132a39548e4c2898109ba170436086b52a4650049bb94ed1ea64d541bf83951941548e2cf87010d821ad437e952126aa0e541588d1d080e08549298af12a2e059c7ce55218e021bf47c68f6b24a63c8c203951f87de3472a8ec6fd0dfe1a0ca8dc5290d51500635e86b506121a1ca82862ea7a713742e085c7078207a402c844f09ce13849bb93bf1f2a494ca5a8f251f2e0c240b78f6d07de01d49e98208a78326e417d81e9033a022402c80bd0e9e20d43b094010b223e2c9aa85011de61714081855527820502a04c5c10b8e0c3c341868728864feca045519a89617142aa805929da040c0a081671f49510e183831329361a0c3449442aa2f4e7c77a551580b2527aa76cf9326aa3bea7c3c1e901123e1aa50c0592941512e28085051f2550064dc82fb011207a402c80bd0e9e20d43ec874d108a0f040ce8591280217142aa93bf08b21db4044800b289550064dc82fb280216440ce84f729da3e52a89c68f0a2553b6243808903d2016405e874f106a1f643a588430e6a53b4a75c059000a01caa1fc5c70a2d50ee9d6943ea80326e41e0819d0dfa1bfca1d940129d63e6c282830f0d0652d435454eb93720bec04481e900b202f43a788350fb21d3442287910eda0674a289513019e0c3ca7585c4a80326e417d808903d2016405e874f106a1e24a008f4b2a17186c9b1540193720bec04481e900b202f43a788350fb21d3442287910eda1d2c42187e9033a51447a393470b8a1554a00543b93720bec04481e900b202f43a588430fd20f040ce950b060e544c7cd85050d0652d42e086891f2a171ca1d551393720bec04481e900b202f43a788350fb21d3442287910eda1d2c42187e9033a51447a39416aa17113c0ce86bd0d6a542c7cd85052a1f0c249fa550b93720bec04481e900b202f43a788350fb21d3442287910eda1d2c42187e9033a51447a39347282e171418494eb8aaa53c422c541780b24d1c2e2855508b2117c24586130d0e3e929a3c4f70a0a3e827a3c059090e1164a0d8510937307a40ce8089137212dc04a929509fa131401684191e8e4e1ca5382bf057a0c14160941725b23dac7c084e500724ea49a3950aa82f4a5427784e11f124be4a2e8039183202829c3c09509fa131420c85c1096e065c38086fd27c63d6427784e109023d947af84c92992494c2918eb703b60c2478d840703663d541f78b849e8f13f42e28555012a131420c840d004200b494a8059270e0c2ca5382bf286a0c1405e874b0e9e210c41a87350fb251747a3950f1e913d1e02c845908be120430e8f46a70f13f42e085c7012a131420c840d096e01649f18f59270e12043ea87d9108620d43f4874f0a2202f47af82ef2992502a4dcc1e9033a530c4dc94eb09de4ddc27284eb28ee019c9aa8f9501260c2ca3e9253279e0dfc79294171eda0c14a8254eb93720c0c0f4819d0112016405e874f106a1f643b094eb19ea3d74a7f8f5b26aa140477585c5020615540a081671ec153fe67a841329fe4e1e02c85c50aaa4e1c22c54ff99ea13dc7af8617297953ae4dc8303011207a402c80bd0e9e20d43b0819d2a0253aca8885911f164d5428094ff1de5544602c8f4926aa140477485c5020615540a081671e9d051602c92e31ee23bb40b38144aa1f024c3a788350f121d2c421879f0e6a0c0c02c8f6b2a160b0415e8029044608c41378f3706f60dfca0c8ef102b60542a85c303063e0c841f7868f1e46494c7c654eb81260c0c04481e900b202f43a788350f121f643a588430e6a113ca848f4b275a09c413a8223001a000c1bd837f057e117c0378ef301961554a7555098112016405e874f106a1f6420995092a1a033c2e285552a161162a86c0930e96210c39a8059057e08c4797803700e6542e2458f4eaa13104c0498059017a1d3c41a87d90c3a117c2aa85c5019e0afca83c22325dd541637e85010b82034407d80f70bcd540e02c8724aa030c0c04481e900b202f43a788350fb23d747a095011eb64d5428094ff1dd5540602c84130c3a117ca5e85551ebe13dc2e249b9833a530c36086b51eca3e6c049830b1ea654049bb84df09724d547d083951df6494c158810306fe3cb4650819b137154067b2809306163d4ca1a81e90112016405e874b0e9e210c41a87350fb24db47c993550a023beca7fc5c502060dfca7ec55527954db6209936d29e3122c7d2536d8126016422c80730aaa00cc01b85c51d8e3cfc067936ca8271d3c41a87890e96210c39a8f6501260c2c7a9943500b2504c182822528320afc137815b003e00a41bd837f02a23beaa61c1e90112016428285c10b8e53c467a830f28221a0c7ad94f70d12530c3ea87d9091a210c41a87e90e9e145c05e82f5292153c628281e9292a53cca7894f726aa535c7a08f611dd653ee0b394f986fe4c0aa7bd4f51f163d6c26f94a31f1953d622784e709c23d74a518f94a9e70bd417f8f42a9e3525428281e90112016405e874f106a1f643c494c329b23d6c9b3830d2829536628285c50aaa07a4044935529ae3d047c38eeaa9af1bf437f830d0d0652a4354536780b2)))) (q (q (ReplayFast.packedGroup 6 0x1ad422786bd0c66115c3a688450fc2022425e8f9a88af104c22b8f991f364fb63858e3c898701642708487089e2f3c3a788350fb230743a688450fc21db43a588430fd21cd40f486b50d7a18cc0cc943909860254262840d0a264e64a5f44c38a121bf42f2848709c2113c0cc808927da52fc9d6861d09863d4478c8665276d50e628486fd0bca06647d38f2d28261744a1c53ed8332022402c80050016104c22b807103463c940fc8e24983b113c22c845d081a104ca9493ad1f3525fe42287e109791f7e24384e10626022402c81e90fbe50d405e874b0e9a1d3c4218845106a1cd43f4876d0fb24fb42aa9545183a25fc0ad817900e2001401a94bf1dc21874768497f92fe171c2884c1d819a06640cb80590e021b0435a946f02b2054c1c6815b02fa01c40ec80371839551604481e900b202f43a8882510061d34422876d019e03240cc819712865264a3882bf0abe088ca818ee8a7db1d3c41a87d90e9a21143b6874b10861fa439a81e9018a121c27081990112016422c845d000a002c03881a70346056c1e081af0a22504c2e381f90c3a086c78c47df83d2138404480590fbe4fb405e82ff1ea254fe2ab8f4ea7db1f7c2aa953f09fe07a406780cd090e1384227850903320164034874b0e9a1d3c4218845106a1cd43f4876d0fb254eca5f86130cfe1a2428b953d0b8e25fc0ad8071096600046928ddf0b4e4fb24bfc0c5019a1b0435a815704420fe41c647df89fe07a406780c9090e138404480592a8602f417d82ff293a3d042098db90576116475a82c10fbe25fca6a554380b21d343a78845106a1db43ec953b08b154fe27f81e909c2142404480590dfe54fc05e82fb05fe3d04aa0cdb909ad54fe27f80cd090e138422785090332016403486c10d6a1d343a78845106a1db43ec953b08b252fc2aa953d28de05640a984b3071a0e846928ddf07ae35eaa9ec61b1ea2157c774546f83d2033c0648089005203f408282bf034e068c1e0946eaa7707a40cc80890016104c0d383c1293954e63bb8208aa6f02f49a08140aa6b5414a99c08f09ad54c622793f6a7eb1af435a82ef27e954be20684132a523e52a96c30f24c554ae3ea87dd1086201c3f4878d0a2e09c434486130cf9498e27086830d0e1a243099262aa4f13bc22785c50aaa0164a93840d082654a49d693bf08b954a604a84c4aa4f13bc2e2855500b2116422f848b0c3a3d3a931c45d24c6145aa92c6891ae219aca84550faa1235c43358d6ca87f1d3c41a87d90e96210c3f4848700b2104ca5e84590c3a15547a185bf0d1e50faa84d37d1acd4dce9b9808900b254247b694e78d1e4b9a9b9c2f706023d0a4dcc05900d23d547a0861d26e506760198413013e1d143a18835108a1f643f58f468333067436086b50332034c06e80df01aa0384a6e94550782543c04789b925f254749d494e724a63c947918f1900ce4d54a0083951dca3cb4a91c37f0c9a3282a73d2f90b3e1b0435a8f8d1f2a4e7ca8b8f4d00ce0e541bf9401194219347d052f989ee14047c649b9833a066406e80d501c2543c04780df29ba51541e080d300d21af435a844f137254745e794e725f218cc2648f4d099618744c084ad1a555476032830701a126e60ce84fd1371543e76192531d61539e22786bd0d6a2f3c31982b324a63c947968f190c9a5392159cf951f42193415954dd9e3a494c7b75455a7f2494c78d8db91d614fe67618db91ebd3e0e7b28db91d8d2f3e35e86b52a1d26e60cc80e1033a13dc2c88f948567113c35e86b529ce3d320ccc19d0e021bfc4dc82a907820acc25b929509fa17040cc8f83179e4f7c7b5926527525474a908097058a4b6433882e917e9499637e86ff0a12139496c8f85861e4fe25e7c095033a13f42628419252a3e042e0840d00420aa40cb87010dfe2f3ca008f6b1f0a4ea47c68097058a494c1748f2303b606cc5a84f858072016424980730e6e21143e9842c979f4a5425b81970e021af435a92d90c6613949d48f8d012e494c294948b03b62dfc5e78b829f0706640ce82b309fa26e41e082fb0dfa1bfc27784e11f0a2fac18793df29924fe25f5c09509fa131420c840d005600842e083c105521c0437e86ff28023e0c26492530a52148c174840724ca26046968beb06323442932c701032e076c7b48eb91e3a1204a2a4f8385f6022402c8f4d1f0608a401c848100e61cd4421871d0f0a003c976810102060dec76e8ef502a205f47bd4f85812a067427e84c50832170404481970e023e2493292f91f42120492985231e5a076ca2a4199833a0acc27e85c10b8e17142aa8095098a1064206929513720bec0f4808900b202f43a5874f108620d43a087e90fb21d847c28f8100720664a8893df1ed653749d482c5014153762498510a7bf0254262841900421bfc18394db29ba03420ccc2b3012a067427e84c508324a542e0840d0b8a15544dc82fb011207a402c80bd0e96210c3f4874f106a1f647c28f8100721d3442287210e82171c114800f03324f7c9e0cf8f093a14427c2c05908b2260624584811f090ace4dc83c103d206740448059278213742e285c10aaa171c9e982b31f16019c9aa8ef31f2e040c0b381410eba1d8442188350eee1dbc0d0898128223e6c2728f9524a63c9410481b307de3b047b6808f060e5412a08c30f2821260677982fb29f2) (ReplayFast.packedGroup 6 0x260473c8d248983137426092db1f4e13bc27594492aa1130626e8bcf06121a0c94a86991f3e13a47ca424983d2115c0cc808900b2092426087df286a02f43a788350fb21d843bf95272a22092422b84c103d2022402c81990fbe50d405e874f106a1f643b0877f2a4e1d2c42187770e6a17042e385c50aaa167c03486c10d6a3e1ca8b92531cde4d541ca8ee50b5e4e541044e6f9e463e3c0b78205283206bc0d98f370f963afa3bfc5c50aaa0164a8c94f1183913060cc86bd0d6a032406784f70a02141427e934725f23d347ca86330c3a38dc6a28e3d0c9a0f5c33395011b3638e419b82ba849307a422b819901120924260877f1ea23d347a9870b01f635345168a3101a20f04737477f83d2022402c845704921304a1a80bd0ea22094401874d108a1f843a588430e6a06643bf844f252a4d94a1283c11a8e503c6a65425a52a113c03381e901125254a1893e3060a5092a4acf9f1ec603eca4a543180ce02240f484c103321af435a95490aaa528423c9430a94306640449484a8c306cca30536583d2022402c80bd0e9a21143f087910eda0664a098f9d25b11dfea1a845703321af435a86332aa21dfc30e8a1b1c6e351471e83c10e16199c7b1954f1c711dfe3a688450f221db40f4819901123e84a0980fb078208a40d281a7055e4b7c08082c11dc206dc96e8ec689832f3c184868300ce1a6419c8f4d1ebe0bfc11494a0849307a422b81990112016406480cf098250d405e874b10861d0439a877f26ca50dc27a8f9f1f421c2c6a683c11ebe4fe466282bf057600cc79d80170052088c1609419049202740ad835f023206bc09c8edca6cb07a40448059017a1d44412880303321af435a844f0c664d947a88f53278354fcaa4536583d2022402c80bd0e9e20d43c480cf019206649e0861d1a8a38f41e083e10e163d8c9b28276a78307a40448059017a1d3442287e10f221db40cc8fa71f42504c27994cf1f3b514425e44c183d2115c044805909fe13e42818f951e9a3e3420982ff017a1d3c41a87d90c36116c2458f9c88af115c0cc84c109ba138427284df0fbe4b62260c1e908ae14240cc808900b21bf426085c50b8215543ef9435017a1d343a78845106a1db43c887e10fb21d847a393c12a325444033929526aa3e1ca4485e72a0203dca4ac093060a03429e0c5c50aaa06643ef808903d2016405e874f106a1f647a3874b10861fa42e085c727813d1e02c848718391f7e5e7830900ce4a54a82949509870f044b644c183d2115c04480590a02141427e9435017a1d2c3a78843106a1fa43ec84c11e923d2c2098f46898302240f48059017a1d3442287e10e96210c3a084fd0a02033c06481990fbe121ca258f8b098212f4326800509851f7e04481e900b202f43a688450fc21d2c42187350d6a141435e85010c6613f406681990fbe3e2ca42d4eb09791f7e04481e900b202f43a788350fb21d34422876d0e96210c39a81990fbe0f040d38d4501fa002c00081030c3a1164038819f1df51f7e04481e900b202f4a69941288af115c3ef946f89c6137c9a747df83d21f7c22b819901120164aa69435017a1d4441288032aa2019ca378f511ea61c2c6a68a310b6a0f042e88f411e320c14a38c0f701a151be94a808903d2016405e874d108a1f840cc946f093a5214a3883c11a9a55047d254718e9a21143f08199011251c2a42c47900ce02240f48059081a0034a4f8470a8df4a543a688450fc21db43a588430e6a07a40cc808900b2551ca4283c11a9a06940d381af000201c40ad946f2a83518caa0546fa87251bc7bf5485a52a1d3442287e103d206640449413290a0c1425e9424a8df03dca3755518d7a1ad47c88f930c661c2c71e8d4d1c8628b433283c11c8e3d6caa7c305067155360f48199011201645e783090d061a1c03386890c260ce4aa68f511e82127c17d83c1017a3534692874b08d2210c69987e90b4e145aaa6c1e901120bfc24f8f4f80b202f43a588430e6a01cc00192ee8673024c15d833901a11f7e26e84570332022402c81e90fbe50d405e874d108a1f84a1b92952a963d3ca3883c128c63534aa0c70b1f3151c628486ff097a55049f14f4f88ae01640cc87df09ba02240f49435017a552ca1b8751104a200c7a79471093a11e43a788350f120334206800d2a9a1554239861304e155360f484dd2a923e8aaa5c74d108a1e443b681e901124b64a0994512a953d3e0f484dd1ea23d4c38585b50b9a3d3aa38d2950e9a21143f0850903321bf437f95472a9651c43858e431bbe119c71e86650d3e391aa38c1e909ba033c0648199011251c2aa5c74d108a1f8426e8199011212f496c5471a8e23e64a318f62aa931c2c2dc55478e96210c39a94eaa8df0fe410c5437819e03240cc86bd0d6a3e447c986330e1635347218e3d078219947ad94371c8d1f7e0f484dd019e032404484ff0a063e2c7a482ff017a1d2c3a68843108a1d043b687910fc212f4002945109873d6c6dc82bb1d7e0b040504457889e1f7c5e79435090e13840cc8089032e016436086b503d202f43a6874f0ea2211441a88250eda1f644018c1d0aaa130c07b8457012a1314010802b01a20c144a1815902a606041c644578e9e20d43ec874d108a1f8435a844f0d7a18cc27081990112115ca5f946f097a4eb2aa2cf411b723ad2a37c4e10332)) (q (ReplayFast.packedGroup 6 0x924a7989b912fe121c0448059017a38fca53830d282a16ba71fc08900b202f43a788350f121d34422876d0e96210c3cf873503323d047a780730c260004001867d034e09bc34483d3064926e61248f55294e0c34a31497f83d2066412489b919ea25fca0584870112016405e874b0e9a1d3c4218845106a1cd43b687d91c7e4cfe1e081990112016499f543f99fa3dd46a38d4d2813199c6a44e3f8a121bf437f86a51eaa3d943478e471c7e1c2c3378f63297a13f47ae497f83d225fa9b9cf730abe3bb24bfc4ff019e121c0448059281213fc4dc8cf50492066404480591eaa3d7417a841312fd26e60f489b8a6db391c71f866f1c7126e61249479286a26e4154808900b202f422786b50d7a18cc28486fd0dfe1a94243937326da3d447a984fd078250fc9d69508a6e70aa4a1a819926da505c7a9536d8112016405e874d108a1db43a588430e6a06640cb8f4f00e618740008e79034d3aaea0b8f7493731bfc3808249019e03240cb8509090e51e44dc82bb057e08c417682c1089e022402c80bd0e961d3c42188350e6a1fa43ec8eab28f6141c9b9936d1f3551ee243844f0996144c347945c9373113c35a86bd0c661bf437f86a513723d92755cf431d563dd41129502a8f307a427f80cf28c71424124808900b21bf437f94f3017a16bca24c61328731aa433f540985f602f43a585af1086184c3f4867f0d12144a22bc5571ec10926189824900ca33d4183845709ba19cca04947b29364b6c0cc941307821dfc4b69504a81319cc26e8307089e139c9ef94db09824dda9efd3df1f2919ce26e84e109ca137c96c941127be3e2a22bc1e908ae19cc124830719ea019418981990112016497c949b28f202f43a788350ec250e4a0494319eca3d7c38580fb1462034297cd2f91e6e3e04a079413282f0f043858d4ca81f3cdc7d084f51f253e067af84f51eb53cde27c85031f19115e3398249060e33d40cc808900b23e0422b940b017a1d343a78845106a1f843ec944928620bf49ef8f37277e104ca079416a893022402c824919ea0c1c3398f8108ae502c05e806503325124a04c3c11a9a25b438580d101f63e8222bc31300b21a0c34384c12922184ca9782fb08ad3e06339824919ea022402c940928be502c05e874d108a1f84339945f049233d40cc80891f020bf427b84fd268e503c7ca545f8a0a13e47cf54098ce6092467a819900b25024a05808900b202f43a688450fc21db4339819928920f046a6945f034e1c2c7c4800b1f42131c25e94cea8931d3442287e10ce609241838cf5033202247af94db28874d947ae5409811213fc27c8f951ebe104c17d897f817a25fc3a6467383d219ca9dbc5e70b811f7e2b985c48ce71f7c1248307011201643399479017a1d2c3a78843106a1e7c3f48761276e5024a1cc30719ea01940cc94130b8a54649ef942b0782351c4b6864d2a0a3e2aa15c55500b23d6c2b58eeb1ec2040c0b38140a8273e447b18fa7252a0f04a158f98a8135044a048f90a76f022402c87df04920c1c3399479017a1d2c42187e928261f7c124830719ea01940cc941128863d6c2e883c11e4625b4a3846738fbe092467a808900b2121c33993b7281602f4a18c74f106a1f643a688450fc21db41248cf50332022402c82fd0b8a15549ef84591e6e002ca4642fd833202247d38f6305fa503c7cc53b7890e113c124830719ea4edca12c48700b217142e085550b8e54b29dbc509033201a47b194c107824edc7cc4673849233d404480590ce6502c05e94138fbe09241838cf500ca06640cb941301ee03444b68a310e1639e2a09c751104a200c2cf824919ea0664a1c870b1a9a16d41e085d11e351fb6047809509ad19ce12483070fbe1a1c30986830d1233d403281990112016433980f701a202544b68a310b5e0f8c05e46738b3e121c22785090332022402c80690dfa17943f686731e3602f41e085af276f25b469284c5086212ba3f6c5d1276e284c3f6540f8826518a737cd4d1a82169c69947df83d2092467a87df2816022402c80bd0ea220944018e6f0a12066437e86ff2a965014a0783c11a8e3534333869f1a91503e7b185011eb5501667a870b1a9a16d41e085cd1ec139be0f48e6ea6cb104c25e4e6f849233d43ef940b0112016405e874d108a1db43a588430e6a39bc24381991f020f0499fc1a7000201ca7c0ccf51ec613f479bc74f106a1f6467a941329fe3d72737c7df0112016405e8487033239bc1e08d4d28be3494385843d1f1139be3a8882510060664a09870b0b9317242da47df849233d40cc808900b213fc28181e90fbe3d6c7c582fb19bf02f43a688450eda1e443f08f9c8fbf022402c8cdf017a0bec1248cf50fbe3d5a66fc7df090e13fc2828249060e33d43a585af1086184c3f4867f0d12145c7be84ff090e3d5c0cc95430782169c6a647df851e0922339c2fb1e3516be3a788350fb21d34422876d2a7652fa28fd33f01791306184851e88af02f43a788350fb25012124c45703321b0435a81e90492137426085c10fbe171c2d7877f252a4d541ca947d272a19cc9e7837f19ca19c466f467380d23e84a8c8fa524a61d743398f2d108654e23bfc4dd0b8206640cb870126ee3e3426484c724a6148c0ed8f8129163e3c24b8b9a8b5f13742e08199032e113c27793771f42536c2638523060a) (q (ReplayFast.packedGroup 6 0x88c9ca82bd05820c7a4bfc5af03d2022402c819f286a02f43a688450f221db43a588430e6a05141248199089e337c4bf83c10d6a1af431981990112351c6a6896d034e06946a28009020206bc33782af1dc2517416082c500a63b1c797c0ef016138fe15e82c125cd25fe0cc819f03d2022402c9435017a1d4441288030e9e20d43ec897f1ea63d0471f952727823d4271fc0cf2a1925fe0cc819f0d6a1af4227863303d2022402c9435017a1d3c41a87890e96210c3cf81451c7e024c4bf868925ce0c941609395057a0dec111826e92ff1ad435e844f0c6606644bf8199049216bc66f844f0112016405e874d108a1f843a588430e6a517426393651f3538fe2278f6527ba18746a283e11c79337e35a86bd089e18cc37e86ff1e9a1a947d0897f8c3a25fc71c419f83d2067c66f82fb1c7e022402c80bd0e9a21143c8876d0b5e3cdc0a28199078235344b681a7034a00240d782af05820b141618f2f1693016405e874f106a1e243a588430f3e4bb4a8a83d9169138fe2d781e90112016466f82fb017a1d3c41a87890e96210c3cf819f1e6e05140cc8f4d04524bb4a8a837b0cfa4e54a564cdf8b5e07a40cf8f37028a092417a94d71c7e12847b0419f833e337c17d81450332022402c80bd0e9a21143b6879127ea0f044b681a7034a00240d782af05820b141618f2f9d6a4e5c79753f58e9e20d43c480592a15337e17d85af011201647a6822903d2186c977419f889e05140cc808900b2067c27c94a327ea07a405e8e3f0e9a12044228f590eda1f84263953b097a52720cfc1450b5e3d347af82ff01260c3415f82bb03d2088c1609462828b16bc1248f6f0332022402c81e919be3dd418180bd0e9a1d3c42288350eda1e443f08761033e3dac9a8814519ea521c7aa414589ea3dd40f481990dfa1bfc7a181451ee6501638586a11c861af435a93cd9c8e19949b3c62b1c79067e12481e90112016466f8f75060602f43a788350fb216bc0cc936719ea067a9b3cf751ede505427b952699bf09240f485af1ede13e466f8cf5061e067ca4d4cdf8b5e09247b784f903d20664044805929e602f43a688450eda1e443f08cdf26a2535c7ce8f5499bf09240f485af1ede113ca51819f9eaa067c2458f708b5f092437e86ff0a1216bc26e84e109be499435484e509c2137c96c946f09ba066436086b50d060c349f18cdf252a4d547a583951de64cfe1e0837f1931337e26f84e109ca4b6426e867d0d7a1ad431745af8a12092437e86ff19be1a942d781990112016499f9367280a33d4a0581e9017a1d3c41a8761279a1a3c9c48d4928260f04a1585c4a79b337ca028cf52816022402c81990b5e07a405e874d108a1f843c8876d279950160f48cdf286a022402c80bd0e96210c3cf933f0a12092437e86ff0d4a0664a02868f1c8e3524a1fc3d70649501666f94350112016405e874b10861cd42d792d9000a01cc24e8fa4800b022402c80bd0e9a21143f08199000a12f29b3d33f19be4d9c67a940b03d2022402c80bd0ea22094401874d108a1f843c8876d19ea142412486fd0dfe337c35285af033250fc2809413280a4f32a1fcf931eb61a3c1e08d48a6cf07a466f933f286a06642d78cdf0a12092437e86ff0d4a4d9c28080cf019250fc15f82bb04460b04a318f5327123d42a31c08900b202f43a788350f120664974942304dd50fe0448059017a1d3442287e10f221db428482490dfa1bfc66f86a50b5e0664a099389279b4b647ce8f64a7131a3c3858e46a6cf1af435a8f930c6651e299fc50904921bf437f8cdf0d4a16bc0cc808900b23dac7ba943f03d24a54181809306163db405e8f430e9e20d43b09367028a3dcc385933f271105162e2856b0aaa05129c4c1e90112016418180bd0ea6201c4138751104a200c3a688450fc21d2c421873503321c2c2da86770a1652129b3c24901260c2c7a1830303d206640448059019e140415f8f7304461c2c977933f9c8619947234cdf8b5e142412481990112016499f936719ea26e417a84ff0a0607a47c58cdf1eb54d9e0f4850904921bf437f86a90112016428485af267e0bd405e874d108a1f843b69367033219f49c483c1034e002c0049515097a4f329c4c5af0a124cfc9b38683061a127c71f53678332022402c80c9019e140c0f48f4905fe02f43a5874f108620d43cf878926ce184c33f868925ce0c94160939505760dec9768f5aa6cf3d2402c936326cd4cfe12480890dfa1bfc7b581e90a06535ca088f551e8653cc11495150d5219f24bfd3891c6d16be0f485af28c633d4a05808900b202f43a688450eda1d2c42187e90e6a066412485090dfa1bfc352943f12fe121c99f8f650d1e391c28b870b0b8e17047b15463849216bc4bf819901120164a1a946303d202f2a31c44f0d6a1af431994350a121bf437f86a5090e1d2c3a78843106a1cd43ec87891e8e15542e2941528f252640319462a8f31a3c9b654638aaa01647a9949900e601d4001815b04de0dec0ab5415889e1ad435e86331e863dd47b98f858e16187471e45af849214244bf89b903d216ba4dcc6fd0dfe3e122d7c487011201642d782fb017a1d2c3a68843108a1cd43b6933e833f022402c824905f602f43a788350fb21d34422876d0e96210c39a82a9033233f44b481a701fa002c000810308b201c40cf8eec8b5f) (ReplayFast.packedGroup 6 0x37c0cf800b2976023c7aa830b0d7a1ad4315419f8332001406f80d501c2002c05a80dd0d7a1ad47c19455033e019467a83071ec6536ca1884f525f218a430b942e833f001406a954501ba0384a2a800b1f06066406986bd0d6a067c124955100ce52543858e431462034419693cc84931af435a844f0c3a18cc50d8e3d0e1652520cfc199000a037c06a80e1001602d435e86b509ea18cca1b861d091a38dc71e8dd90cce14849b640b58d7a1ad47b78fa127f20f04a0b8d471a9a3e7c326866f1f2a351494a84fd27be18ca005c00501c2037c06981990e021bf40cf84f90982002ca5d808f078225a4068830f1e8602d49a98c9908064b8c1da8ae902a204147b8816d1da902d60cf84f90982001407080df00160f040cc80d32976023c4b480d1061e3d0c06e8f1d016602d404480590d821ad41bd8395071a4bb41cf8181272a1e320cfc00501c2035406f80d303323dbc76193f906120f04047896901a2067c1478f7a833f140c79b86bd0d6a3d3430d862f1a890016002824903321c0437e819f0b524b6c17e89430782351c6a686711f4e494c2038f2d0b5f0fbc68a45a9833e00149b285a900ca0c3c26e868303320f044b694a48b532fac9b2877f033e09240cc87010d821ad437e83c10b52494c20393531a2a0e541f793551e4516a62d48199033e0f044b493650efe001412487010dfa3d442d78c9926a60dfc2018ef9076a2ba40a881051f4605b476f45af878206647a880b90176022402c86c10d6a0dec1c692ed073e0e943c68d15100e0fbc3b98f2b034a03e40d782188b53066412485af033e1dfc9b28beb078216a415487010dfe4ea426482c505d22fb22d4c19f078206646a680050b5235042d88d3309d24fac2cf89690552092438086fd29664e5c64c935306fe100c2038211042a0eac9928b7715d230c40a88119020a3b6a9cbc199017202ec04480590d821ad437e837b072a0e34976814d073e1e342f19395900e08643b981af03492fae9b2877f033e001427684e70b5e09240cc83c1272a2fac9e9539585521c0437f8f9909920ba47629387858a2fb29b2c19f000a13742d7824903321b0435a89b907823d349b28f8d252a3e542749517273e0dfc1ca8c98a6cb092400284dd137216bc27384ed1f2a2fac7cf477f800a13742d782491ede1dfc187949b2992139c7b6477f849216bc7b7819f000a066438086c10d6a1bf43bf8f6b26a213a47b9925326aa101c1ca9353a72a50823bfc0050b5e092427384ed1eda2fac7b9419f800a16bc12481990e021b0435a86fd033e4b6c17e89431d7e13bc275947701260c2c9a792530efe101c9c78f3ba6aa0e54797c3ef28413afe38086c10d6a1bf47b28fa701260c2c92984071e5a3e941f7816f28422bf44bfc3a50719250e00292db0b5e3e847cf84ef09d61dfc94a8f9485fb4d4c7ba419f800a09240a2819f27c612dc27494c31ec5067e27694f5270e3d8a0a2c4dd29ad002e7b78f55061a52a2002c1450b5e09240cc808900b207a40028cf505ea02f43a688450eda1e443f0819f1286002c17a81e901120f046a3896d034e06944bf80090202040c0d782af05820b1416193a91e5e5224a0b864d28264d547c5400b9286067c2d781e9011201640a28249000a33d417a80bd0e9e20d43ec874d108a1f843c8876d03320f046a38d4d12da069c0d2800b001204040d782af05820b14161897f1d7e3cbca0b866f05fa117c2aa85c49e5f3b847638f3f00a23cba75fc199078225b46a68089018a13dc27982fd28ca1c2c0588ee100a23cfa4bfcd4d1a8e1bf437f86a528123e824a1c19f0b5e07a40448059028a09240028cf505ea02f43a8882510061d3c41a876103321bf437f8f651eae250c97c897f0b8a504c66fc70b0d421a34723497f9eca06642aa942b2a92504a4a1c97f000a33d42d78f5f033e3d940f4808900b2051412482f5017a1d4441288030e9a21143f0876d00ca06640cb87010dfa337c9ca9421080e494c4a182fd03025344aa44cdf99ea02241bd8387292e3bac2e2810329f925fe0028cf50b5e3d7c0f4808900b2051417a80bd0e9a21143f0819909e6510a0cfc5af03d2022402c8145000a0bd405e874d108a1e443b6819f061e01942d78249033202241e0896d034e06940048101035e0abc16082c5058625fc27c94c90d0e0344a5a861301de5044a628ebe92ff3b747618f3b1372014406280b0833f0c3c67a8f5f09f21a1ca088613289a3d6a002c1e9028a022402c819f286a02f43a5874d0e9e210c42288350e6a1e7c3b687910f1225fc00281990b5e50d40f480890782351c0d38009055e0b149d48cdf1f134f447a94cdf83d202240cc83c1034e000407e89691a9a0164976936300de0dec7c4815b02a2523a002c97f03d2022402c819f286a02f43a788350ec209240cc86fd0dfe00147a99511280a3d42002c97f0b5e07a40448059033e50d405e874b10861e7c0a2824903321bf437f9365272e337c30980051f12390c33286a11c8d3e26337866b287e351a002c08900b202f43a588430e6a4b647c9800524aa01cc7c484971f494e5e4bf819f028a16bc12481990e021bf41888f6527c63d6c97c84b700ce5404a09870b1462034407c840728663c6a9b2c6fd0dfe3d7c3528fa119be184c9cc936c99bf024c05e874b10861e7c28f92ef06f6))))) (q (q (q (ReplayFast.packedGroup 6 0x32400281a900b23c2c78a929527fa3c346628db90576023477f8eaf058202f401b93810141172624380e109ba033c064805900160c2c7798edb011600d40af883a87c71ad419c85c925d6028c06680c9035a00a435e844f019e18a498a40a3819e03240d68029057e041c07e92eb000a06a436086b5072a028c27e83e31f1307b477d8ef31c07193477543e3a816038426e8005035201641f18dd9011602f43a788350ec23e2402c861d1df63b842c7c37f27b10f8e22786b50d7a18cc07084dd019e032402c800b1f363d2c1858ef31db608a4045858e81474bac36086b5072a113c35e8633019e03240d68029057e502c08380fd261a06bc24380e109ba00140d480590d7e06642bb8f8307c6525c04580bd0e96210c3a087e90a2614442e385d11cde0ab40518e030cca4cee796931f1d8d380e71e85a71c053e0e0028199089e1ad435e8633281601647d38f631ea23be476f808b0c3a08a42c7c37f02be4cec68143e3a816121c0708005035201641f18dd9011602f43a5874f108620d43f487d90a22538c2d08efb0b1e3d4a6eccf650c3a3d021f1c44f0d6a1af4319940b01c2016438f808b07c51c7e7b28f411dd61a4e385837f1a05172607084dd000a06a402c8f1506061a4c67a933527fa13f40cc8f13017a1c2c3a5874f0ea2210c41a88250fd21f6440194e30b911a4e0028f150606121c22780e109ba06a435e86b50c663c0430e869327fa13f4789867327d91a4e00280591b721c7c7574673800a3c54780861d089e1ad435e86330606038426e805903323c4c3858a7d07c702f43a5874f108620d43f487d929c10ce62608309000a1c041f18f8307c6130418489431bb219cc5e7833900ce5414a37467386121a4c341433986120f8c34186870c2619cc2608eab000a016436086b5179e019ca828339065e06649a9839525d63c0417f94409bb30c24341844f0d262f3a4a1c6ff0fd91a4e19f951c87c719cc2608eab000a1ad435f80c909ba13fc2828503033237643498f0f28be3e5497581ad011a3bd42bb80fd0abe382469983e31285376600285050332140c26e80c909823aac18480590efe022c17d80bd0e96210c39a8dd88d27001428281990a0613fc26e80c90ce6130475583090d6a1afc349830b1e1a3e6404582fb25d606b4779857701fa157c7048d3312870f849e546938d2633d400285050332137406680c909823aac184805912864bac0d6802901fa041c98a8613297a002c3ed82fb104a3d8c7758ed30ec64ce62af946aa62b1b0435a8287051e0e3a4a1c69319ea0014282819909ba130475583091e060bec05a4693800a14140cc84ff09ba03242608eab0612250c7a5830b1e1a3e6417f808b0d25250e002850503321374064830912864bac0d68029057e4c54992c2fb05fe3d0298ac413011a121c2608eab00b2002c05e874f106a1f64a9e845892870014282819909ba13047558f0105fe186c005467389823aac18480050e02250c3398f839e1e2fae048930d035a00740838beb01a119ce2608eab128600143808f830ce650447858091261a06b4a8e810717d519ce2608eab12861bfc5e792952a6613047558943179e019c7c183090d0619cc17d808b000a0164a00819928de02f43a588430fd21a242608eab093e144a7c1c30909823aac4a186830d1219cc17d808b000a016422784e1090e2f3ca1281991e6f02f4a2c874a9d57001406e80d501c23c9c761931f1e1d250e00285050332140c27f84dd019219cc17d808b09820c2402c80bd0e961d3c42188350e6a1d846ec89431e1e517c97581ad1dea03f40838e378abe51ac76e4dd9800a016478592eb035a3bc40838ed9186300d450dc15f00dd250e0028059016a3c347cc92eb035a3bcc07e81070abe51ac76d4693a5d606b477980fd0cdb0dfc336467389820c24002870112861a4c67a8f5f1e0619cc048930d035a041c50d951d17d703b407b81de9437001478192eb1dd602440d681071da6057c01a81a900b213fc282850306163d8c3bf84bb090e157c038896988b220ae98a8734898313e4260469392860c240028693179e1a1c3418067089e184c19c93e31ebe3c0c7a0808d09be024417f849f2a0a06647a7469392860c2400280c909fe141428186930efe0c2c0cc82ff1055250e06a80e127f120ae04684dd0612001402c80bd0e9e20d43ec80b51e1e517c30d92eb26b63bd23bfc0051e16067c7ad4693800a3c040cf8f40861700147868f5d033f4d640d6419983da07c477c92eb1e2502d6046848700b2002c05e86130e9619fc421868928ad002e02c808d267252f2002c00501c2037c06e81990016067c05a94dd1d563dca05ac19f0782066400280df01aa038400580b501a60c2c4b6951d09ea1af435a86fd0dfe0a24147860b0c521bd46a18d450c6e352a185c19f0552066400280df01aa038400580b501ba0f046a3877f089e4a5418594170c9a504c9298f24861700140698199033e0f044b6896901ba038400580df01aa02d4154830b01a20cb41958d491a2a1a4c41587d10f9e0fc23bfc199033e0f040058d4d1a8e1af435a86331a8a19bc2d4cf530c363e4a185cd4d1a8e1af435a84f525f218cc6a2866f0493186c7a9419f8332001406f80e1001603740cf94bb29ba3dd47aa808f1ee60c2c3858f430492186471e4249800a) (ReplayFast.packedGroup 6 0x4c5635a86bf28514c0e114808b00b2184ca8a936309d21e3477c8edf100e0dfc0af934a9db31bf437f868301a24bdc3544d0d9de2343476c52f78e024bda7c1ced31a1a3baa5a4d4f3000a3c147868f0b1e02037c5a485c50ad63b8c78881ed29f52d2600294d71e0608a40d4808d1e0a037c02c81991e264d34a8a8b490cfa1a2497382ad0b1a353203ac0b500161c0403a8091261a06b400e81071f0626e418780d125ef03e407781de9f0702d4227807525d62fac0058339012206b408394f32a620c340708f479e963aae7798edb1a1b0dfc0af930297d7001435a86bf0fbe066219cc0dd01be4d5ca5d40e18826139c04694f3012206b408380fd25d6016405e874b0e9a1d3c4218845106a1cd439087610f12038419c83e39dd23b449e4946a867302440d6810701fa4bac02c8229001e00d4764837f25d9038604881ad020e4bac7698eeb01c23d0203ac0b5001600147828f0d05ea023403a89b9061e1a1c30994c503ca06649298efc80eb104c273800b000a3c1417a80df1e0254c41868f0304520ce478885c10b8e17142aa800500b2122c22c87d52a56210c787873524a601d40b78efc86730014780808d05ea0664a5c8f12816b002c00280590192033c26e84f90a0a140c7558199016a4bac0d68029020e0afc2e483391f163bc476c808d006a057c99443398016033c06480b5035a00a415f85c9020e4bac0028505033213e419c861307c5172617d82f51ea90f8e2e48f5f1f2a3dbc04594c486731bf437f943886533aac02c8ed31dd63d7c01a946c82873aac7a68ef51dba03860af93ae816b0014282819909f23aac28184dd019e3c147868f0f1e160bd405a400b86721bfc1f1800b19ea0c1c5f593810efe142404a84c529be5472005c3e3000a002c0708095252a1314785802b035903860058339286a0f8c00281a900b21b0435a80e101224bac98681ad17d60e540d780fd020e0c1419485c50aaa2f9c686864d1e963bcc76d837f006a057c0a1875d10861d5c08e4d0da5d63d7477581ed150d2f9e02c8efb1eca3d4c0f6837f25ee4d62194c305012206b408380fd25d600140d48059033220ec54393e3269e3d2c7798edb04521c2c1bf815f194e04fc156876317ce2094194878b1a1a199413b4a87812206b408380fd25d600140d48059011a13ac3268f411da63bac0af837f027e1d8c4128751017a037406a8f1b263e3ada41dc005033202440d6810701fa4bac02c8f651f4e4d6404592db0ec620943a88f47017903860028f0b0efe019c049830505760ccc068400b867250d41f1800500b2002c2e2855501c212dc04a84c5005a00ac20692cd1e2a3c049d284ef08be1f74403878d150e001402c93631e0503861f1800b0b8a15542278339286a1ad435f80e125d615ca070c44f26ee001402c8f151e023c343bf861d0826331422f8eff0fba0894403878d04e1002e35a83390d7a113c319943507c6001402c8199001612dc04a84c50056103420c92cd1e123c5478993a5090213bc385845b14fa1f6441a874f017a035475584c91d5d002e35a83390d7a113c319943507c600140d486c10d7e4ddc00580e125d62fac1ca8577060a1c7c0458f810c9a4eb47cc8ef30e1620ea7c0c091035a03f4975800503323beca4c8f5306fe4f2c7a3c0dd01aa4cea070c6b50d7a113c31980051e1e3c547808f130efe03ec385861d01260c1453d80d080170ce42279377000a0664a1a83e30352016436086b501c2002c04892eb035a2fac1ca80fd020e0c1438f8f83011602f43a788350fb21d847a393590abe4cda005c0e1089e4ddc0028f151e023c3430e800a97d71c045f5477f800a519a1f1c0050352033c1f1877f19ea4c54a078f810c9a4e5c7c584f51f294c5606780cd067233d49c092eb019206b401493150d7a1ad42278628a70300140d48f0f1e2a536c9fe477f800a0f8c9b28199019e032419c81a9286a1dfca07938125d606b401480fd020e0afc7c0864d272a4e5e94a94db1f194e561858eab09ea3e2a9c0cf0f09ea3c2a9b2c0cf019200140d484f7268e13f47878f95035a193401482bf1ebd1dfe35a83390d7a113c31983e3019e001435f877f29b63e847878f4d1f3e1874975870b1dea15dc41dc55f1c391dfe0028199067250d406780c903521b0435a877f25d606b41ca802901fa041c15f830b01ba035438f933b0c9a3c9498f8ec08e3f1ad435e844f0c663d8c6ec871e8eff137406780c9000a06a478a8f011e1a4ff40468db9057e3abc11180d52a050f8e06780cd01920ce400286bd0d6a0f8c3bf819926ca33d4a05883b25d606b40148107262a4e0494a8628a703184c67a940b000a0664070850909ba06a402c850708ce4e0404580bd0e961d4c42188070e6a209c9ca864d269e1c2c3458676a72b038402c8efb1dc200d40af849f00e14e0637e86ff0a121a7c7b28f630e161a2c24f8dfaa6cb00141f1877f03320ce4a1a93648eff033c06680c9000a06a4a25950509fa1dfc3268f8aa6cb038426e80cf0192016441d92eb035a00a407e8107057e0c2c25b929527c63d247788ed901160dfc0af933c8617137400281a900b20c2c04580bd0e9e20d43b093590c9a3d2c779858f1db54d6602c8efb1dc2163c7a9430b89ba033c064805900d20c2c7a08eeb011a0dfc05e934127b520ee07084dd019e)) (q (ReplayFast.packedGroup 6 0x6bc00281a91ee63bb49b98ed51eaa3dd47b7870b289e00d40af808b090e0ab460d8c03015e3ae205ac00500b23c1477193351e2a037c27780bd0e961d3c3a98843106a201c3f487d9104e02d4a94840d08323c2424084590aaa157c2e28f12816f001402c92eb1e0a4cd478a80df09de02f43a5874f0ea6210c41a88070e6a1fa43ec8827016a54a4015840d08323c2401c8481262502d60028f1509de3c1406f86fd0dfe13cc27e8f0f0d4a3c4c33a93888147019427f830f295626e203ac071252a001402c8075016602e40cc84fd0b8a54a45f58555081a10649758f091e16260401c896900e501d600594f300e24a5404a84b7000a01d49a88f0b1e92037c97581ad020e343203ac00b00e253cc03a9295012a1b0435a86bf016a4bac0d683950056131405184f309fa3bd47a68fa11f3e15dc1bf870b0abe336205ad4f300ea12dc00280591e2a3c1478093a509de037ca2080b52a52106478484811e9e1cac0038270816b001478a84ef096e4e9478092950d6a1af431984f309fa02d47878673143901d694a800500b213fca539529005610649668f091e0a3c2c7808f030072120406f80730e6a210c3c2950a80e300140d48075016e33d43bf92eb1f1201d405b8cf50efe02440d6810700160ce4975800503520384a05807100b201a438086fd02864b647798edb1eba00d40af808b261602f426e926525b619c47ca8f9924a6101c9c783ef031e2c220a1c075016e33d43bf8091035a041c005833925d600140d480e12816016403487010dfa02341858143017a13a427584b909be3b847d38fa102be494c2038f2d031e0fbc57e4143800a06a467a830b00b21d2c4218735028619346188ed282871d2c421873500b230c477040b780e201d400580050dfe50d405b92eb028607b40f281991dca494c98f84d68287002c03a8071286a02dc04881ad020e0ce49758f4700ea50d40058071016e00140d481430552067417e84e909d612e426f8ebf1f4106761df808d012206b408380fd06724bac02c80bd0e961d3c42188350e6a1d849ac819d065250347748a1b1da10ca60468059017a1d3c41a87890e96210c3cf8741058200140d483210cca4bbc13a8003044a0dfc0508ee705b63ab20cec0591dda3b542c78f42828702440d6810701fa4bac5438be6816f001478a877f1e0a3c347858f01011a13ac05b81ed03324d5477140b781be024c00281a900b202f43a5874f0ea2210c41a88250e6a1e2440180b71dc60dfc28f826f0cca088c71f40b781be00149aa8f130e1602dc0828ecb275e05b478840b780ce024c0028059016e50640378eff006200e4118802f082e3c2205bc00526aa3c4c033805902b605440a9837b0aaa09bc2db8f110006161c039407180ea002c00281a9016e33d43bf92eb067203847c4877f012206b408392eb2816113c9bb8059028606747ae8ef31db6022c01a815f017a1d2c4218735277e01c20ced2eb089e1ad435f87df2816016404680bd0e96210c3bb8735000a06a4975830b012206b4083930d035e13dc9b28329033a19349ff933b07de080a0a1c77f012206b408380fd25d6113c9bb8005035201640a1808d017a1d3c41a876106160f8c326949928d63b821f1c0591da64ce47b1430b9c063bea0a1c0591eba3bcc76d8f990116057c2af953681c33db47aa864d1ee902de227807500160014a1a80b725d603840cc8beb01464d92070c00b00ea50d405b8091035a041c07e80290d6a4bac19c844f0d7e050c3ef8075286a002c05b809125d60ce40d6802901fa041c0a1844f26ee016439e80bd0e9e20d43b083e300ea002ca1a80b725d61cf404881ad01fa1b0435a83950672113c9bb80e106160efc160871e8e7b1afc35a844f0aee1af4319808d1f363bcc7cc93ad0abe27fa38fc44f0d6a1af431980591f024ba4973861d26fa0f4c28f430b9eda4b8c7769373011a4f2a070c0b701224bac19c81ad005203f40838143089e4ddc02c80e10e3e20ec045943a8287033c15f830a816f113c35a86bd0c664ddc00286fd0dfe3c547828f0d1e02187405b81e503323bf492986a51e1e542434783e51cf902de30e808d000a3c1406f944c816b024c0028059019e0afc11192ef04e20664395848726c901d60058005016a01d405b806513720c3ca088f0b01224c340d680d1020e4bda05bc075016a002c0028b4901224bac98681ad035e00740838ed9061a050c05b81ed03e207940cc8eed1d923bac7728035263e494c77b8ead2a2e2a24162849d1835050e00580b500ea2d2404892eb261a0ce40d6801d020e3b6418680fd29e6016475585c50aaa1cf47a08ee91da23d2c045815f02821d743b18843104a1cd43a8814301791cf605a8eab0b82002c03a8b4901224bac19c81ad003a041c01594f30dfa1bfc39e867d1a1a11c429786a88e7b02d475585c50aaa002c03a8b4901224bac9868339035a00740838ed9061a03f4a7980590c263e0c9b1808b04521e34a8a88070e7a1d940a18ef326070dfc0a341438d821ad41ca800b000a06a438086fd09be12e40a1935324a6101a755c00b016a01d45a4809125d64c3419c81ad003a041c76c830d29e601647558f41281a3ba47688f510116057c9f593289d57002c05a807516920244975930d067206b400e81071db20c3401594f31f06343498a93031d55) (q (ReplayFast.packedGroup 6 0x89413744c39ec651d422bc70b19c9067635e86b51eb618cc6ec859119b902d636086b500ea0e540028309098202d47868e8f00c203cc0ce850308ad06767808ee306fe1ad435f800b1e1615dc789855f0b1a333205ac4c1061201d437f80b50986019c281953509820c2437f848101e60672261c6c10d6a0e5499293350d7e1ad40058577179e13041e084c30a1e520428f8f4b1f163e641bf855f192d143e9a98c991a66143c1fc821515d204f4777451f8d7e1ad42bb94810b263d447c8837f192e156c7d144c38d7e1ad42bb84dd26d21bf42f2850f2902130c0818f4b1f163e64206866c8a1f32647378f5106fe3be2261c4dd0b2652047a88f2b28be040c1bf80e5193602f43a6874f108a20d43b68761034207e409f44818d821ad41ca80051d2a3a3492d933e816b130418486c10d6a0e5400286ff1d2e3d747a08eeb00c203cc1bf80b50a060676a9980d0816b3bac35a86bf00163d6c2bb8f630abe164c6664075a66a1bf40ce807528ce0d4426180f309024d5405a817f0b72088487593930bbd02d699a819d00ea519c261848106a24d542279467016a1434a16934e8a1b0f04a2940b587824d5422780f300c63cb4a3f896d01a2141c253937b016a2ddc0d98ec68a0f3e9c37e850689030d44079806302761b0435a86bf0a1a05fc24085550b72088487585c7035e4dec2b684790b3e494c14d838d02a203f41e0937726d2147c0d0876f0eda20d442287d90fd63074287868b1f2516e60bf80f300c61b0435a83f9071a054401185b786560342286c3510d6a1af431980f300c60f042868f4b1f163e6c30e950912fa163e19680d08a1b0f0435a86bd0c661bf412485c10bce14343268d650c324e82286c6b50d7a18cc7a98f931f4a122430d85231a5509261e082490c9a35c438594e884931ad435e86331f263e9c2c982488a0f17942838fa08987031403a819d0dfa0d4428684810986140427a84650bbe49ba261c351090205fc06284c30b7608841fc833d1ef21ad435e863307823dfc326950e8a1b067403a84dd264a4cd4286935509ee4da42c78f4b1f1610344bc8f9a8b1f01d499a819d0a1a4d5427b859f264a4da426e80c502760f0428f85911a8e193479680e5017a1d34422876d0f224b7c0d2451f8566545a286c4c3089e13d42868f991f360f0438594c68a1b1bf42f2850d0b22504a286c59325f2141e1e094171a82174479644c38a0e14241f18f991f360f0438594ca87c70f8c7d383c10c9a53a21f1c6b50d7a18cc2c992f904930f04a0b82491a890d4600286bd0d6a3a547508ea9078219346a3925b26aa18cca728e9e80eb06740318005061201d407b8351179e1a1c06893550026130c1f18e8e898703dc031817f090211a404143e3800a496c261435180ea001435a86bf0a0a140c1a8850d1d1d0d46281850500ea001435a86bf07c60d442868ea687c7001435a86bf0a1a3a821a8c50326d2141426e8075033a4c9499a86b50d7e0f8c422874d0fae02f41a8850d8ada1202262c62f0cfd12060bf80630d821ad40ab829b07190d462c9850326d2141426e84c1000a1bf47518e9f0782104c6a683510bbe35021a8c5a706a10f8e26e833880eb13041848063264a00141f18e8f1e1e3bf407980e500ea115e4a180d087c71304184819d264a4cd41f18bcf0d0e4d5430984571ea23e647958f9f00ba08a426f80e525dd115e26086fd26aa17941848063000a115c92d859301e60f047ca8f25296e034222bc4c10dfa4d542f283c109820c24031800512da350406880f31d4a173475143e38982067499285050a0601d420683e31e560394a2f440d9f2a039479243e387821bf42f286b50d7e164c2b68e6e86a3143422c43398fc21e443b685931f390ca60028e9101ca3a8a051cf5d1eca13ac7a0805d0e9e1d4441a88250fb2200c19480a31ec50ca60028e9702fe3d747b284eb1e061c2c2c985b50b722cbc2be8f60833b001474b829b1ead02e67b286bd0d6a3d6c3198dd9285d02d6079937b064e4dfa051d3550b8a3d6c2aa84131bb2117a03ac50326d2141426e84c1266a001405e8075014602d405c81439d1e0a6c78340b98a0a0dec002935324b60a6c7bc80b78b263df205ac4dd0a064da405e874f106a1e240648309016a303c78040b589ba140c9b480bd0e9e20d43c485050d821ad405a838d25da3d2c7a8859326a502ce05982ae816b13742819369017a1d3c41a87890e9a21143b68505000a0f04059829b04de3a52059c0090452069c7a585931ea1028e184833d06a219fa03ac751104a200c26e8f5d1e063d6c7af8f631e36164c2e884570b6501c628289b8801714145e740058016001402c8071252a01d40328cf50b92028c05a80b3017207940cc84fd0b8a1704a948beb0aaa103420c92eb1e0a3c2c78a8efd1302176422c8f0f0faa498419440b5a52a025425b800500b21ad437e86ff0d7e02d496c93511e164f8c06f92eb035a022c01584c509ba13cc27e80bd1f1a1a949a785770e961a3c9c4870b1086387c3f485a10a2902d694a809500b21ad435f80b7016a4c340d68339005603f408384c509ba13cc27e8577028606741f180bd0116021c7758f631d6e4c7c4fa43e380b21d2c3a78843106a1fa43b083291dea38dc7cf4329890e544a0cec0591eca3bec7708fa1011600d40af88e08287) (ReplayFast.packedGroup 6 0x1f647b58a87a8a20abc22c82c108f24dec9bf4a1b89f217042e385c50dfa1c0420394f3000a3a5c7aa8f1b1ec20fbc071866d1436347425c94d9099e148c7ad8f5908fa3442336c04300c2023c36086bd0d6a1afc3c59353072a053c0a6935524a210a414c866c943707a404486c10d6a066c103877d104a1d4405e84b929ee30dc9aa83949077155402e81e901121c0437f82e903b626041e0822910761f8450d8eb1058a03645f882af09724c4250dc9f507821f8438081db0dfe0fbc0718be91a3a2dc416293b309724f940238f8709b23ab40bd925093eb001474894af1d1120ee1e080051d323c7475c81b316a20b1c41d8f32930307a40448f551d6e3c6c0d980d907de25e61038b9117121df425c8adc91c31d4405e477f80ba1bf4380800b080e53cc0f480890b5e19d43bf83c111c21fac2c98f2b07de038c68e84b9017a1d34422876d0f2202cc1618f3d05323df23f5c0430dfa1c0420386c10d7a1ad437f878b26a634541ca83ef0306494414c860f1e421fac78b48e180861b0435e86b50dfe3dcc2c9878b26a60e540c1925105323da43078f330fd718146a1477f8086025c07a80610dfa1c04203850929e607a404486c10d6a3d5478d8f632926038c79784e90f1602f41bd83950e9e060c41a80830f12129c9f846758e021bfc17481db0cea0f043bf87e10b263caca578ec48fc334545f683ef058a3ac23bfcf1d1d723dcc0d9859316ed19d67aa8eb71e363d8c0d983ef0b262e222d7c0051d2e3a64748925b078216ba339c00b0e021bfc33a877f0ce61e5c28285c1016a250c17282991e891e5e7a083c10fd63d42339c77f1e820f040058f430e021bf42038f1907de34542c986731ea11dfe005867529e607a404487010dfe01743bf85130a0a170405a87e1078208a44a182c105ca238415782990f2e201c3a98f7b12d3137c9e24943808603c403086bd0d6a1bf437f937f041a134c04184a50d522486317867c91c31c0437f82e510770a647b347e18a0a17142aa94f303d202247aa8f5f1ec2039c26f80bd29b21d3c7ad88350826120c741451380ba53cc0f480b50a260f0411487eb1f3e137c3f047eb816a010c07880610d6a1bf437f86bf0b261e2c0c5808309a612942b685df1cdd1f8607880891ee6039c05e874d108a1db43c882af0fbf0b049bf92dd035e3b7c080c1010341144e02180f100c253cc0f480891eaa3d8c7af80e709d2164c05e878b0e96062c42180830fd211e434885128fab1c0437f82e91d723b142c98bed27660a643c5c7010d821ad437e838d08064d4a3bfc00b0cea53cc38086fd080e02d4339872781d201740f480890e3e0f04114875d0e9a21143b68791055e0b049bf8727035e06940d0810329011d7639e8f6f1e4e3e7c07193168e7b137c05e80e701ca3c72393c0e900c21c0435a86ff0d7e4dfc0ec937b09a604140bd84a526451c7e37e85e51eaa3c6c7b18f5f0d270fbc2c985d11b2d19d6a7981e90112001474a8ea31d2e3a6402e80e709be0f0411480bd0e9a21143b68791055e0b0416282c31d123a4c047804d0cea4b740758e8b016204040d781a08ceb0f0437e81430ce714149db466d848200ba2dcc03d01ae4e12287c64d2525141e02e92c888af001474a8e8d1d52496c753837f08ad092600287011d52496c7538e91282e3a5c6dc81db28c23a220cec593282e141a0a1c6fd0bca001492d8ea71d463a442e88d408173186464f8cdd03362daa05bc0b726a501d605c8f628017002c00281428017002c0498305057e007c6dc8075016a03ec27a80d080eb002c0498305057e007c6dc86ff0a1e1b0435a8075072a092435e8633033a3d2c7798f9b275a1a4c7cc419d8016024c18282bb04921ad403a86c1072a16e404c819c8b731ad435e86330b723d4c7a48f510b26185c66e45b98d7e1ad42bb859119ba333430c94991f2501d60058093060a0afc00f8db90dfe01d4287c4d7098703ec27b80d080eb09240058093060a0afc03a86b50d7a18cc0028e951d523a7c92d8f851d4d09260058db90dfe130426b419d86624d4a05ac6ff09ad01d6014801f0d821ad435f829b071a15b40ac40319b620282005c031001607a4a33400b83d207b40cc8ee326aa002a018d33500ea02d4a33819d04921b0435a8395264a0f040188f4b1de63e6c02e822902060dfc6538ca10e1619bc7cc82770a0217143c68555100e1d940a340318782113c36086b5072a4c9426180f3006216446a3830b0c9a0dfc7a940998b2652041bf8f5080630f0449089271932328425c85930616193425d81031ea63e9ca2582290b8a15547c381470ec61d8441288350e4e1e543b7800f055e06840188099058206bc0588ec684931ad405a86bd0c660674a3386c100ea0e541e082491e963bcc7cd93ad06fe327a124c19d016a519c36086b500ea0e549929335049216a427b850e8b531ad435f87de8a3f2d8c1ec8b708a1f0f0428f850f0d6a1af431985a91ea619341588f4507f234722d4c37f1de23bec18594e48a3f0f042c88d47193219347a9936904520dfc7788ee51dea3bec185861d01ca509a287c6b50d7a18cc6508c9f0c9a16a2261c0051d2a3a34a918ea8833b02d4a3386c10d6a01d41ca9325000a3a5c7ae8f411dd63d9402e810306fe067422784c30a0217142aa81470ec620943c582971e62)))) (q (q (ReplayFast.packedGroup 6 0x5147b982b5098a17042e285550bce0b6c33993551dda4b8c0819307028d19ce35a86bf1ed615cc30e936126d616d216dc0930446089415e82db1e6516d602e8270898b017478e8093019e13dc28082bf1ede3dac11180e50e490ad602e81e901123ae406b80bd0e9e20d43ec82b3019e17142aa8f871dda4d549af42b381261c0437f931905750516a7981e901121b0435a85930e161e2c9a98da3072a060c597820103fe16d405e878f100502ce37e87010016101c00094f303d2022435e86b50dfe0c440a280b3055e0184262808f01d2034427b85010d4a4da4319867307820acc4b4874d108a1db43c882b5001216440d342b5856a193479683ef0d22347a339cf651e363d7c1f785ad8d1e371a262c00b00021bf43808407028a076c26283c10dfe0ba42c887e085670acc7c644c5a9e63d0478d8eb700ba0fbc0d989810b2e2e22157c0051d523a5c748864d0782547a059c00b00021bf43808407028a02cc2d78675078213143bf82ae898b19d42d794f30e4e06747a8414581c233f4a23400180161c0437f800101260c3415d82bf003e08c4176814501d6034428184f90d7a1ad437e86ff0d5213120a2c001061a024c15d82c1001653cc0f480890b5a3d2c7b68f2500ba0fbc071814525d116b600580010dfe1c04049830d05760afc11882ed0446007c16094f303d2022400281450b5a141406880e90ce63a622d6c6fd0e02101ca7981e9011216b433980e901a213e428185e526d21d747a68f190d263d423aec08903d253cc3ae874f106a1e2437e86ff289209c2339c0051d2a3a449dc805d07de4ba22d6c0050dfa3a6478e8f7301d2164c06884f90bca3dbc2e884e39b2e35041eb8e2a8673002c19c87d50cda02d219cc7010dfe0ba436086b5072a001474b8f551e823d8c775859306fe1e2c5ef829927650c5e38086ff05d2001474b89f51d310abe7a885930fd502ce37e87010016101c7a0877f0e3d000600594f303d2022400287010dfe00047508f4b1eba017411483c1062e0abc05985050b82494c4a182e505323de2059c0051d42010c1e08f4b00ba3db4a7981e901123e6405988450e9a1f0c0808f9506720ac4240c18b1ef10ac627c80f100c2020c15882208673001475080f100c207a438086b50dfa1afc1f68403283e062c1bd837f01061dc4779410181ce138c05e40b3800a3a8407880890eda1e4405982c126fe4b740d781011db50abe7ae8f6d0e021bfc1748ec1058a03645f682af17ea1e44422874d017a16b47cc925309ad0c5e7ae83c11e9601740028ea100c23db4a7981e90e021bf42038f2507de038c0c080e9008607ec28285c10b8e179c1588d110106056c104877b0efa20d441287890f4a4d8c31e940685631af435a84a70a5e24820fdcd151a461bf47cc85a30bc6345a0c0cf5d1eda1c0437f94b08003002c35e86b50ce613e40fd925301f2000433687d50302018402180990f16062c1584099808619b41e080f924a653cc0f480890e021bfc2c98f5100ba0ce4422874d0f0e1f0c24080bd0f2a026418b8f7d16a24bb204cc06101f2494c0f4941f013205fc9da479580c203e492994f303d21c0435a86fd0d7e0fb4201941f03160dec97e80988ee34bec0ab4481a4a61afc2738f91094e133c9408550867302243b687910fbe02ca0c0d253001653cc0f48089000a3a54240925b1d4e0174114878b09d20ce40c088450f0e1f0c3b893a726a51dc603183c103d2022400286bd0dfe0fb4a0f837b02a200a400a80fd034e1dc44128795055e0b041618e93099e0eac30482688fab0f0400594f303d2022438086ff05d220ec3ea82c501b22fb44668bf10b2612e47a880bd04524a2241dc00524b64e1c744466d878203e492980050e021bfc35f8e991ee601842c9878b03160a641728f3317da0b1c75c8043256e020a000c0f924a613e4a7981e9000a1af435a8e971eaa3d047b1806100ba13a42c9878b0316000402182b18106129c31785250cf900060028e97031601849298f6301f2022475b80d9017a1d2c3a687511086211441287410eda200c000821b0b8e16cc7b085550ab2155c7758f5b02a600ac927400181b202240d781a3053200049d9809c83f719cc27c800b29e607a404480050e021bf420381fb1d2a3d047a18f1900c203d41e083ef01c6255c68e8d150972164c05e8f510e96170442185c70a461ddc1038209036206cc0ad8ed11d6a012c04141fb8dfa1c0400584070ce613e4a7981e901121bfc02e877f0b8217142e38555107603bc50d83c1045207ec544866d15ba3ca41588a8716920c5c78f82af0f2620d43c4826f16a30f645fa829905c92d26267852316923c82158c6c10d6a139c25c82b11e452a1e11483c100ba07a404480bd1f0e1d343a78ee5108a20d49aa876d0f221f645438f2295bb017427c83ef01c6347425c8529293e19f2544c0051d223a949dc83ef1a3a345425c8f87099e148c7468e9d1a224d5423e8e9e83f7002c339805d0efe53cc37e8701080e13e42e285c10b8e20ec50d83c101de15540028e991e3a3dc403080430cda2b745448b5103fe07ec7b392c91dda060c5b5c52301052d4626785231ed22d2624a8d1095bb1b0435a84e709723dac158cd1d26aa0e541584a89800a3a6411483c100ba07a404480bd1f0e1d343a78eed108a20d49aa876d0f22) (q (ReplayFast.packedGroup 6 0x17427280e70d1e02f43a588430f3e1fa40c1848101e2018410c822126f2171c1034183a7c23db204cc00b013216443c5409980160004059807524a6026417e818309d61bf437f86a529e607a4044800507c60ce474a93a31e9a0184078818b0d1e086411093790b8e020c23c85170fe21f1c3aa8969130e0f5c549433980160004059807524a61bf437f86a501320bf40c183e30d7a1ad4315868d0c320ce21f1c6bd0d6a18ac3468dc686a30f0428742fda9e607a40448f751ea63e8402e84df01ce02f43a588430fd23dfc07380051d520ad607880610316086411093790b8e1a44103c08308f2145a04cc6fd0dfe494c35294f303d2022438086bd0d6a0fb4201809909d6060c103862b0d1a1af414c86ff0c160edc1cf82b51d0e39cc31b8e7c856b0ad41f094cd2a110ad667f866f2761081e0028e9526663a8c02e80bd0d1e4b920c1c6fd0dfe494c35281f30d7a1ad4a6e862b0d1616449b640a3800a3a5c75183c10c9a260a04cc3ed24a600147548f751ea63e84078829909be039c79f80a303063b1c16082c326fe3d9410884c50b8101d6000800b00ea3e6c7cc870b1f363db47a586bd0d6a1bf437f820680eb01d4059800100160bf404c82b51ea21af435a86fd0dfe1a84315868d0c32371c19cd50907ae39f215ac6bd0d6a1bf437f82b48623001474b925b282e3a9a17ed4f303d2022400286c10d6a3aa47a98fa700c203c402e92db0b261e2c9a9818b05320dec1ca8f3f21d6089411081af04de171c3c688070ee620140d185b301fa15540a940758002002c35e86b50dfa1bfc03a8f4b1eda3e6c7cc870b040f1a84315868d0c3239f203ac6fd00161c0420180b300021af435a86ff00ea081c17e8f51056b1a8431582b485fb081c04c86bd0d6a1bf437f839f0d4218ac3468619196a542216dc2c901b24ba215ac5930e164db472186651c79081e04c83ed29e607a404480050d7a1ad437e86ff1d523d4c7d3818b0532017496d859301463b1c021839f0d4218ac30582b506fe081c77d42b599ba338431a8cda840f001475480f100c2020c04986b50d7e05440ab8029057a0b0497092fb1f41028e79f80d90592060a04ccf751ee6164c3858f751e861af435a861926cd01d637e800b0e02100c0598001000a081c15a80751d2a3d047a887970faa0264a0b4075801600040598207056a13ac18886c10d6a028c04780eb05b60e5422b80610a26034428484f507c601d216dc0b309d6028c075808f0002002c188806301a201d41a883c10c9a144c04c8d4680eb001474b807509ea144a051c05d001602cc103800129e607a4044800506721f5475b8e9700ea036428984f5014602f215ac0050e021bfc7548f651cf23e9c14c859305ca3cfc159c2c317d9081e0028e991e863d54336851283073d4c02e92e8828b038467e92928173345468e85930c9a3e9a059c6fd0e02002c203800129e607a4044800501663a847a58f6d1f363c9402e83ef01c602e40a28f990306081c2e085e70ce61df441287510f4a02f43349406840f137439341839eda3c9407180890e023b040ed82b30366033c5cb8b910b8219c42e387b6828b3c947cd81e901124b6c38580bd1b46348c3a5819b10861ddc10385cf1f2d02e67b68f2507de001475080611f361bf438084070dfe0c447ae81810782023c0748d1d1a4607ec068866709ee1a9468f40b38dfa1c040058407000253cc0f48089000a1b0435e86b501660ad40a282db0b5a3c647488f2d00c2010c07486931e3e1c942e085c50aaa0bf42f3831d03064d5425383951dca020c1bf818903b218ac05c41838dfa001474880e90086179c0308f2d1e321af435a86ff0d7e18cc79185730c3a060c0419251053214bc3048f211e2e1814733472580ba4e3c04980cf09ee0aec79382c101ce539a349c6c10d6a1a4c9aa83950b224d4a349cf2d1e321af435a86331e4618742c88d9a85fb01749c781e901120bf22d6d4f303d2022400286fd07de038c3498f531d2a4f3c2d685c10bce19cc3be88250ea202f402d936926aa3ba22d6cf530d7a1ad437e86ff09ee14043528f4d0c6616b2349c0e307de07a404486fd00ba1a4c27580bd0e96210c3bb87250e4e170433985e68e4f017404980cf05760b04974472583d20224071805d09d602f43a788350fb20fbc00287250b8a15547c38e8d26aa4d7474f47258126001406784f705760b043d3469380ba038c1f781e90112001437e8ea9098a17042e285550bce19cc3bd877d106a20943b08751017a139ca768103260519ce2e380e900860184104815b16d5131602e8093019e4d1c15d82c125c10b6e2cf94f303d2022438081db0566033c2e085c50b8e155416d8f191e5a4e3c758805d01b20bf605e8f870e9e3b9441a93550fb24d7479142db83d202241f780e305b63ad40d988a512f10b6e0f4808900ba25e40d98ec709d63e1c05e8ead0e9e4e7441a84130c3a1f6422f41458dfa1c04005840700020b6c26283ef05fa3d4c9e78f510b2626840a244c58dfa1bfc7968f2b0b26337a17ec6fd0e02101c1f782fd0b2236746d186672686367a17ec0e300ba53cc0f480891f4e4b6c2c980bd0f163cbc3a7837b106a1e2414c826f044a3cfa16dc0051d523a4492d8ea707de1c2c6d142b58dfa1c0420394f303d202240028e991e863c7417e8f7500ba) (ReplayFast.packedGroup 6 0x1d9405e813f01fe3b340728edc81470dfc7a2407180b60174774400b832e06a49758091000a3a547508e911d1a017417f808d03ca0dfc0058ea909d6193474b83bf198a36e41608e931d12035c01e80308017023402e800506121304751832909be02f43a788350f12002c13b822304520afc74b400b8612001430986870a06186c74f4001800a00040058e8f05263c1a005c00b03e6000467a87010d821ad437e86ff016602d41e0807105260a3420182e51ef2028c92986a9016e02e4070838f0201038637e86ff24a61aa435a86bd26aa18a47bf8f7b29de542205cc0e11eea53743458d6c816f0c3c9fd40a387823d9c7be859317da0b0c79a4071816a0f04059800b000233d400280a300e202dc1458e9a816f001474c87010dfe3a4c17282b280e3001492d926d00e1028e0028e991d421bf437f8ea90622494c35280a2816b000467a80051d2e0a4c7ab40b380020a44002828f1d35002e37e87010016101c0008cf5000a1bfc0598ea11eda3c947ae818107de0f046918d1d03f602d47cd86670d42347a05accf50e021bfc18780990a0a26e43418143051a0b92059c6fd0e02002c203800119ea1b0435a86ff016602dc05a80f50172060c2538293051a0b940ce937f26f60e3c0a283511e5a081c79f419d99ea1bfc0ce84d906a20a0c92a41838002002c37e8701080e02cc05b80b5017233d42e486bf26ee060c267854a840f0b0c5f44183878207a467a93350d7a1ad4149828d0c520abc0c1819d8e021bfc1748f751e5a4ecc5f440b983d21bf4380840719ea172499a86ff1eaa3d9478d84eb01c60fbc350868d137a50f205ac0b70002002c37e8701080e02cc67a80650dfe02e4103828d05ca067405a80e90e021bfc9bf84d303b212940958082833b1c0437f82e5016a03a437f937f09a610f435a86fd0d7e4dec2b9941c83070924326952482030d447bf40b98e3e06741e08f731e560fbc05c40b78002002c37e8701080e02cc0f48cf50b924cd437f830f013202dc28484f90d061a1c344810103060f041418293051a4d4c17282af0562050c124c249056a3c7406c8eb0856b038c06b8eb8828714940a142b189ce12e4a9042af80be3dda0a1c0f50d6a1afc9bf937b0a52050a124c0bd0e96210c3a082491e3a3ccc75c81b3007a0b1c04e4249a7664b9a103c6ff0086012426c41839eaa3c6ca7b8f5b01c6017ca1e4101861e13e407a86fd0e02101c67a80650cea023c06840b780020c3c00586fd0e02101c05986ff13721414a1c8283052602da059ccf5000a3a5c74c8e910b5e0c5c1e082af07de0c3c282809913721a0c74f8525099e344423f8e9c8017000400280b3001600041488100828715cc2df410199ea0014754850d1d2d002e00083070016141434386130d061a2404c84c119ea4cd40f481011eba3e542068f8b05f6017c2708485017a1d2c3a78843106a1fa43ec851728361172080c1e900020c1c00585050d0e184c04c84c119ea4cd414880051d2e0ca47518e9f05f6137c02f8413090a4dc2005c001000a002c059c2911d41002e000800b05220922005c00119ea1304148800a8133140ca08400b800a3a5c1e0814280031bf437f800b00023c3478294f3011a02cc08092531e1e137c07380991e2a1a943478f071e2a3c0402e80051d1e1af435a82991dfe18ac11286191cfa4bbc1f2950881333c149298f0f01ce137c780805d011a53cc28285c10b8a171c2aa8f110132060c4b481ed1dc64d5478584130906498c22c830d2a5608a47814183a4a63c3c07384df000a3a3c3a588430fd20ad204cc5050b823c442e285550b8e3c149298f0f01ce137c0028e8f01e2017404687010dfa0fb4201821105323bfc112818303da3b8c9aa80991e15060e0028e8f25d20b6c160937f1d5d040605980011e020174786808d001653cc0cc8f1303063c5438581011e0e3c5478280051d1e1af437e86ff03160a6403a8eff0d42182c784868d0c0a39ca080cf151e1a02347828f0f01ce0404347874b10861fa493885cd1e21060e10383391e0e3c0478284f91e264d340cc80051d1e53cc35e86ff03160a6403a8eff0c163c24302818305fa0364757804305610bf6112805d25de4b9c30982c305fa1a1a0c1cf0509f21c0437f868903061a0c18e831b061a0b945fb43399e023c14789934d0332001474780f100ba0184a7987010d7a1ad437e86ff0d7e0fb4201818b053201d477f8f090c1e0b6c757804301063c4425386051e1615b4317861b0aae384a103cf13269a0664780805d29e63c140028e8f1e1e039c080874b10861fa410382b5856a3c1a17ec30d1e05081e0cc8f0500ba3c4c080874b10861e7c07383ed0d220c92059c0011e020174786808d001653cc78281a90e021bf42038efd03ca0fbc07180b3040e519c78a809309d602f43a588430f3e4ba4a0382c10cca541c15e42079e0206a436086b5040e139c25c8f3b1e15081e07181e5011a081c344869103063c3a103c0e303ca0174a1e40b38016000478094f31e0a3bf40718f0d011a079402e8f13269a02f43a588430fd21e7c05994070d12060c3468f148307017427c86830cfa0c34309944081673c4c77e80e31e1a3c3c2e8869124e1026620984832a56116203ac04924a10006044800b000a07a4a798001016601d492980991d423d2c7b68f9b1f2a))) (q (ReplayFast.packedGroup 6 0x3e410d441b883a106c364471d80de4c0418f46b38e1e1bea349c39302a519d63a2809e87271ba41c6438b87161aec1c9427584ea4dac22d4031810e00c2339c08d298919c602f872a8cdb078c995456f8ade15c2334c08b17f1172617a94068b5f13a49ad40b983c602e22d6c1e328d1167604394d480e70164039406f80b201ba0d0c089034109be02e826e8143021c05041a38112068a0d3c089034d116e02f845a813b021c04e445980be116222fc05f08bd117602f845c834b02240d2427380ba09ca13bc05d04ed09d602e8274828f016c0a3414180b6050209fc05b027d12f604684bc813f021c04f4517907a1fda289c83d1025143e423877486a320d41a8450d906a1e0a26ec8350eb5131642194448653210c19444c18fa21f3a25dc7d10f7d12e63e887b2894f203c40644a5901e1ffa240c80f0ff111de414882088eb20a440a43e590960f92239c84b103511c63e3881888df1f1c40444578f8e1fc2218c807104d0ce64228338881b21143e94409908a1e02200c8330d650ff641886b287cb20b435943e390021672007c72d001d0d46391800e86731c8400743298e3a003a18fc10300b64c8218ec36d00a2061c09c431b8dbe1bca18bc6e10ded0c46049929a856f024c15b428780ca0a1a15fc093057d0ae604982b88577024c15d42bd81260af2185c06708e1055e031815682b3018c0ac408380c2020a058c08f01610556031815482a7018c0a941ab812206aa17ec06708e50b6e0338474856b019c23742b3896e0002158c6df25550abe20f927c84e301946674249800a3a9a111c0051d49081e0028ea08407001474f41fb800a3a5a0fac0051d1d06b632e87088353018c0bc9308833f04140a8c06302a1067639b88450eb204720ccc8290f39062e1fe87090cba0eac13441838e324a1a0c0c3cb0cc20b920a2c1110a99050e38881018dc21bca070c719078e490205ec1e900ba0dfc60a40b5a4b20f1c10c40a580ce11da051c8070f8902662048705080101c63e387e6801714942694001814a3de404c8001261a070c98f808d032e1b0435a92eb014a0e3c0d486fd00161c04201814326a612e40388cf50b923bbc02d81ed01460a349d98f351dae3aec01f80d90061028e00580a51ecd01c600081970d821ad497580a5071e06a437e800b0e02100c9a984b90132050c04881ad01fa4c3498f808d0dfe1afc03880a329e6135c26c925300ea12a40cc86f70ae2056c1068eef027e1d8c4128751017a02d406c8eba816b3dcc7b885591976335a04cc00100160294059808d032e1b0435a92eb071e06a437e870108064d4c25c80b519ea0a342e480990b923d9c78f81ed00b6038c1f7932f25d1026604692eb1dca3bb40a283ef013102d600086c10d6a4bac052838f0dfa002c3808403016606049758197035253cc051807126a612e405a806101221c0436086bd0dfe4c340d6802901fa041c0ef837301d202bc1348609099e10fc041815b1dde07b409f934101c10296005800125d600140528ea11eda3bcc149829929e6016c7a58f3906fe0894137878d100e1d1c080931f261a3b040d7808701b20b2401e809c8203000400580a5000a3a841498f4b05323ce411294f325d63bcc02d837f04de1e14421879f0d821ad41ca8f6d032e06a438086fd080e3c9407183ef19260c7c15682c1077e3d72052c19703524bac38086c10d6a1bfc046810105260a641ca807103024c7c0c5930d05da06bc0e183bf06ee4c940c180a5276606741f68211011a07b40cf92e909ba13a425c85c11ea20dfc5ef419f8d7a1bfc30580e701b23ad47618eb306fe01d45f086051d79067635a86fd0de60ef2052d32500e202347a18ed51d723ccc7aa92e3007e0b1c112826f0f1a201c3a380a4830701c47748eed1dce3ab476493b3044a036401d809d0e8a1d0c41a88450f061e243d0824b04e218d419041818dfa1c0420392eb0d821ad41ca808d032e06a49a984b909764bac03894f3028a02440d680fd020e060478c8f171d9a0dfc112803f04de003c4a2878c830302440d68107261a06bc0f694f325d601c40c080e307de02f4974874b0582210c1df8777040605749ea82c31da506060388f431daa3ccc9718225260e02e20a2d2eb1dca3bb477381e501c60fbc97482c105860efc7754101800a3a640a182f50201050e046930d038606bc98f92eb000a3a6474693d71d123a2c17a805b03da00ec0a1809d0e8621143a68969017a3a8c27492531d4d050e00282c1058a0efc74b409999ea017c4db8ef101320c2a080d2eb000a3a649dc8e8d1d2207b41f793e71d1603fc0ae800525d63a3402d808d261a06bc101877b0efa20d441287610ea2050405e855509ba13a42e28ea681c3023439e80bd1ede038c79340b981fe057409f400b800a002c14782911d35002e000800b261a070c35f854c8147028c77740b3800a3a6a005c0010122002c182819e80170004005829b052e03cc05993e70e021afc98681df099e154205bc6bf00ea152a05ac04501221c043fd40b38e021bf4202800125d61b0435a8395264a3de435e86c104824d4c03092eb00e2065c0d480910dfe023425c84bb1eae3bbc0f680a309ae134ca0180431e8a08a4976878d100e1d4c39487ef0166056c0418479086200bc07e800f016a3b3401f8f16816b07d47bd40b38ea6) (q (ReplayFast.packedGroup 6 0x24c82b81b120f92b7604a8000937326e445d4a938422076a544d10106fe4662543c11503b929de85e9053036642fa538d0c3078242f21a7c991069e29c4461819b145529c61e4897b04222956525859714550d3e047809114aa230c1e4834f14ee23a4538808f0126024453e8a85055a41bc164914494fb023c049809120da44e4162913a869f0eac48c894f069e090c25f87a927860f0c4bc88e9055a2a1253bc3c9011e024c04882e314e30fe40ed4a5594aa29c40d7808f0046004c0498091076a0eac44981391232046482a90cd058e433a538c1af011e008c009809301220ed414a83ab112604e448c811920aa434416290ce94ab23a4047809314aa23a41e3808f01260a5433082e894d7230c2cc8a2a94ab0cc417149798cc20f1c047809312f128f632d82e8943b0ab41e1865108ee1ef250dc9bd113d27fe0478093012241bc89881b9219d26864d083d313651e2e273878a9373066c510497986620ba24b4c979130e25a44dc896912f216644de49f5889209a24f0c53709ad26f61f088c69373166444f49b787c229424d9c3e1139d268649683d712a9261e49a83e1146125a6011896902a1260e1e4820b03b52606049809122b20f048eb497b811e02440ed4979804605444a188a312d34a8c0ac4517878e145a4abc4430eb9251685081b32309250e2cc896c927f1b84490c7130ded242e0da908091bb0f644cb423f847a08fc36448cd811a13a426248b781b2038c7d648a5808e020a442c6450c8237c2425c63b0c7e18dc6f5484380c6210a423c5ed0c0d211629f85729087019c2ba483da24e186488247598eb242dc27590ac89271274249911e90770bc417990868eb3137c3ac4835882e152a419c1e70206068226ec4dd0e8920c638f8744813b306404e482d8cba1822415c6c70a9920a602d9536844f089c1638be2904f17ec412c6e70d91208e06280c30d05043608681589043140416d47a589f61e923dbc353079a0dca3cbc6e3073a1bda355c6ab0e19165605781de8a2f0cc4205450b876e49d2252c25706e10eb609783ad06e50f561ea88b70b3228721eac3d5094a208c285879714e1142e252882314fa0234045865314d5129628584a50b2a4ada1eac517147a0f5453b87110de61ad437187090f6e24fa40dc54b10331b0c30447eb8e1e1d3a2f4c5e90ca91fa638983b90ded1e9620f830a8a170f5453b850b0e2228f428bc5971439142e285851707aa1bcc53b45178d72152a285c517022a0f5453b87e911ba1984285871110321c243d283cb0f7625ec3f5890a90330f5440d8a768a171fa446e866107aa29dc51e850b10321c2440dc6b50de520661e7859b116d142e51e87e911ba145c4f083d514ee021c389870f136629c4285859b116e02bc09588850402161c84090b501f2088240ac0af05d91fa63f485168ffb1c3c38447e9885604541ea8a77089229543f4890b026a22dc3fe87110b3628f23fec3d514ee0ecc37d47e9810e022c12282cf0f360d0428983650d5e181a3f3c6570d51145e28b89e08f8712e41b04517943a29f42a685390a7e16544ff87fd0dae16ac28b87e90ac61f0c35c83d514ee1c4437b83d514ee1f9c442813d074e24fa3f3c3d514ee29f491d87e68fd329f435c83d514ee15e42c08a3d110a1c4491d86f70fcf24fc1dc87e887ab1f9c1ea854d102a14fc4f0857f13fd20563f38813887a154a1eaca7d07aa20e495443d587aa1f9c2a6859594fa022404685390a7e28744ff85ab0b29203e374838e901b1c5c19e86a0901314fc2a74807878a097c1bc48058a7e1532401c4490aa5200621f85528fff0f1438447fb86a60dd23fcc3c506e51f9e3f38a1c8fef112430747f1820e06aa3f3c1150b2e166451e88b7026a242c4bd87e70fdf1eec3f5c34104d5194e33386528fd30f644d947e794fa022404583c307c20d2449f83d7121626cc1cb83cd0e321f8610884048fbf1ba40a685708fbb17e401747d98e0e1c1434f47d5810212d23e9c717067a102a3e8c8390ddd1f3e38b87088f8f04cc2a847c58bf217dc01747c38b2e28f23d2c08901160f2c3d247bf826a0dda3dbc3c913660f4c4bd47b386320b323d3c4490a951e964bd890b0f430d241e1479d8662100a3cbc08d0116195c52a8a6b00bb17b432a400780ba1f749b792f526ea001c2da4795811a13ac2624793811e03ac06847918e0e134a3c7d3bd2a511e360f681e903e243d23a8c0f90ea11e2e209848d0f13116c3c2c82b00e51e0e17a830320511e0633084d88e8f02743a382048eff49d4945821e8efb0e940ac477983da0dfc09f4777815e076a3bac03700e5188e30f86230d911dc62ff86c88edb14941a14423884610843644763879a0dc205ec37f017a4c1413743f787fe0fdc384476189ea0c2a3aec53f0a951d0e0be819e84e71d0c139475b86a60dc23acc4e521651d5e1f987088eab05f409c469d8f264d1405e469b8d3a1a6c384475381aa00cc03747518bb2087a3a7c6590e111d3629f92b68e9704140ac4747a7561de23a1d36b08b91cf628082b48e7306d408e472d89ea0ad213bd30504ed1cae0a0932d0ead1ca6090824f005d1c9e20b80a48e4b08cc134472387ca1ea2173c4f501490b8e173870705c51c8608592b68903149435443fd89020ff238fc73900dd067601a819d00dd137626e811c883b) (ReplayFast.packedGroup 6 0x24c2618cc1d076e30c2650c6830c6130c603180670aea28344f98c1d133632846538875075230c2653c0c100c6056c100822121fd328603180670aea266c60e89f301820eec11088750402059c8ca43b980c6019c2ba8a0d00ca01848e390132212059c43a83b9075230de4cd8c3187b224c260ecc1b00c6019c2ba8065241a480c88d91b90ab61be436f861b13f9306e06685c0982b40cc0b28fd4981f300c6078fc100c601840ae8fd4981f018c60180611fdd300e601816302d24312601d0d702be43e25fccbf50e112fde06082210792086a5fac0cd0182196429b4bf180c601841bf8fdc97db2fb48e1861723912fb630d861924552fae2cb887897d30194031838a97cf004400f865d0cc209a22cac3cf0b292f8e18982a097c3275c438820113312f7e033806300c24454816816322fd2f3e032806306a60e425b5c5f50c5d0ff636c83fd2579001e17980068ce319c42da4b51975215ec5dd40e9844a0c042da4043808603a40414add80320084013802d152748d42a74a89846a0c2a543c64d130929f606280c30d0d29c62c981a69483079c08181468d4f109c364417982f2054a351c6a30e061a9a50dc1af03364c347f34a1183961fc2501c3cf03b64f9c0ef49f788e61ea24f8c715137b14a42f349b780c6054c01180d0930f14fc37486c885cf12c417384b493071b8c96b49818dd215c21cdc39b0f6d25b61db8920928f17d4304437786ae04941bb4943805e48d42a68123023e0862223c3cf0cc202bc1744435886a111c01749378dbe24823e1c7c3102d24d606a8033006123de47b82aa84c7023c049865f04c60baa47bc08f01260cc4479c25705c522ee12b8378880b110c25842ab855610144b786251147250c45144058b2e25b21a7c7ad0ac50aae1a78405055622ec1f088ec917718944de818b0e320c5c0648091130e066c2e2915b11760ab450185ab151522ee0498091228d0aae20282ab145618942cc88c2880b0aac2028a548cef0b2484744058316101438980c90126024418b85bd22b60f048ec4405880a19dc370887b93e227dc2d18a108cef1c4c0c586f6880b0f7c33b834f079215540c5871312d203242e184050416024c048915b07c20f0444b813d221d19de2aa834f0316032404885bd07be456c1f089870336231a1efc3df1426169c51843df8b4216ac528434f87be062c49a8625113e066c46580930122451c1568946855719dc155834f117621ec2cc8a13012a023c26c8887089223665118641143121ee33b82ab069e22ec2cc818b0556284c46c821510f626042c5858313aa1d344f848d98e0e1c0c0c58404917722c40c580950126024445d8591855a451c2c891d491af0854205434f8c4a24dc31289b68557023c048859b05560d3c4c1859b11ad0d3e1a788d78b2e22c21a7c08f01220f240ee8115026a165c43d8905069e492a464c33d0d51226612f860a8cef235c2cc85971132189446c434f90721eac135418b92d2062c1a789791196235c33b86250b2e236233bc8d7075623241da885d0122226433b8119033642f409e880511a9221e32c8b5090d311d43d7434f83160edc1a7808f0126233c3c5898b0c820cc44ba885984b60b8a3c5c3c7011e024c19b8a3c8cef008c0098673876a0eac09c4431811e02440ee418b876e0d3c4b4818b0862249a312c3c9011e024454944318da60254011801301260ed41d5886911ee0d1c2188139114604641b187a90f5a25b440289670b0604f429d85632186431c2c98bde886323dc1a38869011e02441e4897b042225bc92588390f562a1c1b1418b876e0d3c56e8969011e024c04883b5075621641e4897b07f2084444383df03162f821efc9370557165c49a418b876a0eac1e4897b07f2084444380c7012a023c0428093004a062c15583df0592417c1bf908687bf442c1bf91ae85570a1c149861303d20f7c1f084312126417c8468fb100b619cc06f90910c4a426434682aa8863184c164803d2216405c8e7805b01aa1e2c8e6862523a61e5415587350c8e01ca155c4eb0cee10c4155418b876a0eac1e4897b07f2084444383ed018e02540478093004a062c5449101210646848cd81e907be0a1c149805b01b2184c7fe8673233e18948d2868d0f2a4f1a0c5c2c1002600941e4818b12f5221e1e082ad16d6251c4888887148212fc95f924a90b30eac1da82c115ba25a4009802510b20fe41fa8a1b11e60f045b5818b14f923ce1fa83f90046004c09c82c1011e024c0128a7111e6218c08c905721c20b240c590dc94e3008c0098139011e024c0488be103362f3c5f19057059229c25f1c87b02322412538ca7121ba0dfc14590de97c341bc877914506fe0b2489f828b227126e61a084be90b3008c1da8013075604e44b489b910b22f841e088590046004c09c809317c64354861816521c52f8e42c809317c643dc0b0917897c705740b5910c97c3024c04888bb055a43bc867815d226126e601183b500260eac09c8969011e02444ff82ad13722f7c5f0905b20d6057444349b9876a0eac0118013027227fc15689b897c30b1416381b922660a548974bdf811e024482a82c5058e434414a90cc979f023c049908d036a43825c8c8390f5612fa5b5c08f01220b1c161907096a30254047852909ad2d2615689ff812627fc5a481b3036a43525a4c9ff011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c6033806109e1127638c870907ea178a01bc06700c200dc24e84f19f8612247e3449d9ae200de1048037092e019c24e8d650e0a167c23c80cd01820a541b585e30a6e1a64246806700ca018c2eb84c7094246b48c79123238248a490f84f1060219b224ec7050b3e210c23c80cd0182019c0318061093a0dac2f185370d3220ec8208a359fae3fcc2ac85cf13e520ee03280670c5a167c421806300c212247ed90110f46157c4fe449d80ce01842dc4037804208242cf884308f20334060806700c6018401b84871ada40b47ea903308fa1a6c8158537099a497c0c98e831fdd121e033883b093a122c2439208893b480424e91fe806f00dc24b440980ce0184246903e806f082420483fb004211e406680cb01821a6c29b829506861c442ee82c1006e1234508c2090b3e210c031806109123f6c2af88b6806f167c421806700c6018401b90411fae156445bca050c8e282201bc06700c6175c26784a1235a463c89190a901ba058c01b9419183202822ebc4990942485a204c0210b3e11e438484090bc62fd424bc497091a22da24bc06700c240fa204c0210e12032c060818707f208842ef869b045b19841a142098412123411643f3803a00441e583cf027108b610480670c6208b451a8209092e175c002806700ca018c2ec8a112402448c8e0918f01ba058c0f18499242e133438483f323d60bcca7c43f380ce0fcc14a91ad006e019c03291c10196030403787350e6e4c742048a4706861a64914861901d1291e11282c105aa092c8ee863914770be49c54a11894208224faca8d0632271238ec0330e39125e2eb800500ce489c9018497093a486491285e306d6081a45bc0670c61175e24680670942489c2eb863090ab07b4a7c420980ce0184104903e86d7061c00e801106d6074409c483b80ce01848169033090640c2104c06700c208242dcd02d091240ca1b6c65b0e110826033806104120db42d4d0410a0f11fc81d436d84120b660338061056712247454209946a08b415985d90b52004400f84cf099a49741b582090a0e112413482d914220db2283c01d0022007c4fa813886db0184032806302b621542448fdb20223fe47dc8fe90a0e4072104cdb1045a28d415984c7099e133410485a924ba0dac29485d90196030400e80110b72284441d834305aa0f3c09c806500c2015c0ad8855091240447fc90471f7240141b68fe890ab019c032806300c23f5c8068ff31f6a3f9480d85078366141a1b6c2ff06d920ee0338061107516e6032806117c50db604684e70b7108262ec85a910aa0db410445a9819a019c03185a886db0db400e801124ba0f241da813890ab019c030802124ba0fcc41dd0250912409a104c3ed06260824178c3c705d9082651d8061116e032c033806300ae007c15c885510760bc452390011f9e40147f6900303c60824273930e948f00f49a480a0841305940f1820885e3019403082f305e2402241dc061116e019c032806300ae3ed47d68fb71f5220ec0f184e725d128ee0658061003e0b0415c8a3b1f5e0b0c7d84a3b858a0b247fe42b380ce018482684892085081e26687088043033403080212a520acc1034a35946a12346d883a3148e371c31f8a3a9b8f03346e389f30b860ee251aca3500ce018474490411d17125481b4e89946a033403384a1244e152c29f85bc946b36c41d18a470892191451a4e7990721eac94e4631893e1284911422d845a018403386311f8508b6116848b100a43b4701c0cd0b8908b640280611f9211e4701822d183a3f1a116c06100c63ef473c8fbf1d063f1a115c22d04560f92741c1650ab621d273cc5d91f8e120c7e24e0380c23f240318fbd1b62380c7df8fc70906156c7e285d913e5380e030806303e6063a6d8c0610b8e36c473c8fc70b8e380a73cc5c70746033403380630b0a15e450485c10ae9380e1d18e031cf127d61e789f49cf336c40308c1b209939be2fa860a9c871b0c35b85729c7f1e5439a466d811a19b271bc2ff29f1380e2c28587112204ac6f8c59b117d37665048dc78dca2fc26d8c4a1091a019c60d92268f9f2fdc3e782209ae312346b84d9d8f560d9a6b8c0670c631284874462d8c621adc3164d6d80ce3596250848d2401351e34d82a489bb06e426e4d459a8a44d40da907e9a8b06e40d890728d5b1ac435685609a47058c8644d1f80ce018c87d815f21b13476366870c9a2b061c4024d0d8cc202bc26d4cfd803a4b3266fc8e5122a091452f4ccf999e3eb40da8fde999f06e40d88faa996b03040ad8221181d137626e809e8f130e9c5f44003801a000c3c44ca78cae1822217c42f081a1cda607c06300c2303a3d1c06700c2413c30e904086431e8c19043a398360e8a618c06500c60184808910702c645ca60ecc1d186227cc2c389d0986315f42c089d6983b21f4438857910e92fc6033806310890e8e60e83b700ca329c8e3806322560e8c1dc8c1d01822fc4110919502c60e9c6184ca7874630746538cb507760ee40318067224a122c060822121fe2f84666c06700c232ee21e84b0996b0edc60e4ca78746156c1dc8167183a2fc41d3806700ca470c618c37f10c12fc61dd8c1c8773019c0318061209a3f742ad90428747018c0338575183a27cc1dc8c310746266c653887507522fc2653c0c100c2056c10082211ff50e8e1d18bf197e2) (ReplayFast.packedGroup 6 0xbcc1809027209e125c34c8889074e191c448403b806a10240ce80610446028401a800708f2033406080b90a6e00ec38b83f517f100ee23c80cd0182001c01a819d017214dc0328061202203fc050821f035e074c7dc803b03de1d7c3b293ab25ea027c06c90270d32413c3d1829501d240120f7c06100ca1de480841d380c2071e2678506817303fc030801d0b8e1764421904d03de13b42af80b910ea1d9c106846f115e16cc0d58fe9036a164c7dc84c9208d067600381150aa611e401a8061000e02840ad815d1ff2102403082230182131c2669047033a176492f8843209a12742af8219038e11f47f4419d899a0334060819c8143001c03080a103a6057c0b0903283a700d403180611faa122c88c419d8f9e14da050c48700c2067401a80a106d640ca050c00700c2018c0ce8fd501fe019480580b3006a11e406680c100ae133c7d9803b098e40bc273841303a614dc1048fef01421d7c13681e71fc61d5c6a340a1810e0194030900b0196015c00f93ab06721cac11290191ffe0ae416082d301420364811426d833a018400380631faa00d407f81410ab640ca104c03b010e03fc0f185bd01ae1d143a0934506a21314136813e83a7001c030819d099e3ecc01d80631faa03fc1048fef03a6078c2de85550e8a4d140a04209833a00d4003811500c601842ec90330322210c81a855710e9074e0308063033a3f5401a8007022a06347f78e83206506762468034817307bc2af8140806b074c0338d65006a074c03380b905b2001c0e982090942057c0ce420980ce018c104422d8b3221e2101c31907e1067606f806700ca018c89191c105e6215205cc0b907f2032c06086590459047614a860a81730fe405c806700c2080c23c80c10c620b540ce811d043106761e7819c85ab0334060925f0d3614da0cec0670c620fe405c80610406032c06083430d3614a45fb811d82b61284033806500c6448c85491c101aa0ada05cc0670c62133c2eb403583a6001c05c811d00ce00d483f80d5033a19d4033907f01aa045468f82dc833b019c0d7819d1a890ade0f68e36833b00740d5411d80ce127c24c918d099e462205cc11d056e02e40e9800700c6019c89080ff02d203740ce42b78172001c033801d035e06c408e81ab22c1047624f81d2817302e40f181d3000e018c033816901ba00d424c911d00de133c39b9065275616f205cc1d3000e11e406680c105c22fd429b80b9023a0adc16a42dd806a1c7a16ac16901ba00d403380610406015c384869b0d2e126403787350e6e4eac2de909b2156429417984c70f2a429a15bc0cd018211e429b8bf5099e13240b480dd006a019c030820300ae1c2434b8739060212649098e3f00dd04760e98067000e019408e9089099e12648de411d80c6019c032910501fe05a406e803509b902e60e98499023a074c003816901ba00d403380650172422441885bc817304740e9800702d2037401a806700de1cdc9d585bd056e429426380b8856f032c0328061003e0ae415b82d5054102e60b480dd006a019c031805700de1cd439b932d263a4eac2de9065214e424407f85ad0172128417c872b27160df4466853d082a0ff208ec1d3000e05a406e803500ce018c26784c905ba01bc39b92ff0932447407f811c8e73126490d42e183a6001c0b480dd006a0b8438f877a85c3171c0e9800702d20374033801d040a06bc17081ab1a890b8626781150aa50b7606081af002202c40d8816901ba00d4033806500c6015c00e82dd05c206ac8af913d229245748a090f10822506407f872b0e6d074e0338061000e20ec0e990408b7b06e42de472b811608a419c45bd81ae027a268c6590c15132e374839483a7018403380631fae058408a801d0e563ed40e98fe50356071426841d3822a074c265880513de066c4b144cb900a22ba0e9c06100ce018c7eb816101fe079c0a0875f25fe4c6c3958fb5022a06bc08e81a3008240dc265903d0b26410c0e984d1831e201443a41d389a201840338203019a074c38485db100a16f2395c06100ce018c7eb80ff19fa3f940f3872b0e7120ee030806700c63f5c2aa90410ab2380c821473980761ce23abc01d038e06aa397c661016119b635c854c8b731b0c2a845af8e06136a1fdc3fb0ead1456397851489e3168450644e98b46225223ec59313dd0dae245847d205500de36886ee800f125c003848d000e019c03280370942470201bc00700ce018c01b82098942448a01bc037000e019c10482d9894247aa104c209006e001c16c84e9000a167c03385af02ce058c874918f06d613c492f45af85e6001c06f820903de53e2278c4cd0bad13a624684a108f2033406085370d12019c032806300ae007400890e923d6448c8e085d701be07bc17984c7099e487c854808d09d2233401992e70e821cd404f82c900de06bc8d6815b24f10b666b6800780ce01842dc84f1006e08242cf884308f20b640038c1d030e1224033806300c228d2003c06700ca018c0308057204e41047ed901109da07bc23f861b2076131c26790471f7216bc06c800685b30824033806105b241040318fdb0abe019480882230b3e13c41b5884308fe186c81d89fd099a18b438486970e22284216cc2090b3e13c41b5884305b21334244806700c601841018fd70e1215643888715116d0dae382836b0bc5)) (q (ReplayFast.packedGroup 6 0x144c1a0836706c204543578ee50aa13bd610091949de715042a64b198af6162458c4ef1886e1542777c24f04ba00ba231c6e7050617ec231862e9ddb0ed43e942f78cb2136a073c0e70d1e0bdc97347d18da61f42775c09528b53ba61db89368d571aac3284ee787761be2772c42b0c0d3b8e36392b69dc3165c7234edf886e152a76ec5a30b4e2c62749c5a31d253b6e333831923e93b662f6865098c3165c6304ed78b2e38c276ace89105d1da63d587689da710f46e34ed18ae215cc766c5010b813b2606285c2809f013c0ee4ec7874e1be2762c27d0c5d3b0e14684b09d7f17d43064ebb8dce3aea75ec6571cdd3aee234862e9d730ed40ca4eb584020fc2265c14d09953ace02482a0904b17d44124eb184c21842757d2950ad93ab62f7866f0ca13aae0d4925693c3023c04a80bf01922782754c00710e13a9e2fc82510c1d18a62f786650ca10a06317862905021a0a625cea7157e15f46254ea78b0e15e456048198a961c0c40c4c599d4e2b142c18c589d4f16242bd8ac098a3321c3238c5098032ae42be8c009d4b2cb42be8e069d4716242bd858516153a8605f822112f52c3658685830b16372a586cb0d0afe2c6a4fac9f511c9215642a84d89d3f03bc29b42b9860a0ae274ec6cd25813a6e3338d1c9d330a2c37a4e97877649ca74ac6e7050617d43154e898a721ac47444e938b4e36223fec6570ff90c062d583009d2316ac68e4e8f8c5e18ac28182b49d1b19743a24e8b822a4b02744d2b50aa13a0e29f87a69cf3197471fc449128d380e9f484ae8ecf14fc3b34df3809602c26f4c6c30a95371e09585529b63166c5b04d9d8dce17f43644d719c66165c7284d6d8b56168c7074c5b98b638a42cc8bc098b7165c2cd8bb696b731742cb8c6896b32d645ad859918b52d662cb859b16b13596673859719b52e265c485971715357691a854a9aa7126c24a84892429333e1a0851306ca333c3034d478bf209443054d458cae251a68fc6e50d9133f63228de690d321a44234ccf885604542a84c5389fe1a8a580c055148f01442a848c98e2e2322386c31316011b5652392f10cde1b5438647d1868e20bc3e84c1d97f226623eec5a70e191de62948778889b1844305844d0fb9306619e840290d321a41b34bf99aa61aa25fbc6e125552fd62fa8a118dce28425f1c24512c7258c91b4ba18e1e260a580c1f307e11a9e294869e8b1f0cfc2c74425884a1a9a538c24506cd291e2f7866f0c9d28d61418632943721a41b24a11850618ba4fec4270bfd13ce27984ff0d4927ce25580490965266627f868692c70d1c924490b898e13cc2a588fd8a8254a2466c4f30a6d22de0fe81f7166119c61e386708e571cac3774885824600ba43ec6410c8a314a430c6410c8a2e8242ad52909e6136a2d6c5ad1719214e2c28589161d212e22587c690770e7c1c54831800e27a2403c00713311f3e6fd8e7d0c7239ca3d1c02900560afc06795288f43065c3d047958e221c222a2c545005d0c8e19186ee8ef31c542ef47678dc215b23abc02d2a511d1e36186b70ad91d1621f89468e8303e429b473989fe1a0a39ac5f50e6516ce19885b28e671b7c314472d86820d9a395cd9d10711ca60738f368e3f0b7c0c9467f8f42212425f467d87ae34ea33ac3d71ac119c619882ec8cd304ec2b146319cf248da30ec63f1c95175e00388fc8b93096c30845bd974619045d045b384b60bb22d6c1f91601167619982ec8a1b035c3a3450784ba1ca205ec2ff0179137601e93ba893b12342eb41eb83d629c224bc6371109120632c848089170bec334448781c617221d6c3c5075911f61d5880688df03542ce436d8112023478692951e16022c7818cf51e02529c78a86bd0d6a0db2131c3cb04c5114e3888316873704a41cd4415809a09a2204c29b0d450df6044808b0f410db630e863307a90dae12282ce86230eec37d43018dae1c3217cc10510090b86362862e8007037c00142df82ae1d2c0ca4003800619c216ec6410c76356a01dc03b121644da16cc6d90da21b5c73f42d58c8618f43238e6885a703b416f834284df40fc246863084db18d432186411be5092e6f6884b1bd101be019806e8413089417f826e81b7036c272803083df1b2420d81d38bfa00ba0e3c4170e59027611b831080df035404e806e8227044c96641b989fa17020d8c3cf033b1c541b640e9845e0a1a072c67d019e19fa05cc2f501ce1a446ae4035809e02c2003c035000e1234031806109123f6a050c7450a1a092a04fc1151009015e399870c807706e40d89076800f00d42468035000e045401d855b00ae20144f98585014211e405c8c1c80af00d401d848300ae001c0b0855b022a201408a806300c221d44f7818f041a22bc50d896280af001c01d8161006a156c050811500ae027c07285d9041a210c457859913dd039640289f30b0a02e61dd8a08813f019c03188750aea167c2ec80b880af05842ad811500c601840c78057099e33f404f40b990fa0e8c2c28890813f04540308ccf03ae215a02bc875022a202201dc00701fe00d4030819d00763fe40f1805709c2114c273904b0282411c3af84c7275640ec02085bd09923ee202bc19d00c2001c08a80630076063c7fc80652022028401a837f10a6078c03080ff00ae218404f933d01ca035c82581c71f71027e03280612022) (q (ReplayFast.packedGroup 6 0xf6450648f99086282243cc4e913ae155443c8fc691df019c03192010abe446243cc9d70b4e1bac274886500ce019436f8a7b10f20eec802920090f31b8c4eb85a712a21554060806304423f8c100813d21f921964eb89c507461b8447744e98dd621942cf84e910f2210c4cd48798dd613a4432887913ad23be4cd88798b4e272a274c9d70b2e21944eb88ef134613a447c86cb0dd61ae40318061131a24ca274c4e910f1268e43288f90d96275c47786ef1082130437686eb00ca01840ad820107e20c4c1de8cb5022a3c4c39548f98dd213c2477c8651236167c4eb806700c6169c2ba890090cb2194477806500c60e941c548ef91f2268c48d83d911dd268e4eb86cb0b36219437586b900c60184950926b113a063c1a38e8a91f3219437586cb0d72018c03088f9125226361a392a124d64b14960492392a20f5c491486b87b20f4c4c9486593ae1bac36580cd0182019c032806104422634432800713462f7c374899b0b8621aa5efc9a313ae26343758865018208843768065077a2f7c61b86e5230a08044d890058c3646da4d1c98d10ca1bac06082210d96275c00380cd0aaa170c033806500c221ac2cb89a290d7015c181820122ea46447fd832309de186c0014865931a1bac43583d710c9263637686eb200a402c1de898d196a22524c6c1150d961bbc41c87ab131a246a805c6e91419401637580c10442275c066806700ca155480286e714f6272c2e18895040245d430d9190a00b155437580c104421bb44eb80cd077a272c2e188950402461a375c9d70dd63f0e2cb8a2c931b09ac4c946eb8dd63f0c4c6900393ae15ec4f74fed80ca018c8e3837f22551bae4c690031fda015c3318065131a1bb47e186eb00ce18b2801c06500c620ea7ffc00713a23ff635c92b693df165c4f74fed9f8613c27f3c43d0aa1240e4eb859712050d3e1bf834f006d13c64eb84f10b4e168c4f74fe3912a169c43a498d8a163f8c1cf894d153a0f844c64fe39f8628244eb80cd00ce018c2e18fc71f9f480c88d855b24193f1e54e85a714113f1649885a712a13f0e7e186e10e9a20c27e1c6e5000e3f0c3a689de9f871ae42a5874d000e112431b89da9f6f019c030852509653ece1a483e499771eac1a48e8907c9275e0338061000e32ec4eb4fb18cb61c5c19b86a09f5f019c03280630dce3dcc3628394979f1b9c5e74fad80ce01943164fab8cbe16e43074fa5847e0afa2d9c3c70b651e0605787808fa70f143e94fa18e324bca3fbc65d0fed137606c84dc84a7197c1294179820a05e27cfc6e324713e760228082894b0f2c2524f9b8c12351c21a4f9981f24fca7cbc3cf24813e561a48f9382324b027c8c30928e122662fa88989c6f439c819815f22312fe67f491431c6e43ca4ccc4490cae1c542948bf90d3e35144cc84d29f1b023c04a84d88b5312742d44f8b829e390a7c4c14f0ae63d342b84f878e0a1aa27c2d227091a41327c1c38f05160e520a4c14907213e060a687df0d8e203a7bdc6e705063a3a7bcc5f72661274e2c1858b13a53dde1e4821103bd3dd61eb8ad09ee71b9c3174f71900e001c7b7c9ed1edb0f644974f4b886204ac75042538bf2094c3054d6d81860882526cd6d149a38a2793cf4b1b910b6616c8f269ed304ac10681d702261532086c10d032104861e681df03b604847b442cb855a0b2a600cc01181127de4fb86509ed711547104add88762b727b4c091005d3d9e38281de8cef472c33b919c9ecb47ec38591fc9a4702546914f618e0a1a827afd52918a714746294f5b9eb6474484e82c7234d3d6e7ad82c3059242527add085058a468a7acc4f70b853d5618282ba9ea708c415e4d23883200ba0b4c15d21b6348c7e3415d82ba3f6c0b490fc82bb05740af8ff89ea354a40004f4f82a60e4260dcc1b10853d36280830a9e9735dc1e98d0e8d271a4c1c54f49a41a1c2c9074f2d8dce3d043644e079e5a381a64ac3d719293a8e23986509a130f4c1568d08961b3a8c5864f4787223d1608886c89e870484017435786aa0d5c0174f4186b20d6c0174f3f8d0e1a8a6dec3d71b79015e36680569c0f34841f08cb6949b169c70344f1949a13c45164f3d8dd2151c1ad86c89e7748d401781230a993ce637492c69e6f02bc26b4f35829a0e2a799d03300de4282798c6c70719325e1eb83d9192d3cbe8f383ef23092bde1e98af69dbb3b7459385ab16352c9659785a116493cb61ec83d719493cae06282209e530d6c1c640a7814e076a793c6cf1c393c9612d82ea9e4714042594f218a724ac278fc6c70a953c76372862a9e3705442b94f198d9a1b4470f4c818c6e19046404f17887a148c95b85530a823c5c38184db09a6073c93d85e09e2f179c2ef81cf24f61352469c00711a53c5638889829e27090c14e4f11882e0bf262acc8d0c863152775c4ff1dd53c3e15288a5053d3c3631c8e7a9dcb1b5c7724f0b8a5e12ca3e9c3ab0fa53c2677783709e0f307c1228c8c9e0b148c3ea4f038dbe4a5a295c0c50b89146e295851b01a13c0659885831c153bfe2bd85891639286e1228a1b108d30f63228c3c9dfb4e6c4234efb8d863be62a08e8e9def1b9436481d38bf6074a005c659087a002a762c5fd1d893b963d6853b0b56158c09d83949193196429288c898331c5c60c434f869e20da3e1c55108561abe3e188468a27) (ReplayFast.packedGroup 6 0xa241748a3b07be265c4e78d0911d90f7e04a8091133e0f7c8248feb20a20f04543499f992e267a51dc0932031288606380bf011e024c15382eb0685280636f83a71195252e550894b1322062c4f7c3d71391252e550894b0dce232a4a5c94f07b2272446ac08f01260aac1e383310f3a1c0c174479d878e1e72465c2830c5e1b141c6418b873e062a42ec8e315020ab44c540bd817a21740488fe50126406c1e0899090bb02447f280932036025481e80c9018e1b7c4f780932036023c77483bb07662354147828b1196409417190010586217246ac61301223f94049901b00260094806822914761e1c9c688d5200209a4160848a91ab024c80d822901223f940478fb5058e122a465c023074e0eec0a88fd70126406c05f808f051e0a2c81282e320020b0c465813d11aa050c80b82211fe502f606380bf0046009450090131442252c1db83bb074e05441438fd7201a02f480b8ff3110e088280bc165208102f6049901b0452008c0a88fd7012202f47f2494b9442031c011802512960eec1d38151050e405c49d494b9442031c01180250c6a0eec1d38151050e252c80bcfd706fe4032809ca630c7218d4808c9eb1522402e04a808f0a4a196426b4a2181223f94049901b012a40f406480c7201627be37a87110e1e1a0c2e0904513de1934510500b8192031c01286e30d0e0a1c51fd0450c324032500c0c914f229fc80586f925161b8451f85c31402169c821500b94fe0edc1d389b507b22502802c0c9018e1a0c1588686a007024c80d8095207a41143268a850e6a29b2226c65d08993ffe3828707066a1aa20a5c11f029606422dcc4490b721fda5bccb791a82166c5bb4b798b32165c5bc4bb99772166c7154b899712166c2cc8d969fc74adc21e854110a9242e2248d0d12161e027e9c0f111493f3e3c582aa9f8f18dc5a14fc5990231d431d8c789f8718ec59e4ef5959a091459f432d865a09fc152469f9dea1a7a76ec67b1f312c9676e8b2516713e46373839487870d2415683c29e730eac60c42f184b6197c1784f3184b6197c3054f1381e2086a77ac5051f210c7e019831e9d8f016402d805f1fad3abe38381da9be319045e24dc18a7e1ba40a685729a3b168c68e4cbf8a7e20142a580530ea91f7e29f87de996b201461bc0530a95305632e86108eb70e643ad4beb8d723cc213ac61b05fe09d2217c6e51d8a157401744119b7e346c1f08cb2807300e4208842f00e70354039430d861a0afa5efc4f505b52b061cf8a9d85060a7a07cc5df01f2178a33ecd910cfa387a48cc919237e185c8e249198c36186491044dda0b2434c0d990da8143298c4748245123100f601e82c901421372513cc1502de058c88c4141828205bc0b1911082833f4c0b290268207040c0a04207840e179a506c3c903b527be82185932079268e11c8bf8932712242468fe8931b4c340fa49518946071a3aac1050ea924ce045808920dd246e1bf91b492071b8c76347cb958a2b042d38ace85af1c442f342418f960b5c12048f9808a4a32477c0f1044113ee27d841f014921e643c8dad161207e45cb487990f22f0c0fb8b3890f308040fe8ab08fd3195c406417d82fa1f6e08281548ecb05340c9475f873e0e32190c0df064201ca38ec55d1e823ce2375c05504d1173e37086f88abb17ec235862e89e304d43db44ef9a9e0f8467343b9878a0ee222ec3c504be0ee222cc33d0e2e3af435486a10c2213e43438a7d061e0a7c15083b5009212a404143e7872e4aea1dcc3970eb50bce93d8eae80070bcc001434f87ee0862007cdc1001d0c7e02c947284ef32f42cb8cbe8457139c209845883470dfc8db41a184d20a820afc43d1d1104fe36892c281ff068406685c313ae019c032806303460c7c366834f255220dc1f385a70772489c8e3912b21963fb417f855d0c3603fc0f6815f027e08ac13b43e7863e068c1a781a1019a170c278800700ce01940318061244e471c895904d21da015c30d84ef08ba03fc0f6815f0fb649fc0a0434fa0060c7e0d1831f0dd6282218fc9d70b4e0e8c2cb8a2683473f0c4eb41a1822a068448d8a0d03460c7c1a786eb15390d3e50686d12586264a18fc9d700ce018c2bd857d153a22541d181870ab2155c2e790fa8347068450684e913ae018c03081a30af615f454e88950fd204ac93581928347068450680cd0b8623bc0d1420981aa1c720d0c9d713de13c41d180cd0b860684513859713ad068e03380631f9d068648186d713ae0454033806500c60074008857b244e471c895855d069e06840d781390356056c8b6831f0eca4bd4104872a83431b5c4eb857b00ca471c031912b00ce489c2ae834f1206045400e8011034604e40d5815b22da079c081831f0ebe4c6c96181a08347275c2bd806322560ee409581a302c62faa0d1c6d713ae15ec03291c700c644ac03392270aba0d3c08a80c1232a08840e183ed22da079c081859703461dcc05192c305fe0f9a432c59b13ad13a627486e10dd713c41d144e993ae13a4375857b18363ffa375c9d71be21bac43284e90d722a7443c8a090dd20f644a6487993ae15f4950889089d31bac274887911f203342aa85c30746275c43286b90182166c45f92a11122088477a48f98dd613a4432887907462824374894d07b22a7243cc6eb09d221944eb859f10f223e437186e11f8a)))) (q (q (ReplayFast.packedGroup 6 0x2404d80d507da240c1cc806902ba097c15388870c15057604d8a7914c618d44438a9081ab00e447b8227007223dc4d0409b8072002403480c9018e252c0c583b30dbe026c37a82830e061c14388870f12d2170451086830502095c14486c30aee03544c28a8b07ae26ea06ac9a112b6259c4cb896f1316233c2d38eda8073002403480c9018e03540d2815d13920bc401c8283034218b419e86828073002406a82f1034a05744e4839f00d203240638013004a00e419e82a70e6a09a201cc00901aa29e417888e90126264406480c7012a023c54886350c7a298c4f58a850d02199415691e1213200e421f91da85e3069400480d502ba27241cf8069011e0cc43c582f1054a2a4453182830c6a29e218fc0330c9601cc238873e863b17bc0478093059a42443cc86171d45057600480d502b9068600980250dce0a0c5b581a0840b023c0498a3c83d70f1c15541a580120354209415d83d6264206ac0d50c2203540c585b281ab05740c580690192031c3718983074e2e8446587030e0a1c443418a210b82069410280d512fa0f5c53f420593160f5c54c40d58c6a18f406a891f132e2a2c53483490bde199412d8a1d11d9035604a808f010a024c048866b22a2459483d916905f60f7427380d5063d069604889cf138626d44d589a70cd6168c8b8415d8316057448185b282bb06940ae8903018e062c1dd80c90126009437c86df050e1a1c3b3831d04091d9e1eb897c834b240c3b3415d831605740d2897b0e0a260c2d986118c221d9e4aa83d3132d18461eb83d9124d16ce49689b312b506960c58005019202fc11081430e221bcc35c85c50bbe15342a581d1099a497a0aec18b017e08640ae418ba55e02820aec02303160574481815082bb01a40d2816d02b9062e0098023027206940c585b3118e22a448183d9113d16ce0478023012213740b3816f14ee435c1d38150834b225c481850b10c60f64437418b80464abc1db81511805026e36f92ad013500260d280090316260c5d087030e22278422cc43f1f1908162d986190c2e46c20c5c18b08bd07ae1eb8aa0831700240f5818b11d22a140d28093073e26441569019001207ac0c588e9150a2644156820514f20324063808f0126184414684590d022a4433291d321320b248d244598cae1162308c00903d6062c4748a8513220ab410280c9018e184439ac6870fd118461028a79150a032406380930d022a4433285b38b66477a0f5c205034a0324063809303d64abc19e8331150a29e44c88681152223a415686652042477c14885b38c3646ca0f5c611001206942d982050c160cd44748a79150a024c144829703d60ab44c8461180120694102860b0cae1124308460b8b6629e406380bf06862a4432f825b0c7a184421f89ea8b67031c05f808f0126260c5d087030e0a3c941a14409879e25ea102c1a517ea00220d2c009034a17d41028f310555081639a840883d7406c30d9008834b002410285b30192031c34381eb034a400a2d9c08f0126182c32f85b31e62096c14d86b705d61c1437a84088c170a5c14d80c7017e0aac1a186570c161adc9568408840b081400441eb818e03243438025050e07ac51f47358192031c39a86830cae1c3c3b341eb8c3607aa3b3c5f50dbe18bc74c8e6e8c9b197473742058c9a08141eb83d312a90816102864d8c9a256c32689b31259193604780930556197c1e382e888270284204c9c90826253a0c5c08f01262162050c18b11a9002600480a10812253c3b3829b11aa19323b3c409129e023c049878d05c6264414c88d50ecd1e364a7899105561d9e1e989c88c9b2724209c3d915410b8635d82e08813104c387831108261c3c37d8013017e020c20992ab0d72152c80284a9081112f609e90c08827104c25e83bb002602fc7fe8082897b0254047928b0df61c0c26b8f8d09522782209c0bf011e004c37c86f307761c0c7f180828143240c05043df9472165c50c40a194c60284548863514f21b9c05ec2830135028655080a107ae2642050ca85154203240638013012600944e4833d0f16264447482ad017a02841348ac114f21a1c33791a4817b272400483c50fa60f9c4649280801302f400483df14f229fc4be92af07ae26d21efc0bd07be18e431a84132021117e55089ef1321104e9578ba11532270c1eb898a87bf298c5348975255e0f5c4d740bd801202f40d2c1eb0c36069453641eb818e009414380c9012602448048fe103d61a147e7831d8782089e4ad820591ba249a0f5c0c7004a0a1c04a900f012607ac80a861714d906964b480c7004a0a1c06480930d0e06940f5861b128229fc1f0897c83d740243269014834b031c0128287012a3f64807891906fe250204dc0c9018e3282038c1b30409002605e805f012a023c04280930122252c500896912421e341138fcb1f523f447ee8fd90b2613b420984bd05f6164c1e087e50fc601c47679327290607ac0d2809b0012122a113ca0107be07b4309805f012a023c0428023012602443b390491f763fac80f84e707820bec22f87d726de4e3498d9375044e20cc06b9007035e06d47fd831d1f91117e04a90490826139c22f845b0ab63e123b3c6df0abe4a5c3b3887a92431b7c94b80c90b810f7e36f80c9018e023c04986f512421c0c38287110e1e1a0c2e087330c5a25a436185771442) (q (ReplayFast.packedGroup 6 0x28b47158e0919ca38f451887bf0fc23af46a28055050609442ae802f1e82053c7c147e18d9a38d43668a310d9e38f43698ce50da2382451686cb050615743228ddf08d214bc762862f13e63e2c01747d7866a196ca8d47bf8d9a391c3678e3d0da6339414186cd0d9e38f43688e090d9619043238e351bbe11a45b5478d8796095c3ad478b878a0d4c1dc839719a6100a3bec4192a511d9e10985e08e8b00ac00c81388e6b1c0c38384028e53148c26d468f8c4e3f9a340c68b0d1a47c233ac6270a9905b671b8675218a05b47ea467582ce05847e0464ba50a170a313c6b90d8e0e3a310c71907921f82308cc7f0c76321a0f5ca2703d5183e1a38f928c17197c30745b3822a4b0a2d1c3cd0f7d164626c850d81de02c226ec6611e6d131636286b70719089e32f825b1cdd035606a822707b20f8457144978792101a1f3c3090d320d0a136c3c507cd092e125849704da37e222cc00901a1104e07d84128863188431386c888270c249f942758032020a139c6990a6d00361bf861b091a157c13a800d04e510463478728821f043c7a241e583ca0bd426242fb81160bec9ba440989fa23f21efca41256620ca19fc33f0d5203d4153431d80f612d2178c6751b690b1e2088d6b07a6340a162ccfb1b6e0f4c6b142c3858632c41f08d1885870f64140c3d71939098e20883d907ae327a113c0d515ee2c22102c0e9054d035606a8ae083d746147f7816721f106967038f26831f32bc1f08d1682df059c0b6816f217d05760ae82c7058641820aed05d058a440a094cf41101d03567ba8ad2817b0f5c1ec8c9a813703d47ce409587b23252048cd3f19b20f4c6ca403b8366143201cceef06e9006e248922280130c7c00440138a7e347a004c0090076026c0098645012a002c1ef4013813600ec0098335040a0f3c06a401391b62964009803b003602540498091031e0e942c88974802704a404d801b002600943c583b5067a09a41538081017a00e410a820b1472166c45a41298076006c0ae82f1025203520aec975003600ec4d7815d073603520c7c9af12ea05761e9893a8137002418e803b02ba026a0c5c1950efa063a0aec01b0076023c048815d03ae08340c5415d8256006a090c283054902f6004815d13ba18fc52b403b8076002404a831f0016286432289d4807700241138a230c8e18ec4ea8e8d143d00e600980250f163bb419e8269158207aa00dc03b0036241400d8039017a002422c8a230c8e18ec4ea8413143d006e00d8039017a00244c586470c762584746897c8037006c05e803b0501006e00d8039034a098c00480bd081218ec090865d11310486047809103ae22e45368b4911bd006e05e803b034a006c0478027002600942cc84311226048445e44318b3200e401d81a50012191c31d843088b3097c01c4431811e0244218889b121a23fc7578744886304d445688b904be104e2218ebe863f197418f4039817a002411384310c82026c20981a5007110c620981a50036023c0138013004a10c409088b4886302f42cc8226882702f401d8009122619044844409811e02440eb88bd10ba27fa05ec1a5007602f2178c3c507ce23da05ec01b011e009c0098025017a0bc409088b10b2e1022178c9050b2e221c483403b8076402c1784409910e22ca178c03b05e227541efc597110e2762178c03b06be0694004808f0046004c048864505e204e47578887063e0f7a178c08f0122075c05e88b50cae0c7a05ec59b0b32221c509403b86be069400482f10c8e18ec05e8409011e0244209843100761162209c08f0122104a22fc4431035116604780230026024409c84dd086322b474688b88813002417886470c8206944ee8227011e02442cc88b51d5e10f47c640bd80120bc431d86470c820d7c0d280230812220c4ee8a570b0627ec29f86e508d202f478d4409811e008c0098091081204e4209ceaf063d1026400880513a621ca18fc4491f190bc6004888d05e2160c2c58a070e9a279a178c1a506be288c06380bf011e004c04980250122166445e8eaf081228347c688e3068611241348f5a834b00240d2831f08260bc44f3863f1cf229ca209c1a5063e288c0048a5d0c8a279c04a808f087a1354291818a863f0694004831d812a023c32086470c760c7411389dd087a1354291859714710c761788e7913c50bc632e84588503002448986410c8e18ec48488ff1d1a2432113c8d90011069605f88870442086c38b83c9012a1964000870883430f3409a84308317165c521415d8012191431b89e281ab166445a409b8b3222f201cc01b011e009c00980250241002601c8a550012032401380230026009404d8a890e9a029204dc09b0072002406a8ee90192009c15a92a324ee05463828ea081ab1b7c77380c9004e002404d82b50dbe00e4011853f0df23b4465f8151073a49ca04dc08f06361c0c7f1403980120324013803902863c0c0524039910e00e4474897908bd00e622f8625118626445428a9115420324063808f0126024415686670d0645440db90988013035448180090072035404d8a791392117453186350c722a4446489ea8013035404d890314f2404c0048039013603541f6890302ba292c4c8839906a612944748a7900d202fc049860104be2a141538763055a0c4c30588c3043e0c7434481fd063e12348bb415d8072) (ReplayFast.packedGroup 6 0x1cbc11c823f007502e6012809306ba0e0c01dc03b20d24254114908a807707a405c8fdb21fa00cc01d40b982064d143bd807122f208a48b940598326133c3f8811f0a7e056c879913722ce41dc7f481e301ae00cc02c856924aa105c03380b9017600941ae838317f102ee0ad870113461cba05cc53f0e0202d60048ef680b33fa42aa9163132608aa018c3cf07960f1c3808705058202d449388050eba04e41f987450052008c0828109020e01648798031099e078483b81bd226d00c602d89270a7e177c2f3916b0b7621744a1879328e2034c078907722a63fa417a81ed00661d3401880db09c245bc8b18623061501661e383cf05820f2c05a880507e6058c42e8705031e249c09c810503c2177c2dd879303d200a43a28023128603c4a388089021214fc2e387070d3e02e405d878f00b102ee34283df118d02e60698555104612dc0f48089017642d48348fb9213a1d6402d849f017102ee0f380bb0f06039c237874908ae127c28840e785ea47ba02cd1ed208e48bc916805901cd079e0f4836309be44a4825923303ce13ac17743df8e02188c342436381120bbc8258fdb204e016c348851485df022402c803326ea0d8c9a2912923de29041ec92e883c3494c4c14163900a249c09c8109020a03f4011875d0a7e155438087050bce131c03a84cf0b3e4954311851b05de058c87e91931ff2420402d81e707be24d20b1c0890366078483490af21763ee40b184eb01ba20a22cfc75d0bce133c40289270272041429f8941108a1ba41de89448a3f166459743df8e02139c275918f232e188c92a436389be00c20c7c0b50e0a063c1b185991a990d8e40281150692171c2cc81011c921efc960418f816a0f2c2cc8c66816b0f3c1e583c7016a25bc5b040f981f208642f140b5879e1b2c98687050e020f1c1e58363031e02d42f3853f0a96249c4028075022a0fcc09c8023020a04241ef826b0972210495483d702862e521efc55516e2147c89b83df21f9147e1f783d902822d8c26186e9060e0e5205ac3cf0d961c1438083c707960d8c38380b5017e03042ec87050a7e249c402811502724a3c084859f1282211437488250a3d167e29f859f0e0a1c1c2b481010d3e20945b88b8116fe0f6402b866b16c625545be482586920f5c74e8b948d971c1438083cf0e0e03e405a85e287bf0f641ef436397060d2429f8927100a045409c8363020a042425c88410d9621140808bdd246e4b045b786cf17aa11a44128ba50c8a2f32365c6cb0dc21bbc5ee49838a7e495c2a5418f954a2ac41eb8aa6817b02f40c7497d87a633c22d9c5b3100925e61eb8c3292eb166c5bd496f96a60f5c5aa487d90fa31524b3c3d707a62dba4b0c7050201256e362838e862f0e9c18b49558e0210c41ca494f8cc60c4c350494b815a04e24a0c6e1062e32fc2b941fd966a2c140fe8aac858b001c5f042c385860b1249dc6bb0d821b1c7d2486190c22f222b0c53b0b561582499ca4d1c911cbe08f812d005d0fa626a872f09a501c60f0807083e307c41f447dd8dae1f7246ec2151d7109ce07d82728ecf198446e45318a621d9a1f3c0fb07cd23e60bd88f880e700cc039417f82fe23ba2aec6e50ab90b6637682d8925b021c49949278a7e32d2490c6b50d7a039431792950001247e1ad8f4681cf1394073491996323a9216cc6cd05b1244e1ac8d9c838f0abc0e384d6840b0814152491180a24a9a038c0d700e1040e0f38102921f062404d43e986060fa2486c7110bbd2426099812303a522c638988b08eff1dfc38f4905874e49ca47fc65b248d221695b86b925550c3632e84491ef2329c36185f90aa2212c442423184620c3247ec19905a11c9e25a8727096519a629c86690c4d23b609684450a9d18463088c6118d918463088c8911da1b8c6138c8b0a160f6462348ed8c224a5c644414582a604140a248e98866152a467c12b032918464678611190d238e282868291bf0e7c31048dd887e172241dc2831075184662886110c823a3463b48db87764a2a461c7df100a14fc461854a919f233c3bc48d98a821d1477848d588923512467c6590e2a243c48885290d3e179a337c8cf1cf619bc74048cf8cce19ac73b46659cfe3a1c3328e8484e713e413948c78dca15ca431c3c718311ffe38c87fe8d3f1a7c354415d90c6057482f48c38bbe3aac2f148bd8bea347a45cc0f7044122d62b981051e3522ce3708ee686cb0d241b248b1878a0ebc1b886bb0ded22b602d805902e922a62c492a8913f2e44954489b9372207a2c2c585255122661d48316912f1314315488d8af600da0ebc11303ad0cbe1978717092d220e32186411bf9058e0b181651f7110062f586d908010d3e07b834e90f710fc60a486f89fa1df2431c09702ba4404164910a856b108c15a485d818608623c2c6671db11a760bf838a89170f4c1f08d8684571e14115422984521a742454859817e087a314c2ad0c511516085854487630e944194039876204bc2a686c70a82150c01c4769823205c43b4929c873b0e7495d483385063cd2407cc9719550b565268e648497092c16a880f0c8a18fc733480f85aa203c73840e18d6a0382407c60105aa3c32188c70f0621200629f85411ef510d67cd8d470f8a10d475847e9889615423f2c4690fc70a0c31647e180a2011c0c847bf8da21b3c36986cd0d96))) (q (ReplayFast.packedGroup 6 0x16cc2c28555000e016406580c100c601844f4889114be17ac2dd820113ae167c1a189f5028117ae030800713d2184c03285eb0542095c31a8a8d0b3e156a2f5c3350a6a2a322ddca5f0bd60184033800713d212cc06580c100ca16ec3b682a08b77297c472806100ce001c4f484b3096210ac02c82430c0e205c26082030a4a2a320b0c06300c205bc7e681611f7d16ce0338061080a16ca274d2ab076613a22d9c585000e016441887891edd161631b85b30c7616122d9c637000e16cc2b489db1bd2329a2d9c6370aaa16cc754844310fd16ce2aa80590182019c2dd859f13ae08842c482010b6630c22ddc0070892276a2d9c61b231d167e03380611e151616003806700c227942028a5a8ad3019c03084b08ab7306c07f455589ca0e946668f708a6f18ec52945358c82147e31a8a7483af075c9504515879e02bc33082ec8a23148c256c06700c210f425644fd83464462272c4e510d60162272c05917d2248a270c135079a11be2a886c706e50e8e03180610326018c03081eb1d510dfe033806512360dfc2ad91b680b3272c237805913ae033403280631836266c07f85c30b4e0e8c4e2857b00ae3fb4335892913620d4c7c844df8abe44b202cc80700c2148c02c446f937e11bc292880688df018402c44598b064aa2053c20f014d013e029804e83230ed40c844578da21b4c49844119bca190c730419180c2018c0c843ad825e20ac1d641ff83fe0c8c06f817687fb110c40c86f287e71ae496843df8056007411385070eb50f2e345869123e50b9667a82e4871f35cc3218d2e803711fc00d4383810e023483a43638cc21ca21aec5350d490c5e6af8db307ae39ca185cf9518f10bee1e588ba85df139420842c1a4661a348f742b781f614da138c555161a37942be8b14845719bc33242298e2a14a435484d701da00d2113c3990f6d084e36385410a863bbc2d141e7961a2c8c6e885871c1d078e27e92cd005654a20f0c6bb0d8a18aa01ac4d7006a134a0d9c0af0cc221520c7c54b0aa61f540c3c543027105ee5ca8b8107ae2f720b1c543129504a63d386c30fed04262bc853b0b420ff206ec43d0495036e2cc8c628177166462e40b58b362b12038c597158500c60388031079e258462d407180620f1c1e780711711027e29f854b1b82036c3ef407180e2037405a859b07a600c431f809f0b160f5c6788b390762396204fc09f017601c405a859b258616643df40b581ba00c41e780b50176027c038826b0972210406e8031079e16142cb8bb881bb0f3c06e859b0e9a165c5cd410381021d9206ec0dd00620f3c081859912ae2e72081c0dd0062255c6ea40dd80620f3c06e80f99776039e2cc8e2281bb00c41e7863701ba2ef42cc8e2481bb002406e8b9d0b32375206ec53f0dca275c3ae8805086611142348ec50ae6041401740db882e3d3206bc53f100a370441a872e81a7025469840bb80620f3c1e58b58816b191431f8bbb044e2ef2038c3cf16f200c601880d307a600c406983cf07b2040a018c0d300620f3c05a80ba806300c42948070817305947de40719ffe00c201dc70509ea4b2a018c70500621d744618dc1082e16ec01d874d061500ee1d880318076034c01883cf079601c41eb8927100a04e41ad81050dd2211405c851f156102e629f86e901722f742c5874d174902e62cc8e491c8e255431d8e3c80e31c1418b403b8e0a0c5c1e788a301ae0e9403887050076179c06b86e9079e0f2c29f8927100a1d7465f8745108a3d044aa925480e31ba45f8403b879e0f1c03880c100760862038c0dd04260f1c06d83cf0ea2035c37483cb0e021c14383853f124e20143ae8cbf0ae61d140388f410d3e255405c80e705ba03e2081cd4d0b322e0a07ccd670c6e357a073cd731ad218d46b040dd879e0f1c10c83a501ad036e1e780d7078e1c141d280f881af035c37483cf07962fa449388050e8a04e47a08105071d035e1e783cb0e0205343748927100a1d745f8895b00e33cf44c3813900e23d02069c3c7079e050c06980d70e9a3a0c5c286451719035e2cc874d1d0635ec3228d9881a72e542cc8da081731adc5f8853f12ae1f1408285711e9a390a038c4171b81016603384b3100d00ee0a686e900ca019c2b986c7099500c601887050076177c2f385bb00b205343748213124e20143ae8bf11b82061c20b8459018e04a202cc0310e0a00ec2f383cf07960f1c02c8d1508a5016638285e7261a016405c8c93185a01c469040b9817202ee64c859916c502e61ec8c3b1aee01c61a386d300e1016602c83d300b202d61eb8ce50b322dba02cc059197232dc61186cd0b6501c604f92c080b334548ac805907c2066c6d1406f849a0964017405992ce01645cb403b8062056c1e783cb0e0a0b0440288c30eba1fc42ec84cf007632fc0bd9159230a42840d98f3280771d7426387051186176440287f1124e171c01d818922b21d742e38927100a1c1446185d9098e00ec0c484cf21421c144028189118617640ad85c70aaa446408193450ef601c48c2405987c22d9201dc4cf0a7e056c2aa870100b200ec4638dc1016a02e40818fdb21fa06cc03740b9a68a49fc3bd873b00e21d4c7fc40b583d23b1c8409069215e3ee4854810301ba139c9a282b705f6422c13890948077047c29f855500ce15a492a8417016a064c08f815b0172) (q (ReplayFast.packedGroup 6 0x37822c2c5991bb50176156805c8ad32d9c2cc8cbc8ab72dcc2cc8d2486670c9c19980d08aab020c15045458b32375a29bc0c3043d14d606282188a3f15342a192cd03b9146e6f68b0f0b063732288c437005d141e11f807289fb1654386851480e70f3c03944ed85460a7c07980828183030469744e9826a089a273c4570c55130e3618800897b3da4095820d0aa6133c2f343f986760fe2001c0031525035e00180d688fb000c48842138006084a037c00300dd1176001872e88af000c484444d80061a7a186c003061910d6001858e8073000c01c442f800615120e9c00303a510b60018ef68827000c38e432f80060cba207c003082510360018f2c87f7000c3e243f9800616da1d1c0031ab90dfe001842e86af000c76e42c580063e62138c003086908b60018d22840f000c79d41ef80060d5a0f3c0030a35068e0018f408323000c7774183800611320b7c00303dd05b6001947082d3000c28341418006130a087c0032499034600180d0805f000c01740ff800648d2065c3310a29030669486411a5902e6106859480e7198405782ea80cf331c3208cc880cb02bc0ee406380063c22030c27103cd00ce0e787210271008600181311e85007e91e8dc8803b04140a94007821e054a001c003000e0edc0019275000f00742b48006803b10f400340118e321fca003c01f000e000c008801d04220e8a00fc00300220074108871910620f2407f802109ce081c3ae400780060eac2eb8007073e24bc418801f0662234c01080110792007438c80330e1100764188003003e0cc407f802113ae00741d5839f07f6001c75488d30bae24bc2c4803397c6032a00ec831003e000c19e80ff003a22243238870803b001c4eb88310b12018c032838b125e019403184fc802303fc008822d10ad00460198011000614fc00e801f067a019c03185730d761b94967824a803b000c00883ab006603fc060806700c6018442181eb0436176425940118022007407f8139100a00ce07f80330172004400e8139028201cc07f801f00060cf4444816f1d5102e6008801d01fe00cc09c80b910263aa205cc07300060e7c22b801f07f2004400e80ff006604e405c8169126102e6031806102d222bc480860f023202e20b4c58302d101ce008801d01fe00cc09c801f00060cc40318891117e282448a811900e605b41cf883110f6253466f84bc82db03fc448814180c601840b64073803e000c010829517ce0fdc6074033803e000c19e806700ca0eac019847d0ff20b84039801f00060eac1e2803306f2019403387f905c20502019c0030756007c019845d07722f3c0a0801f00060cf4039ca8d0a3e297a019c0ff0022000c1d580c1003e0cc4058806700c601840038183112228244a68831027a44547ea9063006601cc39b840d087a444c207842c830703fc001801f067a060c2738191111205be0b7864110fd064607f84e7003e000c19e8583140a05bc32089f88307115c00386ef107e1cc40c1892f113a1444432418381fe000c1d5818310ea018c1bf91188307045400183ab00c601840f5806503e6068c0b841698006018c030816d07f205a20a0c25f00060cf40c181410a6e060e31b864114dd03fe07f812f03210506001833d04be296a07fc55b09d2050200fc01f0006019403083b50549007e07f82c500c20194150806709622f9c00f843f03061baa07fc2c501fe000c010806500c2007400882a1054a090c1cf80071062175c497896309ce306c42188050eba04e426683c924b913a61da8002895b19743ff40ff895a03fa162c00300ca01841d582a48307000c01081830ab50586121851481ff03fc1628831100a018400188dd09d2139c001806500c2001c75485d713a20584497839f053a27b44ae8243113d0586368800700061c64307813d1156058424b44e980061c641e283ab08050b1607f80030e32019403085e704220b1415244e789ce162c2bf887489cf21c42c189d0858b000c00e80110ce503fe00189d7058a001c41883b5073e0eac754892f01fe175c2c486d30a7e0d1c745800700060e7c49786d3076a3aa42c483ab0bae183c455855109ce112428a89db17c6234a273c003076a3aa42c48007073e24bc1d585d70486258a272c3c5080b20ac1b941918322000a162c06500c20a9202cc13500b1064e2d3920c82df019c030840482c3000c0f982110ed222aa0a0c00300c6018410a8192817305bc05c8160819b19b494b40cb8cba276a02cc5a30d8e1542006c2010ba9000e001800d0196019c032862d019a1a0a006c003028200340a08a7b00b21e241ec893c801b0184033800713be12c4537843f0a6a294a001c1410aaa1394003806700c213a400689ed14f6225425884b30b3e3eb434c84c7000500360a08007001a167c4ef800700b20f647d7892e801b05042aa80070182019c032806300c2275c1108fb710623aa416289df0b1218b461890fd1ff2463c331805709da0032001c555018208844eb8141000e016410080030b1215f46ec400380ce01846188ff9231e464c8be84e7000513a600382b113be167c274414189ca001c0a085850e1e1bcc37085b313da167c1d980fe8b6705042c2870f0de61b8c272800700b213a42cf8f6c8b0b05042d980590b0a29943c483d9127116160a08585074e13922c2c0590c6a2a541ec89488283) (ReplayFast.packedGroup 6 0xc8c39882f50ea60e6463781190e5605dc12382450641062e2cd800681f71b9c004828308c60e94040814902420a8c1ef806f03e6499c1a180c501f63d440c587d50a9211f20f9c6e7050607cc362875e83af0e5c278400780f2190414181d705ba0c2c1cf8007177e104c5d544c58d8e068c22287c6800f0e7c37382830962248441d84c5000d0c2e16e80790c82075c1858b9307ae2dfa185c0790c82077c9548837247e12c4331830b1b521f746c844b185061b9c004862b07631b0c18bc4570a990c2e0ef805707ae35542d38d3a85bb01e43208ee11cc50b4e41c8837087a32ea0efc1df1c1a160c59a41df8b1215ec59041d7850601e432083a503ae2efc5d5841317b5075e3738283074a0524004846301020a8c037812107be077c16992670256075a0efc6e705060e940a4800908c60204151819103bd01e603c86ed0ef612c403c86e900120c5c6f582830aba146c5e483b1167a162c73986cd06160b746d9430b85060e7c345830b1abd146e141841500f112c628d83170c8e1514258851b8f0601e2258c0790c8e0c5c5cf8283082b157437480090a7e20144938457081a2484315431780f2085e23486e900120a0c23186a50fca3b147c58747005e238c03d8309096201541504079862e01e410b8bc88677049401742178b3238c203cc63b00f20c5c5e2863b042b166471640bb842e0e7c19d809880f30c5c3c286d10ea21b9c32383170dda0a0c1cf807901762e7c0608b0f0a363e5438e8c4e81770e7c14186e70012118c3458215017610542c18754882b0e7c14186d10dce0e341a28f930ea908563738bcd15562ec42c185ab082901e63a88647062e01e43ac81958dce0a0c1cf8149042a002423181f301021b0c35e82a308fa06523a8c3170ea21e165d485991c011d4632383170ea21d662a28b9e8ea30c5c03c85310e761d442c18aab0eab1664594475188c60a0c36886e7001200dc41b87ad0ea61d242a6854b088a068c3aa83948e931b9c29c86c30d8e3dcc1ca844f0276159239dc2830dce1cbe1a98399071914c623182830dce00241d2808102920484151806f07be0d0c295853087bf1b9c1ef470d87321d4a1efc309112d05261ad8148862f01e446f831700f2237c32386ed07be1d6234fc3d71a51163e1eb8d3687bf3c5c03c439b822a204a093c133040d03e638683a5041a0a0c373800908c602040ca8127034625fa03cc0f900f2393c34f863b1c96163c03c80f91c9e18ec725816918d21a7c23186e705060024705839b1b4a0e7c0ef8e531a9e2cc42c1923d113e20dc12182a31c4601ec0d18ee4873701e4729828587ae353a113c2851ee505a6373839b079a0d4c004822707be0e643ad828302d20e442ae815280f301e476b470d8256130c2a6458f80121cea16ec3d71abd01e607c84e90c7601e40b0c5971c5901e60b0839f0c8e01e416e85971bad0b76141872e80f30a0c0b0839f00f2191c07c86ed05ba034c2098dcc85bb0b742cb8e0085bb191c2c782dd16b5104e37384130d210b7614186e7073e0b746b185a7082b015c209c663112d0b76368846305061b9c004839f0dde20e43d584bf04860a8c03d818d83460e3203cc1610c76191c07c818d0af61d2410583a100f2077c6e6418d8dda0634769824a831b082c1d080790319077e14186e70792082c1d0808102420a8c19881f30d861af42fe8725082a049c0ef41f387420204090832b05061c320c6c64703e6165c62e407985061b9c004814d0826049c03c818c83e70a0c37386ed05ba090c151808101a607cc6e642dd85ba385c44f8d3685bb0a0c373888d10721eac25f8d6303e71a4433181e112fd058631d80f90ea20b7463a8daf03e62cec2c4820102c2384c3c1c6ed0ef71d3412541618c761b44446832310720c4c18c87ab02c230320f9c63b074a4a8c709857b0dda092c04086d1111a04fc41c81150f5612fc12182a706260c8c0f981948eef11f42a8476d8b2e36623b4c13b1f211d4632380f90ea20e943b4876d0b2e36642cb83d71a851db6323858f1ac631f46db8b4104021db43a68e168edb1b44446832310720c4c18c87ab182605860b084be8ea3191c3a887530ed31bb43acc0c101a60f5c6bf475385060e2c3738f29119611a40a94751850603e45f592a08b1f1bb4004858f0b1215ec58e873b8e761a923a4d2a31c251cee22b88048e6f166c5e4472f898a1a92073c59b01cd1ca614187218dce1c761a9838c8d170d4c136868b020a0e42386c6e70c563dcc23386828d97247c7a746a585063aea34fcde10c8e393a07cc67301f11a462d3857b00ad1a2e0c883b88ce7166c2cb8bb08cdf03fc76f466b8626125a1dac3b50c41175e1da848a8ab7084c2a842778cb22032033c06704ee156c2eb4665889a27c2303c7170bd70cf42ecc6592a35156e1f0855a8baf019c6ef8599174915a61e28f3884ef15a4033c0670bae09dc1f08d270b2e34922ebcde70b2e377a033c09500ce15d638b8211137915be2ba856f08d61e922ddc3cf0eed16de6978cc907c237f2033c06701820f8406945b3855a1e122cfc1a1026a167a2d1c331092d147e057851e892f1c64108849689171c6446b406780ce3302069cdef110637ea04ac095195202542458d10812b034c1e980951995167e109854c885b14fc216459581fe15322c7cded10a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e661e8c4281a7001406d873b003f007c1eb8c2f0c8a30d2002c35f01b6001c03480050e2a034c07c84c30a9a1d147bd86bd0cb203ea07cc0db074a0a0c3738149001203e2069c2830012130c2a6854b08ae034a07dc5d9069e27c206dc007050601e403480050a5e1c542e285de80fb10d42ec40798cf2119c316406985061b9c004839f067a218c5608121008e01a403e80db1fa61f4c1344069808e0e7c14186e708c6020434580db04d1007e62b864518f90016002806901f6007c39d8c41050630fc62c817480d3001400f80690dce0a0c397897880d3001400f80fb00d201e439d859b16ad01e60b48c59048d01a6034801f800a007c39d8c72803f001407d801f1b62015e1cc8078803f05a42cb8c66800b0a0c07d8005003e2c340a5805702ea36343228d7880af36943228d7c803f001407d801f02762bec6c585890b362e1c25886631d26015a09dc01f0d9a001407d806915fe160c22c883702762e2c7ca8d168277118c14186e7001213147728d9680d30a0c2bd8174803f001407d86ed000e37145848d951b5a36dc00f88390b3620740b68b96800b03ec0348b0d027604fc0028e0b0c8a372a002d2a9107e1cc4366858f0c8a2c2c100859b000a2e6209fcb0d050605d409f864507ae349a09fcb0d0986153408a813f1a9d05d695488370f5a48fc3668174827701a40c5813b1c2e19146e9418b99fa394a09dc0fb00d22c3401b883f0e621b4409d8201000a062c322859b1749062e2cd8bcc800b130c004854d022a115c96081771ef60d14002882682772d043228b1680d303ec00380690316065409d8ba70b3237fa0cac6ed0b2e24620c5c0fb00d2001c2bd858302762aa42cc8b268277118c25886792a52002a034c0fb00d24aa441f87310d9a0a0c10b813b03162e9c58d81191f2607dc0b883450ed1062e1eb859b16e904ee954883f0e6220dc3d6923f0d9a11e400386130d12062c0ff82dd0276198c0ca413b8d9a48fc3d6818b05061b9c3f181e1089e3e44772813b0aca1ac47c98bae832b4aa441b923f1d22065216ed2a9107220dc3668b330bda10f465d8aea83ff19245988bbb08e207dc08c873f0e5605dc0ff8774842f085c12383d71a69091e9548837247e12c43318d1d07ae34ca10bc2830dce4aa441b87ad247e1b34231800903161314772819587ae35020c5c28302eb1f742d386630fc607842278f910276159a0b6c4b10bda198c32784b7001501a623180fb050600240b6806900f6068c7c8813b031621e40ca8037107e1cc40ba8b390b362ac20c5c0fb05060024231816d00f6068c7c8807f000e12c433c867b136d05b607d816d10f2062c0cace110b362eb20c5c2830da200dc191883906261eac1508243097e2de20b6c463000e0a0c00484c5096219e47a8816d1c22165c704416d8dce00243688037106e1eb43a486c908ae3f9a0a5cd870c8a36da07dc07d000d036e01483591e9d01f61d282830dce00244bf88cb03c2140c33d80d1086a01f4090407985061b9c79481530715001e03c8783000d030629f8009074a02046e092a3029623b43b2846508c200bc29b816d04f60a9203cc6ed000e01e432286410506085c20a85850b79001e03c86370c820304003819517a1001e0608079031601e432080c10c6e3c6470c80071686160c06d8d66800f01e432080c10c6e1bb41258007074a020407d8bd10c6e19040cac5991c7103ee10688ce81b700dc41c88370f5603ea060c195048e030414186e700f2190406d8353073205141c84195848e001c03c86ed00120b740ca803910f90b7614186e70a6221f41a9897e848f030403c864105ba030403c86411e32091c2c181190c824b0c2cc8d48848f091c03c864106420302123c247000e030403c86410c8a06542c24247818201e4123864105bb1664702424780f2190400380c105ba091c2c18320848f01e4320800701820b7412385991b3d091e06080790c823c643228037107e1cc4190811903ee091a190c5991655091e395832302ee091c12282f506410b7614186e700120e940a4853101f3130c2a6854b025a074c069cf7b082e3dca060c2830dce001c03c8641001203041cf80f901a6237c4308b5f08c61a2a07cc8df1755034e06980c1073e001c03c864101f2160c3108aac81f3030403c8641000e3c6446f8b7f176a14ec185883925522f6a069c0c1000e01e432286ed032a16f41da8006818301e406086410cf9030603c864101f203044308aad247a20e441b87ab01a61c345af40d38c822ab42c186d101f62dfa060c2830dce01e432086ed001205a4060887d1596118c2c1923d106e13146318ee5191d030603c86410c8a1bb416e80d31b060f5c06042dd8da2190416e858309622cac331853b07be3a445a643df909a2bcc185c7ab069212fc301882e85bb118c1418009098a1b443738641006e20e441b87ab01f635247728d7481f74b0c79080fa83e705e42a640f9800e03e400380790c8214c443040fb897e180c7d9400780f218dc320800701f639520c5c4e9190103ee03c86370c82165c71c400780f2190432286ed000e378c0698dcf01f6166c43040fb85061b9c00486910986198c273854c800f01e432080fb03be001c37380090506118c0c58e0d166a1b440f9839f0d1635547ca8c6e83e71b443208b350c8a36a491e81f7107e) (ReplayFast.packedGroup 6 0x141f8846104aa05846768d0515be10e467b85890bda05d4172846518521bbc41c8837087a32ec651416184aa11840af806708ca077c0028161100a0bbc7e283cd022a162431841df80ce10f4369815f08c2077c37788390f56119412a846712c63a243e886031dae393a233c15f18de165c63144658012019c1f88267826a084c7f3425581b60fc202cc13500b21544133825488c30fc422fcf1700cd11663a6806687e3057c00283f116da2f6c1f08b7e87e3057c00283f10b32338220ace150c6e38621f8c15f0b32391c1f08d48879b3f1c59e439b83de018a0c7c4590c7637c2073c06701ce052c21e818e85df393c31b8e5481cf0e6c177815f00ce00141e68641048e039a1e6c3f1079a10546378c070486091443d8e4e88b32f4431b8bc88873001467b863719fd105620a83cd12c631ba073c0e716ba166c63440e787b61d34409811501ce18c21f8c74d07e110561e68cec88270f1c19885d685df0bbc1cdc52300cd0bbe033876700ce1d3400282ef0c820e6c073c0e716a10e6e3398c6919ce0e6c31842ef82be019c21e874d000a0b9417783f187e22efc2cc8e2687e315ec2cd8baa85df057c00286ef10721eac17783cd19da396c63783470bda3b521e6c5970b362ed2177c7371c9d0b9636886d319a90b4e00486b91d8a03fa163c0510aa509de07f8277027200bc219800284ef1534474845c84c70ef4153421f85ca0a820c5c263058d030636780c0806f1964292874d087a00dc00540e9867a0a9c15280e9061e062a0bad2a302c31b94234853f116a2012098c1350ab50086098825d049e0082098c3cd0ec60de409881ee80430f3401081ef06e504fe09f86a282bf019c292843d05de002a060c6d10da63342033c0c1000a1bb4123806681b7112416940c1843e18fc32380c10c8a091c73340c181b6002418680c10c7e191410f800519e61c542ec833d02e9030606d8009061a18fc322821f02c2030206dc15f01b6087c13b865b0892172213bc63f0c8a2f142cd80c082bf09dc10f86450c7e2f142cd815f018105d631f8645043e356c1e9817484ab095407f421f9cf2087c00286ed00cd0ed66d983b519ed0f7e29585e4843f39e410f43b587a6357a0c2c1850a99087e10f86470c8a0ed473943dd8a7e3b7c22e8804843f39e410f80050c8a0b0a1edcb690b36339a10fc33d0e2e002432c86a10d5219ec10f43b58c8e19140028cf707c2357a1abc35701310e160e9862a868b17dc1a2434f818a0d0a1a2c43910590cee2a382848643097c0944005800a091e32e8246863b197422f42d38cba200c60a812305a50c562a1825084e3200c091827086171c649224261895e13ec269425184c2094401742efa52a12aa16ec5f70bf201e216cc5350bc90b4e7bc80090c121b0c35e86b70eed08260f58b2521724134895820922d90a163748f8884ef195c123c449103508a62d08e58843f14b428e80d0842f031410f40db8e2a1f5a002c0db000905d66d7863f1afd057e38a813b0cb214a460e82288183191430e403789f6380c26d400582be00147298175050a3692002c15f000a165c71a4005800a085c31f815f0182091c2c7857b0b4e00dc1eb8691107e21044b9897115da0f6c1ee84a70982080400682ef07e1091e06082170c7e057c3a6869e8183057c0ba876c800f166c5d44005800e085c367815f000a030412383a50b1e169c01b883725421eb433442478af6163a060c00702be0f5c4ba400582ea0014060809e800f085c31f815f02ea001c1238d7e842f057c0028d5b02be0014735800502ea0f5c6d741958866081a0afc63702ea00140af8d511b4e0f5c72c415f84ee065431b8005042e2d146b585890e9a0b64377883902be32141cc84f10b362f520afc7ab02be0c2a10bc637000a085c2c4857b0e9a2c7a10bc2d30d9a001431b83d50c8a001c1eb92a912ee2bbc292874d087a20fc10082171a72343425383230b4e1a445f785d5062a0f7417742d38c6e05d40028b031a360b4c622839909e2166c5c742d38b121b3444f88a90c060b4a13bc007032a091e292843d0fa9085e10b83d71aa1085e1eb859b16f907861eb8d38832b001431b864502ea36046fa83d71a5505d600387170bd60654003839f067a306404c8175079210720cac195000e0cf41d0809903c20cb4187869c83ff196435441e1801205d41628098832b09dc003418d82f20e2a0c5c7170e6a1a820bac717080605b63838f8682d3007c017414b888a0c7209fc5210a66034207cc7071ec101e609b833a80d3011c2a6854b086e1172023c54101fe11742258552803f30dc2a640058dce001c0048283000a157400f839f067a0a7c09080470319007e03480790e76007c07c40db800e034e004807d8e2a196429486650ef101e6003800500f20a0c069862d08da01f2069c00701b601e61af8007000a0a0c373807903c218b4069856b072901e6002800727de19e429f82830aba1b9c00485710ada3d4430f862300f2103209dc7150cb21a9a03cc38500f103ee38a85d881b719e403ec715001201f2069c2830c5a11b478e86c325a6157437380090ae2053c21a81d301a62024099847d11f20a82069c0551d6501e633d86790012034421a8077024101a600380050506002423487e500f219ec068807f0a6612ca002c00700d2036c002873b01a6)) (q (ReplayFast.packedGroup 6 0x8262df820886eb0f9c1534373800a06921b8c7010e0e0d742ff802f0d9215247c642198bbe14ac10c435d8e0e10dc212835c83df33dc31d8cf2817b02f40f7425794fa095a03cc53f1dbe01e440241a580c6001c03383b303490b6613e82a081d70b6401a84d701d60f7a1b4c54d100a1ae477d41619f1a058219fc33f01050c76024808280cf019c38286fb0639086610c85e6807700ec16d435d8b221e4216cc419098e21bc16c9528863b018c1aa416182c21542143cd61055a304210bc2170e81026e46684d880ef4fa404d808300ee135c062877c80ef4fa404d84da80cf01dc03384e100ed07be6ac897d1b59063e06180c50d090246048880f07c2325c689401b9aa6006c90e8485242d039e1538287054501de03b812f080902fe31a8b4a807f03fc01f4077817e09741278077001203fa03bc077017e039c1b9824f001223a403c40e78d8e0da42a640bf80ee3b8c1b8407781ce0e0403b80bf031e093c0f74307863a0c1a073c0e700c602fc10c896903d603521aac00703490c7632386451679063e0c7837081cf0c741b883770d8e0d5476f80e6869f033c1a7431d849e09740f7c66f03dd0636115921080c70eb41d5806309c904c62df831c81df063404c40638756018c1ae872901de0da4010843d256e04c435c86bf0d86150406486cb014a3b0a1aec74d00410c760a5920c80c723dc077824f075600841e28063024a23a407342d58b2e39820a5ca4d05aa24cc2d08e20821f165c71d40ef8756043a010c02101de052c374831d0e321e2a18ec3ab01de24fc159c00718b5067e0cf8570846b4a5478d802b05e506060c084a1092a126c81c42238b52127415941a1a252124c7ed4067834204d40334181875e124424c904a81df0eac1d683c501de0e0405f8130821f0ee41ae40ef878a060407783b925220de41558355026e07bc21b831d01df15a40c080ef055604c2077c0ef04da0494111843b0012043a111c2230e321e5c394824a81df088c0c0854b01de0aac03140ef8e32152c35c86f70d861afc1e2846f06d2049409b83ad0d9608bc07f8235095a0a2409080ef13ba279c31a89e281df16a40778382860f2d2c3218b3e84470f14111929106aa0de409b818107720aac0f78437063a088e1d683c5060e1c5c1ba806104461d3a1bac307126e0e6a183c375060e097c125437586ea04841ae437585121c841aec8f7026101861ba806083030eb40c041ef83de0d721bacb0d06e90f2e1e586190c3648121e5d1b50c2e46ea1d7d21d093e40ea1cdd2af01d10ade92f841c8437030c10d42b589ea0ada11ac423046a0ad21c1c8930b02282a1c0c8a5010604dc1bc4067886e019a1bac3750b0e15e45914375966e16047074131878a04c21aec07906e50ce631e8b3a864f066c714431d9e3e4a42183c3c5075e1c4c37b86bb06e61ae445892af0a96049447b824f086e039a129c3fb0346261a077c9d310ee15fc4394003800616e2026c52b0bc1000e18f84490cba2b7442a804d0006094c05880c501de54a494c42e5887a0b92182c82703a6103217fc51500e60c147d242658b721124129826500050bae049808f05d502e609580b8818f02fc0638342808f197418f84490f4e3a9c02342fb8e0a12f2033c06706e50bde0fb82c085df04cc09183fa845b343411684dc850f0c1c14342e58a46152c38287910812177a093c65f04b6182c7d58ea70bee049a0ddc1bb04050b763fb831f05ba16e2160cb9304022efa109c213116e16b46d2426785fa10842a540678d8e019a12bc71506b9029e1e380a684ab1b5c2b04183868a060a02cc1a100b1089629482f6842b02241c141e58da6183a071c0e303c9084e5c68aab04022eea010c13503420eac010418187560bec09b8331030102a633080a90b39077e00c80ad00a621520c8c2ed05d60c9c15f418184ae060467a84a504ae0a74021808311e6030c49d418f8d8e3b7c0f74175910e00e20b0c6c70a8615040c88374807f00fc2a5415f9eaa0a7a0a5c3c5075623dc098c0630a96007c2a68125086e0e6a08bc001252a21bc2bb402184260082073c07903220de2010cef10041019e1aa80790fd207ba031c3ab078a1b1c2a1854100c500fe222843300f21652007c3cb0581001e0ef800500ce05843208007001e039c78b8d64801f00140b08641000e019c31d8cf30296019c0b08007001210f40988641000a0f6a003c067000e05d40038067025e204a003c15f03be058432080071662165c594400780ce0584320863b03be057c0038459087a1b4c0c786ef107e1cc441b87ad247e11e410a85971c0204f400781150c6205c430885cb1d3631f2007c13d0b2e1b4c2a8853916b638bc50b8a150ac61f442b289630c6216942f985f108b600fc08b800e842b1b4c377883718d228cc51b8e4d1c160d1c4b18631007e045c112418f9dfe3c02003c0670e9a019c004826702be077c0b08641031e001c2c181610c82077c0038005246e20dc91f821517762f1c5e686670fb908562cd84ef1ca5001e0038e0a831f2cc42cd8aaa82bf057c0c7845f01cd063e033814b8b3e148c95b843d02960b4c25a929500fe0fa20afc06703be05840af8f170c76190410a818e844b1ed409e8381044a0bfc2da8787067217c429e83e483bf0c74033416180ce058423281759da6039a0b0c15f00ce) (q (ReplayFast.packedGroup 6 0x87e6fe8d8507ae34ba10dd1c10ab244120fcc2c103f20bdc6d441f388ae15420f7c1810ec2088a088c11108fe12647f94059888601620bcc24502f1063e38c81ac831b09141a485ed032e044c1e18ccf0f7505e601a8c2a82bf2ae41568af4815314fc74188050a96394408a842b006a31c40548bc1031e090c0af40a9815200d4638853f0a9610ac40281151d063944098874d254206346778347006a31c40bc8c09143639720bcca4b02f1063e0988a4b0a7e007c054802f006a201408a81af0272063c40b84b903e633bc0d181ee83e700d494e8c70831f14fc01a8c710a9610ac7418e51031e302412288471cb9063e29f801f006a02a440281390262292c0178e831ca21d34018866108220bb419a827d043e062414f40a9806a31c429f854b0856201408a8e831ca2057c1218245181200c440281231782047c29f801f0e9a02a4041818f131a0c9c6ab418f900a047c29f801f0e9a00c405480830cc206347418e510e1200d420883350e2e098a0c6c03518e214fc2a5842b100a04547418e51003e04c43a68a4b0dd2063401482f9026e04142b982830a0239744348243048a30240188333015215520c6c03518e214fc2a5842b100a04547418e51003e04c43a68a4b02720634604817982f210420c6c24502bd05e619a806f0a29057e4348e5c82a7063c110414196722b641ec8afe822346242468ff081d73cac3a040df85b60bf4062827480f723bc7b340619ea6057a00ac129073e0054075839f002a018431080df00f6061a06fc061002a0a0c1cf862101be1d1421e82e681bf15342a986b90a86111412f827680c30054030839f01be0a4407540df82220e7c00a806101de037a088c01500c209ec03d8195073e3c4c04c40df80f6165413d80df0a99018600a839f00c21b9c141812104be0cc415182ef04d103ae06f92b681773bd455c406180c20cf4957839f000a02ea06fc6b906b902ee07285bf02960632030c39f013201845f581f30715018600a80bb078e0e7c13f87350132018406f81cf01d60ba206fd285056e1c9a030c39f00c21a3a05dc39f00c2189c13d836f054d01861cf809902a604440bc8fe6802b018438c839f002a026419585e70282178a00ac39f050a018405d839f01be4a04041801502a619d206fc061255e037c19e824a81bf1c641cf879d01be0e2c14e815303e300a400a826881bf0e7c13d82a704d21bac1634061a55e01841e4839f06ea30641254061a55e037c1cf8061008642841ba824b0d120cf48f380d903e1037e9578061073e40cc1ba824b0d120cf48f380df03e3479c1f6837b01320bd410d92850c960c94906879f0f8207c4343920e86eb0e7c14243738dce28d218ac5f51d2a0a0c7b9850307f20a0c2fa86e71d2a248448f8f73153a094420b87350c1104a60988129062a1e9a19cc339161d0dc637186f50e06251c73786fd0bea0a0c5b5891f082e09421b7c2690dd6291a064cf9f019217047c043638e061c1c205404f8266013c2a8435d8d861b1c365433b803e0652190c131040e112c099855285df0a0c373801500f611147a782a30d8e291a157cc8d0c6a320a0e3c2af038e136206ec0dd1cfd0bb61b88de485bb014413440938126023c17442bf815a11041b1428999ea0e32142c2830dce20ec794815284bf00a41ac827b1e9d06560ca83a2830f4adc0c3881282c700d421e92b710260d8c782816284bb103c39c84dc849f1ad438440fb862603ea104c43d04110866291843d0bbe152c2a985e708124b7426a4209878e1c64921854a83df09ec26541a5833626320bac00503dd058619e8ac082070e94081413780560cea098c5411dbd04be1f983fc824b0f3c28f404b806a1c92019c04b006503ce04f80b081db1b0c177855081d733d449d82bf00521a4a058c805124e14fc3a28285027101e61d0848a80ef03cc176406791fa1eba02bc41b00ad018e40989e101fd00de01b8c0080af08cc3b8403f807e335c36c8d00807f1b6c36e8e1a806f00dc2c4857b156900de55b858317fd00d601a80370dca06941a9839905060e3201bc035006e0ecc93940398d1a0b2a01bc1a509d20dcc01b8a6b007100de0d28057006b0694481859f006a00dc00481a5007e1d6c1278078807f04dc09281a50dd20c843c6835307321c04076835d004a019a01bc805006b01dc097803504ba06943c6803f006e196403181310a521c5405880eb09b504c609781a507320dcc030813080ef00fc03b817506ed01de0d2803507324aec01f87050512093c1908ef30bfe1c041a9866d0d9500d60d2878d007e00dc32c839906f6018c3fd875b026e04bc382870105ba01dc276827f071200dc3f880350fb214a4286821d00c2082201ac65914fa0dd4775803480ef04bc09b807681bb3dac6fe403f807e1d340b0403f81ba097c1278137025e0dcc0318161007e1c0c62d8523043100fe21e8f8d007d0b967d3870884bf06943ad837302c20b9462d41618642092a06ec1a507321fec12f80dd02c10b761a9812f0e9e04941b78f4f05ba09ec0764161a5761c1c0b04379851a0e3212bcf230e4d019e12b806685e30bc473a4287850e39b21bbc37318b50dc631c8e56820b00bc21781050ae1095e3748353005e09ec1c640ed826e04941b840b1816203b412b42898e0e09fc1448377253e05b21bbc2890d41) (ReplayFast.packedGroup 6 0xd4c1ac835b011e005c3308f8d00a20f74404802f0272107c3c040179b82023c00b835b06b20d4c02888090272020c2dd408f815a0d641ad80bf011e144205fc0ad002e0d6c1a98805140604e408183a5106603ca056c35900a1005e1ac801700a300c429f8661015a1fa40288190802f1b04018924106b60d641a98017100a17742ed87df045a04e200bc7030062005c0d1809307fe02fa00bc35906a6009c1368ef30e061b0400b83f706b2009c0dd871706b61ba4018853f039e0ba47d280cf0e8208b200bc359004e035c3818031043a3bcc0e782211172030c00b40bf9e962162041c35b259901de0218077010502c60178ea1027100de21e8036809300c49204037806e053c1ad86e9006a02c41418394807f0c1c10140378052008c015845c8067478c1f7917e802f24ec174400f85221c5c007816d002d003e38b800f002f0a4c201400f80ea005c146800f07720fd41e4854b0c4e23e42a940178e2e101c0b680f901ea0c3c27c800901a1003e0078553001e012400b80f11026020a00bc075002e09f4007829105260d8c3f68032802f00fc01b8017001e0a4c146850b017e204c12540bf8e2e1964464833e807f00dc0148025030500de00780a10067154c0248594801f0a441498099008a04541488293006a0a3428581a901e24a0401980370a72042c2a48139182a14fc2a08621014200bc13e8279046e03441718231027e00fc28c800e807f0b8c01f815d04a202fc0ba826100b20a1413583490c2a1c8a01bd2b72501003e2858037001e09be0038c1e830309bc788818081bf056c09e84550b02037c89187db21d1083638c82188227083417d92a10256044c0ec42ed97fa18e4608417582ea1904176843882eb0bbc0ba813d1c250bbe31b863b02ea0bb609e8414817f02fc5a18b3b05cf190402c412f8a7e22d202ac0550095042613182e715da04bc10182ed15de18f4579803500e22e845688af1068e1c3c0808ae713320abc2f7810915d10bb61738e7915d90b9e13182e715e618d45778f03055e165c57442e784c60b9c101863915de2e8477480d485cf221413142b7806a0ef2131c00715e9080e58982030c020b02101c2e704060adc1768ee904c62c4431a827685db0bb458b42b7856e2aca176caf907ae2b9215bc03500e2080c58b82ed04ee0adc57242ed962e0b9c5d08ad507c22b92173c00716290a66135807084cb1c4414c40c987520322113c5fd044d030618f8264807f030401f42c9800e3232163c5cf0efd018e031854c8583091c101c2031bda0b040028cc084070b046608203255e35fa160cdef07c234a2101c69f1bdd07a61cf879c837f33a472c83d91b4d06f60de8c2518e60f8415741bd837a07a463581bf058d07a6003890518e106fe0038c71120e06fc0f48c25074e0dc20f4cc73000e31c40df8ee907b231020dfcc6b037a31bc0038c710c7a04bc62641bd855e001c6388ba1184a0f8463941bb8a7e0cea06cc0d9048a0c6416881bb037e0d9a0ddc7ab0f9206f410140d9848a1e6c0cc83410f9a06ec1b34041848a17b41a482ad097e19fc35787af0082066423b836b0596194432a80d9036a0c0c27581e927050ade2d982451135013621e874d0a4608642d78df325ba0132157c2b7000e0abc6ab42b7800a240c6ab42af8a16345c64d83d91ab10a6638980bc84e32bd41eb8b4e84c32fcc0ae8d3d15ea04f4652425d8486091443d8e3282f305e45f241298b2e2cb205ac65704e101c609480b500e22afc5658643158d04a642f812880e30abc12e8071158909760a18f030a462b2412e8ac70cba21ec21f826105324a2a12ec2b7016b02d41578885157e0b2412e40b595460b0405a425d88f20b0456282e70f960abc06d8ac704ba1fac2df8fa28583196442f87150a520b04566890d089a0b5a173cc4b05932fdc15742c18dda0abe0038acc855330543f38075054d0a265f98c2107ae2fea0bcc17919f105a6098816884db0f7446c425d800e2b341368ac504ba2b3a136c6011e06034c160425d8b362a8c1e48abd07ae2aea0eec3cf015e07740394019805a006413442519f8a0aba118c50309f212aa071c48701c61e7a0fec035027102fe05f8fc3167d02fe31b80be83f70e7c18a41f9859626e43cd41dd83ba0aa43d041d783420c2412e41a18a2a08c42234183868a09440c1419783f207f20c6c1a30725043e35e8f3080b335a473f80591b79019e38b88fe80b301646808d6907c239fa02cc10f032e075c64180590e32084473b8067182e0e7c28b4067832e35a4135884900cd016602c810f821e395a02cc115032e0f2410881d91eee09b46418d69015e305c73b8059031a39a2077ccf506a609b41cb83b9198a0a2437480ee832f2f4c2cc8e3a80b3065c64180590041065e73b8d69055a38ec73f80670f7a12ec23b88510aea39ec11586530b1a1aaa033c3c3032e125c31082110792076414d811503b6025c18987190b46305c0d08e69048a019c1b341a1835a35a40fa8db9078207ea06fc47901be3c4417e8bdf005605540d042c798de18d463442c1958e2b2415bc63515950abe1578c7a853f001c1154285a35647a416490a2841f0cbc10780d084ff04cc07f427784ee001c6fc42779bf609dc66383e11a5909de6968dfb255e0f5c6c14275855a27dc1354263876e218a111c1d107a1)))) (q (q (ReplayFast.packedGroup 6 0x2d1c01a8071111e04540018813167e04240208ab9078e198492192410fd22cb403b81a48077098c01a8071069209c45838719007e0f1c9218053022a2d1c01d8b3f04861f0a029c26304e22c1c38c803f078e00d40388243168e00ec59f83650f5e11d49218efc807f09c4583803f0c0e2d2a01cc03904e900fe01d8689007e09c41068b0680830094020404f8082042201dc243009e014c3d787a903324f0c131803b006a01c45a38271160e2ae40af82cb07860b3c18981b5092e2aba029c243006a014c038404f848600d4038872d04e22c1c0278061878e043c0c7404f84c62ae440f8b4713322d2c314804e80af04a459b4053897e0422028c11503b9013e73c8058807704540604025800e009401d8a2f0b32231201dc03b0b32013c4d283d712d500ee012804f11420f5c4534025804a263c0278025138e00d448b803b11ce0224045837d00a219fc3dc811504861f2427e403b804a013c4e38089011a021c0458035122e263c1be867f0f7a090c122819908ee29843d98a8f09a217a45414025809e00ec03083a7004a01840298089011a021c84f9155039a07241ce8056804b01843718053004a0234043808b00ca0e9c84f91d5038a02748c0838d07de08f415c91e480cb022404683a722a90186030806501262652032c061010a0f5c030c95900ca273202bc02511a2256447d80890116014433f8245022a090c2dc89ac80a706e4033808b00a6015c0418087212e3d8c01280610116014c02b8083010e425c0e2917b00e625641008867011e024e1ec8924811f0ea48ec407380ae022c02983d700ca0e9c8ec406587c224aa02bc06500ae023c0394061839a0724030408f8b4e019a032c0530106023c049809f00ca026204fc3d907c2256204cc92b07ae2492032c08701160192047c08f01270724402408f932a2734043808b07a601944a940618112021c04589cd11d626541e98953073a24741be867f0f7a09140cc8a670f661ff4030405380a6020a042c3d312a5020e012808305760af4067875681070224045914f125a13248a580670b9a4532033c9a9149e0f5c1574065874e423a012c08d00ca021c057821525d6419c03390b10cc2135c3c0802500ae25442af90a680cb021427f808300c9021604780850666111a032c0af00ce01945278597145d023ea53808380a6019c0578089010e41e483d80250e16015c039ca4f0b4228ba033c0af0cc233ac2e04065810e022c84c870b212d01864e08a9707ae262202bc99d141e0f5c4b2403b8e2200ec7cb808d010e022c1b680af1d6e014c760403b8e220234043808b00760db41df8eb71eba4c7c26481e30bc900ee027803500761c4410c403b807623ec47a83d31e2a23c201dc03b0f2a01844af80570cb2262202bc7110c7a015a01dc711097a00ea02bc31b07a900ee01d8711100a1d7411181d50396179c26382148077015c030803b12ca16044af403b80c23c0c4af89650112021c1ea803b08aa42a40e6916280c3014408a80cc80af021c045886d10b6219c1be87bd03320dac3d988811332222a027c50b009d014e3d192cc809f013c46085991451013e02784970662239c54f804f092e0c4c046808701160cf454782cd0f3211cc3298a82809f013c2858597145101463f7837c809f142c5244049867a1c5c0ff400f867a012438b815b0e6a1aa407a800f11923c3a007c04902b6003a024c049067a1c5c0908fcf0e6a20341ab86a880930124074832d067a306404c800902da0b1407c4049919249d419e815b006e012445280c3018a03d479f404982b6010c431803124ea0cf438b82a9000e0bb433b82870c7234bc1568df6806f001c02c4031813a0182015c01706a9008e018802300ca009400b83550262005c050853f0056048c01b847d05fd00de0708023002e00dc0d485ba806f14fc2a5874d006e495c2b784dc806f00dc01180a70e9a49ec93484dc806f00ac012801700ce0d52015d2a3002e14fc35a82350001009601286fd020100963ae92a3100a005c29f86e1116a105c091850b254a00c4011804f00921c440a880b108fa141a011c80502464b3200fc025004602c200bc74d006e00ac028808f003e005c374853f0eba015c37f86fd052a092c35484c7000100de029802b00a2023c00b86e90a7e00dc4c3823300ae27f43c04053805600d4079403786f202ca015c05104b2005c01580530046201401b875c80a700ac01892410cc2005c029842d0fda024c34d89e1100a17744bd81fc80570144029853f160201cc04180270056027c059828b00a2014c039855d0105027e146837e810714fc3ae8f510d7a1ba406288a5016618bc1c3811680e711ac2368f5080a7005c6e087df0a021d3404f846b1ea2370429f843109950146028814d0a7e1d34330875d0a9a112c02940518e9a2014330892700a21d74029c03105d6005c374853f0ae6260420b85011e9a3d4401bc53f130e0c1422b803680a300c417580170dd214fc0a7875d00a6020c20d802f047e01cc01a8050811f1d9c49380170a7e043c45e89870bee00c432f825b05d604dc129401f802e1ba429f801f029a226406483a907221bf411c80d6803f14fc3ae86e9003e020e21b82f30001007e1d380170dd21d7420d8987100a14fc00f8031006a0144091850b08a602c4750823b0319014601b8138802f) (q (ReplayFast.packedGroup 6 0x3082056c0071b9102ae0038e86814f001c6bb40a3800e388204fc0071cc902560038d0e8113001c6b7407f800e35ca03ec007194901e6003899080e7001c648406f800e342a036c0071d0900c6003803100de237c036406f800e011c72e406d800e015c5eb40698c72023a02cc1ef011d01360f986c8808b358473a8d71009a016402283e119f1016602b8bca809b0fb4178404591be36d2018cd071ade0f84742401f8062364400f8d131b2a2e841f08caa8063091c6c68027800a01da00fc0071b2500760478005803a4adc35c80050de6000c2cb8264803b001c00e8c5b003a058c026401d800a0074291801106a9007621e855301b610f409a8005004e007401681150366007a013c00511920d5200ec43d003a3e34190401f800e002c02382af07c233ba00ec133026a10f46e380050e0e198419080270556007a005ce871aee324473a8c2100723a12002c005087a01cc7c6800b01020e946e38813025a047c034854b0262011442a81a304f61b0c6f9824100de0a72005c035001601b44818c5a8017240c21e874d00e63e3478b8015003a149468680b5006a002c2df814b252a12bc02c803123b247ec143860523520a5c00c8f5e80b3052c00184b70536314ca94846300b2165c72e86d51cc9005601a839f002a16fc0a58f7c803b10f42a98f1712061c6c3a685bf029601cc001807900fa02ac21e8f8d024607540178709049e097c12480b705aa0a6c00e86811f4d01f6039890308c63bcc072822b03aa0b9203cc0731fc500e62f6826b0f5e0664122803880e7198448187030432001c32e8d71000e240c00180350cc21c0c10c86590dfe10f43a682d50b2e316c60481bd1496371c122801501120c646d54045887a01fc29384b4803b03940c48045003a00d41498463003e068c7c84071838e13d474f404b9602012a035c28119f5015e2cc8002808f165c001c0030a16011c9a940538b0e023a028c63d011d011e4818002807b1ee43d584bf04d6090c0284003800e28ac00180471c8a00f41868e32807b014c6a580570079018619b81a11f61015e0238e4500d61c5c02b81e91809015e001806b008e39141e48e410e2e19643848d4b144a0ab402b8c6501de0e5c7ab40578bda1c5c122804103f2253c13a4047808e38cc2248003008e38cc51580ed008e20b4719404780a6190c01a808f18ca011c602825d1a96390444d85b2808f014c00183cf015e198402382e9066236841eb8d4a808f190c04780950d1228ac00181d719ea18b494a84dd09461e0201ec3e119c5000e02b800700e639145db8071007a000c03080471c660364602816300ef190c047407380a600f400180611f3e4e44a11803c80e300d40018061000e236c6324057800e01840018311145601f201ec0570006018400388db1b41000e01e805715fa014c00183d915ad000e01e800700c23c54001403d80c200d40ad803d011e01b602682bf030d00f603c8057007a01ae6d080711a9500f604f80a7023201842e387bf0b16191405681f70e560c8c37781e51f2a3e4c17a8839106e20fc1a5834d0a1e1eb439888ad02ee05c401e806b00da07b40e081a70ede1dcc993934500e6028c03b814708a20fac2d886ac815b018402b8d991332191c6cf40a7806a01e40038c64813f01e40038bb680f301e404f82471761027e03c809f0c722eca04fcf0300c101e603c80611e063c5402983d919ba18f431c8ce11332336a03cc06100f2046402b8f031b36050c4818d8901be32b203cc03500c201e44cc82b118ba18e462f4079806a318c01a80610e221bcc36f863d18bd018602b8b8900c2166c5bb807187ae014a030c4e300af142c02b8005014d015e0538057078e316c030833700f201c401d406198b6015c2098e4518b61c6402b83c7006a029c33080611c661c2435e8635002e23641048f7b00b1015e04f8e45180a2edc01a8c651a96316c4cc8e33048a12fc3d787a903324f0c02b409f98b6013404786891456029c04f81fb0159027e04f808e815b190c71940a7800e142c671805307c2352a026c04d102502861ec8dae813f18f43238058813b123c04740958c6a0b9a049cd771ae6199c6b7408f8126240c0474093811e024c77480948127023c28580931bea330c1ec8d808127024c04a808f174209dc31a82c081331adc96a40938a16023e003821f011e2e8c2cc8ddc811f023c6f285971bb9023e46f85b6811b155c26f408b811a022c6c7408d8a1600da007c3b7001d022e0f08e1c811306f472e8c09010f07e415740858bea07ec0138f7a80ab08cc02a82dd0a9d009601280e2810700941944077804a2382039c02506a101c61cf800e80cf17f47474065868e286a02bce41055a0f0c0db82ce80a7001c724850b1b46014c00389031c91014e67283d31a99013e20f84270c6500fe37192b88077015c001c025007609c45838b47006a01c4447800301962ae40298b3f009e00fa029c271160e00ec00183c90e3206b435e87f6807f00d40388271160e00ec00180cb15722d1c05d836702121ebc0cc866b0595000e1318aaf00762d1c01a8071007e2ae40af8b4f00061ebc3d4819908ee4f0c75683c300b206dc326836b167d000e0018035053100fe3308271160e0f1c0018aaf00761c641049241261a2cb40cd8ecb03ea077c03b4003955e00ec1388b070e32) (ReplayFast.packedGroup 6 0x56008803500c5004600e806d0022005c022804a802300843308017002203bc00a4011802e00040888023000e00d402382af002200c2011ce8d0109008600b800513c200561cf811105061b9c000806d07920054105812b02924b340ec4017822200d4000802111aa001400b86e702c20a0c261801900ce0dba00bc1110cb23f3c40686790cf6083c0364011837a03cc05a80410071002604585ab0451000629f939b002200040048e83000e008c01a80bf022e201408a80168003004401880250022008c7418007000a01dc13780b10a7e152c000804907b202ca012c03500223a0c003800500ee002429f88050a960454000806505920124016807280470044011806c802f21a40184011900a14fc00486e11166067c0a180090dc222cc766812e80133a0c01a8903100a1ba429f806d024604cc002800900221d7421b8169034609ec0a680d3070a24840b74011800e201408a806d0062005c0028011254600ec29f8063021e01dc1228a7110d2144c3d88121023e207c398817302ee016c01282af0402035a012c2450bda09d40fc805d09d60092031c0c101a20322008c003100a01b409180110b2e02a2008c3c90eba084400884cf259a076a016c0bf07b20322013c027240d007600e849700590076195850b00de079c031801d0a1601bc1fc85050a0201b4310828f0c5901be312806c803b0074285833d01ca0a7c32e850b00de0c2c036406f8d7a04747bf401d8a160072031cfa100d9015602a918d026e3fda02ac14702723fca016c50b00d9009e905859322ad004e2248001004e112c031800d001200b400984f9062e1cca016c001004e112c031800d0dbe01fc94b800912a2128c1588101254a008c19082b50dfa015416c4013804e112c031800d00120c5c00080270896018c00686df001218bc009802d1ea208e2031c00d00021b7c004853f01fe25447624027800a009c27b8001001a1b7c94b85c0804f112c000800d0dbe0024013841712a2173c29f88050202041492b86fd12261d0a013c001001a1b7c94b80270a160ac410b402780c6000400686df004e000474b800c804f25b4000800d0dbe4a5c013802a80c7018c000800d0dbe01fc00184c700dd01fe773807480df01bc03f81372316164c89a407f9fbe164c7fa40638002003436f9297004e133422581ab0052041c031406f9ff604dc8c8402b842601dc0cb402780020ac400640018892001c0138005000200d41648007085600ac084800701f2001c035c3490d5e00c2025c06f01560f8403f402b899e012c0158f6900d900ae26784cd086e003403a806b0bfa09f412682a30ce20adc0158f7a80d7133c2668001006a001c164842b00fe0d2401886af048606441e7806c809700040028449000e011c081400180da112c004800d000209f4009c437040d0006050800d00021ae4361853f1df1000600482470142004c27a841712a24a0c01192a3098e01d4000804b086a0a82009c0a1001a18b427c867b0d2e1a549fb8709248a0034170800907620da49508f730026048c0e8803b00ea055403540a1801a0024254844509460b4c036819525423b1413e82270d6a18b434c86970d2a0a9492282b680d70adc0f5401d800a0532006c00d000a053a006c01d0a4a0074123800d06f60c4403a806b01420dec16140a180d20dec0c5401d8a1602842248005001e00341ec87ce801f36ec0348db2801b02840078903089233dc00e800c801f2e84285800e80d70edc074400f848e003c0358cb0801f00342928068801b028409e890319d233fc681870f0202022c2d3850906222b6c007857d196600344058811247e13043ee8eb5099a253a050c027000a02840288449120633ca050c005089201dc028850b014239aa09ec005029e236c294814f0a164a2c0a180cd252e1b8c0be890f24aa05440458163027a340c0af8b44827b04f41ec8ada827b022c92a810b02ba04f467f8077089233ca0b1cb031966057e085813d02bb448c09b8fda82a3053c28592970dc6014403484490769053e224814d806e01a4003408f88a2023a0a5c47b011d051e242808e827f120c0474139893e023a09bc48d011d04d624d808e825b1224047412988fe023a090c499011d047e24a808e8217160404740db88aa023a065c579011d00fe01f82c6808b001404780db008901b602b806d01960acc303810a80db091c0364111800a023c01b82470c72001a046c08d0c2e0442046c08d107a156491441118c32086a07dc111011d006e255801b011d025e0c0808e803b18e400e4061848a21a4538842b0f5e08940cc809701f60b42010c061023e00841e383370e2e196c090819d0826000427988d91ea1048603082b2823f1c5c19b8480817702ec08cc047055d03461eb807281770f5c04fc047013d022602380d080db001404780458c86001a018c031017601b41eb8088800f001c022400b800e002a00ac0070029024e00380928077001c01d4117800e05e2087c0070511042e003817a81bb001c06e40a9800e02a2084c0071e0d040e003841081f3001c1c740f3800e2912077c0071521038e00389c881c3001c55040df800e2a6a06cc0071a79035e0038d2081a3001c6d540cb800e2f62064c007189103060038c38817f001c61540bb800e370a05bc007196d02d60038c088167001c5fd40b1800e))) (q (ReplayFast.packedGroup 6 0x152a004c00300961ae4009854a8007001402480410e06003c00180430016005c004400b801e000c0218001005d0026001800f000e000403081570092010400d831d018603147648683003200aa001c02700c20004007804902620024001873d002201cc03780530b42413409c92308013009c02080490e0627840068009001e002c01180551d8a0c8400a4027801a0024000800f0016012401180410e0601c44f08ec50642004c00a80fa801b000404b8131001900462cb80788017012402080010022003c03e800b012d001e1498006804b06240034023808e001a00fc29b000d007600080112502004c04b4019808a3282008c007003a011402580490006165c039400f8062001a005c049007a010c940807680131c0c71f4007800a0184000800700120094014801f009e3d64005803f0072032c0c9400b80a2002a003c001001200940148bdf000e003c019812d1e5d003e0048025001e0a44027827300120094001802917be0062007c00b000e0164014871f05be07ac008400b80da013c0058029000200840078cff19aa009c676400f80da00a400783d90046387c013c0cb01b64802007c3d91cf9002e02c802900da003a004c00100c2013c0038029000616fc005807f001248342e991868017018402c802d0006002c0308509004e013c03685bf00be018c03985a10afa4832016c63500cd002e09a802900163c440a39200801714240038029001647e48c2814b24020b6c4108503241a17847a485d10045002e28480070052027409f91f705b620842f0813f23ee140c28091fb1eca1734011400780da013c0168057000e00143a04007809e00b402b80070052002c04b82db01e20c7400d400b8052013c003804d005a015c2e1803d00c2055c036807b0e061c14005872709ba018427d802b051a0a4440a402d80761ae4003804f005201b40168005012e4a84041402d80761ae40c24019809e018401483cb0b2e01fa005c00b005201b4072400b805a0184003804f00b200a4036803500ca00dc07b80752a3a170c005802b05b6029404080190545002e01a805d00160562032c061000e016401a806503e2056401a8059005a00ec35c87e104d208bc0c282a480cb00b401d86b9030a0a9a016c04f00520214030806d00d60814078802c80b301343818099007500ae032806f011a2fb2006c00d00b1005600a802a801f00540074085802a35b2041c015042d01fe00a81be80fb005407540078b9e001a03dc01502a501e600a814080ef005403d4075802a031a039c015017901be00a809080db1acc003406b802a499a034c0cd000d019e00a82c280cb00540c54063802a0352030c903000d017e00a867c80bb00540bf405b85ae001a02bc0151e55013e9458006809b1bec003404b8de6001a024c711000d011e3788006808b1b7c00340418e1e001a01fc0151b4d007e00a801e807b005410e403b8df2001a01cc0151b7d00de00a834e80630eec003402d802a0882013c0070d66173c00a800724e602043b5872709f6033c0628205007e13741a14025800e240c00a8027004a0352013c007005a173c04092730ed6240c393825709f60314001871f007e009c0e1810c805f1c0c0e3402da41200b409691fe805b0084014d273000d009600380252062056c2e78145222e059c9044025800e00948c1815b241205940b5911721ca000448187da804b001c945801502b623ba011c0070046091c729806905623962011c0351cc6008c03b8e528047008c0de8e6314a2112407680251216302c3068e5f0486021a012c0151b5a294418c81271815008e02b8bc2804300047888266803b0e9c003401780ea03d404d40158a16001a008c0770671002e01481f101cd001e123806d002a002c003801107ae0462005c09f000f005c00e80210162037c1af800700620104030800a804300741eb8010803b034c00280f9000d005e0028017000e000433080af0172071c01d801d01b2042c010800501f1007600280b90076000400883d70146042c33080af038e005c00e80219f1e06c200ec01107ae01140554011800a005c0088001003e02b406b801d004602e401e803b0fea042c0104023803a004406b8349015a000400f8005002e001c0598113048a00ec1b0810b0f521eb4010c2550005005e00b80bb003b00440444017804a153403680170042008c00880ad00020f4c04a813302460384227800501ba089c373802f05060072012c00100da008405180e1002202b400a80230692113c0038539004a045413f826b097210041e98037044e0252012c06d024a005a010c02300da113c0088001000a0f5c071801f07c2036c05b8021006d008e01280230002036401b800501b500960088354804701b403c844f0043089c190401d815e150421b85fb0852013c11281d6802f113c000801d014e036400280db006e009400b86c31421005e00e8015000e005c12280a70002036400280db006e113c2898021109e008c00140258022035c1ec807c8047004406b800101b20c041ec866306e601f2010c00700da005c00a82450a26213c00e884b014e001400080d90042044c01d85c701b600dc0478079035e017c35e86c50d6e074c026803101fa10ac35788690696046c04183e30602198c09d80928043046400ec017000a00540038245025201aa00bc011021d) (q (ReplayFast.packedGroup 1 0x402586b9008a1534010874b0012025c012801f000e3e7406180c51d923cfc342802a801701cc005800900b5002e00280730006012c03486b9003a) (ReplayFast.packedGroup 0 0xc2001400585c70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39129 : (runProg 6 (evenMask 217) (s39129,get4 s39129 0) p39129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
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
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h79 h84 h93 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s39129 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,Z6799,(R u1 Z5 1)⟩,⟨Z777,Z4604,(R (R Z7750 u28 28) u108 108),Z777⟩,⟨(R Z1653 u95 95),Z5283,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2560,(R Z5790 u109 109),Z2560,Z2560⟩⟩,⟨⟨(R u84 Z187 84),Z4027,(R Z6942 u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z950 84),(R Z4712 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,Z5409,Z1822,Z1822⟩,⟨(R Z2874 u117 117),(R Z5869 u117 117),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,Z7203,(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z4832,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z5501,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),Z6244,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z578,(R (R Z4406 u93 93) u117 117),(R Z7447 u28 28),Z578⟩,⟨(R Z1365 u28 28),(R Z4977 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2251,Z5593,Z2251,Z2251⟩,⟨Z3489,Z6604,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,Z6828,(R u65 Z27 65)⟩,⟨(R Z809 u79 79),(R (R Z4636 u109 109) u117 117),Z7822,(R Z809 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5312 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z5816 u127 127),Z2655,Z2655⟩⟩,⟨⟨(R Z270 u38 38),(R Z4067 u93 93),(R (R Z6997 u28 28) u108 108),(R Z270 u38 38)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4732 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u52 Z1838 52),(R (R Z5427 u93 93) u117 117),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2926 u116 116),Z6008,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z472,(R Z4313 u93 93),Z7273,Z472⟩,⟨(R Z1205 u20 20),Z4873,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2062,(R Z5519 u93 93),Z2062,Z2062⟩,⟨Z3319,Z6320,Z3319,Z3319⟩⟩,⟨⟨Z620,(R Z4437 u109 109),Z7506,Z620⟩,⟨Z1426,Z4999,Z1426,Z1426⟩,⟨Z2402,(R Z5630 u109 109),Z2402,Z2402⟩,⟨Z3546,Z6688,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z6865 u108 108),(R u1 Z44 1)⟩,⟨Z859,(R Z4660 u117 117),Z859,Z859⟩,⟨(R u102 Z1751 102),Z5345,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2677 52),(R (R Z5833 u109 109) u117 117),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4115,Z7039,(R u71 Z319 71)⟩,⟨Z1076,Z4790,Z1076,Z1076⟩,⟨(R Z1895 u38 38),Z5448,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2960 121),Z6080,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z515,Z4352,Z7325,Z515⟩,⟨Z1228,(R Z4893 u127 127),Z1228,Z1228⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5559 u93 93) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3372,Z6404,Z3372,Z3372⟩⟩,⟨⟨(R Z673 u30 30),Z4459,(R Z7614 u108 108),(R Z673 u30 30)⟩,⟨(R u31 Z1461 31),Z5040,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5647 u117 117),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3606,(R Z6738 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,Z6906,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),Z4687,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1793,(R (R Z5393 u109 109) u117 117),Z1793,Z1793⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5850,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4240 u117 117),Z7107,(R u7 Z341 7)⟩,⟨Z1119,(R Z4812 u127 127),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z5485 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),Z6168,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z550,(R Z4376 u93 93),Z7378,Z550⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4951 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2210,(R Z5575 u93 93),Z2210,Z2210⟩,⟨Z3425,(R Z6480 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z4495,Z7677,(R u7 Z707 7)⟩,⟨(R u31 Z1566 31),Z5216,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5687,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3663,Z6766,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z6806,(R u1 Z15 1)⟩,⟨Z783,Z4614,(R (R Z7759 u28 28) u108 108),Z783⟩,⟨(R Z1657 u95 95),Z5296,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z5795 u109 109) u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4038,Z6964,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z4719 u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1826 52),(R Z5413 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2878,Z5956,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4292,Z7224,(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z4837 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R (R Z5505 u117 117) u127 127),Z2030,Z2030⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6264,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z586,(R Z4411 u93 93),Z7461,Z586⟩,⟨Z1387,(R Z4983 u109 109),Z1387,Z1387⟩,⟨Z2261,(R Z5617 u109 109),Z2261,Z2261⟩,⟨Z3501,Z6628,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z6838,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4643 u109 109),(R Z7829 u108 108),(R u1 Z823 1)⟩,⟨Z1706,Z5324,Z1706,Z1706⟩,⟨(R Z2660 u116 116),(R Z5821 u109 109),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4072,(R Z7018 u108 108),(R u102 Z289 102)⟩,⟨Z1023,Z4744,Z1023,Z1023⟩,⟨Z1857,Z5431,Z1857,Z1857⟩,⟨(R Z2930 u116 116),Z6028,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z478,Z4318,(R Z7283 u108 108),Z478⟩,⟨Z1212,(R Z4877 u109 109),Z1212,Z1212⟩,⟨(R u102 Z2070 102),(R Z5526 u93 93),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3325,(R Z6336 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4443,(R Z7528 u28 28),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1430,Z5023,Z1430,Z1430⟩,⟨Z2409,Z5635,Z2409,Z2409⟩,⟨Z3563,Z6714,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z6871,(R u65 Z65 65)⟩,⟨(R Z885 u20 20),Z4667,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5350,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R (R Z5837 u109 109) u127 127),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4192,(R Z7049 u108 108),(R u71 Z326 71)⟩,⟨Z1088,Z4794,Z1088,Z1088⟩,⟨(R u102 Z1954 102),Z5452,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6104,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z522,Z4358,Z7336,Z522⟩,⟨(R u57 Z1242 57),(R (R Z4900 u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2171 106),(R (R Z5563 u93 93) u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3380,Z6424,Z3380,Z3380⟩⟩,⟨⟨Z683,Z4464,Z7631,Z683⟩,⟨(R u126 Z1542 126),Z5044,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u46 Z2456 46),(R Z5652 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3615,Z6745,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,(R Z3996 u93 93),(R Z6913 u108 108),Z141⟩,⟨Z915,(R Z4692 u127 127),Z915,Z915⟩,⟨Z1799,Z5397,Z1799,Z1799⟩,⟨Z2828,Z5855,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R Z7154 u108 108),(R u71 Z361 71)⟩,⟨Z1126,(R (R Z4818 u93 93) u109 109),Z1126,Z1126⟩,⟨(R u7 Z1992 7),Z5489,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),Z6184,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z557,(R (R Z4390 u93 93) u109 109),Z7387,Z557⟩,⟨Z1322,Z4960,Z1322,Z1322⟩,⟨Z2232,(R Z5579 u93 93),Z2232,Z2232⟩,⟨Z3433,Z6504,Z3433,Z3433⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4506,(R Z7696 u28 28),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u31 Z1578 31),(R Z5222 u93 93),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨Z2507,Z5693,Z2507,Z2507⟩,⟨Z3689,(R Z6775 u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R Z6814 u108 108),(R u65 Z19 65)⟩,⟨Z800,(R Z4620 u127 127),(R Z7767 u28 28),Z800⟩,⟨(R u1 Z1666 1),Z5301,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5801 u127 127),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4042,Z6975,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),Z4724,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u52 Z1830 52),(R Z5417 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2897 52),Z5972,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4300 u117 117),(R Z7244 u108 108),(R u65 Z428 65)⟩,⟨(R Z1177 u95 95),Z4844,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2052 u38 38),(R Z5509 u93 93),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3302 126),(R Z6280 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4416 u93 93),Z7471,(R Z596 u108 108)⟩,⟨Z1391,(R Z4987 u117 117),Z1391,Z1391⟩,⟨(R u46 Z2304 46),Z5622,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3519,Z6644,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3840,(R Z6843 u28 28),Z35⟩,⟨(R u65 Z843 65),(R (R Z4648 u109 109) u127 127),(R Z7843 u108 108),(R u65 Z843 65)⟩,⟨(R u102 Z1739 102),(R (R Z5332 u93 93) u109 109),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2664 u116 116),(R Z5825 u109 109),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z294,(R Z4092 u109 109),Z7024,Z294⟩,⟨Z1046,(R Z4750 u127 127),Z1046,Z1046⟩,⟨(R (R Z1868 u108 108) u116 116),Z5437,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z2947 57),Z6044,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,Z4334,Z7295,Z483⟩,⟨(R u84 Z1219 84),Z4883,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2074,(R (R Z5531 u93 93) u127 127),Z2074,Z2074⟩,⟨Z3337,Z6356,Z3337,Z3337⟩⟩,⟨⟨Z653,Z4450,Z7571,Z653⟩,⟨(R u84 Z1434 84),(R Z5030 u109 109),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2418,(R Z5639 u117 117),Z2418,Z2418⟩,⟨Z3569,Z6719,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z6882,(R u65 Z69 65)⟩,⟨(R u84 Z894 84),(R Z4672 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1767,(R Z5359 u117 117),Z1767,Z1767⟩,⟨(R (R Z2741 u54 54) u61 61),Z5841,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4203,Z7057,(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4799 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1969 102),Z5476,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3021 57),Z6120,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4366 u127 127),Z7342,(R Z540 u79 79)⟩,⟨(R u57 Z1253 57),(R Z4923 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5567 u93 93),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3386,Z6440,Z3386,Z3386⟩⟩,⟨⟨Z690,Z4478,(R Z7639 u108 108),Z690⟩,⟨(R Z1547 u93 93),Z5048,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2463,Z5678,Z2463,Z2463⟩,⟨Z3620,Z6752,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z163,Z4002,Z6921,Z163⟩,⟨(R Z940 u20 20),Z4699,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1814,Z5401,Z1814,Z1814⟩,⟨Z2839,Z5860,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z365 71),Z4255,Z7181,(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R (R Z4822 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5493 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3104,Z6208,Z3104,Z3104⟩⟩,⟨⟨(R Z569 u28 28),(R Z4397 u93 93),Z7396,(R Z569 u28 28)⟩,⟨(R Z1336 u122 122),(R Z4966 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2238 u108 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3446,(R Z6520 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4592 u109 109),Z7724,(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5231 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z5699,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3696,Z6785,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R Z6819 u28 28),(R u65 Z23 65)⟩,⟨(R Z805 u79 79),(R Z4628 u109 109),Z7800,(R Z805 u79 79)⟩,⟨(R u65 Z1692 65),(R Z5307 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2620 52),Z5808,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z259,Z4056,Z6981,Z259⟩,⟨(R u84 Z1010 84),(R Z4728 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u52 Z1834 52),(R (R Z5423 u93 93) u109 109),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2914,Z5988,Z2914,Z2914⟩⟩,⟨⟨Z452,Z4308,(R (R Z7253 u28 28) u108 108),Z452⟩,⟨Z1197,(R Z4868 u109 109),Z1197,Z1197⟩,⟨(R u102 Z2057 102),(R Z5515 u93 93),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z3306 126),Z6300,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z606,Z4422,Z7489,Z606⟩,⟨(R u84 Z1422 84),Z4993,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5626 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3527,Z6664,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,Z6858,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z4652,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1744 102),(R Z5338 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2669 52),(R Z5829 u109 109),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4104,(R Z7031 u108 108),(R u7 Z315 7)⟩,⟨(R Z1072 u117 117),Z4782,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1885,(R Z5442 u127 127),Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6060,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z487,Z4346,Z7308,Z487⟩,⟨Z1224,(R Z4888 u127 127),Z1224,Z1224⟩,⟨Z2083,(R Z5554 u93 93),Z2083,Z2083⟩,⟨Z3353,Z6380,Z3353,Z3353⟩⟩,⟨⟨Z663,(R Z4455 u117 117),(R Z7594 u28 28),Z663⟩,⟨Z1439,(R (R Z5035 u109 109) u127 127),Z1439,Z1439⟩,⟨Z2427,(R Z5643 u117 117),Z2427,Z2427⟩,⟨Z3591,(R Z6727 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3976,(R Z6897 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R Z4680 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1787,Z5383,Z1787,Z1787⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z5846 u127 127),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4228,Z7075,(R u7 Z337 7)⟩,⟨Z1107,Z4806,Z1107,Z1107⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5480 u127 127),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3032 57),Z6144,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4371 u93 93),(R (R Z7358 u28 28) u108 108),(R Z545 u79 79)⟩,⟨(R u121 Z1276 121),(R Z4944 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R (R Z5571 u93 93) u127 127),Z2196,Z2196⟩,⟨Z3413,Z6464,Z3413,Z3413⟩⟩,⟨⟨(R Z701 u110 110),Z4488,(R Z7649 u28 28),(R Z701 u110 110)⟩,⟨(R u31 Z1560 31),Z5054,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2489,(R Z5682 u109 109),Z2489,Z2489⟩,⟨Z3645,Z6758,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4018 u109 109),Z6929,(R u84 Z181 84)⟩,⟨(R u84 Z944 84),Z4704,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1818,Z5405,Z1818,Z1818⟩,⟨Z2857,(R (R Z5865 u117 117) u127 127),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z369 71),Z4262,(R Z7192 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z4826,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5497,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6224,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z573,(R Z4402 u93 93),(R Z7430 u108 108),Z573⟩,⟨(R Z1340 u122 122),(R Z4972 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2247,Z5589,Z2247,Z2247⟩,⟨Z3470,(R Z6548 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z771,Z4598,(R (R Z7744 u28 28) u108 108),Z771⟩,⟨Z1649,(R Z5243 u117 117),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z5705,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,(R Z6789 u108 108),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z6800,(R u1 Z6 1)⟩,⟨Z779,(R Z4608 u117 117),(R Z7751 u28 28),Z779⟩,⟨(R Z1654 u95 95),(R Z5284 u127 127),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u52 Z2564 52),(R Z5791 u109 109),(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨Z189,Z4028,Z6947,Z189⟩,⟨(R u84 Z952 84),(R Z4715 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1823,Z5410,Z1823,Z1823⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z5870 u117 117) u127 127),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4282 u109 109),Z7204,(R u1 Z398 1)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z4833,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u71 Z2022 71),(R Z5502 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3201 126),Z6248,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z580,(R (R Z4407 u93 93) u117 117),(R Z7448 u28 28),Z580⟩,⟨Z1369,(R (R Z4978 u93 93) u127 127),Z1369,Z1369⟩,⟨Z2252,Z5595,Z2252,Z2252⟩,⟨Z3491,Z6612,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R Z6829 u28 28),(R u65 Z28 65)⟩,⟨Z811,(R Z4640 u109 109),(R Z7823 u108 108),Z811⟩,⟨(R u65 Z1701 65),Z5314,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R Z5817 u109 109),Z2656,Z2656⟩⟩,⟨⟨(R Z271 u38 38),(R Z4068 u93 93),(R Z7000 u28 28),(R Z271 u38 38)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4735,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1845,(R Z5428 u93 93),Z1845,Z1845⟩,⟨(R Z2927 u116 116),Z6012,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4314 u93 93),(R Z7274 u108 108),(R u106 Z473 106)⟩,⟨Z1206,Z4874,Z1206,Z1206⟩,⟨(R u102 Z2067 102),(R (R Z5520 u93 93) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3321,Z6324,Z3321,Z3321⟩⟩,⟨⟨Z621,(R Z4438 u109 109),(R Z7508 u108 108),Z621⟩,⟨Z1427,Z5000,Z1427,Z1427⟩,⟨Z2404,(R (R Z5631 u109 109) u127 127),Z2404,Z2404⟩,⟨Z3547,(R Z6692 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,Z6866,(R u65 Z62 65)⟩,⟨Z864,Z4664,Z864,Z864⟩,⟨(R u106 Z1752 106),Z5346,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2678 52),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4116,Z7041,(R u71 Z321 71)⟩,⟨Z1077,(R Z4791 u109 109),Z1077,Z1077⟩,⟨Z1897,Z5449,Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6084,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z517,(R Z4354 u117 117),(R Z7328 u108 108),Z517⟩,⟨Z1232,Z4895,Z1232,Z1232⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5560 u93 93) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3373,Z6408,Z3373,Z3373⟩⟩,⟨⟨Z679,Z4460,Z7615,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5041 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5648 u117 117),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3608,Z6741,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3992,(R Z6907 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,Z4688,Z908,Z908⟩,⟨Z1794,(R Z5394 u109 109),Z1794,Z1794⟩,⟨Z2825,(R Z5851 u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4244,(R Z7114 u108 108),(R u7 Z342 7)⟩,⟨Z1123,(R Z4813 u93 93),Z1123,Z1123⟩,⟨(R u7 Z1986 7),(R Z5486 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z6172,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z551,(R Z4386 u93 93),(R Z7379 u108 108),Z551⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4952 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2212,(R (R Z5576 u93 93) u127 127),Z2212,Z2212⟩,⟨Z3427,Z6484,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),Z4496,(R Z7690 u28 28),(R u7 Z710 7)⟩,⟨(R u31 Z1568 31),(R Z5218 u117 117),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5690,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3666,(R Z6769 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R Z6808 u28 28),(R u1 Z16 1)⟩,⟨Z796,Z4616,(R Z7760 u28 28),Z796⟩,⟨Z1658,(R Z5297 u127 127),Z1658,Z1658⟩,⟨(R (R Z2608 u116 116) u122 122),Z5796,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4039,(R Z6967 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4720 u117 117) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1827,(R (R Z5414 u117 117) u127 127),Z1827,Z1827⟩,⟨(R u52 Z2884 52),Z5960,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4295,Z7227,(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z4840,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z5506,Z2047,Z2047⟩,⟨(R u31 Z3231 31),Z6268,(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z589,(R Z4412 u93 93),Z7468,Z589⟩,⟨(R Z1388 u95 95),Z4984,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2262,Z5618,Z2262,Z2262⟩,⟨Z3503,Z6632,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R Z6840 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R Z4644 u109 109),Z7831,(R u1 Z825 1)⟩,⟨Z1712,Z5325,Z1712,Z1712⟩,⟨(R Z2661 u116 116),(R (R Z5822 u109 109) u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),Z4074,Z7021,(R u102 Z291 102)⟩,⟨Z1025,Z4745,Z1025,Z1025⟩,⟨(R (R Z1865 u108 108) u116 116),Z5434,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z2939 57),Z6032,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 Z479 106),Z4319,(R Z7287 u108 108),(R u106 Z479 106)⟩,⟨(R u84 Z1213 84),(R Z4880 u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2071 102),(R Z5527 u93 93),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3326,Z6340,Z3326,Z3326⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4444,(R Z7530 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨(R u84 Z1431 84),Z5026,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2413,Z5636,Z2413,Z2413⟩,⟨Z3564,Z6715,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z6874 u108 108),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),Z4668,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5354,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z5838,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4196,Z7050,(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4796,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R Z5453 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3018,Z6108,Z3018,Z3018⟩⟩,⟨⟨Z523,Z4360,Z7338,Z523⟩,⟨(R u57 Z1244 57),Z4901,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5564 u93 93) u109 109),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3382,Z6428,Z3382,Z3382⟩⟩,⟨⟨Z684,(R Z4466 u127 127),(R Z7633 u28 28),Z684⟩,⟨(R u126 Z1544 126),Z5045,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2458 46),Z5673,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3616,Z6748,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z156,Z3998,Z6917,Z156⟩,⟨Z917,(R Z4695 u117 117),Z917,Z917⟩,⟨Z1805,Z5398,Z1805,Z1805⟩,⟨Z2830,(R Z5856 u127 127),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),(R Z4251 u127 127),Z7155,(R u71 Z362 71)⟩,⟨Z1127,(R Z4819 u93 93),Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R Z5490 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3069 u127 127),Z6188,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z559,(R (R Z4391 u93 93) u109 109),(R Z7388 u108 108),Z559⟩,⟨Z1326,Z4961,Z1326,Z1326⟩,⟨Z2233,(R (R Z5580 u93 93) u127 127),Z2233,Z2233⟩,⟨Z3437,Z6508,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),Z4508,(R Z7714 u108 108),(R u7 Z720 7)⟩,⟨(R u31 Z1579 31),(R Z5223 u93 93),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u57 Z2509 57),Z5695,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,Z6776,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,Z6815,(R u65 Z20 65)⟩,⟨Z802,(R Z4624 u109 109),Z7797,Z802⟩,⟨(R u1 Z1672 1),(R Z5302 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z5802,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4044,Z6976,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4725 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1831,(R Z5418 u93 93),Z1831,Z1831⟩,⟨(R (R Z2902 u54 54) u64 64),Z5976,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4304,(R Z7249 u28 28),(R u65 Z431 65)⟩,⟨Z1182,(R Z4845 u117 117),Z1182,Z1182⟩,⟨(R Z2053 u38 38),(R Z5512 u93 93),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3303 126),Z6284,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4418 u93 93) u127 127),(R Z7475 u108 108),(R Z597 u108 108)⟩,⟨(R Z1392 u95 95),Z4988,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2310,Z5623,Z2310,Z2310⟩,⟨Z3521,Z6652,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R (R Z6844 u28 28) u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z4649,(R Z7845 u108 108),(R u65 Z845 65)⟩,⟨(R u106 Z1740 106),(R Z5333 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2665,(R Z5826 u109 109),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z4096,Z7026,(R u7 Z304 7)⟩,⟨Z1047,Z4772,Z1047,Z1047⟩,⟨(R (R Z1869 u108 108) u116 116),Z5438,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6048,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4338 u109 109),Z7296,(R u106 Z484 106)⟩,⟨(R u84 Z1220 84),(R Z4885 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2075,(R (R Z5551 u93 93) u109 109),Z2075,Z2075⟩,⟨Z3341,Z6360,Z3341,Z3341⟩⟩,⟨⟨Z654,Z4451,Z7577,Z654⟩,⟨(R u84 Z1435 84),(R Z5031 u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2423,Z5640,Z2423,Z2423⟩,⟨Z3570,(R Z6721 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,Z6884,(R u65 Z70 65)⟩,⟨Z897,Z4674,Z897,Z897⟩,⟨Z1770,Z5360,Z1770,Z1770⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5842 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4206,(R Z7064 u108 108),Z334⟩,⟨Z1103,Z4800,Z1103,Z1103⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5477 u117 117),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z3022 57),Z6124,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4367 u127 127),(R Z7349 u108 108),(R Z541 u79 79)⟩,⟨(R u121 Z1265 121),(R Z4938 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5568 u93 93) u117 117),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3388,Z6448,Z3388,Z3388⟩⟩,⟨⟨Z692,Z4480,Z7642,Z692⟩,⟨(R u31 Z1554 31),Z5049,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2472,(R Z5679 u127 127),Z2472,Z2472⟩,⟨Z3633,Z6753,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4004,Z6925,(R Z164 u20 20)⟩,⟨(R Z941 u20 20),Z4700,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1815,(R Z5402 u127 127),Z1815,Z1815⟩,⟨Z2842,(R Z5861 u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z366 71),Z4256,(R Z7184 u108 108),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z4823 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z5494,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6212,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4399 u93 93),(R Z7419 u108 108),(R Z570 u28 28)⟩,⟨(R Z1337 u122 122),(R Z4967 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2239 u108 108),(R Z5584 u93 93),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3447,Z6524,Z3447,Z3447⟩⟩,⟨⟨Z758,Z4594,(R Z7729 u108 108),Z758⟩,⟨Z1643,(R Z5233 u93 93),Z1643,Z1643⟩,⟨(R u57 Z2525 57),Z5700,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3716,Z6786,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,Z6822,(R u65 Z24 65)⟩,⟨(R Z806 u79 79),(R Z4630 u109 109),Z7802,(R Z806 u79 79)⟩,⟨(R u65 Z1694 65),(R Z5308 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2623 52),Z5809,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z261,Z4060,Z6985,Z261⟩,⟨(R u84 Z1013 84),(R Z4729 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u52 Z1835 52),(R Z5424 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2920,(R Z5992 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z454,(R Z4310 u127 127),(R Z7254 u28 28),Z454⟩,⟨Z1198,Z4869,Z1198,Z1198⟩,⟨(R u102 Z2058 102),(R Z5516 u93 93),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3315 u127 127),Z6304,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z609,Z4434,Z7501,Z609⟩,⟨Z1423,(R Z4994 u109 109),Z1423,Z1423⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5627 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3530,Z6672,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R Z6859 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z4654,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1746 106),(R (R Z5339 u93 93) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 Z2671 52),(R Z5830 u109 109),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4108 u117 117),(R Z7033 u108 108),(R u7 Z316 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4785 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1888,Z5445,Z1888,Z1888⟩,⟨(R u121 Z2957 121),(R Z6064 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4348,Z7309,Z493⟩,⟨(R u84 Z1225 84),Z4889,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),(R Z5556 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,Z6384,Z3355,Z3355⟩⟩,⟨⟨(R u46 Z665 46),(R Z4456 u117 117),(R Z7596 u28 28),(R u46 Z665 46)⟩,⟨(R u84 Z1440 84),Z5036,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2432,Z5644,Z2432,Z2432⟩,⟨Z3593,Z6728,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,Z6901,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),Z4682,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1788,(R Z5390 u109 109),Z1788,Z1788⟩,⟨(R u126 Z2813 126),(R Z5847 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4232,(R Z7078 u108 108),(R u7 Z338 7)⟩,⟨Z1108,Z4808,Z1108,Z1108⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5482 u109 109),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z3033 57),Z6148,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z546,(R Z4372 u93 93),(R Z7359 u28 28),Z546⟩,⟨(R u121 Z1277 121),Z4945,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z5572 u93 93),Z2198,Z2198⟩,⟨Z3415,Z6468,Z3415,Z3415⟩⟩,⟨⟨(R Z702 u110 110),Z4490,Z7666,(R Z702 u110 110)⟩,⟨(R u31 Z1562 31),(R Z5055 u127 127),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2490,(R Z5684 u109 109),Z2490,Z2490⟩,⟨Z3647,(R Z6760 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4020 u109 109),Z6931,(R u84 Z183 84)⟩,⟨(R u84 Z945 84),(R Z4706 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,Z5406,Z1819,Z1819⟩,⟨Z2858,Z5866,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z370 71),Z4263,Z7195,(R u71 Z370 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z4829,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u71 Z2016 71),(R Z5498 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z6232,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z574,(R Z4403 u93 93),Z7431,Z574⟩,⟨Z1341,(R Z4973 u93 93),Z1341,Z1341⟩,⟨Z2248,(R Z5590 u109 109),Z2248,Z2248⟩,⟨Z3471,(R Z6552 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z772,Z4600,(R Z7745 u28 28),Z772⟩,⟨Z1650,Z5245,Z1650,Z1650⟩,⟨(R u121 Z2547 121),(R Z5706 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z6790,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3755,(R Z6802 u108 108),(R u1 Z7 1)⟩,⟨Z780,Z4610,(R Z7753 u28 28),Z780⟩,⟨(R Z1655 u95 95),(R Z5290 u109 109),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u52 Z2576 52),(R Z5793 u109 109),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z194,Z4031,(R Z6955 u108 108),Z194⟩,⟨Z958,(R Z4716 u117 117),Z958,Z958⟩,⟨(R u52 Z1824 52),(R Z5411 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2876 u127 127),(R (R Z5871 u117 117) u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4284 u109 109),Z7220,(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z4835,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z5503 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),Z6252,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z583,(R (R Z4408 u93 93) u117 117),(R (R Z7449 u28 28) u108 108),Z583⟩,⟨Z1370,Z4979,Z1370,Z1370⟩,⟨Z2259,Z5596,Z2259,Z2259⟩,⟨Z3498,(R Z6616 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z6832,(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4641 u109 109),Z7824,(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5320,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z5818 u109 109),Z2658,Z2658⟩⟩,⟨⟨(R Z272 u38 38),Z4069,Z7009,(R Z272 u38 38)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4737 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1848,(R Z5429 u93 93),Z1848,Z1848⟩,⟨Z2928,(R Z6016 u108 108),Z2928,Z2928⟩⟩,⟨⟨(R u106 Z476 106),(R Z4315 u93 93),Z7275,(R u106 Z476 106)⟩,⟨(R Z1207 u20 20),(R Z4875 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z2068 102),(R (R Z5524 u93 93) u109 109),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3322,Z6328,Z3322,Z3322⟩⟩,⟨⟨Z623,(R Z4439 u109 109),Z7511,Z623⟩,⟨(R u84 Z1428 84),(R Z5001 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2406,Z5632,Z2406,Z2406⟩,⟨Z3548,(R Z6700 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z6868,(R u65 Z63 65)⟩,⟨Z882,Z4665,Z882,Z882⟩,⟨(R u106 Z1753 106),Z5347,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u52 Z2680 52),(R Z5835 u109 109),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4119 u127 127),(R Z7043 u28 28),(R u71 Z322 71)⟩,⟨Z1079,Z4792,Z1079,Z1079⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5450 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z6092,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z518,(R Z4355 u117 117),Z7332,Z518⟩,⟨Z1235,(R Z4897 u127 127),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R (R Z5561 u93 93) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,(R Z6412 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z680,Z4462,Z7622,Z680⟩,⟨(R u126 Z1539 126),Z5042,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5649 u117 117) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3611,Z6743,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3994 u93 93),Z6910,(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z4690 u127 127),Z909,Z909⟩,⟨Z1796,(R Z5395 u109 109),Z1796,Z1796⟩,⟨Z2826,(R Z5852 u127 127),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),Z4246,(R Z7132 u28 28),(R u7 Z343 7)⟩,⟨Z1124,(R Z4814 u93 93),Z1124,Z1124⟩,⟨(R u7 Z1987 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),Z6176,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z553,(R Z4387 u93 93),Z7382,Z553⟩,⟨(R (R Z1312 u28 28) u58 58),Z4953,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2213,(R (R Z5577 u93 93) u117 117),Z2213,Z2213⟩,⟨Z3428,Z6492,Z3428,Z3428⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4502,(R Z7691 u28 28),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 Z1569 31),Z5220,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R Z2504 u110 110),Z5691,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3668,Z6772,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,Z6811,(R u1 Z17 1)⟩,⟨Z797,(R Z4618 u127 127),(R (R Z7763 u28 28) u108 108),Z797⟩,⟨Z1659,Z5298,Z1659,Z1659⟩,⟨(R (R Z2610 u116 116) u122 122),Z5799,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4040,Z6971,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),Z4722,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u52 Z1828 52),Z5415,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2885 52),Z5964,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4296,(R Z7234 u108 108),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z4842,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2048,(R Z5507 u127 127),Z2048,Z2048⟩,⟨(R (R Z3232 u61 61) u64 64),Z6272,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z593,(R Z4414 u93 93),Z7469,Z593⟩,⟨(R Z1389 u95 95),Z4985,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u46 Z2297 46),Z5619,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3505,Z6636,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z6841 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R (R Z4646 u109 109) u127 127),(R Z7833 u108 108),(R u1 Z827 1)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5327 u93 93),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2662 u116 116),(R Z5823 u109 109),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),Z4076,Z7022,(R u102 Z292 102)⟩,⟨Z1032,Z4748,Z1032,Z1032⟩,⟨(R Z1866 u108 108),(R Z5435 u109 109),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2941 57),Z6036,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u106 Z481 106),Z4320,(R Z7289 u108 108),(R u106 Z481 106)⟩,⟨(R u84 Z1215 84),(R Z4881 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2072 102),(R Z5529 u93 93),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3327,Z6348,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4447,(R Z7548 u108 108),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1432,(R Z5028 u127 127),Z1432,Z1432⟩,⟨Z2415,(R Z5637 u127 127),Z2415,Z2415⟩,⟨Z3566,Z6716,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R Z6878 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R Z4670 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1757 102),Z5356,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2735,(R Z5839 u117 117),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),(R Z4197 u93 93),Z7054,(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4797,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1962 102),(R Z5473 u109 109),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z3019 57),Z6112,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z529,Z4362,(R Z7339 u108 108),Z529⟩,⟨(R u57 Z1245 57),(R Z4902 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3384,Z6432,Z3384,Z3384⟩⟩,⟨⟨Z686,(R Z4467 u127 127),Z7636,Z686⟩,⟨(R u126 Z1545 126),(R Z5046 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2459,Z5674,Z2459,Z2459⟩,⟨Z3617,Z6749,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z159,Z3999,Z6918,Z159⟩,⟨Z928,(R Z4696 u117 117),Z928,Z928⟩,⟨Z1808,(R Z5399 u117 117),Z1808,Z1808⟩,⟨Z2833,(R Z5858 u117 117),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z363 71),(R Z4252 u127 127),(R Z7167 u108 108),(R u71 Z363 71)⟩,⟨Z1128,(R Z4820 u93 93),Z1128,Z1128⟩,⟨(R u7 Z1995 7),Z5491,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z6192,Z3071,Z3071⟩⟩,⟨⟨Z561,(R (R Z4392 u93 93) u109 109),(R Z7392 u108 108),Z561⟩,⟨Z1328,Z4963,Z1328,Z1328⟩,⟨(R Z2236 u108 108),(R (R Z5581 u93 93) u117 117),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3443,Z6512,Z3443,Z3443⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4510 u127 127),(R Z7719 u108 108),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1606,(R (R Z5227 u93 93) u109 109),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z5696,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,Z6779,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z6817,(R u65 Z21 65)⟩,⟨Z803,(R Z4625 u109 109),Z7798,Z803⟩,⟨(R u1 Z1678 1),(R Z5303 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2614 52),Z5804,(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4046 u127 127),(R Z6978 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4726 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1832 52),(R Z5419 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2907,Z5980,Z2907,Z2907⟩⟩,⟨⟨Z440,Z4306,(R Z7250 u28 28),Z440⟩,⟨Z1184,Z4847,Z1184,Z1184⟩,⟨(R Z2054 u38 38),(R (R Z5513 u93 93) u109 109),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3304 126),Z6292,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4419 u93 93) u127 127),(R Z7483 u108 108),(R Z598 u108 108)⟩,⟨(R Z1393 u95 95),Z4989,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2321 u61 61),(R Z5624 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3522,Z6656,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z6845 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z4650,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,(R Z5334 u93 93),Z1741,Z1741⟩,⟨(R u52 Z2667 52),(R (R Z5827 u109 109) u127 127),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4100,(R Z7027 u108 108),(R u7 Z305 7)⟩,⟨Z1049,Z4775,Z1049,Z1049⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5439 u117 117),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2954 121),Z6052,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4340 u109 109),Z7300,(R u106 Z485 106)⟩,⟨(R u84 Z1221 84),Z4886,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2076,(R Z5552 u93 93),Z2076,Z2076⟩,⟨Z3351,(R Z6364 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z657,Z4452,(R Z7590 u28 28),Z657⟩,⟨(R u84 Z1437 84),(R Z5033 u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2425,Z5641,Z2425,Z2425⟩,⟨Z3572,Z6724,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,Z6885,(R u65 Z71 65)⟩,⟨Z899,Z4675,Z899,Z899⟩,⟨Z1773,Z5361,Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),Z5844,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4220,Z7070,(R u7 Z335 7)⟩,⟨Z1104,Z4801,Z1104,Z1104⟩,⟨(R (R u102 Z1972 102) u110 110),Z5478,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3029 57),Z6128,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z543,(R Z4368 u127 127),(R Z7356 u28 28),Z543⟩,⟨(R u121 Z1270 121),Z4939,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z5569 u93 93),Z2189,Z2189⟩,⟨Z3390,Z6452,Z3390,Z3390⟩⟩,⟨⟨Z695,(R Z4484 u109 109),(R Z7646 u28 28),Z695⟩,⟨(R u31 Z1556 31),(R Z5050 u127 127),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R Z2479 u64 64),(R Z5680 u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3642,(R Z6754 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4014,Z6926,(R Z166 u20 20)⟩,⟨(R Z942 u20 20),Z4702,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1816,Z5403,Z1816,Z1816⟩,⟨Z2849,(R Z5862 u127 127),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z367 71),(R Z4259 u93 93),Z7185,(R u71 Z367 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z4824 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u71 Z2010 71),(R Z5495 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6216,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4400 u93 93),Z7420,(R Z571 u28 28)⟩,⟨(R Z1338 u122 122),(R Z4970 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2240 u108 108),(R (R Z5585 u93 93) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3452,Z6532,Z3452,Z3452⟩⟩,⟨⟨Z765,Z4595,Z7731,Z765⟩,⟨Z1644,(R (R Z5234 u93 93) u127 127),Z1644,Z1644⟩,⟨(R u121 Z2535 121),(R Z5701 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3718,Z6787,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R Z6825 u108 108),(R u65 Z25 65)⟩,⟨(R Z807 u79 79),(R Z4631 u109 109),(R Z7808 u108 108),(R Z807 u79 79)⟩,⟨(R u65 Z1695 65),(R (R Z5309 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z5810 u127 127),Z2632,Z2632⟩⟩,⟨⟨Z268,Z4062,(R Z6988 u108 108),Z268⟩,⟨(R u84 Z1017 84),(R Z4730 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1836,(R Z5425 u93 93),Z1836,Z1836⟩,⟨Z2924,Z6000,Z2924,Z2924⟩⟩,⟨⟨(R Z462 u42 42),(R Z4311 u127 127),Z7265,(R Z462 u42 42)⟩,⟨Z1202,Z4870,Z1202,Z1202⟩,⟨(R u102 Z2059 102),(R (R Z5517 u93 93) u117 117),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3317,Z6308,Z3317,Z3317⟩⟩,⟨⟨Z615,Z4435,(R Z7502 u28 28),Z615⟩,⟨Z1424,Z4995,Z1424,Z1424⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z5628 u109 109) u117 117),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3531,(R Z6676 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z6863,(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z4655,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5340,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u52 Z2672 52),(R (R Z5831 u109 109) u127 127),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4112,Z7037,(R u7 Z317 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4786,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1893 u38 38),(R Z5446 u109 109),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2958 121),Z6072,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z503,Z4350,Z7313,Z503⟩,⟨(R u84 Z1226 84),Z4891,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2097 57),(R Z5557 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3357,Z6392,Z3357,Z3357⟩⟩,⟨⟨(R u46 Z667 46),Z4457,Z7605,(R u46 Z667 46)⟩,⟨Z1443,Z5037,Z1443,Z1443⟩,⟨(R (R Z2449 u79 79) u109 109),Z5645,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3594,Z6731,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,Z6903,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),Z4684,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1790,(R Z5391 u109 109),Z1790,Z1790⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z5848 u117 117),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4235,Z7083,(R u7 Z339 7)⟩,⟨Z1110,(R Z4809 u117 117),Z1110,Z1110⟩,⟨Z1977,(R Z5483 u109 109),Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z6152,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z547,(R Z4374 u93 93),Z7370,Z547⟩,⟨(R Z1282 u93 93),Z4946,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2204,(R (R Z5573 u93 93) u117 117),Z2204,Z2204⟩,⟨Z3422,Z6472,Z3422,Z3422⟩⟩,⟨⟨(R Z703 u110 110),Z4492,(R Z7669 u108 108),(R Z703 u110 110)⟩,⟨(R u31 Z1563 31),(R Z5056 u127 127),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2500,(R Z5685 u109 109),Z2500,Z2500⟩,⟨Z3649,Z6761,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4022,Z6934,(R u84 Z184 84)⟩,⟨(R u84 Z947 84),(R Z4707 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,(R Z5407 u127 127),Z1820,Z1820⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5867 u127 127),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4266,(R Z7198 u108 108),Z387⟩,⟨(R u7 Z1145 7),(R Z4830 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5499 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3195 126),Z6236,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z575,(R Z4404 u93 93),(R Z7440 u108 108),Z575⟩,⟨Z1355,(R Z4974 u93 93),Z1355,Z1355⟩,⟨Z2249,Z5591,Z2249,Z2249⟩,⟨Z3472,(R Z6560 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z774,Z4602,(R Z7747 u28 28),Z774⟩,⟨Z1651,Z5256,Z1651,Z1651⟩,⟨(R u121 Z2548 121),(R Z5707 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z6794,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z6803,(R u1 Z13 1)⟩,⟨Z782,Z4612,(R Z7754 u28 28),Z782⟩,⟨(R Z1656 u95 95),Z5295,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5794 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4036 u117 117),Z6959,(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R (R Z4718 u117 117) u127 127),Z969,Z969⟩,⟨Z1825,(R Z5412 u117 117),Z1825,Z1825⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5872 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4288,(R Z7223 u108 108),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z4836,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R Z5504 u117 117),Z2024,Z2024⟩,⟨(R u126 Z3208 126),(R Z6256 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z584,(R Z4409 u93 93),(R Z7450 u28 28),Z584⟩,⟨Z1375,Z4982,Z1375,Z1375⟩,⟨Z2260,(R Z5597 u127 127),Z2260,Z2260⟩,⟨Z3500,Z6620,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R Z6835 u108 108),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4642 u109 109),(R Z7827 u108 108),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5323 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R Z5820 u109 109),Z2659,Z2659⟩⟩,⟨⟨Z287,Z4071,Z7016,Z287⟩,⟨(R (R u84 Z1022 84) u116 116),Z4738,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1851,(R (R Z5430 u93 93) u127 127),Z1851,Z1851⟩,⟨(R Z2929 u116 116),Z6020,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z477,(R Z4316 u93 93),Z7277,Z477⟩,⟨(R u84 Z1209 84),(R Z4876 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2069 102),(R Z5525 u93 93),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3323,Z6332,Z3323,Z3323⟩⟩,⟨⟨Z625,(R Z4440 u109 109),(R Z7518 u108 108),Z625⟩,⟨(R u84 Z1429 84),Z5022,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2407,Z5633,Z2407,Z2407⟩,⟨Z3550,Z6708,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z6870 u108 108),(R u65 Z64 65)⟩,⟨Z884,Z4666,Z884,Z884⟩,⟨Z1754,(R Z5348 u117 117),Z1754,Z1754⟩,⟨(R u52 Z2683 52),(R (R Z5836 u109 109) u127 127),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4120 u127 127),Z7047,(R u71 Z325 71)⟩,⟨Z1082,Z4793,Z1082,Z1082⟩,⟨(R u102 Z1951 102),Z5451,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2963 121),Z6100,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R Z4356 u117 117),(R Z7333 u28 28),Z519⟩,⟨(R u57 Z1239 57),(R Z4899 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3378,Z6420,Z3378,Z3378⟩⟩,⟨⟨Z681,Z4463,(R Z7627 u108 108),Z681⟩,⟨(R u126 Z1541 126),(R Z5043 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z5651 u127 127),Z2454,Z2454⟩,⟨Z3613,(R Z6744 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3995 u93 93),Z6911,(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R Z4691 u127 127),Z910,Z910⟩,⟨Z1797,(R (R Z5396 u109 109) u127 127),Z1797,Z1797⟩,⟨Z2827,Z5854,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R (R Z7133 u28 28) u108 108),(R u7 Z344 7)⟩,⟨Z1125,(R Z4817 u93 93),Z1125,Z1125⟩,⟨(R u7 Z1990 7),Z5488,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z6180,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z555,(R Z4388 u93 93),(R Z7384 u108 108),Z555⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4954,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2214,(R Z5578 u93 93),Z2214,Z2214⟩,⟨Z3430,(R Z6496 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),Z4504,(R (R Z7693 u28 28) u108 108),(R u7 Z716 7)⟩,⟨(R u31 Z1574 31),(R Z5221 u127 127),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5692 u127 127),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3670,Z6774,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z6812,(R u1 Z18 1)⟩,⟨Z798,(R Z4619 u127 127),(R (R Z7765 u28 28) u108 108),Z798⟩,⟨(R u1 Z1663 1),(R Z5299 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u122 122),Z5800,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4041,(R Z6972 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1001 84),Z4723,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1829,(R Z5416 u127 127),Z1829,Z1829⟩,⟨Z2888,Z5968,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z427 65),(R Z4298 u117 117),Z7235,(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z4843,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2051 u38 38),(R Z5508 u127 127),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u126 Z3301 126),Z6276,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4415 u93 93),(R Z7470 u108 108),(R Z594 u108 108)⟩,⟨(R Z1390 u95 95),Z4986,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u46 Z2299 46),Z5620,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3517,(R Z6640 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z6842 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R Z4647 u109 109) u127 127),(R Z7839 u108 108),(R u65 Z840 65)⟩,⟨(R Z1735 u38 38),(R Z5328 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2663 u116 116),(R (R Z5824 u109 109) u117 117),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u102 Z293 102),Z4086,(R Z7023 u108 108),(R u102 Z293 102)⟩,⟨Z1044,Z4749,Z1044,Z1044⟩,⟨(R Z1867 u116 116),Z5436,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2946 57),Z6040,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4322,Z7293,(R u106 Z482 106)⟩,⟨Z1217,(R (R Z4882 u109 109) u127 127),Z1217,Z1217⟩,⟨Z2073,(R Z5530 u93 93),Z2073,Z2073⟩,⟨Z3328,Z6352,Z3328,Z3328⟩⟩,⟨⟨Z652,Z4448,Z7567,Z652⟩,⟨Z1433,(R Z5029 u109 109),Z1433,Z1433⟩,⟨Z2417,Z5638,Z2417,Z2417⟩,⟨Z3568,Z6717,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R Z6880 u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R Z4671 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z5357,Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),Z5840,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4200 u93 93),Z7056,(R u71 Z332 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4798 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1963 102),Z5474,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3020 57),Z6116,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z535,Z4364,Z7340,Z535⟩,⟨(R u57 Z1248 57),(R Z4903 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5566 u93 93),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3385,(R Z6436 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z689,(R Z4468 u127 127),Z7637,Z689⟩,⟨(R u126 Z1546 126),(R Z5047 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,Z5677,Z2461,Z2461⟩,⟨Z3619,Z6750,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4000,Z6920,(R Z162 u20 20)⟩,⟨(R Z938 u20 20),Z4698,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1813,Z5400,Z1813,Z1813⟩,⟨Z2836,(R (R Z5859 u117 117) u127 127),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z364 71),Z4254,Z7176,(R u71 Z364 71)⟩,⟨Z1129,(R Z4821 u93 93),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5492,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6196 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R Z4396 u93 93),(R Z7394 u108 108),Z564⟩,⟨Z1331,(R Z4965 u127 127),Z1331,Z1331⟩,⟨(R Z2237 u108 108),(R (R Z5582 u93 93) u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3445,Z6516,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R Z4590 u109 109),(R Z7723 u108 108),(R u7 Z723 7)⟩,⟨(R u31 Z1614 31),(R Z5230 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u57 Z2518 57),(R Z5697 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3694,(R Z6783 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,Z6818,(R u65 Z22 65)⟩,⟨Z804,(R Z4627 u109 109),(R Z7799 u108 108),Z804⟩,⟨(R u65 Z1689 65),Z5305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2619 52),(R Z5806 u127 127),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z247,(R Z4048 u127 127),Z6979,Z247⟩,⟨(R u84 Z1008 84),(R Z4727 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1833,(R Z5422 u93 93),Z1833,Z1833⟩,⟨Z2912,Z5984,Z2912,Z2912⟩⟩,⟨⟨Z443,Z4307,(R Z7252 u28 28),Z443⟩,⟨Z1196,(R Z4848 u127 127),Z1196,Z1196⟩,⟨Z2055,(R Z5514 u93 93),Z2055,Z2055⟩,⟨(R u126 Z3305 126),Z6296,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z599,(R (R Z4420 u93 93) u127 127),(R Z7485 u108 108),Z599⟩,⟨Z1421,(R Z4990 u127 127),Z1421,Z1421⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5625 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3524,(R Z6660 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z6856,(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z4651,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5336 u93 93) u117 117),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u52 Z2668 52),(R (R Z5828 u109 109) u117 117),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4103,Z7030,(R u7 Z308 7)⟩,⟨(R Z1070 u93 93),Z4777,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨(R u121 Z2955 121),Z6056,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u106 Z486 106),Z4344,(R Z7303 u108 108),(R u106 Z486 106)⟩,⟨Z1223,Z4887,Z1223,Z1223⟩,⟨Z2081,(R Z5553 u93 93),Z2081,Z2081⟩,⟨Z3352,Z6376,Z3352,Z3352⟩⟩,⟨⟨(R u46 Z661 46),(R Z4453 u117 117),(R (R Z7593 u28 28) u108 108),(R u46 Z661 46)⟩,⟨(R u84 Z1438 84),(R Z5034 u109 109),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2426,(R Z5642 u127 127),Z2426,Z2426⟩,⟨Z3589,Z6725,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3974,Z6889,Z88⟩,⟨(R u84 Z901 84),Z4676,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1779,(R Z5362 u127 127),Z1779,Z1779⟩,⟨(R u126 Z2809 126),Z5845,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4224 u109 109),(R Z7072 u28 28),(R u7 Z336 7)⟩,⟨Z1105,(R Z4805 u109 109),Z1105,Z1105⟩,⟨(R (R u102 Z1974 102) u110 110),Z5479,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z3030 57),(R Z6132 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4369 u93 93),(R Z7357 u28 28),(R Z544 u79 79)⟩,⟨(R u121 Z1271 121),Z4943,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z5570 u93 93),Z2194,Z2194⟩,⟨Z3412,(R Z6456 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z700 u110 110),Z4486,(R (R Z7648 u28 28) u108 108),(R Z700 u110 110)⟩,⟨(R u31 Z1557 31),(R Z5052 u117 117),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2488,(R Z5681 u109 109),Z2488,Z2488⟩,⟨Z3644,Z6757,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4016,(R Z6928 u108 108),(R u84 Z179 84)⟩,⟨Z943,Z4703,Z943,Z943⟩,⟨Z1817,(R Z5404 u117 117),Z1817,Z1817⟩,⟨Z2850,(R Z5864 u117 117),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),(R Z4260 u93 93),Z7190,(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R (R Z4825 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z5496,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6220 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4401 u93 93),Z7427,(R Z572 u28 28)⟩,⟨(R Z1339 u122 122),(R (R Z4971 u93 93) u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2241,(R (R Z5586 u93 93) u127 127),Z2241,Z2241⟩,⟨Z3469,(R Z6544 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z770,Z4596,(R Z7741 u28 28),Z770⟩,⟨Z1646,Z5241,Z1646,Z1646⟩,⟨(R u121 Z2541 121),(R Z5703 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,Z6788,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,Z6826,(R u65 Z26 65)⟩,⟨(R Z808 u79 79),(R Z4632 u109 109),(R Z7819 u108 108),(R Z808 u79 79)⟩,⟨(R u65 Z1698 65),Z5310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z5815 u127 127),Z2651,Z2651⟩⟩,⟨⟨(R Z269 u38 38),Z4064,(R Z6995 u28 28),(R Z269 u38 38)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4731 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u52 Z1837 52),(R Z5426 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2925 u116 116),Z6004,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4312 u127 127),(R Z7268 u108 108),(R u106 Z470 106)⟩,⟨(R Z1203 u20 20),Z4871,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2061,(R Z5518 u93 93),Z2061,Z2061⟩,⟨Z3318,(R Z6312 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z618,Z4436,Z7505,Z618⟩,⟨(R u84 Z1425 84),Z4996,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2401,(R Z5629 u109 109),Z2401,Z2401⟩,⟨Z3545,Z6680,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z6864,(R u1 Z43 1)⟩,⟨(R u65 Z856 65),Z4656,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1750 102),Z5343,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2674 52),(R (R Z5832 u109 109) u117 117),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,Z7038,(R u71 Z318 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4787,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1894 u38 38),Z5447,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2959 121),Z6076,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z514,Z4351,Z7320,Z514⟩,⟨(R u84 Z1227 84),Z4892,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5558 u93 93) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3359,Z6400,Z3359,Z3359⟩⟩,⟨⟨(R u46 Z670 46),Z4458,Z7612,(R u46 Z670 46)⟩,⟨(R u31 Z1458 31),Z5039,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5646 u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3596,Z6733,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,Z6905,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),Z4686,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,(R Z5392 u109 109),Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R (R Z5849 u117 117) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4236,Z7095,(R u7 Z340 7)⟩,⟨Z1114,Z4810,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z6160,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z548,(R Z4375 u93 93),Z7377,Z548⟩,⟨Z1288,Z4949,Z1288,Z1288⟩,⟨Z2207,(R Z5574 u93 93),Z2207,Z2207⟩,⟨Z3424,Z6476,Z3424,Z3424⟩⟩,⟨⟨(R Z704 u110 110),Z4494,Z7672,(R Z704 u110 110)⟩,⟨(R u31 Z1564 31),(R Z5214 u109 109),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5686 u109 109) u127 127),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3651,Z6764,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4026,Z6939,(R u84 Z186 84)⟩,⟨(R u84 Z948 84),(R Z4708 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u52 Z1821 52),(R Z5408 u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5868 u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4268,Z7199,(R u1 Z389 1)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z4831,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u71 Z2019 71),Z5500,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),Z6240,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z577,(R (R Z4405 u93 93) u117 117),(R Z7446 u28 28),Z577⟩,⟨(R u31 Z1358 31),(R Z4976 u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2250,Z5592,Z2250,Z2250⟩,⟨Z3488,(R Z6568 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z775,Z4603,(R Z7749 u28 28),Z775⟩,⟨Z1652,Z5278,Z1652,Z1652⟩,⟨(R Z2556 u117 117),(R Z5789 u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3739,(R Z6796 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39129 ok39129)
