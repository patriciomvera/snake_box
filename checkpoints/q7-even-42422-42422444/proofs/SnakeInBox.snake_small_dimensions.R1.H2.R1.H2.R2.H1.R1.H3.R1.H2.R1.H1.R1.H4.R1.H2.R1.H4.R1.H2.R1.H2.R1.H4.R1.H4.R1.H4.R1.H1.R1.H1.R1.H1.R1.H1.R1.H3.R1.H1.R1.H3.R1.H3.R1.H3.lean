import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s25597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900819990092513334) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 9150485866255372320796) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 116555078336588) (lf 6376005711) (lf 6376005711)) (node (lf 3195149) (lf 828747003898052630) (lf 3195149) (lf 3195149))) (node (node (lf 109960827576454) (lf 981901276328181844) (lf 109960827576454) (lf 109960827576454)) (node (lf 1417361) (lf 123151745384488) (lf 1417361) (lf 1417361)) (node (lf 123159866671304) (lf 1103489669972656136) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309887) (lf 101166210482214) (lf 3309887) (lf 3309887))) (node (node (lf 14161207443) (lf 15033172008) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 7379535399074901999670) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332555735073) (lf 7305631303900850290696) (lf 53332555735073) (lf 53332555735073)) (lf 3506547)) (node (node (lf 103914386186389) (lf 119860995244116) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670170696942895236) (lf 8265123232001670463546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13651140118577370775602) (lf 828750301761896460) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 835595))) (node (node (node (lf 1138823) (lf 100064887291958) (lf 1138823) (lf 1138823)) (node (lf 125355869642884) (lf 981870486714236956) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916691) (lf 125352782102604) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 7010483408616565243930) (lf 3227927) (lf 3227927))) (node (node (lf 81000833945388945089052676) (lf 9329164374) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 169328146415636) (lf 1026943867054456872) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245066955) (lf 1103475377529241626) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227975) (lf 972886383511928902) (lf 3227975) (lf 3227975))) (node (node (lf 954848892909928580) (lf 102266795671606) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21475369022) (lf 900819989488533558) (lf 21475369022) (lf 21475369022)) (node (lf 6778806307) (lf 855785093397463048) (lf 6778806307) (lf 6778806307)) (lf 3539325)) (node (node (lf 1302559) (lf 14630764634) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 8043681241621995257920) (lf 4899528773) (lf 4899528773)) (node (lf 8121147495) (lf 882806691430170636) (lf 8121147495) (lf 8121147495)) (lf 85771235721244))) (node (node (node (lf 1409392645) (lf 900825487650652224) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 954857684640038952) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 1026937271729553492) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244321) (lf 6125057710773940551712) (lf 3244321) (lf 3244321))) (node (node (lf 647215) (lf 1117018059967332363) (lf 647215) (lf 647215)) (node (lf 9076653869361651826838) (lf 8043645201829859950636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 16443179088) (lf 6510321693) (lf 6510321693)) (lf 3391829)) (node (node (lf 50031738707987) (lf 123157785346106) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 981884781170737206) (lf 5033730115) (lf 5033730115)) (node (lf 134155788370084) (lf 8191246156226359771144) (lf 134155788370084) (lf 134155788370084)) (lf 11543085067)) (node (node (lf 12819095707) (lf 1026906483658653724) (lf 12819095707) (lf 12819095707)) (node (lf 5436416009) (lf 8265123235300205346880) (lf 5436416009) (lf 5436416009)) (node (lf 1121531563521802424) (lf 6125039689778361270292) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105557411561483))) (node (node (node (lf 73735) (lf 1117002666804314123) (lf 73735) (lf 73735)) (node (lf 1351139264859291660) (lf 102261426962472) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 53332287348821) (lf 9150593986731289870426) (lf 53332287348821) (lf 53332287348821)) (node (lf 3506477) (lf 828753601907441700) (lf 3506477) (lf 3506477))) (node (node (lf 10805715085) (lf 10469687324) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 8412670155297269645356) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 666607517010395144) (lf 69825364451407) (lf 69825364451407)) (lf 3277151)) (node (node (lf 8043618171440365453450) (lf 116561655005256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042086981) (lf 864793391492759610) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859787) (lf 666609716033650700) (lf 1859787) (lf 1859787)) (lf 14227767307)) (node (node (lf 864779649745649808) (lf 819740902544556060) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175256455500754599946) (lf 8265096218100487585864) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3187075) (lf 7969741118750436147220) (lf 3187075) (lf 3187075)) (lf 9329164328)))) (node (node (node (node (lf 548869) (lf 954863185889493046) (lf 548869) (lf 548869)) (node (lf 3020234789) (lf 1008892084881031196) (lf 3020234789) (lf 3020234789)) (node (lf 53331750395977) (lf 125351037157452) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162383) (lf 7305631311597431685142) (lf 3162383) (lf 3162383))) (node (node (lf 221195) (lf 1117009263874179083) (lf 221195) (lf 221195)) (node (lf 450611) (lf 116554004594728) (lf 450611) (lf 450611)) (node (lf 1117015867454554312) (lf 134702523580428) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3440961) (lf 891803991053746214) (lf 3440961) (lf 3440961))) (node (node (lf 1220629) (lf 1032232) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 8043618185729653817398) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738332016672) (lf 7010501413119470108680) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424633)) (node (node (lf 103914654638229) (lf 136353669906516) (lf 103914654638229) (lf 103914654638229)) (node (lf 47833655337027) (lf 1008908577958264890) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023651) (lf 8191075021639542636556) (lf 2023651) (lf 2023651)) (lf 16643981323))) (node (node (node (lf 1204363) (lf 900822184887795723) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 8265123215508996046876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1744981) (lf 1026937269984608340) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 7453223280784909303834) (lf 3162395) (lf 3162395))) (node (node (lf 6346382602072256233604) (lf 1117012562409111559) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 1117018059967332392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 134702523744288) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244363) (lf 891817185193279550) (lf 3244363) (lf 3244363))) (node (node (lf 10256777031044682629126) (lf 116560447045686) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575613) (lf 1008906378532192310) (lf 12953575613) (lf 12953575613)) (node (lf 15369789603) (lf 972878683709308936) (lf 15369789603) (lf 15369789603)) (lf 3441023)) (node (node (lf 6375612447) (lf 15033417824) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 954868679756578880) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800663) (lf 891789697402585100) (lf 8523800663) (lf 8523800663)) (lf 981870490002604060))) (node (node (node (lf 4630814725) (lf 105558888153099) (lf 4630814725) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 1026915279751708712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 9002984002601856041108) (lf 1026940568519524438) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211559) (lf 7305658338692754096160) (lf 3211559) (lf 3211559))) (node (node (lf 1302673) (lf 136348770959462) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 900814490319781932) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 134703328395332) (lf 15101305051) (lf 15101305051)) (lf 3539285)) (node (node (lf 85232590957989897410068490) (lf 12483280954) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 1008906380545622070) (lf 14161584323) (lf 14161584323)) (node (lf 6912794663) (lf 8191327221019652587528) (lf 6912794663) (lf 6912794663)) (lf 12214951990)) (node (node (lf 14966841503) (lf 8043555121041219354652) (lf 14966841503) (lf 14966841503)) (node (lf 119310502125705) (lf 1008911876493148224) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007675) (lf 7305631310497920057364) (lf 1007675) (lf 1007675)) (lf 5771689995))) (node (node (node (lf 1122439) (lf 5771984907) (lf 1122439) (lf 1122439)) (node (lf 11611234445) (lf 105558217064488) (lf 11611234445) (lf 11611234445)) (node (lf 66526963769431) (lf 1117012562812010586) (lf 66526963769431) (lf 66526963769431)) (node (lf 3473717) (lf 882806693040783396) (lf 3473717) (lf 3473717))) (node (node (lf 1319057) (lf 10469818396) (lf 1319057) (lf 1319057)) (node (lf 846779546229620890) (lf 1026915279752052780) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15034212570) (lf 675614716265152520) (lf 15034212570) (lf 15034212570)) (lf 3490145)) (node (node (lf 18143888236557) (lf 125357748158536) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115941660810297348) (lf 900822188511789114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15168258218) (lf 6272568601973985820684) (lf 15168258218) (lf 15168258218)) (lf 1138774)) (node (node (lf 1008911880453062800) (lf 837755298369716252) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928820162635) (lf 109959619199048) (lf 59928820162635) (lf 59928820162635)) (node (lf 3293443) (lf 972878684514615316) (lf 3293443) (lf 3293443)) (lf 94563100622859)))) (node (node (node (node (lf 286739) (lf 981884783653765174) (lf 286739) (lf 286739)) (node (lf 6778298373) (lf 85770363306012) (lf 6778298373) (lf 6778298373)) (node (lf 12396644407632502259728) (lf 119853613269068) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293455) (lf 972878684648833046) (lf 3293455) (lf 3293455))) (node (node (lf 1269899) (lf 119856096297046) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 1117009263874179112) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 720657312494387220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 891806190077001770) (lf 3547567) (lf 3547567))) (node (node (lf 5704425477) (lf 11543347244) (lf 5704425477) (lf 5704425477)) (node (lf 106115691405471) (lf 864791189114060854) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709890961569) (lf 6272640657369000624136) (lf 123709890961569) (lf 123709890961569)) (lf 3187075)) (node (node (lf 103914386137229) (lf 15301640278) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768226848774) (lf 9150611983537613340730) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859763) (lf 6272640659568023879692) (lf 1859763) (lf 1859763)) (lf 1138814))) (node (node (node (lf 1597587) (lf 981886979388424203) (lf 1597587) (lf 1597587)) (node (lf 100066766635142) (lf 9150593952646429409308) (lf 100066766635142) (lf 100066766635142)) (node (lf 12544200349672429731908) (lf 9150566961834990714964) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3326235) (lf 828755800259641370) (lf 3326235) (lf 3326235))) (node (node (lf 774704907278172292) (lf 119856096591962) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802505339063) (lf 136347898544168) (lf 135802505339063) (lf 135802505339063)) (node (lf 999919527894007962) (lf 134702523793446) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457357) (lf 909834882237677636) (lf 3457357) (lf 3457357))) (node (node (lf 819742003734659206) (lf 125356540198966) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575585) (lf 8412670160794827784246) (lf 12953575585) (lf 12953575585)) (node (lf 6778806309) (lf 7305793433487435923464) (lf 6778806309) (lf 6778806309)) (lf 100064886702087)) (node (node (lf 4228112407) (lf 16643981414) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 1116998268757835840) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986667575) (lf 6051225691885624573972) (lf 7986667575) (lf 7986667575)) (lf 1026906486276390940))) (node (node (node (lf 13221568645) (lf 1026926277485690944) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 100060658843688) (lf 12550774955) (lf 12550774955)) (node (lf 52232775720983) (lf 123152148201558) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162411) (lf 972878685319921696) (lf 3162411) (lf 3162411))) (node (node (lf 1187857) (lf 10469310492) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 981879282807177260) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 828739306377019400) (lf 15101304989) (lf 15101304989)) (lf 3178841)) (node (node (lf 102814874558611) (lf 12885606464) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 7379562422871689527354) (lf 14161633475) (lf 14161633475)) (node (lf 8121016393) (lf 6051198665889813790732) (lf 8121016393) (lf 8121016393)) (lf 12886007872)) (node (node (lf 10625612834976808796176) (lf 774704906270769180) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 110514207752328) (lf 1026926276613275712) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007229) (lf 7010501419716539875348) (lf 2007229) (lf 2007229)) (lf 125351036780555))) (node (node (node (lf 9740061023700435124228) (lf 123154631229516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611185293) (lf 105559961894952) (lf 11611185293) (lf 11611185293)) (node (lf 66526426865737) (lf 123153758863456) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408183) (lf 8191237164420267802660) (lf 3408183) (lf 3408183))) (node (node (lf 3422724115) (lf 12214255656) (lf 3422724115) (lf 3422724115)) (node (lf 12685107357) (lf 9150593961442522431532) (lf 12685107357) (lf 12685107357)) (node (lf 14967062686) (lf 6125012661583527231496) (lf 14967062686) (lf 14967062686)) (lf 3506533)) (node (node (lf 10478164982626875818004) (lf 14227767372) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125908377182403) (lf 102263037722682) (lf 125908377182403) (lf 125908377182403)) (node (lf 1007735) (lf 828747003226963980) (lf 1007735) (lf 1007735)) (lf 15033171975)) (node (node (lf 2886000675) (lf 837755301054070812) (lf 2886000675) (lf 2886000675)) (node (lf 59928820162629) (lf 1026930673049174088) (lf 59928820162629) (lf 59928820162629)) (node (lf 3383707) (lf 7969876226739257507860) (lf 3383707) (lf 3383707)) (lf 1026915282100977708)))) (node (node (node (node (lf 1138821) (lf 1026920779927552054) (lf 1138821) (lf 1138821)) (node (lf 125355869642914) (lf 8412670146501176623132) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107603027) (lf 1117015860944044108) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 6051252716781923729434) (lf 3227925) (lf 3227925))) (node (node (lf 42334217707533) (lf 125353654517846) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550824099) (lf 136347495612456) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 101165002874900) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260741) (lf 999903583229689918) (lf 3260741) (lf 3260741))) (node (node (lf 85771907383428) (lf 125355869110316) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935583390) (lf 8265006136212335362102) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709958062240) (lf 747672310303211528) (lf 123709958062240) (lf 123709958062240)) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 123159932829786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356253318) (lf 1116994970625966138) (lf 13356253318) (lf 13356253318)) (node (lf 2007269) (lf 7305676342096147333132) (lf 2007269) (lf 2007269)) (lf 819740903416971292))) (node (node (node (lf 872488965) (lf 1116994970222805003) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 85770363519004) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544200349672429617172) (lf 9150593983432754987092) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3490077) (lf 8191210137324945391642) (lf 3490077) (lf 3490077))) (node (node (lf 253963) (lf 1117015861950873696) (lf 253963) (lf 253963)) (node (lf 7010591510958326464662) (lf 837764097147093036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 134701583564842) (lf 6241869901) (lf 6241869901)) (node (lf 3244369) (lf 999907975236288582) (lf 3244369) (lf 3244369))) (node (node (lf 819742003734659206) (lf 105565599039546) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526433) (lf 1026920777310191670) (lf 12953526433) (lf 12953526433)) (node (lf 6778560549) (lf 8191237149027105013768) (lf 6778560549) (lf 6778560549)) (lf 10470121500)) (node (node (lf 10805829783) (lf 85767007567900) (lf 10805829783) (lf 10805829783)) (node (lf 48933166948361) (lf 954868682575216704) (lf 48933166948361) (lf 48933166948361)) (node (lf 206716307161176) (lf 7010456383720266088468) (lf 206716307161176) (lf 206716307161176)) (lf 100059182333963))) (node (node (node (lf 11074183301) (lf 1116998268757737483) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 100062403674152) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426780905495) (lf 8456552534) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375405) (lf 8191237162221244547104) (lf 3375405) (lf 3375405))) (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957843482) (lf 94566456328236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690034775) (lf 6051198663690790535176) (lf 53332690034775) (lf 53332690034775)) (lf 3473755)) (node (node (lf 120409073901723) (lf 12885737536) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505150531) (lf 8265006138411358617658) (lf 55530505150531) (lf 55530505150531)) (node (lf 8120999977) (lf 7010429357724455305228) (lf 8120999977) (lf 8120999977)) (lf 1105996)) (node (node (lf 123708011454623) (lf 819740899860201500) (lf 123708011454623) (lf 123708011454623)) (node (lf 50033081294923) (lf 954873077803089992) (lf 50033081294923) (lf 50033081294923)) (node (lf 1720444884832141374) (lf 738671708118220820) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 136348502523944))) (node (node (node (lf 9740205152083120300038) (lf 136348770959436) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243499) (lf 1117002666804314152) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 136347898544230) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440955) (lf 855785095410728998) (lf 3440955) (lf 3440955))) (node (node (lf 12013707411) (lf 622632) (lf 12013707411) (lf 12013707411)) (node (lf 864795044787617948) (lf 1026915281496997932) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690018385) (lf 693629114774667272) (lf 53332690018385) (lf 53332690018385)) (lf 3482023)) (node (node (lf 88521223397525) (lf 835660) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 954865384040333370) (lf 125908377182341) (lf 125908377182341)) (node (lf 1007667) (lf 7969687071156861091852) (lf 1007667) (lf 1007667)) (lf 15301927012)) (node (node (lf 11476967587) (lf 864776898818342940) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939107644646129676) (lf 109959619330120) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 3260681) (lf 909808493958610964) (lf 3260681) (lf 3260681)) (lf 94566456066059))))) (node (node (node (node (node (lf 90117) (lf 100060658843659) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 900805695837372444) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 1117009263874179148) (lf 5302214727) (lf 5302214727)) (node (lf 3244301) (lf 7010456384819777716246) (lf 3244301) (lf 3244301))) (node (node (lf 109960827576452) (lf 1008922874092453972) (lf 109960827576452) (lf 109960827576452)) (node (lf 1581201) (lf 125351037075496) (lf 1581201) (lf 1581201)) (node (lf 136354476007636) (lf 1103490769484300296) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 15301640232) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211759) (lf 837769591349788726) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287299617) (lf 720650712538939400) (lf 53332287299617) (lf 53332287299617)) (lf 3252619)) (node (node (lf 121506572230805) (lf 123159530176596) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 981886980193992762) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023669) (lf 7010483400919983849484) (lf 2023669) (lf 2023669)) (lf 1138790))) (node (node (node (lf 1204359) (lf 864793387331960843) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 1008892084881113116) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698569923) (lf 8456552524) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 7305631313796454940698) (lf 3277079) (lf 3277079))) (node (node (lf 81000834017446539126980612) (lf 1008926169741606923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 20669825044) (lf 1117015860944044072) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066907) (lf 134702523695130) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260743) (lf 999907981276201030) (lf 3260743) (lf 3260743))) (node (node (lf 116558702747780) (lf 105565330604086) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926223028256) (lf 954863182198439990) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024035) (lf 882806691161735176) (lf 6913024035) (lf 6913024035)) (lf 3359103)) (node (node (lf 2214846491) (lf 125359358771296) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 8412616123096857378880) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 101164465651724) (lf 8121147479) (lf 8121147479)) (lf 954848888546885643))) (node (node (node (lf 4630618117) (lf 105558217064459) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 94563771711528) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510330671253) (lf 1117009263874326612) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277089) (lf 7305649331493499338784) (lf 3277089) (lf 3277089))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653868811560468630) (lf 8265006130714777223212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 134704671424600) (lf 6241820749) (lf 6241820749)) (lf 3424597)) (node (node (lf 85231410240267290920763402) (lf 125356808634426) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 909801896888844296) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 11543863340)) (node (node (lf 14966579355) (lf 85768752398364) (lf 14966579355) (lf 14966579355)) (node (lf 5973286921) (lf 8412697187890150195264) (lf 5973286921) (lf 5973286921)) (node (lf 136905573990584) (lf 6272613642368306118676) (lf 136905573990584) (lf 136905573990584)) (lf 105562444922920))) (node (node (node (lf 188423) (lf 109960223506504) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 1116994970222805032) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106603593) (lf 1026940568653824090) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375413) (lf 747687703466000420) (lf 3375413) (lf 3375413))) (node (node (lf 1187981) (lf 119857237147676) (lf 1187981) (lf 1187981)) (node (lf 855787295844221098) (lf 9150539918246993887276) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 105784551419033653416149022) (lf 7969660047360073564168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 13422477384) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505150469) (lf 900822185827434554) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859755) (lf 7969660049559096819724) (lf 1859755) (lf 1859755)) (lf 14228217940)) (node (node (lf 1008894837821505680) (lf 7084387479601361141788) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14698504387) (lf 9150539933640156676168) (lf 14698504387) (lf 14698504387)) (node (lf 3195139) (lf 882806691967041556) (lf 3195139) (lf 3195139)) (lf 819749693805658123)))) (node (node (node (node (lf 155655) (lf 100061329932299) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 1026906483658948636) (lf 55528357437477) (lf 55528357437477)) (node (lf 101553310987325458780586000) (lf 136347495612492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211535) (lf 828753600967917590) (lf 3211535) (lf 3211535))) (node (node (lf 352267) (lf 1117009265149542484) (lf 352267) (lf 352267)) (node (lf 483379) (lf 1008922871206674472) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 1103464382010146836) (lf 1794139) (lf 1794139)) (node (lf 3473729) (lf 8191246172719034187814) (lf 3473729) (lf 3473729))) (node (node (lf 46731190509587) (lf 100067101294636) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823216672815) (lf 8264979114614571089974) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944727638820388896) (lf 7305649318299359805448) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3449251)) (node (node (lf 121506840682645) (lf 14228111444) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687899719) (lf 9150593969139103825978) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 828752500785184780) (lf 2023635) (lf 2023635)) (lf 16644137080))) (node (node (node (lf 1335435) (lf 102259682131979) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 8412697168098940895260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933972369429) (lf 116555078352980) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 702640716170477700) (lf 1117012562409111563) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578646) (lf 125352782102568) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 1103490771094913056) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260747) (lf 8191246185913173721150) (lf 3260747) (lf 3260747))) (node (node (lf 10256777044239291965446) (lf 12214517814) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691421857) (lf 954863182332723254) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859779) (lf 999900281473581064) (lf 1859779) (lf 1859779)) (lf 3506559)) (node (node (lf 2080595991) (lf 15301656676) (lf 2080595991) (lf 2080595991)) (node (lf 5973286983) (lf 981890277923455040) (lf 5973286983) (lf 5973286983)) (node (lf 8523800631) (lf 8191264172823892541452) (lf 8523800631) (lf 8523800631)) (lf 1008892084880637963))) (node (node (node (lf 9463472261) (lf 981890277923356683) (lf 9463472261) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 94564845453352) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 9003002017000365523092) (lf 1117012562409111638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227943) (lf 7305676353091263610912) (lf 3227943) (lf 3227943))) (node (node (lf 1302667) (lf 9329164390) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 9150485875051465343020) (lf 16644513974) (lf 16644513974)) (node (lf 14832853205) (lf 5460866824533992112136) (lf 14832853205) (lf 14832853205)) (lf 3359063)) (node (node (lf 87421711769747) (lf 109964048269376) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 1026920777444524086) (lf 15235326147) (lf 15235326147)) (node (lf 8121016421) (lf 5534689831825006821388) (lf 8121016421) (lf 8121016421)) (lf 12483354682)) (node (node (lf 8191210140627843104918) (lf 8412490002516081475612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502109321) (lf 9150593972437638709312) (lf 119310502109321) (lf 119310502109321)) (node (lf 893021) (lf 7969714097152671875092) (lf 893021) (lf 893021)) (lf 119852807553035))) (node (node (node (lf 1237127) (lf 119852807847947) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 981890277923356712) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526426882121) (lf 1026943867188707424) (lf 66526426882121) (lf 66526426882121)) (node (lf 3506485) (lf 891813892295540772) (lf 3506485) (lf 3506485))) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 8412697176895033917484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160269373598) (lf 8191029983444245594120) (lf 123160269373598) (lf 123160269373598)) (lf 3514795)) (node (node (lf 15944730714125) (lf 13422608456) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115943860034904068) (lf 954865381221695546) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7315693645) (lf 6051225687487578062860) (lf 7315693645) (lf 7315693645)) (lf 14630838362)) (node (node (lf 1335331) (lf 8043618171436002656284) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 981894678385999944) (lf 44535388921869) (lf 44535388921869)) (node (lf 3318163) (lf 999900282278887444) (lf 3318163) (lf 3318163)) (lf 954857684640038923)))) (node (node (node (node (lf 548883) (lf 1008906378532012043) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 954848888681562140) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396644407632368042000) (lf 1117012562409111628) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3326223) (lf 999900282413105174) (lf 3326223) (lf 3326223))) (node (node (lf 1400971) (lf 123154362794070) (lf 1400971) (lf 1400971)) (node (lf 12550856883) (lf 116556688949288) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 738671711003901972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178821) (lf 891817192172601406) (lf 3178821) (lf 3178821))) (node (node (lf 10182981046450943836164) (lf 116559775957036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911309471) (lf 7822284278442500816950) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709958095064) (lf 828753600028393480) (lf 123709958095064) (lf 123709958095064)) (lf 3219847)) (node (node (lf 121506572181645) (lf 835670) (lf 121506572181645) (lf 121506572181645)) (node (lf 109964519030918) (lf 1026922978078392378) (lf 109964519030918) (lf 109964519030918)) (node (lf 1728691) (lf 828753600296828940) (lf 1728691) (lf 1728691)) (lf 85764591550475))) (node (node (node (lf 1597603) (lf 1026922976333217803) (lf 1597603) (lf 1597603)) (node (lf 11208507526) (lf 1008892086894460956) (lf 11208507526) (lf 11208507526)) (node (lf 12544200349672429731860) (lf 981901275455766612) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3375389) (lf 909828290133966874) (lf 3375389) (lf 3375389))) (node (node (lf 139275) (lf 1026943867054456843) (lf 139275) (lf 139275)) (node (lf 101717107859607) (lf 8043600165833586163756) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 101166210834470) (lf 1810525) (lf 1810525)) (node (lf 3490125) (lf 972885277557784644) (lf 3490125) (lf 3490125))) (node (node (lf 86871553228934) (lf 12214648886) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559225) (lf 954863183406465078) (lf 12953559225) (lf 12953559225)) (node (lf 59930162520133) (lf 7453367386077380771848) (lf 59930162520133) (lf 59930162520133)) (lf 136348770959367)) (node (node (lf 6375596055) (lf 1032294) (lf 6375596055) (lf 6375596055)) (node (lf 5436416069) (lf 954868679890862144) (lf 5436416069) (lf 5436416069)) (node (lf 16712130743) (lf 6125012668180596998164) (lf 16712130743) (lf 16712130743)) (lf 1116978477548142603))) (node (node (node (lf 10000375941) (lf 105562176798784) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 954863182198259752) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 1117015860944044118) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195179) (lf 7305766425083811184672) (lf 3195179) (lf 3195179))) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 1008900880974053420) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 7305541231908302716936) (lf 14832803997) (lf 14832803997)) (lf 3359067)) (node (node (lf 120407060603027) (lf 119859653066816) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 864793388137316410) (lf 15235375299) (lf 15235375299)) (node (lf 8121016361) (lf 6124985642184786214924) (lf 8121016361) (lf 8121016361)) (lf 12885426187)) (node (node (lf 10625756950164884652048) (lf 6863008536317934354460) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118760746303624) (lf 1116998268758048832) (lf 118760746303624) (lf 118760746303624)) (node (lf 1810621) (lf 7231862348601457147924) (lf 1810621) (lf 1810621)) (lf 125353654517800))) (node (node (node (lf 9740205138888510980100) (lf 125351037075467) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12684992653) (lf 1116998268757737512) (lf 12684992653) (lf 12684992653)) (node (lf 66526963769417) (lf 1117015861346893920) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424567) (lf 891802891542118436) (lf 3424567) (lf 3424567))) (node (node (lf 1812127763) (lf 12482723880) (lf 1812127763) (lf 1812127763)) (node (lf 12953559213) (lf 1008900882987483180) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 7231817306008113594376) (lf 1843297) (lf 1843297)) (lf 3539301)) (node (node (lf 10478164982626875817996) (lf 704588) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125908377215173) (lf 954865381355978810) (lf 125908377215173) (lf 125908377215173)) (node (lf 974931) (lf 7010456379322219577356) (lf 974931) (lf 974931)) (lf 15033491552)) (node (node (lf 3422871587) (lf 7379562406379015110684) (lf 3422871587) (lf 3422871587)) (node (lf 44535388872717) (lf 9150611991234194735176) (lf 44535388872717) (lf 44535388872717)) (node (lf 3178761) (lf 8191237155624174780436) (lf 3178761) (lf 3178761)) (lf 1026915279751708683)))) (node (node (node (node (lf 1204357) (lf 1116992771199516683) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 954848889755303964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 123153758814284) (lf 6107619411) (lf 6107619411)) (node (lf 3277077) (lf 6125039693076896153626) (lf 3277077) (lf 3277077))) (node (node (lf 42334217674757) (lf 136348502523990) (lf 42334217674757) (lf 42334217674757)) (node (lf 12550824083) (lf 1026940568519524392) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 1103486372243030036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3342661) (lf 891820490707484740) (lf 3342661) (lf 3342661))) (node (node (lf 954848892909928580) (lf 11543560236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935550622) (lf 8412580088802280210486) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709823844512) (lf 8191102041038283653128) (lf 123709823844512) (lf 123709823844512)) (lf 3441021)) (node (node (lf 8117414157133615939724) (lf 125358956118106) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1646665) (lf 900825483691229248) (lf 1646665) (lf 1646665)) (node (lf 2007253) (lf 7453250294686092181516) (lf 2007253) (lf 2007253)) (lf 837755296490422283))) (node (node (node (lf 1409359877) (lf 1116994971498381370) (lf 1409359877) (lf 1409359877)) (node (lf 2751782949) (lf 1116978477951549468) (lf 2751782949) (lf 2751782949)) (node (lf 119311307530437) (lf 1008922873220038740) (lf 119311307530437) (lf 119311307530437)) (node (lf 3522845) (lf 882790194729222170) (lf 3522845) (lf 3522845))) (node (node (lf 385035) (lf 1117015860944044043) (lf 385035) (lf 385035)) (node (lf 9076653869361651925158) (lf 7379562415175108132908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 134702926594110) (lf 6241869853) (lf 6241869853)) (node (lf 3260753) (lf 8191327255104513048646) (lf 3260753) (lf 3260753))) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (node (lf 869299194305118368) (lf 100062403936310) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134568224772871192612) (lf 7453376393276635529224) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 1105960)) (node (node (lf 12819112095) (lf 954848888546983964) (lf 12819112095) (lf 12819112095)) (node (lf 4899512329) (lf 1008911876090413120) (lf 4899512329) (lf 4899512329)) (node (lf 136905775325369) (lf 7305604288900155785236) (lf 136905775325369) (lf 136905775325369)) (lf 102258474024971))) (node (node (node (lf 13221666949) (lf 105562176995392) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 102260353220648) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038939215151174) (lf 136347898544214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391789) (lf 891800692518862880) (lf 3391789) (lf 3391789))) (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (node (lf 11585104749883086422042) (lf 954857684774584364) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701915) (lf 6124985639985762959368) (lf 69825498701915) (lf 69825498701915)) (lf 3490139)) (node (node (lf 120409073868947) (lf 136352327729216) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 8412580091001303466042) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778593321) (lf 7231790286609372577804) (lf 6778593321) (lf 6778593321)) (lf 622603)) (node (node (lf 123705863938193) (lf 8043600157037493141532) (lf 123705863938193) (lf 123705863938193)) (node (lf 50032947060803) (lf 1008916274136842312) (lf 50032947060803) (lf 50032947060803)) (node (lf 14093884496544902398014) (lf 8191093040436098662420) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 136347495235595))) (node (node (node (lf 79174032212100) (lf 8456339467) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 109959619084328) (lf 4228243495) (lf 4228243495)) (node (lf 136903762026697) (lf 134700510175258) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473723) (lf 882806693175001126) (lf 3473723) (lf 3473723))) (node (node (lf 14161191059) (lf 14227767336) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1116987273641771052) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 6051252706886319079432) (lf 53332690018337) (lf 53332690018337)) (lf 3359091)) (node (node (lf 88521223397517) (lf 16643981388) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276696404162) (lf 981886979388653626) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 811091) (lf 6051252709085342334988) (lf 811091) (lf 811091)) (lf 15301640203)) (node (node (lf 12013838499) (lf 900805692481929244) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939109294114897932) (lf 981901273039798348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 3293449) (lf 972858889278717972) (lf 3293449) (lf 3293449)) (lf 837769590141796363))))) (node (node (node (node (node (lf 155653) (lf 100064886882358) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 954848888547278876) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 116556688949324) (lf 6375989323) (lf 6375989323)) (node (lf 3260685) (lf 8191048005539336503318) (lf 3260685) (lf 3260685))) (node (node (lf 1138699) (lf 1026937269984591883) (lf 1138699) (lf 1138699)) (node (lf 12886311056) (lf 6845726760) (lf 12886311056) (lf 12886311056)) (node (lf 136354006204616) (lf 1103463281961631756) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375425) (lf 999900283486847014) (lf 3375425) (lf 3375425))) (node (node (lf 14161240211) (lf 835624) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 7822257256844736544822) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 6272631650169745866760) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375481)) (node (node (lf 121506572230797) (lf 125358553464916) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696404100) (lf 9150566947541339553850) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2007251) (lf 7305631306099873546252) (lf 2007251) (lf 2007251)) (lf 16643981319))) (node (node (node (lf 1335431) (lf 864793392365174842) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 1026906483659030556) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569875) (lf 136347898544204) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 7969714100451206758426) (lf 3293463) (lf 3293463))) (node (node (lf 95118293082253) (lf 1008926172627337306) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 123153758814248) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 101165405528090) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162443) (lf 118759604551760) (lf 3162443) (lf 3162443))) (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (node (lf 21475368992) (lf 100061330112566) (lf 21475368992) (lf 21475368992)) (node (lf 1876195) (lf 891813890416492552) (lf 1876195) (lf 1876195)) (lf 3383707)) (node (node (lf 2214846487) (lf 15033221216) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 9150485886046581620800) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121147447) (lf 7231979437793722482700) (lf 8121147447) (lf 8121147447)) (lf 954848892238331932))) (node (node (node (lf 2483200005) (lf 954868679756480523) (lf 2483200005) (lf 2483200005)) (node (lf 32438613270563) (lf 981879282806915112) (lf 32438613270563) (lf 32438613270563)) (node (lf 9003002018649834406084) (lf 116556689096788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326241) (lf 8191093047033168429088) (lf 3326241) (lf 3326241))) (node (node (lf 1187979) (lf 125352782102539) (lf 1187979) (lf 1187979)) (node (lf 136902151184567) (lf 9150449846254446313516) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 134705074077790) (lf 6241820701) (lf 6241820701)) (lf 3473749)) (node (node (lf 85232590831888008332066826) (lf 12483084346) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8412724203990356328502) (lf 13356277955) (lf 13356277955)) (node (lf 134155788124324) (lf 972852292208951304) (lf 134155788124324) (lf 134155788124324)) (lf 12214919222)) (node (node (lf 12819095703) (lf 1116978477548240924) (lf 12819095703) (lf 12819095703)) (node (lf 119310502125765) (lf 981890278728876096) (lf 119310502125765) (lf 119310502125765)) (node (lf 1040507) (lf 828750302298767380) (lf 1040507) (lf 1040507)) (lf 9060319272))) (node (node (node (lf 319495) (lf 116553870311435) (lf 319495) (lf 319495)) (node (lf 1351139264859242508) (lf 102263037575208) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 66526426882133) (lf 9150612001129799385178) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 8191102056431446442020) (lf 3391797) (lf 3391797))) (node (node (lf 10805715081) (lf 123155772080156) (lf 10805715081) (lf 10805715081)) (node (lf 855787295844221082) (lf 954857687458938924) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424395685918) (lf 828744803935240200) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342687)) (node (node (lf 1286173) (lf 119860189937736) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 8265042167208377647162) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1663147) (lf 8191020978444014092300) (lf 1663147) (lf 1663147)) (lf 1106006)) (node (node (lf 1008911880453079196) (lf 837755297698627612) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119860392116362) (lf 1008916274136924232) (lf 119860392116362) (lf 119860392116362)) (node (lf 3227907) (lf 891813891221798932) (lf 3227907) (lf 3227907)) (lf 837764092583575563)))) (node (node (node (node (lf 155659) (lf 100064886964278) (lf 155659) (lf 155659)) (node (lf 6778331173) (lf 85768752693276) (lf 6778331173) (lf 6778331173)) (node (lf 12396576851988690042896) (lf 1008926169741606988) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244303) (lf 8191102048734865047574) (lf 3244303) (lf 3244303))) (node (node (lf 614411) (lf 116556688949259) (lf 614411) (lf 614411)) (node (lf 417827) (lf 1026937269984591912) (lf 417827) (lf 417827)) (node (lf 52232909840411) (lf 1103466581033435156) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506497) (lf 8191327237512327004198) (lf 3506497) (lf 3506497))) (node (node (lf 46731190509573) (lf 105564659515436) (lf 46731190509573) (lf 46731190509573)) (node (lf 96111964126363120197550110) (lf 8412553067204515938358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212121) (lf 738665111048454152) (lf 123710025212121) (lf 123710025212121)) (lf 3506553)) (node (node (lf 103914654638221) (lf 14630469718) (lf 103914654638221) (lf 103914654638221)) (node (lf 98530627489893313900199942) (lf 1008908579568877626) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 7453223273088327909388) (lf 2023603) (lf 2023603)) (lf 1106046))) (node (node (node (lf 1597579) (lf 954865381221548043) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 9150566931048665137180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 46734814781461) (lf 8265123246295321624660) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244315) (lf 7010510430214329516058) (lf 3244315) (lf 3244315))) (node (node (lf 774698310208405636) (lf 1117012563684425818) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957927) (lf 136347495743528) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253801626) (lf 1103475378200330276) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3342667) (lf 891820483728162884) (lf 3342667) (lf 3342667))) (node (node (lf 84023517546408279781031942) (lf 119858981978166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575609) (lf 8043735279319965663286) (lf 12953575609) (lf 12953575609)) (node (lf 1859747) (lf 7305766411889671651336) (lf 1859747) (lf 1859747)) (lf 3539327)) (node (node (lf 4228112411) (lf 136354743648356) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 1008911876090331200) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798679) (lf 5682272796012252938260) (lf 7986798679) (lf 7986798679)) (lf 1008892087766876188))) (node (node (node (lf 10000343173) (lf 1008911876090232843) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 1116987273641295912) (lf 102815948431523) (lf 102815948431523)) (node (lf 9003002018649834291348) (lf 119855223881814) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260711) (lf 855785095008075808) (lf 3260711) (lf 3260711))) (node (node (lf 1302663) (lf 136347898544139) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 900814491930394668) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 5682227753418909384712) (lf 14832853149) (lf 14832853149)) (lf 3424599)) (node (node (lf 102815008792731) (lf 12885524544) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 1026920779055136822) (lf 13624729795) (lf 13624729795)) (node (lf 6913040457) (lf 5682263784414951669772) (lf 6913040457) (lf 6913040457)) (lf 12482723851)) (node (node (lf 1318945) (lf 774704904660156444) (lf 1318945) (lf 1318945)) (node (lf 118760746303684) (lf 1008911878103760960) (lf 118760746303684) (lf 118760746303684)) (node (lf 208915397443676) (lf 6125057704176870785044) (lf 208915397443676) (lf 208915397443676)) (lf 123154362794024))) (node (node (node (lf 1368199) (lf 119856096297036) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1008911876090232872) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 9150612004428334268512) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522869) (lf 909828290805055524) (lf 3522869) (lf 3522869))) (node (node (lf 1543675923) (lf 10470015004) (lf 1543675923) (lf 1543675923)) (node (lf 12953559227) (lf 9150566939844758159404) (lf 12953559227) (lf 12953559227)) (node (lf 123160269373598) (lf 5903651732698609958920) (lf 123160269373598) (lf 123160269373598)) (lf 3424613)) (node (node (lf 18143888187405) (lf 136352864600136) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 1008908577555447866) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315693613) (lf 6125012663782550487052) (lf 7315693613) (lf 7315693613)) (lf 14630469643)) (node (node (lf 2617548835) (lf 8264979100320919928860) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 8412724213885960978504) (lf 42336231399437) (lf 42336231399437)) (node (lf 3449251) (lf 7453367392674450538516) (lf 3449251) (lf 3449251)) (lf 981879282806915083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381418037302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8043735265026314502172) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 1026943867054456908) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 8191210135125922136086) (lf 3178773) (lf 3178773))) (node (node (lf 1663115) (lf 123151745466379) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 123151745466408) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 1103475377126588436) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195205) (lf 104465953325118) (lf 3195205) (lf 3195205))) (node (node (lf 117108525670547) (lf 11543429164) (lf 117108525670547) (lf 117108525670547)) (node (lf 864796144299327646) (lf 864791189785149494) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1013431976714764448) (lf 7010510420318724866056) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375485)) (node (node (lf 6936696433977169445004) (lf 16643981398) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 109964519030918) (lf 1116994970223165498) (lf 109964519030918) (lf 109964519030918)) (node (lf 1108019663920054450) (lf 7453232280287582666764) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 774704900767711243))) (node (node (node (lf 7158066364012550996100) (lf 1026922978950807610) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 9150611967044938924060) (lf 100066766635142) (lf 100066766635142)) (node (lf 12544182333624451366932) (lf 8412724220483030745172) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3391773) (lf 999900282681540634) (lf 3391773) (lf 3391773))) (node (node (lf 253969) (lf 1026943869671735392) (lf 253969) (lf 253969)) (node (lf 135802102669479) (lf 8412535047308448284716) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 134701315129382) (lf 6510321755) (lf 6510321755)) (node (lf 3178833) (lf 999906875724660804) (lf 3178833) (lf 3178833))) (node (node (lf 100065692762246) (lf 136351656640566) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115557171361) (lf 954863185017077814) (lf 106115557171361) (lf 106115557171361)) (node (lf 55531981545509) (lf 882780299124572168) (lf 55531981545509) (lf 55531981545509)) (lf 10470088732)) (node (node (lf 6375858207) (lf 16644030584) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 8043735284817523802176) (lf 44535120437257) (lf 44535120437257)) (node (lf 16645021878) (lf 6272586620770541846548) (lf 16645021878) (lf 16645021878)) (lf 1116978478823964700))) (node (node (node (lf 11074117765) (lf 105562445234240) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 981884780365135912) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 47834326425623) (lf 123153758814294) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244331) (lf 7305793446681575456800) (lf 3244331) (lf 3244331))) (node (node (lf 2214731789) (lf 100066027552796) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909034) (lf 1026915279751970860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008927827197329564) (lf 5682263782215928414216) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3391835)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 7822284280641524072506) (lf 1613893) (lf 1613893)) (node (lf 6912811049) (lf 6272559594774731063308) (lf 6912811049) (lf 6912811049)) (lf 13422878792)) (node (node (lf 106113677910173) (lf 7084369465202851627036) (lf 106113677910173) (lf 106113677910173)) (node (lf 118760746287240) (lf 105561572819008) (lf 118760746287240) (lf 118760746287240)) (node (lf 16376365244) (lf 7305649324896429572116) (lf 16376365244) (lf 16376365244)) (lf 9060532264))) (node (node (node (lf 79791760605864921497911300) (lf 125353654517836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846771849111306380) (lf 1026930672914726952) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12691792317210438565960) (lf 1117018059967348836) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3359035) (lf 8191327236412815376420) (lf 3359035) (lf 3359035))) (node (node (lf 10134659219) (lf 12885426216) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 1026915279886385196) (lf 12953559197) (lf 12953559197)) (node (lf 53332690051161) (lf 7305604282303086018568) (lf 53332690051161) (lf 53332690051161)) (lf 3342697)) (node (node (lf 10478164980977407000588) (lf 15033172044) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111478853765) (lf 8043735281518988918842) (lf 117111478853765) (lf 117111478853765)) (node (lf 974899) (lf 7305604284502109274124) (lf 974899) (lf 974899)) (lf 15033171979)) (node (node (lf 3422904355) (lf 8043645193033766928412) (lf 3422904355) (lf 3422904355)) (node (lf 59928820162573) (lf 1026930674659786824) (lf 59928820162573) (lf 59928820162573)) (node (lf 3211529) (lf 891794095449096212) (lf 3211529) (lf 3211529)) (lf 1116987273641295883)))) (node (node (node (node (lf 1335429) (lf 1116992772475125814) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 9150539909450900865052) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698586323) (lf 125351171489868) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 6272613645666841002010) (lf 3162391) (lf 3162391))) (node (node (lf 42334217805837) (lf 136347495612427) (lf 42334217805837) (lf 42334217805837)) (node (lf 20669939748) (lf 119853613269032) (lf 20669939748) (lf 20669939748)) (node (lf 121510733439179) (lf 134702523662358) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162439) (lf 107764488208452) (lf 3162439) (lf 3162439))) (node (node (lf 116558702747794) (lf 136350985551916) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015844192414) (lf 864791190858891318) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859683) (lf 7305676339897124077576) (lf 1859683) (lf 1859683)) (lf 3473789)) (node (node (lf 8117414155484147122316) (lf 14630568026) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453701) (lf 7822320312737077985344) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023543) (lf 8191120057635816423436) (lf 2023543) (lf 2023543)) (lf 864776894657298443))) (node (node (node (lf 2483101701) (lf 102263037575179) (lf 2483101701) (lf 2483101701)) (node (lf 2751782921) (lf 819749693805658152) (lf 2751782921) (lf 2751782921)) (node (lf 121510599237829) (lf 1026937270118940756) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178785) (lf 891797393983979546) (lf 3178785) (lf 3178785))) (node (node (lf 385055) (lf 123153758814219) (lf 385055) (lf 385055)) (node (lf 9076653869361651925142) (lf 864785691555921964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 134703329247300) (lf 6510321749) (lf 6510321749)) (lf 3342673)) (node (node (lf 50031738724379) (lf 116560715481146) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8265123229802647207990) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 891787498379329544) (lf 125909316706469) (lf 125909316706469)) (lf 327691)) (node (node (lf 14966595743) (lf 85767678656540) (lf 14966595743) (lf 14966595743)) (node (lf 5973352521) (lf 105559962075200) (lf 5973352521) (lf 5973352521)) (node (lf 136905708437720) (lf 7969687075554907602964) (lf 136905708437720) (lf 136905708437720)) (lf 102263909990440))) (node (node (node (lf 13221798021) (lf 105561572507659) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 981886979388424232) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511432038939215151126) (lf 8412724223781565628506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440941) (lf 972865486348484640) (lf 3440941) (lf 3440941))) (node (node (lf 5436088337) (lf 10469605404) (lf 5436088337) (lf 5436088337)) (node (lf 105016045559979) (lf 8043735273822407524396) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 7231790284410349322248) (lf 69825498701911) (lf 69825498701911)) (lf 3539291)) (node (node (lf 6862900449933387776138) (lf 12885934144) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 864793389882146874) (lf 55530505183301) (lf 55530505183301)) (node (lf 8120770601) (lf 7305577262904345001996) (lf 8120770601) (lf 8120770601)) (lf 1138764)) (node (node (lf 123708011454621) (lf 8264961085922410414108) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 1117002666804346952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1720444884831944766) (lf 828753600833699860) (lf 1720444884831944766) (lf 1720444884831944766)) (lf 136348770959400))) (node (node (node (lf 900799099506311300) (lf 116557561380948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953428113) (lf 116553870311464) (lf 12953428113) (lf 12953428113)) (node (lf 136904298930377) (lf 1103463281693196296) (lf 136904298930377) (lf 136904298930377)) (node (lf 3506491) (lf 891813892429758502) (lf 3506491) (lf 3506491))) (node (node (lf 10403111059) (lf 704552) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 1116987274044571692) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 6125039683181291503624) (lf 53332689952801) (lf 53332689952801)) (lf 3391859)) (node (node (lf 103914654638235) (lf 1032268) (lf 103914654638235) (lf 103914654638235)) (node (lf 954873085387358340) (lf 102261427191866) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 811059) (lf 6125039685380314759180) (lf 811059) (lf 811059)) (lf 15301959780)) (node (node (lf 15235063971) (lf 900805693153017884) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 1008922871206674508) (lf 5436465227) (lf 5436465227)) (node (lf 3326217) (lf 5903651740395191353366) (lf 3326217) (lf 3326217)) (lf 837769595577647158))))) (node (node (node (node (node (lf 286725) (lf 954863182198259723) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 981870486714155036) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 119852807929932) (lf 6375989319) (lf 6375989319)) (node (lf 3326221) (lf 6125039690877872898070) (lf 3326221) (lf 3326221))) (node (node (lf 106507) (lf 1026937272601968724) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 136347495530536) (lf 1466419) (lf 1466419)) (node (lf 136354476007624) (lf 1103475376589717516) (lf 136354476007624) (lf 136354476007624)) (node (lf 3408193) (lf 7305793449980110340134) (lf 3408193) (lf 3408193))) (node (node (lf 7748434236364146507923) (lf 16643981352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148527) (lf 837769592020877366) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600517664) (lf 828752500516749320) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408249)) (node (node (lf 88521223348365) (lf 14227914836) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 8412724206189379584058) (lf 1630279) (lf 1630279)) (node (lf 2007219) (lf 7969714092754625363980) (lf 2007219) (lf 2007219)) (lf 16644104312))) (node (node (node (lf 1597575) (lf 900822189115768890) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 1116978477548617756) (lf 56628540203047) (lf 56628540203047)) (node (lf 981901281160872082) (lf 1008922871206690900) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326231) (lf 828752501724708890) (lf 3326231) (lf 3326231))) (node (node (lf 95118293049477) (lf 1026940568519524363) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307581975) (lf 125351171489832) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 1103492969715548186) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195211) (lf 122058139484240) (lf 3195211) (lf 3195211))) (node (node (lf 10256632915856606773254) (lf 12214435894) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691421881) (lf 981884780365316150) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 101164197216264) (lf 15369789635) (lf 15369789635)) (lf 3408255)) (node (node (lf 4228128799) (lf 136354475212896) (lf 4228128799) (lf 4228128799)) (node (lf 5436416071) (lf 900825487046672448) (lf 5436416071) (lf 5436416071)) (node (lf 8523800679) (lf 7453376395475658784780) (lf 8523800679) (lf 8523800679)) (lf 85767678558219))) (node (node (node (lf 4630683653) (lf 105562176667712) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1008900880973791272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406036) (lf 1008926169741606998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162407) (lf 828753601639006240) (lf 3162407) (lf 3162407))) (node (node (lf 1187975) (lf 125353654730852) (lf 1187975) (lf 1187975)) (node (lf 12886417590) (lf 8265042159511796252716) (lf 12886417590) (lf 12886417590)) (node (lf 6241755165) (lf 1103490773510832196) (lf 6241755165) (lf 6241755165)) (lf 3490133)) (node (node (lf 85232590957989897477251082) (lf 136351925076026) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 1008906378935009334) (lf 13624713411) (lf 13624713411)) (node (lf 6913024071) (lf 999873890375827464) (lf 6913024071) (lf 6913024071)) (lf 12214255627)) (node (node (lf 14966579351) (lf 7379472334386467536924) (lf 14966579351) (lf 14966579351)) (node (lf 110514274869385) (lf 9150566950839874437184) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007707) (lf 7010483405318030360596) (lf 1007707) (lf 1007707)) (lf 116553870016523))) (node (node (node (lf 581639) (lf 116557561364556) (lf 581639) (lf 581639)) (node (lf 11611234469) (lf 900825483422728232) (lf 11611234469) (lf 11611234469)) (node (lf 53332287348809) (lf 1026940570264436826) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424565) (lf 828755800930730020) (lf 3424565) (lf 3424565))) (node (node (lf 1187977) (lf 125354795368476) (lf 1187977) (lf 1187977)) (node (lf 855787295844155546) (lf 1008900880974135340) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195679) (lf 7305586267904576503816) (lf 123710025195679) (lf 123710025195679)) (lf 3408225)) (node (node (lf 18143888236565) (lf 123158724870216) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 9150485882748046737466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15235375275) (lf 5682272791614206427148) (lf 15235375275) (lf 15235375275)) (lf 704523)) (node (node (lf 1008911880453079184) (lf 7822257242551085383708) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388921925) (lf 1117002666804428872) (lf 44535388921925) (lf 44535388921925)) (node (lf 3260675) (lf 101165002522644) (lf 3260675) (lf 3260675)) (lf 864785690750451723)))) (node (node (node (node (lf 286731) (lf 981884780365135883) (lf 286731) (lf 286731)) (node (lf 6778363941) (lf 1116978477548535836) (lf 6778363941) (lf 6778363941)) (node (lf 12396644407632502292496) (lf 1026940568519524428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3260687) (lf 891813891356016662) (lf 3260687) (lf 3260687))) (node (node (lf 1155211) (lf 116557561708628) (lf 1155211) (lf 1155211)) (node (lf 417811) (lf 116555078336552) (lf 417811) (lf 417811)) (node (lf 104576584825608357357961290) (lf 1103469879568367636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522881) (lf 855785095679164458) (lf 3522881) (lf 3522881))) (node (node (lf 5704491029) (lf 109962706092076) (lf 5704491029) (lf 5704491029)) (node (lf 106115691405495) (lf 837769593094619190) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025179297) (lf 8191093033839028895752) (lf 123710025179297) (lf 123710025179297)) (lf 3539321)) (node (node (lf 121506840682637) (lf 15033172054) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 1026922976467779642) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859795) (lf 8191093036038052151308) (lf 1859795) (lf 1859795)) (lf 1032203))) (node (node (node (lf 1335443) (lf 102260353220619) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 8412697198885266473044) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 7453232287984164061210) (lf 3277083) (lf 3277083))) (node (node (lf 774704907479523466) (lf 119855223881739) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015777091751) (lf 8456552488) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 134702523777060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391821) (lf 8191246189211708604484) (lf 3391821) (lf 3391821))) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691389089) (lf 8265096208204882935862) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 855758701360300040) (lf 1876069) (lf 1876069)) (lf 1105931)) (node (node (lf 6375596059) (lf 15301853284) (lf 6375596059) (lf 6375596059)) (node (lf 4899528713) (lf 105559961993280) (lf 4899528713) (lf 4899528713)) (node (lf 7986798647) (lf 6051207677487115059220) (lf 7986798647) (lf 7986798647)) (lf 1026906483658555403))) (node (node (node (lf 11074084997) (lf 1026926274868150283) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 94566456066088) (lf 11611234467) (lf 11611234467)) (node (lf 52232775721031) (lf 1026943867054456918) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 891813892027105312) (lf 3309863) (lf 3309863))) (node (node (lf 86871083401350) (lf 136348771008632) (lf 86871083401350) (lf 86871083401350)) (node (lf 16644571321) (lf 954857684640301100) (lf 16644571321) (lf 16644571321)) (node (lf 15101305045) (lf 5903588682303826657288) (lf 15101305045) (lf 15101305045)) (lf 3490135)) (node (node (lf 120407194837147) (lf 116561118134336) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 100064014680118) (lf 14161600707) (lf 14161600707)) (node (lf 6913040425) (lf 5903624713299868942348) (lf 6913040425) (lf 6913040425)) (lf 12483387450)) (node (node (lf 53330676293661) (lf 9150359765465805717532) (lf 53330676293661) (lf 53330676293661)) (node (lf 972888033719779464) (lf 1026926275002662976) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007261) (lf 828752501322055700) (lf 2007261) (lf 2007261)) (lf 123151745089547))) (node (node (node (lf 1630343) (lf 123151745384459) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 1026926274868150312) (lf 12684992677) (lf 12684992677)) (node (lf 66526963769429) (lf 1026943868799320160) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359031) (lf 101166076264484) (lf 3359031) (lf 3359031))) (node (node (lf 1812111379) (lf 11543085096) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 8412724198492798189612) (lf 12685107373) (lf 12685107373)) (node (lf 15034212510) (lf 6051225685288554807304) (lf 15034212510) (lf 15034212510)) (lf 3457381)) (node (node (lf 51129505521685) (lf 13422805064) (lf 51129505521685) (lf 51129505521685)) (node (lf 125907571876035) (lf 1116994970222952506) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315497005) (lf 6272586616372495335436) (lf 7315497005) (lf 7315497005)) (lf 14630871130)) (node (node (lf 2885984291) (lf 8412553052910864777244) (lf 2885984291) (lf 2885984291)) (node (lf 51132727140421) (lf 9150593976835685220424) (lf 51132727140421) (lf 51132727140421)) (node (lf 3514795) (lf 882786896194338836) (lf 3514795) (lf 3514795)) (lf 1008900880973791243)))) (node (node (node (node (lf 1106053) (lf 1026920777309929483) (lf 1106053) (lf 1106053)) (node (lf 94569074278532) (lf 8265096193911231774748) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839167571) (lf 123152148201548) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 891795194960723990) (lf 3195157) (lf 3195157))) (node (node (lf 1155085) (lf 125351037157387) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 125351037157416) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 134702523645972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227973) (lf 972881985465417790) (lf 3227973) (lf 3227973))) (node (node (lf 117108525670533) (lf 119858310889516) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935583414) (lf 8043645207327418089526) (lf 105565935583414) (lf 105565935583414)) (node (lf 123709958095008) (lf 7305658325498614562824) (lf 123709958095008) (lf 123709958095008)) (lf 3391869)) (node (node (lf 8117288054694580748428) (lf 1032278) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13423403142) (lf 102263037935674) (lf 13423403142) (lf 13423403142)) (node (lf 2040053) (lf 7010528436916257636364) (lf 2040053) (lf 2040053)) (lf 819740897712504843))) (node (node (node (lf 1089541) (lf 102263910350906) (lf 1089541) (lf 1089541)) (node (lf 12215181446) (lf 1026906485403975708) (lf 12215181446) (lf 12215181446)) (node (lf 12544200348022960848916) (lf 1008922871609426004) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3440925) (lf 7305766421785276301338) (lf 3440925) (lf 3440925))) (node (node (lf 90119) (lf 123154362843232) (lf 90119) (lf 90119)) (node (lf 135802505322647) (lf 837764094462738476) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 134702523826218) (lf 6241869909) (lf 6241869909)) (node (lf 3211601) (lf 972886377069412422) (lf 3211601) (lf 3211601))) (node (node (lf 100066162565254) (lf 12214845494) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559201) (lf 1008906378532274230) (lf 12953559201) (lf 12953559201)) (node (lf 7315693637) (lf 7969876220142187741192) (lf 7315693637) (lf 7315693637)) (lf 10469212171)) (node (node (lf 10805829787) (lf 774704900767809564) (lf 10805829787) (lf 10805829787)) (node (lf 5973286981) (lf 8265096213702441074752) (lf 5973286981) (lf 5973286981)) (node (lf 2039929) (lf 828747003763834900) (lf 2039929) (lf 2039929)) (lf 85771236130844))) (node (node (node (lf 13221601413) (lf 1116998269764829248) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1026920777309929512) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 125352782102614) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260715) (lf 882793493264105504) (lf 3260715) (lf 3260715))) (node (node (lf 5435957261) (lf 102265050841116) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 1116987273641558060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (lf 3440987)) (node (node (lf 120407194820755) (lf 125357211287616) (lf 120407194820755) (lf 120407194820755)) (node (lf 42336097181763) (lf 8043645209526441345082) (lf 42336097181763) (lf 42336097181763)) (node (lf 8121000009) (lf 828743704692031500) (lf 8121000009) (lf 8121000009)) (lf 13422911560)) (node (node (lf 123705863954589) (lf 7822239228152575868956) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 1116998269160849472) (lf 1663051) (lf 1663051)) (node (lf 1720444884832141406) (lf 7453223277486374420500) (lf 1720444884832141406) (lf 1720444884832141406)) (lf 9328967720))) (node (node (node (lf 9740205152082650513412) (lf 136347495530507) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154468903) (lf 109958008471592) (lf 3154468903) (lf 3154468903)) (node (lf 123709622493385) (lf 125352782119012) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391803) (lf 828755801064947750) (lf 3391803) (lf 3391803))) (node (node (lf 10403094675) (lf 13422362664) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 9150611975841031946284) (lf 12684992669) (lf 12684992669)) (node (lf 53332690051105) (lf 7453178234893030866952) (lf 53332690051105) (lf 53332690051105)) (lf 3285391)) (node (node (lf 10478164982626875768844) (lf 15301640268) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125907571875973) (lf 8265096210403906191418) (lf 125907571875973) (lf 125907571875973)) (node (lf 1007699) (lf 7453178237092054122508) (lf 1007699) (lf 1007699)) (lf 15033524320)) (node (node (lf 11208532131) (lf 864776897207730204) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114947140) (lf 1117002666804559944) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 3227913) (lf 7969885233938512265236) (lf 3227913) (lf 3227913)) (lf 1116987274916986924)))) (node (node (node (node (lf 1597573) (lf 100064014286859) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 954848891365916700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916739) (lf 1117018059967332428) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 828750302701420570) (lf 3211543) (lf 3211543))) (node (node (lf 80999653353768227677749252) (lf 8456421387) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669939732) (lf 1117012562409111592) (lf 20669939732) (lf 20669939732)) (node (lf 121510733373595) (lf 1103472078994309146) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211591) (lf 108863999836230) (lf 3211591) (lf 3211591))) (node (node (lf 116558232961156) (lf 11543756844) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 900819986133090358) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 765686708812726280) (lf 6913040483) (lf 6913040483)) (lf 3506557)) (node (node (lf 8117414157133615890572) (lf 136354072559706) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964805) (lf 900825484362317888) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523817079) (lf 855785093665898508) (lf 8523817079) (lf 8523817079)) (lf 85767007469579))) (node (node (node (lf 4630585349) (lf 102263910547514) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 900814488306286632) (lf 2751766537) (lf 2751766537)) (node (lf 121510599237781) (lf 9150611997831264501844) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211553) (lf 8191264180520473935898) (lf 3211553) (lf 3211553))) (node (node (lf 647199) (lf 123154631475296) (lf 647199) (lf 647199)) (node (lf 9076626847213796245654) (lf 7822284272944942678060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 134703463465030) (lf 6510321741) (lf 6510321741)) (lf 3375445)) (node (node (lf 50031738740763) (lf 12482953274) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370116) (lf 7969885227341442498568) (lf 134155788370116) (lf 134155788370116)) (lf 1138728)) (node (node (lf 10671579287) (lf 1008892084880736284) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 1116998268757917760) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905708437688) (lf 6051252713483388846100) (lf 136905708437688) (lf 136905708437688)) (lf 105562176487464))) (node (node (node (lf 1105927) (lf 109960223309896) (lf 1105927) (lf 1105927)) (node (lf 1351139264859291684) (lf 1026922976333217832) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1777753) (lf 1008926170144309338) (lf 1777753) (lf 1777753)) (node (lf 3457325) (lf 999887084515360800) (lf 3457325) (lf 3457325))) (node (node (lf 9731940489) (lf 116558702215196) (lf 9731940489) (lf 9731940489)) (node (lf 105016045559963) (lf 8265096202707324796972) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 7305577260705321746440) (lf 69825364451415) (lf 69825364451415)) (lf 3211615)) (node (node (lf 8043492070650799079562) (lf 13422395464) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 9150449853951027707962) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361843262521384) (lf 7453151215494289850380) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 14228185172)) (node (node (lf 123708011454609) (lf 8412535038512355262492) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175202411205714526218) (lf 109959619117128) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3162371) (lf 7305658332095684329492) (lf 3162371) (lf 3162371)) (lf 8456044555))) (node (node (node (lf 900799099506311300) (lf 981901273039798283) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581229) (lf 5771984936) (lf 1581229) (lf 1581229)) (node (lf 1117015867454554312) (lf 134702523547656) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522875) (lf 909828290939273254) (lf 3522875) (lf 3522875))) (node (node (lf 12013723795) (lf 14630469672) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244527) (lf 7084387493895012302902) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332555800609) (lf 828750301493461000) (lf 53332555800609) (lf 53332555800609)) (lf 3424627)) (node (node (lf 86322065875085) (lf 14227783764) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 102263037804602) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 679987) (lf 6272613637970259607564) (lf 679987) (lf 679987)) (lf 1106022)) (node (node (lf 11476983971) (lf 8265042150715703230492) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 1026937269984591948) (lf 5436465223) (lf 5436465223)) (node (lf 3178765) (lf 6125012669280108625942) (lf 3178765) (lf 3178765)) (lf 864791188308672523))))))
set_option maxRecDepth 524288 in
private def p25597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1122222c59b0889112e2cd844a80ff01a403f45bf8b2e16fa2e0c5970b810416048810482bf02440af415d812205720b0c09102c10e5e03783969fcb0d341c94fe3809e3b7a771c0511dc53f8604480ef02ce050a32fc669032f1be432f4195832e174c0ca413180d606e4098462f811606b4169862f02853e8e0d68065054e3e8a055c08f01c202aa7efc05302311b8e0de850f03c518be317824a8d5b143c0de84ee8caf0bbc173462f8cae18ba340c6e30d01193e34186ac8c531c4431445e9802a17a43274fdd81da049a7edc1b9019d3f6606484f09ee30e9c7b846538ca6092a7ebc069009e01fa326c04b00d219327a0c04f1dcd278e19c82c693a7013c781462181ce01ea30dc457180d01ee012801d00f518364e9830513c504c6098801b1e81020e028808284631bdc30d40c380c2030c030860d0e06188411881268c131a742f945e181861784304422d845a030a7a5c2771e953f5635a84108d4f1c4c35342218126033a003c0610186182438885f300ea001c1104fd38502033a7b3c0c31ece04a276dcedb08213f461da840a9f9b06b40448fcc9f9f0a9c2fd4fcd81e60a9c7bf40a38072028a7e5c5f70ca93f26061860d0bee01d2309c6130185122622084889f8f01840944fc5863e0a127e1c2fd03a108c615282309db313f476c4fc18bee1ae27dfc60901850886110822a8dfb1c6437e85809f7b13cc2084f6d868a11041be4f6580c208e401e80709eab13f420845fb80c217ec371864f045200440038f548bf701842fd86251ed908b67b2822c9f77095c1424fb99ed218b2305c0150186182c2f14fb781ea3ed209ac06b02693ed603581c702650cbe19782ce9f6301ac07a8fb08d2f1c0c34b4fb380d63ec60dc81329e6b3cd47c24faf80aa09b47d6c1f9042d3d6e16980c31eb6050a76cc0c308223b643044fab9f1a0c927d4c0e305093e9e03080d3013e01cc7d2c5f70c053e8e0798126848f0b4c1234fa1896a106c26c84909f3f070418c4f9d8116091a7cdc30106413e6639386778e3219da7cbc06101b206940e881271f2b3da432046578dee195a7c9c069009a3d02780c069009a3c027c8c27f042d3e3e35e86830c0d3dde04780e304e23dda7c6c7090d1117a637185e89f17173438387190e2d3e2639386d58e321b527c3cf690ca91c2638587088d9f1b3c375872a8d831c643604f2b85160a7a33ac3211e5619d22edc5a909ba176a7c2c28b0539185e30b87130be93df61458f7c9f070924329c0c30c16194a328c7110ca1192e381864a9f0319042fbc7030bed04de03581369eff018c0618f6702593df614e8f2305ad3dee3928674815b023c05646018e261802767c5810b9a3b3c37d45f18be2176a7bcc5f11e6d3dde02a80a89edf022c03281f11ede09243248f758e26194a7b2cf650c953dce30680c29ee3030c1c7860d0d431c0c3504f6f83e208aa7b6c071000a049a7b5c04d00f5183e30780c29ed31c0c3104f678c423d96381860c8c1f183c77881268c3b1c4430e4f6380c600f406c8f6180e23d260618f490be53d7e37b862e9ea3023c05546479ea2191a7aec1ab024d18ae389862a8d3b1c4434e4f5b8c56182e389860a8d5718bc37b86aa9eb318f40e94f5781920a12326c0df00f5188e31186f70c993d5609380711ea718747a8c7110be53d3e31f86118e26185a2f5c5eb0c9d088632780c30bd6184210cc219003a08827a6c3cb1dbd058e04881629e9707c4114416381fa058a7a4c7110c113d1e03681f704613d16220811e9e87135c28b439580de0d141ca4723803e00cc10b45f18e4617c438ac7150b993d06072807a9e7f02440b14f239e4619d2101c201040616522dec59708f616f279ec4330bdf1b1c2dc85ef0e193cee2cd85d49e7304f40b84f378b3e199a79ac7070ccb1c6433245e18bc21ad42064f338b66165c16285be9e6316b41c5845a9e5f16cc2cb82c50b813cb60fe80349e5717c43424f298b56176a337c7250cdd3c9e0e783228ccf17142ed45ed8cce0c8c2f686889e4b1c8c791c7250cc53c8614f8eed8b9a3bb43334f1f851208941544f1d8c6e1b0e38586c28da71b4c39286329e371b6c375867c9e331afc78bc7250da53c5636987250e093c4e07482849e23165c2de46738bda19cc15546ff8b021b5c38586fe8d971c943654f0f8e16199a786c283019d3c2e17a85d48a7f166429f4f0988c63c1e20b84309e0b006c018837c84d707e413582549e0701a4780c0e700f53bfe1a683e49dfb3bf46a283a71a7d3bf61de83ab1a793bee08c802f04393be617782e89def03242754ef5838e13aa779c2f30ba901f603480e500f90006004800500020ffc1d28453071a04a43518ef18dee188a777c5cd0dda3bb6385871a83fb07ec0fe8594872701bc1c9439980de0e62775c1bd09d5103e1fe840e9dd303940dc81e29dcf0394772c06900f53b8e0728069079601f20f4c0f5023507960f480c903c9170e23e85c29dc3165c2e14edf80d2039c03f4edd88163b6e34e8ed98e221ad21f2c09507c93b5e2e683210e2e1c643434ed585ee1752769c48f1da317343698ecf8e4a1c52766c5c7097215bc12f8ecb8b9a197c37c871c9d9312d42484ec78e0a3b163928722820b04140af4ec38b4a16e2760c41f084200d275fc5c905220bf416a4ebd896a171c26c841b091d) (q (ReplayFast.packedGroup 6 0xfac05050d180b2047a867c1ab01e6050a866cfc10819432e374871a9fd3011c7f44617877210bc30b8072a19303b40798d4c8c2f185c0894f6780c63d9a863cfcb1f39431602e8034a18707041708314a1830b8412a46899e1e1a2285fc30f05260b8a829c2fb20a542f620b8461086542e620b90b8a1771ba439550b988c2176c21990b78d861ca285ac4cf0ba942ce2678444a16316cc2df412381ee057208ec12300360472841d0830a3542be292906ea15b0d5421850918ad64242855c58f0a7d42a620e8444a14f11e484a50a58c7605d2851c2a10afa14ea850c5971da90e162e2870086f70dec00f8384a13f0d1c1be509d9e2216242a0509b851219b414e50998d8e1c6a28ac1cd0a29425e35883f8a12b132c20e8446a127130c848c36107f1423e26f8496a11b1074225508b86020b62844c5990ba9421e0aa819ca10b11cc2dc508381d2144c840c1bd019d41fe83b86791e1e3caa83ec57f053d41ee1288ef89e7b119479e50798b0e175283bc0890116416283ac1dd067541ce266907182aa12aa837c3730a7d41b626d849285b715fc16d506b8b3e16e2834c5290a4e00d282bc4c120ad413e17785d49f1b12dc82741db9f1a0c8a0ebc1db03ae033a833c10f02e9419617d8322a0c73dec31950618b9a15c42dc505f8a4a150282ec5c90e2a0a2c7bd82daa0b70944171505985160b6a7c5cf8b0b71415e0448087039e05ca82acfa120a21b5a829c1cd0675414638485b8a09f106424a504d811e03840674e398036085a70ac345078a0e4a702c0571ea1380e70181ab1c29380e7028e03036638e2702c1b1035a06d47024e15835e06b470a504b8082018c06a90490e2618742ff504982da027a1d1c59904390e3e01f83a3071e18263048072a08f006c7a844a3837e03f40ae410589460412804c09f2012074a822c59503fa00d4293821ea08706c41538126a08309bc2ea503f80ae02b281ec451025940ee0188398a07309cc2ea503789a617527adc1890ba9194e04582791eb5191e045827905a6194a115c3af0a9201dc323822a9f470a9c7d18623045140d619b85d4a067047c269819aa0633b9c0dc801b026540be0f68f650c8e08a2816c3c900fd40ae19985d4a05300e41da83f300e6409e7d280a0a04b0efc03990238bfa1af42085021838e04e280fc3f30819407600d8ee4a037149429f501386320c6c17890129fb701ac7ed50178a3e14ea328c2d304f218a432890170022092a80cc0531ea1404607180552021405e16981ad0285405618d901385260ba2188c311019d404613880aca01f0724067500d8a06102a805c33f07194026300863ea00f0d241c0500589861732801c5250ad1400630881129fff18a40a24ffd85160b527fdc3f301413fe615283149b4f15246d34f6d80b63db27fbc29d0cca1a1c1904ff58a06074a7f9c1291fe33bc400a4fef868a0df27f6c3bf00f13fae2cb85d49f2b13ec22881d31f2a04a27acc6a51eb13fa621781129f7304a47dc81449fcf0d141cc4fdd804a085a7e8c0551ea1013e0278ee49f9b0cfc1c74fc780963d427dfc6b508153bbe777853a9f4f0384056434b8b9a1a3c191434986960d242ca4f7d835e1a927bcc0711edf3d4c7ae418d831a063c2ea4f6b809a3b927b1c71b0dd214127aac6b30e353ca607a813285831bec7878f848157014c0c380aa85730ae42c682c09df718b42fb8070818701b4061422d80ca08b22f8c5c50be13b260d28f628c5f09e431742478116091a392c0db1fa11c862008f548e3f09ec7e6471d8b8a3de238cc0871f4d1c5e02c8efa8e2706947ee4711834a3f1a051c08701451c2e13b8f6e8e0717247be46f98b8a3ca22e1c5970b8501d6030807480e30184038407780c201da039c06100e501e60308078892f171c24b44938b8e124a247c5c7091d050e0448142845301941144249811609220a2c089028905260448148871f019c1c7409f810e027a1efc08d07bd0e36033838c8723019c1c841478112051a117c065045d08ae032822a825b018c096412980c604a2095c0630255049e031812687bb02341ee40a1810e0282125c08b04950f8604683e08baf17142eb42d58b920b5224ac5c7092912462e384908def171c76442db8b920b6a16cc5c905b10b5e2e482d68bb317142ec45dd8b8a177237ac06b1ed51b3638586cc8ddb1c2c37646eb8e321c5a357c7190d5d196e38c865a8c6b1c6431a45e58e06179230cc7030c311a963888fbe8bbf1c442ef46918e221a92347c6910d1d19fe348867e8cdb1a44336463b8d2218ea374c6eb0dd11b6e37586da8d8f1bac36346b38dd61aca31cc6eb0c711ac637c86b08ddf1be437745e78e4a179a341c6830de91b9634186e48d7b1a0c35e469b8d061a6a370c6f70dc1190e37b86428bc71c4c2f146958e261a522e6c7210b991c6e38f85cc8e2f1c5c2e647018e3a173237dc71b0b99160638085808bcf1bec2c040158bce00522f2c5e50029178e2f180148bbf177c00a4f4b80ca3d2a7aec0f300c63d727f0c1a31fc13e862e38fa08bb717142ed426b812609aa058c08f016115062cc8540846b01b411a423380da08ca11bc06d046d09560498254888f166c223413980d604e2040c069010102a604780a8815f023c057413380d604ca2a2c5990a89150e2cc8542889b166c22644498b36) (ReplayFast.packedGroup 6 0x219e3bf875507161d921d1c5d1074520ee772801d046920862fc86a307520e340048072903b06fc0994819867e0e7c1c647b780961eda40ac0511e9920461a383e4829312340a4480d835603cc096480986a61652402c4a51dfd1fde0d580f302ce3ee23dbc0df00fd048e0c081228f6b0bb485f47b191ce1eb608789848f531cd4087875e8da7242c04e88d482e71b4c0b947a5813a1c723d0c2ed0ba90fde2b783f68f33013476f46c58d8a1b24377866d21451e462b9857521f11dbe26885168ebb06ec110442d8af610b429d4743897a42e2399c5410a7e017484f43fb8ade027438086b107f51cc61b7837700691c760bb8f1d086d0f662b6820b04c9091618283228487015c058414184fe0262085c6fb01373c3c14e40998132026c41d87bd0aa620da04dd0fb04b5026638e809901361d0c87f873921f6042c09e8091011e35c404e875c821743ec3cc90ff04b2170423c810b09921dba085c0290032046c3b790f30196025404884ad063a143c6bf409b813243fc38e810b21f61fdc3da8095011e024c0488879013a400c04d87a11159026e46188790196023c01680191c3a222c1c1831d119e0d841848da48133042c39890fb0f2221e470e88ad0fee1ccc04a808f010a0064049802b0122400c461821f041e389c6c58e6d1cce04fc0a0809b0132090c12283d88f4304f46b84791a1f6042c39880950126400c3ee887911161fdc01680190056230c1c1821b06c2082c73447318ed21cc43c884d70f42025404884cd09591e4638e90fb01960c742778e9906121e42398c71d21f6032c048873109d60c743d08e351d320c24878813d0f6d1e863d088a509ba22c23d0c4d909be22fa3ccc02b04691cc687d85bf01960254048858b09de12c238ec10b21f6096c40e43dba196141a12dc5bf04b3025404985890ad1042e2e490fb21e60254048874304b6228412c88190f32205438e8809098a042c40884c9095a203441084d70b46043638a8ec50bad042e40484c510321cc42e4808f010a024c048813d0b9a1c5431d8f171f1a201404e83db1ade359c0ba8173048a04340858ff10e251c7670e8811027a023c048910d1ae1096687990fb0e86096c450871d0f4209648858e1d1b0617242e6866d22023caa12cc08f012600ac04884bb027a0a442e48e311ae2380412c85cd0cfe0b5c15382351c551e8604a8093112215642a587d68e3b1d0c12d90fb11421ea43d08095011e024c04887a52006221c433856d013a131c6b8813d110212b438e888e8f4b1d0c12d90fb11421ea43d084c5052216942e48095011e024c04885690b1e1474257886d0ade02746b88715027a43c44588ec50bb11e863d287a11132172426185cd0cda025404990030f611ea63a1825b11421eb426484b3052216942e487a921f602540478019012600ac80185690a3a086c436809d1b6a362a3d4c095012622643d287a9083215a428e8ece90db21d44338ecf083221b23d6d0fb0f5a21c404e8883012a023c01680190126400c45a838306c23682450d0ff0eed1d262cd903684b71d0c12d88a10e911ec63d8820f1f09226604a80931131228643e8738913315b4448d0030f6121f626982f51e751d263a4887d097a1d8a43ec76308de1724761870722161baa12dc7430b92130412d887d1032202438a8e1d1e2e204409e8fa1101921f612d84c10e86172444c856d0dd61c1c4488ec308d221f2448c7430982172444c856d0dd61c1c2e6867f0522387445082d7027a3b0c234889091433874450813d21e1228670e90f106121d0c26085c9113215b438a8f171f42228244cc5a50982172404a809322161bac38385b908d2400c44c510b8ade21d212dc74321f61304237910b0d8e10a40b285c9011e00a400c810f024210cc2b985b91aae096c383510d813a2012885c5c90e1a1c6c76188189b6f37146db81691aad442614f8dad8cda1c3c2dc4d83898e12ec4364d7f9afe360c1698daca20f11dc22251058dde19a2881c289053d43fe17a808f012243fa880d0fd1c3a1dba305cdbf02d235421ecc3d907b6182a852d0a50b9936b604780911b5a360a6e1c6651f0936d6104820f0fa535fe0498db51afe05a40b58dc29aff36d404780931aaa059c6bf50ff89a207740cd4875812a024c2b68874a1f743ec17a83392065387604a80910996387287dd0fb0e9143f639c810f0ec543ee39c874f0052006408c80cb063a1e4418483391b0543e621990f7853e43d633686c8a067023c0148019012240cc0ca4e1d883a12ba6fec0190056085a6d6ce1d054e36b46fe816d1acd43ce06580290271387604780911c3636cc0b68d6c87470e8c13a4db5811e024c0488d6f1c3a05b46da50f191620c2440850ef84ea388600c802b043921d680188749b8f17243754d83811e02446b9cd7321de371c0b58d828ce719cc3944d739ae6388240cc095012615b440c471d89ae0c2438e4fa589b61242051c03900e63e940514819a00620626dcd099086135ce6dc816d1ae543be0b381691ab1361e0b58d86a1db07fc119425b8cca1bac12d82a2a1d707dc11950e981d20ce414250e781e63d9a0dac27b036a3dca872c4fb0a06351a871c1c105c20572870c5a70bb1437e07490dd8376033a86dc0e92101436613381f904a9435e1f583e71ab51826304838ca1ab3e2424850d38072))) (q (q (ReplayFast.packedGroup 6 0x31a186c3bb0fa9031e0378db50672360c2888339019a031c0f085d505ee43a20c5c39b00de22dc1dd8cc681530c9c0c5806f00da02a47278e49061a0d5c1388e430472031c00b8f5100de32ac45c87c509a21f342048e5a86af031c00b80ac861b01bc0358e0901da01b4724803b0736017c01380171b0a021c069830d0caa180c04f80a104ae22c47218f6503da17d42f1861106ae044c72a842906f919560378d8501a601b4724803b19050c360378d8501a601ac70480ed00da392401d80cd018e008c0b28d0d02ba0b4469f8e53036209ec15390431f9e189411c86811c860c3418f828504ae099c32a8e4a9a7f008c066815d05a2031c037832d21c6392c7dd865580da01bc72481f104ee034c7ce8655190717dc11e8070910f13442ea40a9990602a4193818b00d601bc70b80ed01b200ec1cd8027002e0eec4438ead00e20df42fa8429200102a6193818b01b20334063806f00da008c00b816502da059c6418e891b5238f4054815d04ae0b447bb82691ce63a447b281ed04ee431a641c3c1064d22c600b8fdc8e2705b406a80a0864f01a40378d3d064e0ef469f46e7a12a0df219ac1130c3218b2193c6e7064e14446d0806f00d2349464185d5066a0b3a193c6e71162133c0c5806900de349437384f31a0234f406e832719061752193c06900de01ac67381a501da01b468b80cd00be36940e986410c7e3da4315871320860a946968327062a0b4416f8fe119e93696037806902da334c06680c700de01a4011801702ca059c6ef80a89b4311e4458c75f073601bc0348027002e1d641be835b1a611b9e034806f116234f20c5c18b0dce01bc0348d67917e34c41d98d3c917f0e9c6d046e787761b9a3eac3c11d591b9e037818b075e01b44368e868317062c3ea83af00d20e6c013801706fa110437348b9818e40ac81c82848fab01bc03487d51b49224e0bd8f508fab22e40c5474b8cda0a8a244c5a30b71062e449848900de1f5445f818b1ace1d2a0c5c0cd018e062c0f148bf8046005c26884cf0235224e24488bf1ace01bc03484d700d634f469f8ce709f211442898892917f0ebc45f47d580de1f546fd8df7077e37d26fdc3ad075237ea3eac06f00d21f5466f4d6780de01a41d78efc8e9736d426b806f00d601a46808d3f21ca339c2288892891312241d7874b091222fe0378db48ea308e481744898e96122445f839b00de01a46b38d3f1a7a0ec43a88d309acf01a41cd8d671a8a0e743a88d369acf01a41cd83a5073e34d43a8c7510a36359c0118017031204626efccf505de057245bc027002e166c2cc83808ea3009c00b844306f91d2e45f874b116e1d426d6c15505260b9245bc069074e0e8445c8d348ea31d2c45f806f00d234f41d988b91a611d2e1dd88bf091222dc286845f0046005c3a8859b08f21d943c385a30baa0464178874b1b5a3caa45cc4410ea122de0378023002e0ebc7a28eae8913122428488b90aa222da6dac3c107863ada45fc06f00d222fc6d2ccdf078237d245fc3af00d21b9e3738ce09137129440847d599c60e94670448980d213cc45f87d519c213cc3ea88bf00de01a469e87d5117e1424034848911363512244c069117e0e6c28484891b430e8469a47d984f63f3a3eac7d5117e0e6c03783af07860eec75b850900de122475647d5875e1424037806d1bbe08f43ea85510fb1360e06680c703cd35fe0d28e1a9aeb09bc10b4d67804e005c844837e9a1b3434711816b1b0934360b681671ae922fe1e088be99db187409348bf8a1222fc44dc47308ce226a45fc06f074e01a445f8d3e99d70c0479b4cd785e20c6266ac34307b9333e0d590e6999b1c1c332829c921708347c248cf919e335c665816919a9233e4678ccf02d633b2467c16d02ce333245fc39b0a12121a373c06f00d20e9c66f46238d821b9c25e85068a131424458862308be01bc03487730eaa11ec1e887650ebe0d5420b84bd08621afc76288be91170bc444548bf8efe16b42eb878c916b1a542fa48b18ee610243ac48a585ea2202447c4cd1de5188e03780690c460f4c3aa476b8b663c42311c76b0a12188c03780691a920ea475d487585123fda1c7c33f071d1dae037806907a61daa284c6230a111dae3b9875508ce1d92311c0cd09dd1426284876b0eca188c036886d1d191dae28487650ed621d2441c69506c921d6311806b00da3834436c23d0e751dae3b284530a12188c39d806d00de08f4745462380de01ac0348d4919d6114c6a0412d845e188c09647518046005c08f473583ce0bd40f1450988be03343b9878d10da42c43a287510b7e162c2c6876509de142417d831d0df21cac3748505096612d4260876b20e21cd2284c773019a031c74c83090e960bb4172833b027607340f1850902aa1b9c3b586d51f411d463a2878d019a1d4418d830509de3a62436c7730f1a117c2cb8017004a16ec436820710ea1d141628751042e223c3bf85a70cce1c9c39586650dd2220c28282ef0966175243ac2a510e921b6436873a911f01b4035888e91430c1437c889986422246347872c911f0bec18082c305261d2a445c4cd02aa0662443c06f00da0ebc11e8e8891073e143a547f1841208343f84881899a175243ccdc1047a335a43ac017004a3e44163486d80da01a443688719cc608f4686486d80da01a411d823f1a31) (ReplayFast.packedGroup 6 0x12047704fa78b5244727d2cbfd1f17015c0ce4f098e6214fa6dcc2af05c530b61ad8f0897c3448c5f04bfd83323e9c0ce4bfb803a00cc1be4be197c212fc25a8bfa97c32ff425c8c2c8ae73e2c2b98db897b32f6425f8be098a7418433691570539309e20c8fa49583136c560475581521d52010c0910042458a5f7c4b720512f9e8af82e297cb2f945f3916113112f966138be517dd309e6138c3908d62f825f7cbef08c6314a8b3c133057145962438444a2b30bc48ac82e5037606628b1c2e505ce024c8af516188d211cc4b15033818a032c0f39032a2bf0a6414d8034a2bb0244047819ca2b716e458ac5a50b462c528acc199033a03840f350618e1e41828abc5790aea3e2a7aac66d097e17321fbcf5507ed455620483f6a2a70bc484450a5882a15fc85251518b1610ec7884899913217628a7c20905394296852844aa29b07f410b514b8412443a884c6eb0d0e0c92311c4610c453f7636686d68ae33f742b88579221145062b69140a293106c24750bf89b642fa8a3c3050bb5291e107820d148d45168a284b9096a30628a2cc61097e304a8a1cb43178e0c146345141841e426a89fc4df09b6314a89ed13d18c212ec518513d896a1304516513ba2762eb425c8bc0a27712d425f8baaa273167c2d18c4c94a315645284af3899610742229095068e016c1bf4aa595e608245524fdd9f161bec2ba8fdc89ff082455044f789ee283c25f8a3089ef131c2608c1889eb0c1427b84ff09ea0c8c44886f889ef0c1476181db0e0a13dc76286f8a26b44d425f84c1141544de26389bea26b30542638a2ea267132c20e913180ba0164225512f8b2e0a4c2d98594a25b3c3c887512b860a21d2894c56d0dd5449625b9124a24f106420b8c4aa24b0d848144c4f89be313a891c4b7098612f46064c5588ca3152821c1cf208540560af901505cd44861048a8c9077039c41d50f7a1ee10e288fc20d149d447626e85d6a237130c3805065839a419288cc2890b5e179a88bc2fb064129061068a40a20b44141514ff79fee38925f2c46508e22f9288ac20f199b3334761511388fa3c42888c20f221f0a2414e480986a22022886c74b0b99442e1768fea86a700cc00f8352a20f02741fc510185e2055425585850ba9426e84d85cca1ff0bb4149830f05c91956765826286a70d4c1a38654a09311bc0878790940b412487f8a05097e285a87fc4c1098e2ff2824c4c3097a13145044a1388d2284a379c1cf06951bc637886f30cda1b1c87c82a08f231e448245043860a410a87dc68f039e0bbc83282e2a1f315fc21b50f3884a056c255442d885a10c22bbc66b0cda1b1c2e68577086d188e26e86231c49426684c8438a1e30d8478350e986c215ac6dc43db89ba0f6a873c3cd00a20f4a80ac15f20292cb659683051865288e2328a22a1cb3be417181c102bd33361448ccca197418c83b4aa78aba154455350c7839e268a85dc0951d8211142238347022a00d2282d0bb0a0942fe26e8c48a0a3167c82850bd85e63faa85cc0a910c52106054884083b70c140ed4eb78b463ada852c109053d3eae7d585b8a1470b3c657509f8afe0a722d5c5ab060a1762791cf231ff93c6e78d8f8ca11f1b1c3784ed19da23e3283ec35320e30d1c29f4205840a07e42a04f259e4a1762836c1bf01fa057a82cc46f1f1541262dc87070cca1b0479c50438bda440a81ed099086d40e6331829ca05f043c4765029883240a47c64f959f2a10da814cf1908613cf620b8f3ca013007c10e50018b0617527fdd0591e463e12283c4dd0a0d3cf608785a31e793fde364866d2205076e0ed8ec29fe308542a14fdd9e1e0a7a7e3c1b703c13eee0db80ce9f73043c472470386021c0a6f5cde71b8a13f46f54fa3821e3e7621c8f95a1ea0a8a236c46d08c22e7a7a6c0f702412f9e236846f08c22f9a7a2c46d08c2258a79cd07d08653cde08790a49e3b17142cf8f8a9dfb0b246614eb788d23e2a3d2c4c50f491c76262871c87f7131c1fd4ead81aa4022743c1a91f2908ae11e822a8ca706b43294647835a191a410c0db104139ce0728080836b01940da4e6d81b2074a733c27b1f4522fe1d788be829306bc0a44e63836640f2729c0d71ff5393e02090489c97106c8474e49896a41b2721c0d72051091e13c82468e430374390471980721c626dac4cf220d08061008db499070ff464148b9838622e271ac1c305b91c4e0208712903b03f440e4e31860a1be2713c1c90635389625e90bc820b070c0824e238956164c1744e0d8b8a171c4574e09841e098a700c4770a2537ee435886510de429c43b4df78b163c426efc02f003608726dac2ad046936960e484ec9b0f01640904add97f615bc56e4327864e361c7124da1899e111a63cc5ad0b4616a463c4d8581d214626c1cefd075e36d23a1c10f0e8535e606f8fc69a7f01340f44cc7883a12aa655c4bb1e71320e1a083e707b9270618e831b05da0ba24dbc049076614e41b348b9894a13b245bc8b7041208344e548b7936e083c4e048b181d207840f3828510cf134476a47d59dbe1f3600f8392890b0e6c24247c5896e106421840a981520e6c43346818bae3b1c2dc42dd894a057a135c2dd04d5195610b85428a23109c2ca432782da059c6bc418b8b16164c16140c78366115c09440a9864e01bc05483c11d3d02a605483270316)) (q (ReplayFast.packedGroup 6 0x17d25b2c419086d2d7e180892095fb2f6425e84c317b52a968af8aa4959712fc75b4ac5883a108479f4aa589a6476c01a4a6d8a52084c2a04a69836e3cfa0c4d1bf0311299e2948540949f31e48d54a3f89ba3d8a0ebc3011e4a3e120c4ca3f03ae117c8f7859914ce221c52790950312146a527ca4f147d145626b85150645299e8f7920094b70c0438188f6947f28fc8f881d708be47bc52d841d212a299c0c084ab1eae13ba52dcbe503ad28fe51f8827a3de454a2eec28b240d0fde178888683af075c4da920507ee293c20e81d70b32221c17885250a8207ec10385950b3a16e438386651f0a2e5c2a88b6883af48148f891ef07ee293c20e8599110e0bc40eb905f040e209c2ee8ba517a615545394827972a2d9c2aa8a6283af47c41fb8599110e0bc42cf85b90e1e1a3c413920523de293c70e81d6949f166444382f1147f14948f9854083af1a040eb8f428e0708246e143f7a40a14941fb8a5b0a850fde1fb920523de0de48a98703147e293c6398ab1184a2e64104856f097e0b062e482c0949f28fc20e8e1d0a4a42e42cc8541040e38e40fd90450b3a16e43838665149e29a47c28b7094d315bc25f8c52949f2a945c64a3f949e2bf2381ca6924090fde292920523de44fc51f920523e247bc8e385c522a629b41aa83d714d2107456583f7171647842ee43f78b8a2b142ee820914f20fdc54345dd86021c0c7c2813b0cc612ac76284d70bb92b165b38b6f07ef10242b784bf07ed29a61bc8a6894db2d7c5628bcb1762306c7c2856f1ea928fe51f85250a86481452dd1ef1ff928fe8f79153147e1a047cc830114b62e242a88b6494b7137452d855d16c529a68f1905e94cf47bc8444a3f86aa47c48f79205147e41ac38386650e1217148a98a6707ae1a0426b91b122761bec2b78b5314da3e12533c6af0cca46048e986af0cca3e141048a6922aa299a8c0cb5316b22d448aac4bf22a944fe2a18ffda2a644fc8f94c3b84823ff261cc09101260ba260dc20914e52efe5df918118712efe25e918e95872efc26e8bca904f2104054882715852bee8c88c3b0986306a566c09523d12b260e482e4949f293c2ae8acc947f2bec5648a3ea40f0c0416b52058a4a1ccc8e34aa5954a3e12901c4bd097e2ea28d7c0c50509054e0a991aea40316642ea82f122d947fe0288edea38f14942a091eb238d47f68e58284a3c73eb48f151fba0be47e68f191f79f5a47d629291ea9ca7010c72951f185ea16648f885d4a2db47d482f41fb8b2207ec8b651f58a4a1ccc0fc51f3a1b2478a71cc02f1c7147c613f91ef8a4a133482f91e323db3eb48f5c05d0a7d47a61a38034a3cf04a400686a4a3cb03b409451e38a4a15a41a983e4a3c32bc41048aa2a2cb0bd4844435186a20f9289fc41d22c9333e89f8c4b09ba3182561c3211081052e0a581990372041a560c457199d29b6536820915822b0a8efc3010645477636c819704b9370e6e1832083f314942b481f92391053e0a784aa8bdb0c042f64dc39b861a1a8edc11502a2456251fcafb147d2b262a98ac894db29b426d8a6aa3b300ec03951d78ade09928eac2091ff546c620e91b0a3a729b48e8c2091f09473e15f81010b29472e064831895f72bec2ae91caa39b0e9c1e08d24a39715445254acb95962bee57d85551499472612a8568a38f14942b48fad0a8145ae14a829700693e662cf916a8d03167c340450b897e102428542d98602199c7cc82d8a32312f48c851c59e22470e77085b3058d47062698ec1006a045422351bf90a6223c29290d90a8146f67c28b7885ab0c0416a517985fa2522830d1791332137c4c74f459e8a41828ddc9a1237313644cb51b780b6047a589cb5506122c4a413c301104d46d62688fea81f303e407d8594a367070c27751b1899a12a2791cf8506023c8a429c2f70a4a16642b4853f068e22041f247bf8f7e154c42945ed8bda3e12323c1f10c8d46be21284aaa35b0b3c8b351ab8b423162711c2fd10e9223e17b8251111e41c40aa84cd1c460b9c0e49012a0e31494128856920e20f92613c305184d223e2cc888f04a214942b4809507ca009c12882f704fa0c44173814d019d46a64c08465131946968d28988a34f11c44bf5123883212dc89151a592da118c4ca50e787a6439c77243cf9f260f3a8d1c99f097225ea8d0c0c90635467e26b8e308edf135c3b7519786c2465a8cec2c70b7d29061078a40a33716cc8895123a2461c5286ac5a909be106c86a85d6a333466425b84b91805466661884c31825465e1af8bdc982b305461a519589a6111a8c9c4691321461e25e9186a0a31b3c22e47298bb64144394517b8dda3c3c151829d021215f48bd844aa0ab11a482a44939e2e124a8c8c4bf1809463e2618c18a31b176c625518b8cb61a1a613c4bd09b6309c7c486f8a313136c4cf4c15898630528c3c4bf17fd46167c7840aa307083c6295181897e300a8bfc24104bd16c687a84368b0316c41448580a2fb16a420d84df21aa199a88fc20f223d44b6107912ca2f70d5429d517989b613744c6517781ca067a8bac689053d45ce0aa9158a12f425c36c51718332066c8b7c053023d45b629f805d042d41868308960a23b44744b3516b8b723b1e76385d8a0ab168c82a51698dd645863938fa6a2af184434f51239e2e124288ec463131d4186233897ea053) (ReplayFast.packedGroup 6 0xdec71e905f2006068c7bb90d91b520b4401c81691df6051a367c499102119463aa814121b60f0472d830d0ba61b3c42a8429088210ec27784e91bea071c0e481c30076385c75484af1c7a03b42b281671d22044c328861490ab0dec82f805d17f635d482f46cf87820c3423c86cf1d120806875905f040208d4428c01d00660e02100c5970b6616fc1198201003a401a367c47908be135c11e890511f623f448485a7082e175c3678f30907f351c1d78eb8906f043c87c8f208ffb13142638c008fbb0bec76b47838d1e3e6a3bec41708ca10ca3bbc10f24650c9e1938dba8ed311dc28d473f86e642ac6da4141a49e050439f85590ef91d8e6e08e308d070bb461c4141828200b41cc455f8072157c6e586830bf91bce26086f28e9f38dc2a48e2c8e730a2c5d8425b875e0c320a0c783011e0064049802b0fba096c0a08275249e08720a0c141235d096e39f825b028203143a782850b660bdc06580c503c21ce2305c60b1b611d5e6bd8e1902d636fa39cc23f1f0a19ac3638739003200a408c8f11011e02443eb83af0eae444c23d87770ed243f471287628e9f46bc3fe874e904b032c70e847909d5096e12d82c702833ccc0a080cb1e66024c04892511382164492a47dd904a1f72248c41b092120d60e79108904b493c461854f11911ff6049809105263be23f0c16b1af91f5e6868db28f07493c3c147d389de1f0e26484ae8f071e0c06287bd80323b923c1c78301961ff43de88c9119620dc799831910aa0c0400c802b04661f5c10e8d15047634223dec7fd0f061f4c2a488250a9e1f74065802b1e660c6411987e10f7a1f0c68a4825819600ac46188c7106a3ccc18c8851060208cc68a47fd8f06024c04882931df21ed48d747838fa61ff42a487828ffb00ac11a80cb012602446888cf124aa16444e08d151a0a0bac16988250ffa0c1441f5255812a024c2b4525382d2074a7b8c06701ae3dc2677c0cb09dd1f0e00c802b043a024c048830110a21f0c1068cee9a0b49440a04cef99de0b4c68252518126024492846578126024432b525185da0b9a3e9d2530fa6153c39f47d3803200ac92887d2a4a71f5c00c802b24a308cc68b823b043a342a5f3c2ef04d20ba40e080ce97032f9c5c084c113d52f9e25d84b513d909361779251049a2f9a928c03502b6458a14dc03104a20a6c8018ef902b60f92927c093012a400a7f8c3791fe1493612882ef04ea492e0718f50a4931304375524781ca3f5a922c59b248724a408788d4a483129477541f383da07cc14e4a47987e083454844ff948e13fc577523f8b32166c61a820d1515420e2cb89950b3625fc8ae845f08de263c3b29082a47b09443da523b8a3e446291cc1b123c948de06d8710a46b083c4d651bb88de26928aec1090b9e17442cd915d21f9420e2e79082a2a7011c8a95061a0c246ec4d45233898a3c828e7c5c91dad40de2cd82f7206d0aee15d82bf038a473c0995231887a1202564c1c3159148be2cc818ca45b0e0c23b837ea457166c26585d4a0a3105c2d485db09ba11848285223899213440af51d389a6474a5b7c04b16dd387e02d84449ae3488c70f8d70a45303dc07d84aaa44f134c22552258ba2173c0cc522382da35c26b6c16d02ce35b2910ce930a9239e26e5c0d300e9372675f82fd0ce9370644882449b7b11e47884db39b6635726c0cd811aa536ee6b18dbd02d2372a6d9cdc902d236ea6c0cdb302d237026b8cd8102ce35c270fc16b1c3d487e106820915690ad601e8072840708dc11982b5040548760798128a43703cc0a2521985ea066a90bc48b102141160d29044a42b0ca42ea521386fe00c408c5211807201ca907c29105ad087e02e803506e2087a906c08b011235ba34dc69b0c0d482e17b91b49feb03747fa52099bbe04e2902c1ff04694806026811ea3e30d341cc4cdb847e336a8f7c951039e23828f4c95d1352073c476500d874a40328f1c10f098a1e428f0c3fd0819087e02e821e8e5311a43944e01899e38028edc8910b551b7e27181450c561b7a8e9cec1088946c602e8acca3571194782906a9f9301847e45191807603bc0b380d916cf05145b38072936f0f9c4db4819880e20628c7c3ff08a620628c0c40306860e328bac0ef03460512736c4fb035239b28b9c0fd1c69185e01d8616a2ab06ac094432b865617528a9c33f073e43d62178364998f132c663485ba1ea3892339c5a90ce6176a423c89123bd14263b988570a12216c26e8846a27f12fc37550a9899a45ca7fec1551eab0bc4172478d8f1a42a47aa86811ff942a67fe90a90ee542e60879102a15311a43b2505b897e15ac2e48eb69eab3d543b9504581b20744809cf8100e53ff63c387731eaa14227b1c4cd1fd53d563c684dd0ec93d0e2698f0a9e4b01bc0368e7d08ae3a12154c29105fa0aa2782c7071d771b047834e4f85de416a18ec1c91c4e1e8418e482187fe20826e1c0d51c9d054e266815298f3132c854460f80c6183a388c3b5007e01ca304c82107523bc43888013000a1822616c4b90df5306e02d8f0502352f96026807e97b3043c7954bd3898630b25e5c05b06f92ec68ba91de974b136c37c4b9980ae016c0ca4b959d760ebc6a442b1856216525c5c2fd06412e262c5858d020d008617880910126032c809802096df037c05645278a4e0dc429f4b678c56)))) (q (q (ReplayFast.packedGroup 6 0x5942cb859b059e0474412816d02d632a47e38ca28147116445f827f15fa092445f88c304ce151c13f82571192028c1f98af38b2e2bca051c0db0145092622c88bf04fe092457ec597059e3222124c24911852bce1678cbc849300e4133825721d632d465c81f104ee08f41248fcb1b9529ee0298120948f1adc465c6a707bd23262cc859b00ba0e0a463c05b0241230e13f8672917f09fc13886738b2e428a2c2c3e723c1001e11e8006829716642e882811fa6088404790ee820f165c13f82cf004600a47e9810701ea03dc65185991bbe32bc339802f029607246628673004600a4017810701ea16646ef8caf01ee328c0a590df1952036464e80eb006216142f9861d018e0e6465f458588b20ad20a5cc9d0b06161c15e8cbb046a32c411c81ed1ccd041e0118029005e173c2c185870ba2165c2c2828104fe0b3c41288bf020e3274067814b03820af465d8235248a0a9c65848bf8b2e09fc16785991bbe32bc41280fd118606e445f48c3994616642cd8ca9244a059c3d8820d11a122fe01180291fa521562cb8efc904b165c1678c968fef23ec08788d08f07036c812474f995e325c328c651210519ce00d828104fe17a2328c5990b2e194491f846518da083455146518b32165c2cd846108d2291a317c597059231fa2f4cee50bad11b67c7840c88b311b422c839b0b32166c1bd8cc888db0eec13f846d0baf165c1678c7e8a8f00cc00f83a288db0e6c19a445987660e6c2cc859b06f60e6c1e08335190110d6009838c87130e2411e823b1a0d0e26730823f1a250e0677c81c105c50cf65af8922863b07ec10c430d9c8208f467d42d3847e08ec67e42738b22158c4e0425986020c145854203920223d40e788d084032cd45bc82fd177107ce2b7826282871d540f98f111dc2162c12c90db0286080c10085d30a3613a427780c9038612bc579905f04de0a12100c59704021752101c597066640ac100d22b099e13a20a1c75503e63c4412c90db0b661634770814305a60804786827f065a0a0c0e18ac904e613a47b1820284e746d4101c11d015e25bc46d8d7312760c2449242018b2e0b4c2ea84b303e63b84788858b040616cc2ce858d02860e5c26b8e27040213248da84f103862b24139830d17f22c845b48a0317d60bf409e874e84e72e9c5cf8b5113e62e8409e90d48403165c16985d503e63c442d9859d0b1216340a184d709d213bc24c8ac90ad209cc86c905f04010b4e3aa81f31e22096486d8ee10b6616742c4858d0b16050c26b85970ba60ccc28d831d09d213bc0e184af0aca1ccc17582730403080434387270bae2c845d38b8b16d109ce2e285c916d108063608afd05a609cc1868bf504022f7a186c5d7061a1e0c3964273973a11b4139430d960222845a841f3828607cc80d896b12d2153c47b42d397b608045f64273973e2e6c5d190f1173908062b586ea83e71d5419e81f303860e047e9820111722152100c1f303860cf446384f083e70cf41aa845f0286135c0f98479118e25ac4b0896f12c625942d6820083e707cc27442018bae42dc3e241f38eaa0cf486d8143072e135c9188651068e15842b284a111860e0406481c903e616fc2c6859d0b660bac4b5896f12c6259c49d89250b8a0c24148867322c23a4c22a85470df907ce2208feb0eaa165c2dd902b0b2a0b1c142912f22d640dc1398ff103e6080453d8bf90a9e2fd2100c5a91296175c3968783127507ce4fe8be9173e2d8c1808d72828720948ff8755072e0c343178825067a436c46483af074e340c0a181c9038634bc67c81f308f210f4220843b09d23fac2578ce1091615940b387f71a3e0e2c16988e905e225120f9c397061a0e9c1d7862f03e616ec69341f3872e0c3445f8143039223241d783a71a5e18bc41281c319f2080468c8549054e232c1c4845908aa03cc04480c90eaa0cf486d8d0306aa117c03384d716fa2d3c599827b0bae1c9c33286c103e610d408885e9045d2df61008f3305860a1414b8481236e482c670816711d1232e59d8c591e6616cc1618bbd05260c045be4143872e0c343178825067a1d540a148c9917e0e5c18683af074e33a245fc397061a18bc412833d0eaa071c0a1c8bf019d027e07980d9007205a40a1809f04ae3f147cb414381e6180c2ff86051ed218a43218f5d1f86050a45fcfd9118e13ba412c397061a0cd445f462f9b06039c03f805107560e841d38eb2870311e4277433d803200b4927882507010c36186833581ce0202186c7550282436c2cb8d83061a34f468083b31a620cf47f5833509d211e47ec84f10402403c0e38d171a5a339c153862f19a634948158f5704ae482c825811d19bd18be139903e866b1d5486d8d010916231c3178d1721d608046858429088213bc66f81a1038e070c0228ce719ea03cc0b383350289231e3aa847909ce3f4c42a88c38ac21aaa317cd3d0eaa436c680833d236618ba42ad1c706f518be67a86510ac2159468e81f10d5611042778cdf039203bc0b3862f1a591aae399837a8ca312bc24dd15109010cf621e850d0d9e34ec1fe84e90916133424d837b19ea417c80181a300ba3ddc86c837d19a60b4419e816907c21aac0a3430d8eaa050486d8597061a0f0472d80d90ca2175421e850d04023a2411e885509da36940d081c71d521f6470b48558d9e036424584cd0936) (q (ReplayFast.packedGroup 6 0x1c7e6b0801d1aa601940d0871f1a9607140df81c7037235646a68d651a9e09ec04480dd1726332c1d48b5e97272e4c5d04ba3873a402a5c9cd610e3e352c0df8d4d0112068400e8d5300ca06e46a780dd038a356413d81c71aca0e6c5af471f9ac20ffc00e8d5303421c7c6a780dd1746115c6b281c9038635646a690c904f60a9c5c94ba3974e358438f8d4f174635640e48d6509fa0ffc06e8bb107363b6c1c84bb19ac21c7c6a783ff01ba182419a8cca974f00742a48d529747358438f8d4f07fe037400e8d5304f61524007471f9ac20ffc00e8d53009206dc0de81bb199635346b28d5901b6115c38f4ba1819202025cfcf5300f12bce70a8d5a95b300746a9823d136e35941e180790be617dc30e81b51ab207140e08d4b1a9a114486491548c4b00746a9806503423d840448d4d037e070431249b7803a354c0d081c70392352c3ec8d588c4b2b646ac42479a9e04b4665407b838a07043128d4a803b00741238d56803b08cc064801d1dca332c4db8d4f15e607dc6a8803d03fe3554045807b0342353c0dd8d5904f235841e080db08023f225c5c0c90f9b0f2403fc7cd00fd01ee5c580c900f608ca5c5cb8b199526de4db8d4a973b08fc6a842478566091a5c9c0890c1d26de66589b7171708fc5bed0eb1aa126de4db82a5046d26de66580d9034243ac6a8803d1ef201c46a685f30bea070c30e86951aca04ac093845708a2004c6ae8d631c2a47c46ad8d5f136e3582312cf5d1a9918867649205011635522f5c0db1f910e1e9028d54848f08d40178134845303a47ed41ed87fa04c61a083de825b012403ec62104650126072807d010235841e480491ab901f66a9813100fa0ce4198812c80fb04c41528d6300d2050486d8d6501ca3c4c12b8d610092357403e90df16a23f6c6aa8d59036e352c0f88d4d08a2091a098cd6300d2050486d8d650262352c22883871e26095c6b080491aba01f486f8b511aaa35640db81f1054e091c6a6412da0620ae203ec0e500d2024c3ae8d59019e3f6c13d81bd036e352c6b282a7219201f431285eb025a07b411d822880fb398c6b183c90f9a01f2096cf411aa1003e0d88063054e003c7b98f7f0c960044117400f801a003c0964b359ac22cd406880e7199635840748d4f16fa354c5c586511ab92e2e0748d4f01ce332c6b080d101920ea43048457056a35942fe86bd1f7a13ba5bec08b034a09dc11c87511d921f6415284011aae35645b4cd6516c70cb47134b5f88023b623e9c1c90aca1f4c2784b598d721ad47b491e696a301a407380ce969b022c13c8f72966b0ffc58dc3fd1aba22c68f88d5e8bc70d2486243878672355a03ac0db00e901266ab83871ac63b8c6ad89d31aa20124034814121b6359419f8b1b07fe019c6428339116206dc0dc8d4d1a9602240798457071a1a7c34a85e3136e07bc590cd5f0aca35521c3c0e5070e117c59083cd01012c860288ee696370ea41d2839d1996358c7718d5a96330acc6ab4b0b855e355a580c3c701052bf66aa90c31a992bce0de8d6495b33f3c6a5495da1da3552052c2f7014a067a464c3210d12453a461c473130522fe48c88558ade25da412c56d0ad62b62406c56b12211d3e6b88db68e232d345e882fd172519ce3178b1b06122d6a317c30506022c322a3c33d22f2257219ec33d126d11fe58c830916b1091e1238f8710190e06177838088b340bc4c542499226043c469414f899a053a0a5d0d71bdd041e0838df907da3582083c3f307ce357a051c27f0146175c12485990b2e09fc08382c91952052c42a8ee310763d04326867315fa2bcc6588cc10a7208ec1f98a82829709fc2cb8107059209246548131193a116464b80692106114466281bd0295041e2cb827f059e09246548069020e3ecc1248ca90b06161c15e81bb0295116608385468493028c083859b04fe0924152862f240209fc2cb8249054a0b2464b825708b232246e186050c8605b4051862f039a041c2e78599198211fc64e871110aa146c3a78ff50342482223fcdc30c0e1af4302864302da010406a85970592166c0d28ead1fea13cc42a847f07920f2c1cd8cbf197a17a61ff901e88b309fc12482a501461162124c24904fe028c14085e9003a08ca328c23300660e62124c0a304fe175c12481cd020e0a0413f86f50e22173c2cb82cf13a62094661851b0ca232ba388c1cd0b9e17447da87110c9a20544128af3198a145c6448cc1033e05b41f984fd14111c462cb82ce8a8f166c900448587fe140c1d28410849309242cb827f059e028c08385830b0e166c13f8257057e18bc6448c9d2096480464b42498146160c2c3827f04920afc22cc64d0c5d09262cb827f059d028e2cb827f059e0924134808f0146041c2cb859b04fe11642428825196e3ecc64e85470ca2120c661454789e600f42e78cc101b6151c66185130f06436c1ff806f197d151e030850f198a100438885f30a8d1c4666281b30116187435291e504f209dc79290df197512160c38a7a88b31c442e7851b0b36041c124916f04fe165c654882501461c4427985cf0502145c7da8c9d034a121406c85990b360ad42fc864303a6059422c87b08e23092405181070b3609fc8b788250ca2330c2cb859b0905151e2cc859b056a1c441cd837b1979116670285391979092613f8afd08b20a0413f82570e32) (ReplayFast.packedGroup 6 0x7619e8547060a0c2449c400d809a40b2003c48d0c35000e00182a50186354c03d8d4b03e23d1c6a88b35070d000e0618d5300f6352c0f880031ab2001c6aa8b351aa207dc09f4007800635640618d53045a01ec6a5801d199600340f880d100ca001c0ff80a51a9a3de401b803d1aa2099c10b400383e235840618d53045a01ec6a5801d1996000c06080bd01a201fc03885f3044633b2052c2e121c6430479f84cd0149030e6ab801d199600346a781f101a2030c6a88f650bfa1af40018d610182001c1e087210822359427984ee8187000c13d8d59065a09dc6aa81f11ac208b403d8d4b003a332c068800721b20b846a6831b07820a947b78078801b03a40f840038186000c05f807b1a9607c406880c5003a332c6b08401001a35946a98d5716c6356430987d88187000c05f807b1a9607c406880c5003a332c152800d01fe354a006c01d025a332a001c0c307c2354c0018b0b04f9000e06183e11aa609cc03d8d4b03e2034400e8ccb00ca001c642808b011a022405c8003001a35546af8d4d00e207fc17090e30be6430479f861d093e049c052832b1ff10f861f080c300f6352c0f880d1003a332c0748d4f034a17ec6ab82a5065a09cc045808915f909ce03d8d4b03e203a46a781a51ac2034400e8ccb00c21a947b085f3007e01e47f682731ab50f860f880c50c2509ce1d48d631c2a3572061c07b1a9607c4068801d199635640d880c304e6354a061c07b1a96007466581f101d2353c0618f471aa2188413ec01d19963d1c5ce40c384fa030c6a942b78a1e4902061c0c31ac10ace0fb85e2818700740618cca84fb01ec6a58d59036207c4068801d199609ce11e87d884ab13f4272424788d211bc5d9422f87363f9203ac3bf09f2408c03a41f1803a332c0f8806d10da354a0f8c14103e108b600e8ccb047a08fc5be8d5283e3001c06741c580a23b920a4c3ff073a3f32096c2371ac2030e6ab82b3055e352c0e28d5880f701ec032c031207635740f88d4d00ca101c20182731ac901961238d65004600a403290db1a9d01961178255018601946a5814901d606947b340c384aa40ec6ae80651a96114c6b182471aca030c0d286ad1a9d030e0618d57054a08b46ac824716d1030e81d8d5d018604b46a9422da07635740328d4b0186354c153812d845e15240a480c31aa600a4309822c818709540328d4b029203ac01780c3199604b46a781a5045e08d4152860e818701946a58255029203ac017827d018606c46ac802f027d09f61238d6503e23534018808d04e7357c125c4a507c9091e117825500ca352c0d9903b1aba115c0a480eb1ecd08be045808d164107c61238d5300ca352c0d58089207635740a480eb04aa35841ff8d571582183c6b282a5054e2d8c6ac413f961608d207fc6130bf5019632380290046001c06780d107c235641178d5300ca03f46a68089020203fc0a48031190a18946af82b704fa16542b182731aaa0a940f88f4b0c92192c7ba86a71ee6092c09f85e0856f001c1f08d590052008c15b8f0d063518962b085650c4a1652323c029045e184c6a94625856e2702309c007047a2d4466543e184aa03f46a6822f1aa600c413e83e10c4a357a1f0c0310c8e0e646ae825501fa35340448149035a08bc6a9806504fa184c3278343000e0f84328c48b09e1191e12a80fd1a9a02240a481ad045e354c032803104fa184c3278d650c8e357c24685e187c20d0c2f046479a9a189603285650c8e35522f0c3991ab909f61cc8d5d07fe358212ac0230052001c06880ce845f2c6411741498292091e0178232845f00bc11a41499aa609dc6aa827b1ab208bc1708007029235943e9842509e105266a982771aaa15946af827b1ab208bc1708d4d05a2001c0148b511996008c86f8d4f018203ac018848d029218b431885f70c9e0f8400483431aba0e4c1cd8010845f354c003802904f6356401180cf04ee3554017825504fa0c62113c1a916bd088e0d885f700c6088c5a68d550be60034352827b21da354a0e2c1b100c6088c03f81c50bee19446ae83ff169a25720e2c223078201ca03fc03d16f901ee0038132803b001c0a08b508023036403940078022332c003839b0e3e3574064807e8023001c6b0871f1aba0efc1da8af31ac5003e1e48fe4800f3584003871f1635001e6b081a1000e353c0078d59038a07040e48d4b219235940088d6308a204a411386268023091c665871f17163572007cd61044601ec1238ccb001e001c6a7801d1aa601940d0827b0022352c0e38b5f1ac9004600e8d5300ca3584111800f034209ec7b9864b054e08bc008860e801f3584111871f1aba00746a9808d011202ec6af8d4d069a06fc0e081c31a9635646b2800f08a20e4c1e48d62848f001c6a78d61044600746a9823d136e359403c85fd044f1af439040498d7a102a003cd61044601ec00e8d53034201240db81bb199635346ac808904f6001a111c0db01ba091a03dc71f1aba358403d8ccb025a353c11183c70792356c6b185030e3e35748f88d611abe041c1a08a470815088e38f83971ab901ee38f8d5d1ac200746a98065034201ec31283931fca0d146af808d21ae178203dc01d1aa609ec11382231ab22e7c03d4625803a354c4588d63047a2b64001862491631c7c6ae801d1aa606841e28d5b047a00fc7e4808d1161))) (q (q (ReplayFast.packedGroup 6 0x4222003c0070ea9009673a8d4904723a32011ccff1a5613f469340179de22082003c78d00be09fc00b8025000e085c82f4007804601a426788010a1a13442648357019a488c00b80270706009410d802302360f94037806b0f521fc46d78dd51ba637646eb8db10006376c1f9800680d3017c037806d00d2009c00b8025042e20041c483d10666422491646cb90ce02b2284c4c90ba91176265908c88b736f423c858b1b41017e3c6875500be11f440043cf85e236b20d8c3ff0719044624583e480bf0b3c02f40a98b8e30b202fc75500de017c3af878d08ee133c05483cf194502a605487870eaa017c3af83730ef2152c3bf405f8eaa02a428487590f1a0444087839b00da01ac279884108be1e1c3b285a30912105c387868f00be135c0d8845d08b63c94705445b80e617e4321872f00de01ac22d80bf080e074c70788570645117606c8faa88b701cc2fc85f70c8606d419183038352074a0d8c06f00d601a467284571a49017e22f84890e1e1a3c38286cb0b46116c22e83210e5e13cc036806b00d2017c17d81b110ae0ae46898f250e8a143c1818e471d0203641ff8f58908313cc1cd878710821d9242bc06d00d60bec15382b90e89210603580690b4611947088d291f5606943c8c0d92026074a3acc4290152008c00b87590f221d9408f84651bd11e4605487868eb3117c3c3879109861d62400c06f00d20f4a3dfc441236d02a685887bf019a0c6c284806f00da02a44008863060a488442f47bf8b861e32284c7bf0a111dce26785128a13210442b87730b8614223b9cbf713f21dca5fbc4f30f1927e6167884100d211f44fc4769899e1da2556c25305d12aa602d8f8a94f341e483d47578eae29e463a855b17ed29e62aa854f17e51d5e53c8aa90a9a2ab22bbc577053e15e42bf903c8a873c442c48542889b134c226460b8eae182a65cc0911f751d5e3ab816d02ce35aa65bc09d000532d61a283c707251286043808d1aed0d4625083509953022c043808d1b35328e23b84cf089932762ca8425084600d207dc0fb1b0d322628d81bd0a250f3e1e7851a990b12fc89b4c819902068c0d58e06990335fc6ff4a4781123df24eac451148d183630689d513e1313e6278c6e97d3136c26c8be898ff39a411d8e7a98db171484d4bf980a20e0a5fac4c712e11ef607281bb00d21ef406742b1a2d60ac25f6c3171d292fae2bb829e97bf022c0438d9897632ec4536873097a32f4460f856f15ed2f462b6856b15ad2ee62b6880c8def0bdc47542d78cee1b5416b857f0ded2ece2e985130a36135c0e6876297632ec429f41218062007c0904bb1a0d208542a24ba794da3c224fcc06f07a621024f0c9f1021e2de2306c60d13ab27844fc830913a92e8e08789809743262408788ea8aeb0c042e287150be23dec2ba920693c30c0417e89e0973f073c8ef4b9d9d8a43825c9c8d71717043c49e427984f609e473b471182ce477a339c6730e212df620d84df08b52da618485da96c7333c6344ac183462b025afc1a32321186601f8618890b03742424b35898a419a590c40319a907b61f381ec85bf0ca416f470b899e1c2a58dc3ff17452c6604a8b509617034c9084819889e2062016c16722e900860168020949f16dc527456382f2158a0dfc0872419058e0df816295fb131479b4af38ada382256cc4d32175008600c8020949f167c52747d98fb24692564c4c520912a9e26691008897155c553434f868a0d3c2254ac581c23812449c0e11125016602c8f2c958303549294a678232047402d8c78948f06ac90e49c180ae0d1c1bf49b7899e11e428942df85be3e7a4aec4dd116124e611990eb14cd22d61ea8fe707a522c60e78762912316a41808f9b1122199a385c479088d0aa6154870b1d7d21c62cd90b484cb02742638ecb04c921b61788f628fb31f6423591a68fb3258423289628fa73d1488e89828e93022c7c146fd9c72361a0f3c0e903cd123e23c8ee087d3106c1f483f1091e3c6478342918b920a4437e440d87fe103234dc04306ca1a6c050471f9e6a41aa32fc4bd20b11956239906a8c9f10748bd464b88d21222323c3010bb50c66269819f032a0bc4562429783920a5c323809106323c3418c81c9052e191c17a819f039213bc14b801701ee1d543b4811e8633072414b864706320554278460987fe1822324c1a503a5191e0cd921919ad0a5e26684d11b490a562c88297052a3c220b0c15d02c2070c254462591d2043c4c34621898a3e8a30dd1ed0a810da611f853900ee22d41b44619877239b47c080108c2f3fd47a78fe88c2703bc30b460f80b201540ce45fb85de094414d888f21c9178e179922a8bc303dc0af456381ee06dc0af45478ade15ac57544e5982615bc57643e1902215a21c3cccf18e509d612882ef04e90c368fa905e85a70b4c186833d09fa21c219ece65047a343a169c2d3047e08ec68d84fd1a31066617b8198865700c400f8118856746ec4c342ab812a420213ec97112ea11bc4bd427385ea41d2116c5b3103a0af2111c06d056507fe2b7809d098e19520fbc25d0cbe0a720f8c58920dd04fe30c8112825b3bb48a5407f85e201fa07fc2530e62406a061c2ab08a21be2060c465014902f60568194814b105c1b084c3086101fe8398ac909dd01ee128856880e30bc43a440658b8e448a01bcf0b0509) (ReplayFast.packedGroup 6 0x345e2bd84369a2b1edc6894ad389862b4a5b5c4bf16d5344646f846511c13436106910e9a1702043db879922ed33f608b811510c533962628ce49437286c5034b7d91ce431c4ab432789920c9a3abc44b0ead2d662d48b7c84ab100412a465781ba195a304c0d90c11033626680cc8943022425040c38b52030a04fc1ad013d20de2628836845b0b1411643e9810e3dc21b4c4b907d100f601e8368942f018c5ac407581b601d24fcc08f13f11b7e0d786de81ff024c07f42558352095232bc3ff2019093632b824c9427285c2378a1299d324f4232893e99cf0d7c1ae897099a7464c4d14a8b99a62a2c25f8a7c99cb130c46e4b3799ca2cdc5974ce588de11a45954ce38212117266bc27b0455286e25a8a088ffb286c3fe8ce6986f0a2461b4c858b46169459c4c7791ce131c4bb4aafa17e2aba62ac48313992cde2328b3694c3262c2378c549433152c4c847e19b0235b43f08e1a8da71b4c50c4a5f98ee297c2a58a6098ef15642a98b8e982b461c60a4a719c02050466b4a1998ee286250dc7fd143529be537854b0ab229c2540ca811652130c5974a81897e12f459149b9990a2a0426089b88da713142618a0a864f076419342bf8da6249a0abc2bf098a055a5f5c289021e0d845f54cc99386131c5424cc1897212fc62f4c37898a043c87b434b8e2a3b14718830509f60d2a12dc25b1acd2f668e68d27075e3a7a5ddcea1075e34a23a2cbd9021e1d14335453d8b3214f467e4b89897e45a24ddc4d11e151cfe2e28264857f29f426389ba82af130c4dc405994ea0164676814117762a94018839900360a0413f82950e7e16642db8ee5059e0f44433811d199204bc82f82bf02ae2e225ddca7500b233b439f85b717760a147898f5701c6039c49c905f238e38e439183e5116a132422f8517235a135c14b868119812eee53a80590506050406781d920be471c39183e509920c9a294d0350a2d0c9e273851680b333b453a859902820c9c686852906e641bc293858f0b12016491345299a1a0c9c2db8a7519da050414a8483177614a44478bf3a1b2214a294d01b06aa38e48e3852921a242a44084bbba036293e1b78a23850627361cc90e68a53293c68585290b721c1c3608665040e288c8de8f071399288e6858529139a46ac5f98c36939b2eec84f84308a5314a467284bd097e154c53e4529986e334c2618553182d0c9e6768a75215e16dc2418ce9050634347e8852904fe20742db84831a1604745028e39026606e419388d10aa6273478e8a388a5316dc2418ce904fe16dc2418ce91a1a081c53a8ced149e342c50287230a52162429f835513a624e46718a23177630dc5f98a9299c704742a9862519c608f46f04ce99a1616dc6744d0da0be29d2294c141052a14a419682be9a17342c5dd8469186d342e237846518a2154c54a415784ce1df480181571021288e2dc87070cca427c5114c37986e154c5454bbb9856154c5444b798b922de2511c5ef0861091e1238bbb08ca2eda50bca23142d342647481cf1349142e0e7850a941b2f6c2b78ac6938f271c2b789fa939b27342b78a0c9a0f15bc84c4cfd88761652294c1410a5214fc02e880112720b0a294c5910a5133ee1bc886283f716440fd4cf19fc647fc2a24ced99da154c2ae896a99db23dc2a889048a5314a411982c299d30b3c0f2811d1bd239443128553040507ee0fd8540857f24e415f4c7598ea2642121c24316de0f52651c1091945339e2618a0c99cb12f425f8c009947328c1e74821934611bc4c2436d86da2082670c56b227d337e7008cd78f0e1da266aca9b0aa6318a537cbcf0aa629ba63bc4c717fd29d66278bf08e5f1cbc53a4c4f8a9615644824bf19206154c4d54aaf989e317253acaab0aa631da397c54b0ab22aba159c2b30aa6152c481444b88961cbc2258bf114e9334e25e84c31501332e06484ee999305043be4cc59d761c9a661c313019d33064cb898b185a23b265fc4ef038612ba65ec4c711f132ee0518f569973387c2234ca3a0ca222a64ec5c92251016608a805884cb15bc1324c7588ca2612616c4c51e791a267c286891f352fde40e82c2952f3adc54b4bf389ba11a434045b18212489a16bc309174a136c09e82d70e4d12de25b84190b623caa37cc3091d8a3dec37c84d7241e04ec663473b88361cea5f8c55317e105ce0b9849494cf48a45334be797ce131c2608bda97cf27fc25f89fa80df01bc0ce4bb180ae0dfa5d3c10f11b52b6607180ae800f001c65c4acd800e327202cc00700b12a960038bb08563001c1584a79800e2e9a07fc00701fd0a5600382948557001c1554a77800e46c2534c00721b927e60038be6849b001c1264863800e41a210fc007043d217e00391d290af001c5524841800e2b32188c0070621208600391c09003001c8b547f1800e457a3d4c00722c51e360038ad88e63001c398475d800e1d723c3c00721b5088600382208eff001c86f477d800e3f4a3bcc00720991d96003900e8ebf001c78640cf800e033a01ac00700691d660038ec08eab0d844af47458d8e1df239dc20d0a3e0a2488c90388e5f15642a58a7686af0bbc53c40b18b8a25ba02ac0b1048601542a2433385e2220210dcbe3232e2fca066c2f1210d01be534819e80db171c769406b85ea46d2034c33f06c9001e003873a80bf15ac05440278666)) (q (ReplayFast.packedGroup 6 0x2bc65b88ea9387119c2b78409138529c61aa901a94cb200429e4a518b8a171c62645f199f633f218cc319244d176e1288e4f21f60bec39685da87b713742d485c507b6414c2f84a3998e2073c51c4a498b8a299251fc8f906c223ea51bc5c507b528be107820d11dd0cae195834e845b0a4c187822d21fd289626981171552489a505c11718410aee2c78593057527be28f8eee93bf17145bc49c38b8a28fa4dcccc51f4d22c61498e4e90ab2b3c5698ade8ed3346442a8769181901be053806e90bf130c5db436d86da217a412c0e9000d1a0613f8680904303dc8db47118066402213ec5b704f91a062978673843209ca333c6911f7d0c862978320856711dc159462f8a961564542432186420914317820714a2443c3318ec514a2152c5d785ab184518be122827f04310c8619085590a96131c2b58245040e2964636872e864315642a589c2848b2924061905f12ed076e2e285c718cd030e02c905f149226bc06184c720be292441281db0b8a282c49840c3904a030c82f8a4918ed030e524905f13be0a2451281db146e171478e830501861c520edc059104a15bc524905f0d022084122838103b626e2122c27320be29246428321048a18bc387868f0ce5091664282450c5f334c2dc40c39d8a19bc06142458c5e1c1438787111d8a1a3c3338245155e1be45ad4321945e277c51289ef0c960bf4387868f064119ce3398f2718dd2086340905f104a20841c0880c9043208482f8a49135d208682f8a49126218bc64288711d8e3b0c22f8bb28e231c3c34787070cee19943888b0c8d03417c5248825190a1a0441085b90e0a3b1445891e314e230a461a9147188122c651789df144a451c51b4681a0be29242e5856f104a22c454189af0d0218bc8ed832095070bbc3ab46818d022c32458ca4920be26e455c8c2d15d12096139905f1492255a0edcaef104a2ad40e790431162076c08484db08be42545e64a7196622b245a247578eae028c28447578eae49342c8801f09e1299e1b0843694930164524475784ea1d5c7274a4ba22e393a524c5591492152c5424a49a0be09cc2b58a6f0a96332452c872f14371714505c3051dad2826263856b17d527e66728bf511bd272e4bb898506b625a23aacce70ea926e650589ca917f0a242e28f20888b111c65c92130889215668c8a1a8ed312d450441f183e216f21a5c5c5069505ce25d8172844f037411343e987fe0fa201ec3bb00791d5e07189f88e8b132c53390948da709242b687b08d03277c5988745167109ce13f8272870309449268c75181e006c00f845d09e216441c0907a89e30f9403d43378b3634a2139c05904e50c9e267859b0baa0cdc3b44273a0be16dc139872f0eae21f4538832709e226e454185c50d02152c8a08a588d0317144dc8a97154113c6524854b14950c9e2e2905f0ab2154c89a8af5183a15bc37d8f0f064d0ace63c84f084e7417c139872f0566171483587070cca0c9c5458a830dd50c9e2ac855315ea452c5a542738b6e0b2c19381dd09a209cc45f81c90a2d0c9e2db905f05960c9c369872f117e2a3422f88551e3a14dc3404a8d83b2322428c85d30392341419d81d90ebd1b4e369855902ad2156397885520d50c9e19388bf82821d7a42ac7070d8221542a58559153a1f145474855951a154c61e87c518c5203645f885510190b961498bf705c90f8629283e09a7b31d42a24cfd8b1e33f4913406f89a6006c08b806e9a6f13348b24d3584a6215a698c4d3211129962e48a649a3709441f04c75a49a015c13a4c09898e0fe25dcc4c7220d28468768db893a328442b789d095072ee45414ae3980602745714a83949215bc541468198ea2f3434084df18122ba219ec33d047e08ec68d4c339866241a526c9c5150e0274526425f84be462c1904a8d951a1f1454d43818702057a307c60f17f92b3e25f84bd159d2e0e1128b8298d32504234893e981315b42b78c089867240423488fc970f28c450e8461144d0d7e893843684370d7c10d4b5b96b62e1c0e789ee98430dd422e4c0fa49a014c13a451186921442412c825181d2c4e2618b7688ff15ac2e642599626096423f4c0f984215bc57c4bff8b8a171c6344bcd8a8e303a5cec4c321d12e36171831b05c607041744b719a6223aa505c56f141514ae7f28393006614aa3aac9610eaa25a2211c155099a108c1f184ae96932e7435f4b13971a2f3417e8b488a5714ac8e4410d8b8a043241fc83f07820e9c6a04b058b8a171c6194ab9957215ac2b68ace86bf34d41af8c3e95732b842b78bfe840308045898301060a2c124f8c9f116e2027455c435f86b60d7c60f4d3586ba0d7c60148558ada2152306c74f0c1934c64d381cf12b530362608c0c999f119c4974c5b9a1225625b1c4ef09550e1e667838716c6136462d4c1b8882306a68ec09d23ad08e611c88ce8c17360c7f783b78c160f0c1db83bd1a691f8611288e88297041c0a58dec8c1734741d983bb1a8908e630582390fc1347e68f8d129a5b26544cf84df136934a62678ef28bd717ac7e480d31b45347e73e83a91d01347675983c11a6d330611e8e7d1c8e382c7428e8108ae1822153ce991c260a9c7424c17807600e40014c119982304425a8c169a3312fc25c84c7145113c62678e01191213c2504c4bb09722822388c5dd0e223caa03ac40100e9) (ReplayFast.packedGroup 6 0x94c1198217247a08b4111821910e209cc5424223843209cc5ff838717a20cf40e54217a47a471c18780228403045c3ac41eba31226d20e5caa315622a645c48a86836b418c59a41a184823b320cfc88f1a79062e0f28dc482e3211c323415d840e417a0a7c59905ea22048fd413585262844172410385f622c207dc71109e100de1d48122805f28b44e78a0f04123b32011d07d07ca03ec8088207006e127c25384e7117216648758103004609fc45287a120560c7437e8a050946158415c853f0b2a0d544e985b51dc2117c01785c5054e0802017ca0508b2085c0014023820603ec8758037094e139c45c907d012a1664011815302aa053c09a831d0a4a406c8b6859500ba21045a8802f0b6a22d42dd801d09de2922017c5990b2a16cc0174135842a084c01a402381f600dc24f8599208203ec01b80231eae38e40ae4023820603ec8759011006e127c25384e7117202542cc90f302b2361c18e85252036033c5a885950e6601744208f1301a203fc0f58133004604be16385b3059d008e1cd813500461dc409741358736305c09185fd0bee1af47f381348273171422c8c98826b04d409c8cc10e42100439e8e47036a393209cce851d32335c75141359d2a3a0474f8279045504be67f8d211a5633446938279010e089a091cc1700e5040e07d8207006e127c25384e7117204ec83e80950b3244cc08187f121e609343d088630a7e41bc2ca91ff072641cc0978447024620fc22f859d17b216ec16481350272016427b8171146231cc60c873f15e105c60e789cf144e28ec4e18a0e826b04d409cc05915862f5a09acfab064a13dc34386850d1a199476286e9053a15e437581350ade309460c8fa7181504d656b8af10a16273a091c45f0b3a2f9c0918171027204d448741398272073c56341718162271c4fd8a0313fe2e244fe4139816209940e78bda8247048c4f941359f560c9434380b10cca1bac887856f17ba44bc58f412f821211046c18be701620a8c335866d0c7217344e381710246073c506412381622aec1328b9a820703ec1038037093e129c2cc812f04de158429f906f02060e547f18123114a40ac5ec80b112be243c13288da82473f8c13782071eae0be40918189232a16cc2dd801d17b2252c43a8924825f00dc24f9088824b137444840fb8ac2150201bc5250a82149429f907d09ce02542cc812f00ba174c13784990aca331c25582eb0e66162c2c98425044647c401b818b057e3d5c099403784de174c808820706aa049401b80cf16a21d7c07483d305f2117c0ca8109033d00de2c59011040e0d540648f57006e40ac81a80fb0b7e1d3c09c813513ba27b41848a32826b28146f5813513c22744160413994262e1a09ac8d7061227644dc89d6824b164c2c58223202206fc09a80c903423d5c01b902b206a03ec2df81cb1ae6049454b8a13073609dc1e58e96826b0e6c0df8b510ebe04e48ce8e03059209da097d07d09ce166429f85d524561274399812f057e04d483e805d09ce10e213bc4ef1a423a647478e791b3e3a5413b8039080217aa21cc9d304fe4044141839b21d6166429789cd090616dc21c84ef1a42157c6cf4201840213be690823d1cf110e62dd914c857f0a0c7998c54826b04bc9158733050616642ea907d093a22042738a05093214fc02e83550269085e15f89f10b92247c683897c826b09fc87587a92022081c10b8e390dfa07f42da89cd026a117c2dd82a708b2000c7ce82bf943e2b9404e8c04854f13bc00182bf054e0a2418482a10cd61b1c21c8b7709ba2dca277c5c5049213bc1848b8b13ca27b455c89e889df1714277856f0c1a2e2413289d88c1b3ee459744ef964a2ca44dc8b22825f41f491587330b3222042738a05093214fc02e87a906aa404404a84ef14f20a043be88c7025e06e407a89cd058e117c3068d731049231e0f281ca89df41f4875922b0b32175424e8881202214fc02e87a91e263d5c71c805d012a166401a81fd118e13ba46bc9e913ce26e44f644ef89de16cc8d644ef803a35cc46888d711a61c0c46c4499894a0d4424c905f2022139c04a85990f0e42242b0826f0a7e0d5487584ef038e237c452902b05720c742ca85b502863b84837845f023a28145bcc74f1049237e24c905f211209bc7ab84ee85d71fc4175482591ca238447689b911bd13be27384ee8a53132425288250a2d139e2b0853f102215042b28b790e6647c404a85990a12274c1e9847d21d609bc02e852906a2139c3af8217005f166401781fd235a16d2294c5990a1209bc26485170a523c4a5bcc09516f203a43c38007198d2de62a0809519be1664284826f0992145c27384a502861d7c0c482f9063a0baa5b1c059120d2926524820191f2240447788fd15722422081c59503fa040c53b419f8402096425e8f9c8337067c0cd80f724012b868908ae096b747dc10c4aefa0f6164403d472d8e5a191a41bc361106d2b7e107901695a70fcc76e8148886b0ff41f38724881b0e7420644078c3a1a7422b8407086a031a547d1ef131d1f863f088d4833b067c547819c959f20241f244499bee112255cc56f171117062d985c086570cac1c94ab5899a2d8a557d23512390aee2c582ba955339f42038e84953b0dcc67e853e952f28c450e8a3b20a2289a547c1b703cd2a362cc9034950b24744bd811d1742))))) (q (q (q (ReplayFast.packedGroup 6 0x344a036c1a301ba48dc2f985f90c52190c0e984fd1d0a3edc705845500da486a1b5c47b0736110473d84290792344c01f92370bea1a541b583e723e239fa1b5c97b0c5e0daa1fac4411cf63a04214800907ea39f40068fe51a2639fc1da803f246e0f9c1a0842487eb110473d843f1d020e741fa4425910617d21fac00912be121c1f98d9300a6406485080ac870f13a48308e8486bf264c1abca1913290cbe7c98e4685f332c481a42eb9962175216ec0f50f7d0afe06b846d01410a9e7d98e0a854310043c38e8484ef0fcc34d41d18012407440a8e7b1c5637740b38fb51d0a03941cd83c91d022aa406e84fd01be051e3268d9281cb002404040df87e6461472940d187961e62004c2eb018a0be419780091a2600e40a38e8305f20a9c7408503002217d42fc85fd0c02190c35e8ac11c56037c73d80d107d60742068c2a71d02034406487130142102c6ee83fd057d037e0048d13028e3a0c01c82a7002217f435e85f50c023a0428182f901920fcc72984350e260b72004c1471d060be41538e8101a2032406f80e51b26391c28180091cf60fcc13b816502da05a46ee8e2b0542178473f848b07fa199c641427781be364c74080091cf60fcc0a38e8301ca391c28182a701a2394c30386bd082500260048069996a39f2004c0df1b26039472381471d060be474080691cf600241f58e7f068e2044125848b1c5605a40d18277028a03ac0798fb51c1509de31886bd0909002674083ff01ca391c06f8d93028e3a0c17c82a70192195c35c86b70d421a9c30087131bba0d5c004838d08a609da1abc0df1b26039472387131bba034406480a106be05940b4848b0bc238aa034c0e51c8e037c6c982a71d0203441f980430cae1ae435b86a10d2e18048c7806922a6028470584291bba059469f414781ce0be407180c506ae39f40a3832f8f0e391a0a3cd931a2600e474083ff054e034419786030c5a190435486b9161617cc2f48e7b028e102c56083eb05ff38ac0e8c89b1cfd051e0438e8107fe019c06884f30a023bdc245835f07d60fd473f84a51c5605a40d181d1028e1a9417f91ce86bf0344064871301422c8416e435785d6385473d82a71d0203440738d1306ae47c42c28e7e86af0cbc35c42f99d023a1417c84fd01d2391a19ecfb11c150cbe15385f716150c7621a86b70d4e07b217cc2eb1d0a0be40738d1285f33a0420082a701a2408c17c430f82d238aa17cc2a716150bae0718d92854f3a041cd82a71d060b961d883a51cf60e5473e42dd9bba0afe1508e7e854f3a0415383b31c2a39ea153ce81074e39f2150c16502d238ac07b82dc84ef3ca47054265903a382a12fc2651516082413282a705422f8450285cb057e2a0412f82770d122bea12fc2f1052605541e782e905f6090412f42bf84ca0a9c1508a8b17c228142e5914b1c4621d4334827705f6065c178815522fe0b9a153c2a70966281417a8feb177d09961328855096628148508bbf054f2814259868122ca3052132c265054e215215cc15506ad0a9e5df82a100b2281454082a7182a417c44782071c4609da153c55915150a86901885f175909de13b8b1316d909de25e8b6a84cb215450284b32141086e149907a84230f8480d41df8482081c79141d985421bc4335853b0d8e345a0e6c56f0df505de2cc89ba820f3af47ee8b5880eb05dc08380751b0a073412685b70a2613443b9851903b204741678de8839b01d42db82650ee61f620bbc5190a2609942688075048a491c3b9817700ba182a0bbc2650a32144c2688075048a491c1db41078ee6144c2688265174e258203ac27700ea081c1328513099213442598773020e14bc10d8177141e304c0ef8c0282ef1dcc13281070a5e086c03a82070a2613442598ba10ad61b140bb8a670af61bc429d417797c6153462141078ee601d410382650a26132426884b304222e8403a820704ca144c26884b30ee614640e682b90ee6144c13282a700ea081c26884b30a32073415f8bdd14020474151866b0c7205dc04b83f3020e379c1978022857f0a9c1ad897a854f01d428984c909a212cc3b982bf186228b408782a70d920d7a15fc77300ea099428984d10a322e8410384d10966073415386c916ca0ae650e8be3054619ac31c817715c60854923860a854f081c3a54211843628d46328c3f03bf10640878f9480eb099428984c909a212cc2e987730a32073482f8277043601d451a8c1f18ca30fc20c810f086e1e943648af70c7632ac3ab8b9080eb14643b9851309a2099482f827704360dec26481cd00ea077c10682cf1cd1077e54889c5153e043c25b84190e3a298c04b8275149901d628984d10ee614640ef811d174202046e98df31bde37c466e820d042201d213bc5191e223b842d989e284cb09941e68d8507aa3b9400f839884cb36147f390e6849b0504067422ba1b2400a113c4dd0a0a3e9a111c66522c1072e0888144817b2e6405e41598c7e18ac07981450297122c274402f8f6a1594149868321fe00bc0a6875e805f0a4c34190ff005e05643af402f85da1ed4149923d042e0864120868321fe08b48368283019e001c0e182230c9a3c04772801f00a20e641398aaf005e21c45d08ddb029636bc6ea8457181500be5e88aaf17fe08641c381cb1c8a363c6ed816d005d088e17687b521fe0a4c34180cf0386) (q (ReplayFast.packedGroup 6 0x455c7f4404d88ae0992024c3eb06fa015c6c9403f800a37740e381bd0386382c7238e2b02ce1922006c0090f9900160028053207639f2002c0ab1cf601247418009000a0e6c1dc83f4800b003405f8e2b00ee0014689804d0231001672380ab1cf6003400284f3007e17e43218ac11fbe364a03bc0ab1cf600340048e81030e3e4c689807702d102fe0558049001a02fc2b18c79023902fe05f80490a32001205fc0ab0092003400281052166047201fc03f0021014e004800d2032364c74080491d0602ac73d839f001a0014279800907fe061c06b80530816344c35c86f50d42463c70540ab9d023f9c05f80d5009202ac1e98bca81ab003409040bf885239f40248e83074a0ffc00284f3086e258c23a85c306e61b4434e8357072101de0248e83077e2c2c2fe86bd0bf2190c069800d000a13cc205840107fa3a1473f8e35012a38ac56082a11c8d01260248077017e3db473d40bf9d0201dc02480091ed6344c02983fd06d501260048f6b1a2639f403b8e811a3e0ffc0298e7b0882014c73d80db001a001427980091c0a2f2c6c98347161639fc2fe83eb009101de002800d08ee0472029c00d000a13cc0c392371f821c92006ccb1000a00346c9800900a61b2a01ccb011a250036002816509e6003473d80771a2600e47238e81017e03460698b0b01ea17e47428643060502fe268851b1c2a347a01cc077001a39ec0b281791c560cf468980391d0102860d5861d0c521a947ae90cf060e0a9416883151cf100e60d58039078201b458583eb0be639fc3149217243501de1978e81000a003473d807700120344741816509e632d473e83a507fe016c37a8e0a80b70694324845300b618f203bc0d71d01003600680d301aa0cbc689400d82ca0014279800900ee3a0c050800d17ca3a0473e839b07fe037a050c1651a26390c74040778012046c7058077014238ac00284f307722c2c2fc864315823ec472340778236382c0b280771cfa0e7c0798043001201b4050c6f51a2501de0bc8e470086059400284f300ee02842ff86050d22190c0e980bf03523a1440281311cfd01de1f680771cfd046e002804309a205942798cb101e6028430286430c923d6c72340f387e63a0203bceff000a32c40c0850880db2c2c0699026802f344c03b8b0b07123ddc6c940059d02001400b8e830a0601b47234005800a01b60368e85037a0024126400581e639ec00b8e831d020fc41cd80091c8e00141e386f51cfa382c22983ff034a016c35a848480b71a7430e838d002604a2002ce4701e639ec02d80050326046c6c940059a263a04723806d1d0a03cc73d80171d060fc41cd816501ea364c0bf8e2b03463fd400281591c1503d606e8b0b0bea17e4300864321a62b0417f400582ca344c0368e85002e3a0c74083f1073605fc71581a31fea190431f85f70c560044002814509163bd2036c06d0256382c07a80f3236e39ea095c0171d06114416e8e80823701b47a6830f11c903de39080dd0d7217dc58582b51b263ddc73040f3802e3a0c74083f1073600240c88e8509f210040f48e4701e6382c37a8d13246e18642fe81650d7a061c39240f38352037420084f908a2046c12a84e3091603dc71580f313aa3a1c31381650d7a061c20540f781ee0fbc0c3815f0816070435c8a171cf23da4185812a87df05940bf80df1b25046e06e86e10dca1aec322840b023619220f4c1911d0a005c7418e8103d2382c22882dd89f2263a0f4c00903721bd40f441918322391c7c980090322391c0de8e8103d3344c21a81e283230d5400b83f10012064470586f507a9064e0049018832306440558d1283233a0400b8e830a0603741f8839b246e17e42fe86430d7a19240b281870825046e0b2818680f3344c2fb8078802f3a04004801707de046c21f418780120fcc0b4d0191b25046e08d8e7b00da05947218d930322064c7f584828237391c08d816905ba382a0b4c3f1078a39f41e58d1301ba0e6c30484571d0a061c274848b034a05940368f5f24362084715411b87e20f1473e83cb1a26016c72380dd073601b4004811b1e9a03ac07a8e2b1902382c30484571d0a13a424581e91ebe05140b48e051b2507a668981878bf201e658580791b2640441c440179d020fc41cd806d0012115473d805b07960f146898e7d030e1b8c08d81e91d0a03ac7058457002e031a0c3ce811a26036c0b2818702f2364c7158b0b0be617d4314860121a639fc3df82dd01d6382c0d592170289115622a8f931a251156036811d086b05940c38434887f01b408e44359c86364a1facbe51a250fc61f8806d0fa63a0a1f8c48100db10fc73e806d068a0fd41c9406d88aa344c740806d1d060fd421f8e7d1cf631e41f892370bfa1af421a836a88ab0fd40048be4887f01b47418e81074a0fd421b89628873100427c878287eb01b41fa837308720f1c45a443980da3a0c73e84371dc20d7a21bc44f08a63a147db8e0a884b18bc4bd43f59d063a0473d8c79079a3bfc73f83e712ea0fc628184f91c8e3bac74243ef9ed6344a1b5cfe51cfd01b603684411cf63a04004897307e6364c0299019206e02b2036c4411cf63a0421483f507360dac73e833f00da02ac689803f084a48da055c0091ed501b62208e7b06d639f400483ef07e60f9c1f88d930156014c80c8e4702ca05fc715806d1dca) (ReplayFast.packedGroup 6 0x344c35b86010e2602d63db8d928157001c73f8e8100971a9c0a58c828083012c02080051bba012c73d80470736001c73f80371cfa0d0c20184f308fa3a0406e83e708161ae434b842506cd012e1cd80071cfe00dc73e840300ce00146ee800907963a0468980dd007601cc0a080790be618b430e87651cf2069c5a68e770442070c0e38e2b1c1603bc0b38fe1208a37240934041806e39ec0038e7f1d020f9c06e839b1cfa010471581c3081a1adc3538c83091613aa020c0071cfe3a0406e80051bba32cc0208167034603bc1f380dd008e0d0c033808d0d721adc35d86a10d2e17943158643230205241b3828d0a42051420d85ad0a6e074c2808ece8083001c73f83e7081900de0038e7f1c2a39ec74080dd072e0e6c1e48d13246e00b62fe86bd0b09003e65f84e8800f00146ee80071c8e003c0208d92801f003c74080071c8e00b40028ddd009600dc73e8eff1fca201424583c91c562d7c6894037801e00b465880371a2635e45b782f7015614342ea40ab806e344c5b78d7902ca3a041ff8067001e001c72380dd000a377445c8e2b033203bc26684eb039239e432985651ced00de74083ff006e39ec19f8067001e135c0038e4701ba00146ee804707ae32cc91b838f0be61a743148b1b0b5a02ac2798501117238ac04480ef0346059c0a28fe10bbe452420d828b0a461bfa055ce81006e39ec91b85f90c86003c0038e4701ba0254004803f019d003e0038e471d02037401b8e7b1d0a06a427e800f03a605946bc8d13076a03da007c0371cf600b432085f7246e344c055800f1cf902ae31e804b006e39ec32085f7246e344c3508e85000e391c016800516360134203809783a2382a025c0371cf60e6c1ce8fe51cf9001e01b8e7b012a0024740804b1a26018406d92370be6033c155800703763a147158e790802291c2b2827880ef00240674053800a377407580ed054d012e0a380051bba02ac0048006806f00b40028ddd006e364c0798e7d1d02004c06b816d02d6391c7158ee31a26347c09185f30072382c20382b71d0900e607e8fb2806f015c0048f5110221334004903f00ae02fc7a8402d800a025c6c980390096014c0168e7b078e00da016c0b502ca014c1a6802d1c5601dc74281af000a37740778e831fd2185431481ca816b025c6c98039009600247a84053812e364c01c804b00123d4403b8e851d0639f42278aa9000a37740168e2b01de05940298e7b1d0213e490b86de807301dc01c8e8480ef00146ee802d1c5603bc04b8d931d06002403b8e7b01a202bc0568b6f02ca007c6898fe90c260f9430a80b509163ffa068c0051bba01dc73d802d1c56025c6c98e830012034400f804b07ca344c24583b916be0aac72340d180ee39ec04b8d9300123d440b280d11c8e063c05f40d1800a3774741802d1c5603bc0d186171d0102fe17b82ea80ef025c6c98009196240fc3678ed51c0900b604b8d93001200b4742807702ca411c71a40779d023a0c0168e85094a204473d80051bba02fc70580ed1fd2185434e918f00ed02fe0168e850386129404a800901fa058c8108cc322cd00b674080971b263a0c27c80bf01a205ec72381a901ba074c32286bd005a1c82068c0971b2635e401c40bf812e364c01c81651af1025e0028ddd012e01047234097800a377404b80ab9c5605ac0094097815600e474284a51a263a0c04b8e7d075a034c740801302ca45cc77580d11c15025e05580391d0a344c1a6822f012d02ae05f80df1cf63a0c0028ddd1d02004c1f9816502d638ac0558e0b01aa201474240d588a2035206fc009160102fe072839b1cfa3a0c0028ddd1d02004c06b816502d638ac0558e0b01a2490474284f9017d034627980bf1d0a129471a803107c902fe1ff84071fa902ae0db91731dd203f4911851280a300146ee804182da004a01cce83000a3774689803b08723a0201bc3470dce3bfa016c3a5045e39f2009ce8101ae00146ee8041005a3a0c01b8e7b076210bc72982770c06004c09f4037805a3a0c74080051bba010401b8e7f07d60ff41de82be806f00dc1a2802d1d063a040028ddd008200e474284f908021e0c6898eff00a20f1c3734039806e08bc0168e831d0200e4723850301a2344c1e38fe4807300dc1178345001200e404bc09516163bfc125848b017e38aa01bc02d1d063a0406b80051bba010404b8e7d074a0ffc15f83eb1cfe02541a380ab1c8e037c367824b06a220447158447091603d468980bf006d03d61a387bd00462fe206fce811cfa0ffc74180091d0a13e43c181c51a2502ae1ff80051bba01041d282bf07d639fc06b8503090a1aec32181d3158206a4715824b1d0901b61ff80aa805b00b40368e7d07920e5a036ce81000a377402083ff00da39ec055c3f3073a0afa036c02d00120f2c041402d9d02035c0028ddd0082344c7218e7b01be2c2c03685f30bfa0fac31486bd1cfe02540798e7d07fe104427980ab1d0a22e44088e2b091600b405f8e468157035c1ff84110e42101c7238e0b1f6603f405540f3878a3f9206fce810782344a06ac0051bba00240d991e50c3e001c30087131c8d02fe0028ddd02d603bc2f98629028a06b43bf8e7881570fcc73d80051bba38ac0b5800909e610240e28d130e32095c0dc8005001204cc39a81e300362ff4266838680ef3bfc73e40539032))) (q (q (ReplayFast.packedGroup 6 0xc845f8405188ee42bc4d1804d8ab22402025d113025e170a024c1610e9d011e2d38898808b131c0e6403f8a4a493c2cc803f008a337c82f853f06de0ddc011881120220bec3bf84c90a1214a428b921504de0d44713829705621bf409c874f11ba23644fc88d30ade3b5a022c045007e14942cc853f09ce1aac2679214808b0c3401f8fe50a4a493c2cc905f0a7e139c83e86ab20223f8c267887104d60f8416f841d198e1dfc71382970a360ac460d8bd90e9e236a020d1eb20bd00fe82f85250ad2099c8e3403da43e28f41078a568077447c555820915f100e65578cae800f28bc00340378ba2161c174402d8f6e066a00bc52500f6084c10a829b07c600d2009c2250001004601191c6801b133415c400b860a2262004c3ff15a5001e48c820912050016782864a8003002c7238011001239ec00080131d02001c73f83eb1b262b141a28057001a344c1cd80051bba00ec06d80730bea18440b288931c5603bc0898429005900460068d1300260e6c0028ddd00763a0406d80730bfa1af400391e11cfd0026009839b000a37740068d130076002c7238cb1001217d400b4009800a37740088e83085e003468980071cfe0d04009803b073600f4730800b1c8e002434a861106ca0fb46c98fd102ca05ec0418fe88023004c1cd800d1a2600040038e7f078a3a040088e7a8027004c74040179616364c0c680168027001c73f80131cf6003468983b5246e0c742f985f509e61a440258c8317d23a12009c3950001003600080df001a3a0c74080071cfe00146ee8e7b008e0d041d883e7085e0d94349869103d9003600680018016391c00081b90012004c0f180370026002c7238001037232c409b82bb000a3684741800b1c8e06e40038ddd0012078409b881d21fe3cbc71587c3174234448d4813d19d100de009800b1c8e00040dc80071cfe00146ee80091f6600e400d81010dc6078c7158e8509623b9c2468d1f12ca238c23b8ba28027002c72380010372001c73f80051bba05940098d13007600dc7d9805300720404715803f0a1e3a147408d1f035e123406d8b66806f3a0c0058e47000206e40028cb1006e04dc15d85c1232a1f6201fcab5070d00de00983d2805b48bc1c140138016391c81880019cfa002c72380091c1600b4000845708a63a1474186e302ca19340098d92800300040038e7f1cfa0d0c20180371196187a01bc0071cfe39f47058001006e46041cd8343080600b40028ddd01da019c0058e47011a002491c8e791fae398402283df0d5217940f7875d1ced00de0038e7f0686100c465869e805b344c0008e7d075e00146ee803b000e39fc73e84031d02036c8668072802348dc06d802c8003382c74080051bba03b40038e7f1cfa0d0c033800b1c8e023400483eb07ce364c73d8057158a40fc4498165031e38ac0d5801101b6344c771826904e23a0c73b8e6108a600040f78ff2802306ac0028ddd01da002c72380071cfe004430f862b028a123474281bd0ef100460d580051bba03b40038e7f1cfa100c033800b1c8e02348f280c708a63a1474181bd1dc6344c68f803b00e60be405085f28017002400581a91d02014406e84fd1b2600fc73d8e0502ca074c32080371d0201446c9803f1cf600240208e0500ae02b417b8011000e39fc1a280491a620dfa020c03f1cf600440208395006f00440288d931cfa00dc3db8d1e806f001c73f83430bee1a8474080dd000a37740d8803723b2344a020c00b1d0213f406e80071cfe1ae4207403f802201446c9800b1d0213f40038e7f063a3452008c00b1d0213f406e80071cfe10140028ddd073600fc73e80111cf6011c1a083e7063a102c68986b907921a5c87a8e82802300fc73e839b00a2364c0058e8109fa06a40028ddd00120f1c68980b5002100fe1cd80511b26002c74081a9000e39fc0048343008239ec01f8e83089e06c43518643016a3fd2020c0071cfe0d0c0058e8109fa037420283e7063a102c68986b9006e1a840d8403f873601446c9800b1d0213f406e81a900120f2c03c8641016a074a01bc00b000a113c0268457012e3a0a008c03b0f21002e0038e7f00160ff4740400b806e002c0208e80801701dc73c81a7006e3a0c74280071cfe02340028ddd0012002c689803b01b2004403085f904f2190c110803f0a063a02005c0051bba3a1400480771cf2034400580bf04f208840e18e2b02ce03bc0e38e0b034e00dc7418e810a06185c02d80691cf5002e01b8e83000e39fc0028ddd00c6002c0338e0b1cfa3a0465a8e7b085e0f9c05540d181ba3a0205fce8500ee39e401b8e83000a377400480511b26023c05f81671c56070c06740bf834e001c73f808d0d4a18f47fa8e8080c301847a48010816b059470240ab800e39fc1a080051bba011c1b286930d321a4411883dd0226122c0b2816720da38aa041c0ef1c5501de0048e8500a2364c047876480833a0c1cd82e4806f3a1401b804100ee014405a8d1e80ef00146ee8e850106344c01d80d900e617cc314861d000e39fc01b8e7d0806019c04680511b2602ac70580ed034a049c3528077038607247158e79060e3f82055ce8500a2364c0e38077811e01da041c0ab0082002404140ab800e39fc73d80bf01561adc74080dd0b0902fe73d8041000e39fc01b8e7d080600146ee84f31d0203741f3831d0816) (ReplayFast.packedGroup 6 0xba2072c64b18b101fe2a58c7100a71a0402c80e500fe014c09e8941097e2d4a09ec13901ca014c89d820f1f0a198c37c892280a7039403f856d00a617148a08afe81cb01fc2b68059027a3c74072894108d20d2c583413d80fe016409e859f041e075a09ec941097e13d4581407f81b604e4010807f0ada01642a5820f027a30446368b46827b17142b68c1122823adc59d407f85e21074211815500fe28943f8413984be15b409c8a61230504e62e2825f0ada01648a08b371e3904c679580f6806700cc296824f024504ae898821c82470f942b4410394e627140e78aa2816b2e846e2404f992e1752012c103016a009412f80a51e5e0a0c027827f101a04842a789331366046448d4121926226bc48c81198b8a04b2027c1c5009d040e01281031e2242742c480410a7e04645fd8f908233040c7888589149e14fa081c02502060dec08c834507a50466012810306f60e641e9410387aa0edc0504025804a134c17a90011e21009601289d3004a04640818fe700ba1c441e9837e8207048c3a280b5014a040c0f8839720c202845ca84670aaa269208cc0251e2211242c4853f0e2d00960918745016a0294797802520c2112478081210a8a0462090ce751ce2343c1dc83d501410466003820d1262268c473899b135e0b5c1c080f6804b3b842cb812102323cbc77082370672029401283752496040c091874503e202d40958239027641843b481310dae12444cd81378a9e2672098cf0f026224c42a789328263452c686827f123104ae47388ed11c623a446a85c50e75009679782370232048c3a2839500490486221902a804b02d405281031e5e009483080a10242119c4d2838b044a3a2a091c0b50246132c27441239dc2165c81540b580d604ac2678123016904ae035812302063cbc09587fd0c4a02844bc8933130e0a241ad846321ed04ae09180a5025315540504123824622d426480751fb20714772801f07320f32091c1230a35013e0278542824f08ec66d412386723b82012c0a520c20092090cccf0141046614181c48207029408c81031325046678885890a8209fc3918a230231046e106820915a904664c9855512c50416261820d0ad60d840ec40fd841a03f2081c54f1321040608788e081fb082457440f781ea03dc07e894303e202844a28555014903de07b894301fb02942a7894481ef406c1aa893d007e25244a0825f127e11844dc40f5928e297c01f894720be081c6348059199a2482033cf0f00cd03762ad80a0816302842ad80a481430284052896d0aa625aa050c0f512d202c406e80a11e662494052827f121e04b42b7895e8143252c07a896912de417c103901b0142243c3448213010624ea050c94b01ea25a44b7905f040e406c292803f04ae0284895893b124a16cc897849b1e2103d64b580f38a9e029206ec03f12ce12fc4af40b5807e11142c58dbc814b23e407680a5016a240c25f890101ba2412077c55711ed03b648380df816a037c48140a580da029447d80ed120e119447e40ed816a240c0528a3f11f623e42b58577016a240c47c856b00da117c48485c50e2a029447d842b1e2224142d9851f223223c2052c0b51206029448380df8a96241206dc059064102962cd806d08be23e448280db0b7a3b840978f430149036e05a890301be2412052c0b501b6240a036c90911fa03bc0768109016a240c47c856b014a1fdc22d806c814b23f42d485c501de165c076810911f202d448180f31202116c1fb88fb11e6029420b828b0d7e1b242f3866d0a623e12079c8fd0b8a02d448188f919c24582077c907016a240c47c856b1e3a2422076c0ed120e03bc05a890311f215ac482854d11ee01a447888bf121103be05a890311f215ac47d8a3f0aed03b605a890311f215ac2b840eb82060c8a072c20f0ada0b0205ac03f01ca240405a80d911f902d605a825f11f6039448088fd1e22105c23085891212458429f86c1215902d647e8901121203ac07281f111ee137406c8cf1072e02d2075c0e503e223dc480846711f90396619890716c623c40ae8ccc81b723f42b5890901b601b6036890081b7036c47a832701bf153447b40dd8a5e12cc47c84c3098e12e447d88d111fe107423c870b18f204241aa90a111de001c88280d481b7234465e85c511f215ac2a6871511ee3b1423e919b00ea467c47840d99212117c06c825f22c21b0480d83551e0e23ea06cc47b19e20e5c47b84dd028620fa039d24f00e503562b68ade80df0bdc03740d38986299a068d255019d031e2b78bb8817f024c69a406d8b8a2e22021c04300d902d60a18b94815b0a4c00b85fa8157057489540a1921e296c4a5409784fe29b4292901b20be081c04189411f0a198c7bd80970ad2096461d4097a0be29b480d8083062e008a041c52500f60a6c53b4079a15e062203bc5c70b9a19fc2ba9207211613840fa874880e7005c0cf40698b6616f2033c15d221d018e5d083210f61016e1068a9e80a7083c160405180a211ec02d805308ee13dc4ca89a7136a01862e2916880b7014423d805b215e26b202dc47b00a2016a029c47b00a21e2c54e89ad00a6016e2b5897a80a740dc0294057841a241a029c47708f601443c58a9d155e269c0298071128d014e16084bf12f501468578bf1215e11ec1af805300a2152c4bc905b1289014e0388059215e)) (q (ReplayFast.packedGroup 6 0xa4c2d9880901f203ec0a381498ace109c897413581de0a4c2d980fb0b2e13a40a88089011a2b3c8308e3e81f303bc26980f9028e0a4c2d982f122b220741708135057903e605780ef01f20bc47d484a103063faa07cc0ef028e094c14985b301f6165c04288090ace44bc07c8201084d051e07782f1052603ec17485b30b2e02fc5678ca881f721b4077c0fb015e022404580f701de422c0a2c3010ce903be044808b01de1fe207dc0af0fce208c044808b01f504fe33b907681f73fec10487c081df47543ef40bf830a3faa057c0af010e023407780bf027e41846d540ef827e03ec05f80af0aca06fc043808b1f3e365c0458087037e058c6b48d9d1dfe2f7c22b80ee827f02bc0448087011604fc0e184a10aca35ba09fc0bf09d503ee05780bf027e09d4447856101f504fe0578087011a022c1288d9a81df212444f8301105d02be05782f70112023481b8f63027e051444780ef10de210c4358e4909b61b6c3958e310436200a077c1470ad622cc427907b052603ba0a3c14704be022404680870292228c4c18f8d06c2425a0a4c08d010e052443f836107f21ac41c24149811202340438e4909b61b6436d86b10e560fe41b088451c6241ec1498806828f022445988a7110a136c03241459c1a097c044808d115e21ec4468f8d1e2e1c542b5888f118904fe17b8f63206e0224046813f107a22bc4468f8d0dba19fc83b413f85ee3d8c706903704be04fc09c814510d61c542b588a710a609b482f41458112023472486dd0cfe051483b8822828b02240468e490dba19fc0458143a1161d3209fc089011a022c42688a31282260c78d908a827302240458f7b0272212c457908b106104e67bd8f17011202340458e49092a0b6c41e40ef8112205c4428c27114d02be0c290a080db482c036407588fa146c3c3807480db46d4178808701161d043a690770cf6065c579803f0ef501ae10487c6806f01b401b802508f21d84012845f015e01ac39b40af898a02bc31b8f0f0d86043c79c40af8112021c59a4037806e1fd40368087011602bc176883920ee19ec0cb8af301dd02be01b87f5027202bc3d9806d0112023404385d50a12133c455813f111104e6043808b0b36166444488c1027219845794037815e1ecc036808701160bcc19b8889027219f483b883904a2050c2848037190e056c53d810f1929050e3d98089011a021c455813f9f1a1b7431d8b34827302bc3d98089010e18e459a40af84fe02ba077c03f118102be05787da81832bcc896865c815f1fd40368177118202bc26882f50416022404585d5043232b47fd8c9f05c220e2057c27f015e20e403681dd01120234043808b0fea1f6c104825d03ee19642bf82871e2e3ff4455876f092d02be83b86791e1e09fc3fa91d10fb501b603687750f12009422f80890eda02bc3b0847b0ece028420d84d91f421b5c3668f310f0102be04680891f1a1b7433f802508be2fbc1aa86db0832171c83b874d045a1d1c3ad91250ef614fc3b3851d0b0101b6060877500da165c05788a50e6d039626684cb0f4502be176922b0ec20224043810f166a18dc3618e250ecd01b62cb88a5004a117c072847b1e660a0c3c08237023a097c046808701de02bc0018d952486089403640af84fe02ba077d1f101de09fc56c40e58b2e229413f8f3315b21e04295823701ca03be3c08087011603bc2b28d9081df15242b28bde81cb02340438da71b29031e26084bf0f3d030606087b3018e05542668089011a022c3d08ca10aca329a063c0c711820234043808b107241dc33d81970d622bcc3fa85e310ee222412f9090818f030469b87b2818322ec26088cd0b8a022404380c70fea03942e6871b15fa18ec359888902ea030467140e58fea15bc43b40c7919a171406385e31111031e0448087166a2bf43198f7b20ee20e443b856b00e62302060c355011a031c43b40bf899a4282026c58f0842107420f803309e201bc01a4005800a156407740058d02013405f824704be039458a805322b61c1c09c8005157a030455f40058daa0c84340813f17522c4420b800502862d4c14885350a660b020a1c00d00fe2eaa09fc6d506421a042b580c11b8e2d54006807f176904e605f80e5009a1a045d680c1130502fe072804d0d0202fc2348954817f1a0402680bf027212fc4aa41398d0201344a640bf8d0201341908053017e40dc55e40bf8d0201348ad8955009a1a040298139121a0c8434080bf0e0e1b54072804d12a601fe82a807f1d7904e62b580e5009a1a045658f1d0b922d82072c04d0d02254205fc2f1206602fa026c04d01ca01c4190404d81ca0c84029804d027240dc55b4139809a24ac2e4862f0ad6014c2d28139097e33842e6854b0ce219fc2ac82a8827301342ac8a94809b18bc2b581390b922b2c02641398b6e03d2072c55901ca09f453f854b04be300424487070d823c1c29b853918a503962ac854b04be15ac07281390182260c325870713be1baa09cca8901ca15ac12f8361027217142e48b7e81cb0c8402980e5018204fc521800d14a104fe06083610ad6097c09cc57308de3142060c5a3018211942f740e58ad6097c19080531306039475b8c2a81cb1714572800d160901fe09d83d715dd014e06d80530272152c03f8c23097e03943838c9d00e22e5a05fca0b0846055405f813d8fe2) (ReplayFast.packedGroup 6 0x20b459a879a80db1a0401b406580ca1e7403684d1007e213c03a87ff00ee1f9c051c0a31da901de043808b018101d602c803680db01b40ae8075109d01b601b806d109e0164002406d806e2134032879d0112022c7fd882305e2223c69887e7108a097c237806d18a501d610687c080cb00dc0b28065109a00fc06d884e80cb00dc0b28245040e0194234884880cb00dc66680590ffd00de01b80650ea501b62b7884280cb01b4032874080db01b4103905f00da083c10487d080db02fc044808d010e022c12e81f70cba196433081970af215fc7878f170c721a2c0ff82a320ae2cd4192810902de12546fd40658f1e019403a806d017e228c25d8037109a022403b8941060245f444a407780ca01d403680891146023403b8e4b112901de0328075017e01b445184bb1c1a1b6c38d9071116615ac4374075807e02fc0368e0d006e022404580751096229c03b82ef1062422c33c8f0f12161f2a03bc06d0f12165c2ea84cf10d6039443f40758f1202fc0368e0d0b2e031c0778075112e12ec12b80b3016e02e405d80890ad6039403b80af0baa133c3b040ef811212ec86a40c7806e210c044808b01de1b7431d867f2116031c17780f6818f02240438b35018d03be044808d1c9621a2063c7890b2e17542678864815f0bbc4174075806e2122032c0650e6e00dc0368089011a021c03a88af10ba073c0b9841b113d01d60368089011a383401b807520ae18cc78b8e490c721a3426081390c6e3c3c31d81cf015e21fc087904301d6203a057c06d1c1a1734032808510d60e042b58207114e443c056880e80eb13040368037011202344258e490dba1b6c33f871b20ee208c12888430ad60844427406d80da01d441e82ef006e217405f80af117a415c9158637111a1b0c0878e25113d02be03a806d107a0bbc0578788817f019439b407580ca1cdc036878900ea02fc45e90a7021241fa05fc06d0112021c077888c80eb02fc865905680db00dc032806d0f3a01d407c8089010e48ac42280c7104603be0da907681cb0234043856b06c2446c3588c08818f01b401b807501f2210c915884500ca1e742e28089010e01cc427856b15f901b603a85c50f120224045806d0982415c319863b1d8a3dec84580c708fe03bc072883281df01d4036807301dd03962e287810b4e039414985cd0b5615ac40b40c78b2e20ac82787810b4e031c2c880e59c9e0bec2ec40c780f612742d5912f100501b603680650f3e01cc3d7856b00ea031c3c48597011a021c82780e506c20fe435791610f4d01b6032806d00e903e603282ef017e03bc036c79b00da1e9c33f872c81df022404590570c663dec0a140bf806e1d4a03ac7890b2e019401b8089010e01d43ce884d0992413c41190770cfa18e459a8845214e042442184c702e901d62e2878900ca01d41778073015e21bc459856b0f56131c044808d010e1c042e686b10c760fe40ba835506c2042422e8982815f13247f540758f1202bc4a084c9010a00fc03a8833105215343c040af8112022c84586791e1e02bc01f8774815f1dec48587cf0f1202142648075016101b603280370112022c3cd908b0f390196044808d00ca01b426880bf0cb23c5c7bd80af20ee22ac41c8f8d05e23cec44440af80ca0224045806d119a00dc42c80bf0cb23dec845883905e217140cb80af007e21dc5e8911b1112166c28440bf80ca02bc3fa806d010e00fc46083d90fb502be05f800d00ca21dc05f806d010a023404388ab015e12e436c86b1111e094401988c101de15ac05383f906ba0d84430888908ee0db2077c06d010e022c6438866817f019441c887700ca227401b806510b241dc33e86db015e22ac46686790d863dec2e480850112022c2d482d909ae054c05f888909862f4c38a88610ad62a9446040bf80ca01b40b286f710e102be0328089011a227420d8495097221da036c065117602bc45580bf0dba19fc0369077107101b603288bb015e22ac25a85c700da1fd405f86db0e36223c460856b10ed02fe0448fa1113902be032806d0fea02bc0068838815f019405788ba80db019445d806d115602240468087011623343ed8e4904124772036c0650112022c03688391ff608243ed406d80ca00dc42c806d103622ec1e78877119a0bec2b784bf0b8a3b5a036c065117601b43fa8065017e20e401b8859001a22ac09a88cc817f0194057c08901163fec43b8207097e41742b5905f118101b601b806510b201b441c82fd0e061f6a036c065117601b425f887680db0bc40328089011a21dc2b7806d1156171c054871b1e1e1b6c8888f8d118234c4444406d85e200dc03282a5011213340aa806d059a3292036c06510ee15bc12b8289039a3c84787810922223e9430785451181019601b806d017e1d4c0578065117a1fbc4098305051223243e74065815e1d4c07d80bf01f238340778089011a12d40388065026a1fe443d888d0ade3b4207cc7ed101e03e414488c90f9504d61828089011a39247c48ba480cb022440f88130fc6201c40184db0ade019207cc80f060a22ba05fc0fb01de165c2d98293028e03e409a80bf1012052205fc147015e02fc046808716b6417c0038d8c817f03bc0a882f1017d05460a380ef05260a9405980bb011202347aa8151094238cc1578faf0c9a38bc714875119ed054609a859701de)))) (q (q (ReplayFast.packedGroup 6 0xd62a680a0802f00dc07a897b006a0c7c3c589b1002e15ac2b789ad123a067c0568033046603b416780131269005e01b80f5006a25ec4cf80a91e1e005c07680f90a9e26b200bc9b5006a468c022803f134e07ac00b4045801624744bd8035133e02a43768f0f2346171c18f8785135a2abc2a680d5053a44344b6835506b20d841b1828f051a04242ef89890c2a01441598113089a090c69684e9134e02740e781e51b1100de01a91a312f600dc4d6856b00ae0b0201bc15d136226d42d381d6806b26d401a80f50b8a0c7c3c5897b006e00fc4d384bf008a24742b785cd0d1e014c5b8832480a70bc40aa84230a4a010430d813c808b00d407a8073006f00d407a897b0b8a26b42b58037123a003447584c70df61b0c41b89890996107402b917a806f26b401a80f512f617143c5820f006e0a74151910f050e042449a804511163ff406680e119850116107856b11d62e8402284cb0c9d00de4bd856b0cda3c3c2e69005008a12fc4c488eb134e166c1fb4035920e25ec180828b1192247418f82cf006a15ac4d6803f0a4a00dc026854103be214a026c11d03ca2dc405a4037807e269c18f807916e205c44ca403586020a2c464891d006e130c01a859b131100de18091ce806b12fc26389a70dee142200bc5a70219002e01b805900da1ee4005872700aa16ac03687de801700dc02c8017040e014c026827500d600d401b8245014e02fc2dc845f00aa0c7c006803305de09445c6859100f61e34403800b1119013603a8017040e01ac02980350cee199401b808520ee20b43fd8ec32206117c084905f01660c840269194802f00dc02f801700a61994177807500ee03e44388064810f149c2784077a21e201a02fc0590cee199483b805e802f01ac02986af0c6a02140448087011602340068017015e01dc59a87ae815f02240438b350f3d02363578677011a02ec059408d806a00dc01f87810b42154c2dc846f0f9d022e04680890daa3e343328037221e0164407406b811a022436a8f8d00a61abc33b8037048a03bc03b80b880a7196c029808b018e0304072905e80a7014c057806b0fd502be103905f011a022436a8f8d040e1abc33b80370182030c03b84c30fe602cc453856f05e213340aa86eb18f61752045c665006e443c09c405fa21e1fea029c635011602bc01b805f00a602dc82f82070cca196c8878059027d02de02a88b320ae1eba057c0af0f0200fc01b80850aa2337c4b440af81b600da045c59b0cee00dc04580af07ee052405940af806a00dc05788b30c96225a057c149006d022e01b85b700f1019601b8005016d017e02a87ef20ae1e5201ac0350cee41dc01b866500be443c02c87fa80bf19dc83b8035040e417c059820d0f7500d605786d50cca196c044808d010e022c09a8143006a081c151829d021215fc22e805f018e098c07d886a80bf022404687e900ca1fb201ac143026a00dc05787090daa199432d80870116417c12284d3214a00d40918af30fd2017c3f6403585e2021422e81550846045c08a87f1155a00d20a1c135006e02bc2cd83550286417c12281470293152c3c041478d5e023404387f310e615bc1fc83f7097e22ca0a1c6650cb6081c8878075027f200c06387e2827301643f14135815e0bbc9158055006e02bc387868f0cca04d41038a4b048a164c1438591053e346c2d841358cca02bc01b80f905de1c2436a829d221e15fc091813510d221ac03f887110dd04d601b856b00b202a44074123811202344398065114d03e60cf8207053a0a1c03985fa815f02bc07c886481f7172c24a40f9815e03e404680890daa3e3433b8635010e21ac83b8b35105600343cf40b990d6003405c40f98182417c3f480e5840e196c043808b04b90306439865b010e022c57987e8815f1c3c347865b010e022c06080e5015e03e482f87f30ade098207cc08d01121b547c686770cca196c31a8055010e081c06387ed221e41dc59a82a30fc61f946518794815f023404486d501ca3e3433b80ef040e02ba077c03720be0914453800d016502be33b86650c6a03bc8879077015e205c44787fa81df039404680890daa3e3433b8635010e41dc59a80ef114e02cc00687ae81df00dc2db8085015a03d2072c6770cca196c042888520be081c06387eb221e41dc40380ad1059031e043808b03e503063828ec50d5e015403b8075100e16ac44640658972125202ac06500aa00dc34087810aa61f4202ac06d007e015401b80890f961f3c82a87c8817f00dc2d285a31015015603a80bf00aa030401f806d006e23dc3dc87cf0b4a4212060c03700ca1a0405f89690aba1f4205fc06d00ca00dc34087d10b32229401b803f0f9e1e4c56490af0f8d01b601b85530f010156032805500d902ee03b80b9a0ee20aa03bc08d010e15ac849406d8e0e19dc03b82070cca02e4017806d016502e601b8681016f443c40b40b3a0ee20ca03bc273006d015603b821700aa01cc38385990f4212cc82f82070daa1994044808d221e203c84f849480ab14940a785990f420224043808b00aa471c1a980b30246127c6b740b3a38e417c1298e3914ee406a057c089010e1e5c59a880680ef166438386d50c6a02240468087015e00fc4a080b305e620f47248831114a48ac03b40b3a0be1f9432d80870116081c131856f105502be09f870680ef) (q (ReplayFast.packedGroup 6 0x2e142e2800b0066304c0258c650ad600bc45887dd178d002e0198c13009631942b588a900560594576820f17fe042c886857d051a0a3c777835906c20d8c005823100ad00ce00c803300560fdc8a24033809631940198087014100ce0319199005601bc456914508ee00cc1b64063970a0a2c8cc804b18ca00ac576820f13420a7433286871f3621f45e3404ba3f600ac44791fb00562e1413f8bc710a6417c0ef89a080630c1433186651d8a1a1c28a8e308057019400b8063005601940188017009602c2032c031007e020a018c8e3134200ac018806b00ca0044039899913360294260820d010a2e8c03480dc810b171439c910d054603dc2b68665122e1a1c075406b91c624b4015807313420194830876280cb00ac0188bc500222f0c2a78a6a806300ac0188bc1178e020c01589f51592253c857905f0142081c2398ccd00b22c5a018c03118c228a4032806b014244e404285b908d6311a042c03118c2020c82f82070e0e19948878059167901ae857808280cb260c6168c46806300c451681cf13420194618810f0c46312a032c06b006201945c2913d215e028404289a1145a073c04483230d0a3b148c6408980560bec8a188b109c902164d08a2d039e312c2338a3680d700c46328065170a01ac57689a1145a02145a1895d1895021614985db189501ae018913d145a00ac2b68bff00d500c6018808380b20212018c065134200c44f58b81039e2b245ba90af014211cc32a870d0dd2141c5bd4031934200c485780a10caa1c1c38686650dd203e423987690106073c2858507180d020e50389c913862882018c9a10b3e1714292802b048a081c0418a07142a197c237856f199a272401889da810726842e28ac900b201e45968add0de5019603282071f0a199434380831f0a199434386631d8a268438f91df09f633aa041ca2d173e2682032c245145a26840e781711895013e2ac8a44805700ac04d8f33005701940278083005628b45a18c651862282460940878ab62a7a015c08300ca0c840ed8b3f145630bc144877704fe00aa041c065010602161908cd4810701940278c6504fe013c0418a9f0ab60c9c0504083809e2bb45a1913d0ada020a032c065009e00fc89e8b4304fe2bb4272808397fe04b454f406593420914103827f007e020c0328ccd215e02842a8847318bd019601f89db167a2acc0328b268107006401f827f048a13543d091f280cb019485780a080cb17142048a7107f5018e008899a809f013c05080a50aaa2672027c02508f611f402784d52179013e012847b08fa02944c6899900ca26047fb803704122aca01cc0190ba900c617788b104a213c41898031202900ae5e685470ada2b42014ca6f0e5e0c142d28898804f3ee44c14019804e17442c38c390196031404780290032024c01580910b360e8c8d78099054a00e419c832d22ba3c0c099811f1936323c63e8c8b0006027c64640398032024c015808f074646bc2cc8e2104e600e2013c02700c6033a013c0830b2e32ec042802700b20b2a013c59b0b9e16642e8833b00b20704027802722e102162c1858706720cc411481d5057a013a041c597002d018e14180e70b2e16642eb8017014a01642ac823f126226bc8958956807316642cb82190071013e2e785990ba2165c2cd811d00c6013a03cca6d033e020c80d407785322ab2024c4711185009e6ef82728023021c013803f19de332c3b28010804f01e47998089046e021c03b81f10b3202148858a8d014a459408e905f1c72009c2df80010b1648543f08023009102160448097010a07c403c8025010e417c71c90d11bfa01dc01f825f08be0a0c80d91c706aa008c24f8a69065a2de204bc079010e053a044c079007e02a40128329065a16fc8148589200210f429f4079927202d42d98f1108be021c0fd8f57007e079c2cc905f040e274c71c872302660b0c17d82852396149480d830d014e16542888355236e097c20a8aa700f2022404b8047129e2d242184097a3d2116443c40898112342404b40b5810e02ce7ab831b002102be01291c4815b0c5c01181f881530044043c5250a8209bc0208a6d007e02a405680870b663c4424081410b320a545664087810e09fc2a08317004608aa056c0a9015a00fc26a8fea81533fac29f843d1e2209fc8e140878b32413c05484cb010d02b64478bf30a8102a6927808a814f493c532409d84ce2e32042c03f03e2135203cc45f00f2188404289bc8137016400b40978c4a047443c408d840e264c0468b1d161e3e143318ec5007e2d1c3238b4e811b081c4c9808d16ba3e143318ec5007e2f245b48bd4811b264c103910f0cc619947628f7b0d0e023475f82fd04820c8c01f88530b5628e2046c207221e198c762803f012e451c5cb408b8a4a0a6c128900314f21cca044c94f17aa2ef45e4874313ed021601f80d9137d01e601f898301b22a2203bd01101c640fc2a2401584320912005c00b002901d61b0820d0ad604142be857f0a76423c069407392a6073c4cc406d88f20092035cc61106a2f1a032cba311c5017e6de812f091d015e08980f101360732022cc6b154208945a2403790b60a8a00bc037002e256c13f801712b6011414190af029e2a12022c045134e028400b895b136a09fc4bd84bf123a270c4ca40559f0a03da022c03f006f26b44d8854f01d9) (ReplayFast.packedGroup 6 0x8c162804b125226144c5856b0b8a04b413f8912809700340088031004a117c06186690cd6199437786c700ea012c02b87c506c2268c4d79161132101d6006808904be029401182c5004a117c003880d024201d41b0842c81870034008808904be029401182c504fe2034090854f1236452c499403192ea00c40068023058a249c052914b04fe2442018c97d0cca45844b9402d811200c2011c00d1e6600b404480230c4a1fdc01fc0132485008e052800d007e030c20b802d004a117c044802304be10cc35f86c91d8a19b4098822d046e00043f090b9126e3e9c4974023801a01ac01140c3801a3ccc04489871252004e11b8012807f00fc060c08912fd00fe0168101001a02940168089023a004413f821901fa373a011c02d0112008c08e803e80f70304053807a8183350469d848d19e900b6006827f1e66030400882f50112009424081dd09a2086411b80a5005a0e22060c00d00220bd4012845f011201ac799825f04fe030440680c3018a03cc4d983db13490316006808904be0044012845f135e0f6c4d140c38112097c48a897f132e264c4c885c5041e0d844f740c192fa0034044825f002217144b88979101a25cc4bb8927082e48ec38a4029824e00a205fc00d01ba00443d840499c72012410f40b7872a02da044c00d004a11ec05640638176018c05f808900f701ec67c40bf9d62123471d4063812e023403140bb8176025c0468d388177351c0448eb4815b02b400640b7812a349404a80b6817301647aa40b5816a46e44d440b589be02d205bc0971d3d02d626d898e815f02bc00640918022003203bc09100ed019e448806709ae137c09d80728143052c7534079802a01e204fc057014500be0e7802e8133001c73740958126029c69340838106348c04f8e9a8107028404c8d2480f7350c2468d4680ef0254041406d85e240cc2698059002a020c03b8a2500f6215a019c033139500fe01f8de3072a37940538de6807f02346f34023803201b4011801900da1fdc01f80dd0f61008e035802280db01b40064085810a396c0498d02810b029c04b8d008037006c5cc8071010902ce46780930fad01e60298078815b029409480dd002226aa055c01500a6111a054c06d00bd02861ce80a0814f0e9c050409f8752028204dc3ad014102661da80a0812f0f040504093875e0282047c3ab014102361d980a081170e84050408987760282043c39f014102162458f3e800b12b40024083895e001203dc3e3000901660aa800480af1334002405389960012027c5af1e3d00261ce8008808b097c412400981ae0022019c52f0ea900be087862280570864003802999b208f46e64017809204aa006c00d002d008e0068ba08043054c0024015883a0012006c00d14ea46fc00a400d80421cbc0148021001a037c627802300562e3c1458309119219cc5e7402b8aa6037a011c02100b2008a014c02101be313c2a98af4804300540a7805900a60052006c00d002a223c413400d801a19cc00a802100b200347ab802916a22d6c11b85b701be0b241c4402980b200347ab831b046e0054178804f01be313c2db82e305ce0864164859102aa00042b480d109da011458c80e905a5003602c8ced002a0bc462785b704a208dc02d827f05022e34164800d0b220004002807b01a201144088eff029a00cc1e682e708be0bec7cc8c56802b33b406f85530052493c85780150116091402c827f011900a600a827f00b200a4011c0df189e154c5a54015802a09140158059249e47cc0fc85251c7216dc01785b50a7e008c39880ad0092127402b402b80b2020c2db82c90a4a00bc122853f215e38e407f802b07c1020e9278283238e0c44011407f88ba001203cc4a9000901ce663800480a7417c92780ad00a647ea005c00b0a7901be1ad80a080d711f40124067828a1772032c01106f5018e679848d1a65017612d80a0803300644dd405b8032219a02bc0192429013e00c8886809b00641a4404b80323bca024c01903f9010600c85948067192c78a807e80632904570402f889616dc01780a1007e012482f803300ba0df4391924f04fe022c0184033a036112a017c44b005e417c00c85252036471c02080231f5a0f842659215016500be22585b704fe0b2480d8079072a00c422580a108be33c40174031a0be081c050803f031200c42a8855514e62ac408185ed14c500c682f8207014226c402c855d199a2962017cbbb07560f0c692402b8022471c0158023050a01648d0402ba38e00ac8fe802280570064199803f0099002e1b88379100100160028137014900164cd80111342002c002802b04ae47ec66a402b80320014005802f006600ac025886700622f0c59f8c5d060a015a018c031009600bc019802b111e214c10282c9161229741198b83000100c60258031009d015e3948c48809f002c0178a6b0aa62f12025c00523f62baa018c0330062002c2a98a550062002c2a9800500562a6c145885300ce090433c82d4806300140198c6301562d02002c019001600cc015800510ce013c018800b005e083c2a58689178900c600c800b005e00cc015800509a20fdc5848b57222a444422f803080670164005402f805e417c13f91f8805f002c13f86728017012c632805b00662684609804b18ca15ac0058c6d1685002e609804b18ca15ac01989a10582))) (q (q (ReplayFast.packedGroup 6 0x18c27983d71fca00f4220800f0276002c4e0801500aa02d42498662802b00c4003400f8882065400589c08003018c011806500a6005403b8029001e01e47f2803d014a03dc2e4802d00be008481b804905a6010c000804100a217c4180805880bf003c03c8fe50052018c07b85c9005a029404284f3012a0494048805981ba017a007c01500a613cc00784f3005202bc0318053002a01a4042806b012a01bc01e8441199622e407b812500b23814059406b815e00a42798053002a01a401e84411996018c03588b9033202f2035c4f300a6005400740699fca003a031c4f300c240dc036405d80c2134c039817902fa05ec04d4051810a014427e803b1d55014675480931a5d013e26780450a35012e05280910a9e017a000c2af0001010e1568000807f0194011402780c2009c043403d87a2017201dc0a70126351a004c07b0012024c75c400b80ca406c82f924f0015008e01180008027004c08e80a5041200ec12f809100c2095c10c8c931b7e02242b6910c8077000405280130132024401d803d11cd00ee10482a30cd2065c68e803d12ed00de0358000802718943fb80910a9e1ec2006c7b7102a0204739879901920c62000c03b0001002604b807a800b018c00240018002012c0528013009d00060528001006e0144004800d0026261a006c03700a224a2004c00d0012264a006c00d0086228401f4043926e171401b841708be02444988b9d124d0036034800d014a24bc00989a4801b0034052803f926e004c4d9400d89ba264c0528009802624aa000c0a500d200fc0488001043240dc0064001800208dc1c44001807e274c01b80090c9a20540b280a500fa0cd400083c918fe08ec73580431b1500fe01b803f00a202b201fc09100d2018408e8083007e371404e854f011100fe041803f0c49020e08e80610fee01fc6e24069806e01a419a8083006e01a405b4083801200dc03483970105028626c84df135100e60c0803880d70264035400380063d5a04ec00318b5026e001819c8133000c097409580062a3a044c00316f90036814800c810f26dc006407f8006080a03acdbd001901be00191e880db000c789406ba2260032034c47d001901962d9800c80c3000c0f2405f8006255a02cc00311b1015e0018954809f000c4ac404b8006248a022c479001900f6006911301b900ce788800c803b003422f876a8023000c4a84009801a000c0258e6f007a00cc00880251dc242c4052847d003a0834022805916fa0024473404b801a000c00885bf216208642c6801d05de027201ec03d001a004410c8098807b012c83d803c809700342c685be807b0034858801d800600745f6403380663a941cb8e9f0136021c69391ff1d3900ce006801100963a7401e803280970034032803d801a00f423c804b008a01fa025c3971d3e47fc04a4045816a028201ec3971d3e1e6404a403ba1620032016c00d0022009401640379dc20032016c02d006e014c00a8444806f003423d8036805b003401680ab08f6024401bc0a501ba26ba018c00305ee0672016c00d00a6428400680a9021200b44d48131123e3c3c4be84bf039900b6001806c8057000c02f800c805347fc3cc807e804f06f43284025801a01a4006847b1dc2008e00182c680330064549800d00320044620854f1889006600680190022261200cc0190046000c4a78019004a055c50d40258ad629f2011c003129e0c1468686630cde013c4c34019801a006452980111662153c5994019814a003400c89832336003400880b113090066001894f039e0c943438003129e073c27981e50046199404880192491008e08e85c508b2324200cc985000625fc4a7820d12160a8c14e86d317260a1c2ed898a8013000c08e87ad0315000e00680250112117c052802900d6000c00482890022008c00c8621053a260c025866522c230a42a78992803300340018089005201ac00c802508be0112004c00900470034001801104fe00c2004c00d00460b1400c80892486000c014806b04be009422f8f9d1251000e006801900460b14044801104fe000c01680090546443c9214009804e002400182230095009e006827f0022000c02585c5011200a4035825f014a008c1628c2916562b6c29b812c80070034004827f0022008c01582c51076274c1968339005200941e4864d0112006408e80a5006e015c07e80031ba237646e68dd51b7e069c13d8549067e0fa2004c00d04fe0044011802b058a20ec4e98029004a0f24326806b0112006408e802709fe000c6ec8dcd1baa15240044037801a09fc0088089005201ac12f8019014a008c162803b0b8a00dc92186d3025a092201bc00d04fe004401182c5006e3fdc01e404b8112262a015c04b0055015e00c8100807700640448459007600da025c00d00460b1411b402b801a0224014806b04be006408e80a50096260c008827f00561b4c22c80610181012e0068023011200a4035825f0032047405282c5002209fc01586d30492490c08c902e805309fc0068011014a00a4025802d00de046a025c0290432022400c811d014a02fc0468dd88053003410c8089004a00c4025881510a2003401180890032047405282c5017e08d4014404b8112006408e80a5017e374a018c00d0032008c162802508be00f40168c37116d006600c800d002200c4044825f014a) (ReplayFast.packedGroup 4 0xe04880230096011c18082fb01e6001c48c80f705e20a4c05c82e3034225da000c02b004a00040068025072e001400180091cb6023c0458e5d102a395a004c003011a029c8ff8e5480030094002800105e2134c6854005804a0e5c0018085000201c40488025013a00d40444003800602bc0228060800701c4000c0250002000c02789411352013c4c7806700ad000e001802300ca01d401986ad00b9000e0118065000639cc004807502960e5c00240098006009c00084d7010e25044d480a10015000e02780b5009e052c00480028017134c0088a9506021c0c0518ae68013008c0278065006602d48ff814b1c2a001601d8eb9012e3502001c0031d6a02ec04587d51d71000e04680bb014e1f54757400189e6018c000814b000600140058009001b01fc04880dd0111002e27980b48013397c0468e58800b02bc21e91ff00c600040018005065613cc0a584b5010a025403784d9001204ec86a400589e6052c22f83d71fca00148ff8085012a01bc26c803b020d00167f2803d1dbe007c0884003815e003426984f30002052c0058003088200e400240038006134c1a78392800702440578023001a00f421d844100c6134c27980010296019400b80a505a6010c0268bb109a600f4018800300360dfa005c023015e00342698001096a)) (q (ReplayFast.packedGroup 2 0xcc22f8001130a027c26d899112ee04341b48226800b001404880f3135d001600081650032043c262800301e6001433286c121720a8c14f8f2b040e15fc219801d000202440b28019161a2ce40178a83168900162d387270bb20c04001802305f622c407b400381e6024448c8001002603cc0018091135d) (ReplayFast.packedGroup 1 0x1015a00dc4d280011366000400185c5132645846708978800702444d580018096024401f8005000603cc47389af0b4e016c000825f1346))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25597 : (runProg 6 (evenMask 217) (s25597,get4 s25597 0) p25597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h52 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have good : Claims4 f s25597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z5000,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R (R Z5712 u102 102) u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3373,(R Z7178 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4560,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5141 u84 84) u102 102),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5998,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3611,(R (R Z7592 u28 28) u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,Z5419,Z1557,Z1557⟩,⟨Z2469,Z6786,Z2469,Z2469⟩,Z3840⟩,⟨⟨Z684,(R (R Z4860 u12 12) u76 76),Z684,Z684⟩,⟨Z1762,Z5559,Z1762,Z1762⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6936 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R (R Z4031 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4368 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5021 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,Z7298,Z3425,Z3425⟩⟩,⟨⟨Z269,(R (R Z4620 u107 107) u127 127),Z269,Z269⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5172 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2332,Z6246,Z2332,Z2332⟩,⟨Z3645,(R Z7750 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4799 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5453 u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R Z6839 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3879⟩,⟨⟨Z705,(R (R (R Z4882 u12 12) u76 76) u127 127),Z705,Z705⟩,⟨(R u52 Z1821 52),Z5590,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z3020 57),(R Z6993 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5063 u84 84),Z1023,Z1023⟩,⟨Z2177,(R Z5778 u127 127),Z2177,Z2177⟩,⟨Z3471,Z7398,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z316 7),Z4687,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1392,Z5239,Z1392,Z1392⟩,⟨(R u62 Z2364 62),(R (R Z6550 u28 28) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3708⟩,⟨⟨Z618,(R (R Z4819 u12 12) u76 76),Z618,Z618⟩,⟨(R u1 Z1666 1),(R Z5483 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6866,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z4915 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1837 52),Z5625,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z3120 u128 128),Z7069,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4507,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5110 u84 84) u115 115),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2243,Z5821,Z2243,Z2243⟩,⟨Z3533,(R Z7491 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,Z5271,Z1487,Z1487⟩,⟨Z2415,(R Z6743 u104 104),Z2415,Z2415⟩,Z3754⟩,⟨⟨Z650,(R (R Z4839 u12 12) u76 76),Z650,Z650⟩,⟨Z1729,(R Z5520 u127 127),Z1729,Z1729⟩,⟨(R u119 (R u117 Z2757 117) 119),(R Z6896 u104 104),(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z4965 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1897 u53 53),Z5665,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3318,Z7103,Z3318,Z3318⟩,(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4332,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z875 26),(R Z5005 u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2041,(R (R Z5719 u102 102) u107 107),Z2041,Z2041⟩,⟨Z3382,Z7195,Z3382,Z3382⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4583,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5148 u84 84) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2294 u76 76),(R Z6062 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3616,(R Z7613 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z440,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z440,Z440⟩,⟨Z1566,Z5423,Z1566,Z1566⟩,⟨(R Z2479 u64 64),Z6797,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3860⟩,⟨⟨Z690,(R (R Z4866 u12 12) u76 76),Z690,Z690⟩,⟨Z1767,(R Z5567 u115 115),Z1767,Z1767⟩,⟨(R u121 Z2955 121),Z6943,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,Z5029,Z938,Z938⟩,⟨Z2136,(R Z5755 u107 107),Z2136,Z2136⟩,⟨Z3441,Z7314,Z3441,Z3441⟩⟩,⟨⟨Z294,Z4641,Z294,Z294⟩,⟨(R Z1363 u28 28),(R Z5181 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),(R Z6310 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3665,(R Z7777 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4803 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u88 Z1634 88),(R Z5457 u102 102),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u121 Z2542 121),(R Z6844 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3883⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,(R Z5598 u102 102),Z1825,Z1825⟩,⟨(R u57 Z3030 57),(R Z7017 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4435 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),(R Z5067 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2186,(R Z5790 u107 107),Z2186,Z2186⟩,⟨Z3500,Z7416,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z320 71),(R Z4704 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5253 u115 115),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R Z6610 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3715⟩,⟨⟨Z625,(R (R (R Z4825 u12 12) u76 76) u127 127),Z625,Z625⟩,⟨(R u65 Z1694 65),(R Z5493 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2623 52),Z6878,(R u52 Z2623 52),(R u52 Z2623 52)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z4929,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1853,(R Z5633 u115 115),Z1853,Z1853⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7075,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4519 u102 102) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1105 88),(R (R Z5116 u84 84) u102 102),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2248,(R Z5837 u127 127),Z2248,Z2248⟩,⟨Z3568,(R Z7523 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R (R Z4746 u12 12) u76 76) u115 115),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R Z1498 u125 125),(R Z5279 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z6759 u104 104),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,Z3762⟩,⟨⟨Z654,(R (R Z4843 u12 12) u76 76),Z654,Z654⟩,⟨Z1736,(R Z5531 u127 127),Z1736,Z1736⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6905,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z810 u76 76),(R Z4970 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1927,(R (R Z5679 u107 107) u127 127),Z1927,Z1927⟩,⟨Z3325,(R Z7133 u28 28),Z3325,Z3325⟩,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4340,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z884 26),(R (R Z5011 u102 102) u127 127),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z2055 u56 56),(R (R Z5727 u102 102) u115 115),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3388,(R Z7253 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4592 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5155 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z6111,Z2318,Z2318⟩,⟨Z3620,(R Z7668 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4773 u12 12) u76 76) u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1582,(R Z5432 u102 102),Z1582,Z1582⟩,⟨Z2493,Z6806,Z2493,Z2493⟩,Z3866⟩,⟨⟨Z695,(R (R (R Z4870 u12 12) u76 76) u107 107),Z695,Z695⟩,⟨Z1790,Z5575,Z1790,Z1790⟩,⟨(R u121 Z2962 121),Z6959,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4391,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5040,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2157 u58 58),Z5766,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3449,(R Z7333 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z298 u102 102),(R Z4648 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1374,(R (R Z5192 u84 84) u127 127),Z1374,Z1374⟩,⟨(R Z2347 u125 125),(R Z6410 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3675,(R Z7803 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4807 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u88 Z1640 88),Z5467,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u52 Z2564 52),Z6856,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3914⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4896 u12 12) u76 76) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,(R Z5606 u102 102),Z1829,Z1829⟩,⟨(R u57 Z3034 57),Z7054,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4448,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1058 117),(R (R Z5091 u84 84) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2196,(R (R Z5797 u107 107) u115 115),Z2196,Z2196⟩,⟨Z3517,(R Z7449 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z334,(R (R (R Z4733 u12 12) u76 76) u84 84),Z334,Z334⟩,⟨Z1447,(R Z5260 u102 102),Z1447,Z1447⟩,⟨(R u126 Z2390 126),(R Z6721 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3725⟩,⟨⟨Z631,(R (R (R Z4829 u12 12) u76 76) u107 107),Z631,Z631⟩,⟨(R u65 Z1703 65),Z5509,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2674 52),Z6887,(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z4936 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5642 u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z3206 126),Z7086,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4528 u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1114 88),(R (R Z5122 u84 84) u115 115),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2256,(R (R Z5846 u115 115) u127 127),Z2256,Z2256⟩,⟨Z3574,Z7543,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u126 Z1536 126),Z5296,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6766,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3782⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4849 u12 12) u76 76) u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1746,(R (R Z5541 u102 102) u127 127),Z1746,Z1746⟩,⟨(R u57 Z2938 57),(R Z6922 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4021 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z4978 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1936,(R Z5693 u115 115),Z1936,Z1936⟩,⟨Z3341,Z7148,Z3341,Z3341⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4348,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5015,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z5736 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,Z7293,Z3415,Z3415⟩⟩,⟨⟨Z263,(R Z4600 u107 107),Z263,Z263⟩,⟨(R u121 Z1279 121),(R (R Z5163 u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,(R Z6131 u28 28),Z2323,Z2323⟩,⟨Z3637,(R Z7738 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4778 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5436,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6813 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3875⟩,⟨⟨Z701,(R (R Z4876 u12 12) u76 76),Z701,Z701⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R Z5586 u127 127),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6975,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4415,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5050 u115 115) u127 127),Z973,Z973⟩,⟨(R Z2162 u58 58),Z5772,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3456,Z7367,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z308 7),Z4666,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1388,(R Z5234 u127 127),Z1388,Z1388⟩,⟨(R u62 Z2356 62),(R Z6474 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3691,(R Z7824 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4813 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u88 Z1649 88),(R Z5475 u107 107),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u52 Z2576 52),Z6860,(R u52 Z2576 52),(R u52 Z2576 52)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R (R Z4910 u84 84) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1833,(R Z5616 u127 127),Z1833,Z1833⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7059,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,(R (R Z5097 u84 84) u115 115),Z1086,Z1086⟩,⟨Z2209,(R (R (R Z5810 u107 107) u115 115) u127 127),Z2209,Z2209⟩,⟨Z3527,Z7465,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4738 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1471 u30 30),(R (R Z5267 u102 102) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2402,Z6734,Z2402,Z2402⟩,Z3738⟩,⟨⟨Z641,(R (R (R Z4833 u12 12) u76 76) u115 115),Z641,Z641⟩,⟨Z1718,Z5514,Z1718,Z1718⟩,⟨(R u52 Z2681 52),Z6892,(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R (R (R Z4006 u12 12) u76 76) u102 102)⟩,⟨⟨Z794,(R Z4957 u107 107),Z794,Z794⟩,⟨Z1873,(R Z5653 u102 102),Z1873,Z1873⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7090 u104 104),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4548 u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5136 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,(R (R Z5868 u115 115) u127 127),Z2280,Z2280⟩,⟨Z3593,(R Z7588 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1547 u90 90),(R Z5302 u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2459,(R Z6774 u104 104),Z2459,Z2459⟩,Z3830⟩,⟨⟨Z679,(R (R (R (R Z4854 u12 12) u76 76) u102 102) u115 115),Z679,Z679⟩,⟨Z1758,(R Z5550 u127 127),Z1758,Z1758⟩,⟨(R u57 Z2944 57),Z6928,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z4990 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1949,(R (R Z5701 u115 115) u127 127),Z1949,Z1949⟩,⟨Z3355,(R Z7158 u104 104),Z3355,Z3355⟩,(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4327 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z5001 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z5715 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3375,Z7179,Z3375,Z3375⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4564,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5142 u84 84) u102 102),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6002,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3613,(R Z7593 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1558,(R Z5420 u102 102),Z1558,Z1558⟩,⟨Z2472,(R Z6788 u104 104),Z2472,Z2472⟩,Z3854⟩,⟨⟨Z685,(R (R Z4861 u12 12) u76 76),Z685,Z685⟩,⟨(R Z1763 u102 102),(R Z5561 u115 115),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2949 121),Z6937,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4032 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4371,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z5022 u107 107),Z924,Z924⟩,⟨(R u121 Z2126 121),(R (R (R Z5746 u102 102) u115 115) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z7300,Z3427,Z3427⟩⟩,⟨⟨Z270,Z4623,Z270,Z270⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5176 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2334,(R Z6254 u28 28),Z2334,Z2334⟩,⟨Z3647,(R Z7751 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4800 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5454 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6840 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3880⟩,⟨⟨(R u7 Z707 7),(R (R Z4883 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,Z5592,Z1822,Z1822⟩,⟨(R u57 Z3021 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4427 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5064 u84 84) u107 107),Z1025,Z1025⟩,⟨Z2180,(R Z5781 u115 115),Z2180,Z2180⟩,⟨Z3472,Z7404,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z317 7),Z4688,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1393,Z5240,Z1393,Z1393⟩,⟨(R u62 Z2365 62),(R Z6554 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3710⟩,⟨⟨Z620,(R (R Z4820 u12 12) u76 76),Z620,Z620⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),(R Z6869 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z4916 u84 84) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 Z1838 52),Z5626,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7070,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4510 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5113 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2244,(R Z5823 u115 115),Z2244,Z2244⟩,⟨Z3563,(R Z7496 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4743 u12 12) u76 76),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R Z1495 u125 125),Z5275,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2423,Z6744,Z2423,Z2423⟩,Z3756⟩,⟨⟨Z651,(R (R (R Z4840 u12 12) u76 76) u107 107),Z651,Z651⟩,⟨Z1731,(R Z5523 u107 107),Z1731,Z1731⟩,⟨(R u119 (R u117 Z2758 117) 119),Z6897,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z4966,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u117 Z1914 117),Z5670,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3319,(R Z7129 u28 28),Z3319,Z3319⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4335 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z877,(R Z5006 u102 102),Z877,Z877⟩,⟨Z2052,(R (R Z5723 u102 102) u107 107),Z2052,Z2052⟩,⟨Z3384,(R Z7217 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4584,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5150 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨Z3617,Z7615,Z3617,Z3617⟩⟩,⟨⟨Z447,(R (R Z4769 u12 12) u76 76),Z447,Z447⟩,⟨Z1571,Z5424,Z1571,Z1571⟩,⟨(R Z2480 u64 64),Z6799,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3861⟩,⟨⟨Z691,(R (R (R Z4867 u12 12) u76 76) u127 127),Z691,Z691⟩,⟨Z1773,Z5570,Z1773,Z1773⟩,⟨(R u121 Z2956 121),(R Z6949 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4379 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z5030,Z940,Z940⟩,⟨Z2140,(R (R Z5756 u107 107) u115 115),Z2140,Z2140⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z295 u102 102),Z4643,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1364 u28 28),(R (R Z5182 u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),Z6322,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3666,Z7779,Z3666,Z3666⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1635,(R Z5464 u107 107),Z1635,Z1635⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6845 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3885⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4889 u12 12) u76 76) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1826 52),(R Z5600 u102 102),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u57 Z3031 57),Z7024,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4439,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1049 u53 53),(R (R Z5068 u84 84) u115 115),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2187,(R Z5794 u107 107),Z2187,Z2187⟩,⟨Z3501,Z7427,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4708 u115 115) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5256,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z6713,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3716⟩,⟨⟨Z626,(R (R Z4826 u12 12) u76 76),Z626,Z626⟩,⟨(R u65 Z1695 65),(R Z5494 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2668 52),Z6884,(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨Z754,Z4931,Z754,Z754⟩,⟨Z1859,Z5636,Z1859,Z1859⟩,⟨(R u62 Z3191 62),Z7078,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4523 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R Z5119 u84 84),Z1107,Z1107⟩,⟨Z2250,(R Z5838 u115 115),Z2250,Z2250⟩,⟨Z3569,(R Z7524 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z387,(R (R Z4749 u12 12) u76 76),Z387,Z387⟩,⟨(R Z1499 u125 125),Z5286,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6761,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3763⟩,⟨⟨Z657,(R (R (R Z4844 u12 12) u76 76) u115 115),Z657,Z657⟩,⟨Z1738,(R Z5532 u102 102),Z1738,Z1738⟩,⟨(R u62 Z2789 62),Z6918,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨Z811,Z4971,Z811,Z811⟩,⟨Z1928,(R Z5686 u127 127),Z1928,Z1928⟩,⟨Z3326,(R Z7134 u28 28),Z3326,Z3326⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4343,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5012 u107 107),Z897,Z897⟩,⟨(R Z2056 u56 56),(R Z5730 u102 102),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3390,(R Z7254 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5156 u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2319,Z6115,Z2319,Z2319⟩,⟨Z3632,(R Z7734 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4774 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1591,Z5433,Z1591,Z1591⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6808 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3868⟩,⟨⟨Z696,(R (R (R (R Z4871 u12 12) u76 76) u107 107) u115 115),Z696,Z696⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5576 u127 127),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u121 Z2963 121),(R Z6961 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4399,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R Z5041 u127 127),(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R Z2159 u58 58),(R Z5767 u127 127),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3451,(R Z7356 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z302 7),Z4651,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1375,Z5214,Z1375,Z1375⟩,⟨Z2348,(R Z6411 u28 28),Z2348,Z2348⟩,⟨Z3677,(R Z7808 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4808 u12 12) u76 76) u115 115),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u88 Z1643 88),(R Z5468 u115 115),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2566,Z6857,Z2566,Z2566⟩,Z3966⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4897 u12 12) u76 76) u115 115) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1830 52),(R Z5608 u107 107),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z3048 121),Z7055,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4450 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),(R Z5092 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,(R Z5800 u107 107),Z2198,Z2198⟩,⟨Z3519,Z7454,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4734 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,(R Z5261 u102 102),Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z6724,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3733⟩,⟨⟨Z632,(R (R Z4830 u12 12) u76 76),Z632,Z632⟩,⟨(R u65 Z1704 65),(R Z5510 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2675 52),Z6888,(R u52 Z2675 52),(R u52 Z2675 52)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),Z4952,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5645 u115 115),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 Z3209 126),Z7087,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4531 u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1116 88),(R Z5125 u84 84),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2259,(R Z5852 u127 127),Z2259,Z2259⟩,⟨Z3575,(R Z7547 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),(R Z5297 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z6771,Z2454,Z2454⟩,Z3783⟩,⟨⟨(R Z676 u30 30),(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1752,(R Z5542 u107 107),Z1752,Z1752⟩,⟨(R u57 Z2940 57),Z6923,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u1 Z825 1),Z4979,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1937,Z5696,Z1937,Z1937⟩,⟨Z3351,Z7149,Z3351,Z3351⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4363,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z5016 u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2095 57),(R (R Z5737 u102 102) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3417,Z7294,Z3417,Z3417⟩⟩,⟨⟨Z266,(R Z4614 u107 107),Z266,Z266⟩,⟨(R u121 Z1280 121),(R Z5166 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,Z6134,Z2325,Z2325⟩,⟨Z3641,(R Z7741 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4779 u12 12) u76 76) u115 115),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5437,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6815,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3876⟩,⟨⟨Z702,(R (R Z4877 u12 12) u76 76),Z702,Z702⟩,⟨Z1818,(R Z5587 u102 102),Z1818,Z1818⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6976,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4067⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4416,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z974 52),(R Z5056 u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2164,(R Z5773 u127 127),Z2164,Z2164⟩,⟨Z3458,(R Z7372 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z309 7),Z4667,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1389,Z5235,Z1389,Z1389⟩,⟨(R u62 Z2358 62),(R Z6534 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3692,Z7827,Z3692,Z3692⟩⟩,⟨⟨Z599,(R (R Z4814 u12 12) u76 76),Z599,Z599⟩,⟨(R Z1655 u128 128),(R (R Z5476 u107 107) u115 115),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2585 u58 58),Z6863,(R Z2585 u58 58),(R Z2585 u58 58)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z4911 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u52 Z1834 52),(R Z5618 u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z3107,Z7061,Z3107,Z3107⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4466 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R (R Z5106 u84 84) u107 107),Z1095,Z1095⟩,⟨Z2210,(R (R Z5816 u107 107) u127 127),Z2210,Z2210⟩,⟨Z3528,(R Z7469 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4739 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u30 30),(R Z5268 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2404,Z6735,Z2404,Z2404⟩,Z3739⟩,⟨⟨Z644,(R (R Z4836 u12 12) u76 76),Z644,Z644⟩,⟨Z1723,Z5515,Z1723,Z1723⟩,⟨(R u52 Z2682 52),Z6893,(R u52 Z2682 52),(R u52 Z2682 52)⟩,(R (R (R Z4007 u12 12) u76 76) u102 102)⟩,⟨⟨Z799,Z4958,Z799,Z799⟩,⟨Z1876,(R Z5656 u102 102),Z1876,Z1876⟩,⟨(R Z3234 u64 64),Z7092,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4551 u102 102) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5137 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2282,Z5891,Z2282,Z2282⟩,⟨Z3594,(R Z7589 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5305 u115 115),Z1553,Z1553⟩,⟨Z2461,Z6779,Z2461,Z2461⟩,Z3833⟩,⟨⟨Z680,(R (R (R Z4857 u12 12) u76 76) u102 102),Z680,Z680⟩,⟨(R Z1759 u102 102),(R Z5551 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2945 57),Z6932,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z4991 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1950,(R Z5709 u102 102),Z1950,Z1950⟩,⟨Z3357,(R Z7163 u104 104),Z3357,Z3357⟩,Z4315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4328 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5002 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R (R Z5716 u102 102) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3376,Z7185,Z3376,Z3376⟩⟩,⟨⟨Z194,Z4567,Z194,Z194⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R (R (R Z5143 u84 84) u102 102) u115 115),(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6030,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3614,(R Z7594 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4763 u12 12) u76 76) u84 84) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,Z5421,Z1560,Z1560⟩,⟨(R Z2475 u64 64),Z6794,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3858⟩,⟨⟨Z687,(R (R Z4862 u12 12) u76 76),Z687,Z687⟩,⟨(R Z1764 u102 102),Z5564,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2952 121),Z6939,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R Z5023 u107 107),Z926,Z926⟩,⟨(R u121 Z2128 121),(R (R Z5752 u102 102) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7303,Z3428,Z3428⟩⟩,⟨⟨Z287,Z4624,Z287,Z287⟩,⟨Z1341,(R (R Z5177 u84 84) u127 127),Z1341,Z1341⟩,⟨Z2336,(R Z6255 u28 28),Z2336,Z2336⟩,⟨Z3661,(R (R Z7759 u28 28) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z493,(R (R Z4801 u12 12) u76 76),Z493,Z493⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5455 u102 102) u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6841 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3881⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,Z5596,Z1823,Z1823⟩,⟨(R u57 Z3022 57),Z7001,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4431,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1028,(R Z5065 u84 84),Z1028,Z1028⟩,⟨Z2183,(R (R Z5782 u115 115) u127 127),Z2183,Z2183⟩,⟨Z3475,Z7408,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z318 71),(R Z4691 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1427,Z5245,Z1427,Z1427⟩,⟨(R u62 Z2367 62),(R Z6558 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3712⟩,⟨⟨Z621,(R (R (R Z4821 u12 12) u76 76) u115 115),Z621,Z621⟩,⟨(R u65 Z1689 65),Z5488,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6874 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z4919 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1846,(R Z5627 u115 115),Z1846,Z1846⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4146 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4515 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5114 u84 84) u127 127),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2245,Z5826,Z2245,Z2245⟩,⟨Z3564,Z7498,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4744 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1496 u125 125),(R Z5276 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2426,(R Z6754 u28 28),Z2426,Z2426⟩,Z3757⟩,⟨⟨Z652,(R (R Z4841 u12 12) u76 76),Z652,Z652⟩,⟨Z1734,Z5525,Z1734,Z1734⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6898,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z807 u76 76),(R Z4968 u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5673 u107 107),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3321,(R Z7130 u28 28),Z3321,Z3321⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4336 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z879 26),(R (R Z5007 u102 102) u115 115),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z2053 u56 56),(R Z5725 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3385,Z7224,Z3385,Z3385⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4587 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5151 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2310,Z6106,Z2310,Z2310⟩,⟨Z3618,Z7627,Z3618,Z3618⟩⟩,⟨⟨Z458,(R (R Z4771 u12 12) u76 76),Z458,Z458⟩,⟨Z1574,Z5425,Z1574,Z1574⟩,⟨Z2481,(R Z6801 u104 104),Z2481,Z2481⟩,Z3863⟩,⟨⟨Z692,(R (R (R Z4868 u12 12) u76 76) u107 107),Z692,Z692⟩,⟨Z1787,(R Z5571 u127 127),Z1787,Z1787⟩,⟨(R u121 Z2957 121),Z6953,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4383,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,Z5034,Z942,Z942⟩,⟨Z2145,Z5761,Z2145,Z2145⟩,⟨Z3445,Z7323,Z3445,Z3445⟩⟩,⟨⟨(R Z296 u102 102),Z4644,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1369,(R (R Z5185 u84 84) u115 115),Z1369,Z1369⟩,⟨(R Z2345 u125 125),Z6354,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3670,(R Z7798 u104 104),Z3670,Z3670⟩⟩,⟨⟨Z519,(R (R Z4805 u12 12) u76 76),Z519,Z519⟩,⟨(R u88 Z1637 88),Z5465,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6849,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3886⟩,⟨⟨(R u7 Z719 7),(R (R Z4892 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,(R Z5601 u102 102),Z1827,Z1827⟩,⟨(R u57 Z3032 57),Z7037,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4443,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R Z5071 u84 84),Z1054,Z1054⟩,⟨Z2188,(R (R Z5795 u107 107) u127 127),Z2188,Z2188⟩,⟨Z3503,(R Z7444 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z327 71),(R Z4731 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5257 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2384 126),Z6715,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3719⟩,⟨⟨Z628,(R (R (R Z4827 u12 12) u76 76) u102 102),Z628,Z628⟩,⟨(R u65 Z1698 65),(R Z5498 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2669 52),Z6885,(R u52 Z2669 52),(R u52 Z2669 52)⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨Z758,(R Z4932 u115 115),Z758,Z758⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5637 u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7082,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4524 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5120 u84 84),Z1108,Z1108⟩,⟨Z2253,Z5841,Z2253,Z2253⟩,⟨Z3570,(R Z7525 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),Z5290,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6764,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3778⟩,⟨⟨Z663,(R (R Z4847 u12 12) u76 76),Z663,Z663⟩,⟨Z1740,(R Z5535 u102 102),Z1740,Z1740⟩,⟨(R u62 Z2790 62),Z6919,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z4972,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z5687,Z1931,Z1931⟩,⟨Z3333,Z7146,Z3333,Z3333⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4344,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z5013,Z909,Z909⟩,⟨Z2083,(R Z5732 u102 102),Z2083,Z2083⟩,⟨Z3412,Z7262,Z3412,Z3412⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4595 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5158 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z6122,Z2320,Z2320⟩,⟨Z3633,(R (R Z7736 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z473,(R (R (R Z4775 u12 12) u76 76) u107 107),Z473,Z473⟩,⟨(R Z1600 u87 87),(R Z5434 u107 107),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2503 u128 128),Z6809,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3873⟩,⟨⟨Z699,(R (R (R Z4874 u12 12) u76 76) u107 107),Z699,Z699⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5579 u115 115),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6965,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4400,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z5045,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z2160 u58 58),Z5768,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3452,(R Z7359 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z304 7),Z4652,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1376,Z5216,Z1376,Z1376⟩,⟨(R u62 Z2351 62),(R Z6430 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3689,(R Z7809 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4811 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1644,(R Z5472 u127 127),Z1644,Z1644⟩,⟨Z2570,(R Z6858 u104 104),Z2570,Z2570⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,Z5609,Z1831,Z1831⟩,⟨(R (R (R Z3069 u107 107) u115 115) u127 127),Z7056,(R (R (R Z3069 u107 107) u115 115) u127 127),(R (R (R Z3069 u107 107) u115 115) u127 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4452 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u87 87),(R Z5094 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2204,(R (R Z5801 u107 107) u127 127),Z2204,Z2204⟩,⟨Z3521,Z7461,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4736 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1469 u30 30),(R Z5262 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2396 u102 102),Z6732,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3735⟩,⟨⟨Z635,(R (R Z4831 u12 12) u76 76),Z635,Z635⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R u52 Z2676 52),Z6889,(R u52 Z2676 52),(R u52 Z2676 52)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z787,Z4953,Z787,Z787⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5646 u115 115) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7088,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R (R Z4170 u84 84) u115 115)⟩⟩,⟨⟨⟨Z164,(R Z4532 u102 102),Z164,Z164⟩,⟨(R Z1127 u118 118),(R Z5132 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2264 u12 12),(R Z5855 u115 115),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3589,Z7561,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),(R Z5298 u115 115),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2455,Z6772,Z2455,Z2455⟩,Z3800⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4852 u12 12) u76 76) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1753,Z5543,Z1753,Z1753⟩,⟨(R u57 Z2941 57),Z6925,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u1 Z828 1),Z4983,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1940,(R Z5697 u127 127),Z1940,Z1940⟩,⟨Z3352,(R Z7153 u104 104),Z3352,Z3352⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5019,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R (R Z5738 u102 102) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,Z7295,Z3422,Z3422⟩⟩,⟨⟨Z267,(R Z4615 u107 107),Z267,Z267⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5167 u84 84) u115 115),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2326,(R Z6194 u28 28),Z2326,Z2326⟩,⟨Z3642,(R (R Z7743 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4782 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5438 u115 115),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2507,Z6822,Z2507,Z2507⟩,Z3877⟩,⟨⟨Z703,(R (R (R Z4878 u12 12) u76 76) u115 115),Z703,Z703⟩,⟨Z1819,Z5588,Z1819,Z1819⟩,⟨Z3018,Z6979,Z3018,Z3018⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4419 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z980 52),(R Z5058 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2173,(R Z5774 u115 115),Z2173,Z2173⟩,⟨Z3469,(R Z7378 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z314 7),(R Z4671 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1390,(R Z5236 u102 102),Z1390,Z1390⟩,⟨(R u62 Z2360 62),(R Z6538 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3696⟩,⟨⟨Z609,(R (R Z4816 u12 12) u76 76),Z609,Z609⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨Z2596,(R Z6864 u104 104),Z2596,Z2596⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z4912 u84 84) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u52 Z1835 52),(R (R Z5620 u107 107) u115 115),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7064,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4467 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5107 u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2212,Z5817,Z2212,Z2212⟩,⟨Z3530,(R Z7479 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4740 u12 12) u76 76) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1475,Z5269,Z1475,Z1475⟩,⟨Z2407,Z6740,Z2407,Z2407⟩,Z3741⟩,⟨⟨Z646,(R (R (R Z4837 u12 12) u76 76) u127 127),Z646,Z646⟩,⟨Z1724,(R Z5516 u115 115),Z1724,Z1724⟩,⟨(R u52 Z2686 52),Z6894,(R u52 Z2686 52),(R u52 Z2686 52)⟩,(R (R (R Z4008 u12 12) u76 76) u102 102)⟩,⟨⟨Z800,Z4959,Z800,Z800⟩,⟨Z1893,(R Z5661 u102 102),Z1893,Z1893⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z7097 u28 28),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4556 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1222 88),(R (R Z5138 u84 84) u102 102),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2285,Z5958,Z2285,Z2285⟩,⟨Z3595,(R Z7590 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,(R Z5312 u127 127),Z1554,Z1554⟩,⟨Z2463,Z6780,Z2463,Z2463⟩,Z3835⟩,⟨⟨Z681,(R (R (R (R Z4858 u12 12) u76 76) u102 102) u127 127),Z681,Z681⟩,⟨(R Z1760 u102 102),(R (R Z5554 u107 107) u115 115),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2946 57),Z6933,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z4993 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R Z5710 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3359,Z7173,Z3359,Z3359⟩,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5004 u102 102),Z864,Z864⟩,⟨(R u7 Z1995 7),(R (R Z5717 u102 102) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3380,Z7189,Z3380,Z3380⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4568,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R Z5146 u84 84) u102 102),Z1235,Z1235⟩,⟨(R (R Z2293 u76 76) u107 107),Z6054,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3615,Z7605,Z3615,Z3615⟩⟩,⟨⟨Z436,(R (R (R Z4766 u12 12) u76 76) u84 84),Z436,Z436⟩,⟨Z1564,(R Z5422 u107 107),Z1564,Z1564⟩,⟨(R Z2477 u64 64),(R Z6796 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3859⟩,⟨⟨Z689,(R (R (R Z4863 u12 12) u76 76) u115 115),Z689,Z689⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨(R u121 Z2953 121),Z6942,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4374,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R Z5027 u107 107),Z935,Z935⟩,⟨(R Z2131 u107 107),(R Z5754 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3430,(R Z7310 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z290,Z4627,Z290,Z290⟩,⟨Z1358,(R (R Z5178 u84 84) u115 115),Z1358,Z1358⟩,⟨Z2339,Z6270,Z2339,Z2339⟩,⟨Z3663,(R (R Z7760 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4802 u12 12) u76 76) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1633,(R Z5456 u102 102),Z1633,Z1633⟩,⟨(R u121 Z2541 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3882⟩,⟨⟨(R u7 Z713 7),(R (R Z4887 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1824 52),(R Z5597 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z3029 57),Z7016,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4434 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z5066 u84 84),Z1044,Z1044⟩,⟨Z2185,(R Z5789 u107 107),Z2185,Z2185⟩,⟨Z3498,(R Z7413 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z319 71),(R Z4692 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5251,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2368 62),Z6602,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3713⟩,⟨⟨Z623,(R (R Z4824 u12 12) u76 76),Z623,Z623⟩,⟨(R u65 Z1692 65),(R Z5489 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2616 52),(R Z6875 u104 104),(R u52 Z2616 52),(R u52 Z2616 52)⟩,(R (R Z3991 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z4925,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1848,Z5630,Z1848,Z1848⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7073,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4516 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 Z1103 88),(R Z5115 u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2247,(R Z5827 u127 127),Z2247,Z2247⟩,⟨Z3566,(R Z7502 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4745 u12 12) u76 76),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R Z1497 u125 125),(R Z5278 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2431,Z6757,Z2431,Z2431⟩,Z3759⟩,⟨⟨Z653,(R (R Z4842 u12 12) u76 76),Z653,Z653⟩,⟨Z1735,Z5530,Z1735,Z1735⟩,⟨(R u117 Z2764 117),Z6901,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z809 u76 76),Z4969,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1925,(R Z5678 u107 107),Z1925,Z1925⟩,⟨Z3323,(R (R Z7132 u28 28) u104 104),Z3323,Z3323⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4339,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z882 26),(R Z5010 u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z2054 u56 56),(R Z5726 u102 102),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3386,(R Z7250 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4588 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5152 u84 84) u115 115),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2316,Z6110,Z2316,Z2316⟩,⟨Z3619,(R Z7643 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4772 u12 12) u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1580,(R Z5426 u115 115),Z1580,Z1580⟩,⟨Z2487,Z6803,Z2487,Z2487⟩,Z3864⟩,⟨⟨Z693,(R (R (R Z4869 u12 12) u76 76) u107 107),Z693,Z693⟩,⟨Z1788,(R Z5572 u115 115),Z1788,Z1788⟩,⟨(R u121 Z2961 121),Z6956,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4387 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨Z2151,Z5762,Z2151,Z2151⟩,⟨Z3446,Z7326,Z3446,Z3446⟩⟩,⟨⟨(R Z297 u102 102),(R Z4647 u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1372,(R (R (R Z5186 u84 84) u115 115) u127 127),Z1372,Z1372⟩,⟨(R Z2346 u125 125),(R Z6362 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3672,Z7800,Z3672,Z3672⟩⟩,⟨⟨Z531,(R (R Z4806 u12 12) u76 76),Z531,Z531⟩,⟨Z1638,Z5466,Z1638,Z1638⟩,⟨Z2560,(R Z6851 u104 104),Z2560,Z2560⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1828 52),(R (R Z5603 u102 102) u115 115),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z3033 57),Z7039,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4447,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1056 117),(R (R Z5072 u84 84) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2194,(R Z5796 u107 107),Z2194,Z2194⟩,⟨Z3505,(R Z7446 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4732 u127 127),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5258 u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z6716,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3722⟩,⟨⟨Z629,(R (R Z4828 u12 12) u76 76),Z629,Z629⟩,⟨(R u65 Z1700 65),(R (R Z5502 u115 115) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2670 52),Z6886,(R u52 Z2670 52),(R u52 Z2670 52)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z774,Z4935,Z774,Z774⟩,⟨(R Z1866 u104 104),(R Z5638 u115 115),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z3205 126),(R Z7085 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4527 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1113 88),(R Z5121 u84 84),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2254,(R Z5842 u127 127),Z2254,Z2254⟩,⟨Z3572,(R (R Z7526 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),Z5292,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6765,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,Z3780⟩,⟨⟨Z665,(R (R (R Z4848 u12 12) u76 76) u127 127),Z665,Z665⟩,⟨Z1741,(R Z5540 u102 102),Z1741,Z1741⟩,⟨(R u62 Z2792 62),Z6920,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z4973,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1935,Z5691,Z1935,Z1935⟩,⟨Z3337,(R Z7147 u104 104),Z3337,Z3337⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4347,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5014,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R (R Z5733 u102 102) u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R Z7273 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z247,(R Z4599 u107 107),Z247,Z247⟩,⟨(R u121 Z1277 121),(R (R Z5159 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2321,(R Z6130 u28 28),Z2321,Z2321⟩,⟨Z3635,(R Z7737 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z484,(R (R Z4776 u12 12) u76 76),Z484,Z484⟩,⟨(R (R Z1601 u87 87) u127 127),Z5435,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6811,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3874⟩,⟨⟨Z700,(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127),Z700,Z700⟩,⟨(R (R (R Z1816 u103 103) u107 107) u115 115),(R (R Z5580 u115 115) u127 127),(R (R (R Z1816 u103 103) u107 107) u115 115),(R (R (R Z1816 u103 103) u107 107) u115 115)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6973,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4063⟩⟩,⟨⟨⟨Z35,(R Z4404 u115 115),Z35,Z35⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z5046 u127 127),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R Z2161 u58 58),(R Z5769 u115 115),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3454,Z7363,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z307 7),(R Z4654 u115 115),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1386,(R Z5226 u107 107),Z1386,Z1386⟩,⟨(R u62 Z2354 62),(R Z6454 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3690,(R Z7823 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4812 u12 12) u76 76) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u88 Z1646 88),(R Z5474 u107 107),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u52 Z2572 52),Z6859,(R u52 Z2572 52),(R u52 Z2572 52)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z4904 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 Z1832 52),Z5610,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z3071,(R Z7058 u28 28),Z3071,Z3071⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5096 u84 84),Z1076,Z1076⟩,⟨Z2207,(R (R Z5806 u107 107) u127 127),Z2207,Z2207⟩,⟨Z3522,(R Z7463 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4737 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),(R Z5266 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,Z3737⟩,⟨⟨Z638,(R (R Z4832 u12 12) u76 76),Z638,Z638⟩,⟨Z1713,Z5513,Z1713,Z1713⟩,⟨(R u52 Z2680 52),(R Z6891 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z788,Z4956,Z788,Z788⟩,⟨Z1871,(R Z5652 u127 127),Z1871,Z1871⟩,⟨(R (R Z3232 u55 55) u64 64),Z7089,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩,(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4547 u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1141 7),(R (R Z5133 u84 84) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2279,(R (R Z5856 u115 115) u127 127),Z2279,Z2279⟩,⟨Z3591,(R Z7568 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),Z5301,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2458,Z6773,Z2458,Z2458⟩,Z3823⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4853 u12 12) u76 76) u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1754,Z5544,Z1754,Z1754⟩,⟨(R u57 Z2943 57),Z6926,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z4986 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1945,(R Z5700 u115 115),Z1945,Z1945⟩,⟨Z3353,Z7154,Z3353,Z3353⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4367 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R Z5020 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2117 121),(R Z5741 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R Z7297 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z268,(R (R Z4619 u107 107) u127 127),Z268,Z268⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5170 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2330,Z6238,Z2330,Z2330⟩,⟨Z3644,(R (R Z7749 u28 28) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4783 u12 12) u76 76) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1606,(R Z5443 u102 102),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z6824 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3878⟩,⟨⟨Z704,(R (R Z4881 u12 12) u76 76),Z704,Z704⟩,⟨Z1820,(R Z5589 u107 107),Z1820,Z1820⟩,⟨(R u57 Z3019 57),(R Z6992 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4420 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z986 52),(R Z5061 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2175,Z5777,Z2175,Z2175⟩,⟨Z3470,Z7385,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z315 7),(R Z4672 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1391,Z5237,Z1391,Z1391⟩,⟨(R u62 Z2362 62),(R Z6542 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3707⟩,⟨⟨Z615,(R (R (R Z4817 u12 12) u76 76) u107 107),Z615,Z615⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6865,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z4914 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,(R Z5623 u107 107),Z1836,Z1836⟩,⟨(R (R Z3119 u116 116) u128 128),Z7068,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4494 u115 115),Z88,Z88⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5109 u84 84),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2242,(R Z5818 u115 115),Z2242,Z2242⟩,⟨Z3531,(R Z7480 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4741 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1476,Z5270,Z1476,Z1476⟩,⟨Z2413,Z6741,Z2413,Z2413⟩,Z3752⟩,⟨⟨Z647,(R (R (R Z4838 u12 12) u76 76) u102 102),Z647,Z647⟩,⟨Z1726,Z5519,Z1726,Z1726⟩,⟨(R (R u52 Z2692 52) u56 56),Z6895,(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z804,Z4960,Z804,Z804⟩,⟨(R Z1894 u53 53),(R (R Z5662 u102 102) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3317,Z7100,Z3317,Z3317⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4559,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R Z2289 u107 107),(R Z5990 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3596,(R Z7591 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1555,Z5418,Z1555,Z1555⟩,⟨Z2467,(R Z6783 u28 28),Z2467,Z2467⟩,Z3837⟩,⟨⟨Z683,(R (R (R Z4859 u12 12) u76 76) u107 107),Z683,Z683⟩,⟨(R Z1761 u102 102),(R (R Z5558 u107 107) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4030 u12 12) u76 76) u115 115)⟩,⟨⟨(R u65 Z849 65),Z4995,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R Z5711 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3372,Z7175,Z3372,Z3372⟩,Z4319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25597 ok25597)
