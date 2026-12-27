import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s28500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026937269984591896) (lf 57349) (lf 57349)) (node (lf 531458844581576726) (lf 1117009263874179136) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14832803997) (lf 7010429355525432049672) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 90164919828506) (lf 3277089) (lf 3277089))) (node (node (lf 46732801155093) (lf 8043735265026314502172) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042021443) (lf 8486529211176512684116) (lf 55531042021443) (lf 55531042021443)) (node (lf 4353927054535982596166) (lf 7231979435594699227144) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 94568469331996) (lf 101166075953188) (lf 94568469331996) (lf 94568469331996))) (node (node (lf 53330676293663) (lf 819754092523339828) (lf 53330676293663) (lf 53330676293663)) (node (lf 58829979639883) (lf 16845176844) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040935654) (lf 90164919828492) (lf 16040935654) (lf 16040935654)) (node (lf 119859250413626) (lf 114354578604074) (lf 119859250413626) (lf 119859250413626))) (node (node (lf 58826892337187) (lf 8486457137089800208438) (lf 58826892337187) (lf 58826892337187)) (node (lf 48384216547348) (lf 16845176874) (lf 48384216547348) (lf 48384216547348)) (node (lf 2056427) (lf 891813891221798932) (lf 2056427) (lf 2056427)) (node (lf 136355548954736) (lf 936853183077679166) (lf 136355548954736) (lf 136355548954736)))) (node (node (node (lf 4630814725) (lf 1117018059967332376) (lf 4630814725) (lf 4630814725)) (node (lf 12416639157) (lf 1117021358502264896) (lf 12416639157) (lf 12416639157)) (node (lf 53332622901328) (lf 8191029983444245594120) (lf 53332622901328) (lf 53332622901328)) (node (lf 3244351) (lf 12348882970) (lf 3244351) (lf 3244351))) (node (node (lf 10256524826167014998022) (lf 9150611967044938924060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125358554316997) (lf 8855491117547673960538) (lf 125358554316997) (lf 125358554316997)) (node (lf 62129454243913) (lf 7969885227341442498568) (lf 62129454243913) (lf 62129454243913)) (node (lf 837764092583575559) (lf 90166933405732) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 2617548835) (lf 8043681235024925491252) (lf 2617548835) (lf 2617548835)) (node (lf 120960239378628) (lf 1130525562327777302) (lf 120960239378628) (lf 120960239378628)) (node (lf 1085498367919390896) (lf 12348882956) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 15704342592) (lf 891809488209231920) (lf 15704342592) (lf 15704342592))) (node (node (lf 129754184655012) (lf 9150620988537844842550) (lf 129754184655012) (lf 129754184655012)) (node (lf 16577716423) (lf 138002669437008) (lf 16577716423) (lf 16577716423)) (node (lf 7449862207) (lf 828750302432985110) (lf 7449862207) (lf 7449862207)) (node (lf 981879282806915096) (lf 8781587036667273412678) (lf 981879282806915096) (lf 981879282806915096)))) (node (node (node (lf 9887652997286160605188) (lf 8264952078723155656732) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16778748082) (lf 8486511190180933402696) (lf 16778748082) (lf 16778748082)) (node (lf 9445746397716005191888) (lf 720650712136286216) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244369) (lf 747685504040091680) (lf 3244369) (lf 3244369))) (node (node (lf 50031738724379) (lf 9150404810258172526636) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933703852103) (lf 9150666050922397696102) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245347) (lf 882786895388639244) (lf 131407546245347) (lf 131407546245347)) (node (lf 12080119860) (lf 855775195645329446) (lf 12080119860) (lf 12080119860))) (node (node (lf 15369347237) (lf 9150620987438333214772) (lf 15369347237) (lf 15369347237)) (node (lf 44535523156041) (lf 1130494776672829472) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056419) (lf 7674521155976508391444) (lf 2056419) (lf 2056419)) (node (lf 125358016593996) (lf 936856486981271620) (lf 125358016593996) (lf 125358016593996))) (node (node (lf 62126769446957) (lf 8633977048683239768122) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287234073) (lf 1130522267014070342) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163)) (lf 837769590141796376))) (node (node (node (lf 3288604689) (lf 8633913981795782049820) (lf 3288604689) (lf 3288604689)) (node (lf 1564854) (lf 9150566957436944203852) (lf 1564854) (lf 1564854)) (node (lf 57181383442468) (lf 74771757088776) (lf 57181383442468) (lf 57181383442468)) (node (lf 11543085080) (lf 7305793446681575456800) (lf 11543085080) (lf 11543085080))) (node (node (lf 120957017759892) (lf 8633977040986658373676) (lf 120957017759892) (lf 120957017759892)) (node (lf 114912455614661) (lf 1130525561388253192) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 107756703137804) (lf 1957999) (lf 1957999)) (node (lf 116560447045686) (lf 891809487940616234) (lf 116560447045686) (lf 116560447045686))) (node (node (lf 11208532105) (lf 1026920777310011446) (lf 11208532105) (lf 11208532105)) (node (lf 132506252353737) (lf 1130512369261789222) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986798647) (lf 828750302298767380) (lf 7986798647) (lf 7986798647)) (node (lf 131956025983066) (lf 1071975470918910040) (lf 131956025983066) (lf 131956025983066))) (node (node (lf 12550856883) (lf 8855473085556978401338) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905947) (lf 666607512983797768) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 82470352011286) (lf 3260687) (lf 3260687)) (lf 126450682822680)))) (node (node (node (node (lf 548871) (lf 1008926169741606936) (lf 548871) (lf 548871)) (node (lf 105015777091735) (lf 1035951066443415616) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338139) (lf 8191020976244990836744) (lf 6510338139) (lf 6510338139)) (node (lf 3211559) (lf 936839987327189018) (lf 3211559) (lf 3211559))) (node (node (lf 83418980840616371454885892) (lf 8855392004271011168284) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 55531042086981) (lf 9150621005030519259220) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 7969849198544423469064) (lf 135805726941383) (lf 135805726941383)) (node (lf 10469507100) (lf 828759099465662500) (lf 10469507100) (lf 10469507100))) (node (node (lf 35736342700049) (lf 8855256909476329340980) (lf 35736342700049) (lf 35736342700049)) (node (lf 12175328519692063703115) (lf 137998642249748) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129856716849) (lf 1071947978161569804) (lf 62129856716849) (lf 62129856716849)) (node (lf 1053944574500093959) (lf 130849266286634) (lf 1053944574500093959) (lf 1053944574500093959))) (node (node (lf 10994520702001000833058) (lf 8412697182392592056374) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 121510599237829) (lf 1130511270421233712) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056429) (lf 1071957876316946452) (lf 2056429) (lf 2056429)) (node (lf 900805692213133336) (lf 1071961172301643838) (lf 900805692213133336) (lf 900805692213133336)))) (node (node (node (lf 581639) (lf 1117021358502264856) (lf 581639) (lf 581639)) (node (lf 136351858475188) (lf 8486421118188385828936) (lf 136351858475188) (lf 136351858475188)) (node (lf 123710025212113) (lf 747672307484540936) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162439) (lf 1071961172301299738) (lf 3162439) (lf 3162439))) (node (node (lf 18143619768341) (lf 9150638988642703196188) (lf 18143619768341) (lf 18143619768341)) (node (lf 12027628456416746422278) (lf 8855464099248444571744) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738633) (lf 936823494653067272) (lf 66527500738633) (lf 66527500738633)) (node (lf 109962706092076) (lf 91264431505446) (lf 109962706092076) (lf 109962706092076))) (node (node (lf 6644097059) (lf 8855355988668131672116) (lf 6644097059) (lf 6644097059)) (node (lf 1062970472298815684) (lf 137999849668634) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 974947) (lf 107757106135052) (lf 974947) (lf 974947)) (node (lf 112163608428616) (lf 999895880608333872) (lf 112163608428616) (lf 112163608428616))) (node (node (lf 3288719399) (lf 900822184887844922) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568621060246) (lf 1130511271360757822) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 7382745150) (lf 828752501456273430) (lf 7382745150) (lf 7382745150)) (node (lf 1080958476085461016) (lf 972891874627551306) (lf 1080958476085461016) (lf 1080958476085461016)))) (node (node (node (lf 253969) (lf 9150395794262824747036) (lf 253969) (lf 253969)) (node (lf 4362592315) (lf 8855464086054305038408) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 7010501413119470108680) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 891813892027105312) (lf 3277151) (lf 3277151))) (node (node (lf 10404369013426501156891) (lf 8043618180232095678508) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 48933166964745) (lf 137997836304392) (lf 48933166964745) (lf 48933166964745)) (node (lf 137454927306978) (lf 972858889278226444) (lf 137454927306978) (lf 137454927306978)) (node (lf 119858847760436) (lf 8781541983078813581350) (lf 119858847760436) (lf 119858847760436))) (node (node (lf 1368103) (lf 7527109351664846848054) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 1130512368859136032) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 81366679240724) (lf 1859763) (lf 1859763)) (node (lf 136353133035596) (lf 999907981276201030) (lf 136353133035596) (lf 136353133035596))) (node (node (lf 11216124835161333678096) (lf 8043735281518988918842) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101272277) (lf 138002668585034) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 972878684648833046) (lf 3211529) (lf 3211529)) (lf 981884780365135896))) (node (node (node (lf 1812111379) (lf 954848888547180572) (lf 1812111379) (lf 1812111379)) (node (lf 4362584096) (lf 8855464088253328293964) (lf 4362584096) (lf 4362584096)) (node (lf 1099008066820260004) (lf 7010555456314998652936) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 524312) (lf 936836688792600608) (lf 524312) (lf 524312))) (node (node (lf 2214846491) (lf 8265096202707324796972) (lf 2214846491) (lf 2214846491)) (node (lf 114912455614601) (lf 16844537868) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 118753161592844) (lf 62129856897071) (lf 62129856897071)) (node (lf 126456051843126) (lf 12348637226) (lf 126456051843126) (lf 126456051843126))) (node (node (lf 12416589989) (lf 1116992771199598646) (lf 12416589989) (lf 12416589989)) (node (lf 131956429430988) (lf 1130525563401519142) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023655) (lf 720657309206052884) (lf 2023655) (lf 2023655)) (node (lf 128657893703776) (lf 7969876249829001691198) (lf 128657893703776) (lf 128657893703776))) (node (node (lf 3557179412) (lf 9150666026733141884986) (lf 3557179412) (lf 3557179412)) (node (lf 1126021967399051474) (lf 747672307484426248) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3162391) (lf 747685501624123418) (lf 3162391) (lf 3162391)) (lf 918844280247222296)))) (node (node (node (node (lf 9518817198302440767492) (lf 1026943867054456856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105015642742935) (lf 1035953265466703936) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756454942) (lf 675614713715015688) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 130849266024474) (lf 3162411) (lf 3162411))) (node (node (lf 14228357269) (lf 9150566931048665137180) (lf 14228357269) (lf 14228357269)) (node (lf 117111747322053) (lf 8486511200076538052698) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071983720075411622) (lf 7305793433487435923464) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 119857237147676) (lf 101166076215332) (lf 119857237147676) (lf 119857237147676))) (node (node (lf 87046200935750735069642768) (lf 9150422829054728552500) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921869) (lf 137998775959574) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129789599792) (lf 4966400012) (lf 62129789599792) (lf 62129789599792)) (node (lf 136351925076026) (lf 101166881521712) (lf 136351925076026) (lf 136351925076026))) (node (node (lf 1417261) (lf 8412724203990356328502) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 1130522265537675312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105565) (lf 7674728321559367811092) (lf 2105565) (lf 2105565)) (node (lf 1026906483658555416) (lf 7969930296323065118788) (lf 1026906483658555416) (lf 1026906483658555416)))) (node (node (node (lf 9740205138888510980100) (lf 8855211860285916020764) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32439015923739) (lf 8265096218100487585864) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025113761) (lf 882780298318921736) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293511) (lf 114354578604058) (lf 3293511) (lf 3293511))) (node (node (lf 48929945346057) (lf 9150395803058917769260) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736546106338197510) (lf 9150666047623862812768) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 936823496263729160) (lf 1925227) (lf 1925227)) (node (lf 123156845821996) (lf 8781442903887011250214) (lf 123156845821996) (lf 123156845821996))) (node (node (lf 29140078338083) (lf 8412670159695316156468) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449747535) (lf 138001460477978) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 118753161986060) (lf 811059) (lf 811059)) (node (lf 123158724870216) (lf 882809992917844030) (lf 123158724870216) (lf 123158724870216))) (node (node (lf 4228243499) (lf 1008908577555349562) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 1130517868430622782) (lf 1777753) (lf 1777753)) (node (lf 141303889133792) (lf 747680006481952790) (lf 141303889133792) (lf 141303889133792)) (node (lf 918833285130780696) (lf 972891875701358672) (lf 918833285130780696) (lf 918833285130780696)))) (node (node (node (lf 9961593105864873607174) (lf 7822239228152575868956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 34638576148511) (lf 9150620998433449492552) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913024067) (lf 747672307753074696) (lf 6913024067) (lf 6913024067)) (node (lf 3342697) (lf 999900283084193824) (lf 3342697) (lf 3342697))) (node (node (lf 18143888236557) (lf 981879282807078956) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120437257) (lf 137997836435464) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 82468338319372) (lf 15906726061) (lf 15906726061)) (node (lf 128654940913716) (lf 91266445033510) (lf 128654940913716) (lf 128654940913716))) (node (node (lf 10847144907794593103878) (lf 8412553067204515938358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192777) (lf 1130534359092019232) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 891794094777647124) (lf 2007269) (lf 2007269)) (node (lf 126458065109076) (lf 118759604551754) (lf 126458065109076) (lf 126458065109076))) (node (node (lf 3691421747) (lf 8486484160886587736122) (lf 3691421747) (lf 3691421747)) (node (lf 16711950553) (lf 138004682096714) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 7674701301061115166742) (lf 3326217) (lf 3326217)) (lf 1080963973643681816))) (node (node (node (lf 5570224147) (lf 1053928081825726492) (lf 5570224147) (lf 5570224147)) (node (lf 5033746499) (lf 9150666036628746534988) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 882806691161735176) (lf 1892455) (lf 1892455)) (node (lf 14630469656) (lf 1071944679626981408) (lf 14630469656) (lf 14630469656))) (node (node (lf 2080595991) (lf 8855419034664868462636) (lf 2080595991) (lf 2080595991)) (node (lf 119310502109321) (lf 16844668940) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927727) (lf 882793492458504204) (lf 7449927727) (lf 7449927727)) (node (lf 136351656640566) (lf 104458571202602) (lf 136351656640566) (lf 136351656640566))) (node (node (lf 101166882275492) (lf 8633977046484216512566) (lf 101166882275492) (lf 101166882275492)) (node (lf 5704933443) (lf 16845832234) (lf 5704933443) (lf 5704933443)) (node (lf 66528373178456) (lf 720657311219318804) (lf 66528373178456) (lf 66528373178456)) (node (lf 128658162139236) (lf 8191246185913173721150) (lf 128658162139236) (lf 128658162139236))) (node (node (lf 101716973625493) (lf 1035937872303685696) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 74771756843016) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 882793492458504218) (lf 3162395) (lf 3162395)) (lf 1117002666804314136)))) (node (node (node (node (lf 4630585349) (lf 1117015860944044056) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 1053968763756265536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 7305586267904576503816) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 972874282441244698) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 8855446047466539712540) (lf 1237015) (lf 1237015)) (node (lf 1026937276964864197) (lf 9150612001129799385178) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 62129454243941) (lf 882780300735184904) (lf 62129454243941) (lf 62129454243941)) (node (lf 128653330300956) (lf 855774096133701668) (lf 128653330300956) (lf 128653330300956))) (node (node (lf 15033704604) (lf 1080962874132135988) (lf 15033704604) (lf 15033704604)) (node (lf 42336164282380) (lf 1130512368188047382) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507057660081) (lf 96761989693452) (lf 132507057660081) (lf 132507057660081)) (node (lf 14630469696) (lf 855780691190202416) (lf 14630469696) (lf 14630469696))) (node (node (lf 26941055082509) (lf 8486529194683838267446) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967054535) (lf 138001461477438) (lf 14967054535) (lf 14967054535)) (node (lf 1153058959936815324) (lf 792716001010728982) (lf 1153058959936815324) (lf 1153058959936815324)) (node (lf 1116978477548142616) (lf 108858631077958) (lf 1116978477548142616) (lf 1116978477548142616)))) (node (node (node (lf 42333143965709) (lf 7379508363183486566428) (lf 42333143965709) (lf 42333143965709)) (node (lf 32438948806682) (lf 8486484168583169130568) (lf 32438948806682) (lf 32438948806682)) (node (lf 141302345441489) (lf 999873890375385096) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260747) (lf 130849266286618) (lf 3260747) (lf 3260747))) (node (node (lf 396334361072549908) (lf 8043600165833586163756) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 44535120453701) (lf 9150639028225121796196) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320979018) (lf 720657306387382284) (lf 60480320979018) (lf 60480320979018)) (node (lf 131952938975276) (lf 101166210678822) (lf 131952938975276) (lf 131952938975276))) (node (node (lf 10773132750418740527108) (lf 8486529193584326639668) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989319) (lf 138003205521434) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 5903633724897170210836) (lf 2056439) (lf 2056439)) (node (lf 136352864600136) (lf 104465953521726) (lf 136352864600136) (lf 136352864600136))) (node (node (lf 7449600047) (lf 1116994970222854202) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 1130534361105285182) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 828759098526138390) (lf 3227907) (lf 3227907)) (lf 1026919677798285336))) (node (node (node (lf 5435957261) (lf 9150404801462079504412) (lf 5435957261) (lf 5435957261)) (node (lf 96111964126363120197550110) (lf 8486457149184428113996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128658297356515) (lf 8781397851398063046664) (lf 128658297356515) (lf 128658297356515)) (node (lf 3187075) (lf 7674701306558673305632) (lf 3187075) (lf 3187075))) (node (node (lf 15944663597068) (lf 7527172396562072010796) (lf 15944663597068) (lf 15944663597068)) (node (lf 57730333810761) (lf 1130512367248523272) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 2818785292) (lf 15906676941) (lf 15906676941)) (node (lf 12214337590) (lf 999890383721447462) (lf 12214337590) (lf 12214337590))) (node (node (lf 15503646887) (lf 900819985864589366) (lf 15503646887) (lf 15503646887)) (node (lf 101553901350691461298454544) (lf 1130507971080994852) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 1071938082556821524) (lf 8121147495) (lf 8121147495)) (node (lf 123159932829786) (lf 972891881070067792) (lf 123159932829786) (lf 123159932829786))) (node (node (lf 3959873587) (lf 9150593969139103825978) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026697) (lf 1130534362850115672) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 891795194558070806) (lf 3293453) (lf 3293453)) (lf 116553870213144))) (node (node (node (lf 29139004465171) (lf 9150485866255372320796) (lf 29139004465171) (lf 29139004465171)) (node (lf 1613893) (lf 8412724220483030745172) (lf 1613893) (lf 1613893)) (node (lf 65427989127207) (lf 972878683709308936) (lf 65427989127207) (lf 65427989127207)) (node (lf 15704342552) (lf 828753601907441700) (lf 15704342552) (lf 15704342552))) (node (node (lf 6375596055) (lf 9150620983040286703660) (lf 6375596055) (lf 6375596055)) (node (lf 972888033719779464) (lf 16844931084) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957436268774) (lf 972865486348091404) (lf 131957436268774) (lf 131957436268774)) (node (lf 918836583665713159) (lf 972885277557686314) (lf 918836583665713159) (lf 918836583665713159))) (node (node (lf 101166882259080) (lf 8855355989767643299894) (lf 101166882259080) (lf 101166882259080)) (node (lf 1794259) (lf 16844931114) (lf 1794259) (lf 1794259)) (node (lf 1153058410315284664) (lf 81368826855444) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 131956831289446) (lf 999903577189728318) (lf 131956831289446) (lf 131956831289446))) (node (node (lf 1098979476296204436) (lf 1008918473160097856) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101305045) (lf 5903624711100845686792) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 972865486348091418) (lf 3293467) (lf 3293467)) (lf 1080976068271767576))))) (node (node (node (node (node (lf 155653) (lf 1035944469373550616) (lf 155653) (lf 155653)) (node (lf 531454995955236886) (lf 1080983764853276736) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14832738461) (lf 7305577260705321746440) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 855775192826560538) (lf 3195173) (lf 3195173))) (node (node (lf 46732801187861) (lf 8412670146501176623132) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 8855464092651374805076) (lf 46734412161093) (lf 46734412161093)) (node (lf 4353927054535982596134) (lf 7305766411889671651336) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 98966515908636) (lf 855774093314965540) (lf 98966515908636) (lf 98966515908636))) (node (node (lf 35736342732825) (lf 7379517383576880857140) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979607107) (lf 138004682096652) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974385) (lf 855775192826560524) (lf 1974385) (lf 1974385)) (node (lf 123157785346106) (lf 118753161986090) (lf 123157785346106) (lf 123157785346106))) (node (node (lf 58827831877675) (lf 8855392018564662329398) (lf 58827831877675) (lf 58827831877675)) (node (lf 396363501956268052) (lf 138004682096682) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 2056411) (lf 936849887495585812) (lf 2056411) (lf 2056411)) (node (lf 810733698323546136) (lf 8781587032269226901566) (lf 810733698323546136) (lf 810733698323546136)))) (node (node (node (lf 73735) (lf 1080990361923141656) (lf 73735) (lf 73735)) (node (lf 136901614297269) (lf 1117024657037197376) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332622901280) (lf 675614717875765256) (lf 53332622901280) (lf 53332622901280)) (node (lf 3277119) (lf 891817184522125338) (lf 3277119) (lf 3277119))) (node (node (lf 10256632915856673923078) (lf 8855473069064303984668) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1630279) (lf 9150639022727563657306) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 8191246156226359771144) (lf 66527500755017) (lf 66527500755017)) (node (lf 102266124582956) (lf 101166210170918) (lf 102266124582956) (lf 102266124582956))) (node (node (lf 2885984291) (lf 8265042163909842763828) (lf 2885984291) (lf 2885984291)) (node (lf 129756332400836) (lf 1130534358420930582) (lf 129756332400836) (lf 129756332400836)) (node (lf 9445818464107209818288) (lf 882809985133166604) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 131948912050183) (lf 8781541988576371720240) (lf 131948912050183) (lf 131948912050183))) (node (node (lf 15839133869) (lf 8855491097756464660534) (lf 15839133869) (lf 15839133869)) (node (lf 14966907031) (lf 138003608961118) (lf 14966907031) (lf 14966907031)) (node (lf 7919747166) (lf 720658408717680662) (lf 7919747166) (lf 7919747166)) (node (lf 1008900880973791256) (lf 972886378143219782) (lf 1008900880973791256) (lf 1008900880973791256)))) (node (node (node (lf 9887797112474236461060) (lf 8412526031313100505116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1564735) (lf 9150593976835685220424) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191840) (lf 7674566185375712411656) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342673) (lf 87965896622112) (lf 3342673) (lf 3342673))) (node (node (lf 50031738740763) (lf 837764092986343468) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729796874311) (lf 9150666053121420951658) (lf 57729796874311) (lf 57729796874311)) (node (lf 1126030764565946594) (lf 891794094777597964) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 109963242962996) (lf 891803990651093030) (lf 109963242962996) (lf 109963242962996))) (node (node (lf 15369412773) (lf 9150666023434607001652) (lf 15369412773) (lf 15369412773)) (node (lf 62127843434573) (lf 137999447048224) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 675621314945531924) (lf 2056403) (lf 2056403)) (node (lf 126457528238156) (lf 107764488405060) (lf 126457528238156) (lf 126457528238156))) (node (node (lf 62126769446929) (lf 9150485882748046737466) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769369) (lf 1130525565549002822) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326211) (lf 891813891356016662) (lf 3326211) (lf 3326211)) (lf 100059853537304))) (node (node (node (lf 5436088337) (lf 8855274910680699322396) (lf 5436088337) (lf 5436088337)) (node (lf 12819316918) (lf 8412724216084984234060) (lf 12819316918) (lf 12819316918)) (node (lf 55531914428452) (lf 936823494652805128) (lf 55531914428452) (lf 55531914428452)) (node (lf 12080021528) (lf 7674728328156437577760) (lf 12080021528) (lf 12080021528))) (node (node (lf 14765260957) (lf 8043699245025388494892) (lf 14765260957) (lf 14765260957)) (node (lf 119310502125765) (lf 137997836943368) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856929895) (lf 108856348983308) (lf 62129856929895) (lf 62129856929895)) (node (lf 119858981978166) (lf 96761989693482) (lf 119858981978166) (lf 119858981978166))) (node (node (lf 12416589991) (lf 1035927976698970166) (lf 12416589991) (lf 12416589991)) (node (lf 1080987069898653896) (lf 137999849963558) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16712130791) (lf 7010483405318030360596) (lf 16712130791) (lf 16712130791)) (node (lf 136354072559706) (lf 130854232637544) (lf 136354072559706) (lf 136354072559706))) (node (node (lf 102266796671155) (lf 9150620990736868098106) (lf 102266796671155) (lf 102266796671155)) (node (lf 52232909840411) (lf 675614712372756488) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 1071939182068842518) (lf 3293455) (lf 3293455)) (lf 128649974513688)))) (node (node (node (node (lf 286739) (lf 1026940568519524376) (lf 286739) (lf 286739)) (node (lf 101717107859607) (lf 1053965465221333056) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034719) (lf 666607518621007880) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 1071947978161569818) (lf 3227943) (lf 3227943))) (node (node (lf 83418980840616371656237060) (lf 9150539909450900865052) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 55530505150469) (lf 9150639019429028773972) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143297191) (lf 8191210127429340741640) (lf 131407143297191) (lf 131407143297191)) (node (lf 109961632350236) (lf 7010555471708161441828) (lf 109961632350236) (lf 109961632350236))) (node (node (lf 53330676293657) (lf 9150404814656219037748) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175328519692063694914) (lf 137998775828502) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129454063665) (lf 12348375052) (lf 62129454063665) (lf 62129454063665)) (node (lf 128655343566906) (lf 1071971067906097194) (lf 128655343566906) (lf 128655343566906))) (node (node (lf 10994736874783114616866) (lf 8486484158687564480566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 119311307415701) (lf 1130512369932877872) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056413) (lf 7231979442191768993812) (lf 2056413) (lf 2056413)) (node (lf 954848888546885656) (lf 7674737355146901635140) (lf 954848888546885656) (lf 954848888546885656)))) (node (node (node (lf 1122313) (lf 1117024657037197336) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 8633995070778330677320) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 74769609474056) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211591) (lf 108856617779226) (lf 3211591) (lf 3211591))) (node (node (lf 13745439023113) (lf 9150666010240467468316) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217785703672605851654) (lf 9150612004428334268512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 972852292208902152) (lf 66528037642313) (lf 66528037642313)) (node (lf 112161729380396) (lf 1071947978161602598) (lf 112161729380396) (lf 112161729380396))) (node (node (lf 3422904355) (lf 9150503893848021368884) (lf 3422904355) (lf 3422904355)) (node (lf 5436465227) (lf 16844668954) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 108856617779212) (lf 974931) (lf 974931)) (node (lf 116561655005256) (lf 96764003172400) (lf 116561655005256) (lf 116561655005256))) (node (node (lf 4228259887) (lf 918836583665762362) (lf 4228259887) (lf 4228259887)) (node (lf 1108004269683425430) (lf 1130512370872401982) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17249018097) (lf 738672807227195414) (lf 17249018097) (lf 17249018097)) (node (lf 1116987273641295896) (lf 118754235842634) (lf 1116987273641295896) (lf 1116987273641295896)))) (node (node (node (lf 385041) (lf 6863008536317934354460) (lf 385041) (lf 385041)) (node (lf 4362592311) (lf 9150611991234194735176) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 7305649318299359805448) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 101165807779872) (lf 3318163) (lf 3318163))) (node (node (lf 10404369013426501148690) (lf 8633913990591875072044) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 57729259986953) (lf 1130491476527284232) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177963) (lf 81370839941132) (lf 16175177963) (lf 16175177963)) (node (lf 123157382692916) (lf 936839987327483942) (lf 123157382692916) (lf 123157382692916))) (node (node (lf 56628540137507) (lf 7822257256844736544822) (lf 56628540137507) (lf 56628540137507)) (node (lf 62127843418185) (lf 137999447310368) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 101165002080276) (lf 1728691) (lf 1728691)) (node (lf 119860995244116) (lf 108864000032838) (lf 119860995244116) (lf 119860995244116))) (node (node (lf 16174686381) (lf 9150539925943575281722) (lf 16174686381) (lf 16174686381)) (node (lf 14564368585) (lf 138003205521482) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 999900282413105174) (lf 3227913) (lf 3227913)) (lf 1008906378532012056))) (node (node (node (lf 3422724115) (lf 981870486714056732) (lf 3422724115) (lf 3422724115)) (node (lf 4362469408) (lf 9150611993433217990732) (lf 4362469408) (lf 4362469408)) (node (lf 1099004218327990436) (lf 7305703361494888349704) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 13422362648) (lf 972865486348435488) (lf 13422362648) (lf 13422362648))) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 119310502125705) (lf 137999446966284) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960551) (lf 130849265893388) (lf 7449960551) (lf 7449960551)) (node (lf 128655075131446) (lf 114361557975082) (lf 128655075131446) (lf 128655075131446))) (node (node (lf 11879620745) (lf 7527172402059630149686) (lf 11879620745) (lf 11879620745)) (node (lf 131956429430984) (lf 137999850209318) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577781943) (lf 7674566191972782178324) (lf 16577781943) (lf 16577781943)) (node (lf 131956428636256) (lf 882809987549134910) (lf 131956428636256) (lf 131956428636256))) (node (node (lf 3557064724) (lf 918844280247222336) (lf 3557064724) (lf 3557064724)) (node (lf 137453853442267) (lf 74769609359368) (lf 137453853442267) (lf 137453853442267)) (node (lf 3227927) (lf 87963749056538) (lf 3227927) (lf 3227927)) (lf 954873077803057176)))) (node (node (node (node (lf 872488965) (lf 1035951066443415576) (lf 872488965) (lf 872488965)) (node (lf 135802505322647) (lf 1053967664244621376) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321435) (lf 828744803935240200) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 855780690384781338) (lf 3195179) (lf 3195179))) (node (node (lf 14228553877) (lf 8412724189696705167388) (lf 14228553877) (lf 14228553877)) (node (lf 125907840344261) (lf 8634085152666482901082) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108012517094375590) (lf 882780298721918984) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 123155772080156) (lf 936849888569327652) (lf 123155772080156) (lf 123155772080156))) (node (node (lf 87046201075363972919820304) (lf 900818886352961588) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336231399437) (lf 1130500273559961622) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129386946608) (lf 130849266024460) (lf 62129386946608) (lf 62129386946608)) (node (lf 13422362688) (lf 972878686393663536) (lf 13422362688) (lf 13422362688))) (node (node (lf 26941055131685) (lf 8634085132875273601078) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 1130525564072607792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 8191291198819703324692) (lf 2007277) (lf 2007277)) (node (lf 1035913683047514136) (lf 936856481612562500) (lf 1035913683047514136) (lf 1035913683047514136)))) (node (node (node (lf 9740205143287027277830) (lf 9150359765465805717532) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 34088820293674) (lf 8486457146985404858440) (lf 34088820293674) (lf 34088820293674)) (node (lf 141302345490593) (lf 891787497707880456) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342663) (lf 118753161986074) (lf 3342663) (lf 3342663))) (node (node (lf 18143619751945) (lf 819749694476828716) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503794375) (lf 8855473108646722584676) (lf 15503794375) (lf 15503794375)) (node (lf 61030076801099) (lf 972852293282758664) (lf 61030076801099) (lf 61030076801099)) (node (lf 125355869110316) (lf 855785095410728998) (lf 125355869110316) (lf 125355869110316))) (node (node (lf 55528894275619) (lf 8486457135990288580660) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302214727) (lf 138001997414426) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 122052099522572) (lf 679987) (lf 679987)) (node (lf 125357748158536) (lf 891817192172601406) (lf 125357748158536) (lf 125357748158536))) (node (node (lf 7449468971) (lf 1026922976333267002) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 1130522266477199422) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 7674593214670058078230) (lf 3162371) (lf 3162371)) (node (lf 954862082686615576) (lf 1071975465952804952) (lf 954862082686615576) (lf 954862082686615576)))) (node (node (node (lf 1140957193) (lf 8043600157037493141532) (lf 1140957193) (lf 1140957193)) (node (lf 4228341815) (lf 8855491107652069310536) (lf 4228341815) (lf 4228341815)) (node (lf 15504023779) (lf 7010510420318724866056) (lf 15504023779) (lf 15504023779)) (node (lf 3285391) (lf 7231979448788838760480) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 1053936877918748716) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745221) (lf 1130500272620437512) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177957) (lf 87963077918732) (lf 16175177957) (lf 16175177957)) (node (lf 131953475846196) (lf 1071947978161864742) (lf 131953475846196) (lf 131953475846196))) (node (node (lf 10847144912192639614982) (lf 8633913996089433210934) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 101553901350691461298487368) (lf 137999715483684) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2007253) (lf 81368826724372) (lf 2007253) (lf 2007253)) (node (lf 128657088397396) (lf 122058139484234) (lf 128657088397396) (lf 128657088397396))) (node (node (lf 3959857203) (lf 8634058113476532584506) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 1130525566220091472) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 8191210135125922136086) (lf 3178765) (lf 3178765)) (lf 1116992771199516696))) (node (node (node (lf 3422773267) (lf 1080949679992602652) (lf 3422773267) (lf 3422773267)) (node (lf 5570617411) (lf 8412697198885266473044) (lf 5570617411) (lf 5570617411)) (node (lf 57731273482311) (lf 891813890416492552) (lf 57731273482311) (lf 57731273482311)) (node (lf 15033171992) (lf 8191291205416773091360) (lf 15033171992) (lf 15033171992))) (node (node (lf 4228112411) (lf 8412724198492798189612) (lf 4228112411) (lf 4228112411)) (node (lf 119311039013001) (lf 138000520839180) (lf 119311039013001) (lf 119311039013001)) (node (lf 110620845065368920025317422) (lf 891800691847462924) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 102258876825607) (lf 104460584468522) (lf 102258876825607) (lf 102258876825607))) (node (node (lf 96768164659336) (lf 9150485880549023481910) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107586627) (lf 138001460477994) (lf 6107586627) (lf 6107586627)) (node (lf 8121139304) (lf 8781370836397368541204) (lf 8121139304) (lf 8121139304)) (node (lf 131956697071716) (lf 891817186803892286) (lf 131956697071716) (lf 131956697071716))) (node (node (lf 1098979476296319140) (lf 1053952271081603136) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853205) (lf 999873890375270408) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 891800691847462938) (lf 3195163) (lf 3195163)) (lf 954875276826345496)))) (node (node (node (node (lf 1409392645) (lf 1035953265466703896) (lf 1409392645) (lf 1409392645)) (node (lf 9076626847213796245654) (lf 1080990361923141696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018337) (lf 675614715862499336) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 1071953475719790618) (lf 3178801) (lf 3178801))) (node (node (lf 30238247673875) (lf 9150593952646429409308) (lf 30238247673875) (lf 30238247673875)) (node (lf 116561924391109) (lf 8634112174264247173210) (lf 116561924391109) (lf 116561924391109)) (node (lf 66527500755045) (lf 8781532959386884407304) (lf 66527500755045) (lf 66527500755045)) (node (lf 131951865233436) (lf 891802891139465252) (lf 131951865233436) (lf 131951865233436))) (node (node (lf 15033704604) (lf 1116991671687970868) (lf 15033704604) (lf 15033704604)) (node (lf 121510062301381) (lf 137998776221718) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419117745) (lf 1071953475719790604) (lf 141303419117745) (lf 141303419117745)) (node (lf 15033172032) (lf 8191210149419573297200) (lf 15033172032) (lf 15033172032))) (node (node (lf 26391299309604) (lf 8634103147273783115830) (lf 26391299309604) (lf 26391299309604)) (node (lf 14967054487) (lf 138001998348358) (lf 14967054487) (lf 14967054487)) (node (lf 7986864223) (lf 855766396733440022) (lf 7986864223) (lf 7986864223)) (node (lf 819749693805658136) (lf 1071965570347909190) (lf 819749693805658136) (lf 819749693805658136)))) (node (node (node (lf 42334217707533) (lf 7527082315773431414812) (lf 42334217707533) (lf 42334217707533)) (node (lf 12752216242) (lf 8855419050058031251528) (lf 12752216242) (lf 12752216242)) (node (lf 123709622460577) (lf 828750301493461000) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293515) (lf 1071971067906097178) (lf 3293515) (lf 3293515))) (node (node (lf 396334361072533512) (lf 8264961094718503436332) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 48933166964805) (lf 9150666049822886068324) (lf 48933166964805) (lf 48933166964805)) (node (lf 60480320978986) (lf 738671705165299724) (lf 60480320978986) (lf 60480320978986)) (node (lf 1116987273641295879) (lf 7305766428382346068006) (lf 1116987273641295879) (lf 1116987273641295879))) (node (node (lf 10773348923200854310916) (lf 8855464075059188760628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731143) (lf 138003608223770) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 675621310784782356) (lf 2023651) (lf 2023651)) (node (lf 116561923440716) (lf 1071961177267748926) (lf 116561923440716) (lf 116561923440716))) (node (node (lf 1450033) (lf 7822320309438543102010) (lf 1450033) (lf 1450033)) (node (lf 48933972287513) (lf 138001863229508) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 7010555464011580047382) (lf 3252619) (lf 3252619)) (lf 1035926877187244056))) (node (node (node (lf 2214731785) (lf 837755296893321244) (lf 2214731785) (lf 2214731785)) (node (lf 12819316918) (lf 9150539935839179931724) (lf 12819316918) (lf 12819316918)) (node (lf 1876069) (lf 855758700152176648) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 7969849211738563002400) (lf 3219847) (lf 3219847))) (node (node (lf 17594132365324) (lf 7822320301741961707564) (lf 17594132365324) (lf 17594132365324)) (node (lf 48933703852041) (lf 137997836697608) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 96760244682764) (lf 15906676909) (lf 15906676909)) (node (lf 900819985864507399) (lf 8781650069469870669862) (lf 900819985864507399) (lf 900819985864507399))) (node (node (lf 15436529831) (lf 954863182198341686) (lf 15436529831) (lf 15436529831)) (node (lf 123709085556937) (lf 137999849701414) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 6125039689778361270292) (lf 8121147447) (lf 8121147447)) (node (lf 125358956118106) (lf 114361558171728) (lf 125358956118106) (lf 125358956118106))) (node (node (lf 3959840787) (lf 8634103149472806371386) (lf 3959840787) (lf 3959840787)) (node (lf 136904298930377) (lf 138003608305758) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 936831191234461718) (lf 3162383) (lf 3162383)) (lf 119852807749656))) (node (node (node (lf 46732801122323) (lf 7822338307344378200092) (lf 46732801122323) (lf 46732801122323)) (node (lf 42336097181763) (lf 8486511196778003169364) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 999900281473581064) (lf 57731273252903) (lf 57731273252903)) (node (lf 16107044888) (lf 7010510435711887654948) (lf 16107044888) (lf 16107044888))) (node (node (lf 6375858207) (lf 9150638997438796218412) (lf 6375858207) (lf 6375858207)) (node (lf 972891882211819656) (lf 138002668584972) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131957436268774) (lf 999887084514967564) (lf 131957436268774) (lf 131957436268774)) (node (lf 112162668904506) (lf 108856617779242) (lf 112162668904506) (lf 112162668904506))) (node (node (lf 32438747504683) (lf 9150503894947532996662) (lf 32438747504683) (lf 32438747504683)) (node (lf 1744981) (lf 138002668585002) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 936830091722571796) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 136354877866086) (lf 104460584566846) (lf 136354877866086) (lf 136354877866086))) (node (node (lf 1499191) (lf 1080976068271767616) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 666607514460258312) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 999887084514967578) (lf 3178785) (lf 3178785)) (lf 1117004865827602456))))) (node (node (node (node (node (lf 286725) (lf 1080980466318344216) (lf 286725) (lf 286725)) (node (lf 101717107957911) (lf 1117012562409111616) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 666607516607741960) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 891803990382395418) (lf 3227941) (lf 3227941))) (node (node (lf 83417800140907063963435012) (lf 8486457122796149047324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 55530505183301) (lf 9150611997831264501844) (lf 55530505183301) (lf 55530505183301)) (node (lf 4353927053985891008550) (lf 855758700957646856) (lf 4353927053985891008550) (lf 4353927053985891008550)) (node (lf 100066027552796) (lf 891802890870800420) (lf 100066027552796) (lf 100066027552796))) (node (node (lf 53328528777241) (lf 7822239241346715402292) (lf 53328528777241) (lf 53328528777241)) (node (lf 12175256455500821782594) (lf 1130500273425743892) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 62129856913489) (lf 891803990382395404) (lf 62129856913489) (lf 62129856913489)) (node (lf 125356808634426) (lf 122052099522602) (lf 125356808634426) (lf 125356808634426))) (node (node (lf 58827831894059) (lf 9150539923744552026166) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734747664404) (lf 138001058758704) (lf 46734747664404) (lf 46734747664404)) (node (lf 2056379) (lf 999900282278887444) (lf 2056379) (lf 2056379)) (node (lf 819740897712504856) (lf 972881980096708670) (lf 819740897712504856) (lf 819740897712504856)))) (node (node (node (lf 188423) (lf 1117019159478976536) (lf 188423) (lf 188423)) (node (lf 16711622839) (lf 7822338331533634011208) (lf 16711622839) (lf 16711622839)) (node (lf 53332622835744) (lf 8781325793804024987656) (lf 53332622835744) (lf 53332622835744)) (node (lf 3350935) (lf 104458571202586) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856606773254) (lf 9150620974244193681436) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 43435608825923) (lf 9150666044325327929434) (lf 43435608825923) (lf 43435608825923)) (node (lf 66528037642341) (lf 891787499989942280) (lf 66528037642341) (lf 66528037642341)) (node (lf 11543248940) (lf 855775192826593318) (lf 11543248940) (lf 11543248940))) (node (node (lf 2886000675) (lf 8855337974269622157364) (lf 2886000675) (lf 2886000675)) (node (lf 129757137731789) (lf 137999446966298) (lf 129757137731789) (lf 129757137731789)) (node (lf 1153054011731607728) (lf 104458571202572) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 16107044928) (lf 936845484885622832) (lf 16107044928) (lf 16107044928))) (node (node (lf 15839109284) (lf 9150639002936354357302) (lf 15839109284) (lf 15839109284)) (node (lf 1108007568621060294) (lf 16845832296) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7919747134) (lf 7969714098252183502870) (lf 7919747134) (lf 7919747134)) (node (lf 1026915279751708696) (lf 999907975907491910) (lf 1026915279751708696) (lf 1026915279751708696)))) (node (node (node (lf 9887797121270329483268) (lf 8486313007608072929308) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 35738356244535) (lf 8486529204579442917448) (lf 35738356244535) (lf 35738356244535)) (node (lf 9445746397716005126304) (lf 7969714090555602108424) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178841) (lf 792721500313878560) (lf 3178841) (lf 3178841))) (node (node (lf 10404224882845128286226) (lf 7379535393577343860780) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 44535120453641) (lf 137997836189704) (lf 44535120453641) (lf 44535120453641)) (node (lf 137454927315179) (lf 81368826675212) (lf 137454927315179) (lf 137454927315179)) (node (lf 112162266251316) (lf 7674737338654227218470) (lf 112162266251316) (lf 112162266251316))) (node (node (lf 125906229502117) (lf 837769590544482358) (lf 125906229502117) (lf 125906229502117)) (node (lf 62127843434569) (lf 1130500274231050272) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056371) (lf 720657306387431444) (lf 2056371) (lf 2056371)) (node (lf 128656551526476) (lf 108863999787078) (lf 128656551526476) (lf 128656551526476))) (node (node (lf 11215908654132681342992) (lf 8043699252721969889338) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 138001997692998) (lf 66526426767385) (lf 66526426767385)) (node (lf 3350935) (lf 101165136691222) (lf 3350935) (lf 3350935)) (lf 918834384642424856))) (node (node (node (lf 5436219409) (lf 9150422815860589019164) (lf 5436219409) (lf 5436219409)) (node (lf 35738356162593) (lf 9150593979034708475980) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 999873890375516168) (lf 125909316706469) (lf 125909316706469)) (node (lf 12214255640) (lf 891800692116209696) (lf 12214255640) (lf 12214255640))) (node (node (lf 14765236372) (lf 9150503889449974857772) (lf 14765236372) (lf 14765236372)) (node (lf 110514274869385) (lf 1130534357481406472) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211051) (lf 4966268940) (lf 7584211051) (lf 7584211051)) (node (lf 123157516910646) (lf 1071953475719790634) (lf 123157516910646) (lf 123157516910646))) (node (node (lf 11879637129) (lf 1053942375476887606) (lf 11879637129) (lf 11879637129)) (node (lf 123159329734856) (lf 1130517866820010022) (lf 123159329734856) (lf 123159329734856)) (node (lf 2040055) (lf 7231844334202947633172) (lf 2040055) (lf 2040055)) (node (lf 125359358771296) (lf 7305793463174249873470) (lf 125359358771296) (lf 125359358771296))) (node (node (lf 1482805) (lf 8855491099955487916090) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 74768535617544) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 8191291199919214952470) (lf 3326223) (lf 3326223)) (lf 131948912050200)))) (node (node (node (node (lf 548883) (lf 1080983764853276696) (lf 548883) (lf 548883)) (node (lf 135802102669463) (lf 1080987063388209216) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338127) (lf 675614712641273864) (lf 6510338127) (lf 6510338127)) (node (lf 3260711) (lf 96760244813850) (lf 3260711) (lf 3260711))) (node (node (lf 117110136348821) (lf 8265123215508996046876) (lf 117110136348821) (lf 117110136348821)) (node (lf 55531042021381) (lf 9150666041026793046100) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846534) (lf 855758702970912776) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 112160655638556) (lf 792723699337134116) (lf 112160655638556) (lf 112160655638556))) (node (node (lf 53330676293649) (lf 837768491032854580) (lf 53330676293649) (lf 53330676293649)) (node (lf 1679437) (lf 1130491477466808342) (lf 1679437) (lf 1679437)) (node (lf 62129789796432) (lf 104457765732364) (lf 62129789796432) (lf 62129789796432)) (node (lf 131953878499386) (lf 130849266532394) (lf 131953878499386) (lf 131953878499386))) (node (node (lf 10994736881380318609451) (lf 8634058111277509328950) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 9003002018649834406084) (lf 138000521052208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105589) (lf 7674701299961603538964) (lf 2105589) (lf 2105589)) (node (lf 981870486713761816) (lf 7969885260326791331908) (lf 981870486713761816) (lf 981870486713761816)))) (node (node (node (lf 9739988966106397196292) (lf 6862963500321660567580) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638576115739) (lf 9150503904843137646664) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025179297) (lf 792708304429334536) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227975) (lf 936857579513495578) (lf 3227975) (lf 3227975))) (node (node (lf 18143619768329) (lf 810742495222071340) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027736542807803314182) (lf 9150621011627589025888) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196226605860044872) (lf 999873890375778312) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 116559775957036) (lf 7305703377987562766374) (lf 116559775957036) (lf 116559775957036))) (node (node (lf 6644129827) (lf 8043735278220454035508) (lf 6644129827) (lf 6644129827)) (node (lf 5436465223) (lf 138000520839194) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1071965570347876364) (lf 974899) (lf 974899)) (node (lf 119860189937736) (lf 1071953475720003632) (lf 119860189937736) (lf 119860189937736))) (node (node (lf 7449485359) (lf 954865381221597242) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568620961942) (lf 134702925692990) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17249018081) (lf 7674584207470803320854) (lf 17249018081) (lf 17249018081)) (node (lf 819754091852234776) (lf 1071978764487606346) (lf 819754091852234776) (lf 819754091852234776)))) (node (node (node (lf 647199) (lf 819740898383806492) (lf 647199) (lf 647199)) (node (lf 4362592303) (lf 8634112164368642523208) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 738665110645800968) (lf 7181475939) (lf 7181475939)) (node (lf 3342687) (lf 936849888300892192) (lf 3342687) (lf 3342687))) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 48933703852101) (lf 1130493675550572552) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 1071938082556772364) (lf 15906726117) (lf 15906726117)) (node (lf 125356405981236) (lf 972868784883318822) (lf 125356405981236) (lf 125356405981236))) (node (node (lf 56628540203047) (lf 8043618185729653817398) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192781) (lf 1130522264463933472) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056518695862450) (lf 855765297221812244) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 123159530176596) (lf 1071965575314260038) (lf 123159530176596) (lf 123159530176596))) (node (node (lf 16107577516) (lf 8265123232001670463546) (lf 16107577516) (lf 16107577516)) (node (lf 16711885013) (lf 138003608223818) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 7305766419586253045782) (lf 3260681) (lf 3260681)) (lf 1026920777309929496))) (node (node (node (lf 5570207763) (lf 1026906483658850332) (lf 5570207763) (lf 5570207763)) (node (lf 4765294659) (lf 8855473095452583051340) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 792708306174345224) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 13690830872) (lf 999887084515311648) (lf 13690830872) (lf 13690830872))) (node (node (lf 4228128799) (lf 8265123224305089069100) (lf 4228128799) (lf 4228128799)) (node (lf 119311039013061) (lf 137999715434508) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960527) (lf 87963749056524) (lf 7449960527) (lf 7449960527)) (node (lf 131953610063926) (lf 12348882986) (lf 131953610063926) (lf 131953610063926))) (node (node (lf 12416491657) (lf 7822320307239519846454) (lf 12416491657) (lf 12416491657)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 7969714097152671875092) (lf 2023607) (lf 2023607)) (node (lf 136354475212896) (lf 8781532989073698357310) (lf 136354475212896) (lf 136354475212896))) (node (node (lf 101716973740181) (lf 954873077803057216) (lf 101716973740181) (lf 101716973740181)) (node (lf 137453719216338) (lf 855758700151930888) (lf 137453719216338) (lf 137453719216338)) (node (lf 3277079) (lf 101165807435802) (lf 3277079) (lf 3277079)) (lf 1008916274136809496)))) (node (node (node (node (lf 1409359877) (lf 1053965465221333016) (lf 1409359877) (lf 1409359877)) (node (lf 7010591510958326464662) (lf 1080989262411497536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034212570) (lf 7010438362724686807048) (lf 15034212570) (lf 15034212570)) (node (lf 3244331) (lf 891809487940616218) (lf 3244331) (lf 3244331))) (node (node (lf 116560313417877) (lf 8486511165991677591580) (lf 116560313417877) (lf 116560313417877)) (node (lf 125908377215173) (lf 8855446081551400173658) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720617126) (lf 7674728314962298044424) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 125354795368476) (lf 7305766427282834440228) (lf 125354795368476) (lf 125354795368476))) (node (node (lf 87046201075363972919787536) (lf 981883680853590068) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388872717) (lf 138001058545686) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 101166881308684) (lf 132507192107185) (lf 132507192107185)) (node (lf 13690830912) (lf 101166881767472) (lf 13690830912) (lf 13690830912))) (node (node (lf 26941055131661) (lf 8855446061760190873654) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564352199) (lf 138000521297968) (lf 14564352199) (lf 14564352199)) (node (lf 2007261) (lf 936830093333495828) (lf 2007261) (lf 2007261)) (node (lf 1053928081825431576) (lf 972885278631592004) (lf 1053928081825431576) (lf 1053928081825431576)))) (node (node (node (lf 1638537) (lf 6715425576528734748700) (lf 1638537) (lf 1638537)) (node (lf 34088820293658) (lf 9150539933640156676168) (lf 34088820293658) (lf 34088820293658)) (node (lf 123709890961617) (lf 74771756957704) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162443) (lf 122052099522586) (lf 3162443) (lf 3162443))) (node (node (lf 48929945329673) (lf 7379517379178834346028) (lf 48929945329673) (lf 48929945329673)) (node (lf 15436677319) (lf 9150621013826612281444) (lf 15436677319) (lf 15436677319)) (node (lf 61030076604459) (lf 675621309442588684) (lf 61030076604459) (lf 61030076604459)) (node (lf 126455380754476) (lf 101166210433062) (lf 126455380754476) (lf 126455380754476))) (node (node (lf 55528894341157) (lf 8855392017465150701620) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 16844931098) (lf 6375989323) (lf 6375989323)) (node (lf 64877763379250) (lf 6979928076) (lf 64877763379250) (lf 64877763379250)) (node (lf 126457259802696) (lf 104465953275966) (lf 126457259802696) (lf 126457259802696))) (node (node (lf 4228243495) (lf 1053944574500143162) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1130525565012131902) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 855766396733571094) (lf 3187075) (lf 3187075)) (node (lf 981883680853491736) (lf 1071978764487688286) (lf 981883680853491736) (lf 981883680853491736)))) (node (node (node (lf 2214731789) (lf 8264961085922410414108) (lf 2214731789) (lf 2214731789)) (node (lf 4228341807) (lf 9150639012831959007304) (lf 4228341807) (lf 4228341807)) (node (lf 15772459235) (lf 7305658325498614562824) (lf 15772459235) (lf 15772459235)) (node (lf 3309935) (lf 7305766425083811184672) (lf 3309935) (lf 3309935))) (node (node (lf 18143888187405) (lf 1080958476085624876) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 138001058430984) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177933) (lf 90162369609740) (lf 16175177933) (lf 16175177933)) (node (lf 136351522422836) (lf 7969930279830390702118) (lf 136351522422836) (lf 136351522422836))) (node (node (lf 10847144912193109417990) (lf 8855274924974350483510) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 101553310987325458780586000) (lf 1130500274499485732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007221) (lf 936830091722440724) (lf 2007221) (lf 2007221)) (node (lf 131955623329876) (lf 12348883018) (lf 131955623329876) (lf 131955623329876))) (node (node (lf 3557187619) (lf 8855419042361449857082) (lf 3557187619) (lf 3557187619)) (node (lf 123709622493385) (lf 138002668781648) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 855766399552307222) (lf 3195149) (lf 3195149)) (lf 102258876825624))) (node (node (node (lf 5570256915) (lf 1116978477548437532) (lf 5570256915) (lf 5570256915)) (node (lf 5570650179) (lf 8486484175180238897236) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616135) (lf 101164197167112) (lf 61029942616135) (lf 61029942616135)) (node (lf 15301640216) (lf 936836690403262496) (lf 15301640216) (lf 15301640216))) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 972891882211819716) (lf 138001460477964) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507192090855) (lf 87965896540172) (lf 132507192090855) (lf 132507192090855)) (node (lf 12482773050) (lf 1071961172301299754) (lf 12482773050) (lf 12482773050))) (node (node (lf 101166211170440) (lf 7822338321638029361206) (lf 101166211170440) (lf 101166211170440)) (node (lf 1745107) (lf 138001997414442) (lf 1745107) (lf 1745107)) (node (lf 8121139288) (lf 7674584206371291693076) (lf 8121139288) (lf 8121139288)) (node (lf 136354743648356) (lf 936853181467017278) (lf 136354743648356) (lf 136354743648356))) (node (node (lf 1098979476296319124) (lf 1080973869248479296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853197) (lf 5534689829625983565832) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 87965896540186) (lf 3244315) (lf 3244315)) (lf 1008918473160097816)))) (node (node (node (node (lf 2483134469) (lf 1053967664244621336) (lf 2483134469) (lf 2483134469)) (node (lf 9076653869361651826838) (lf 1117019159478976576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 7674521149379438624776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 104465953177626) (lf 3211569) (lf 3211569))) (node (node (lf 30238650343447) (lf 8486529180390187106332) (lf 30238650343447) (lf 30238650343447)) (node (lf 125358017413317) (lf 8855473103149164445786) (lf 125358017413317) (lf 125358017413317)) (node (lf 57731273498697) (lf 891787497976676360) (lf 57731273498697) (lf 57731273498697)) (node (lf 136349911810076) (lf 891802893152731172) (lf 136349911810076) (lf 136349911810076))) (node (node (lf 1835169) (lf 7527172400960118521908) (lf 1835169) (lf 1835169)) (node (lf 130306155323589) (lf 1130517865746268182) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153054011731837136) (lf 108863999754252) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 15301640256) (lf 8781505959779352690736) (lf 15301640256) (lf 15301640256))) (node (node (lf 26391299260428) (lf 8855464076158700388406) (lf 26391299260428) (lf 26391299260428)) (node (lf 16577667271) (lf 16443179082) (lf 16577667271) (lf 16577667271)) (node (lf 7986864191) (lf 82468338352150) (lf 7986864191) (lf 7986864191)) (node (lf 94562295316504) (lf 7969930297422576746566) (lf 94562295316504) (lf 94562295316504)))) (node (node (node (lf 42333143932933) (lf 7822230220953321111580) (lf 42333143932933) (lf 42333143932933)) (node (lf 137451705688242) (lf 9150566955237920948296) (lf 137451705688242) (lf 137451705688242)) (node (lf 141302345441441) (lf 7231844327605877866504) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342667) (lf 1071978764487606298) (lf 3342667) (lf 3342667))) (node (node (lf 32437673631771) (lf 8633895976193365557292) (lf 32437673631771) (lf 32437673631771)) (node (lf 57729259987013) (lf 8855491124144743727206) (lf 57729259987013) (lf 57729259987013)) (node (lf 60480320782378) (lf 81366679191564) (lf 60480320782378) (lf 60480320782378)) (node (lf 136350985551916) (lf 855775193632063526) (lf 136350985551916) (lf 136350985551916))) (node (node (lf 10773348927598900822020) (lf 9150611980239078457396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449862223) (lf 16845176858) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 828744804740546580) (lf 2023635) (lf 2023635)) (node (lf 119860458373196) (lf 891820490707484740) (lf 119860458373196) (lf 119860458373196))) (node (node (lf 35737416622125) (lf 8043681238323460374586) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426865689) (lf 138001997447238) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 792716002755739670) (lf 3260675) (lf 3260675)) (lf 1080962874132037656))) (node (node (node (lf 3288473609) (lf 7527109337371195686940) (lf 3288473609) (lf 3288473609)) (node (lf 12819316918) (lf 8265123241897275113548) (lf 12819316918) (lf 12819316918)) (node (lf 57731139018789) (lf 882780298319052808) (lf 57731139018789) (lf 57731139018789)) (node (lf 16643981319) (lf 8191210140623480274976) (lf 16643981319) (lf 16643981319))) (node (node (lf 121506840682645) (lf 8043681230626878980140) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729796874249) (lf 1130517864806744072) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 12348243980) (lf 15906480301) (lf 15906480301)) (node (lf 109963377180726) (lf 101166881308714) (lf 109963377180726) (lf 109963377180726))) (node (node (lf 11879637157) (lf 981884780365217846) (lf 11879637157) (lf 11879637157)) (node (lf 132505178579145) (lf 1130500274633703462) (lf 132505178579145) (lf 132505178579145)) (node (lf 974951) (lf 720657307058569236) (lf 974951) (lf 974951)) (node (lf 126458467762266) (lf 1071971072872398928) (lf 126458467762266) (lf 126458467762266))) (node (node (lf 12282405043) (lf 9150611983537613340730) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454554312) (lf 1130534363252768862) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211535) (lf 972859988790296598) (lf 3211535) (lf 3211535)) (lf 123151745286168))) (node (node (node (lf 29139004497941) (lf 8412634117704157593628) (lf 29139004497941) (lf 29139004497941)) (node (lf 46734412128323) (lf 8855446078252865290324) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 101164197412872) (lf 61029808136231) (lf 61029808136231)) (node (lf 136347495104519) (lf 747687703063347236) (lf 136347495104519) (lf 136347495104519))) (node (node (lf 1318945) (lf 9150666019036560490540) (lf 1318945) (lf 1318945)) (node (lf 972891882211803272) (lf 138003205521420) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16108085482) (lf 101166075904012) (lf 16108085482) (lf 16108085482)) (node (lf 116560715481146) (lf 936857579513495594) (lf 116560715481146) (lf 116560715481146))) (node (node (lf 58827026571307) (lf 8043735279319965663286) (lf 58827026571307) (lf 58827026571307)) (node (lf 46734814781461) (lf 138003205521450) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 792714903244111892) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 131957099724906) (lf 1071961172301398078) (lf 131957099724906) (lf 131957099724906))) (node (node (lf 34638307581975) (lf 1117004865827602496) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 6493920521460625080328) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 90162772344858) (lf 3211553) (lf 3211553)) (lf 981901273039798296))))) (node (node (node (node (node (lf 548869) (lf 1117009263874179096) (lf 548869) (lf 548869)) (node (lf 105015777091751) (lf 1026943867054456896) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 7674512142180183867400) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 91264431472666) (lf 3162407) (lf 3162407))) (node (node (lf 83418980732527781374738436) (lf 8634031075386093895708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 55531042054213) (lf 8855473099850629562452) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 7674701293364533772296) (lf 131407143526599) (lf 131407143526599)) (node (lf 102265050841116) (lf 90164919877668) (lf 102265050841116) (lf 102265050841116))) (node (node (lf 53330676293661) (lf 8043600170231632674868) (lf 53330676293661) (lf 53330676293661)) (node (lf 12175328513094859710530) (lf 134700107366420) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 62129856913457) (lf 91264431472652) (lf 62129856913457) (lf 62129856913457)) (node (lf 126456320278586) (lf 6979928106) (lf 126456320278586) (lf 126456320278586))) (node (node (lf 58827831861283) (lf 8265123229802647207990) (lf 58827831861283) (lf 58827831861283)) (node (lf 48384216432660) (lf 1130507971886301232) (lf 48384216432660) (lf 48384216432660)) (node (lf 2105595) (lf 101165002719252) (lf 2105595) (lf 2105595)) (node (lf 85766202163224) (lf 8781650082664010203198) (lf 85766202163224) (lf 85766202163224)))) (node (node (node (lf 319495) (lf 1080992560946429976) (lf 319495) (lf 319495)) (node (lf 16711622837) (lf 8043699260418551283784) (lf 16711622837) (lf 16711622837)) (node (lf 53332220182560) (lf 720650709317664776) (lf 53332220182560) (lf 53332220182560)) (node (lf 3195205) (lf 999903577189629978) (lf 3195205) (lf 3195205))) (node (node (lf 1491095) (lf 8855491083462813499420) (lf 1491095) (lf 1491095)) (node (lf 56630151028807) (lf 8486529217773582450784) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 8781541966586139164680) (lf 62129454227529) (lf 62129454227529)) (node (lf 900814488306286599) (lf 891803990382428198) (lf 900814488306286599) (lf 900814488306286599))) (node (node (lf 3422871587) (lf 9150485879449511854132) (lf 3422871587) (lf 3422871587)) (node (lf 129757137707204) (lf 137999715434522) (lf 129757137707204) (lf 129757137707204)) (node (lf 1153054011597390000) (lf 104460584468492) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 16643981376) (lf 972874282441457712) (lf 16643981376) (lf 16643981376))) (node (node (lf 3288719403) (lf 9150666024534118629430) (lf 3288719403) (lf 3288719403)) (node (lf 999917878626533526) (lf 138004682702958) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 7919616062) (lf 720658410730946582) (lf 7919616062) (lf 7919616062)) (node (lf 1035922479140667416) (lf 8781650087062056714310) (lf 1035922479140667416) (lf 1035922479140667416)))) (node (node (node (lf 9887797121271134814221) (lf 8855247889082935050268) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 35738356244527) (lf 8634103157169387765832) (lf 35738356244527) (lf 35738356244527)) (node (lf 9445746396616225063072) (lf 720650714149552136) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227993) (lf 855785095008075808) (lf 3227993) (lf 3227993))) (node (node (lf 10404368998033204142098) (lf 7527109346167288709164) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 57730333745223) (lf 1130485978969063432) (lf 57730333745223) (lf 57730333745223)) (node (lf 137454793089250) (lf 936830091722391564) (lf 137454793089250) (lf 137454793089250)) (node (lf 116560312827956) (lf 8191246172719034187814) (lf 116560312827956) (lf 116560312827956))) (node (node (lf 125356406571173) (lf 7379535399074901999670) (lf 125356406571173) (lf 125356406571173)) (node (lf 62128917192783) (lf 1130507970812559392) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 747678904554307604) (lf 1859795) (lf 1859795)) (node (lf 131955086458956) (lf 936857586492899398) (lf 131955086458956) (lf 131955086458956))) (node (node (lf 11216124826914795126800) (lf 9150503897146556252218) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12691900407449987481672) (lf 1130534361642156102) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178761) (lf 936849887629803542) (lf 3178761) (lf 3178761)) (lf 954863182198259736))) (node (node (node (lf 1543675923) (lf 900805692213428252) (lf 1543675923) (lf 1543675923)) (node (lf 4362584112) (lf 8486529206778466173004) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820260036) (lf 1071931485487185928) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 12482723864) (lf 7674737335355692335136) (lf 12482723864) (lf 12482723864))) (node (node (lf 120957017759892) (lf 8043735273822407524396) (lf 120957017759892) (lf 120957017759892)) (node (lf 119311039013063) (lf 137998775795724) (lf 119311039013063) (lf 119311039013063)) (node (lf 7584211047) (lf 114354578210828) (lf 7584211047) (lf 7584211047)) (node (lf 125356540198966) (lf 108863999754282) (lf 125356540198966) (lf 125356540198966))) (node (node (lf 12416508041) (lf 1080963973643763766) (lf 12416508041) (lf 12416508041)) (node (lf 131955422757064) (lf 1130522264866586662) (lf 131955422757064) (lf 131955422757064)) (node (lf 16712130743) (lf 7305631310497920057364) (lf 16712130743) (lf 16712130743)) (node (lf 126458870415456) (lf 882809985535868990) (lf 126458870415456) (lf 126458870415456))) (node (node (lf 3557179428) (lf 9150639005135377612858) (lf 3557179428) (lf 3557179428)) (node (lf 51683154083914) (lf 720650709317550088) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195157) (lf 936831192845123606) (lf 3195157) (lf 3195157)) (lf 136347495432216)))) (node (node (node (node (lf 548899) (lf 1117012562409111576) (lf 548899) (lf 548899)) (node (lf 105015642841239) (lf 1117015860944044096) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087631) (lf 6124994647185017716744) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 4966400026) (lf 3309863) (lf 3309863))) (node (node (lf 12080873621) (lf 8855419025868775440412) (lf 12080873621) (lf 12080873621)) (node (lf 97926681115941660810297348) (lf 8412724223781565628506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846502) (lf 8781505937789120135176) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 116558702215196) (lf 891813892295540772) (lf 116558702215196) (lf 116558702215196))) (node (node (lf 87045020344130017658339344) (lf 7379535397975390371892) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535388921925) (lf 1130494776001740822) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789796400) (lf 108856349114380) (lf 62129789796400) (lf 62129789796400)) (node (lf 1116994970222804999) (lf 891813893100847152) (lf 1116994970222804999) (lf 1116994970222804999))) (node (node (lf 10994736881380318601250) (lf 8855419040162426601526) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9003002018649834406036) (lf 1130517867491098672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105581) (lf 855765300040679444) (lf 2105581) (lf 2105581)) (node (lf 1008892084880637976) (lf 891820485338775620) (lf 1008892084880637976) (lf 1008892084880637976)))) (node (node (node (lf 79791760533807327459983364) (lf 7822194192156302082076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638576050203) (lf 8043735289215570313288) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490641) (lf 855758700152045576) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260743) (lf 1071965570347876378) (lf 3260743) (lf 3260743))) (node (node (lf 48930482233367) (lf 7379508371979579588652) (lf 48930482233367) (lf 48930482233367)) (node (lf 12027736546106405347334) (lf 9150639026026098540640) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13282196226605860028488) (lf 7969930263337716285448) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 119858310889516) (lf 792724798848761894) (lf 119858310889516) (lf 119858310889516))) (node (node (lf 1351717) (lf 8265096207105371308084) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 16845832218) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 114354578604044) (lf 811091) (lf 811091)) (node (lf 1008916274136809479) (lf 8781650074967428808752) (lf 1008916274136809479) (lf 1008916274136809479))) (node (node (lf 3154468903) (lf 981886979388473402) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568218308758) (lf 138001460576318) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17248952545) (lf 7010510428015306260502) (lf 17248952545) (lf 17248952545)) (node (lf 900818886352863256) (lf 130849266532426) (lf 900818886352863256) (lf 900818886352863256)))) (node (node (node (lf 647215) (lf 7527091322972686172188) (lf 647215) (lf 647215)) (node (lf 4362592287) (lf 8855473093253559795784) (lf 4362592287) (lf 4362592287)) (node (lf 7181492323) (lf 8191093033839028895752) (lf 7181492323) (lf 7181492323)) (node (lf 3309929) (lf 972878685319921696) (lf 3309929) (lf 3309929))) (node (node (lf 18143888236565) (lf 900814488306450476) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729796874309) (lf 1130494775062216712) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726093) (lf 82465117093900) (lf 15906726093) (lf 15906726093)) (node (lf 126455917625396) (lf 999890383050194982) (lf 126455917625396) (lf 126455917625396))) (node (node (lf 10846928735012479320070) (lf 8264979114614571089974) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843418129) (lf 1130525562998865952) (lf 62127843418129) (lf 62127843418129)) (node (lf 2040053) (lf 882786895388688404) (lf 2040053) (lf 2040053)) (node (lf 125358553464916) (lf 114361557975114) (lf 125358553464916) (lf 125358553464916))) (node (node (lf 1466419) (lf 8412697184591615311930) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 16845176906) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 855766397539041302) (lf 3293449) (lf 3293449)) (lf 1035927976698888216))) (node (node (node (lf 1812127763) (lf 1035913683047809052) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 9150621000632472748108) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820014244) (lf 855785093397463048) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 14227767320) (lf 87967910150176) (lf 14227767320) (lf 14227767320))) (node (node (lf 6375612447) (lf 8412697176895033917484) (lf 6375612447) (lf 6375612447)) (node (lf 114912455598217) (lf 137999849668620) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927759) (lf 855771894291628044) (lf 7449927759) (lf 7449927759)) (node (lf 1116992771199516679) (lf 891817184522125354) (lf 1116992771199516679) (lf 1116992771199516679))) (node (node (lf 12416589961) (lf 8265042165009354391606) (lf 12416589961) (lf 12416589961)) (node (lf 6107603027) (lf 138000520839210) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 8191075026037589147668) (lf 2039929) (lf 2039929)) (node (lf 126459138850916) (lf 891817184790626366) (lf 126459138850916) (lf 126459138850916))) (node (node (lf 99517816152213) (lf 1008916274136809536) (lf 99517816152213) (lf 99517816152213)) (node (lf 137453853434066) (lf 891787497707765768) (lf 137453853434066) (lf 137453853434066)) (node (lf 3293463) (lf 855771894291628058) (lf 3293463) (lf 3293463)) (lf 1026930672914726936)))) (node (node (node (node (lf 2483101701) (lf 1080987063388209176) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925158) (lf 1117018059967332416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 7231799291609604079624) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 96761989693466) (lf 3260715) (lf 3260715))) (node (node (lf 116560313417877) (lf 8634085118581622439964) (lf 116560313417877) (lf 116560313417877)) (node (lf 125908377247941) (lf 8855464095949909688410) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 7969876220142187741192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 126454307012636) (lf 855774094120435748) (lf 126454307012636) (lf 126454307012636))) (node (node (lf 1319068) (lf 1053941275965259828) (lf 1319068) (lf 1319068)) (node (lf 43985633099844) (lf 1130507970141470742) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507191877809) (lf 855780690384781324) (lf 132507191877809) (lf 132507191877809)) (node (lf 14227767360) (lf 7305766433879904206896) (lf 14227767360) (lf 14227767360))) (node (node (lf 24741897609229) (lf 9150593966940080570422) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564352151) (lf 1130534360165761072) (lf 14564352151) (lf 14564352151)) (node (lf 1941725) (lf 720658405899059222) (lf 1941725) (lf 1941725)) (node (lf 1080949679992307736) (lf 972886377069363270) (lf 1080949679992307736) (lf 1080949679992307736)))) (node (node (node (lf 24740957921293) (lf 810733699129049116) (lf 24740957921293) (lf 24740957921293)) (node (lf 34088820228122) (lf 8265123239698251857992) (lf 34088820228122) (lf 34088820228122)) (node (lf 123709890896033) (lf 936823494652674056) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195211) (lf 6979928090) (lf 3195211) (lf 3195211))) (node (node (lf 48930482233353) (lf 7822239236948668891180) (lf 48930482233353) (lf 48930482233353)) (node (lf 1646665) (lf 8855491123045232099428) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 81365605449740) (lf 58830516477995) (lf 58830516477995)) (node (lf 128654404042796) (lf 972878685722574886) (lf 128654404042796) (lf 128654404042796))) (node (node (lf 55528894275589) (lf 9150539922645040398388) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731147) (lf 138002668584986) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 675621309711040532) (lf 2056437) (lf 2056437)) (node (lf 131954818023496) (lf 972881985465417790) (lf 131954818023496) (lf 131954818023496))) (node (node (lf 7449468967) (lf 1080966172667019322) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 138001460822078) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 82468338483222) (lf 3195139) (lf 3195139)) (lf 1008905279020367896))) (node (node (node (lf 3288473613) (lf 8855256896282189807644) (lf 3288473613) (lf 3288473613)) (node (lf 4228341791) (lf 9150666034429723279432) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 747672309900558344) (lf 15772475619) (lf 15772475619)) (node (lf 3252619) (lf 855771895097180192) (lf 3252619) (lf 3252619))) (node (node (lf 17594132414484) (lf 1116987273641459756) (lf 17594132414484) (lf 17594132414484)) (node (lf 57729259970569) (lf 1130507969201946632) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177901) (lf 91262015455244) (lf 16175177901) (lf 16175177901)) (node (lf 102266795671606) (lf 8781587019075087368230) (lf 102266795671606) (lf 102266795671606))) (node (node (lf 88859811120685952352403462) (lf 9150422830154240180278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901283135817486237712) (lf 138001058660388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991351) (lf 972858889278275604) (lf 991351) (lf 991351)) (node (lf 136353669906516) (lf 130854232637514) (lf 136353669906516) (lf 136353669906516))) (node (node (lf 3557187603) (lf 9150566947541339553850) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930389) (lf 1130534362313244752) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 882787997316579350) (lf 3244301) (lf 3244301)) (lf 1116994970222805016))) (node (node (node (lf 1220629) (lf 7822320292945868685340) (lf 1220629) (lf 1220629)) (node (lf 6644392003) (lf 8855419056655101018196) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616103) (lf 936849886690279432) (lf 61029942616103) (lf 61029942616103)) (node (lf 15435874328) (lf 1071944679627227168) (lf 15435874328) (lf 15435874328))) (node (node (lf 4228112407) (lf 9150611975841031946284) (lf 4228112407) (lf 4228112407)) (node (lf 936859236700815496) (lf 138001997414412) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131957436268774) (lf 936836688792256524) (lf 131957436268774) (lf 131957436268774)) (node (lf 109963645616186) (lf 107757106135082) (lf 109963645616186) (lf 109963645616186))) (node (node (lf 101166882275464) (lf 8043699250522946633782) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698586323) (lf 16442277930) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284696) (lf 101165002211348) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 128658296356966) (lf 972881979022852158) (lf 128658296356966) (lf 128658296356966))) (node (node (lf 1098977826827436180) (lf 1117002666804314176) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853149) (lf 666607513386516488) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 936836688792256538) (lf 3277083) (lf 3277083)) (lf 1026932871938015256)))) (node (node (node (node (lf 4630618117) (lf 1080989262411497496) (lf 4630618117) (lf 4630618117)) (node (lf 9076653868811560468630) (lf 1080992560946430016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 7969669054559328321544) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 12348637210) (lf 3309873) (lf 3309873))) (node (node (lf 84022336846697872777953286) (lf 8855464061865049227292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125358554284229) (lf 9150621008329054142554) (lf 125358554284229) (lf 125358554284229)) (node (lf 66528037642343) (lf 7674737322161552801800) (lf 66528037642343) (lf 66528037642343)) (node (lf 98967589650476) (lf 936838887815856164) (lf 98967589650476) (lf 98967589650476))) (node (node (lf 15033704604) (lf 7822320306140008218676) (lf 15033704604) (lf 15033704604)) (node (lf 1062970472298815684) (lf 1130522263792844822) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1153054011731837104) (lf 12348637196) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 15435874368) (lf 882802288954474544) (lf 15435874368) (lf 15435874368))) (node (node (lf 11812577444) (lf 9150611981338590085174) (lf 11812577444) (lf 11812577444)) (node (lf 14564253847) (lf 16845832266) (lf 14564253847) (lf 14564253847)) (node (lf 7986733119) (lf 999881586956779542) (lf 7986733119) (lf 7986733119)) (node (lf 954857684640038936) (lf 936857581124190278) (lf 954857684640038936) (lf 954857684640038936)))) (node (node (node (lf 42334217805837) (lf 8043591149838238384156) (lf 42334217805837) (lf 42334217805837)) (node (lf 16778772667) (lf 8412724213885960978504) (lf 16778772667) (lf 16778772667)) (node (lf 141302345375905) (lf 7305631303900850290696) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178833) (lf 738678304785334304) (lf 3178833) (lf 3178833))) (node (node (lf 50029859676187) (lf 8855256905078282829868) (lf 50029859676187) (lf 50029859676187)) (node (lf 40136939708425) (lf 9150639029324633423974) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830449360938) (lf 855765297221763084) (lf 58830449360938) (lf 58830449360938)) (node (lf 102266661453876) (lf 8191210143922015158310) (lf 102266661453876) (lf 102266661453876))) (node (node (lf 12148121765) (lf 8855473082258443518004) (lf 12148121765) (lf 12148121765)) (node (lf 1712209) (lf 138004682096666) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7010438369321756573716) (lf 2023603) (lf 2023603)) (node (lf 123158993305676) (lf 107764488159300) (lf 123158993305676) (lf 123158993305676))) (node (node (lf 62126769446959) (lf 8486403096093294919738) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769417) (lf 1130517868967493702) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 8781442895090918227990) (lf 3293443) (lf 3293443)) (lf 1116991671687872536))) (node (node (node (lf 5435957257) (lf 8043618171436002656284) (lf 5435957257) (lf 5435957257)) (node (lf 1564858) (lf 8855419052257054507084) (lf 1564858) (lf 1564858)) (node (lf 57181383442500) (lf 891787497708011528) (lf 57181383442500) (lf 57181383442500)) (node (lf 10469212184) (lf 855771897110446112) (lf 10469212184) (lf 10469212184))) (node (node (lf 10738704532) (lf 8265042159511796252716) (lf 10738704532) (lf 10738704532)) (node (lf 57730333745161) (lf 1130522262853320712) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855504637150434525356) (lf 104457765601292) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 112162400469046) (lf 855780690384781354) (lf 112162400469046) (lf 112162400469046))) (node (node (lf 12416508069) (lf 1008906378532094006) (lf 12416508069) (lf 12416508069)) (node (lf 132506252353741) (lf 1130507971215212582) (lf 132506252353741) (lf 132506252353741)) (node (lf 974903) (lf 6493974571253223391252) (lf 974903) (lf 974903)) (node (lf 128657491050586) (lf 118759604682840) (lf 128657491050586) (lf 128657491050586))) (node (node (lf 12550840499) (lf 8634112156672061128762) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 138004682096744) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 999881586957172758) (lf 3244303) (lf 3244303)) (lf 125351036977176))) (node (node (node (lf 46731190542357) (lf 9150503880653881835548) (lf 46731190542357) (lf 46731190542357)) (node (lf 55530505150531) (lf 9150593983432754987092) (lf 55530505150531) (lf 55530505150531)) (node (lf 65427854647335) (lf 1071957875511640072) (lf 65427854647335) (lf 65427854647335)) (node (lf 16643981336) (lf 747687705076613156) (lf 16643981336) (lf 16643981336))) (node (node (lf 35736342749209) (lf 6863008549512073887796) (lf 35736342749209) (lf 35736342749209)) (node (lf 58829979623499) (lf 138003608223756) (lf 58829979623499) (lf 58829979623499)) (node (lf 16108085478) (lf 855774093314916364) (lf 16108085478) (lf 16108085478)) (node (lf 981886979388424199) (lf 1071965570347876394) (lf 981886979388424199) (lf 981886979388424199))) (node (node (lf 32438613270563) (lf 8412670160794827784246) (lf 32438613270563) (lf 32438613270563)) (node (lf 48384216547396) (lf 138003608223786) (lf 48384216547396) (lf 48384216547396)) (node (lf 1153058410180837560) (lf 855785094202769428) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 136355146301546) (lf 8191291221909447508030) (lf 136355146301546) (lf 136355146301546))) (node (node (lf 531458844581576742) (lf 1008922871206674496) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14832804045) (lf 828743704423596040) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 792723697592205338) (lf 3244321) (lf 3244321)) (lf 1008922871206674456))))))
set_option maxRecDepth 524288 in
private def p28500 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176c02848c384ca08bc46150f7a1ae06ac5b950f580a2404c2ed86590c3643345b9819316b143ce595812504ed43c619a8b34a02301441329011039143be1628358a1db08bc4e650eb866a2eba874d0e9036e06e45af50e996da06d45dc459b88fa416213ac2310b3609d2873c4b513a509de80d815084eb09d413b8534a1cb12d45b950e388ee2eda2f7c60f0c9617bc05250cb8496432a870c5830b0a257412989aea1bb008c86e50df845e0962019c0230065437600b802ca1b702b402d81a920514366011900ea1af06c40d38b86a1ab122c28050d3896a2f32868c1b91705433e2c385890a06147c2458b7517162d245d581b100ba433613281c8a0a310741ac502980464144325860f029e002c0029028a0a3008c2e785ef20a1403619e900c8c3f187c0aa50cb8b061614124894ca193008c05680a28c47194c31150c7866a2c6a862cb8703fa2c4a861c06f01e208bc0fe80c5013e41242fa46118c2226d2817c01100a240bc2db45e38bc60624860c64b0c3142fe59f822f170518ce3128632a17b192c2fc50bb8bba0142818c22f00a240c406245ff96de08bc5c3410f8bfe043a58fcb4d163d42e684285d6813f01bc04f50b7845e0622856d0ad00a142d61248266a167194c30b50b18316010430c864b0bb142be32585bea15b194c2f04b4d969a2c3405b8ac6969b02c40578aca963f2c7c5a680ad15bd42ae28b84fca0db0dbc1de83809fc3412430a4a198bc6014248bc0a903d1234e0e981e889f3245c27c88d28c2316042c28a19215507163088fe10389411e28489e4942704944edd06d202d234e2c4858103461ada27cc9172046276c598824913b62cc44698a190396151429c84f902b2085c5098b3c89f3160427c9047167d234e59889db0b0209244694a1984a616041248964942716042a0853702d2162423481630a72234c50981cb143e12648568a1893b716042c288cb039627944da902313b542b627e848e93b714dc2a085890b021614598824b12a62cbc0b48225167a11a44f384a513b542ae1258952922f245c2c085850e1542a60e4850309ed245e81189171661429e5d783371771245e59582530492245c5978169165a065457450a585ae00640184917964e2cbc29b85410b12160423489650442245c09a8a12a14707641298234a1432cac25a8b349f973f2c564509f8b06161c2c485811f8a427629384fca13701bc83d50998a8214e42c084930a01425e0d381a916b5425619a8b62a1270824053509183a6079a83cd079161603a4586508f80a240bc30950878cb21842576d08715da2bc2846c027202e055423e8b74a117014430f9016a113195c3055087833206545a945ff8bfe421632b85caa0ef009c83b5083896a2d8a840c33716c541ee012907aa0ff0194028507d88760472823c5811432139c823507b80a2177c2ddc5bb0bd6029283cc0eb01e22c92825c6132096071a55ec50708ee2af2576c19315d941de00a802ca0eb2d8c23e8bbc8bab196c2ea5013a026071a839cbbf07462f4a838caf707462bfa837c027024a4164836c18b20d71824834c65b0c25419e17480348c3f187c3055065804e4162831c5850b0213944ef5061866e0cec5de45c58c6601442e285e4a087177c02845b580a2176c2ef85b50b76171c31690430061417e02882ab0bbe417632b862ca0b7183c3258630a0b304940a8505788fa415613882b0a0a70cdc5c65051805a000c04f504f80820714826c5d52097196c30e50498cae17aa823c581143e13ac50d461f8cae177a2e0c5c10c3d411607880f51641410e00382aaa08319642f4500f805a014480785c6a07f194c2fb42078b0a081c12e5025a04a181a81ec0f1013d40ee32c8606a073196c2f950378cb218a281ac62d055140ce0638051206317cc817c65b0bb9408681085e2a05b01442ef85bb0bd60282815c5ed0ca61832814c09f005a409e2f490258cb2171a2f3c65b0bcd408e2c2825ea043053c80fc5c10c1d407622684b8a037183c02885c10bc540662c2820904b9405e092814ea02b0714809c0512023186c807c6590bb5403619a8bd0a017161c29c8537044a15e2804c38b0125401e2ae85a4a00b155c2b950038b021402800c5010a3d3ffe2a9829107fe0e327fec553079a15ea7fdc10508453fe606080d69fef155c2d34ff38aaa3fca7fac1bb04cd3fce0ee81f49fe3159c7f34fef8a9e16ac2bc45778a9e16ac2bb4fed8abe169a7f5c10b04d13fa608382689fcf153c2bb4fe58aa2119c2cb838c94db157c12581fe83df07bc0474a6994d229b424c84a514dd29b6538849b14d929a65358a69093e299a7f1cfe3195e0b0c6504fe39fbe32c41638c9e9fc3196430d42418b0a09027efc2d9058232927eec62f1fb7194c2f64fd98aca15da7ebc3fb06493f5629d854707510006003800105860aa41d683569fa7158c2be4fd1881210927e7c1f1012d3f361ef8fc51f950ca61fd83288aff0f6c2bf44378a9e15fa1d6c6290cb218fa1d3c3ad0a7a0e9a217c43f086e1662214c42f085216627e5cadb07c62b827e4c555028611ba7e3c2e105693f1621884149f870ba415a42ef85de00d27e0c4030b313efe17f83e6897b0bfc25e4fbd87f616627ddc55b0ae93ee62ba852d03cd3e1e0e085129ee3076412282329d7f3e1c7b8847d1d7d3ede1a5835114c9) (q (ReplayFast.packedGroup 6 0x447619d8583082a008c15482b1059211f48a7506397960a8c84c8bb922e645dc011812b0b06105420b8bcb054642645dc82c522e645d419d85390a82125c88e9062a2ef0a8c83a50638676418c1d6c2af075a0d628bac33b0546177c32b862d20ea0aba8b9c2c517960a8c84c8bb9067614e42a084970b0604ac20a8417004609c415486290c5a196432b863f0bbe0d648b8911d818601440db911ca2e3140c27389e18b0a418c4f04b67802609c418880430bae195c3168b66979704ac5e5916d80b6014c02f916ca2df07f425a8952a2db160c57d8fc515d545ae15185830a8214e42c085852132125c8b58fc516962d445a084b517b545ae5e48bd7096a433a8a5c583168a3f145c7513f8b062bec7e28b42a19f0a8c2a085390b02161489f8b649797452c11780f30256008c2c190cf21de45ac5de83a307322c6c5e5806f016202842f586570bea03148b690d517a20cc45e48fc51696034457c516d963606c48ac8b62a2d7452c867822f0b021614180870aa2cf160c2c08585177e2e2c7e28b4904ca26d289ac35f0a4d43be11782a306660cb483091351791433e8a581b101e604ac01180510bbe195c2f590ef219e457c5de83a3163601bc1cc80a101622f2a867d0ef229606c4079802300a2177c32b85eb0bb6196431f861b048604ac5919167178b160c20a84170b0213f42808bc5213e433a591c023178e2c8c1cc806f014202c45ec4bc58376160488d90d509fa140c1ac82dd1789459e095914b036203cc01180510bbe195c2f5822f161e04948b35073a0e62c728b4c023223d2c8e5e383a31645451e0799146a2cf090c2a285390b0a458c5e383a3043e2c8c0fe86d6a2c7008c890c581224143be8a581b101e6008c02885df0cae18b409584050b0643bc8af841522ca458c154516585920b145e5842b1791458e13983e6a2c3008c0038030a2bf08bc2c08585096a1c2a877d14b036203cc01180510bb6196431f822f0256160c2c0915f17a213f489a84150a062f2420b90eea2bf452c0d880f3004601442ef86570c5a177432d86130be604ac1818b6722a545761648bd8a2a7008c2c18581082a0aa415882c908e214045eb842b17b12d9e0118b66a29704ac8a6910922a606e4079812b004601442ef86570c5a17ac5bc8b13218b2dd41d18b1100de0e6405080b116f92c4e1388b1296cf0b141544b138046160c20a82a905920b148a54b0f80462d841d18b0f00de0e6405080b116cd028e01190c517222c4c05880a2a29f2d9c2158b64a0af06e4079802300a2177c32b862d16f22d6c82b8b750746453a82bc02320ad454e0958b83229b03cc01185830b02105420b915321aa13f45ba91570a0645345c086290c5a0b2c32c86570c7e177c1ac8051035644628a9c0f3229245548a9915707460e645ad8b7d1622456e058915983fa40a28abcb7506662de28aac1ab036a2d728a9c0f3004601442ef86570c5a45345ba915181e60e8c5ad914fa28e2c428a6c0230b022de413882b108e214028a5cb7b08562df28a4c0f30a8214e42c081bb09fa140424983a316f22d6c88c8b11036a0cac8a3c06f03fa41ea822c5870b1216042c2833f0a12148c27589e482574114095805315fd44fe24b8bdb88fa277a095d045179a44fc5ed904517ba0cdc01180f3037201442ee865b0c2604ac5bf5145831e002c0625143896614d2103cbb1040e2e82896c50b17bd44762c2825f16bd2ee68118bb8a20b004c022504597b60f8c5e885a1224d4066842861497b744b488e8bcd220a00ac2c0858509fa145c5c98bdb16fe450c0799045176a4064131821102ed450e0d3805d0b021404238802322822f0c86a8b69024a416413b860b0602195c30a818ea283017419985b4a25b44745e9858516fe4504079912ca28344745e6913d227f408c5da51398656008c1389138a27b160428084710656017c01181b100a217742ef865b0cae17cc309862d0c160c0c89d8bc321aa41645b4513b804644e616282aaa26f01740298af286af18fc1ab5129a1aa2ef288ed11d225144d62c084fd0a2e2e342c48585226944761f191050b1216042c2911d09fa145c5bc8b8d226b2be40d181950d4544ce57c81a322630654461511da23a06c41f180f5004616045e4805f065e01442ef86570c5a182c2808471225e2ef486a905916c544be1978023058a0aba892c00d055144168828585224a44b612f8bb4a257140c0e45105a20a44a61f191278b0a097c5d75125845e2dfa891c5410a7216042c282630a0208442495021a0420142882c22f22094486280911f88e209da88ec3e316f1446e2c084fd21aa2e2c28b8bbea2332dbc28b8b7aa22f2c8c5dc806f222b08bc0655113962e2c6c888c30321a1434e2d090d28bcb1794028412b845e12d41f2812b031d443e59083e31635443659183371635442e5ba90d5221104b609681b103662eac86a8bb8825b2dcc5ba90d5025944265bc83371705440e0969102a20f2ed41f18baea20b2de41f18b7ea2072dcc0d98bb8a20301442ed86590b8e00c287fc023015a028287ec2cb02c62e92095c59d0255428627c90a1167d434625a830a825b06c4868412b825a04ac29a50d58b024352181c1b1045e003400780cb0606063a2dac2cb004616d22e2c5c5055d426e84d8b10a1f708c429a5061a0c22f1c1998bd0a1f3) (ReplayFast.packedGroup 6 0x4ae2c0850108e202fc01185830b0a1c04095825500a12c3e13890d084eb12d48a7827513a52bde0658003006126f62ef86570c5a2c4c5bc462981e603d45da412b8bbe195c31685dd0cb617cc89c913b02562eba08ac58504be045230fc61f00a1081e0d79016822b081c08a8bb1017e12dc2cfcbb9175e160c2c090e50ebd12de2c090aa822b081c05f85830a8a14e42c080f3022a12dc20a8bcb082e167c83083a30732087c88690cb0c5242040fe84ed131918a6015858317ae2c8c5ec8fc50bd22d345a8865922f1167e1519060896f12dc8068bdd066e2f3225bc58109fa145c5e98335179104560798207017e008c25b8bcb21d201442ef86570c5a17ac2cf911d161e12dc10380f3004602fc5e590e900a2177c32b862d0bd6167c88e85db0cb217ec2c18415082e101401585450a72451c8398fc5085618a41d1821f161a2c7c86581148c532d245e080b70222034457b459f8b0610540118bd7164610ac8ae8bbe896f03cc10384b7017e160c2c085850b3e433c11790d313a5167e05f85830b0a2f1c5c144b78b0213f428b8b6516f606d4092916280e7274c06584b70b3e01d40398534840f2c6431483310656081c5e8462996322d7c4de80bf0046160c20a8207082e43a45dc91230b06150429c858105460b14828847d092e18a454d865909ca18fc1ac50758c562d8632d8636963326f405f8b1906620cac5e58bd0963303cc4de80bf00462f2c87480510bba177c32d86570be6184c31b862d0bd6414458c8b23161e0e8c8a3911320ad2c662c180bf179603cc01180510bbe195c31690510bb6196431f8415082e2d848a38b1907362f0416d8355177a0c4457b505180460b145df4bcb8b0616148a48bc7845e1c02580d125019526f605f802320ea2c044de8bb516be2eac07a8baf178e43a45dc80510bb6177432c865b0b8e18dc8a7800f22c20adc8284bc78b0214042388bb716e60b740d7916c96030cbc1958bcc937b41d44de90e916022f1c5b485a116d92f1e079802300a2177432d8637017e2f1c16d909716d62f2c07980bf0bba196c2f99117073e2f6284bc2b701e6008c0079051a23e0ad25e3c5dd0cb618dc2f980f3017e425c5b5822f019203345e38bcba1a243b25e3c11717952dae8678b8296032f0c2d08bc6937b02fc2c185810b0a426427e85010a0611c48288b0116d62d6c16e822f056626f2580c0f3017e008c0da80510bba196c31b916d05ba2f3c1828311160145b601180510bb619642e38031000a09da828c0f3004600348b68b6916d60b745ad905103620142828c0bf0bb6177432c865b0c7e17cc1ac9051018e105c5a080cd023145b600780f3004606d413b514fa1a22dca876c5a11799433e2d08b7ea12f176c32c85c722c141d601182a3065a0b1484c90e9212e2ed407a9074a12f0a8c84c90e9058a0cb401180f320eb01442ef86570c5a2efa5e5c33f0b0e162c22280bf0b0616145ee8b51170610748764bbf85460aa4157827120ea2f42095c0f3017e003413880cb045e2de205fc12b22da408c5df9097017e2f2c5d58b8721aa43dc853914e977f425c86780bf0b0604ac20a8bcb0056162c2c2886122f6098c1088bbf08562c7c33380e30182197a5dfc58b0b0e2efc1cc8446a2f706ec05f9097219e446c5e590a722f545e62fd8114a12f408c84b517781a2197a84bd09709c22f2c8539176a12f2f2c5dc902302562f2c2c18415219e45e405f841700562d7c5d58bb1170e45cc89383a31f8a425c5a680e9175e2c5c5b9914f060201bc09290ff0bd217b432c86530bf6185c08880c1031d45e62c585870b024264430839909fa145c22350cfa0462f2c05f90cf22f22ee4198917b825a453a8bcc58521aa097c5d550cf9796433c5dc8331204645de874914f817e04ac5e5802322472eac1d18399162e2ecc03780f1016240b2867cbcb040d427619f85438b0e16242c0909c840f0cfc2c585890b02426428082b320462bd41928bb7175e0c4416e8728817f04ac2c184151796008c10390cf017e150c5dc902306762e1c8b99127035a0b2407480b700a2176c2ef86590cae171c316802f000e0aa22a1c2a30b0604ac20a8bcb0a72161c2c485810a8613f4280914f08e2149c84f842b20f20eac8918b8721ae2edc8a08baea24f160c893517584e22f228b9cbb108562eca8b5c2a32131449e5d88fc5168d43f62c086290c621964325863f0c1e0d640a8850308e213da103c2a30b0604ac20a8bcb004614e42c28543017e433c4308207177241848a781b320f2014487e8baf224e2f2283cc58501d241e45a3821104c543f613880230bbe195c31690fd0551453e2c184150a7216142a18b7b16e6449e215826304220eaa103c58109fa145c10350cf9796449c5e580230256160c20a8417058a418c5dc832d0b02161413882a90c5218b432c86570c7e177c1aa831105fe433c02880c30e15433e0d98af0a0c70cb42c084fd0a02140c1d6c471075902fe1518bcb0256008c84c8bb90676418c8a7911d0c5a195c2ef805101d202fc5a588618b063f148118bb0817f2f2c151909917720cec831914f004604ac88e862d0cae177c02880bf018603a431486590ba6162c2c185810b0a45ac89f801300860bfc86788611f8a038a88ec33b0546160c20a8023223a09c483a9165055d453e0d981b716b5))) (q (q (ReplayFast.packedGroup 6 0x4ac11789d309da2f747e28b5104ca26ba095c073214e01360518073009a43544308bab06662eba026cb23014601cc026804f0256008c01585830b6a110c8758b5f176a2eac8938fc507460e6458b8b1f00de43fc2f485ed0cb2194c2e3860d005a416400c84711379110e2da8b230b36028c05f85830a8a14e42c2822f08863f1418189af043e09941d18b488887110c2c28583017e028c117859b00e62da44e8894d03fa029c59049d1845e161405f858316d20134027802303f6405c30789af0c9609942fc8b4f019218de0668116888716d4051822f0b0a02fc2c18073081a273419a9095080a2ef4221894d03fa029c8634443817e013402780230b16151429c858703f6087c80b839f0c1e110c32581170bf2033406445b5814601cc1998baf21de01ca2cfc1951191166e039812b017a167c2cd911a8b3f02f45c38073017e151429c859f17162e3419a8b930746087c181459f80e602f42cdc3331719028e03980a3221109d613290e0841701cc0958bd7066e2f220e4d053172d028e0398b7316f20cd48a68b7e80e7408c05f81c900e62c4c2cf407396e2028c0958b7304ea01cc05e90f7017e082c181d0cb21c1082e0fd820b21350726095827500e602f405190f70b020724430850121aa11c45d585b5176d07262c0850121aa11c45ba85b51701028e095827500e602fc01180a321d201442ed85dd0bbe196432d86570c3617cc31b860b0606166c0e48bb117562d7c5dc8baf20b24344238826f137b3f1c5d441c9817e43a42c185810b0a08bc4e981c921062db20e4c12b04ea02fc011901720b207ec0e480a7222d166e2cd8b728393160c2c0858509d6139c0e489d28b37028c05f8b8320ae16845e14303825609d401180a321d201442ef86570c160c0c4de822f16be166c5dc49bd817e160c2c2870086072dcc5ad80bf0256028c29c85410546125c13a802321d201442ef86570c160a8c2c185851706423423e825313a1028e0958275017a008c8b580a321ae01442ed86590b8e0c0c4308bab16be04948b48fc7175242945db45eb804601442ef86570c16176c32c861b0b02405c8b4824b21510c0e0958275004602f405190d700a2177c32b860b0bb6196430d8073017e16045b28bb1024a405c8b481fb09ee432c89540a396e6028c095827500e6008c0d580510bb6196430d8a9d1632140c8668b8116860b7c83e8b7c84eb03cc07491270c51028e0958b7a80e7408c05e80bf00462e1c0798073172e06e402885dd0cb617cc3098637171a44445b74073817a2e1c079812b00e6446c5b78aa105962e52039c0bd170e03cc05f80230b0616042c2915516ba01442ee85df0cb6195c2f985eb04ea2e2c5c680a316de17fc0398b9284eb02f45c380f3017e2dbc2ff8aa10196032416482bf00d203345c88b89160a04b61c58090825702f42c38589067e04ac293833106562c645e8412ba0460cfc05e85870b122bdc291812b017e008c2c18585025a440c18180f300a2177c32b85eb04ea14242d089d5178608bc5e2427595ee440c01180bf067e02f42c385890a4604b418180f300a2177432d86370c2617cc2ed86590b8e160c2c28274839309240e443038b0616045dc8b730a1226f213acbd1170642fc181827513aa0d2c182412d867e02f42c3858915ee148c05f812c81470e8c1cc80a2964702f42a14b198b0213f2095d02302550eb62728a9a82570cfc05e85870b122bdc29182c5017e008c2c1812d025603cc3148bb9082a1424580841707592c06284811495ef02f484e4aa1804602f486b80510bbe195c31685dd0cb617cc05f85ff16012a7601180510bbe195c30585dd0cb617cc2ed86590c36171c05f858116b62dcc8b6803108e2000c00284f70196053c2818245039126f65d784b5154109d605f802315ed04b62c185810b0a17fc5cb89d309ca275208ac5830b022a842758a9c817b02fc2c185810376045405e812d04ea442c88d8861177213b43af4861817e2c4a13ac12d05460ccc5e484b720c104b61968331065644a45e840bd822a02f409680f320f2408c4308628825b161412f8275017a04540dd80bf0046446c09680510bbe195c2f5859f179626f4589c5830b0a2f1a4decb830b422dca13ad023017a02fc011858304ea440c02885dd0bbe196c32b86370c5a2c645898bc1177e10544de916504e22c3c8a94b13817a2c4c13ac1bb0046160427e8501096e44642388bb122ea2f540d882cb20bd02f605f85830b0a09d407980f1204618a458b83a30e022eac57a8baf017a2d9a13ad023022a02fc011812b025a01442ed85df0cb2195c30d863f0bd609d4591859f179702fc2c1858517862f1c5e2c02321892f0e2c185810b0a2dfc5ee822f21ce2f32591d0d5178a2f0a13ac023022a04ac09680510bba196c31b80bf0b0616042c28b2316262dcc5dc8275175d2c8e08a80bf0b06161486a8bab178e2dd2095c0bf00460b140958b23220601442ee865b0c6e2c645e0c5df0cae18b42ee865b0c6e17cc05f8023177e0aa44de800d22292efe05f8bdd16fe2c3c5e64b23969a2c8c5da4b4d858a008c2c18415082e418a591cb7f227a2f32095c0bf004604ac88180510bba196c31b8b1316332dcc5dc8b0f175d2c4e05f85830b0a1c042d090be82570cfc05f858b0b0616240958af5064a2ebc12ac3110e79) (ReplayFast.packedGroup 6 0x167c56246e3845e160c7e28585172617861f18700888b160c7e2915501e62dbc5ad8b7f004e0cd41f1884f009a2b442c18fc516fe2bc402b80510bb617742f086590cb6194c2e985f30c92111408c84170821111602b80cd018e05b40018aed0081044e039915501e6160c2c08585088a2d6c5ae8b41045e099403086f3136a26bc18083e300a22da42ed84150cb2105c2fd811301a22bba222c073017e45542c18445082a105c371421f8746087a371c02701e6162c2c485810b0a068c0718977045e049441686e313562bac0ca805711960624180908e9357212c11786e30b1616242c0858504ca26d417f89ab05de0c9a425c04d0b0a2b2c8988ac4905b08bc026858515a62d1457980d1105a065c4258b5492ef03cc2c1858116de2bc45a180d100ae0994089887110d6180418090ac92931784028444580e60d562c585890b0a068c0718355045e111437183e3169e44c457f46e38b0616144d788c904ca065457544458b0616145a28af3172603441f1885e86ab160c5b78af116862dfc068826507c621aa05fc073017e2d6c1178b5d16b62d942c585890b0a068c1928aef0622065446340bf80e61b8c05f83550889238e195907e909705b45c243558b0610542168417080a009c8aa858b0b1216042c281a3064a238c1178355171e2bec0ca88cb11920bfc4634355804e03cc195835515e62bf40328051228e177c5738657109641c21aac32b004e03cc02c831100a2176c32c863f06aa0adc01a48e3a2aa03cc5b78af116f62df402b832b00a245442ef8b750cae212e13882c1206911162c585830b1216140d18325088a08bc42d884b171e2f4c0ca83e31191216e2c481a30b0616145798aff07c62324576816d109f151429c82170605212e2c185850622231c4e2819507c62e4a222c5890346160c2a285390b0a2dbc5788b7f16f60f8c18888e3138a2bb4129816d042e25da12ac32b00a201940318b44817f161c039858b0b06151429c8589064a038c12a8415088e0e6c10f80be84ab16240d1858b0b06161c2c28445109608bc12a83e310be27144e689af119200fc0838aea9097161c2c5844516de2bc45a18b7f16f60c44132841d13f11b8e8aa80f3009a2b3c56e8ad115a6009c032832b045e049402885dd0cb6184c0c4819515891b7e2c385890a3a2f5c5818bdf062229a22f6c4b50c21167601390c28417168457040bf8b1616242c2832501c6167411780bf0bda07f45b28b4104162bba2f6c585161a2c741058ae68b3b2dec5a18b5b15e22c4418880d103fa213a12ac58515fe2d3c5e9820b81a20c4442e40bf8b0616042c28953129a0bfc4a440738a8214e42c0858500e6082c85080f301e218a45d78b5f16e62ee458b83a3096a125c5d580bf08fa030c4ef420b84aa2cc407b80a304162c2a12ac0f301e218a458b820b87464262039c04d04160954850859d0dbe151429c821f00e616042c2822f0bda2d8c58d8bd1004e049403781fd12a613ac2f781568bdb151429c821f045e17b4371884b22be2db2425c1fd02de2c52371c22f0b0a1b5a36fc6e315ad18b6425824b10b517b602685810b0a2b3c563916f15c9167612a90a1041601cc0268ad116e62d6c588802700de07f405285ed0ca618340b58b53088704840a7422d845a0f942ce914284ab151429c820b043e162c2c484b704aa13e45988b3516522c2c59b81fd0c5a110a12ac4b70a8a14e4105821f0b16160c2c385890b021b7c84c850104aa10541cc82b3064a111c07e8a9b175e449c5db8af517660c4416c8728953716144e9c22f13a31b5c12586f484ab12dc2a28539043e162c2c18589064a27445d791071762095457a49d18b0616042c2822f0dae1c0438586fb221e0bfc0fe8b628dc705bc5cc46df896e151429c821f0b16160c2c4858116e62de45ad8b1103fa1bac371862d864a0bfc36f420b841618b485089d10a8a14e40b78217014d274602685830a8214e42c08585159e2b5c56d8ae5045e12d44e98fcb0746125c5ed8ad88c5b082c0268581213214041d189d10c5a2b224e8c2b3006918b602685830b0a3f2c5e38ad68bd72f240318b4a8b370134565806315b9082e0268ad102de2dc2039c073036206bc5af407384162dca026d023009a2cc4039859a82572e345b784b5172d01ce026862d025618b403985ea937b0d8429345eba2aa01345968b33165201742f583a307322c2c59c80f722b517ae0268b2b024a2cb402e80a3167643c42f54861885a0eaa316c073009a160c2c08b2d166a06ac2a1850108e22cf48a080ed01463f1459245b5a1ae43dc5b7407380e6166e02690a080e712dc0268b3700e612dc02684438b16160c2c48ae9064a095459a420b836a2d6a039c04d166212dc0268b37009a082c039812ba1aa2cca039c581096e01cc2808471025606c402684f90046162c2c4858516522cd4192832b05fe1bec12b90f28417160425b80730a0211c409581b1009a008c1968b4d014601442ef86570c5a44bc59d41c9a06e171a095c04d1655028e07d8b3a809b408c026805301462bd205fcb5f1772160c2a085390b02125c5d5847d1535028e2c18585017e2f1c026805315ea0134029805b00be44fc5b5804d014612dc89b40bda07218aa051c04d00e7017c0298afa809b408c03980bd017e160c2c085850146013480681c90416)) (q (ReplayFast.packedGroup 6 0x165c263823f0a8e0fbc4a6824912b9095612a8eb4847726344b283ef0492152c11d895284ab07f46e2422d8c4a18f2105d02300e505461ae831e825719642f841158cae196c302860b0c3a04ec0a881138932071a05fc011215e183a039c04d00e602fc5648167165d02fe039804d022602fc07e80730b06151429c85870b120454116822f0416059c0b081a1173e095c7e28527213e04ac160821904a90b062c385890b063f1429385390a820e8c2468ba7174241144f0412b8b0216145ca812b172e452c28289e484af08bc2c18585170a2e8c1f188c903262d5a105c22d045e045405f8073009a082c12b82c102be2b52160c04d15a6160c2c48585159a06842ff4257809a3f342a1420b809a2b4c56d85830b0e1624572820b1f8a148c350422d80e60134568816716e104560398165009a058c56a40bf817e01cc026811395ae059c5cc40bf817e044c2c380bf00e616242228115045a095c16082e902c2147c1b3858b0b120c0c19385ed02b23f1a160c073017e111408a82570b6a418411780f30a8214e40b38161091a0b0418083038b12068c2c28b9716a22bb4461425781e6161c2da858916de2e0c5a1833700c209940b0851f1702141c39190f4845b0454116832b066e2f5a116c0bf022a08b4117858b0b0616242c08585064a095c37f870905fe1be212bc073017e161c22281610a6e059c29c8579022a08b411780f30b6a0c0c12b81590bc617b48968ba08607150429b858908d2162c19286df060345c412b42558bda2e9a116c5870b12148c2c185810b0a2dbc5c18b4316f609942848a1f140608b44db411580e602fc22280f30b6a160486a8115067e13f4280850306aa0954117815902ce058418182c10602095e12b83e5168a015c57543e580c20154579430186660c048b342c180522e6a12bc0510bb619642e98257168a2d5457980d1003a065c020425795da404a12acb6f1686455c5ba80610052404208ac543017f01cc026811500e6013405f825500e6059412b427585660eaa12bc04d0b0216145728ad1096a08bc385425580e6013408a80730b02140423890d5096e03cc12a8b79179217ac5de8bcf036200a419682c30b89095607980730b02140423890d5096e05940268ad10b362b7456c8ae303620cac0148271043f0b0c82f411582ca2b5a05fc16515b5028e847818e80e7160c2c3858900e602fc5988b35165a455408a80a31f8a2cdc1958065043e148c5978b3f1652009c0268ac90a8214e40b68b27091e2cf4090847704ee095c4f0421f965a160c7e28b3700ca2ca40138b3122aa105420b842d1672087c47180f716160e8c59982c120c5087e2c18fc5166e0194195804d1592176c32c863f043d028e05f807316622cec05185a1167d028e5988b2f16522cb459d90f101460134564915502da2c9c12a805715d1095609083e4843f2cf428586f2822b02fc59a8073166245545968b25022a42845988b2909f2151429c825506660c04599821f04e9095612a85031631095603080ed004e404208ac073017e2cc45949155165a2c9403080ed004e2cec87880510bb6196430d90cd0a062c6459f8507167902fe03985830b0e162405f8baf16be2e1c08a80fd09662ee485382551f8a449c2918065092e177c5cc449797722d7c2a0853901e22c5c1d1849717562c0423e80c313c1177e0268ad702da2d6409081a9004e438c13b44b381fa2d7c5c3804d15ae160c12a9127082a10b45d984b316b205b45cc44b38b06105420b8065065606a40138121096603c458b83a3175609c416090fd055112ce0908065065606a41f2c027224109565af8629176a0cd41f18b99009a2b5c29b85410b1205b412a82ef175211b45ac8b870b0616245b981a1032623bc22e8bb684ab2e1c0268ad702da06a40138bb1170e01945ac8b730326216c8094115817e01cc5d78b4704aa429c5dc8b8700c203a45af81a9004e150429c85870b12160428f848f176e045423b8abd07ca09dc30f84b3024e157c29a411597722e1c2a085390b0e162428f848f176e141c08a425597322e1c5a38b5f004e213c12a833f0bbe0ccc5d5806101d2160c20a83a3082e45cc58b806f015e02842f486590bf604440688af48bbf2dcc03080e90352009c02885df00c206a4013804d10962b5a2efc5df0cae182c4164255970e2d1c03080e916be06a40138bb1065609542ed86590c7e216c5d8858b0b06161c20a8417088e0d641cc8bab05862eda42dc50b176d213e5a380e9176a0cd40268ad7170e018401381a900a2177c32b860b16e620b4425c16d21e920b60d480270b02140c27b847120b11bce08e84170de517b62c08585045e17b2379c035056e0d62371c3e50a691a8602685810b0a2b4456e822f096a411a105c04d041518464c5898f093226222ffc1931191178e2c08585025617fc308459f804e0542222c58903460134568884b15a502fe039915501e602fc5b18b79004e0494117811316f22e340268adb0b16160c2c4858503462be40ca805711920624309865b0bba01442078bcd1f8a2f24192832d118e2ef41a08315118a0b945dd411396962de45c685890b0a44ca05fc0730b0602fc0898fc5088a1b8c117807322aa03cc2c185890b0216140d1859f10b6065402b88c90d42232c1f1830116d2014409285e28b3f01342c185851f96) (ReplayFast.packedGroup 6 0x40a40558d790cae048474380b11e06049c09486591e0e033423d84791df6196c2fa80c707323c141f0c3e10a69196e82480a48cb3047c1e48fce8caf053c306c60d1fb60292180c1a90601087631f8125035201cc02881fb043a33940ca818b0c2a4224103421d824a06a410e818f031608bc0ca8d248cab0474329c42d08763c141978f008ca30a9c327c39f1df519362b682168c9706c411781250c93063c10ec6152112053a10ac2150a7e0872323c15520b60aaa31fc07300a207ec7038ebd1d523abc11781b11a0e065402b818d0c2e430431185d904b209947208eb50c7e315c00984b68c8701bc052463f9a0e015c75481951c0e05b408b8e7d019a048c291423b81f608ea0e2c1a70389148e0d8852284ef009c13b461f804e187a000c32d00010d560d883548c7b0cd482a46358a9e3f62314c0eb21fd189e07590da8c4b06bc837462185b63f7a2bfc54f0afd00c60118030805b008c016402f804600ba0a7c027029d0ab601482ac855700a415542a980520aa2158c02905610abe01482ae82a7009c0a94157804e055a0aac02702a9029601280a481430094050461d869a0c5a2c5c54f0b1516e632b85b88c33195c32346058cae1812309c65921f116ce32c85b28c1f196431a460b8c4a1942303c6250c99180e31286428c03192c32a45ff8c96193a2fec6530c9117ee32986008b6f196c2db45f98cb6189a2e1c65b0c0500462e180108b7f16fc00845bd8b7a00422dcc5b9002116de2db80108b6716cc008410f80b6008c0874259845e03cc0d882588bef008c074805d01660054067810e840f009c10345f380de009481e45f183e2023a2e2c0e90b8917be2b28ffc8bdb153c7e944698aa211a20fbc55503ed0e3e2a9838e898f160426343eb8b060faa1f6c58307d90fa62c183e888cf1544233446f8aa211ba235c55108d511b62a8846c8723154c1c8438d8aa60e321c9c553072513162c084c48993160426444c38b02130a0fac55503e907e62aa81f883e715540f945798a9e15e22bec54f0af915ee2a7857a847f161411f423d8b0a08f21f7c58307dd17ae2b185768bd3013456f45e3809a2b622efc04d15ad11460268ae2838b07140c5437380c203a409281a9004e01a405980cf002a41dc2e386590b6617c430380110b8a031c82c901708a20dcc11885dd8ac214d22edc4d90b31172e05b8110821f043c01645c580d2033c0624051814e01422ddc16d1d0d16d626e81a08b37100c070458b87a63f6208ac0270c2a04543094543832a347a29cc53901a2033c662453999ea034c6b4453782da3402291c22f031e186432585d906aa000c02045098316186432585d9096f18dc020448f832a064c680435581e608bc160c2c101890a9630085fd0ca6196c30b85f32289014602882a51d7a3c647788d2506aa110e74b816d1e690d560d48125032a062c309865b0c3a185432b860500ae007483781c7027612647bd42a5854a385c7578ee31b7a03cc117806f004e06d409281fd091d0a960d58443054a0d52259ce8702da3ba2152c1ab024a0a946ce8cd1045e063c30a86130cae196c302860b0c3a37140ca8057024a009c0b68dab003a41640e3813b09323782152c1fd024a009c0d582a519ca06544ed42a583fa049401381ab045e0a92221c1ab1d52381c6d88d0701e608bc0378195031a186432585f9018a0f9606680d1022e39021aace0f1b6e03cc0fe83551dd10c7e26e831e86ab01bc180c0270bde009c0b684431d0d027e079802703fa027a13dce7d02da3ad212bc06f01e2171c32c85e921fd08ee207907a80a309ec11d825706023abc7548c571c0e36c468381ab045e008c02e80f3002606540c686150c26186432b865b0c96172c2ee85d9008203340688e4100a23b3c08f842d08623b3476580b105b600ba028c05d004606ac2078050860307f41808d9c84af09ec1aa827b047603cc12b8eaf1d52315c6d88d07035608bc011806f032a0f940c6425781e6009c0da82571dc636f4117812500de123e0c783e58b76185212bc1b5004e095c1178125054b063c30a86570c16405a12bc1b501e636dc63090db00ba390c81480b101563c0c6bc82a504ae3c12152c1b5081e451a13dcebd1e3238947788c851b9e349401381a9024a0174078806f002606540c5906f0c2a184c30c84710cae196c32585b90b96177430e85d9002200c402881c7008a09ec15283451ece3dbc7e38f7484770f9411d83559c0e385c6728e0f004e06d40ca8a1284770f94079835501e606d411d8ee31b7a08bc092806f0607032c160c303031d095e216849701ba045a11dc1b501e608ec16084b700ba095c24790db205212cc72144b798c208bc11f8944858306d40798265091e01bc1608c611c86017481484b381623c0c216811c892f10541bc83ec858306d401380f3045e0b02247c1b5004e36dc668822f202e0654835818c888b13440d143e587ca381c0fe8d9c87cb03cc18083559d5e3aa46d88d07035608bc037819501960634181d0b30bed0c060798027036a07f46de8c1b1b6e334402e822f024a004c0ca818f0c2a184c30c86570cb6192c2e585dd0c3a17640188051038e011415b8503068a0c341b38dda84af06d401380f321be095c80b42c1a02e032c85e860e84af182c32b8620847708ec12b83eb12ba092411f894c84af)))) (q (q (q (ReplayFast.packedGroup 6 0x3c9c6de820907363ca407a88cb05810d1600980532161071606980690026014c09281af005a171c2e490870bce062c0c781970be9045677181af1a3205b408b8e8d019a065c25980591e4a00d41748f2b0c4a11ec790411380a209ec0d4850900c2044c7078ce5024a06540c58615210a424c6ce8115186a004c056802c822b01847078125035233940ca818b02da380400e81151c6d044e08981c51a220d14056898c868b004c06880e900c2043c01685c70256424c6db806f0c4e3dc4062425783a608ca0e2c1a9024a071400986a0838b0dcc662909319a202b42a18d0103e20184668806f038a00646948373198a02b469a825700660b7c8048d30838b02b42fb411380c207146888c6101a205b4089801d1d0d044e0d4816d1e0e3a1c09081990082175c2ec86052112170409d81130b3d071607480610352009c0928345091e14dc0e285f28a6f123c03081a9015202bc29b8bf1180a32ac0ca80d10966007c6268479192514de09280e900c206a401381c5838a0654068801f031641a485d8061032a04940d4818b21821764023865506860c5a247c12503521a845f881a9024a1a840e2c53700c204bc0e28103109d0d16030848f0be6424c668803501a205b41a245f3a126306a247c12500c206a42f986f302da00d4247884f05d218940688d2b08f634d22f9c06f01d22fc40ca80d103160b0411585f28de7049403081a902da123c32a86f301a212cc425850b1d411bce6978d01032619542858d348d43018406881952161142613d81a90d42383c6728df5024a065402b86f30a1230d2379c16d022e380406684b28d4309ec0d4802700a201746888e4300ae25dc63086a1131a194e07880ab016235e4781907d1a22004c78086530c26171c379803093570a7c26c8fd68ca72de4329832f023e3c1406e84968d4325dc63080570d4226368498db68d43004c01685c720821a824bbc057035205b408b8e87019a04840cc801d0082175c2ec86052112170409d859f038e1264783427b9c0e09ec754446580de11924a9c0ad212636f24a2c0a11fb616f210ec21d21b91bce16e8f068be7185412e904903f617ca23cc1f1201110b623d862486af184c1ab405d84f60494028824308f2017421686f291c700b40098d1e90b7049481d908711c510b623c827b00a2017409281a70a12216c68f8125004e424c08e8cd101e202c4698843b085a34bc699832f11df286480f90c111c7053c0c781fb119708ac12e485b824a142402e8d1f2126047466880f100de34d442d82df05ba34c421d8d2e8a1301740d3819500261422463c11d1187196408b463fa03e18fa42dc21d00651b7e81282068beb4244042454380ba069c0c985f488f309ec09280510486150c67a819500ae11e22a1c54300ca015c5f88d2f05de34a468f8125034e05b42478d010316008430a86050276117469a4543824a090c2a186df17e1150e42d803511863d3c17485430e131c2431248c38a86049432a850b1ea9216e0b68117019a213e1a28034909734bc2598e9e905b0cb473247239f5611ec7cb47099eaa11ec7a246ff882e047237cc4d103411bce67a86df832a11e2350c0f100de02821a2c125091e19540d3818b0c4a0d142598d35022a142c0108d2f05de34a232cc3fd01c9195e1ae85268cab069c825818a8ca33f6c050464f899e166231fc3391431186e103902b0be50d16750850b08f63a7c1748e9a84f70d14720806100a209ec62b8d07032a034400980410bae3ad4842802d015a424c6d8460d85ba3b422fbc02d0b8e410431445f58246005c0c59019005916ee20383e684f70d147208061034e341c0ca80d104f612ce00e8123216107160c9812303890d160288eb50486341c2598e7d212605b46d88c5701e20d1225bd02700590d16009802500ae06540d38117023a033402085d70ba6176484286130b8200b401881c701620d14766843b1d9512ce02b819501fa048c23cc26903891196016821d8b8e410405040898c0a1852028c07300a218fc0448e171dc63c6409281b102ab08bc094c1fb0c91022631f8089043a3bc47748d111c86099470780d102523a1c0aa8c610bee35e40f88301811e0836049840101c505566888e4304ca383c06885bb025306a402b801d0332413a044c07300a218fc10e8e0f1a220c0477881fb08f23184774801300ae03cc0d480270112182480f85d50b9e286401882b702523a1c2598043061a0d0478083650ca63c0c16f8f068253004c02b901f0b9e00c481d861b0c12170c2ea81a90242066409d9105038e0a141a583168113081410680130132015c0798b7701fa06a401381fb029e05540058129024e048474384b3011235e40f885f1012603741ba854d08ca410c8428031005a3c1c16f80b888cb0dd425b8191028e119432a838c896f11c400980570082175c2ec90850b8200c40e38651054e0d141c68efb1f8e3c02044c01300ae06a401384b72176410c2ea85e72072421402180c5018e00c401680b5212202241b7828306fd12de0098057096e171c2e4812b0bce03140639091011202141b780b50a6a3c0c23f864e896f00c40168651016a3c0a259c0cd01a617c46bc44798966015c0d4801d024206640a786090baa12da180cef1042a36dc0fd80f300de06a4180860d02a90c060fd8057035203cc037830118c2) (ReplayFast.packedGroup 6 0x12c02885430c4e081c0928117023a033421d84310c36371405381fb1e6a103c68f85170a4618de0c881cc840f06bc0928117023a033421d84310c3618dc05381fb040e103c28b81cd09fa1344247440f835e0494013822f01e6013c0c786150c2e422481f81570192103c2778fac8c3701bc058861a8c4f007c02885370c4d1a8622c854c8c4f1a8408b80cd1e6a049401380f3009e0d540378f4f0c4e371419783a31ea51a860d78117019a081c0d78125045e0d540c7806f0c2a42241a2863799a207140b48daa8c370d547bb420782d2081a301cddb065e377a2a1c051003e150c30d8c41186a31d40d7860317e110b667a8e3f1cde39940cb842c86e739bc7328e6d08f603d41b9461b803e05bc70f801f00a205bc0b5861a8c4f3cd47a78f45065a013a30dc1af1a3e392c74880d10389183603781fd04760c0a2fac051003e05bc01a82e9023a0d840e681910e11150e00f8051035e150c08b80cd17e20714626816918e9150e00f816f02d601440d78117019a347c0e28e90811306bc6928e971ef600740cb80890c4a117423d8f6705ca3dba160c16f1869081e69281c51d2d01460258e0700a2315c01182071c82016c05b80ad1d6a3b346d8909307363af476782c106720e7c76142c19c8203a4027800b0246186c051420780a2315c10380531a0d081e75a801f0096014462b8d07040e3b2c08b80cd0a863af484982c10239150e0d881c50a850b0621d8db101623b32103c05118ae007c6838117019a150c00981970082175c842860d0061028e0d89030809f06c411780a28097081c025804f18c204a60298d10813f07f404f902b029d013e00f82090097081c094805319ca081c094805300b6012c0278cf50bea349468f9093058233422fac125045e063c30a90492112027c1a28cd088870644238862484ab095479a4129803e110c29b8128854f0dd41c6425180aa347a10ecbf100aa3102094c01f009e081c0948c75009605ac3508d251d2e3dec02c801d032e02247ba845d05de3d9a094c125009605bc642821d045e04a4053421d824a321460d822f013e3f840c74207803e081c12882a71dd2383c8498db700de03c40b4821d1d0d0a9e1038ee9040e013c128801f1c1e0a9c778451b819a034408b8e42854f03cc0da91591b6e05a474385f502424374812814e854b07740f94251840e007c630820982de3ba2103c04f003e0a941038209035e216c2e388e2841305a40d7820921ba00b40098d00840f0a94027851b1c4a094415382070b8d0a9e3138ce484a30a9428d801f009e33940d78125054e062c0cb8e0102d2387a103c1af024a40ec843820704a2063a30dc539019a18dc2f8861b1a3d18de68080d11c7d146e152804f003e146c37f80f30c6d1bfe00f804f054a146c0d78125054e063c11786379a4a004c01685c720760d12153c1af004e18548349085211242ec016803320ca004c15b82a708e20ad46954605899e131a2fac1fb014d146e0d781250a36373c117818f0c2a4214016801319a1146e0d7851b205207f479a806f043a05a474b42a5809e007c15284430bea181460d909318e9181663a81af17e20b04620860381a207140b48c4c858318dc16045f58bea18140d7816f0c36180a31fc82d1cd1186e0688e4a8c0b06bc0b78117019a180e0e2816b1d2116ee07480f11b4516760d78125004e23ba160c1af024a03c403782c10456096c0fd861a854b007c1528443986a05bc70f42a5809e06bc0928027003e180c22183e50b3a18146428c41045e0d54152818f00ea044430b9069207e42ec2dd80c88c0b06bc0e2816b02de3a422cec1af024a033406885391882395c117818f0c2a18140b5808f1c7e079400e81970271110e0d781250c6e110c642822f0b3a063c60d86150c7e029a221c1af038a110c379c1af0d430494117818f0c2a42243508345868a029a350c16f04aa081a31fd0890689180e00f8bf10beb05bc68f451b81e603c46e743e581e603a472b404f803e381c754805118ae341c1f2804f1c82146c0d98ed301d2014c009802d0b8e17242e6812b0baa17ec0208111032205ec0e680c50192145c03a8ecb083a0f9a027c01f1c0e3aa40288c571a0e0f9402980130a36013c0d98ed3005a17242e885d50c0601040c881cd0a06145c765860d0dfe0d6228dc01f1d5201442fa8d068a33146c28c85988beb381c2fa8c568c4f004c01645f587ca014c0e28e7d02d23ad22f9c36506ce146421745c187fe16622a1c1691cf914de12f850984c212ce0f082408277135c0d2405180a23ad2044c1230316022409d448f89fe13f423cc457098d11961e583751ffd01460b7801f80a2007c7884373867209da1a2c1fb040d007e028801f1dd109ee22a84c680bb115c249401f80a2387c13d812503520dcc0ca818b2182176402b802700a2017407480d10d4228641a28047003e31d479f82ef1e9e0d0c32a437380a2347a08ac2070c7e3d12089c39f1e89014602881131d5e385c7718d19022a3914074805506e631b44a98013212611946de43739a323abc0d78e171c8a034402a81c502da3a320e2c1970965045677181251c2e06bc68c811518da014c00981c51afa424c6de80f108ca02c47938117019a0d140cb8e8d08f23c7c79581af05ae00c4104c85b0b8d071609281af00d2034c0e280b50156)) (q (ReplayFast.packedGroup 6 0x8d2477c36b0649238e2728e2891970de41f646e58dc20ed437248c781aa033c673485b86de0e02427c36f06fd212e6a680d519bd20b606780d1197d1c8e0698cf88e13102438046ff89d6401a379c1830465196e1998271056241d4185465587ea0faa329c3350c25192e25484a5149d192624f84a30936292231fc3fd079207161ba81c48bfb186c11485fd0c4d18de22684628c4f090412d462586220c3c66046238382099a30dc11d0187159406145f58896113c4cd408981120aa20e3c193031106de245815a831f03c403780c481870f442fa400f803a071a004c337096a06cc02c83110086174c843860f060e0c24004800f036e030c0c74041a172010230bc5b70b911836012902c8c07048c0cb81888bfb077c12d45f58b5a3f9a0e3c3110332011482681c68be714a42d145d98306139477a45d783c208f22e7c44b08c116ee09f81f28b3b0fe42cc454387f20e32291c4e50b49146e1c685158a8e119a244c4cb0b3111fe2d585988887134c293443d9fce14ec234443183a2079a216c4090845104e298845e881f077c1204237849208da1f2c29707250f8614a839186ea0e421cbc5af0b310dce2d78361088d0d560e8824b04010d161ba838e86831154261433b848608f2160c3f507d10aae14a8fe484f7155c2ba427387020966295857484a3042c213421d86ee0fa2109c08301b108260a181f2840f090c13441c5811a0e3a0dbc3370c25055e20180e282ab0fd41f6412982aa03c4094415582aa366c07c8e2682ab03dc07980fb1b3d04a607a80f31ba5045613882cb0556072401840a5804a18f47ee80a481bb115c2614089839200ba03ac4dd064d014622b84fc809f0994076810e80970de41f8841307d10126266827a803f064c0918654802f007c02580491d520824630804f1c8602dc0568ee91e0636dc1cd8f0521263bc40da805b1c1e03a4013839f1df60ce430985c700ea00c400b805080eb0b2c783404f9dd208246308129041231847078b7916ee344400980751b6e424c053851b1de207ec0da81691d0e04840a7804f0c12407c2ea85cf008600c418682b7068217cc78040758412318470788c71a22004c0138b7916ee02c478186530a36045c08e81b701ba10f478485990a2a073478381910082175c842843b00620b74780405182d23a1a027c027036a03cc810404980960144027804900b6017c0298cf51a5e347c67281af024a01d46689093014e05546924075816241f469840498092013c00f811500ea31d40278051003e05ac01a82e904a210b203ac16f043901260278049186a17d467280591c61012600f8051009214dc044404980a206bc092801f05820124053909302de07ec1aa8c8480930454027804900a217d460d853700de06bc0928c85045e07f403a818e822b013c00f81151e9e016468f408998ea05ac01a86f3011104560b78ca900b22fc203ac65b0c29013e028804b0a8607140278df5016e02b470f8e331b3a424c71280ed073638d40d78027073e38ac19c8a19203e0d12027c1c50a8601440d780270096007c03a804f02ae081c84980a71ea6392c21881fb073e03bc08a42078b7606bc10380b7015a37746ef885b0b3a174c19e83391bc6376428b82e7039a0d9c0c8830d220a3342103c5bb035e04946d18e6d016239ac2ce8373067a0b9c7388517056a110c0e64157891201342dd8157016e02b46ee82130b39055e6d1859d016239ac73783991cca0cec23d8e710c4a145c31b404f803e012c0288543038a01d410383e5035e009c02780a703f609cc05b908b02ae3ddc7bc839f06723dba0abc1af024a08bc0c786150c2e4224311815704b211c4081840f0a2e13fa027c3e5035e0494013861b045e013c0c790c10bb20e5c05b80ad1bba377c19e83391bc6376428b82e706ce3344186801301a2010a1cbc22f035e04946d1860d1cd9081e0e2801f009601442a1820700e90c0e28b805d89fe017427e4207835e049410380a7073607ec1d18273016e3ddc117818f0c2a4224391815684e706bc09283551cad081e1f2804d024a009c30d804f040e02dc0568ddd042710ac20a849707320fd46ec83690676145c6f14207824a06bc1178da300de02c41818e6b07be10ac20a407580ea01340d78125004e0f841039093014e3d4c7258f4f173a10c41078213072e03bc197839f0a9a28648218f450892430482e82c5055e11fc154818f04e643ea103c5bb040e02b4301859c840f081c2ce43e180ea0f84244d093073610c672580b71ea10f8603a85bb0b3a189c05b80ad1bba376c19684308477121c244854c80eb0f9402681af024a009c03a80a703f615b411d864b1eea395c5d68f79016e0cbc20e8f351eee28644a48205072e0e7c80f90c10bfa15347b78157031e1044224847f04620f821aac22f0c9108ee1f2839b074608ec0278e57016e3dda11dc63f016e3ea41968f9680eb0f940d78125004e186c117804f00ea180c03780ad03fa0c0c11d8e6c80eb04940d7861b045e063c30b903f07ca009c02784050a46189c0818355019201d41f346279cd2368c19680b11cca0e64735461b9cae02b46e74523835e0494013822f009e063c30b862304b207f46d18ddb016e0cb46ee843187323762103ce69065e39b20e2c051035e007c1038e1f022e03340b48ce5038a3802103c537003e) (ReplayFast.packedGroup 6 0x335e04188d299a3073c11e4ccf85262cc2662c453195532fe08380da997b112c24c845e996b056c0ba4cab8ac61232537c9130496240a527c4e509d6293a310ca6f0c411e1e04180810f0d32a62048ebe98f3041c211447f8a9e11fa526ca4d14a531d66bf8d890b423612621c8ab01062a32620c4e7200d30f609781ea8f1f0204041878e9827020c0f54be7828211ba5eec1050fbd2f6e6c18d61083a36125ecc083070d2f5e2538b3c97ab0d44213478382161e0a5e9c1cb0a4d2f461c08bcf8a6607a25dac44d097d028e07980a2972b126c5da4ad58aba2e52017c05f005d2b4e56a8ad28b97016c2e540a581f2029204fc1b5013d2e4e2a4823c96ff0cfc5bf45b7804e16da5bdc2cb16f52e0e5c98b829667139459949ab87f626aa065c0f501952cfe2a98b3e8c97126c32549bd8b5e26f232bc4d50cad2f360d890b6961f0ccc587463d805218f2574c3f915d108761f9821c8087006c021431f88060c7a575c3fb15d52f2e24c85ce8aff16b42bf4341899a0d02582c5ad16092b2e2c28aca97930f2c1534bc58b2e163c5e24bc7889e12fa5e2c3d508812f0e0f082168af70f5c2bd4b2f965e029a5e0c54909252efe22a84cd08d12ec60f3853306fd0ab613682ac8f170a2431b47898f161e241dc87988e472ec43918df8977b0fe41c74b8f894e12842558ab496ff0b143034a4d89ce13945264a6f94de3f8a310ca6f196218846594a6f971e2dfa1d1c56d0746086a528ca89051229ba522c499094e12945284649949619245224041802601025ddc121036a053a020c053008200b25c5c3fd0b5e2e2a5dcc56909192ede03780f1205d2ed62ac85729767074429a459f8c12167a306c0eb0c192ec606a80cf19d11836030860c975f03ac5d6c06701412eae21c84350b312ea60e0826a8c0f181c16882d71f3d2e9e0b484688bef019c059805b002a17da021c0d5008516de09285b6808701540214ba396fa0f725d0cc3d18860ae461f4b9f8ad2124a5bdc2c316f52e7615c8c9897370f2404846079f160b747c744118bca181c2084b998242053a5cbc1831ee12e562738480858f0b1c1698c9097072e0c7c682df1f1d2e0e16a8b8297270afc16582c91f2909de0928276972306bc3014b8f85920b2c1628fb0971b06bc83242bb994a0aec64c4b8b89ae16625c2cb8519412e2612d8c82970f39841628e62970b325c15e8cb297070b5c7d14b818a5a07a25bfcb7f05b60b747d14b7f9f3a0b7c7cf4b7d87fe0dd41c94b7b857a325224ac45308d1124624a853b09212dde009900e96eb0afc7a04b7396e637cc0698cf296e703540678ce287cb0dd41ff83e496e3155c2d14b4b82422d2a5b7c38b07b92db65b68bf917c203445fb4b6d96da2f9c0698c2696db03540678be496d72da4639409d8896117a04dc09d013640ba5b4c2c505a23cf25b3c4db0b312d96040838680a3124c028849496c7157427385a296bf31e40578c1296bb02a46094b5b96b602b40598d3c96b735840558da096b302b47284b57844e024a5aacb551db23b1c23a8eda96ab2d547d284771f4d2d5623d847d1f692d4e1258fec81c30fdc0704b51815a02cc6a04b4f880604625a6c453092500be2e6862f058a0aa4003802e969706a413b4b4984da0aec1544b478126023c200838c8c87115c26440cb87c6032a292c0f10c851486290858f0a492d1608182688f731ee442187910102220a421c07d010620023dcc7b9108601fc4984b43807e036a5a0c5590ae12cfe1ba856d0a990e0e14383830a5e118a59ec2871677113422f4b398a560e0259bc4610a5215ca599cb2d0a5e12e21bec52f06fa118a598c45308cd2cbe2b683a48827104c0f44b2d88120f9a594c4e3089e12e2593c4dd03452c961258268828b136c0a281a496470acc2494b21893e15ca4d5c9ab06412c7e29d856315e52c7604680e4963704d40cd4b1996021dfa58bc1991a152c562b285789627151c1d74b1187ee0faa586c5630af12c2e1a68420960b0f4421b4ad187f62b42581c3bd0cf12bae02484cf15d52c060ec8aff84a61bca57ec28908bd2bee269859895ef100c1924af58182428a579c4c70992132c27f4aef828611a2576c08103d12b4626a8ad095d70c9c192835b053d27864ed884b045e2782574c3d507192b9e0a0819e95bb074456e4ae583a207a2571c59703452b8603b80e484eb15a413a4adf85fe331256ec07d03d12b6e1fc83c906892b6609a909095af349c0cb8e9893c327844254ad5832e064c68b4ad399fe06547454ad186be0c92567c44d08c12b360c189db93b62b3406880d31ab92b364ed8cbd019e33b2565c26300e52926060803f1492336c0c98cd895930ed41394ac7876e216a1bbc3f306ed2b165628ac70cc6020c3374ac780fe01f43634ac58cbe1a0c040868e957b34dc65a80d11a712a8604181e8953b060c17f8e86953711340c182ff097d29a61b783b701020e02106c20d01bd292666a8dfd032a37fa509c12f21210dde1bb83ec93f3165c07149e193c207f469b8d9701aa333a4f2c0c11c3927866f48d4701aa335a4efc4d7034508e60c1823893b733646f580d51a91273612982490db104561998114938b076437949b5827e0692425c84b105b20b46b180d319dd08d60ec82349097212c6f7498d9bda337406a8d4a92ef15542cc495383a6))) (q (q (ReplayFast.packedGroup 6 0xa407885e5217608b483485d5060a06240608046800b12d40d68337062200240ca8007000a0c1c0c590c10c7500261888195096a06b40328337001201142e990870c1e063406083088b7b09bc01085bc9b97008c8804b4986722d22154c33304e20aa2034c06901d2031a2e5c41b01de172a6d2ceb703fa3cda63dc14702e5130e22b84c296b3372c5ac8c7a80cf01c40338380988f0afc7c94be7815602a462346178c2e00c25d7c1d9048a07fa5c9cb93098713442614629852a2cc2191c0a9175d0c862658da482a30ffc0a8409b89b62f9a044c025013500be19185970641000e056802f058a3f6c314800d0006022255bcab704d5414e0a08494a0a301f44694fc986de01fc1c04aef88a62bba763c4091fd92dbe2a884d3208a3f240a18ec708d208842a385410a9214ec1cb81f716de38dc1d5504f849216925c2cb83170941360b786208bc308bc2f0504b8492243a823d047077e0f0c33550478ce60f14398504589a639442a8820b072d40f681c85c88f8309243e050358ad6124a746c5010a3908de0c1823696bb060c0cd4b5b96b630ec5ae8bfe9a830bfc6a045858b0a0e5a743c19304cd34066808e8d032a3a1a58bcedd162e3a02818cad31dbe34340cc8e82a047125c1f54da589ea130a622c1df03e9307e6228c1f01663692622c0a90156311270cc5a71fda408a6fcce1904ca37e21aac55f06a940b612482688c9b0774326501986ca149a732d0191cc940ae1248946a05309240e986f2a04f280412489ca9d8f11a42a481f294633b1c3f583c314613b1e1de83b50fd939964dc825312d139867328e611d8e29fa4b2c96509d6258a812c08d03f10e5e1fe8396a04715744d050219e6e3c4e78982651c9d26b6124823292b726b4129895aa033092c1248956a02f28142048a0ea023047406f492984923102486c90104a62432492c92906922492513c3511476289a807c1410349403622a8fff89a2131a7fec2a105f10eae05383aa927f126c252893e9feb01dc0f54fe5806a05da7f1c49d15813f8615983cf05f13f7e1e78f8c9f4b0a247d24fdd87fa3f6604980e49fa70f3c1b94fcf879e0acc1ad82f49f9b15941e88fe69f9708945824fc58ac63ed62d683db1fcd3eb61258c409f57092c3114fa5850e28b27c5c49909c63e2a7d1c401071d0a46285901282a3135414881509e4b0dd409a81eb03ce01dc2988f2507253e7620080e49f2f0ec41a24f8f87960d127c6c2b305e93e2e567850f03263c1a7bfc4e519bd3ca62b28f28870702041c14f799b0a2a527bbc29d19b53dd61e683448be717cc25d4f6f8aca0f347f3431985fe0c627b3c10b164933761598cdc9ea70d342134f4f876e3d160408bd09e7f078411e8f358486188a797c3d30af93cae04081ea9e530f4c113857c9e4f103c7284f2584f2118a790c4e503823cba78fc07701cd3c1e22684ba9e0b0bfc80e4f03893a173a76cc08115c93b3e144884e9d9b10541d44ecb87ee232a763c3c11469248e1dd89229d7f042c3d04eb58b56162a235c14308d53abe085842293eb0d341a489f484a30d241284ea99bc21692750c56707a63a7e112857c9d3704bc2184e998382143a6f9c0ef1be53a4613c884e964715a45914273877a09ca5dcc2b317713a2e2b58b229cfb134c24a4e7189a611ba737c4090676169a736c10b04d5096612c837e9cd714ac1bf4e659cca3982734c3b507720ef43f64e65876e0eec5214e6395161bfc5444e6190321fc41d98806963b100458e8e50923b0d341a8891c891b13f42464e5d881213ac17f8fac9ca30474106441f9ca23dfc20f8e5c9ca3106c20c8e589c9704740714b3385fe2cca722c15f0af128ee1a68349147509461e082509c8313ac19d90069c7f134c23f4e3788a60ad266dc37519b530f603b8c3c9c6b0a5c1934ccf89b2333a719c53103cd14a627284b90a521692718c2430bad38ae0e085109c4b114c2354cdb879a0e3255bc19903d5294e1ba8cda948f294c25284ab148d294e55b84a914a5387e26c84669c3b029c1d74e178812169a707c4d508fd336e1e68cda9c0f10245a942a787620a9a700c279167537fe03b8ae497032e042ba4dfd8ad215326f9c061169537be0dd8ded8496099a6f4c54f0b0a07842b3854c9bc7098411e4de1848608fa6bec1bb1af9180630086309bbf0a241bf4ddd8ab215d26edc55d0b452f0e0ac8bc29bb304d47dc4dd386ba0c7a139c08104e5373e14483849b8b16841334dbd8a7e152424645098a1208fa1c1c3bb070536c61448bce8bbb07442ee4dab8a6212e26d1c2431fe9367e083826a9b3b2e9c2bc421b83c215ac10d4d898aca15da697c4530ad634ba6c2c5ab1ab1360e0f581e90a6614b41c2845d0ae535f607e826a9ae7041c08187b69ab3159c11285789a9706ec2904d49826a10c218cc289176a0c640cb878a9a8f04d40f54d41889e13ac25c4d3d86c214725e1c56b178534e60838b249a6704bc698c1bb03412d0624d8b409a5f05642494d2b81062b22694c12f03cd33366ac8d7301a233325e7cbcf0709349e1a483169a3f072c0d14b2f965e0e9a68cc10702062042685c105084d2f765ee886c9a0f0efc1e187ee8f2b041c3ca4cf9894a129c52a4cf385260c7a674c55b0ae5339e0dd826a99c702048364cdf8abe092c2d24cdd82b2124266dc5650749) (ReplayFast.packedGroup 6 0x18c2d68fc51fce0a7c2158c31014b00bc5bd80a480c730d41388333015e00a424b859107ea0fdc2c5836502320ac461b8c270c66018a07bc0af06ee01cc07b84970b220fd42c5823f06ca0a845bd86f681ef0ddc2b185ad1f8a0fc47f3829f07da10ac2a58b7b047a1bda057c0c3082900e605e85e3014e0284238803917e630e4632822f036202bc31590692072180c0c78c4f019a034c2f88c08815f32b41388333056100e607b856308e20ce401c8c3518c208bc0d880af05620abc13682b71926294c14f40af98c22fc419c80290c56417483490430c06015c626816918d900e6238863d0c5640e4057803917ca08bc03780ca815f18f43178fdb185601bc2928253015d00e6238863d20ba0ce407b8029036200e4821805700b230b461b816306061242050c47117da32146178c5b0142305401c8c8a814332145f68563014216b47e28ce11fce0a7c2158b7b190200bc052c3130e5102866428bed00e6125c20a859107ea0ddc2c583650542321c044cb7b06221ca201cc0f100de09c419983e3014a18f432d862b0c5e40e45b08fdb0196031c18280a1030a061c01c803d0111178e2b180730af2167e2c785910b5a16ac24784971956029c58942f982f206940e640bd8ac60894092401d88e201d400e85d70e2205643938249190a316c629833304e2415c5c6401d85f211c403a86f10e4e092c00e86d503a234a400e8c5b189223a411f819f03961c4405381630179007664282710666316c5f681e5056218ac31885c3203e2e34629815f02c63124569801d024604e217cc1ef0ad604920f7c6f10e4e092c637412582b2124c2a48216817b02f45f68c85185e30546298c4904e201bc0d78125003a167a05ec22f185230d4606833304e207f437386ed094e191a057cc2b18ca18f405e80ca813f1ae43be81830e1901d603a809f18e630cc62f8569015e1c4412f80c5845e320a057c2410a92077c249815f02c6312c0cf88e8813f30cc62f8c9d0bc6158c04f85790b1e16442d685ab08f2123c24b8ca70f3e0fac82f409f8ac6317c1138225015e058c0af809f18d6067c62581930cc102be2388c3318be31542498125171a15243049069015e312c0a3819104822f345c440af98be04946198bef032e2e445e6822b1711027e11280a71832089c62f816302be31ac0cf8c4b03261acc22e8c91018602bc08e8c3e80eb0314830905b00ea0be41138225014e056c60c8c55013e02bc61f811d15a20bec14e40af815202bc60190091941027e62f8125014e3064619809f03dd0be682d9063044a029c0ad82f90dcd418e82d8499044a029c0ad86ed05f3306462a81fd03df0984641407597de3274648831320c607bc22e8c4b044e05a40a38ae300e907be0f790650e660f4c17c5065893a12843b941ef97de3274648831320c600bc61984d506ba0c9c1fa840303de0b4c24e8b850d2a034483e8c3e83df30cc5f787330e5a1a2c22e80c101a6312c37b8c0303de0902831c741093a12643948eb50e8d41863ba849d09321ce43c082fb20c13cbe3a482a105fe0ddc3b142fb86c22b4417d8f2f05ed41863ba85e320c2125c20a83f506ee1d24150875705123242830cc330f3e1d8c1bc83eea0b730cc62f8c9d0bc6416c2bc858f0b2216b42d5848f092e0fac65384c50f3e417e25a875ea0b72c7c2b3850102b617f6653847718a903163bd80c50bfa3f362b2857c8bfb089438f82610dd2092c64140c58ede30cc62f83d30e6a129c3bc85ab1b0a056c3748c55171a182481c8c730cee029c60c81fd00de03c4641825b0bfa3f341158c3f0ece0414062493f89fa17ac280493b8092317c64e8ca7096a1dfc662877688ff135c23f407983ae01e40f442c1880a0b023d6c7ad0f8e020c3c249398936208a093c93f1272127c49d41218242049c0f350598486401a82bd05b056129fe44d808314fd415624f881e94f729ec1e18802a0a70ed41de8812a093222c0408848a02b01dc2ca85530aaa03945624faf876a0ef440b4f9b950a2a3424c8a88950f127c2528a8095072a0c24d8a868fff229424c88aa8fdb09e404687ff05120a1c3fa8dd30fd93e661228d3104cd3cce2268bb29d8b01dc4694ead8282136c2344d05845205c2002cec51d923ab40028d049e5f0a841ea829c9da7004c6e54ed183aa07a20d9c1b3035e069c7584ec3894a227275bc5530b060fcc2cc4eb3811e0d1274fc25303b208ca6f8c4db20a50c8622b83209aaf10041c942a584420a9269bcf3308f63aca323c47b036a191a680c19706261aaa018c0530061018e07680630bc933c6142845e99c316b41eb8fe69993330c7688f9908fa3eba661ccc31d8611d47694cc388f611dc7cd4ca39946034c0678cf09947338406a8df096bf2d7c6614bad9992355c0688d6c96bf359c0688d5091d31dd435e81350da922565af80b7015a37223d1c2ff1a011e7e65183e31939184e0da86128c1f34dc0568bf685df0bbc01a82f1088d119e26d84668c03159c74f45b7912a1e4c085886e89e711d4158860109e50cc619e83310841080e01280270405167e2db859e8343163c0d045d389ae068219bd04917590c262b28f2e831b089c0a181f30a7e15242bc858f08d1062e2a383ec808b01143d183b50f3d011e47588f5076e1eaa022c3c3077a23a2004c065065e4052003c2710666)) (q (ReplayFast.packedGroup 6 0x3aaa01dc039000e0074024803d0efe1dec06284d303961af405084690a920904388818303fa05940b7803a83fb317c23a850118cd028600e8007007a00e43bd80490efe05740b58501198613ac050847b194d07be2eb82430dfd031606381cc807b35646c2858f201e073201dcea308f63b9a01cc0071a5e0072003c01d0092001c01c803b02d6059473e80c48077114c75681cd007639f40ae803c818b13f4248403b839a39f40b485e303dd00e60fe825b003a001c06280490a0200ec01c893a83fb00740fe8007039a134c06282610bca08f42d5853f0a9236720fec0c70039031606280c789b6403a062c16b02de073426984690a9214ec6f18fef04b6056c37887270e221dec1228d3680c72dcc5af400784c2001a01ec5250c4d001e00e804903fa018c32e86f10efe1c9c11f80a70e2203141228c2f18b62fb46428c69182a06140c1818700ae0ccc13880f100de001c4a4902f05fe40fc01e80c68bcb1c9c378877b02b61824062824508f6314a031c01d03fa17942f1815b0e3e08fc37a80c508f6018c62945e5803a07f402485e30a0200ec2f285ab09a6147a01dc01d009214040ad803b0bf9179628087790dd21ddc272824b191d178e0248cc509fa134c2d5826280730074024803900761dda062cc5f018a30ca01dc47b0075098e22985630926391424a422d864e0ffc2018093158a2fec5fb822f180107f60fe822d0bc608fc1318acb0092163c2c885ad0b56068c24b84fd07d633140ad82490c4a179435886b519521aba312c09f0ef206bc3be45e5849207042ec8f1b0ed210243af45e3845a08fc56580490e16098c2c785910b5a16ac0d184970e0613f438686a307d61c2479042638b1600d2116c23f0dea012439086d903b22b9c57f86a483fb01243bf86f10e4e2b9c35e81fd02b6058473e8781047e0704388824503063b7a0fec6f10bca1dec2298b9e82533ac423d8f22803b0074094822d0eea1bc4131877b02b612640fe85e30bcb1c9c2f282450c1308fc38845e59a6e05b42f245e384b61e0420785e30be3277c0a345e3881e34120fec22d0eea098c3bd84990f02056c05386f102d6072c0b7872703fa34dc12d840f11d23a3c23d8e7883fb0914388840f11d236a40fe8e7884c708b42f1862704c61494207816702ca05840cf86bd11d23a04744819519f9178e37887270496178c0b281610bcb067c81886bc8bc712442708cde8a4b14fc5e044f381be1b9c34a89e10e0908b61168eb50069132635786610d3e1ab453486b0861732ec22e8cc0860b15947da8fe70b22408a116c56504590c0e27b8302845b2b2c11683050af2163c2c885ad091e131424b827707d60c0c1828579014e2b2c2d68591092e163c24784c516261232182c22d02de05b41138167033e00d4028805d1f6a0f6417982f1023a024c06f8ac5060a1ba457286ce860b00bc66483050c4a35d46bd8cc71a023642116cacb1fce029c2c885ad092e0e9a094c01d025236142b38d59044a163c2c385910b5a15f42478497098a0fac116827706070ac418183058e8212643a3430386061dac3be8e5d0ec10c0e24c87650ee22ccc3ad42b18ef21d9c3bb875d16661d0a13bc32505e623ba094c77502521e04136c4990ef615ac116c15900a104a600e8775025212c42658321098a131c3bd84e10a92127439c822d04ee09b2157c5090e2109de56889bd06c21d240b58165039605bc00b88e919fa0c44749426d8e4e19fc3b6810b205a0904388422d8e4e103c10f8710825300743bf872701d2175c3888249025208840ee85bb0d7a060c32681590ef614040d7c4eb1de904a62eb87110252051c0b589de825304ec35e88e903063a0a074c4b304bd02f626b8d1e80eb0c4c3a4406398a208bc614401d817a007407480750ef61c1c12f871f049232146c284ff00c61ddc6ac858f098901d607480bd003a01d423a8129093206bc3888727043f092480341af9b0a097c27f87250e1a092464741298eea1c1412f871d0492323c6c284fe81d312cc05ec01d00ea02f401d847b0ef603a40948777035e098411f41af84c600e2094c4c50b1e04a47f340e98dd2056c28084b115e6005c2a483330c4e08f438f8707049640b45f68c2f18b603a402a818f835e09da01dc15b18a230a401d850115e615243138c53047a274a07bc24b0dad00ee0ad8c5706662fa46148c510052028462c84750eee131426484d1099e152435a87430c4e03dc01f803b0146314a094c47b0ede162c1e68735053e0af42538c5d1926326c0d7833304e212d427940f7985201bc0538c0e81930f3414f40bd8a7614fc0ad8627047a00e457986eb0eee1c2c23d825318a500e6053815b0962140401c8063014211ec052c6e904a61c1a050cc51096a3162031cc5b096a323a01cc15b190a306c62b8cc303fa1ba200ec537003900de1c5829e803b11c403a8029003a02f405380a100c604a401c8c0d17c630446108c1b07c606c419c82710112307401b8b0f06160c1461284b1061a0c4c49f8c1705da0a7201bc1b107c608bc31d8639045a430481f85e50196032401b800b179902260148059043d018e05e80a7014201cc057837701ee018c5f58c61014a125c2c883f50b160d94150808918c502966308beb0ac616b47e28fe7053e10ac0528c5c80c702bc1bb856308e206c41178be5186a) (ReplayFast.packedGroup 6 0x3c26584c509c2087a007c7490efe116417f818316f234447808b3f062a0a8477b4005800a013401d800f003a00a4393803b081e097c01e412584420774104403d8076007411081dd0b760014026800f00521af43bd840f0e2200f4124812500921dfc2808183035d0496007877b000a00ac3ba8499093a1e0417d8738807b0014026803b001e0074014876d0cfe0474085803b081e0014026800f003a00a43888249007901d6721822f1be900f672b8e5519de0b2c1548013039200c2014c221031a35646c2858f0b2216b427f8497098a0fac181830911dd0076007803b081e056c12d801d0e221bd4383822701ee34da00ec03b001e0014015801d02721c9a00ec00f02b600ec20780a7000a00ac12d803d02721bc40ec8245024a01d433f8155005200720aac03b000a00ac0a181f10eea126424e87810e720bec08e80df105a1a7203ac6f10ac200ec207825b001e056c0538005005605d40bb8255025e050c09f81bb0eea1af422586e30ec614d41b6819d08c6055403a413982b6089c0ba8177027e07342d58b14807b00ec207825b001e056c002802b0ef61ba4113824502ea05dc0b2813f0d6a07340c185ab0eee2c7c2bc400f80760014026803d044e158c007857902b2167a050c0f704a61b6201ec4710076103c002802b0e2200f437880a1092236f409c86bd04b61c9c12286430efe060c0b2cd0d0026014c77881151ddd04e609f85bb0253058c0cf40a1800a00ac01d803d0de2103c388847103ca13840508191027e0514393825b033e06943ba82450396134426e87810efe129c09c8129030e3c1a09cc7751a4a33fc797845d1a4504a60298013006217242e181391d2a045474b40a1814e1bc438880230d7a096c393824501421e040e681c11c263b7c78b8d171e3236ec0bf817b066609c40298013176d02861908b18807b103c388822103ba05642dd903502ee05d435e8457037604bc5ae877e8077001401d8727007a001401d86d50252028425981cb02ca1c42050c03d000a00ec36a80a10ad605645a688e921220aba050c00500761af43bd80a1000a00ec094803d0eea23a40a381810efe132c26284e1043e1c4482c85d68303001401d86bd007a07bc38881831d0a11d4783417d802612bc018860b0ba10286002803b0ef601243bf844f007a12cc38881830142138425d4129807a001401d802300561e040d986bd039a07040fe877b09321dd4024877f09f6138c7968f231dca386c68d8129066609c40c1817d0302014c0098bb70e2236fc10885d683fb15ac0ac8b4d18f506ce002803b0f0200f4062826d0ee903160628ae683571b541339091037604bc0cf41659426067a079c48f098900f6002803b0daa1bc433f803d15ba1a7201ec005007600f410640af9c8e02b46e0403d8daa047413083fd047e03947628710807700f407980af0076186c106403b822e098401d40ed805606cc0b2403b811e029c01d80ed035606ce05580b31b2d06ae125866481db366c42580ab0cbd00ee01d8cb71aa635346a88d4500a6004c0d880ed05960ccc6e540af81e6029c01e802b015e065633486c1011e045c344807d02cb183c6a240f7849203da092ce2308f6380a079c03d009a159c6ac82251b0a03a425981250b1e16442d6848f092e13141f580f3032a059438387770492238a0cac7610e1a1dac20482491c4d059625084e71c2238a47178ceb1c7206c4127833300a63b4a079c7250e3e1c6c38c84e7081238f201ec03d015f186c06f809306ee02bc52940b58596181a01ec117011e00f456280b5014e02de1e68600816b0f340158165016a307a01ec08f01e6059405b86890c02029c3428261049600f205bcbad016202dc55e8d61044a029a0b2c65f0c02199413086690496212a079c08f01e6018c29c82cb02ca0f4c3354165859605941e9871282cb040c65c8d6100a6004c112811508e211ec0ad8d5a81e7023c34180f30d0e12cc572868481e708ac07980a704b6015a079c22501d235dc1178d7e80af00ec117803c8077276c6ae803b1a7500f64168d631a7e00ee056865e8073040c03e8d5e805311ec81680ad1b9900760118ea51c06340c75e8daf1d7639ec0918053002601bc16582710c2d003e2b18fef00a1001e26c822c800b00ec01c8007003a01240fe85671ab2402c1128d850b1e16442d6857d092e0fac259822d0562012457383eb045a00f41b4825f000a13ec0c68277032a059401484750372317c77e8ee11a1e3bec0b0850500b2003c74240299dca38446898eff1e123c2c0d580f300ae00a419982c30a160c441ab419584be0fac024809f094206cc2ae84e7032909de224847308d2058482d422d91de0a4c19341b380921a8c354803d04ee0a4c1164195846206cc67581951c3508c638081830ebd06ce12f81b30dea1c2c38184091e4106ce11782310dc63df207ac1830e020bfc37d403d8d6e1ae435886af16661aaa002c3eb09f605dc13b83690562330c01e81b3000a04a42f1802908f60ccc7058d091db63b5c02b819501ea0a422f1cec91c5e34b47d38fa1004e015c0ca80f5066a0a42002c03d198611dc23a80051c0900f601e847708ea3a9a0fec01d00762b9c01c80490efe1dec35e81fd0e22060c28080a083fb12cc003416598b6058481840a18e221c9c12f84eb04923bd201eceff08f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e0028747094a1d0200bc005032e003c07e80170146088c38a8747093e1d0c2298ead17521aaa111c049000a0bfc390877d093e1ddc135845303823ab435b40a3800a1c643b0849f0eba114c7568ba90d5d005e0248223023a045c1fe8005032e028c3be8017093e07a43bb81d102b21baa051c005032e08b45c083bd078a1d540518736845b00140cb819501fa15bc24f822d04d61c7c2298ead039a1a947888ee30452060c25986f4845b141c6d581e88447065c00780fd0cd219ec338866d0cf20bfc0f4826b0a62141c25c421f8cf601f434d42198e021bec17f870a84230bfc3554197832e04720cfc26b0d81065e0ca819704162b4408b821101da04ec0dd83fd001e03f47ec80e50aa601dc1cb84cb0a6e08fc10c819f043e1a7a0cfc26b0e321c7435286f50e4204d454e4197842206542f88211032a03f4002856f033e230c03b8197045212cc10f869f11a61a8a10fc21f0d8240b435f421f83d2074c0f581350e09086636288d30df5065e5688211118601dc0ca800f01fa05e401a8361137a148426584e1032e067c38c871d0e2a1c8435286c1026a1e8a0cbc1970d9a1b443648f050d89065e0cf81970d6e1abc3558f050d65065e58b82190326065c68a4219956e33f2108c117032a41120fec6690e321c5c0e4c3bd109d06ce002871d094a1c920cac00f022e04741fe80e5011a01dc00281950cd21c648368716832b003c08e811707fa039403b808d032a06be07e902c832b103c00286fd0cce41b43804187800a1c14252870c82730f0c13d4119893612943bc401d800a1ae425286b2801f3b2c0258118800b0014007801d0eda04e43b18187032a3b2c08c41958cfe0ddc3ab83b7033a037c0ca81050d3906761bb819c835719fc3b683770eae0edc393811d021606540cec1810121065606f8d6d00fe1a720c3c39507320fba0c0c3f701c504e600e800f02721a740bdc76d0cfe047472580df080201dc563875682730f7c00e867f001e1db40668105023210542048cfb1bf6034c06081391add059626e89b482731c44207808e81db072c0a340a3852a2f2202bc293005d00ee2c19022803b003c002801d056a3ad41e9858b0b1e161c2c884ff060a125c262803b08ca0dd41c68295060500ee002801d056a0f4c2c58587060a003c01c858f1d6a13fc2628309007608942848057034605a40d2405781222b1409c811b09920284118865f0d1e1a4c53486828077001400e8f29056900760078563003a00e42bc800f003a047406f80390c6a0f345ab40398b22392a00ec0050ac6003c00e8377079a0dd47f38ecd0b223acc07680a6803b001400e82250c020564074839f0429007600e8035000a158c2a7800f159600ec01c85ab0bd615e41ca822704c2015c1b284d50a3e121c2a6823f03c5015e22185270a42135c2458c7a8073029c048811b0ac60dac01c840f031a089c2bc858f08f20284347868b0d361a645eb86948073024401a8ac500ae00e46638d551ad62d448bb403985ba1c4c36187370cd61a2c285803880af2fdc5fc8be117fa301c068850b0d3500ee130800f0122158c00e803502ca2b14002817b0b5617ac2bc83950732058c0b483ef1cfa0a7c284811b0272029c051805709e600ec185417b801e02442b1801d006a05945628139014e2b2c08d80050a9e0734014823f03c605ec0b1816902fe18d41ca83990a9a0fbc05180571c6e00ec14f830b09e505fe2c781a482f717b427e839918e9059611385790b1e16ac17c8155827e0732076c56303ba088c0748219073e17b202bcd631ade35142f08d688077097c08d803b1a9a065407682490ccd00ee02b803a814730145fb8bf917c22fd46048c01066a0154068802500de028a09cc11b13b6357432f868902161a4a050c25f109602844e8403b81a21a1a00ec2b30009003e061800f003a00ec35e850915a21d24190877f0e22060c025876305fe1c44393825f04923bc2062c08f15b500ee00e8ad10e92003c190877f018a012c393876305fe0abc124803a818b007426b85af017b072c28f402989a211e200ec01d01d200a201dc4e1007640743ba403b828a06aa014c005001e007401487270bae00ec388404d89ba3f0201dc77f0f0213f427282491efa38a427285a907c6012c3b140298e4e1e0425884790c86134426784e1091612cc35e81cd0e92005c12f87110382092468b83111c55007600786f1003a00ec321401d8f02003c00282b30e72129c3ba8e371d5a1af439381cd03821c9c3bf86f10f0213f413084e504963c72007c77b001e00743c084990eea01243bf84e3005100f61218522805300a4378401d801e1bc400e84cb098a00ee270802999be1c9a00ecad10e921bc402587630ef61dfc17f872704c2140412584eb1ef9003e00780050ef60ad4151801d15a21d2405e86bd005212c40248af3099613143ba88e9089226f4270855d037612140ce846302920c4c00b4029817a1af4025876315a21d243bd877f05fe07bc3888183178d0076007804b0ec61dec3c084990eea01243bf84fb09c6157400e80c50d79007622786d5003a07bc388401d83a6060c11c86e31e11003e3bd8005056a103c0ee87110e4e08842dd86bd001e1e040e681c109321dd4024877f09f6060c2718ee4801f08840ee85bb0d7a103c388804b0ec61dec5688361024a) (ReplayFast.packedGroup 6 0xddc37e866700fe040c1108d6081ef067412d80f710950546002800f000206741bb865f0d1e0ef408a8fbb0d0904561108ff281431a244ed840f0dea028402481450e42060c35240a1881e1bd413881950d4a0c840c1872081131c8438c8715022a1bd2000c001011202840a8818504e2103c35287210e321c5438e8a9b0de906160078001011202840a8840f04e209cc0c286ab0d6e1abc33081970d4506160c282770421061639e86fb0cda061406081031bd509de01f823104ee19e438581030182334a118c6710462040c6764277807e2a6c17f8667020633d2139c6910d0e1a54346869915361a02138c4d7136908463ad87050cea1dc40cbc0c102060bfc6fa4115830604520cac0050e3a126c38f4151881e001426580f58642131427085570b4a001407a849b0e0a092438e40f58e0e092438f40a18112000400b800f000a023c366805709360c8436740898002005c00780490112023c02b40898112134c0248001001e103c0a280f501421a1c34686990d02060c17f81510d2612fc2978b2c82a3051434080490d32103c343818309a609cc01a868b18c20b7416b83168143103c00781510d561adc33086a305fe030459a8df5020a02843584151881e003c0a88185007e0654333870b05fe33d457c810501421c0a0cac00f0182060c27c8cd30cf204140508302830b1bec0c1874482a3103c08a86fb0cda03045958deb020a028439f4115807e344466c82ff01821c2a07ac40f0ce21a4439e86af007e08c46768af1020a1d64050c5af07f225da044c0490002005c007809100ae103c0a280890d221abc11889da8113003c00b80010122015c20780890cbe1a1c34686990d020bfc0c18d791c8602a46db8ee90442029a044c40f001e276c17d82a300b21d4c3a2870b0d6e01fc01f80c1196d016620780f50421015e36486830d8a1b4417f82fa8003005c00780050ade2b4426a80010cc61a0c04786cb07860ac402c86cd043e0f741ae805680b32b4400b86cb000a12a436181510d8e2b14564400189aa2b440028195064a00bc1ff827901220c14149800104aa0a44002849b055e0c8413b840f001e18dc09781f703ba0282000c195005e2b4426a832507fe0c141498091061a140c0078005011219c434887590e961d6c082807f05620bec24d8d6b19720b8c178805900c62fe40008114811300bc14982b709aa0c941ff809104f2103c568830d001e140c0cb82b113b60bec1718063066609c4154862b20ba2d843208307011219cc3a6835300fe0a5a044c00f000a213c33786fd0e9e3fec0828d0b0182061424d840b0112334a182c09104f2003c002856f208e0f741588691032f213c3474195800a2b441ae8197208e0cfc0ca866b1a161a2a0cac00515a20d740cb9047067e003c2b784a30952065434a8d0b0ce9065626a8ad1043e02441ee82b1032a1a5a158c7231759065e0028731094612a43b38765032b050c73e4017802e07940078005032e0ddc0ca80cd011e0bec15882a309aa087c0a88675095219aa158c19500fa001400b819703ca0334047800f05f60ac45c04303800a1da402483210eca126c3b342b186ee001415882a307862b6c3ac830305fe1cfa181c005060608e424d876906421d9a181c0491f2e0fe43b442a3800a19c433682ff0cf2012415142fb8a72088c6fa80d519c90ac61ff8f96832b065c0f2800f000a0654106808f0cbe0f0c56d8692832b005c00780050562065406f8fb91bba04bc73e86968563005c00782b1032a037a17cc3d506e5065603b81948563001434a8dd91f721a04136c12f0275065e0f2809304da003c06f8ac5000a065c12a81e903a607446c186fd09661b82157c677077a1d42151c6750642126c33b42979ad635540688cc684db065c002800f002e0794049804901be2b1413b826d0523197c1de868e84ef2c0c3a9426d8446276c02484b5199a07ac0978e7d0a01065e002800f032d088e29c8d52802f003c0028223002e065e0f2809301be2b145c04017801e001400b84ab093e088c1368197170209dc03e8723079619aa13bc68b0d2e0a545988597179109ce14a851515d109b61118005002e12940078675170201dc03e80df0d29088e0028017093e12ac25281e5001e088c04980df158a0954136866b0cee114c2b482b303d2124c0e881590cc909b602483bd07861d44395868f0ea61d342298ccf00963ab439d874b0d5a00fc56f42558cea0ef43a74223800a005c25281e5032e023c1118675078608e656d876484470ec47cb83f907c2411a10fc3ff1c69065e0f2800f0419005e0f2800f000a19ec00b819707861dac0e4c30115b5065e007819500ee037c10f41959702001200bc67b04e61d52007c005032a065c00b819f039219ec00782230e6e128c1e2877908a6387c13c829716ca1d52007c00f032e07243b0867b032a005c0cf80050ee612a439b846519c61d520e4c195032e005c0cf800f000a1294255849f039219d4399823908ca1d3a11cc27300090726111866b0e6a1cb42298e1f04f20a5c0e4872a8447136402b829306b62d3c193419f800a1b4c25284ab093e1b343618ccf0d9d005e0cb819501fa001400b86d3094a127c36686cf08a63ab434f86c10382067a00bc11d022e0ff45708197002e088a116c0050ec212943ad422383d2073c0e98241030d)) (q (ReplayFast.packedGroup 6 0x20443440bd8b5602f208cc119060601fc04187ba8607200c03e8932855f16bc15742fb944e28ec52f422384462e3c17d84a909462aca17dcb8f1576116c5c78fe285e30d3428642e389aa16bc7de42b18b5e1672157c581091108be79c8eed045e3882151c13f05490a5e14b807f0102211a14bc88900fa24d2149c293110201f4496429380fe020441f4291a0a629ea13bc4d709ba0d9a139c4990a1905de44a817684b713841a042559a96099a11cc4dd15ed08c604b8b5a843f018410f40f781ee092c12987d4845b145c0e642238c92192c5228a56843f06b4821421188aa11b20fec0ef0ca506ce0d89042833f0004665419790c20eba044ce61146239a4044419581223fca0c3c3bd078629e20c2c18512c2094c4d94185849609244a84181873a0e542a641779c9e30ec0588da082eb2e54409416f92be094c4d84047940221d4041891a808b011402341558ada0ea20a8ca511569051607681a481e303c432841198f262214040884481ef1f043e140df8b02132c05185ab0a9e10a42cc836507ea105206cc2490496253a06bc24b205503262d58f6e8147132c05185ab0a3a13d427084051bb61cd2051c4cb0b56149c06b80d9019216ac06b80a301be2dec07a8f93057e32c207ac2c51739037e2d584cb0a4e035c051816f01be3d6c15c8f4281bf0af41618f4081b3413421b40d787320e847f340a38002028c3108ca50c0e032602480c88147000426585ab0a4e05bc7a540a181062f3a04fc1071ff102261df874c80b30dd46fe4057811a3e7200ec17502aa05da00bc12f0549003e0a380ed13bd00160e58ae680030014007801700020074024805700b2022436486d30da2067424f80df0d9e1a0c22989db1d5a060c34f408980ae0074000800f000a02240ce80a30ec212ac24f872d0eba125471289f9052a0242044c01d028a0164115805700920004007800501be027c24f80a102862bbc2cb84d903ee152c1f686910d5e1c6439e803f0461016602b800f00b2103c38081810d0e061437a405980ae00740248001002e003c36486d106ee06740708ac50d06088c4ed84b509fa333202bc00f07be0164180805680b3016400e80490002003c002840f0e1a1c2c255849f0dee1c1c0a18ccf092a389437d89f9052a0bfc343809105f501661ef801d0092000400780050456022406f8057028a016404f81cd00ea12ac24f80a10286389414a87290d5229243454057801e037c00e80490002005c0cf805680b3003c04480df003a01240a28143054a016434c86810d122e5c3424059811208ac00e800f028a00140008049013e050c24f80a115de0a9412d845308d609e426c83df13b60bec42581fd00b2091437540a181be1a5c3bb8acd0d6902260008017001e001403b808901421b4c34d80e3011a0ff43aa8ac90ed50286044801d002e003c00284ab093e0284048809313f2038c1fe80a3092a11bc3a890531d21028e0a1801c8143028434186cf0d8627e431440a1811a1a2c34b8143052a3892044c0770456007406680c1011e02440a2807501b20224336803f0cc1022603a83df0092028404481450d4901d626c821e803b000400280f5081e061c07b822d0232129433d801d0d36030403a80770e4a028608180d680eb000407b822d01ea103c0c380050232129400e869b018219ec00781b3020626341348221048a1bb200ec0010232001425280f7045a03d403a800f13f2037c0718479136a0234201877d003a028418c80a28233000407b822d01ea003c00281190d2a037c03b808d0142095442d4119800a00043b986750232054403b81b3020609ac11c850b0786342a0a8c00101ea103c0c380f7045a19d47fc810303650466002800101ee08b433a80a104aa3f2207bc00101ea103c0c3800f000a0ddc0ce80df014206cc08c84a50d2a03dc33a4119833a037c33d80f70d3503d60008017000a1b4c25286cc813f037c34d809f13b502860028755094a1d3a03ac00500ea1dcc24f876e80eb04640024001801e001400080df033a01d4050875f00920c843ad849b0eb90286000800f0142038c1fe80750606037c046807701ea01240a840f58002003c05080e307fa01d4181840f01be023403b89f901ea05463a98ac70cf103d607a800480eb000400780a101c6100c1fe840f01be02340ce8077000a05441088075032a1c6438a871706321c720cac197032a060c17f8a9b1c8619d40858764832f065c39e407582a2000400780a101c6100c002827300ea09c4355407581be01dc0ce808d01c60ff40ca80df033a103c04680e30806084417f80e307fa037c04682770cde1d34085807504d109de046807706de0e041c28255077a01141da87ec84e709c435242118dfa199c38086fb0e0a0ef476741518002003c05080e307fa037c046840f033a01dc0a886fd0cce1c04563870282a3000400780a101c605141fe80df011a067403b81510d5e19843588ac70d590546000800f0142038c20183fd01be02340ce8077000a06540a881978cda1cec563873e832b1d2c564875882a3060c00782ff0002028406f89f9097e112423481f11dd10286007820d0003000405080170cc600141bb86c7077a09ea07bc103033a276c11581948143003c000819d081e02840a8811501ed06560ce807f1a8a08bc12f884a830b003c207819d01ee) (ReplayFast.packedGroup 6 0x199c12986708e0f029c5ad80f71096197a382c60b0e031f5c3e981d90dfb182c07b87ab0fae1bcc41446fb814a12740c246f79042341c40846f5a042145c3e146ed84ba047c07b8e5f08f63104375c5b70fc11ba65678bcb157d1b9e2728ab88dc72b0c5678aba80770fd401d46e1904a2a241db8aac890b121441546c785122a32028c56900a11ae647e8ac313d22c044d346b5814e065a359c8f7094e23f2316c50713b9122e4508a9913ba2bd44cf42df8d8e2692096c0b5025a188216cc2990d690b4e24580b3015a350a166c18101690b1e16686b305be0b4c16c8c9485772e145c182c70575167e35c8c22857f1e241dd83c51115067e2c0856908ae060424940d186c6167a031c06316da0afc651819f0c5a03446a7459f8532167a36cc4cb0a4d18b66b282bf1acd0b562c0862c859b1acc36c82d5059a32c236ccc9905b63e4a36bc8eb07761eaa2cfc6b30c160d8c2cf46b38d661b5c16782d119651b5e65782d71f611b3e52b8a2d069a290a366cbe718451ae66f382d11bad0d2e35c881706961fd2363c8a913ce2bd455146c59056129c41046bf949e293235cc34906a21fe235bc60b0fe113fe27f84c48d6b02d430746b39f2a3e4416e8c9681eb0c4c27b8fb2816b02d407a42bb97060aea352c6a50d660b741678c708d6731f41688f4287db139428642b987da0ae45ba8c768d63060c47546ad869229c215ccb69057231c2355c2b30ad2196c354c09103e91a6e189869a8d4b3d6c63b82d71e8107e604881f888bf0dfc297845e8d472ce42b843b5876a0f0c1de89fe88e7115423988d283170fdc0c5414589ae05140d14543850a150a1dac7d9076a1f7234fcb6f06ba33ca1d2c1030d2d0c0e3c383030fb10a5e1d285b4805b00b414b88048d3713dc7b04699822e3f4a2cec12f0b390e5e2aa83968d1b35cc346469790e6042c44c46938d2634645ee8a068007016c00146178b120692078c0230c2d01be03780f08d2b0a0c693469390da1e4408588928d1f2134082895e8d1b1e0c42042b189ae0ac2345cf73191a0afc7b54689850e0a143f9468789f6085a342c24b1e711a0e4ad824b01b210a44a5468190c6229c42b8b01106100be1b5802e8cf70ec413d467989fa3372336c4010cd919de49c881e86a70f2c1a9449f8cee127c76146779146126c44f46758a7a151c24640b19b8202c4637466f87960e422adc49b014915662ad855913310a4615082fc830f0a4424d81868c9316dc1344187830e1922336c08d1f1d19862b482b307960dd41d5465b8a960eaa185cb5304960c2a266c4dd099902d605a8b7b19220b3c64f465392c226443e6842912a1189e2d786268c9b0a4424f864c8ca31f8424f87e48c9b3ebc53e83c3100916de2db8103020e204a325c7910fee00fc3d2464990220ed4400464787e2166231ec3cb06ea2f247e38b2e8c770e7c29244a387920a7425144f9839613e231cc4011f1d18d60e090b48c63056422b8e8a85e31394178462f82062c92316c45700b118ae6ff8ada84a7094c7634629880a2c42313c4d5226918961e484a28c3716bc1af83fb088d071620081c48c1f1ce4305c001200918261fd85e08c0f035c4ac80d704a626a22fec107168517c65258d07147d0e961d2831e8bcb023408a45e385121fa22f0c4dd12ed17462da8d7d0b35167e52b8a2d0ad6167c52145c18382367a2cfc34d1f210c1e09a83068b3b13740d2457d9b0a25aa05ec4d701790306060803f19a915ae51a8fa51495150e14489ec8a7713442cc45398b5e34f229bc2bf1ccd14d667083d70a7a2ef2290c143177d09161228e871ee1146e0408bce8a2f36946e44515811a355c2a581f485f30fe417c40f581ea32c46238f9e8a270c4c7c440f596fe03d4652450b852a0f647f3858f0b22146a155c53b0a7a0f6415540d39f123dec25a8ef2819f033c06980d11ad5033e0cf80cf19ed141e4f484a7138514165238ab919f22b0a27dc40f04bd13e626b89bc89e7094c4db44e99b8209946dc44e380d240f400a44d9945229641438a66861f0c3c25c44cd8aa61702016c2970f2e020c3de4015802a016c059802c899300047ad43b387661324491892e87671ebc3db83b30f6513261e083b7123d12fe425869c895f18b4124825310990a4e14987fd01061ed2251c3750a85125e24b904900fe01f449b4497900e1e6404187be8923092c12488fe891f074c576448b9ae22f9c6d34489820640b2242cab1076e2a321eac3d51416225c081881488f7205c3f281070f2d11ce067902c88db0504738446b87360faa22ac24912a5110e1a8834b14b910a6085902c86e703ac86440f5858603d202cc55300b100c61fc83728027004c0184069819e01a21f0c3cb07c1102e7fb8e1887db2dac7a343d587aa0414085887087ab1e543f143a9837e13a428743a583760cfc28943a184ba3ce21cec55115f50e3e2008bc8871b158c24a815f16990e0608583b708450dce1eb838e86af129c7c34353856615a41ba83a48683158c7f3433589ce1432199c55116cd0cb624e844b19e10ac62a982b08147028c7464315826a173a189c313158213ac561431389ca139c55f40af815e31ba029c02300a62dda139c4e704e50c460818ff884231334108430b883609a2183ce3308c10c16143838680070cb4001417d85ae11740be430380fa))) (q (q (ReplayFast.packedGroup 6 0x182c07a404d806a013402b8058825b36d40558c5a822f0b4c3668c0a81a73e046468d8f1baa02ac1a540598006089c026840f0a4a14fc12e860b1cca16c41b1805903da045a02cc25d0006089c3058e650bbe0dd430780590892034c0fb812f027e137c2428eb708c20b64253868081a709743058e650bbe1554096823b01a514fe16a81ed053a0dd41c984798b2e11e2292c04d0006089c207825d0b6215541ff84ff0c1639942ef85e101c50bae14e82ea89ff0ffc32742eb86c60b1c27f404d8006089c2d8855501120f7406885e9081e0974307850708060134327860b05d6399435c84a70411141e04483dd0c1e097400e829f0e1113fe35b860b10f227dc4b98033164913062458b3b05bd12ae4558b451445111e0f682d4857b0af434541f984ba182c0fc42bd857a32041658f64857b0b5c15e8c82877b1fac2f187ee830b1bec1d38185050e02921dacad71de50296052809d03090e761c38524865312ac07b41f589ee182c12e81f485d30e6c10e40e38c16038a171c2df09162cf4174401d895e0e9c00e832885b312a428384a7134e2bd4552427593ba060c47b420987ba02247c241f59cca0ed20f9c4c10989007603f80f68007103c27f801d15a213fc00e820906c2000c1fe81f3028618fc5828555055e182c0fa82a11fbd082627f801d15a213fc58281f30286183c001860b1cca18fc12e829905f23cc20fac50101a507ce00184ff07fa00742d781f30a8a0e7429f8fef0aaa0abc3058e6505c6152c12e81f5079e029c06982750a0107d60f9853f1fde40943058299088d007620784ff160a00740fa84f70c16097433941f589fe2c14001820903ea02340f9814304ba00740008f391cca155c732817f074e03dc1de8570841300742a48af2832f00d465a40e389fa156a00ec40f09fe000c31f8b0507fa00742dd81f30412038c0e682d905663f940db819685b315a435a85470cea124c575816105423f8416c41978c86182c2ad401d800613fc2b48b05032e0acc01a801d036e190c30580d2832f152c1fe80a7032e038a069c00104ba1dfc73280d28ab709743bf86bd0e221e0473285d88a4b2a2c35889ca8a2b363460082d11b1511d623b84751d750dfe2018e4a85e70bcc47b437d870e0df41bf44ff8a4a000c01c8b14898313dc26084fe888f183c28a82f9088d149600185179c960fdc305817b82f61d8a289ce650b4913ee6468f81058a3dca263cc8f1eda0b447c144bf89ca2a321dac2230a250ca60c283a7076a0c1217cc2f906522a12246c4d11369121630582eb9cca0baa223c0011ed5107e305825d1cca00043bf84fd01a5102e22b860487e3277455d8a1712522ad21dcca8315190ed673283b9074d0b661b382d8874f256c124824b12950d6e3058313143a337c4d042eb93ba267c55c81d905d50ca6141828714d50be6142828714b50bce5808ab885d7277437988f685d31c2c47542539f6e1b3a0fcce65022f046c25f40af96820292001c117000602446224003815e000c2bf811704a604fc0fc425385d2094c00185550c161f5c3e9879903b21bf457a82af07e2203a174c0af022e000c12981f904ba0f3c053860b0d3239942cb80b102d626f2129c003022e02bc17c814304a603dc1e786ab05d20bac4158c4110490bae2ab82eb0ae6188c32842eb8cee4012174c7a718821ea2129c11705f2050c12e8003015e0f3c05386ab04a60ba430584f709f50ba61e786ab04ba0f3c05882e9080a102a174c3cf074e3f5417484c70b1e165c22040b181623cda129c1851cca2e54052417186b6133c1944003815e0c2420780af00060be40a18117027e047c12e817105d603dc38280a7090a1014223816b02c2094c37a83b5074e2064174841e84a70bcc36c85911196094a242c2ed076a3fb43e943b5830e0ed434286e485db09ec3e98b530fcd0bae0b882f904ba050c08b84ab0a4905c617c80af022e0acc22381610919000e2078002806704140818a0e80070be40a1848502e200cc175800280671bb40198825055b12644154033894a19da001c117015e1aac053848508e2097407b811f015e0acc00082b71ee6397c6468dd500b600cc00185c71f0240dc17682ad1ed5121617c825d0286045c08f844702d60584175855b014e12ac79c85170c9a1b8462084848a2f145c810868f1cb512ae7328683077a12aa2adc25d076212ac292c0011e7112ae2578e6502fe1a0c03f86a285d7045c05786ab05f2058408b80af05d6123629286a8888f097408f811701221c1a0b8c0f702e10be608b81f882e3097408f82f8822f103c08b80af028604bc330800102e10be63498e4682ff06142ad8e6482e3097479c81850b9e029208bc0af03e6152c29f84ab02e2197c1fc8ae902fe045c22382e107550bbe40c81070fcd05c60f985490a7e152c057865f07f22ba408b82f9039a05e40b882e505de056c2c784790919197e0f984ab0a7e152c05383771d9912ae1e580ae833b26845a98a1c815f00d4057417789561b12057c40f022e0974383819d014e02bc0bb80f70cce197c4f28670815f02bc12e811717361c1a385ca8b0de6272a384cf6919120b5c7c2464f8b02193a323c5830c8d19ce73284fb86263cea255c4ab0952207a057c11f081e13ec01a8707033a029c08f841504a602bc5ac89cd0e121c0a129c6650ce6) (ReplayFast.packedGroup 6 0x2bc732815f016a05dc08f818707ba0ba40cf821d080a0674176849d015500ce01980510216226a05ac0b506f20b020afc40f04ba000c11380af1cca05cc15a860f02be00a424e81751ee60b2401a8c8c836f00a42ae851282eb103c00182270c1e02bc0af817304ba399415a8175036e061a014c0291049061e08f8e5b1f0a014424e85b682eb000c113815f081e3994307811f04ba0f7472d80510b6e12740ba4185895215ca0bbc377011105d62078003044e183c12e8185041102be2078003044e183c0b98177030e02bc1df83c502e902be254840f02e60ad4001822704ba02bc7c281b783f2067e1c580350579061e07a8fbb0ca505de044827a82e70c8400e416784e200720b2cab914d62ad46a08a9882bf2aac4cf8a171c0e2a62096c85b070e0a245304129955620844cf8f67142d03d62f883c50ded016602c882081c7299443f8fe913f9034e37280d1830e33a202cc059068902d64cf8b53142d01463f3803310e9013608f869314962e845c382d10a6d0076026860b0006089c207825d1cca007427b831300023e2200ec40f009a007400182271be2038a026c521003b000c113801d00a2182c189804d1cca02d48038ac0816b0074028860b0006089c189804d04ba399427b80d1016a0d6a068c60b07e102d624c8f88814b28847c588d680a3103c00e8003044e014409f860b014a39942688c411446269c7cc89e8814b134450e89a11f32278a028c003044e103c00e860b1cca0344028855d0b4a310447e8a23134e27a45d7824508ee173a028ca1d158226847d588f8809b077c6f14029943a229431789a0803b0074014813f0566000c09480508053000c11380a50052013423c80e48123115c5dc406390ca1f5c5a289b8809b0074026856907960acc32d82d4809b0074207806309c2024420583b108ae000c113856905660f3c2498167016a09e40268e6504b20e9a026c27b0b4a39ac02640b585660da417b40918052115c00e80030ad20acc32d849302be07da031c45717720072014c029000607b42aa80630122059c0cf4091881602440468003003a089c1508fe10a2d018e2058091000607c422b801d00c6059c05a9067173d02d604682a11f19018e046829100c606dc7fe406382e608b4321404d91162614500862f100d007601a804d00c60ff407280630006089c046860f053e018c046801d081e09740c282b50579018e00e8003044e018c20781f480c700d40698063009a2b6c14f40638006089c30780d3003a013405a840f04ba0ad415d82bd0876018c25740d3806a00740ad800303e205cc24681cc8157363c6ea80a91cbd007601a804d003a1964055801d011a0a7a055c0ab0006089c014840f083d02ae055801d0cb20132055c0ab0006089c0f6824101c5034647b805907a902ae00e804d07fa039400e804d0156015c57583668157000c0f682270c1e115c2c085550599016650b824b133d007600e805902ca0a7200ec01d0006089c052c40f01c50076026801d0006111c56d4059809a189400ec60b009a000c113840f014a08ec02c829901a60c744da860f01a203d414c83fb04f2007412e80ab02ee3e12069c059053226ac02640ab82ee363c64684c1015611ac6ea405984760294207825d0006089c305860f003a177c02682bd00b203d4384839f01a610e421d82eb022e0be416b85050c5a18240968c0081a70af41138709073e016428a800101a504b63598183025908ee22b827704760294207825d0006089c305860f003a0134014860f00b20cfc2aa82bf0e1210e421d84350c9e0be417542bf8dae0eec5428a8d06ae280211dc457014a000c113860b081e00a4307801d04ba08ec13bc605053108ee15e8515058e0e7c02c80d302ef0d2c35940d38b3e02ac646405982ee01647b540a5881e097400182270c16183c00e85df009a15540f6829f014a034c16980d101ea1c2413b8baa81eb0afc1dd8a010912272a068c17701a1034e2aa8003044e0134305840f03da0294307825d003a0a7c15e85df05a6034c1d88439086a2eac1ca84df0476122c17184a701e9034e307825d003a1c24025860f057e122c16c80d301a10b4e00182270c16103c2aa804d03da0294307825d003a0a7c15e80770bbe0b1c16683b1090e131c169804b05be0c1425f40a58c1e097400e829f0ad201dc2ef845705de1534384836d057e029402c8385100d0d2e1a583d59576188c50b434b894e12aa1a2c8a1168a285a0dbc1b70c85024600181ed05aa0242177c581059a10d421c864f06cd0b3616682c685d7362c64080b31ca50b8e455882b151a3f2455242d38dce2aea11dc42b07d103d630586091196130424580f505be0a1c29684bf0b4903d630582e281a7029415f40d19052208402c8b3a814b0eec4c2862f140101664108287100d013601a8003044e01342aa80a500ae088c2d8808907ba034402c84030c9d02960018227009a088c07a840f04ba183c0fa823b05a60ec4052836301a609ec73240d389f60e7c06940a58c1e097408f8223174609e415a80a51b1e13ec6468e5f067e02cc349847b04e61baa169c60f068a0ffc1b182b50c4108ee2d88555047613fc1c58363016b0ad405a42a785de1e6211dc60b05d6047c11185b10aaa0ffc27f84f70626016473b82a70d2638041ea40f58006089c207850680b3)) (q (ReplayFast.packedGroup 6 0x22d20b9d04b1225028e26985ab014505be0d48b9882cf1a5c08283a5141905860008b3682bf139429485a907c611520a8c5411d59052601684e70231033e0678df7019e231c6aa41298ace04a20a1c44f097504fe2ae85a6827323ac0418832825b04d479541298b5a15ea092c32706c5024e0018092822b086c12f821482130eec5b240ff928612644a040a588b6136414480a481ef094c55886ad14ad038e2c0853a81b33c7c46940d39ee611f476040cd9a92233a062c44b0bb902d66f08fe8815f08f46d186f8807f00fc17f8d34815704d423040a5850a28ca04fc7f710020a0c3f740918d120ef2044c2ab0a1501861a9863c80b30334149405780060312028c5af0c8d007619f8420802f134c4de4003803a08840ee800302b215a434340038006005c1138b0506fe015c00b822700a1015e00b82270aca3fbc582800307fe17bc232858f11dd01361ec8600802f103c001801708060134725800309aa0e5c1af85af20061472026c60b009a0074152812f0546049405280010dc61ba402b404d802e0134048800280af277447b8ab903822d72026c057002f007402680170442000c05582a4809b000c00b860b06ee2b443bd87110e4e1d8c3b6855d0492385a00bc0af009a007415181dd0c160c4c27b800308ca01d41118bdf1e1a2cfc07b8449002d013600e82210006133c028858103ba07cc59f4003881e0184001804d00b22c1401c8d5880b30164030800305460134152812f022a01dc09285e503ba182c04480d3013e0ec405a8ecb025a0592069c12f07fa012c1e780ff01c616bc1b0827908820bd417e8161074502d68138e628113042414c80e300960f74044839d1df1027e30581ab02f5016602680610c160164001856d1c9600e41fb857902f5016602680610c16155431f83fd160a0abc0018125022a0a9403b812f01fd01362078061000606541bb804c80a30654001404d815e0184001860b009a0f2c30080d2809b0184026818d0bde16447bb404d809a018400182a30c163fcc03b812502ca04a405a805101b2016409f844b0272127404f413f93c622947fc8a9e827329545168d41147904a627b831304460294251811f01b2016473b404d80c2000c15181dd0c161604290812909462cfc03b8449053a0ad4000841506ca00d4529804d0e72027c028410985f215aa071c0e302c903fe1f880ff02a22f2c084412980c23fcc001409f99e2299443f89c7013e2982069c0d31fe504263638a7081ff118c297844b070a2a2207bc275157103d614e839281a701dc06940e388c618dc2258abe81b31f9c3d587fb0f3217f440c40a59446285c0528a1c80a3014446b40d38d3a19fc388872706221d8a028c87513fa01445a14017802e1182068c03508a102d61fc8699094502be00e8061032902ae055815d0c4e0dfc0ca40ab83ba15b4343409195d60dfa039c14900df112c241406389ce3a62030c221003b059c0018227081e00743058e6504ba050c00083b50d790166085810311350076001840f003a089c00fc60b1cc9007600e82710006089c207860b00b2007c12e801d0aaa01bc03180cd07fa0abc03984d500c225ec3778957133e23044d2826901fe04240c182671e0e1bcc5da81bd09da076c17f9033046d018600e8003003e018c113860b07fa1554157806f00b2140c04882f304d203fc08481d90abe099c2d285a7035a0cf45d782031d3e063c030901281230074001840f04ba007c031807309aa089c30583fd0aaa0abc0378059082e279c4ee88cd138e09a407f810901221c3c4f3855f04ce16942d381bd09da1042048c3190c7e272a039c073072d018e03780590006089c3058063168a2162031c06f00b2000c113840f0c1600740488063168a22a44e288328123089c1908091168a20cc4508061114902465a2886480df000c113860b081e016400e87010fae1f4c41087ab0642018441240598006089c014c60b0e4d007e0148003044e103c00f860b1cca007402c8aaf13b2265c4e288f5027e135c7cc40598052000c113840f0c1639947f58003044e00ee305867e8053000c113840f003e182c00e8a21005209c446b40299cca25a44e289b8803f00741388003044e103c00f802901b205ba014ce65027203da00fc01f0006089c207801d005201641d881c50112011409480af01221b8401d89d900c2283a01dc30b0075016600182270052103c00f801d064201644ec8997141e2aac55688f500c3112c2af85a5175e09140694059807602bc02c81d90abe09a42d28267021604340808331035a19f44a4820100de08d202ccfeb0fad00ee4b4855f1c2e281431485a68053007c0018227003a09ec1d881c501121b9404880d0803f12c40018227081e097400e8503007602ac732805900c602bc0ec8233064200a4225856103fe02d4134826700c2007c2d280d388ee118205ac11f00a2169423b8e5e815f25a43e98feb132d02ae0558557015e05fc2b940af8aae097413d80af0ae6126c3248a0902721f82057c11f0d2633bc32583c311e6224c01f8a62815702ac048c4f5012102ae3078321015639940718059065a00a2055c5570c1e061407a8574807700ec001822702e600740558465015e103c194835d005215740db85a709c2095480b40af82e602ac23280d304f502ae0b9840f04ba000c113860f056a) (ReplayFast.packedGroup 6 0x234c333404b814e02c201fc08d0072004c01f8b6f028900fe1c583c90802004c01f805709ba012a02bc3c90072004c33d80f700021dfc1f687808097049418f40398072161c7b740398802012c2d680388067182c019404b899a004c1998f768027003c330805d00ae0a542328061002601d4305804b02c9004e009806105620174007822900ae0f2c1bd805f00eb004c158803e80bf105c15b860b0d360c4c27b877b078e191430c90370c823d5c1548f4d05c20b947b18f5d18fe126402f832b06b101860018057052a0514305806100ba000c02b829504f2003c3bd8075197a269c04e80ff15c901d665e86d280c3017402b829500060f2c007837500c224f4410899f03a207a403b807d1f462282030c0610ab22aa45908aa680c315642ba83c3041215ca02ec0030186162c2c882d31f1d015e001808e807f134407940139596003e105803f024e004c063805d0ada0dd42a986a100ae19b4007867880af154c0938013018e00fc2b683750d420ddc1a98057082900fe01f805d018e004c093856d06ea154c3508001174a05b4228403f80c200fc26684dd07fe154c19281a30a3223bc56d843f00060c0201fc375018e128c14e803f0726392c0fc403f80ba165c01f801302b215b4074821680c30004068405d818e004c093856d06ea154c02e84590c2e153202ec061056601d433680c70ada051466e815900b901d603081f91f1e165c0d24061818e01841ba81a50b2e137407a40618006031c0d284dd09460b4a009c5490026119c00981dd00ea0184047c66f071e023a03ac013054d018603081dd041a01d40ee808e80eb004c312806103ba073c1ba8d5707222df41c983b10b2e069409780cf1a3e0d8c13d80f700ea00cc0b68e4c819f1ccc0b081f280eb004c1ba83930b2e0694352803f82d2068a009c06103ba072406380cf03ba00fc03a806100020a741b4820d011e3e3c2cb8ae3034a05ac0b4815d0025033e09d814103ba051203ac46507fe137403a80cf034900fe03081dd024e0ec41e583cd07160e2407383770236055401f83e5019f23bc07681a2807f0e241d883cb079a01841c580e706ee049c08d81551a3e01841c5838901ce0ddc1d883cb079a049c08d812f04f20d8c0f081dd04f603dc067803f0439055609781dd039e137426b827b01ee00cc21382d4823709e40d2813b09ba0b2430580f7019e21fc01fc89b115600fc30e4061823615140aa84cd0aa618941fc82790b320ccc26b829d00c2101409384fd06ee00040268cdd041e08140e3406187f201845e2420f8efa1d1c3b08d410ef108165b88b6309ca1dda0aac1e103ba049c1ba811b07922b6c025843f08660554047820f040a08e410c411b963a046a0f9c1e7124d049e26881a503e615240018049024d0b560f386ca85a7394404741f38b022cfc22284d1039607ca153ccdb045f0f342c88ff0806700cc1534219800208bc10c8f5485a3025c0008ac51b0d0b360138612846b1eb411a8851010220d2151c2a314820edc51942c9863a0d8a163c499093a1cda160c0030da50afe46987028447000c36540ff8412000c07f8081057e01f41118077058218e424f42c1844618e43ff88a0857f0ee45438f9a84130824411881b094a1dea15ec5ab09ae2f4a15dd0910e050abe0018912838f1dec04e8a6b1532350455c41a78c161af2091c1a70246071a156c0ef067a087a114c00304510aae1338d3321210a9620485a885470f041dd874c8527092c6f6826903860a4a150c3fd066507ce22b81f2853f02046d8429b9eea16447b74299825e07620f6c73303da1b7214bc0011ec507b625982970e6e183c7e58d590b1e01240f6809b166211bc35f812f21220a6a0f6c297009202dc6ac858f0c020ec411282790532125435f800103d90a6e38189a9118a26fc7158ba9083a2d8a14cc12f21222ec44dd42979b0a2dbc30589c310f211cc4fb429383a2337c5a9843114da0cf40778b4a8523135c0e5901884ef0a5c2e8827900ee104a084c287021109d6305849684e30c0c41b40db956e036a12fc07d11350966001866284ab158c670425387f23dda0c6c4b50da1014645888eb031a2f3a00bc4d3002e154402842418f6210c43e2403f9152224417f887e802f0124269803f0a72005c2808e7d08a60574591403f809209040618b6f000a182c01f4195832a242a120c35f09a63f5a009c1fb1eb631f47af8d211dda07dc16d8012807f000435e869d0efe1d2401f87628477233412488d6846f000c484423580fe01f448241279ffe051a07fc12701fd089e14d8b3084433a6c5df40138dbe004a10ec83b2122217210dc5ab1619082610490551041082624d82ac84070f7c20a41f98006023a0fbc0011d7107d65848b070b3107c624c8e9882ef090c0bb41ed89ee3d8a0efc0031261059e0b3847a82bf09240af41db82ae076c26d855103be082c21741df89b62bda0edc1db0806001a0edc4030d3e054423f41d9820e34c413541c58b4210920dbc2ff0a5106b6134826701fa06ec2cd8c3d0b69036606c82688357424409782670376174a06cc0fd01b1067e13c809a833b12ec29881e8832b2164041898481ff03fc49e418f8c1623a20c6c1391161061e08f8d60830b0dd41e68565056a0eaa0bfc399071904a6112812882f704bc5df4177844a2f0a0bac903026a)))) (q (q (q (ReplayFast.packedGroup 6 0x138427584c512e1014e3078d850862033480380d700a6043c4b780ff03d5043e736866a80a7183c6c280d70b5610c406681bb04ca149c0f5833f01fe25bc029842681ff01dc6c280030a9e14d42c2823481ef03c400188af01ee1cdc163806281ef000c066860f0b5636145378903200e13846f7851e8013139c2ae85a50a1a168c07d806f0a1e06d400440f5858e0c52078c60f119e03c4399800312260c5409a82c71b0a10c44ac40f1855e183c03a873709ce116c2ae80cd0b4a07b40fd84310c0e04bc2348bbf0a9239044f940e787623d1433540d58896139c2ae848106722d8a066c0030d861c4c2cb860f0b1203343998e3f0e6e034e06781ec819b163c06a80cd01ce2562066c0d501a6033206ac0d50b2e162430780f10e6e383c06988d9026a10c42be40f181aa034c07888d9099e238407a8f7f116903d62c780e681e3163c09a84312122039c284894681ab183c06a87371b0a132c07880f5026a15bc21883072122079c4b886db128e073c0ea81d70c6e3904145827f095a17fc2df40f581a6238445a88cf03a2157c1258fed1e662b94536835519be01ac13382691fd60cf4036814d0c1903c630780d301e2030c46f40f18c1e035439b84cb1b0a04d430781eb00ee35244b8896f0f1614d44b640d583ca034c2c780d5019e039c45a81750c46079c1218cd10c0d039e6ac860e81ab034c467858f0c1e35246ac895881a7165c2c785890c1e11fc268873701a627cc0678d5912e1034e30785890b2e11fc39b84dd0b1e034c06a80cf1ab225aa06ac0d30b1e183c6ac85890b2e11fc39b80cf1ede035433540d38c1e16242cb847f01a613742c789ef13d627d407382c71ab227c44ac85631fce19ac1d88d0b10ce004c076ced90e2d039e26e89eb0c1e16242cb847f0e6e034c4f789f507d9034e3078fcb0c1e16242cb847f0e6e137426880d312d628ac7bf89ea81a719ac30785890b2e11fc06980d501da039c2a140ed81ce146c38b40e7819e1cda06ac29f12d9034e307845b09ba094a068c0410d95033e7d68292818f054415040b38a5a39ba058c40311dd028e36582570e05023e12f86ca811b277409a891080eb028c2c1808d0b5615442c58075011d023604685ab09a617ac0bf8b0c8147023400b8414811f0234051801706c9023604685ab09a6361404783d30aca2c540b48ba71cfa151c15a8e1c811f10f40b48436811b36246c284d3000616ac2938551011a0b9c15a84530416060428481e2811b134c2d582630092134c2d5900081170aec365408780921402042c1c50a1901ae66f8b53067a092c0e8826704d210c46f98a6c80d311d4069406580ca0cbc50c40558aba139c24c844b179605bc241405387623622027ceb50b560a42021c0c30e99010648e892480472c342c784948037234475f88ec802b04d41be400d80061b22005c0b30046002c04680b101de035402a80150b9a17ec088841d0b921754021830d0082006c0878053037a099c03484170019008e00a85c90baa03bc06a80550b9a17ec088804300160234058841d082e0c3420384e3001b0adc1b28e3a801703bc06a8055002a17342fd81110b92175402185cb0b86179c020801b021e421400680850116002c0368ddf027a008c13381bd081a4362011c0ef0046013c063819a801b03bc06a8055002a17342fd8111083a023c04680b10b92175402185e70bf2171c020801b021e4214011806b04ce01a4043800d018f10340d9400d9636066c098800c810f107418b81fd036a386c0b18e0a801b021c006807b051d021e063808680d7015406a801b033206f403581e703fa01ec0ea8317018f09f42d9408d81de035402a80150b9a17ec088841d0b92175402185e70b8e010400d810f004602340cc81bd03fa01ac34a831704fa031c04280f103aa079a063c07b04b101ae043808b00d6079a046c0ef01aa015400a85cd0bf6044420e85cb0082006c087819101fa099c12185f7018e0234047822d1e2613a478a82cb073e3c3a063c01b01aa03bc0878041002a01542e685fb0222099c20e85cb0b8e0644063822d019e03440da81631da903460c8822d004601540fe8fa8819f0354020819101de006c087822d0bee01a40588055002a17342fd8111083a17242ea80430b96171c06781631c5605a481d802300aa379c6d98dad036a2eec0fe8fbb02fa0c5a067c191045a058c1cf8e091c5a0ce416640c780d203bc06a8055002a17342fd85cb0b8e410400d810f210a03f40678339064636640638df8819f008c0d98e0c80d303bc06a8055002a17342fd81110b8e04ac00d810f0b8a01a4123840721b1031e1cf8e14816303bc06a80150036043c8428023067a0ab40638052811f023407780d50082006c087808f037a02c4063c1b904cd02c60de80b104ce06c476e40b1832208b414b408f811a03bc06a8055002a17342fd85cb0b8e410400d802321b207f419c83231ea2044c6e182e70cd5023607780d500aa00542e685fb0222035402080ef0036043c04781bd011a099a047c41b1eb200542e3904100aa006c07790d906723d1c191839f1b8d02360d88eea80eb0fd42ed406191561394454405f8676148a02ec0810e99015e03f86628097051c0bc403f8c161dea01cc2bf0d95004e20080e5001e00fc28480130072023401a801f04ba08a403b804b0cc6) (ReplayFast.packedGroup 6 0x142484889c8817f00c405a8013026a19c405f83db00120e0c7818a74817f19c40098135016a16b40188d49016a07ac0408ff112f900c60098135017e02d41eb85770a7a3fd401840bf802602d46a480bf04aa033622d8013131e1844031898a817f04a405a408b802604d40f2804d1e4e022a009c0b5009a02fc00d86af0026019c06980cd130e3de4338801b0d5e013400980bf00ce034c066874d0102146c0f5845d051204bc13b8a5c81a700144c440cd80361abc026801300ce02d406680d30c0225f2069cf4f0ce10336338801b0d5e01340098067016a0f4c00480cd1b0a04244be40cd8ce2042c357804d00260ec405a83d300122f5406640c78782002205fc0b5009a02fc2d680c7017e19c422d80051172034c76c88e681a702d42d6808907ae0d040c240bf88b6001405f845b009a034c009806681a719c4002804d130e3d3c009897c819309240d5406783a2092c0648f670ffa0d54536826704d22d4c0d4840d0836019c30640c98e9a3b6440440bf91721e847b388ec8037030c05a4005816a3f2c05a801b000a361454b4005817e006c00280b500ea03240048089101a03367a78a768193013400d80bf016a01d447881db000a297c128880c800b2a544768005151d006e05f804d01aa006c0ed80cd01a6002422180c881a702d404488090e9a067c28d40c9809a076c28182b706c60322066c04d03b6140c069800906c60bec064c503016a40346f8822509ee3d6c7ae84a10759006e05a88ed0036002404487a11e9e239a00dc8ed06a21e8400d83c1084e23b205fc0bf019a032206ac0b50c022a3c05a83cd10163d3c53940d39d4202d2066c0010382064405a8225039a3c52064c761017f361405a40b3826a38cc231404d8c1601343b1406f850e002202cc98900ea263a026c0c300060334026883f0d96041c05f80b2809b02d40268d85019a0164037888c80b302d40268059130e1f242b28577079a3d3c4be4059816a01340018ae501920162036c06d00d503363ed80bf12ba21ac0018add122902fe05a8d85009902d6305876281672c94483404d816602fc02689d51406223c083902c809b02cc001804d135e21ac48a80b511a50136026800c80df214c7b3878c809b02cc05f806f009a041c066902d0b82275c4648d391a56253400789c8819b170408380cf205a253446489cf04d606ec0a081a11ab1013608380cd019e40b4134894d01a6002402689c91e9e199a069c351094e0212066c107205a182c4eb40bf81661c0c44680030d96414440440b3819a02cc00186cb017e2b7440440cd817e02cc00180cd1a722452066cd3915ca02d603e87da816702fc059895d016a261a05fc0b310a6000c41f886b019e223a059c6910e3202cc3ac407b894e01ea059c1e106763fa204ac3b117a101ee026800880df217c44684290f1901960e88a6c80a71d343c786ca809316542c685530b26155400090151fb202540fa40098012030c307400980121cd402980490c1e015611283cd0bd9014e024800300aa0194399806f00a61cbc3658a370e9a07ec004860f044a05642f681f707620484427885b02a60a34140807b017d014e0378055009202cc0298a2f0812000c48f81fb0012183c38b80cd0e6e08940ac85ed03ee0ec463c8b0b0846108443b8a25021a04041a381ad049a187a066c60f0bd619ac1d88eae80a7014c03780550092000c49082af000603341b780d30966243a069c24908120f9c70b82a50a5a138411980dd031902ce03280550092000c059891f1242244c20483810cd502ce39980d311b628bc09a90911376079c0f080b281a71ccc33583b7025a2374216810b119d01be037866a80e70924155406f8012015451c8a41054610b408589f080cb012422d800303f607b436140558092183c1128049001201540328a4113e2041c81682691c6226fa02ac60f00aa00240378a410e9a039c2f6406f80aa0024032805314650196024860f1ab205642f6859108d6045202ac0490c1e000c365883906f201540c58de880ab000c489817304d2042c33540498e26012436e800900d6088a024c6dd1ece19aa004c05500ca1cdc62082430c0e012400484710d7e1cdc066823d0a923ab439982c7179634cc287406580120124238860f0a0202f202ac00901a61cdc02a806513e624a44e081e1001211c435f855d0b4a090c00484710d7e183c2b381fb0aba08940f68217058e01ca032c055001211c406986bf0e6e07ec2ae844f0976168c2d281b101f607b4163806f159e0cd428780271776407c0324055801211c406986bf0006157436881ef00a9034e6c2860e80ab05cc2d240539e9e19aa004c00900a61cdc273855d0006244c7d685a51206090c069400980a60154163873709ce1574024819117960cd42d285a3026603ec037850f004e06d40048065019e407c0a740558092403439940538092072c222404980a60124307805300ea1cdc078805508e213dc35f80d51f5a1b7206ac60f00ea1cdc22d81fb044a07b479a80031e76034e2eb817280ab014c078860f00ea1cdc22d800301a622ba029c73300a61a9c07b80f10c1e01b445a8d850e6e0b1c06a84e70a1e31041d481c300aa093c80d406d8aba112c5d98cdf15ca092c1aa82691bda01b427884ef01521832029c73301ee03c4066860f026a03d42188d8500a6)) (q (ReplayFast.packedGroup 6 0x11b40c240db84f2076c6e981f080e701cc087408b8262142404580db01c2005c15d40e1830a04b401d40db8a124244086408b826209e40978e71030a01bc144813502a2022c08940b5825e04d47388184813f027c05a80e10006036c0ba81319e9e00ea070c0b5002e0614144806f013e000c01d827501c2005c0c281eb15a20652070c5af029e038432b810319cd036e00186cb0316234c0088702816b027c00180db024a11cc00880fe813f000c2848175013e03fc23980da813f1424001817509ae027c05a80dd01ce0a640f540b5800603240ba409f8a12000c0ba84d700e61c0c00b818509f201ba045c011021a0f3c0d7861a80fb424406e81ea80ef062c01c4051891e00ea022c04711a500f60dc845e8067003c3a64009806607240048c768067078c63e401183de003c0088f2703ca3f72008c1ef03ca003c13a81a7002207bc0198165002e01f2019c03b0066057405a81308067003c01d803303ea1c5a019c0330076022c7a780da802307bc0f28045007a07bc0f58011028607ba01ec07703de079406a804503d214b401e85d6808b003c13a4011801e07bc09c811b02da01dc0f2804500a207a40f58bd104f2008429881d503ae04bc108818508ba01bc1408631002200fc3198b6316922b5203bc1a7013e07bc0a3807701a9051e0f58143825e04d40fb40458a06034c02240c18422061204fc1ef013e035400781e50302157c75480b789c207b204fc1ef001e07940c084e50abe3aa203bc147039e14b402f404581aa07bc007811b0272011401f812b02da08ac5508bcf03d6050c0ea81d700422ca413781110b7218540c481230362099a022c00f03de04e408d803b179e07ac5e881c304f207cc7e78044800b1014002400f8002142400780770452007c1d0408f8002365203ecd47030901de14d800301860b4a007c0b700ee2b6c808800f00ee0f9456d803b0182000c019809f00fa05bc04780c7084d05be03b8adb023e00cc0008d7080fb00cc08f803b00fa2fe40e58d7080fb01f40a9808e813f030401a40778a12000c03b809f02e9051e00181e902e903061ba800f07960f8414a8003168d003e00181a307fe06b4200800f0966051c0fe81a701f605dc0c780c102dd07f611781a3816e05d400781a71e4a061209ecad903090376073808301fd028e28480fb03660ff405181a3027a000c06e824902520574534803a834704f420080a30a1206cc07f8717049203720c9c51b007504f61fe84010006100c09e40dd8b4e068c2d3852b01b9028e00183fd036610242cb85090e06057412486cb0146099c15590910326044a06ec5971f7e16a427080dd01a907e6001812883ef2efc0c2413d827a00ea0fac3b717a107ce0978003179e09e47128185051206520f8c06f0309027e46980fa8123024404f41ef800605d20f6c4e70c8600fa03ec14f00fa04ca0f3c4050199078e0ee8f5a83c340340c24009858600220eec2c50011072e16e800883930b2c00441c7859e00220e2c2d70011070e1dd8008837b0d4400441b9894e0022002c3eb000906d61f7800483670fdc00241ad87e600120d5c379000906a62c18004834b01d40b54025804a2512048c45b0121068e2ae803e8343413c124852d0de5067e03980e683370a14004419983a607440804195829e04d40a841538692002209ec153029e3d3c09e418d820e022a0c5c60b14fd06163058774811b182c046408f8c16023a0c0c60b03290186305806080a3182c028417f8c1608ea09cc60b027105f63058c42808f182c023417b8c16409a0bcc60b0cb905de305874882eb182c36a41738c161bc20b7c60b0d3905b630586ba82d7182c3ab41658c161e020b0c60b137105763058a0e82ab182c51141538c16296a0a8c60b11c9053e305892a829b182c4fe413d8c162992099c60b10fd04c6305889a8257182c41941298c16246a093c60b1221049630589368243182c4b4411b8c1623aa08ac60b11f9044e30588f48223182c46b410f8c16271a086c60b1199042630589e88203182c4ab40ff8c16272a07dc60b0e2103de305870e81eb182c4d340f18c1621d2073c60b10c9038e30588b081c3182c42440db8c16222a06bc49d00110356305877e81a7182c47e84e511f5004e202801280c71604268806301e503361f48004817f0a0c00440b5820601f406d408b956e32fa044c24901b101ee122909080cf167484840498092038a031c049171501661fa800480ab0384002404da16a064c4d6401b880a1024009c655000b001438c400d85720022002c00d000a19c400d810b082e004c09a84312122018c0268ba9131d013600980b500360134338812d026a10c48488055021602d44be89c902ee09a2026c013000a006c20b813521220164218804d00c63c9c4ea4063816a01347938d85129901663388013000a04d4218812d016a140c18380bf00f60332002c67100363d9c33880050036042c00980b517520162018c4a10011006e00980b50062001400d806701a6261c04485ad07ae00241a0806280cf006c01880670c5602d45478a9100ea3eb454a4067803600c405a8067151e01d454a8f7f086205ec549406784aa02d200dc01b00620014033898680c702d402c898b0942018a018c031011502fe0098a7714ea139c0f840318062004c09a8671016a02fc7e280090706) (ReplayFast.packedGroup 6 0x10c06c83b10075039606c83b10076007a020c0030136101401e8409023e025c0d5823117b63f0c1d7401b81b20ec400180411232006c01d40e18d96004457240b180c2137405840db81360352025c04301c2018406d847100960d8c02084c902a606f44fd806b12f1012e07280ef067e08e406d8035039a000c02540e581c2036c03080e501df018406d80e786d61322072c1bd003f000c007801e8083000c1b180410991038e4ca802913210386007806100061b2c06d80e300220382071c74d00061b2c04a80d881c31f743e580cf102d00f601e802080af08d4125830304e2015c38b40df9e863cf40e48c70813b035c037809c809f00fc4424005809e001203ac0750009008e011800481bb0af400240db8436001206ccfcd000903567f7800481a711fc00240bd817a0012065c0df0009032675a80048187383c00240c18bd6001205dc577000902de1e98004816b0f4400240a99fce0012051c5ad0009027e2b3800481371594002408d8ac60012045c5ab000902262bc8004810b162c002407f88e20ad203ec03f11050126024807b807e2142024cfd10092109203cc0050992089402ac0790006024c03d807300fe109c21080fd0812015403e407f876e198a03dc0a700f6024c00180791b1a374433184170152047472c407d8006019c049807900fa198a03dc07b2126132203dc00300f6019c0498079082e198c08f807d80fa20dc082807f1ad501f6001807900ce198c1db84170d1a109a03dc093000601e4331807b0366039203dc4170812080c6c98de501520474739407980060144365407789222432039c71704962412033c03f10790186582800480bb070c063874c80870c24002403180620cd201fc005008600fc38b800300ba25fc0ef8225160a1d3408380971086061a02ec00500861c5c03a80c30e9a017411289830b8222dc0a084db03b1017600182d0808700140218d390e2d01460618004807f001401f8042809b0894002403f800600fc38b810700a22c940264051882e01440028225003f00b400f4051800a1c5c08382691d4206f40dc8084809b1c5c083890508e609a46f0894a807f000c0028d85007e1c5c0838b25120a22dc11a818c807f001438b81070aca013401f8576809b001419f82bc809306ac010404780360d8a022c06f197900fe1d88426807b10240d5403b837a1082010c405081206cc066401180ba1b2a004c00918e600240088f4a803f000c08f8167012e358200bc081017500460e58f46800b003c00b80110582001400b801102fa234c2848108802307bc0f28005004200140f780110a1201f2008c16b000a07bc00f812f0076004409781e5007a335c050810d04f20844046403d81ce18d4095403b83de007c002850909a2067c0f78509003e05ac01d80831542335c5e78533021e09e46e780c0807707bc0b58083003e13445e7803b04f208440c2817100dd00ee284800503ca076403b402980de00f200fc005003e000c0948021808e14244698160803f005c002801f02d614240f780d50052139404181eb0076092412680f71542028403c8ed1033a14c401084b904de16f42df903f2182180c29682130196168a01dc5a50a5a2a82014c0d501ce0184099824902be004c2d4401f82d6035400284e5003e142407b80e70006049c55080dd1826028403c853303aa00a40ce802104fa16e42888615024500a61c281e90a620c3a00fc005003e03c466b81f8803f03542728249036e022c2d44005800600a400285090146007c08680e302fe036200fc03f003e03542848175008a03fc01d851b05120782022c0a302ea0224014403f8052142402280a3007d007e0148509008a028c00f803f829e0224087401f807e007c0c282890076146c0ba403f80521424051803e803f00a428480a3003e00fe09280ff02f6036200fc03f00520014022817700021394284850d0a1e0bc41a1834f037e007c093810d013609e40c9401f89ca092481681b70b5203bc0bc8410800b0644008801f008a053401f80a302c2012406a84e5030612f400285f28093007c0fc81610286424200fc03f003e3cfc01f81c104ce092407d4045802e011426780f2808b000c024804500ce05d2022c0d5008a012401f84e5034200a2022c0d5002e034c01f80490222000c071815f0a1205fc05181ab03ce16a201fc01702c9007e284801f002e01140f78199007e0144039804d01e901ce00b81ef008a00fc0b98199003e033c028c155024204442af86f301aa02dc2d2403f803e005c02881550242157c2d284e109ca139c06a84c3007d014600f804503de028c06c404d80f60452022c1ef002e04240b080cf0201005e00181750052012400b804503a642440c9804d0235012628480fa802f005c02480510a1204c43814051819200a2024c50900a200a200bc02900060124092801702361424028c0c901fd005e0248003024a005c0c2804501650126001817500a2011404f80a30a120124039810c8093005c0c285af00920354226826d08c501ce00b8072813f0114050850901cd022e0d58405036901ce0598184808b000c03981290a12058402280730116044438b80db01c20532045c073000604a413c850902c202d484840738006142403980ff024a032408d80ff034a04f2039c1ef013e142404584d701b601cc070c2790512))) (q (q (ReplayFast.packedGroup 6 0x40458085013900be0038cde805b3d14015c02d00a21b2c01781ab0042014401586c10cc60e04365402f801e1b0433180510d96042c01483b3085900ae00786c10cc601440058073005500b600786c10cc60144365810b00520ecc033811f012e00b46b88387038e109a016c00f0d82198c02886cb0216002c02b826880530324000401380ea0002004c1a9005100060058001002600b400480030cc61f44110824b104e1bfc0354013805a000400180130cc500b600086688013000c0008663001219a4009c00b019e1992008c0b30f39002600080030cc6002400587d08013207c03687e48003000c005800f0026000400480810e2e01447f580108027003c000800901021c5c125898300a2003c040871700620042000c0350002014436580130abe169c2028409005d0006028811d001e1b2c00981fb0012000401b810b1cbe09741b58f271cea06f40164037801e1b2c0fd8919037a157c02a80470b4d004e028800b001e1b2c4848901120a042c1db8423001e1b2c2028409005e06f41b58054801301440048037002500d60058034806f002c0018035848608fc03b4013800639440078013023a002400186cb012e019c1db8035016e35b2009c00f0016047400480030d96031c1b5803702ae025c04781bd046e059c2af842d0026169a01bc00f0012000c0688078806b042c082883680573fac365400980a2003c004871703ea0024572800b12bd0066081801680132b9400480190056003c085800b13060edc1c0842d080a00ba015c00f0032042c004805115ca079402e800b13060e042168017035600ac01080b9084e025c08f80990396045a00cc00900a22b9400589948013014404d8ae5006a00dc1d880a903ca002c01d88bb0012006479388548077003c005874d03ca3cac0f48019025e073c296805f015e264a01bc00f00a200d45e8874c806b2b94018c00f0216002c01883b700f601241a6841912ea2d8c4c0800d02ad00c6007810b1ea6002c7368ba903763d3c45b8b2712e900be0d580850b220332013c1c51ae100960e38d70804700fc443401b817e070c5b24007800e032400d800b09ce08dc3e8800f13063d3c0288994800f008c00d800b09ce001c275825b1345008e011801b0016139c003823709d6268c3e884e1133a009c45f802510ae040c2448955040e2e4a012c063132a3d3c01240278036002c2738007046e1f446a38081004b003c4c140078006008c275847109c2022c01286d10996032c28f82b50376001c6e28b54804b138405e80750016006c2758025133617d445e80d70155009600584e1011611c426580268047006c273847109c200bc0058003004a259448089670996022c03a80bd0a3e25844598023000e035c09a8e7f08fa3a72017c07f004b006c273800b0192259a00dc003004a006c27389190192009400d84e7123213ac36884cb011607ec23884e1004f032c28f82b5000e2d542d0826100d1009600d80030cc601447b386ca8037009c018802f09d6139c2708025006a003c38b8039003500960138037005e07442ae8201018a052c0e88431026e00940f44039801e03240378716804b04fc03880f9001e1c5c0408371004900de0e88a6d006200bc0e884eb09ce15742708037001e1c5c037801b006a07fa00dc09b03ca02ec05e83b100360e1a01bc4e7001e1c5c0648ed90fc900d61218a1f11aa2e4c27940319a9200be01780270fbe003c076402f804e139c275807504b6287a013c24b04ce13bc032802706aa0744572824b04d203ac48b8337043d001e0b18006804705a4003401f807e20ba00dc8ad01021e72006c00d016a047200cc0a30071003604680a901460472005c04d000d00260818ba8800f0184003800902b203a4003809f01b2085431d82168013036405b803501b6002406c80b7001e000c0068bff00164044006c00f0125002e00f8053037a039a004c0d9016e0ad401580d9016e002c0048007013e035400c80d9016e0d8c006831d063623ba006c02b01b202dc06f400b800e036405b800b03ba132404f80d501b202dc1b5400b800e07ec06c800b0736370c01180311c92016c1b980ad096d002e005800d010e3d32006c00b00ea03640078003001a40246c090110291003603a802b01b202dc006802f06c5002e7a480d9016e008c00d80311c92036405b80371b02002c68e4031a0fa0362011c02b01b202dc004401b9e7a07147a54007814e006c00380230075001e00d804300ea0504018801b013602242c8804300c201d4003809b0112163c00782268077010c0cb403182b607347f240298366034a00dc01b01360354021804b00c200a43f087dd0fbe1f940de82728053006c06c83b1001e0184021809b01aa00a4018801f102e00f45a9403181b2026c06a801b0086000c33183b1001e033c014c7cd0f8e00a43e8401b80c2026c06a8043001e03641d880310036038c3a6401b80360184007804b01b20ec4085803b0082108a01dc01b021600c400780d90762000c11a803d084500c600d809b01aa010c030800f0096000c2af824b0076169c01e8041003e04640de80308077000c030800f01c1006e04d80d500860184007804b0e2e006c5048a07008a283200dc00f0e2e018404d80d50086012c00d80810082039401d800114362854183844b11aa2bf405889fa8077) (ReplayFast.packedGroup 4 0x44015807d002e21f400d8790802f000400780970f72004403e802b000e005c00c881b012a030200cc00f00fa00ac0e18bd8802f003c00280070056024405f84d90386040c00c800d004d0046007802f002201440008007113a0034015807d005a1ee43c880970d26005c6b881c5070d00be007801100fa00ac041800700022f44016c3b10386030440d40118002003c0038011009e01bc0078007009e00ac010c119179d0046007802b000a0044036800b00f5004603780c10762213c0d48059018500160078011005a1c5c003802b000a00bc50d886f0106026c0108030805f00ac012800f0606023405483b100610016017800d02ae0012018c00f00021c5c01c8386805f003c38b80070056002c3f08ed912c500462818000800b0004064805100020014007802d0e2e01bc00787170056146c008402d8fbe0004007800714221c5c046802100590096045800080430ec405d4007801e00d401080310002022c042800f004a001c028805c804b00d4009802f0fbd001e0078035000e00860178716800f003c009802b006a00bc0288a07000e02042b085a3081206ac010809710da047c3498387004a342a01ac00f0026002c01a897f0f9a00a40e1800f0016004c01a802b12fe3d143e64035801600c400780070aba169428483a68063)) (q (ReplayFast.packedGroup 3 0x23401083b1001600ac002800700360144019801d0a12006403581352122005a00ec00901ba102400e40198056001c035801880370014005802b000e01ac00d400f8046001c00f80050056002c036800e8047002c01580070046206c76c8998804700ac003806f0046146c3e74023800a01b40154021804a02a2007c00f1301007e0078a808037003c4bf4019801e22da00bc00f1295004600780170056004401f806f01410046000800f002e004401580070032013c05280208033005c008800500560c840058019003601b43c2401b80de146c0154019801e21ec011807b0336337c31b84e1026a02f400f4017801e) (ReplayFast.packedGroup 2 0x148003002600ac0028011001e005c00080c106420ec4003800900a23c9c7a2881d0f4a40a43334009828a0002003c00f000203041d88017001a0044015806f000e002400581571d9e04ec0978b650481001e002800f000203041d8801700de00ac005801516ca00ac003806b0f35005e00780110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28500 : (runProg 6 (evenMask 217) (s28500,get4 s28500 0) p28500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h94 h96 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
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
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4862 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5615 u96 96),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2393 126),Z6739,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,(R (R Z7314 u77 77) u101 101),Z3472,Z3472⟩⟩,⟨⟨Z456,Z5013,Z456,Z456⟩,⟨Z1720,Z5774,Z1720,Z1720⟩,⟨(R Z2634 u179 179),Z6848,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R u69 Z4056 69),(R (R Z7502 u28 28) u85 85),(R u69 Z4056 69),(R u69 Z4056 69)⟩⟩,⟨⟨Z768,(R Z5314 u96 96),Z768,Z768⟩,⟨Z1885,(R (R Z6096 u70 70) u116 116),Z1885,Z1885⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z6953 u70 70) u101 101),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨(R u69 Z4392 69),(R (R Z7673 u85 85) u101 101),(R u69 Z4392 69),(R u69 Z4392 69)⟩⟩,⟨⟨Z1030,Z5468,Z1030,Z1030⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6488 u85 85) u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R u69 Z4724 69),(R Z7789 u116 116),(R u69 Z4724 69),(R u69 Z4724 69)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4892 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1422 84),(R Z5648 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6761,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3609,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z515 u43 43),Z5045,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5832,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2672,Z6865,Z2672,Z2672⟩,⟨Z4197,(R (R Z7555 u101 101) u116 116),Z4197,Z4197⟩⟩,⟨⟨(R u1 Z814 1),Z5355,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6224,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R Z2927 u116 116),(R (R (R Z6999 u28 28) u70 70) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨(R (R u69 Z4456 69) u96 96),(R Z7712 u101 101),(R (R u69 Z4456 69) u96 96),(R (R u69 Z4456 69) u96 96)⟩⟩,⟨⟨(R (R Z1124 u85 85) u94 94),Z5501,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u107 Z2232 107),(R Z6552 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u63 Z3231 63),(R Z7192 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩,⟨(R Z4776 u76 76),Z7826,(R Z4776 u76 76),(R Z4776 u76 76)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4945,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5688,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2501,(R Z6787 u101 101),Z2501,Z2501⟩,⟨Z3691,(R Z7417 u101 101),Z3691,Z3691⟩⟩,⟨⟨Z609,Z5220,Z609,Z609⟩,⟨Z1823,Z5866,Z1823,Z1823⟩,⟨Z2746,(R Z6893 u70 70),Z2746,Z2746⟩,⟨(R (R u69 Z4264 69) u96 96),(R Z7603 u116 116),(R (R u69 Z4264 69) u96 96),(R (R u69 Z4264 69) u96 96)⟩⟩,⟨⟨(R u84 Z903 84),Z5410,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2031,Z6300,Z2031,Z2031⟩,⟨(R u121 Z2958 121),Z7048,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R u69 Z4532 69),(R Z7743 u28 28),(R u69 Z4532 69),(R u69 Z4532 69)⟩⟩,⟨⟨Z1197,Z5528,Z1197,Z1197⟩,⟨Z2260,Z6640,Z2260,Z2260⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩,(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4975,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z5730,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6823 u85 85) u101 101),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R u69 Z3984 69) u76 76),Z7461,(R (R u69 Z3984 69) u76 76),(R (R u69 Z3984 69) u76 76)⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5254,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1845,Z6020,Z1845,Z1845⟩,⟨Z2825,(R (R Z6924 u70 70) u77 77),Z2825,Z2825⟩,⟨(R u69 Z4332 69),(R Z7636 u85 85),(R u69 Z4332 69),(R u69 Z4332 69)⟩⟩,⟨⟨(R u84 Z999 84),(R Z5437 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2073,Z6424,Z2073,Z2073⟩,⟨(R u57 Z3033 57),(R Z7072 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R u69 Z4640 69),(R Z7765 u28 28),(R u69 Z4640 69),(R u69 Z4640 69)⟩⟩,⟨⟨(R u121 Z1274 121),Z5578,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2308,(R Z6713 u70 70),Z2308,Z2308⟩,⟨Z3386,(R (R Z7281 u101 101) u116 116),Z3386,Z3386⟩,(R (R Z4833 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4876 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1373,(R Z5633 u96 96),Z1373,Z1373⟩,⟨(R u63 Z2404 63),Z6745,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3500,(R Z7327 u77 77),Z3500,Z3500⟩⟩,⟨⟨Z465,Z5018,Z465,Z465⟩,⟨Z1729,Z5781,Z1729,Z1729⟩,⟨Z2656,Z6852,Z2656,Z2656⟩,⟨(R (R u69 Z4072 69) u96 96),(R Z7512 u28 28),(R (R u69 Z4072 69) u96 96),(R (R u69 Z4072 69) u96 96)⟩⟩,⟨⟨Z775,Z5324,Z775,Z775⟩,⟨(R Z1895 u5 5),(R Z6164 u116 116),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2888,(R Z6970 u70 70),Z2888,Z2888⟩,⟨Z4405,(R (R Z7677 u85 85) u101 101),Z4405,Z4405⟩⟩,⟨⟨(R Z1044 u5 5),Z5482,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2173,Z6504,Z2173,Z2173⟩,⟨(R u126 Z3197 126),(R Z7136 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4739 u76 76),(R Z7796 u116 116),(R Z4739 u76 76),(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4899 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5658,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2482,(R Z6766 u77 77),Z2482,Z2482⟩,⟨Z3642,(R Z7369 u77 77),Z3642,Z3642⟩⟩,⟨⟨Z547,Z5052,Z547,Z547⟩,⟨(R Z1787 u43 43),Z5840,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2680,(R Z6869 u101 101),Z2680,Z2680⟩,⟨(R u69 Z4208 69),(R (R Z7572 u85 85) u101 101),(R u69 Z4208 69),(R u69 Z4208 69)⟩⟩,⟨⟨(R u1 Z827 1),Z5370,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1976 u70 70),(R Z6244 u77 77),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u57 Z2939 57),(R (R Z7010 u70 70) u101 101),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R u69 Z4472 69),(R Z7720 u101 101),(R u69 Z4472 69),(R u69 Z4472 69)⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5509 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2238 107),Z6572,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7205 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨(R Z4781 u76 76),(R Z7833 u101 101),(R Z4781 u76 76),(R Z4781 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4950,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u63 Z1557 63),Z5695,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,Z6797,Z2507,Z2507⟩,⟨Z3754,(R Z7446 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z623 u5 5),Z5227,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1827,(R Z5968 u77 77),Z1827,Z1827⟩,⟨(R (R Z2771 u85 85) u101 101),(R Z6897 u70 70),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨(R u69 Z4284 69),Z7617,(R u69 Z4284 69),(R u69 Z4284 69)⟩⟩,⟨⟨Z917,Z5420,Z917,Z917⟩,⟨Z2041,Z6324,Z2041,Z2041⟩,⟨(R u121 Z2962 121),(R (R Z7056 u77 77) u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R u69 Z4548 69),(R Z7751 u28 28),(R u69 Z4548 69),(R u69 Z4548 69)⟩⟩,⟨⟨(R Z1207 u20 20),Z5543,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2269 107),(R Z6656 u101 101),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3352,(R Z7253 u28 28),Z3352,Z3352⟩,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z4981 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5740,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),Z6830,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R (R u69 Z4000 69) u76 76) u96 96),(R Z7474 u101 101),(R (R (R u69 Z4000 69) u76 76) u96 96),(R (R (R u69 Z4000 69) u76 76) u96 96)⟩⟩,⟨⟨(R u7 Z707 7),Z5270,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1851,(R (R Z6040 u70 70) u77 77),Z1851,Z1851⟩,⟨Z2832,(R (R Z6928 u70 70) u77 77),Z2832,Z2832⟩,⟨(R u69 Z4352 69),(R (R (R Z7646 u28 28) u85 85) u101 101),(R u69 Z4352 69),(R u69 Z4352 69)⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5441 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6440,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7076 u101 101),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R u69 Z4660 69),Z7772,(R u69 Z4660 69),(R u69 Z4660 69)⟩⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5584,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2342 u101 101),(R Z6718 u70 70),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3422,(R Z7294 u77 77),Z3422,Z3422⟩,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4883 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1384,(R Z5638 u96 96),Z1384,Z1384⟩,⟨(R Z2423 u43 43),(R Z6752 u85 85),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3517,(R (R Z7342 u77 77) u85 85),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z5034,(R (R (R Z488 u66 66) u73 73) u76 76),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,⟨Z1749,Z5818,Z1749,Z1749⟩,⟨(R Z2662 u116 116),Z6856,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R u69 Z4092 69),(R (R Z7525 u28 28) u101 101),(R u69 Z4092 69),(R u69 Z4092 69)⟩⟩,⟨⟨Z780,Z5338,Z780,Z780⟩,⟨Z1928,(R Z6188 u85 85),Z1928,Z1928⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z6976 u70 70) u85 85) u101 101),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨(R u69 Z4416 69),(R (R Z7691 u28 28) u101 101),(R u69 Z4416 69),(R u69 Z4416 69)⟩⟩,⟨⟨Z1076,Z5488,Z1076,Z1076⟩,⟨Z2186,Z6520,Z2186,Z2186⟩,⟨(R u126 Z3202 126),Z7147,(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨(R Z4745 u76 76),Z7808,(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4934,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1464,Z5665,Z1464,Z1464⟩,⟨Z2489,(R Z6771 u77 77),Z2489,Z2489⟩,⟨Z3649,(R (R Z7383 u77 77) u101 101),Z3649,Z3649⟩⟩,⟨⟨Z555,Z5206,Z555,Z555⟩,⟨(R Z1791 u43 43),Z5850,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2719,(R Z6876 u116 116),Z2719,Z2719⟩,⟨(R u69 Z4228 69),Z7587,(R u69 Z4228 69),(R u69 Z4228 69)⟩⟩,⟨⟨Z869,Z5376,Z869,Z869⟩,⟨(R u7 Z1987 7),(R Z6260 u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R (R Z7023 u70 70) u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R u69 Z4488 69),(R Z7733 u28 28),(R u69 Z4488 69),(R u69 Z4488 69)⟩⟩,⟨⟨(R u7 Z1143 7),(R Z5514 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6584,Z2242,Z2242⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7221 u101 101),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩,⟨(R Z4788 u76 76),(R Z7844 u116 116),(R Z4788 u76 76),(R Z4788 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4956,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1565,Z5700,Z1565,Z1565⟩,⟨(R u57 Z2521 57),(R Z6806 u85 85),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3800,(R Z7450 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z654,(R Z5239 u96 96),Z654,Z654⟩,⟨Z1831,(R Z5984 u85 85),Z1831,Z1831⟩,⟨(R u126 Z2807 126),(R (R Z6911 u70 70) u101 101),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R u69 Z4300 69),(R (R Z7621 u101 101) u116 116),(R u69 Z4300 69),(R u69 Z4300 69)⟩⟩,⟨⟨(R Z940 u20 20),Z5425,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2047,Z6348,Z2047,Z2047⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7061 u77 77),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R u69 Z4572 69),(R (R Z7755 u28 28) u101 101),(R u69 Z4572 69),(R u69 Z4572 69)⟩⟩,⟨⟨(R u57 Z1239 57),Z5561,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2274 107),(R Z6672 u101 101),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3359,Z7260,Z3359,Z3359⟩,(R Z4810 u76 76)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z4987 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1672 1),Z5750,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6840 u28 28),Z2613,Z2613⟩,⟨(R (R u69 Z4020 69) u76 76),(R Z7478 u101 101),(R (R u69 Z4020 69) u76 76),(R (R u69 Z4020 69) u76 76)⟩⟩,⟨⟨(R u7 Z716 7),Z5289,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1859,(R (R Z6056 u70 70) u85 85),Z1859,Z1859⟩,⟨(R u63 Z2843 63),(R Z6938 u70 70),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R u69 Z4364 69),(R (R Z7654 u85 85) u101 101),(R u69 Z4364 69),(R u69 Z4364 69)⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5450,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 Z2091 57),(R (R Z6456 u28 28) u85 85),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7080 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨(R u69 Z4680 69),Z7779,(R u69 Z4680 69),(R u69 Z4680 69)⟩⟩,⟨⟨Z1328,(R Z5593 u96 96),Z1328,Z1328⟩,⟨(R u126 Z2377 126),(R (R Z6725 u70 70) u101 101),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z7299 u77 77),Z3441,Z3441⟩,(R Z4847 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4887 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1390,(R Z5643 u96 96),Z1390,Z1390⟩,⟨Z2459,Z6757,Z2459,Z2459⟩,⟨Z3524,(R Z7349 u77 77),Z3524,Z3524⟩⟩,⟨⟨Z493,Z5039,Z493,Z493⟩,⟨(R Z1759 u97 97),Z5826,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2667,(R Z6861 u116 116),Z2667,Z2667⟩,⟨(R u69 Z4108 69),(R Z7537 u116 116),(R u69 Z4108 69),(R u69 Z4108 69)⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5349 u96 96),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6208,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2920,(R (R Z6986 u70 70) u101 101),Z2920,Z2920⟩,⟨(R (R u69 Z4440 69) u96 96),(R Z7699 u101 101),(R (R u69 Z4440 69) u96 96),(R (R u69 Z4440 69) u96 96)⟩⟩,⟨⟨Z1088,Z5494,Z1088,Z1088⟩,⟨(R u107 Z2220 107),(R Z6536 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7177 u77 77),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩,⟨(R Z4749 u76 76),(R (R Z7821 u101 101) u116 116),(R Z4749 u76 76),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨Z262,Z4940,Z262,Z262⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5682,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2497,(R Z6776 u77 77),Z2497,Z2497⟩,⟨Z3666,(R (R Z7387 u77 77) u101 101),Z3666,Z3666⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5214,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1819,Z5858,Z1819,Z1819⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6886 u70 70),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4244 69),(R (R Z7595 u28 28) u116 116),(R u69 Z4244 69),(R u69 Z4244 69)⟩⟩,⟨⟨(R Z885 u20 20),Z5403,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6280 u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),Z7038,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R u69 Z4508 69),(R (R Z7739 u28 28) u116 116),(R u69 Z4508 69),(R u69 Z4508 69)⟩⟩,⟨⟨(R u7 Z1149 7),(R Z5519 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,Z6600,Z2256,Z2256⟩,⟨Z3321,(R Z7238 u28 28),Z3321,Z3321⟩,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4964,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1574,Z5712,Z1574,Z1574⟩,⟨(R (R Z2556 u81 81) u97 97),Z6817,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3866,Z7456,Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5247,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1835,Z6004,Z1835,Z1835⟩,⟨(R u126 Z2815 126),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R u69 Z4320 69) u96 96),(R Z7630 u116 116),(R (R u69 Z4320 69) u96 96),(R (R u69 Z4320 69) u96 96)⟩⟩,⟨⟨(R u84 Z952 84),(R Z5431 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2055,Z6368,Z2055,Z2055⟩,⟨(R u57 Z3020 57),(R Z7067 u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R u69 Z4624 69),(R Z7759 u28 28),(R u69 Z4624 69),(R u69 Z4624 69)⟩⟩,⟨⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2282,Z6700,Z2282,Z2282⟩,⟨Z3378,(R Z7272 u101 101),Z3378,Z3378⟩,(R (R Z4828 u76 76) u96 96)⟩⟩,⟨⟨⟨Z446,Z5000,Z446,Z446⟩,⟨Z1712,Z5768,Z1712,Z1712⟩,⟨Z2622,(R Z6844 u28 28),Z2622,Z2622⟩,⟨(R (R u69 Z4036 69) u76 76),(R Z7491 u28 28),(R (R u69 Z4036 69) u76 76),(R (R u69 Z4036 69) u76 76)⟩⟩,⟨⟨(R u7 Z723 7),Z5305,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1868 u116 116),(R (R Z6080 u70 70) u101 101),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6942 u70 70),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨Z4377,(R Z7663 u85 85),Z4377,Z4377⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5461,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6472 u85 85) u101 101),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3119 u116 116),(R (R Z7112 u85 85) u101 101),(R Z3119 u116 116),(R Z3119 u116 116)⟩,⟨(R u69 Z4700 69),(R Z7784 u101 101),(R u69 Z4700 69),(R u69 Z4700 69)⟩⟩,⟨⟨(R Z1340 u94 94),(R Z5601 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2386 126),Z6733,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,(R Z7303 u77 77),Z3447,Z3447⟩,(R Z4856 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4863 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5629 u96 96),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2394 126),Z6741,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3489,(R Z7323 u77 77),Z3489,Z3489⟩⟩,⟨⟨Z459,Z5015,Z459,Z459⟩,⟨Z1723,Z5776,Z1723,Z1723⟩,⟨(R Z2635 u179 179),Z6849,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨(R u69 Z4060 69),(R Z7503 u85 85),(R u69 Z4060 69),(R u69 Z4060 69)⟩⟩,⟨⟨Z770,Z5315,Z770,Z770⟩,⟨Z1888,(R Z6100 u70 70),Z1888,Z1888⟩,⟨Z2878,(R Z6962 u70 70),Z2878,Z2878⟩,⟨(R u69 Z4396 69),(R (R Z7674 u85 85) u101 101),(R u69 Z4396 69),(R u69 Z4396 69)⟩⟩,⟨⟨Z1032,Z5470,Z1032,Z1032⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6492 u85 85),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4735 u76 76),Z7790,(R Z4735 u76 76),(R Z4735 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4895 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1424,(R Z5650 u96 96),Z1424,Z1424⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6762 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3610,(R Z7363 u77 77),Z3610,Z3610⟩⟩,⟨⟨(R Z518 u43 43),Z5048,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨Z2674,Z6866,Z2674,Z2674⟩,⟨(R u69 Z4200 69),(R (R Z7568 u28 28) u85 85),(R u69 Z4200 69),(R u69 Z4200 69)⟩⟩,⟨⟨(R u1 Z817 1),Z5356,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1973 u70 70) u101 101),Z6232,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2928,(R Z7001 u70 70),Z2928,Z2928⟩,⟨(R Z4457 u96 96),Z7717,(R Z4457 u96 96),(R Z4457 u96 96)⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z5503,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R u107 Z2233 107),(R Z6560 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7196 u101 101),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨(R Z4777 u76 76),(R Z7828 u116 116),(R Z4777 u76 76),(R Z4777 u76 76)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4946,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1553,Z5691,Z1553,Z1553⟩,⟨Z2503,Z6788,Z2503,Z2503⟩,⟨Z3696,(R (R Z7428 u85 85) u101 101),Z3696,Z3696⟩⟩,⟨⟨Z615,(R Z5222 u96 96),Z615,Z615⟩,⟨Z1824,Z5869,Z1824,Z1824⟩,⟨(R Z2766 u101 101),(R Z6894 u70 70),(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨(R u69 Z4268 69),(R Z7612 u101 101),(R u69 Z4268 69),(R u69 Z4268 69)⟩⟩,⟨⟨(R u84 Z905 84),Z5415,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2033,(R Z6304 u85 85),Z2033,Z2033⟩,⟨(R u121 Z2959 121),(R Z7051 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R u69 Z4536 69),(R (R Z7746 u28 28) u116 116),(R u69 Z4536 69),(R u69 Z4536 69)⟩⟩,⟨⟨Z1202,Z5530,Z1202,Z1202⟩,⟨Z2261,Z6644,Z2261,Z2261⟩,⟨Z3327,(R Z7250 u28 28),Z3327,Z3327⟩,(R (R Z4800 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4976,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5732,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6824 u85 85),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R u69 Z3988 69) u76 76),Z7463,(R (R u69 Z3988 69) u76 76),(R (R u69 Z3988 69) u76 76)⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z5260,(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z1846,(R Z6024 u116 116),Z1846,Z1846⟩,⟨Z2826,(R (R Z6925 u70 70) u77 77),Z2826,Z2826⟩,⟨(R u69 Z4340 69),(R (R Z7637 u85 85) u101 101),(R u69 Z4340 69),(R u69 Z4340 69)⟩⟩,⟨⟨(R u84 Z1001 84),(R Z5438 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z2077 u103 103),(R Z6428 u101 101),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z3046 121),Z7073,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R u69 Z4644 69),(R (R Z7768 u28 28) u116 116),(R u69 Z4644 69),(R u69 Z4644 69)⟩⟩,⟨⟨(R (R Z1282 u73 73) u81 81),Z5579,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2310,(R Z6714 u70 70),Z2310,Z2310⟩,⟨Z3388,(R Z7282 u101 101),Z3388,Z3388⟩,(R (R Z4834 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4877 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1375,(R Z5634 u96 96),Z1375,Z1375⟩,⟨Z2405,(R Z6746 u116 116),Z2405,Z2405⟩,⟨Z3501,(R Z7331 u77 77),Z3501,Z3501⟩⟩,⟨⟨Z466,Z5019,Z466,Z466⟩,⟨Z1731,Z5784,Z1731,Z1731⟩,⟨Z2658,Z6853,Z2658,Z2658⟩,⟨(R u69 Z4076 69),Z7513,(R u69 Z4076 69),(R u69 Z4076 69)⟩⟩,⟨⟨Z777,Z5325,Z777,Z777⟩,⟨(R Z1897 u5 5),(R Z6172 u77 77),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2897,(R (R (R Z6972 u28 28) u70 70) u85 85),Z2897,Z2897⟩,⟨(R u69 Z4408 69),(R Z7681 u85 85),(R u69 Z4408 69),(R u69 Z4408 69)⟩⟩,⟨⟨(R Z1046 u5 5),Z5483,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2177,Z6508,Z2177,Z2177⟩,⟨(R u126 Z3198 126),Z7137,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4741 u76 76),Z7798,(R Z4741 u76 76),(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4901 u76 76),Z141,Z141⟩,⟨Z1447,Z5659,Z1447,Z1447⟩,⟨Z2485,(R (R Z6767 u77 77) u85 85),Z2485,Z2485⟩,⟨Z3644,(R (R Z7377 u77 77) u101 101),Z3644,Z3644⟩⟩,⟨⟨Z548,Z5054,Z548,Z548⟩,⟨Z1788,Z5841,Z1788,Z1788⟩,⟨Z2683,(R Z6870 u101 101),Z2683,Z2683⟩,⟨(R u69 Z4212 69),(R Z7577 u85 85),(R u69 Z4212 69),(R u69 Z4212 69)⟩⟩,⟨⟨(R u1 Z828 1),Z5371,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1981 7),(R (R Z6248 u77 77) u85 85),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R (R Z7016 u70 70) u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R u69 Z4476 69),(R (R Z7721 u101 101) u116 116),(R u69 Z4476 69),(R u69 Z4476 69)⟩⟩,⟨⟨(R u7 Z1137 7),(R Z5510 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2239 107),Z6576,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3301 126),(R Z7209 u101 101),(R u126 Z3301 126),(R u126 Z3301 126)⟩,⟨(R Z4782 u76 76),(R (R Z7838 u101 101) u116 116),(R Z4782 u76 76),(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4952,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u63 Z1560 63),Z5696,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),Z6799,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,(R (R Z7447 u28 28) u101 101),Z3756,Z3756⟩⟩,⟨⟨(R Z625 u5 5),Z5231,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1828,Z5972,Z1828,Z1828⟩,⟨(R u126 Z2800 126),(R (R Z6899 u70 70) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R u69 Z4288 69),(R Z7618 u101 101),(R u69 Z4288 69),(R u69 Z4288 69)⟩⟩,⟨⟨Z932,Z5421,Z932,Z932⟩,⟨Z2042,(R Z6328 u101 101),Z2042,Z2042⟩,⟨(R u121 Z2963 121),(R (R Z7058 u28 28) u77 77),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R u69 Z4560 69),(R (R Z7752 u28 28) u116 116),(R u69 Z4560 69),(R u69 Z4560 69)⟩⟩,⟨⟨(R u84 Z1221 84),Z5549,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2270 107),(R Z6660 u101 101),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3353,(R Z7254 u28 28),Z3353,Z3353⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u1 Z395 1),(R Z4983 u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5741,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),Z6832,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R u69 Z4004 69) u76 76),(R Z7475 u101 101),(R (R u69 Z4004 69) u76 76),(R (R u69 Z4004 69) u76 76)⟩⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1853,(R Z6044 u70 70),Z1853,Z1853⟩,⟨(R u63 Z2836 63),(R (R Z6931 u70 70) u77 77),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R u69 Z4356 69),(R (R Z7647 u28 28) u85 85),(R u69 Z4356 69),(R u69 Z4356 69)⟩⟩,⟨⟨(R u84 Z1008 84),Z5443,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6444 u116 116),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u121 Z3059 121),Z7077,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R u69 Z4664 69),(R Z7774 u116 116),(R u69 Z4664 69),(R u69 Z4664 69)⟩⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5587 u96 96),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z6719 u70 70) u85 85),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3425,(R (R Z7295 u77 77) u85 85),Z3425,Z3425⟩,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4884 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1386,(R Z5639 u96 96),Z1386,Z1386⟩,⟨(R u107 Z2428 107),(R Z6754 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,(R Z7344 u77 77),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),Z5036,(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,⟨Z1750,Z5819,Z1750,Z1750⟩,⟨(R Z2663 u116 116),(R Z6857 u101 101),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R u69 Z4096 69),(R Z7526 u28 28),(R u69 Z4096 69),(R u69 Z4096 69)⟩⟩,⟨⟨Z782,(R Z5340 u96 96),Z782,Z782⟩,⟨Z1931,Z6192,Z1931,Z1931⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z6981 u70 70) u85 85),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨(R (R u69 Z4424 69) u96 96),(R Z7693 u28 28),(R (R u69 Z4424 69) u96 96),(R (R u69 Z4424 69) u96 96)⟩⟩,⟨⟨Z1077,Z5490,Z1077,Z1077⟩,⟨Z2187,Z6524,Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z7164,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4746 u76 76),(R Z7810 u116 116),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4935,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5667,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2490,(R Z6772 u77 77),Z2490,Z2490⟩,⟨Z3651,(R (R Z7384 u77 77) u101 101),Z3651,Z3651⟩⟩,⟨⟨Z557,(R Z5209 u96 96),Z557,Z557⟩,⟨(R u107 Z1799 107),Z5854,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2731,(R Z6879 u116 116),Z2731,Z2731⟩,⟨(R u69 Z4232 69),(R Z7588 u28 28),(R u69 Z4232 69),(R u69 Z4232 69)⟩⟩,⟨⟨Z873,Z5377,Z873,Z873⟩,⟨(R u7 Z1990 7),(R Z6268 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R (R Z7024 u70 70) u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R u69 Z4492 69),(R Z7734 u28 28),(R u69 Z4492 69),(R u69 Z4492 69)⟩⟩,⟨⟨(R u7 Z1145 7),(R Z5515 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,Z6588,Z2253,Z2253⟩,⟨Z3317,Z7222,Z3317,Z3317⟩,⟨(R Z4789 u76 76),(R Z7851 u116 116),(R Z4789 u76 76),(R Z4789 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4958,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u63 Z1566 63),Z5702,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2535 121),Z6809,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3823,Z7453,Z3823,Z3823⟩⟩,⟨⟨Z657,(R Z5243 u96 96),Z657,Z657⟩,⟨Z1832,Z5988,Z1832,Z1832⟩,⟨(R u126 Z2809 126),(R (R Z6917 u70 70) u77 77),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R u69 Z4304 69),(R Z7622 u101 101),(R u69 Z4304 69),(R u69 Z4304 69)⟩⟩,⟨⟨(R Z941 u20 20),Z5427,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2051,(R Z6356 u85 85),Z2051,Z2051⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7062 u77 77) u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R u69 Z4576 69),(R (R Z7756 u28 28) u101 101),(R u69 Z4576 69),(R u69 Z4576 69)⟩⟩,⟨⟨(R u57 Z1242 57),Z5562,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2276 107),Z6680,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3372,Z7262,Z3372,Z3372⟩,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z4988 u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1674 1),Z5762,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2616,(R Z6841 u28 28),Z2616,Z2616⟩,⟨(R (R u69 Z4024 69) u76 76),Z7480,(R (R u69 Z4024 69) u76 76),(R (R u69 Z4024 69) u76 76)⟩⟩,⟨⟨(R u7 Z719 7),Z5292,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1862,(R Z6060 u70 70),Z1862,Z1862⟩,⟨Z2848,(R Z6939 u70 70),Z2848,Z2848⟩,⟨(R Z4369 u96 96),(R (R Z7658 u85 85) u116 116),(R Z4369 u96 96),(R Z4369 u96 96)⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5452,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2100 57),(R Z6460 u85 85),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7081,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨(R u69 Z4684 69),(R Z7780 u116 116),(R u69 Z4684 69),(R u69 Z4684 69)⟩⟩,⟨⟨(R Z1336 u94 94),(R Z5594 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2380 126),(R Z6728 u70 70),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z7300 u77 77),Z3443,Z3443⟩,(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4889 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1391,(R Z5644 u96 96),Z1391,Z1391⟩,⟨Z2461,(R Z6758 u101 101),Z2461,Z2461⟩,⟨Z3545,(R Z7352 u77 77),Z3545,Z3545⟩⟩,⟨⟨Z496,Z5040,Z496,Z496⟩,⟨(R (R Z1760 u66 66) u97 97),Z5828,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2668,Z6862,Z2668,Z2668⟩,⟨(R u69 Z4112 69),(R Z7546 u101 101),(R u69 Z4112 69),(R u69 Z4112 69)⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5350 u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1961,(R Z6212 u101 101),Z1961,Z1961⟩,⟨Z2924,(R Z6991 u70 70),Z2924,Z2924⟩,⟨(R (R u69 Z4444 69) u96 96),Z7702,(R (R u69 Z4444 69) u96 96),(R (R u69 Z4444 69) u96 96)⟩⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5495,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2222 107),(R Z6544 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u63 Z3228 63),(R Z7179 u77 77),(R u63 Z3228 63),(R u63 Z3228 63)⟩,⟨(R Z4769 u76 76),(R Z7822 u101 101),(R Z4769 u76 76),(R Z4769 u76 76)⟩⟩⟩,⟨⟨⟨Z263,Z4941,Z263,Z263⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),Z5684,(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨Z2498,(R Z6783 u28 28),Z2498,Z2498⟩,⟨Z3668,(R Z7391 u77 77),Z3668,Z3668⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5215,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1820,Z5860,Z1820,Z1820⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6887 u70 70),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4245,Z7598,Z4245,Z4245⟩⟩,⟨⟨(R Z887 u20 20),Z5405,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6284 u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7041 u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R u69 Z4516 69),(R Z7740 u28 28),(R u69 Z4516 69),(R u69 Z4516 69)⟩⟩,⟨⟨Z1182,Z5522,Z1182,Z1182⟩,⟨Z2257,(R Z6608 u101 101),Z2257,Z2257⟩,⟨Z3322,Z7239,Z3322,Z3322⟩,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4966 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5715,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2560,(R Z6820 u85 85),Z2560,Z2560⟩,⟨Z3868,Z7457,Z3868,Z3868⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5248,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1836,(R Z6008 u101 101),Z1836,Z1836⟩,⟨(R u126 Z2816 126),(R (R Z6921 u70 70) u77 77),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4321,Z7631,Z4321,Z4321⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z5433 u96 96),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2067,(R Z6404 u85 85),Z2067,Z2067⟩,⟨(R u57 Z3022 57),Z7069,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R u69 Z4628 69),(R (R Z7761 u28 28) u116 116),(R u69 Z4628 69),(R u69 Z4628 69)⟩⟩,⟨⟨(R u57 Z1254 57),Z5573,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2285,(R Z6704 u116 116),Z2285,Z2285⟩,⟨Z3382,(R Z7278 u101 101),Z3382,Z3382⟩,(R (R Z4830 u76 76) u96 96)⟩⟩,⟨⟨⟨Z450,Z5002,Z450,Z450⟩,⟨Z1713,Z5769,Z1713,Z1713⟩,⟨Z2623,(R Z6845 u28 28),Z2623,Z2623⟩,⟨(R (R u69 Z4040 69) u76 76),Z7492,(R (R u69 Z4040 69) u76 76),(R (R u69 Z4040 69) u76 76)⟩⟩,⟨⟨(R u7 Z725 7),Z5308,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1869 u116 116),(R Z6084 u70 70),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z6943 u70 70),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨(R u69 Z4380 69),(R (R Z7667 u85 85) u101 101),(R u69 Z4380 69),(R u69 Z4380 69)⟩⟩,⟨⟨Z1025,Z5462,Z1025,Z1025⟩,⟨Z2136,(R Z6476 u85 85),Z2136,Z2136⟩,⟨Z3120,(R Z7113 u85 85),Z3120,Z3120⟩,⟨(R u69 Z4704 69),(R (R Z7785 u101 101) u116 116),(R u69 Z4704 69),(R u69 Z4704 69)⟩⟩,⟨⟨Z1341,(R Z5605 u96 96),Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R Z6736 u85 85),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,(R Z7304 u77 77),Z3469,Z3469⟩,(R Z4857 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4865 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1370,(R Z5630 u96 96),Z1370,Z1370⟩,⟨Z2401,(R Z6742 u101 101),Z2401,Z2401⟩,⟨Z3491,(R Z7325 u77 77),Z3491,Z3491⟩⟩,⟨⟨Z461,Z5016,Z461,Z461⟩,⟨Z1724,Z5777,Z1724,Z1724⟩,⟨(R Z2639 u179 179),(R Z6850 u101 101),(R Z2639 u179 179),(R Z2639 u179 179)⟩,⟨(R u69 Z4064 69),(R Z7505 u85 85),(R u69 Z4064 69),(R u69 Z4064 69)⟩⟩,⟨⟨Z771,Z5317,Z771,Z771⟩,⟨(R Z1893 u5 5),Z6128,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2884,(R Z6964 u70 70),Z2884,Z2884⟩,⟨(R u69 Z4400 69),(R (R Z7675 u85 85) u101 101),(R u69 Z4400 69),(R u69 Z4400 69)⟩⟩,⟨⟨Z1038,Z5471,Z1038,Z1038⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6496 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4736 u76 76),(R Z7792 u116 116),(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4896 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1429 84),Z5653,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6763,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3613,(R (R Z7364 u77 77) u101 101),Z3613,Z3613⟩⟩,⟨⟨(R Z519 u43 43),Z5049,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1766,Z5835,Z1766,Z1766⟩,⟨Z2677,(R Z6867 u116 116),Z2677,Z2677⟩,⟨(R (R u69 Z4204 69) u96 96),(R Z7569 u85 85),(R (R u69 Z4204 69) u96 96),(R (R u69 Z4204 69) u96 96)⟩⟩,⟨⟨(R u1 Z823 1),Z5360,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6236 u77 77),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R Z2929 u116 116),(R (R Z7003 u70 70) u101 101),(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨(R (R u69 Z4460 69) u96 96),(R Z7718 u101 101),(R (R u69 Z4460 69) u96 96),(R (R u69 Z4460 69) u96 96)⟩⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z5504,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨(R u107 Z2236 107),(R (R Z6564 u28 28) u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7198,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨(R Z4778 u76 76),(R Z7830 u116 116),(R Z4778 u76 76),(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4947,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1554,Z5693,Z1554,Z1554⟩,⟨Z2504,Z6789,Z2504,Z2504⟩,⟨Z3725,(R Z7438 u101 101),Z3725,Z3725⟩⟩,⟨⟨(R Z620 u5 5),Z5223,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1825,(R Z5956 u70 70),Z1825,Z1825⟩,⟨(R (R Z2769 u85 85) u101 101),(R (R Z6895 u70 70) u101 101),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨(R u69 Z4272 69),Z7613,(R u69 Z4272 69),(R u69 Z4272 69)⟩⟩,⟨⟨Z908,(R Z5418 u96 96),Z908,Z908⟩,⟨Z2036,Z6308,Z2036,Z2036⟩,⟨(R u121 Z2960 121),(R Z7053 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R u69 Z4540 69),(R (R Z7748 u28 28) u101 101),(R u69 Z4540 69),(R u69 Z4540 69)⟩⟩,⟨⟨(R Z1203 u20 20),Z5534,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2262,(R Z6648 u116 116),Z2262,Z2262⟩,⟨Z3328,(R (R Z7251 u28 28) u101 101),Z3328,Z3328⟩,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4977,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1614,Z5736,Z1614,Z1614⟩,⟨Z2596,(R Z6826 u85 85),Z2596,Z2596⟩,⟨(R (R u69 Z3992 69) u76 76),(R Z7468 u101 101),(R (R u69 Z3992 69) u76 76),(R (R u69 Z3992 69) u76 76)⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z5266,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z1848,Z6028,Z1848,Z1848⟩,⟨(R u63 Z2827 63),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R u69 Z4344 69),(R Z7642 u85 85),(R u69 Z4344 69),(R u69 Z4344 69)⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5439 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6432,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7074,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R u69 Z4652 69),Z7769,(R u69 Z4652 69),(R u69 Z4652 69)⟩⟩,⟨⟨Z1288,Z5581,Z1288,Z1288⟩,⟨Z2313,(R (R Z6715 u70 70) u77 77),Z2313,Z2313⟩,⟨Z3390,Z7284,Z3390,Z3390⟩,(R (R Z4835 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4880 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1377,(R Z5635 u96 96),Z1377,Z1377⟩,⟨(R u63 Z2409 63),(R Z6748 u77 77),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3503,(R (R Z7332 u77 77) u85 85),Z3503,Z3503⟩⟩,⟨⟨Z485,Z5029,Z485,Z485⟩,⟨Z1732,Z5786,Z1732,Z1732⟩,⟨(R Z2660 u116 116),(R Z6854 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R u69 Z4080 69),(R Z7516 u101 101),(R u69 Z4080 69),(R u69 Z4080 69)⟩⟩,⟨⟨Z778,(R Z5327 u96 96),Z778,Z778⟩,⟨Z1924,Z6176,Z1924,Z1924⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z6973 u70 70) u85 85),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨(R u69 Z4412 69),(R (R Z7687 u85 85) u116 116),(R u69 Z4412 69),(R u69 Z4412 69)⟩⟩,⟨⟨(R Z1047 u5 5),Z5484,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2183,(R Z6512 u101 101),Z2183,Z2183⟩,⟨(R u126 Z3200 126),Z7140,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R Z4743 u76 76),Z7799,(R Z4743 u76 76),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4923,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1459,Z5661,Z1459,Z1459⟩,⟨Z2487,(R Z6768 u77 77),Z2487,Z2487⟩,⟨Z3645,(R Z7378 u77 77),Z3645,Z3645⟩⟩,⟨⟨Z551,(R Z5195 u96 96),Z551,Z551⟩,⟨(R Z1789 u43 43),Z5845,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2691 u20 20),(R Z6871 u101 101),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R u69 Z4216 69),Z7581,(R u69 Z4216 69),(R u69 Z4216 69)⟩⟩,⟨⟨(R u1 Z830 1),Z5374,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1984 7),(R Z6252 u77 77),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z7021 u70 70),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R u69 Z4484 69),(R Z7722 u101 101),(R u69 Z4484 69),(R u69 Z4484 69)⟩⟩,⟨⟨(R u7 Z1139 7),(R Z5511 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2240 107),(R Z6578 u101 101),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3302 126),Z7210,(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R Z4784 u76 76),(R Z7841 u101 101),(R Z4784 u76 76),(R Z4784 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4953 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u63 Z1562 63),Z5698,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2512 57),(R Z6800 u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3757,(R Z7448 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨Z1829,Z5976,Z1829,Z1829⟩,⟨(R u126 Z2803 126),(R Z6900 u70 70),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R u69 Z4292 69),(R Z7619 u101 101),(R u69 Z4292 69),(R u69 Z4292 69)⟩⟩,⟨⟨Z935,Z5423,Z935,Z935⟩,⟨Z2044,Z6336,Z2044,Z2044⟩,⟨(R u121 Z2964 121),(R Z7059 u77 77),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R u69 Z4564 69),(R Z7753 u28 28),(R u69 Z4564 69),(R u69 Z4564 69)⟩⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5559,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u107 Z2271 107),(R Z6664 u101 101),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3355,Z7258,Z3355,Z3355⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z4985 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1663 1),Z5744,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6833 u101 101),Z2611,Z2611⟩,⟨(R (R u69 Z4008 69) u76 76),(R Z7476 u101 101),(R (R u69 Z4008 69) u76 76),(R (R u69 Z4008 69) u76 76)⟩⟩,⟨⟨(R u7 Z713 7),Z5285,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1855,(R Z6048 u70 70),Z1855,Z1855⟩,⟨(R u63 Z2839 63),(R (R Z6934 u70 70) u85 85),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R u69 Z4360 69),(R (R (R Z7650 u28 28) u85 85) u116 116),(R u69 Z4360 69),(R u69 Z4360 69)⟩⟩,⟨⟨(R u84 Z1010 84),Z5444,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7078,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R u69 Z4668 69),Z7775,(R u69 Z4668 69),(R u69 Z4668 69)⟩⟩,⟨⟨Z1317,(R Z5588 u96 96),Z1317,Z1317⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6722 u70 70),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3427,(R (R Z7297 u28 28) u77 77),Z3427,Z3427⟩,(R Z4842 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4885 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1388,(R Z5640 u96 96),Z1388,Z1388⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6755,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3521,(R Z7346 u77 77),Z3521,Z3521⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z5037,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1752,Z5820,Z1752,Z1752⟩,⟨(R Z2664 u116 116),Z6858,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R u69 Z4100 69),Z7532,(R u69 Z4100 69),(R u69 Z4100 69)⟩⟩,⟨⟨Z783,(R Z5344 u96 96),Z783,Z783⟩,⟨Z1937,(R Z6196 u28 28),Z1937,Z1937⟩,⟨Z2908,(R (R Z6982 u28 28) u70 70),Z2908,Z2908⟩,⟨(R (R u69 Z4428 69) u96 96),(R (R Z7695 u28 28) u116 116),(R (R u69 Z4428 69) u96 96),(R (R u69 Z4428 69) u96 96)⟩⟩,⟨⟨Z1079,Z5491,Z1079,Z1079⟩,⟨(R u107 Z2217 107),(R Z6528 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3205 126),(R Z7165 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4747 u76 76),(R Z7813 u116 116),(R Z4747 u76 76),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4937,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5670,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2491,(R (R Z6773 u77 77) u101 101),Z2491,Z2491⟩,⟨Z3661,(R (R Z7385 u77 77) u101 101),Z3661,Z3661⟩⟩,⟨⟨Z561,Z5210,Z561,Z561⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5855,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2735,(R Z6884 u70 70),Z2735,Z2735⟩,⟨(R u69 Z4236 69),(R (R Z7591 u28 28) u101 101),(R u69 Z4236 69),(R u69 Z4236 69)⟩⟩,⟨⟨Z882,Z5379,Z882,Z882⟩,⟨(R u7 Z1992 7),(R (R Z6272 u77 77) u101 101),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z7025 u70 70) u101 101) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R u69 Z4496 69),(R (R Z7735 u28 28) u101 101),(R u69 Z4496 69),(R u69 Z4496 69)⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5517 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z6592,Z2254,Z2254⟩,⟨Z3318,(R Z7229 u85 85),Z3318,Z3318⟩,⟨(R Z4791 u76 76),(R Z7852 u116 116),(R Z4791 u76 76),(R Z4791 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4959,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u63 Z1568 63),Z5703,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2538 121),Z6811,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3824,Z7454,Z3824,Z3824⟩⟩,⟨⟨Z663,(R Z5244 u96 96),Z663,Z663⟩,⟨Z1833,(R Z5992 u28 28),Z1833,Z1833⟩,⟨(R u126 Z2812 126),(R (R Z6918 u70 70) u77 77),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R u69 Z4308 69),Z7623,(R u69 Z4308 69),(R u69 Z4308 69)⟩⟩,⟨⟨(R Z942 u20 20),Z5428,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2052,Z6360,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7063 u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R u69 Z4580 69),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u69 Z4580 69),(R u69 Z4580 69)⟩⟩,⟨⟨(R u57 Z1244 57),Z5563,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2279,(R Z6684 u116 116),Z2279,Z2279⟩,⟨Z3373,(R Z7263 u116 116),Z3373,Z3373⟩,(R (R Z4813 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z405 1),(R Z4989 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1677 1),Z5763,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2619,(R (R Z6842 u28 28) u101 101),Z2619,Z2619⟩,⟨(R (R u69 Z4028 69) u76 76),(R Z7481 u116 116),(R (R u69 Z4028 69) u76 76),(R (R u69 Z4028 69) u76 76)⟩⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1865 u116 116),(R Z6068 u70 70),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2852,(R (R Z6940 u70 70) u101 101),Z2852,Z2852⟩,⟨(R (R u69 Z4372 69) u96 96),(R Z7659 u85 85),(R (R u69 Z4372 69) u96 96),(R (R u69 Z4372 69) u96 96)⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5454,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6468 u85 85),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7090,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨(R u69 Z4688 69),(R Z7782 u101 101),(R u69 Z4688 69),(R u69 Z4688 69)⟩⟩,⟨⟨(R Z1337 u94 94),(R Z5595 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2382 126),Z6731,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R (R Z7301 u77 77) u101 101),Z3445,Z3445⟩,(R Z4852 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4890 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1392,(R Z5645 u96 96),Z1392,Z1392⟩,⟨Z2463,Z6759,Z2463,Z2463⟩,⟨Z3546,(R (R Z7353 u28 28) u77 77),Z3546,Z3546⟩⟩,⟨⟨Z499,Z5042,Z499,Z499⟩,⟨(R (R Z1761 u66 66) u97 97),Z5829,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2669,(R Z6863 u101 101),Z2669,Z2669⟩,⟨(R u69 Z4116 69),(R Z7550 u116 116),(R u69 Z4116 69),(R u69 Z4116 69)⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),Z5352,(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨Z1962,Z6216,Z1962,Z1962⟩,⟨(R Z2925 u116 116),(R (R Z6994 u28 28) u70 70),(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨(R (R u69 Z4448 69) u96 96),Z7704,(R (R u69 Z4448 69) u96 96),(R (R u69 Z4448 69) u96 96)⟩⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5496,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2223 107),(R (R Z6546 u28 28) u101 101),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u63 Z3229 63),(R (R Z7182 u77 77) u101 101),(R u63 Z3229 63),(R u63 Z3229 63)⟩,⟨(R (R Z4771 u76 76) u96 96),Z7823,(R (R Z4771 u76 76) u96 96),(R (R Z4771 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z265,Z4942,Z265,Z265⟩,⟨(R (R Z1495 u85 85) u94 94),Z5685,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2499,Z6785,Z2499,Z2499⟩,⟨Z3670,(R Z7396 u77 77),Z3670,Z3670⟩⟩,⟨⟨Z602,Z5218,Z602,Z602⟩,⟨Z1821,Z5863,Z1821,Z1821⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z6889 u70 70) u85 85),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4248 69),(R Z7599 u101 101),(R u69 Z4248 69),(R u69 Z4248 69)⟩⟩,⟨⟨(R Z888 u20 20),Z5406,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z6288 u77 77) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7043 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R u69 Z4524 69),(R Z7741 u28 28),(R u69 Z4524 69),(R u69 Z4524 69)⟩⟩,⟨⟨Z1184,Z5524,Z1184,Z1184⟩,⟨Z2258,(R Z6632 u101 101),Z2258,Z2258⟩,⟨Z3323,(R Z7242 u101 101),Z3323,Z3323⟩,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4968,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5725,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2576,(R Z6821 u85 85),Z2576,Z2576⟩,⟨(R u69 Z3966 69),Z7458,(R u69 Z3966 69),(R u69 Z3966 69)⟩⟩,⟨⟨Z691,Z5250,Z691,Z691⟩,⟨Z1837,Z6012,Z1837,Z1837⟩,⟨(R u126 Z2818 126),(R (R (R Z6922 u28 28) u70 70) u77 77),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R u69 Z4324 69),(R (R Z7633 u28 28) u85 85),(R u69 Z4324 69),(R u69 Z4324 69)⟩⟩,⟨⟨(R u84 Z997 84),(R Z5435 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2068,Z6408,Z2068,Z2068⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7070 u85 85),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R u69 Z4632 69),(R Z7762 u28 28),(R u69 Z4632 69),(R u69 Z4632 69)⟩⟩,⟨⟨(R u121 Z1265 121),Z5575,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2294 u76 76),Z6708,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3384,(R Z7279 u101 101),Z3384,Z3384⟩,(R (R Z4831 u76 76) u96 96)⟩⟩,⟨⟨⟨Z452,Z5006,Z452,Z452⟩,⟨Z1717,Z5771,Z1717,Z1717⟩,⟨Z2632,(R (R Z6846 u28 28) u116 116),Z2632,Z2632⟩,⟨(R Z4041 u76 76),(R Z7495 u101 101),(R Z4041 u76 76),(R Z4041 u76 76)⟩⟩,⟨⟨Z758,Z5310,Z758,Z758⟩,⟨(R Z1870 u116 116),(R Z6088 u70 70),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R Z6949 u28 28) u70 70),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨(R u69 Z4384 69),(R Z7668 u85 85),(R u69 Z4384 69),(R u69 Z4384 69)⟩⟩,⟨⟨Z1027,Z5465,Z1027,Z1027⟩,⟨Z2145,(R Z6480 u85 85),Z2145,Z2145⟩,⟨(R Z3121 u116 116),(R Z7122 u101 101),(R Z3121 u116 116),(R Z3121 u116 116)⟩,⟨(R u69 Z4712 69),(R Z7786 u101 101),(R u69 Z4712 69),(R u69 Z4712 69)⟩⟩,⟨⟨Z1358,(R Z5606 u96 96),Z1358,Z1358⟩,⟨(R u126 Z2390 126),Z6737,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,(R (R Z7308 u77 77) u85 85),Z3470,Z3470⟩,(R Z4860 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4866 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1372,(R Z5632 u96 96),Z1372,Z1372⟩,⟨Z2403,Z6743,Z2403,Z2403⟩,⟨Z3498,(R (R Z7326 u77 77) u101 101),Z3498,Z3498⟩⟩,⟨⟨Z462,Z5017,Z462,Z462⟩,⟨Z1726,Z5780,Z1726,Z1726⟩,⟨Z2651,Z6851,Z2651,Z2651⟩,⟨(R u69 Z4068 69),(R (R Z7506 u85 85) u101 101),(R u69 Z4068 69),(R u69 Z4068 69)⟩⟩,⟨⟨Z774,Z5319,Z774,Z774⟩,⟨(R Z1894 u5 5),(R Z6162 u116 116),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2885,(R (R Z6965 u70 70) u101 101),Z2885,Z2885⟩,⟨(R u69 Z4404 69),(R (R (R Z7676 u85 85) u101 101) u116 116),(R u69 Z4404 69),(R u69 Z4404 69)⟩⟩,⟨⟨Z1041,Z5481,Z1041,Z1041⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6500,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3195 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R (R Z4738 u76 76) u96 96),Z7795,(R (R Z4738 u76 76) u96 96),(R (R Z4738 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4898 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1435 84),Z5655,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6764 u77 77),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3633,(R Z7367 u77 77),Z3633,Z3633⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),Z5051,(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1771,Z5838,Z1771,Z1771⟩,⟨Z2678,Z6868,Z2678,Z2678⟩,⟨Z4205,(R Z7571 u85 85),Z4205,Z4205⟩⟩,⟨⟨(R u1 Z825 1),Z5361,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6240 u77 77),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R Z2930 u116 116),(R (R Z7007 u70 70) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨(R (R u69 Z4464 69) u96 96),(R Z7719 u101 101),(R (R u69 Z4464 69) u96 96),(R (R u69 Z4464 69) u96 96)⟩⟩,⟨⟨(R u7 Z1132 7),Z5506,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2237 107),(R Z6568 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7200 u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨(R Z4779 u76 76),Z7831,(R Z4779 u76 76),(R Z4779 u76 76)⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4949,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1555,Z5694,Z1555,Z1555⟩,⟨Z2506,(R Z6791 u116 116),Z2506,Z2506⟩,⟨Z3727,(R Z7444 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R Z621 u5 5),Z5224,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1826,Z5964,Z1826,Z1826⟩,⟨(R (R Z2770 u85 85) u101 101),(R Z6896 u70 70),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨(R u69 Z4276 69),Z7615,(R u69 Z4276 69),(R u69 Z4276 69)⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5419,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2038,Z6316,Z2038,Z2038⟩,⟨(R u121 Z2961 121),(R Z7055 u77 77),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R u69 Z4544 69),(R Z7749 u28 28),(R u69 Z4544 69),(R u69 Z4544 69)⟩⟩,⟨⟨(R Z1205 u20 20),Z5540,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2263 u43 43),Z6652,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3351,(R Z7252 u28 28),Z3351,Z3351⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z4979 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5738,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),(R Z6828 u85 85),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R (R u69 Z3996 69) u76 76),Z7469,(R (R u69 Z3996 69) u76 76),(R (R u69 Z3996 69) u76 76)⟩⟩,⟨⟨(R (R Z704 u70 70) u94 94),Z5269,(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨Z1849,(R Z6036 u70 70),Z1849,Z1849⟩,⟨(R u63 Z2830 63),(R (R Z6927 u70 70) u77 77),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R u69 Z4348 69),(R (R Z7645 u28 28) u85 85),(R u69 Z4348 69),(R u69 Z4348 69)⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5440 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6436,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u121 Z3048 121),Z7075,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R u69 Z4656 69),(R Z7770 u101 101),(R u69 Z4656 69),(R u69 Z4656 69)⟩⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5582,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6716 u70 70),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3413,(R Z7285 u116 116),Z3413,Z3413⟩,(R (R Z4836 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4881 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1379,(R Z5636 u96 96),Z1379,Z1379⟩,⟨(R u63 Z2415 63),Z6751,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3505,(R (R (R Z7337 u77 77) u85 85) u101 101),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),Z5033,(R (R (R Z487 u66 66) u73 73) u76 76),(R (R (R Z487 u66 66) u73 73) u76 76)⟩,⟨Z1736,Z5817,Z1736,Z1736⟩,⟨(R Z2661 u116 116),Z6855,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R u69 Z4084 69),(R Z7524 u28 28),(R u69 Z4084 69),(R u69 Z4084 69)⟩⟩,⟨⟨Z779,Z5328,Z779,Z779⟩,⟨Z1925,Z6184,Z1925,Z1925⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z6975 u70 70) u85 85),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨Z4413,(R Z7690 u28 28),Z4413,Z4413⟩⟩,⟨⟨(R Z1049 u5 5),Z5485,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2185,Z6516,Z2185,Z2185⟩,⟨(R u126 Z3201 126),(R Z7143 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4744 u76 76),(R Z7801 u116 116),(R Z4744 u76 76),(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4927,Z163,Z163⟩,⟨Z1461,Z5664,Z1461,Z1461⟩,⟨Z2488,(R Z6770 u77 77),Z2488,Z2488⟩,⟨Z3647,(R Z7382 u77 77),Z3647,Z3647⟩⟩,⟨⟨Z553,Z5196,Z553,Z553⟩,⟨(R Z1790 u43 43),Z5848,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2692 u20 20),Z6874,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R u69 Z4224 69),(R Z7582 u101 101),(R u69 Z4224 69),(R u69 Z4224 69)⟩⟩,⟨⟨Z864,Z5375,Z864,Z864⟩,⟨(R u7 Z1986 7),(R (R Z6256 u28 28) u77 77),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R (R Z7022 u70 70) u101 101),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4485,Z7731,Z4485,Z4485⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5513 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2241 107),(R Z6580 u101 101),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3304 126),Z7218,(R u126 Z3304 126),(R u126 Z3304 126)⟩,⟨(R Z4787 u76 76),(R (R Z7842 u101 101) u116 116),(R Z4787 u76 76),(R Z4787 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4955,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u63 Z1563 63),Z5699,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2518 57),Z6803,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3799,(R Z7449 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z653,(R Z5235 u96 96),Z653,Z653⟩,⟨Z1830,Z5980,Z1830,Z1830⟩,⟨(R u126 Z2806 126),(R (R Z6901 u70 70) u77 77),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R u69 Z4296 69),(R Z7620 u101 101),(R u69 Z4296 69),(R u69 Z4296 69)⟩⟩,⟨⟨(R Z938 u20 20),Z5424,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2046,Z6340,Z2046,Z2046⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7060 u77 77),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R u69 Z4568 69),(R (R Z7754 u28 28) u101 101),(R u69 Z4568 69),(R u69 Z4568 69)⟩⟩,⟨⟨Z1235,Z5560,Z1235,Z1235⟩,⟨(R u107 Z2273 107),(R (R Z6668 u101 101) u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,(R Z7259 u101 101),Z3357,Z3357⟩,(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z4986 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),Z5745,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u116 116),(R Z6839 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R (R u69 Z4012 69) u76 76),(R (R Z7477 u101 101) u116 116),(R (R u69 Z4012 69) u76 76),(R (R u69 Z4012 69) u76 76)⟩⟩,⟨⟨(R u7 Z714 7),Z5286,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1857,(R Z6052 u70 70),Z1857,Z1857⟩,⟨(R u63 Z2842 63),(R Z6937 u70 70),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4361,(R Z7653 u85 85),Z4361,Z4361⟩⟩,⟨⟨(R u84 Z1013 84),Z5447,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2089 57),(R Z6452 u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7079,Z3071,Z3071⟩,⟨(R u69 Z4676 69),(R Z7776 u101 101),(R u69 Z4676 69),(R u69 Z4676 69)⟩⟩,⟨⟨Z1322,(R Z5591 u96 96),Z1322,Z1322⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6724 u70 70),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3428,(R Z7298 u77 77),Z3428,Z3428⟩,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4886 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1389,(R Z5641 u96 96),Z1389,Z1389⟩,⟨Z2454,Z6756,Z2454,Z2454⟩,⟨Z3522,(R (R Z7347 u77 77) u101 101),Z3522,Z3522⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),Z5038,(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1755,Z5825,Z1755,Z1755⟩,⟨Z2665,Z6859,Z2665,Z2665⟩,⟨(R u69 Z4104 69),(R Z7533 u101 101),(R u69 Z4104 69),(R u69 Z4104 69)⟩⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R Z5348 u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6200,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2914,(R Z6983 u70 70),Z2914,Z2914⟩,⟨(R (R u69 Z4432 69) u96 96),Z7698,(R (R u69 Z4432 69) u96 96),(R (R u69 Z4432 69) u96 96)⟩⟩,⟨⟨Z1082,Z5492,Z1082,Z1082⟩,⟨(R u107 Z2219 107),Z6532,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3207 126),(R Z7173 u77 77),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4748 u76 76),(R Z7819 u101 101),(R Z4748 u76 76),(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨Z261,(R Z4939 u96 96),Z261,Z261⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5680,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2495,(R Z6774 u77 77),Z2495,Z2495⟩,⟨Z3663,(R (R (R Z7386 u77 77) u101 101) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z564,Z5212,Z564,Z564⟩,⟨Z1818,Z5857,Z1818,Z1818⟩,⟨Z2738,(R (R Z6885 u70 70) u77 77),Z2738,Z2738⟩,⟨(R u69 Z4240 69),(R Z7593 u28 28),(R u69 Z4240 69),(R u69 Z4240 69)⟩⟩,⟨⟨Z884,Z5380,Z884,Z884⟩,⟨(R u7 Z1993 7),(R Z6276 u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),(R Z7037 u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R u69 Z4504 69),(R Z7737 u28 28),(R u69 Z4504 69),(R u69 Z4504 69)⟩⟩,⟨⟨(R u7 Z1148 7),(R Z5518 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,(R Z6596 u116 116),Z2255,Z2255⟩,⟨Z3319,(R (R Z7232 u85 85) u101 101),Z3319,Z3319⟩,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4963,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1569 63),Z5705,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2544 121),(R Z6812 u101 101),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3854,(R Z7455 u101 101),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5245 u96 96),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1834,Z5996,Z1834,Z1834⟩,⟨(R u126 Z2813 126),(R (R Z6919 u70 70) u77 77),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R u69 Z4316 69),Z7626,(R u69 Z4316 69),(R u69 Z4316 69)⟩⟩,⟨⟨Z943,Z5429,Z943,Z943⟩,⟨Z2053,(R Z6364 u28 28),Z2053,Z2053⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7064 u77 77),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R u69 Z4584 69),(R (R Z7758 u28 28) u101 101),(R u69 Z4584 69),(R u69 Z4584 69)⟩⟩,⟨⟨(R u57 Z1245 57),Z5564,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2280,Z6688,Z2280,Z2280⟩,⟨Z3375,(R Z7270 u116 116),Z3375,Z3375⟩,(R Z4824 u76 76)⟩⟩,⟨⟨⟨Z440,Z4992,Z440,Z440⟩,⟨(R u1 Z1678 1),Z5765,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2620,(R Z6843 u28 28),Z2620,Z2620⟩,⟨(R (R u69 Z4032 69) u76 76),(R Z7488 u116 116),(R (R u69 Z4032 69) u76 76),(R (R u69 Z4032 69) u76 76)⟩⟩,⟨⟨(R u7 Z722 7),Z5301,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1867 u116 116),(R Z6076 u70 70),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6941 u70 70),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨(R u69 Z4376 69),(R (R Z7661 u85 85) u101 101),(R u69 Z4376 69),(R u69 Z4376 69)⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5456,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2115 121),(R (R Z6470 u85 85) u101 101),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u116 116),(R (R Z7108 u28 28) u85 85),(R Z3118 u116 116),(R Z3118 u116 116)⟩,⟨(R u69 Z4696 69),(R Z7783 u101 101),(R u69 Z4696 69),(R u69 Z4696 69)⟩⟩,⟨⟨(R Z1339 u94 94),(R Z5596 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2384 126),(R Z6732 u77 77),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R Z7302 u77 77),Z3446,Z3446⟩,(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4891 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1393,(R Z5647 u96 96),Z1393,Z1393⟩,⟨Z2472,Z6760,Z2472,Z2472⟩,⟨Z3550,(R (R (R Z7356 u28 28) u77 77) u101 101),Z3550,Z3550⟩⟩,⟨⟨Z514,Z5044,Z514,Z514⟩,⟨(R (R Z1762 u66 66) u97 97),Z5830,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2671,Z6864,Z2671,Z2671⟩,⟨(R u69 Z4192 69),(R Z7552 u101 101),(R u69 Z4192 69),(R u69 Z4192 69)⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z5353,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R Z1971 u101 101),Z6220,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R Z2926 u116 116),(R (R (R Z6995 u28 28) u70 70) u101 101),(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R (R u69 Z4452 69) u96 96),(R Z7706 u101 101),(R (R u69 Z4452 69) u96 96),(R (R u69 Z4452 69) u96 96)⟩⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5497,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨(R u107 Z2224 107),(R (R Z6548 u28 28) u101 101),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u63 Z3230 63),(R Z7185 u77 77),(R u63 Z3230 63),(R u63 Z3230 63)⟩,⟨(R Z4774 u76 76),(R Z7825 u116 116),(R Z4774 u76 76),(R Z4774 u76 76)⟩⟩⟩,⟨⟨⟨Z267,Z4944,Z267,Z267⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5687,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨Z2500,Z6786,Z2500,Z2500⟩,⟨Z3689,(R Z7405 u101 101),Z3689,Z3689⟩⟩,⟨⟨Z603,Z5219,Z603,Z603⟩,⟨Z1822,Z5864,Z1822,Z1822⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6892 u70 70),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R u69 Z4260 69),Z7602,(R u69 Z4260 69),(R u69 Z4260 69)⟩⟩,⟨⟨(R u84 Z901 84),Z5409,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2030,(R Z6292 u77 77),Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z7044,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R u69 Z4528 69),(R (R Z7742 u28 28) u101 101),(R u69 Z4528 69),(R u69 Z4528 69)⟩⟩,⟨⟨Z1191,Z5527,Z1191,Z1191⟩,⟨Z2259,Z6636,Z2259,Z2259⟩,⟨Z3325,Z7247,Z3325,Z3325⟩,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4971,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z5729,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6822 u85 85),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R u69 Z3976 69) u76 76),(R Z7459 u116 116),(R (R u69 Z3976 69) u76 76),(R (R u69 Z3976 69) u76 76)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5251,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z1838,Z6016,Z1838,Z1838⟩,⟨Z2821,(R (R Z6923 u70 70) u77 77),Z2821,Z2821⟩,⟨(R u69 Z4328 69),(R Z7634 u85 85),(R u69 Z4328 69),(R u69 Z4328 69)⟩⟩,⟨⟨(R u84 Z998 84),(R Z5436 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2070,Z6416,Z2070,Z2070⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7071,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R u69 Z4636 69),(R (R Z7764 u28 28) u116 116),(R u69 Z4636 69),(R u69 Z4636 69)⟩⟩,⟨⟨(R u121 Z1268 121),Z5577,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R Z6712 u116 116),Z2295,Z2295⟩,⟨Z3385,(R Z7280 u101 101),Z3385,Z3385⟩,(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨Z453,Z5010,Z453,Z453⟩,⟨Z1718,Z5772,Z1718,Z1718⟩,⟨Z2633,(R Z6847 u28 28),Z2633,Z2633⟩,⟨(R (R u69 Z4044 69) u76 76),(R Z7499 u116 116),(R (R u69 Z4044 69) u76 76),(R (R u69 Z4044 69) u76 76)⟩⟩,⟨⟨Z764,Z5313,Z764,Z764⟩,⟨Z1879,(R Z6092 u70 70),Z1879,Z1879⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6950 u70 70),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z4389,(R Z7672 u85 85),Z4389,Z4389⟩⟩,⟨⟨Z1028,Z5467,Z1028,Z1028⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6484 u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R Z3123 u116 116),(R Z7128 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩,⟨(R u69 Z4716 69),Z7788,(R u69 Z4716 69),(R u69 Z4716 69)⟩⟩,⟨⟨(R (R Z1363 u28 28) u155 155),(R Z5610 u96 96),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2391 126),(R Z6738 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,(R Z7309 u77 77),Z3471,Z3471⟩,(R Z4861 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28500 ok28500)
