import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s38841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 936853182003937342) (lf 57349)) (node (lf 10625756967207516209168) (lf 1026940568519524359) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356211743) (lf 1008916274136842312) (lf 35738356211743) (lf 35738356211743)) (node (lf 1004422578034032798) (lf 101164196823048) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 9740205138888510980100) (lf 3342663) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515685) (lf 136349643423864) (lf 1515685) (lf 1515685)) (node (lf 98531217821732469624815622) (lf 136353804124246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16711999717) (lf 6124994649384040972300) (lf 16711999717) (lf 16711999717))) (node (node (lf 3288473609) (lf 3539321) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8855337969871575646252) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 1103458883646619656) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090831) (lf 828753600967917590) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84122774184073) (lf 1080962874132037643) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 981883683269722164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118211661586583) (lf 134702523793446) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161176) (lf 882795692824231972) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1080992560946429963) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028272) (lf 8855419050058031251528) (lf 175926223028272) (lf 175926223028272)) (node (lf 17181712606) (lf 6494019600652427411464) (lf 17181712606) (lf 17181712606))) (node (node (lf 1269899) (lf 3178841) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 8486367050803601473564) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964805) (lf 128658162139236) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040009) (lf 882782497342226444) (lf 2040009) (lf 2040009))) (node (node (lf 1812127763) (lf 136348502523915) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 136350985551916) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 1103512759717183496) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 936831191771381782) (lf 16175194349) (lf 16175194349))) (node (node (lf 120407060603027) (lf 1008911876090232839) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 1026920777310109750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248486510664) (lf 1103489672657010736) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 17249018097) (lf 1071957877524906022) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 963880281621315656) (lf 15369281669) (lf 15369281669)) (node (lf 5570601027) (lf 9150666034429723279432) (lf 5570601027) (lf 5570601027)) (node (lf 15772442787) (lf 7674701293364533772296) (lf 15772442787) (lf 15772442787))) (node (node (lf 139271) (lf 3539301) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 117658213859356) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 8855446079352376918102) (lf 14027399365) (lf 14027399365)) (node (lf 1071986469458690250) (lf 1071957875780075532) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 99516339626131) (lf 810733698323546123) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 8412535051706494795828) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 1103489670912180246) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023669) (lf 909820588183601184) (lf 2023669) (lf 2023669))) (node (node (lf 103914386137229) (lf 622599) (lf 103914386137229) (lf 103914386137229)) (node (lf 136902151184565) (lf 8855419040162426601526) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410617757850) (lf 1103512763341062206) (lf 120410617757850) (lf 120410617757850)) (node (lf 3449251) (lf 936849889374634032) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 1008923974476496982) (lf 12282355879) (lf 12282355879)) (node (lf 11953832472922519257092) (lf 1080983764853276748) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911075) (lf 666609712812425228) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302667) (lf 3408241) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 98967589650476) (lf 3288719399) (lf 3288719399)) (node (lf 1053955576127045770) (lf 1080983765792981082) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856929839) (lf 7674728321559367811092) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10256777031044682629126) (lf 11543085067) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 169328347856916) (lf 1026919677798481972) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430134467) (lf 134702925594656) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 114355115524128) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858207) (lf 15301640199) (lf 6375858207) (lf 6375858207)) (node (lf 104466222563482) (lf 119859653066816) (lf 104466222563482) (lf 104466222563482)) (node (lf 105784551419033653416149022) (lf 5460866824533992112136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 1071964475802632260) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548869) (lf 3326235) (lf 8781587035567761784900) (lf 548869)) (node (lf 2886000675) (lf 1080983764853276679) (lf 2886000675) (lf 2886000675)) (node (lf 69823216672815) (lf 1117002666804346952) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338081) (lf 936823494652723208) (lf 6510338081) (lf 6510338081))) (node (node (lf 110511187370117) (lf 3195211) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450121) (lf 8043555121041219354652) (lf 1450121) (lf 1450121)) (node (lf 118211393167559) (lf 126458467762266) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175128777) (lf 7305586270103599759372) (lf 16175128777) (lf 16175128777))) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 981879282807177260) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 134699301470216) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317913796814) (lf 891813891356016662) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84122707067016) (lf 900819985864507403) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015777091751) (lf 7379562420672666271798) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1103492970520854566) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105589) (lf 999889283538681892) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 1117024658043895920) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691389105) (lf 1008916276150272072) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 7674638242969750470664) (lf 6913040483) (lf 6913040483))) (node (node (lf 80999653353768227677749252) (lf 3162463) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15771984035) (lf 8265042150715703230492) (lf 15771984035) (lf 15771984035)) (node (lf 48933166964745) (lf 128658296356966) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 1071933684510359564) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161191059) (lf 105563317338119) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 8412697176895033917484) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395977) (lf 1103489670241091596) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194321) (lf 7231862351899992031258) (lf 16175194321) (lf 16175194321))) (node (node (lf 1286173) (lf 105562176995392) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 123157516910646) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376087627) (lf 134702926594110) (lf 6376087627) (lf 6376087627)) (node (lf 17248952513) (lf 7674737338654227218470) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 1245260) (lf 125906229436549) (lf 125906229436549)) (node (lf 13356277955) (lf 15033172044) (lf 13356277955) (lf 13356277955)) (node (lf 195719848542276) (lf 882780299661443080) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 253963) (lf 3457383) (lf 253963) (lf 253963)) (node (lf 130303739125901) (lf 126454307012636) (lf 130303739125901) (lf 130303739125901)) (node (lf 936859236700815496) (lf 9150639020528540401750) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071985919098699946) (lf 828747003763834900) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 99516339626117) (lf 85767007469579) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 8043645206227906461748) (lf 12282405043) (lf 12282405043)) (node (lf 1080978823360086160) (lf 1103473178505953306) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023651) (lf 114361557975072) (lf 2023651) (lf 2023651))) (node (node (lf 846763051944411276) (lf 123151745384455) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711688377) (lf 109964048269376) (lf 16711688377) (lf 16711688377)) (node (lf 745501) (lf 134703328460868) (lf 745501) (lf 745501)) (node (lf 3178761) (lf 7674737344151785357360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 117657945751638) (lf 12416508069) (lf 12416508069)) (node (lf 125357748953282) (lf 1053965465221333068) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040911015) (lf 6493920523659648335884) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433735) (lf 3539313) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 100067101294636) (lf 4228243499) (lf 4228243499)) (node (lf 5436448843) (lf 9150621011627589025888) (lf 5436448843) (lf 5436448843)) (node (lf 69826572574767) (lf 7674755343157132083220) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615582834835) (lf 1053936877918584843) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 119858847760436) (lf 99517816152213) (lf 99517816152213)) (node (lf 981902380672499858) (lf 16442392608) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800631) (lf 7453232293481722200100) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819095703) (lf 15435874315) (lf 12819095703) (lf 12819095703)) (node (lf 1581245) (lf 128655746220096) (lf 1581245) (lf 1581245)) (node (lf 123710025195735) (lf 7305541231908302716936) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293455) (lf 936859785516154954) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 1071965570348023878) (lf 286731)) (node (lf 15235063971) (lf 1053965465221333003) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 123158724870216) (lf 12953575599) (lf 12953575599)) (node (lf 6510288977) (lf 6493992579054663139336) (lf 6510288977) (lf 6510288977))) (node (node (lf 13490135177) (lf 3211601) (lf 13490135177) (lf 13490135177)) (node (lf 10994466657705893576714) (lf 98966515908636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127008023109831) (lf 14630764634) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892553) (lf 6272586616372495335436) (lf 1892553) (lf 1892553))) (node (node (lf 11879456905) (lf 3473791) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 94566456328236) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448523) (lf 134702523547656) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 999900282413105174) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 101165338624136) (lf 12214951990) (lf 101165338624136) (lf 101165338624136)) (node (lf 135802102669479) (lf 109963377180726) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 134702523826218) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007229) (lf 8191147093527231856678) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1335435) (lf 3309867) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 94568201568300) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595545776) (lf 9150611991234194735176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 891813890416492552) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 9150485866255372320796) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852041) (lf 131957099724906) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407546245347) (lf 7453250294686092181516) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 12013756563) (lf 117657945825366) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 1008900882987483180) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 1103473178103300116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177937) (lf 936849887898239002) (lf 16175177937) (lf 16175177937))) (node (node (lf 15944730714125) (lf 13422362635) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 131953610063926) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 134704134553680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 999890383050309670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 14630977626) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624729795) (lf 16107044940) (lf 13624729795) (lf 13624729795)) (node (lf 15906676933) (lf 8191246156226359771144) (lf 15906676933) (lf 15906676933))) (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 10470015004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 58829979623499) (lf 8855446081551400173658) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 7674593213570546450452) (lf 16175177957) (lf 16175177957))) (node (node (lf 810731505810817156) (lf 1053928081825431563) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499315) (lf 8265042163909842763828) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 1103490770692259866) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 891817184522125344) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 131950455947340) (lf 2214846487) (lf 2214846487)) (node (lf 12819341483) (lf 8633977051981774651456) (lf 12819341483) (lf 12819341483)) (node (lf 1826911) (lf 134703462678598) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 999895880608448560) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3227973) (lf 581639) (lf 581639)) (node (lf 1450151) (lf 1080987066072694880) (lf 1450151) (lf 1450151)) (node (lf 125357547602052) (lf 1117024657037197388) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 3539315) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 7379562415175108132908) (lf 7449600047) (lf 7449600047)) (node (lf 5167996941) (lf 1117015861346893920) (lf 5167996941) (lf 5167996941)) (node (lf 69826438324303) (lf 855766396733489174) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118209782161559) (lf 1116987274916986924) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 128654940913716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 1103486373316771876) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 765702102512386084) (lf 16712130743) (lf 16712130743))) (node (node (lf 53330676293663) (lf 16107044875) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559221) (lf 963875881829974080) (lf 12953559221) (lf 12953559221)) (node (lf 123710025162911) (lf 7305577260705321746440) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227925) (lf 1071971072872398928) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1117018060974129252) (lf 15235113123) (lf 15235113123)) (node (lf 12819292319) (lf 131954818023496) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738332016672) (lf 7231871349203642138632) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 221195) (lf 3342673) (lf 221195) (lf 221195)) (node (lf 10994736874783047434250) (lf 100066027552796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8486466157489772093574) (lf 131956428636256) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2040037) (lf 747674506507845644) (lf 2040037) (lf 2040037))) (node (node (lf 1204243) (lf 109960223064075) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 125355869110316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713616) (lf 882787996242837526) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10404368998033136959498) (lf 900825483422728199) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135802505322663) (lf 8855337975369133785142) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 1103503965905731626) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 909828290939273254) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1597603) (lf 3457325) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 1053942378564239414) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620096901296) (lf 1035937873914544200) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15772475619) (lf 999900281473581064) (lf 15772475619) (lf 15772475619))) (node (node (lf 774698310208405636) (lf 3375461) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351106279510458404) (lf 1035913683047907356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 110514274869385) (lf 16107159664) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962059) (lf 792710506137124876) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 29139004465171) (lf 136349643497592) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 1116987274044571692) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573321) (lf 134700240994326) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 101166210138144) (lf 974947) (lf 974947))) (node (node (lf 1946329101) (lf 1080973869248479239) (lf 1946329101) (lf 1946329101)) (node (lf 16711622839) (lf 8855401025763917086774) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 1103489673596534846) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 7453367404769078444074) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 15704719466) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235375299) (lf 1117010363385823308) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 999873890375893000) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 8634085118581622439964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129206509461699) (lf 8855464095949909688410) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 882806691967041556) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 900814488306286603) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466515) (lf 900818889976905780) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 134701180551200) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 891820483057057824) (lf 2007269) (lf 2007269))) (node (node (lf 4228112411) (lf 14630469643) (lf 4228112411) (lf 4228112411)) (node (lf 12819259547) (lf 963875879145537600) (lf 12819259547) (lf 12819259547)) (node (lf 69825364451415) (lf 134704133767248) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 999903583229689918) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (node (lf 12416589989) (lf 1117019161626607718) (lf 12416589989) (lf 12416589989)) (node (lf 56630687899719) (lf 125358687682646) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 3424633) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 900814488574951468) (lf 16040468655) (lf 16040468655)) (node (lf 5167947789) (lf 1117019159881777254) (lf 5167947789) (lf 5167947789)) (node (lf 110620845065368920025317422) (lf 6125057705276382412822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7895918115861830975622) (lf 12080701492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 8412679166894570913844) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 134701180977188) (lf 52232641372183) (lf 52232641372183)) (node (lf 1117028512710705334) (lf 936849888569327652) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10625756950164884652048) (lf 1032203) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12685058205) (lf 9150620994035402981440) (lf 12685058205) (lf 12685058205)) (node (lf 8265145767599913156766) (lf 7231799291609604079624) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227927) (lf 882809986475393086) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 90117) (lf 3195163) (lf 7674737355146901635140) (lf 90117)) (node (lf 1335331) (lf 1026940568519524363) (lf 1335331) (lf 1335331)) (node (lf 69823350956087) (lf 1035937872303718472) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 855758700152094728) (lf 1843297) (lf 1843297))) (node (node (lf 1188989884648439812) (lf 3408201) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1351817) (lf 7379472334386467536924) (lf 1351817) (lf 1351817)) (node (lf 98531217821735768226848774) (lf 14362329174) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023753) (lf 6272568601973985820684) (lf 15504023753) (lf 15504023753))) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 9150485875051465343020) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 1103463281693196296) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 6494019608349008805910) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715094462613) (lf 1116991672695062580) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512780695877238806) (lf 8855464075059188760628) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 1103486373450989606) (lf 135804653068487) (lf 135804653068487)) (node (lf 25233924184) (lf 7674737337554715590692) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 1335429) (lf 3260711) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 1117021359509012586) (lf 55528894275589) (lf 55528894275589)) (node (lf 175926223028256) (lf 9150566955237920948296) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668560) (lf 7453250292487068925960) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1400971) (lf 3227993) (lf 1400971) (lf 1400971)) (node (lf 15772000427) (lf 864776898818342940) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 131956697071716) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664420122824) (lf 891789696731185164) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10134659219) (lf 9060728843) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 11543756844) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107217) (lf 101165404782618) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14698127515) (lf 1035933474257108999) (lf 14698127515) (lf 14698127515)) (node (lf 9076626847213796245654) (lf 1116992771199696950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987498056) (lf 1103490772168654896) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17249018081) (lf 7305793449980110340134) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3260721) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 1008916277895102536) (lf 99517413499013) (lf 99517413499013)) (node (lf 5033746499) (lf 1080973870188331080) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 855758701897170952) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253969) (lf 3359079) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 119857237147676) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 9150593984532266614870) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458690218) (lf 7453340366678639755276) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 86321931657349) (lf 819740897712504843) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 819754096684089396) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 134700241453078) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007267) (lf 104465953177632) (lf 2007267) (lf 2007267))) (node (node (lf 86321998758028) (lf 1105996) (lf 86321998758028) (lf 86321998758028)) (node (lf 12416622745) (lf 9150620988537844842550) (lf 12416622745) (lf 12416622745)) (node (lf 999919527894007962) (lf 1103490773510832196) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3482023) (lf 101166881636400) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 1026938372986011734) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 1117012562409111628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007367) (lf 6051198665889813790732) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433739) (lf 3441009) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 8043591158634331406380) (lf 4228259887) (lf 4228259887)) (node (lf 1053962173398212746) (lf 1117012562812010586) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826572574823) (lf 882786896731209748) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256777044238822162438) (lf 981879282806915079) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387137825643986964) (lf 1035926877187440692) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 134703328296992) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 1071971067906097184) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (node (lf 104466222497946) (lf 123158187999296) (lf 104466222497946) (lf 104466222497946)) (node (lf 105785658228184424664121374) (lf 630578716770140168) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 936857586492899398) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155655) (lf 3178785) (lf 999906875724726340) (lf 155655)) (node (lf 3422871587) (lf 1080983764853276683) (lf 3422871587) (lf 3422871587)) (node (lf 69823216672799) (lf 109959619117128) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018385) (lf 74772696530952) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10268844169) (lf 3244363) (lf 10268844169) (lf 10268844169)) (node (lf 1515657) (lf 8486276978811053899804) (lf 1515657) (lf 1515657)) (node (lf 127008023060679) (lf 128657491050586) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974503) (lf 8781325796003048243212) (lf 1974503) (lf 1974503))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 62125695688749) (lf 1008900880974053420) (lf 62125695688749) (lf 62125695688749)) (node (lf 6375989319) (lf 1103472077786349576) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796782) (lf 909828289865531414) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 101165338640532) (lf 100060658843659) (lf 101165338640532) (lf 101165338640532)) (node (lf 105015777091735) (lf 105565330604086) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951430) (lf 134701315194918) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105581) (lf 1071946878650351652) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 131950456062064) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744825) (lf 8486529204579442917448) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 792708307113869320) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000833945388945089052676) (lf 3211615) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 8412616103305648078876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 131956831289446) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 7453223273088327909388) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403111059) (lf 105563317919808) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 8486484153190006341676) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 134699570364428) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194289) (lf 828753601236353050) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143888236565) (lf 109956263641095) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 125356540198966) (lf 12416639157) (lf 12416639157)) (node (lf 6107586635) (lf 134703329247300) (lf 6107586635) (lf 6107586635)) (node (lf 17248821441) (lf 891803991590617126) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 123155503644748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 15301640268) (lf 13624713411) (lf 13624713411)) (node (lf 195719848542244) (lf 8781532959386884407304) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385035) (lf 3359083) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 128653330300956) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1080981566769725526) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 101165002129428) (lf 16175177963) (lf 16175177963))) (node (node (lf 6641530511650192507012) (lf 10469212171) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 900818886621462580) (lf 1482931) (lf 1482931)) (node (lf 1080987069898670224) (lf 1103478676064174106) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023635) (lf 12348751904) (lf 2023635) (lf 2023635))) (node (node (lf 103364630315148) (lf 123151745384459) (lf 103364630315148) (lf 103364630315148)) (node (lf 136902151184537) (lf 8043681241621995257920) (lf 136902151184537) (lf 136902151184537)) (node (lf 794701) (lf 1103503967650562116) (lf 794701) (lf 794701)) (node (lf 3211529) (lf 891809489148756016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 1008926173499752538) (lf 1368229) (lf 1368229)) (node (lf 109964384813188) (lf 1117015860944044108) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781959) (lf 828743704692031500) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695879) (lf 3359091) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8043600165833586163756) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 1035951068054077536) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 693636808134836246) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 118207768879251) (lf 1080958476085461003) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 134705073340448) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 747687704002871332) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966579351) (lf 15704342539) (lf 14966579351) (lf 14966579351)) (node (lf 1548469) (lf 131954281152576) (lf 1548469) (lf 1548469)) (node (lf 123710025195727) (lf 630578720528236552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 111063023157322) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548875) (lf 3326241) (lf 999913472794493008) (lf 548875)) (node (lf 11476983971) (lf 123153758814219) (lf 11476983971) (lf 11476983971)) (node (lf 12953575583) (lf 125357748158536) (lf 12953575583) (lf 12953575583)) (node (lf 6510288929) (lf 7305649318299359805448) (lf 6510288929) (lf 6510288929))) (node (node (lf 7379382255801213173892) (lf 3244369) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 8264952078723155656732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7896134315035445444742) (lf 125359358771296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175112393) (lf 828747003226963980) (lf 16175112393) (lf 16175112393))) (node (node (lf 14026940553) (lf 3539327) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 117659287601196) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448519) (lf 1103486371437723656) (lf 14027448519) (lf 14027448519)) (node (lf 1076488969238724782) (lf 7453340372176197894166) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269787) (lf 1026920777309929483) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 8412616117599299239990) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553853078) (lf 1103489672254357546) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1941693) (lf 855785095410728998) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1597579) (lf 3375405) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 12080840756) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027620231151800) (lf 1026930674659786824) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15772459235) (lf 909828288926007304) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293049477) (lf 3342687) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 900805695837372444) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101460473106039095364) (lf 136355146301546) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407546245323) (lf 765688908372852748) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161240211) (lf 125354526933003) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 8634103141776224976940) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901283135817486237712) (lf 1103478675661520916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248952529) (lf 891797394520850458) (lf 17248952529) (lf 17248952529))) (node (node (lf 18143888187405) (lf 963880280480464968) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288719513) (lf 136351656640566) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066955) (lf 16443179096) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 792726998811541546) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 15033630816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161600707) (lf 16643981388) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 909801897425715208) (lf 15369543845) (lf 15369543845))) (node (node (lf 647215) (lf 3539307) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 8634040082585348653084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99739700883462732043010058) (lf 9150593986731289870426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177901) (lf 7453250299084138692628) (lf 16175177901) (lf 16175177901))) (node (node (lf 810733704834072708) (lf 1080949679992307723) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388643) (lf 8486403092794760036404) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1103492969715548186) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 909831583300042784) (lf 1728691) (lf 1728691))) (node (node (lf 4228128799) (lf 131948912148491) (lf 4228128799) (lf 4228128799)) (node (lf 12819341467) (lf 8855337980866691924032) (lf 12819341467) (lf 12819341467)) (node (lf 53332690034775) (lf 1103512763877933126) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 891817192172601406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122439) (lf 3260741) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 1117015863091724384) (lf 12416508041) (lf 12416508041)) (node (lf 125357748953220) (lf 136347898544204) (lf 125357748953220) (lf 125357748953220)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 3252619) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 105564659515436) (lf 11879702699) (lf 11879702699)) (node (lf 5436448837) (lf 1035953267077333092) (lf 5436448837) (lf 5436448837)) (node (lf 69826438324271) (lf 891795194289324054) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782145171) (lf 94566456066059) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 131953475846196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641470535) (lf 1103489671851704356) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781975) (lf 7231916400593078714404) (lf 16577781975) (lf 16577781975))) (node (node (lf 35736342732817) (lf 16644104312) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953559213) (lf 8412697187890150195264) (lf 12953559213) (lf 12953559213)) (node (lf 122610245099727) (lf 666607517547266056) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277077) (lf 122058139484248) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1117018061242564708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144030826654) (lf 136352864600136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 7305658325498614562824) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 352267) (lf 3195219) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 9150404801462079504412) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489704943750) (lf 136354475212896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876169) (lf 765688905285763084) (lf 1876169) (lf 1876169))) (node (node (lf 1543675923) (lf 117656804573195) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 126455380754476) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972619) (lf 1103496267042521096) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713584) (lf 7674737329858134196246) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10671595675) (lf 105558217064459) (lf 10671595675) (lf 10671595675)) (node (lf 135802505322647) (lf 900819989488533558) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 1103512761998884906) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 936849888703545382) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 1116992773347541046) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 8855491107652069310536) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1071957875511640072) (lf 15504007363) (lf 15504007363))) (node (node (lf 774704907479523466) (lf 3391845) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1351106279510458380) (lf 1053928081825824796) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027399367) (lf 16644030584) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962027) (lf 855785093665898508) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1243008891726479364) (lf 10201653374) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16174686353) (lf 7379517383576880857140) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353743) (lf 1103478675795738646) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 855775192826560544) (lf 974899) (lf 974899))) (node (node (lf 86322065875085) (lf 1080973869248479243) (lf 86322065875085) (lf 86322065875085)) (node (lf 136901614297241) (lf 963870384271835190) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060489244874) (lf 1103490773108179006) (lf 122060489244874) (lf 122060489244874)) (node (lf 3318163) (lf 882798991359115306) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3277119) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 16107372656) (lf 11745419427) (lf 11745419427)) (node (lf 8338874188302428700867) (lf 1026940568519524428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 1071931485487562760) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 9150593952646429409308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129207314800843) (lf 1026940570264436826) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 936849887495585812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 47832446984211) (lf 94567060308012) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 12080218164) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 134701314785312) (lf 6107586579) (lf 6107586579)) (node (lf 2007221) (lf 107758045659168) (lf 2007221) (lf 2007221))) (node (node (lf 6375596059) (lf 15033491552) (lf 6375596059) (lf 6375596059)) (node (lf 12819194011) (lf 981890277923455040) (lf 12819194011) (lf 12819194011)) (node (lf 69825364451407) (lf 1103503968455868496) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 891820490707484740) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 126454038773862) (lf 11879620745) (lf 11879620745)) (node (lf 56630687948871) (lf 126458199326806) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 8781316788803793485836) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 109962706092076) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 9150666053121420951658) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 6272631657866327261206) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7896026202252887867526) (lf 12080021515) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 8412697181293080428596) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1103503965503078436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 101166076330020) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516225564) (lf 981902372551442443) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12684992669) (lf 1035933475868033088) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708973726) (lf 7305586267904576503816) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277079) (lf 7674737351848366751806) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 891820484265033796) (lf 155653)) (node (lf 2617548835) (lf 1026940571136852058) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956079) (lf 1053952271081635912) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338137) (lf 882780298318970888) (lf 6510338137) (lf 6510338137))) (node (node (lf 1188989885118226438) (lf 3457353) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416589961) (lf 774704902915325980) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821735768159698950) (lf 123159932829786) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 6493929530858903093260) (lf 1892581) (lf 1892581))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 900814491930394668) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 1103464381204840456) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 828759098526138390) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 101715094462601) (lf 1116991672963498036) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 1026919679543509044) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 1103489671985922086) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130745) (lf 891802892078989348) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 1117021358502264843) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926222913568) (lf 8486511190180933402696) (lf 175926222913568) (lf 175926222913568)) (node (lf 17181712592) (lf 7231916385199915925512) (lf 17181712592) (lf 17181712592))) (node (node (lf 1663115) (lf 3277145) (lf 1663115) (lf 1663115)) (node (lf 11745452195) (lf 900805692481929244) (lf 11745452195) (lf 11745452195)) (node (lf 48933703852103) (lf 136354743648356) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 909804095509102604) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 94568200896523) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 8043744281021662281772) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 1103466580496564236) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 855768595756744730) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14698111123) (lf 1080969472745799744) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 134701986283568) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 7674728331454972461094) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 1117002668952191048) (lf 125906229502117) (lf 125906229502117)) (node (lf 6644359235) (lf 14362001484) (lf 6644359235) (lf 6644359235)) (node (lf 1876069) (lf 7305793433487435923464) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 3408231) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 123155772080156) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 1008923972731666518) (lf 13490495625) (lf 13490495625)) (node (lf 1071986469458493610) (lf 882782498684698636) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516339658901) (lf 864776894657298443) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 7379562419573154644020) (lf 3557187619) (lf 3557187619)) (node (lf 1080987069898670280) (lf 134700509429786) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007251) (lf 108863999754272) (lf 2007251) (lf 2007251))) (node (node (lf 103364630364308) (lf 622603) (lf 103364630364308) (lf 103364630364308)) (node (lf 16711622837) (lf 1035927978309894198) (lf 16711622837) (lf 16711622837)) (node (lf 794715) (lf 1103492972534120516) (lf 794715) (lf 794715)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298467) (lf 1053959970750283862) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571876035) (lf 119855223881804) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577847527) (lf 6124985642184786214924) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695883) (lf 3457393) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 7379517379178834346028) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 9150612004428334268512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 7674737328758622568468) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777044239291965446) (lf 1008900880973791243) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 169328347742228) (lf 98964502839348) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569923) (lf 134703462531104) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 828753601907441700) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819095707) (lf 15301640203) (lf 12819095707) (lf 12819095707)) (node (lf 103366039781530) (lf 125357211287616) (lf 103366039781530) (lf 103366039781530)) (node (lf 105785658228184424395685918) (lf 6493884492663606050824) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244303) (lf 108863999901766) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3211553) (lf 1071964470836396100) (lf 548871)) (node (lf 11476967587) (lf 119855223881739) (lf 11476967587) (lf 11476967587)) (node (lf 11732417495893667069982) (lf 117661166649416) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 6125057697579801018376) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 110511187435657) (lf 3342667) (lf 110511187435657) (lf 110511187435657)) (node (lf 828759099600830600) (lf 7379508363183486566428) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 118211393151171) (lf 131956025983066) (lf 118211393151171) (lf 118211393151171)) (node (lf 16711999689) (lf 693631310576697356) (lf 16711999689) (lf 16711999689))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 1035922479140929580) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 1103473177297993736) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 936849887629803542) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 828746454143238280) (lf 12214919222) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505339063) (lf 8412580088802280210486) (lf 135802505339063) (lf 135802505339063)) (node (lf 999917328870719638) (lf 1103503965637296166) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105533) (lf 828755801064947750) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 10470227996) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744817) (lf 8634103157169387765832) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181492323) (lf 855785093397463048) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017446539126980612) (lf 3244383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8633977032190565351452) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 136354877866086) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545428901930) (lf 738667310608580620) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013723795) (lf 10201169931) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 8634058105779951190060) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 134700106776596) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 7453250302382673575962) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 18143888236557) (lf 13422362631) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107974297) (lf 126456051843126) (lf 101717107974297) (lf 101717107974297)) (node (lf 6107521051) (lf 134703463465030) (lf 6107521051) (lf 6107521051)) (node (lf 1157561459784024256) (lf 8191246172719034187814) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 131951596798028) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 15435874380) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 7674737322161552801800) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385031) (lf 3391851) (lf 385031) (lf 385031)) (node (lf 130304007577741) (lf 131951865233436) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033081294923) (lf 1117010363788755030) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726117) (lf 7674584206371291693076) (lf 15906726117) (lf 15906726117))) (node (node (lf 702645114753925252) (lf 1008892084880637963) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12148170915) (lf 109963242962996) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 1103486372645683226) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023603) (lf 122058139484192) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 125351037075467) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 8412616123096857378880) (lf 16711622809) (lf 16711622809)) (node (lf 794653) (lf 1103512763743715396) (lf 794653) (lf 794653)) (node (lf 3227913) (lf 8191246178216592326704) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3178821) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 1117012564556841050) (lf 12416589991) (lf 12416589991)) (node (lf 1026930679425286276) (lf 1053968763756265548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 7010429357724455305228) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 8412535047308448284716) (lf 4228243495) (lf 4228243495)) (node (lf 5167996997) (lf 9150666047623862812768) (lf 5167996997) (lf 5167996997)) (node (lf 61030076833871) (lf 828747003898052630) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 100615985504407) (lf 1116987274648551468) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 1103478676735262756) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7231889378995314442276) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (node (lf 1548461) (lf 136352327729216) (lf 1548461) (lf 1548461)) (node (lf 123710025195679) (lf 828743704423596040) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 114361558040656) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 1071971067906162768) (lf 286739)) (node (lf 12013854883) (lf 1053967664244621323) (lf 12013854883) (lf 12013854883)) (node (lf 106115691372703) (lf 126457259802696) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510223393) (lf 738665111585325064) (lf 6510223393) (lf 6510223393))) (node (node (lf 1138699) (lf 3260753) (lf 1138699) (lf 1138699)) (node (lf 10994736874783114616842) (lf 8412526031313100505116) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8486430125394151096454) (lf 126458870415456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974501) (lf 7231817308207136849932) (lf 1974501) (lf 1974501))) (node (node (lf 14027202705) (lf 85771235328007) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 119858310889516) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966989007) (lf 1103489669972656136) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 7674701301061115166742) (lf 1974385) (lf 1974385))) (node (node (lf 10404098780955983101962) (lf 1080963973643681803) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642841239) (lf 8486403093894271664182) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 1103490771766001706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753864851644) (lf 882806693175001126) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1335443) (lf 3391789) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 864791194214334518) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620231151792) (lf 8634112164368642523208) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369789635) (lf 936849886690279432) (lf 15369789635) (lf 15369789635))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 10469605404) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 15704506474) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245291) (lf 828759097855049740) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7748434236364146507923) (lf 126454038847590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 9150620983040286703660) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461298487312) (lf 134702523645972) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16174948529) (lf 8781541976481743814682) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214830101) (lf 981894675969933323) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184567) (lf 12214845494) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 134705074077790) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 936849888971980842) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 15302066276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235342531) (lf 1032268) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 936823495189987336) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044590002182) (lf 3162479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 8855419025868775440412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99740291179273090748661770) (lf 8486529214475047567450) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 828759098391920660) (lf 15906676909) (lf 15906676909))) (node (node (lf 810733705035423876) (lf 85770362912779) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12282388627) (lf 8855337974269622157364) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 134700509888538) (lf 5839151171) (lf 5839151171)) (node (lf 1108019663920054450) (lf 936853181466918944) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375612447) (lf 8456339467) (lf 6375612447) (lf 6375612447)) (node (lf 12684976283) (lf 900825487046672448) (lf 12684976283) (lf 12684976283)) (node (lf 69825498701915) (lf 1103496271471706186) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 936853188446388286) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3342661) (lf 1237127) (lf 1237127)) (node (lf 1515687) (lf 1080989265095950436) (lf 1515687) (lf 1515687)) (node (lf 1630279) (lf 119861129461846) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 7674512144379207122956) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8043645201829859950636) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 9150639029324633423974) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 909809593067241494) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118209782210711) (lf 900818886352863239) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 136351522422836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470487) (lf 1103490771363348516) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577781943) (lf 7453277329477995986980) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293661) (lf 16643981323) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559197) (lf 8634058116775067467840) (lf 12953559197) (lf 12953559197)) (node (lf 122610245099679) (lf 675614713043927048) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162391) (lf 130854232637528) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 125352782102539) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 13422805064) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 7674593206973476683784) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 614411) (lf 3277139) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 7379562406379015110684) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 15033417824) (lf 1646665) (lf 1646665)) (node (lf 2040049) (lf 101164465258508) (lf 2040049) (lf 2040049))) (node (node (lf 1812111379) (lf 123154362793995) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 128654404042796) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714443) (lf 134699301928968) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 891795195497594902) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 120407194837147) (lf 12885426183) (lf 120407194837147) (lf 120407194837147)) (node (lf 7010591510958326464662) (lf 12214435894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 134702523875376) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884563509310) (lf 101166210547750) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 12886147136) (lf 12148056197) (lf 12148056197)) (node (lf 4765294659) (lf 9150639012831959007304) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 7231979435594699227144) (lf 15504007331) (lf 15504007331))) (node (node (lf 774704907278172292) (lf 3424613) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1351104630041640972) (lf 1080949679992700956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455614601) (lf 8855419057754612645974) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411765419) (lf 936849886958714892) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 86321931657363) (lf 774704900767711243) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607889) (lf 100067638165556) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353737) (lf 134702523662358) (lf 132506252353737) (lf 132506252353737)) (node (lf 811059) (lf 936839987327189024) (lf 811059) (lf 811059))) (node (node (lf 103914386186389) (lf 1117002667811340360) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 8412697182392592056374) (lf 12953526453) (lf 12953526453)) (node (lf 122060489244826) (lf 1103492972131467326) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326211) (lf 891806190613872682) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3309887) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 16644243576) (lf 12282290339) (lf 12282290339)) (node (lf 1613893) (lf 1035947767908483148) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 5534689831825006821388) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433745) (lf 3342703) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 9150620974244193681436) (lf 1433647) (lf 1433647)) (node (lf 129207314768067) (lf 8855473103149164445786) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 101165002588180) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47832447049751) (lf 94563100622859) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 981883680853688372) (lf 29140480991253) (lf 29140480991253)) (node (lf 12470404365078690807826) (lf 134701985955872) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8523817079) (lf 108857557303328) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112407) (lf 15033171979) (lf 4228112407) (lf 4228112407)) (node (lf 12013887643) (lf 105561572606016) (lf 12013887643) (lf 12013887643)) (node (lf 69825364418591) (lf 134705073340504) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 936856486981271620) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188959098322862084) (lf 3260743) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1450149) (lf 1117021360649863274) (lf 1450149) (lf 1450149)) (node (lf 98530627489893313900199942) (lf 128657222615126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 675616912067182604) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 8265042159511796252716) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 1117021358905032810) (lf 5436465227) (lf 5436465227)) (node (lf 110621361574202983892762670) (lf 6493992586751244533782) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7896026205551489900678) (lf 981883684142137396) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 8486484157588052852788) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1103512761596231716) (lf 122609976631495) (lf 122609976631495)) (node (lf 206716307161176) (lf 999900283352629284) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 87046201075363972919820304) (lf 1008923973335646294) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1564735) (lf 8855491103254022799424) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 7674521149379438624776) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293463) (lf 891817185730150462) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 936856480538820676) (lf 286725)) (node (lf 2885984291) (lf 1053962166686400523) (lf 2885984291) (lf 2885984291)) (node (lf 69823350956063) (lf 1080973869248512072) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510338129) (lf 891787497707929608) (lf 6510338129) (lf 6510338129))) (node (node (lf 10268778629) (lf 3162443) (lf 10268778629) (lf 10268778629)) (node (lf 1515697) (lf 94568469331996) (lf 1515697) (lf 1515697)) (node (lf 118210990497987) (lf 125358956118106) (lf 118210990497987) (lf 118210990497987)) (node (lf 16712081639) (lf 7010438364923710062604) (lf 16712081639) (lf 16712081639))) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 11543347244) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1103466580228128776) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 855785094336987158) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 828746454143238280) (lf 900819985864507399) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107957911) (lf 1035926878798266420) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 1103490771497566246) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153058410315284664) (lf 936838888352776228) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1138823) (lf 3326247) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 128651317035019) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421881) (lf 9150593976835685220424) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 7305703361494888349704) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3342681) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 109961632350236) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 15301853284) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 936825693675978764) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 100065759117323) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 8634040091381441675308) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434569) (lf 134699569905676) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248952559) (lf 936833390257373210) (lf 17248952559) (lf 17248952559))) (node (node (lf 8043492070650799079562) (lf 1116998269764829248) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087635) (lf 1103512762401538096) (lf 6376087635) (lf 6376087635)) (node (lf 17248952545) (lf 882796792335859750) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 109961364357192) (lf 125905692565637) (lf 125905692565637)) (node (lf 5570650179) (lf 14630469708) (lf 5570650179) (lf 5570650179)) (node (lf 55531981545509) (lf 7674728314962298044424) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 647185) (lf 3424615) (lf 647185) (lf 647185)) (node (lf 103915460059277) (lf 125354795368476) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399305) (lf 1035945570495938646) (lf 14027399305) (lf 14027399305)) (node (lf 1062978719843958954) (lf 891789697939456012) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 99516071190661) (lf 900805692213133323) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 105565196386356) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322158224) (lf 1103472078994309146) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007219) (lf 111063023042592) (lf 2007219) (lf 2007219))) (node (node (lf 103364630364300) (lf 119852807847943) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953526425) (lf 900825483691229248) (lf 12953526425) (lf 12953526425)) (node (lf 745549) (lf 1103496271069052996) (lf 745549) (lf 745549)) (node (lf 3383707) (lf 882802289893998640) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 1117010365533585494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 1026943867054456908) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911047) (lf 6272559594774731063308) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 819749695282135084) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 8855473106447699329120) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574799) (lf 891794095985967124) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84023517546408279781031942) (lf 1026915279751708683) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740181) (lf 117659824472116) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 134704133701664) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 7231871364596804927524) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966579355) (lf 15301959780) (lf 14966579355) (lf 14966579355)) (node (lf 104465551409306) (lf 126456722931776) (lf 104465551409306) (lf 104465551409306)) (node (lf 105785658223678075989245982) (lf 7231754255613330292744) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260687) (lf 999907981276201030) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 936857580050448454) (lf 155659)) (node (lf 12013838499) (lf 1026943867054456843) (lf 12013838499) (lf 12013838499)) (node (lf 12953575607) (lf 119860189937736) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 6272631650169745866760) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13490069641) (lf 3178833) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 810733699934355484) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 136354072559706) (lf 127008023044291) (lf 127008023044291)) (node (lf 2040039) (lf 6125012663782550487052) (lf 2040039) (lf 2040039))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605713) (lf 1116987273641558060) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 1103478674856214536) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913600174) (lf 101165136805910) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 101165338640520) (lf 12214255627) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107859607) (lf 900819986133090358) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1103512761730449446) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007277) (lf 828759099599880230) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1204363) (lf 3260715) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 11543969836) (lf 15369281699) (lf 15369281699)) (node (lf 869299194305118384) (lf 8855464086054305038408) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181459491) (lf 882806691161735176) (lf 7181459491) (lf 7181459491))) (node (node (lf 81000834017453136398098442) (lf 3277151) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 8855337961075482624028) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 15436071014) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 828753600296828940) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161207443) (lf 1245319) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 8855419034664868462636) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 1103472078591655956) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 8781415875692177211418) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214830107) (lf 13422878792) (lf 2214830107) (lf 2214830107)) (node (lf 136901614297269) (lf 128655075131446) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909905995) (lf 134703731900490) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162371) (lf 936839987864404006) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 14362542166) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235326147) (lf 15704342604) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 891787498916200456) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385055) (lf 3441003) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 136349911810076) (lf 130303739076749) (lf 130303739076749)) (node (lf 58829174317131) (lf 8412724223781565628506) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726061) (lf 828753600833699860) (lf 15906726061) (lf 15906726061))) (node (node (lf 810733705035423890) (lf 1026906483658555403) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12148170899) (lf 8043681235024925491252) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898621072) (lf 1103489671180615706) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1859795) (lf 130854232637472) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 128649974611979) (lf 2214846491) (lf 2214846491)) (node (lf 9150449853405433594008) (lf 8486403099391829803072) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 630813) (lf 1103496271203270726) (lf 630813) (lf 630813)) (node (lf 3260681) (lf 936845485422542896) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3195205) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 1053965468308422752) (lf 11879637129) (lf 11879637129)) (node (lf 1026930679425286276) (lf 1117019159478976588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 3473779) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 1080987064327864416) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 7010456384819777716246) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 118208171548823) (lf 1116987273641295883) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 126455917625396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 134702523777060) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 7453250307880231714852) (lf 16712130775) (lf 16712130775))) (node (node (lf 35736342749213) (lf 16107233392) (lf 35736342749213) (lf 35736342749213)) (node (lf 1548445) (lf 12885934144) (lf 1548445) (lf 1548445)) (node (lf 123710025162959) (lf 7231790284410349322248) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195157) (lf 999913478834339920) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 1071978764487606360) (lf 548883)) (node (lf 15235080355) (lf 1080989262411497483) (lf 15235080355) (lf 15235080355)) (node (lf 12819292335) (lf 128656283091016) (lf 12819292335) (lf 12819292335)) (node (lf 53332287299617) (lf 828753600028393480) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 106507) (lf 3293521) (lf 106507) (lf 106507)) (node (lf 10994736873683535806474) (lf 8486313007608072929308) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8486466154191170060422) (lf 128657893703776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711983305) (lf 7453178237092054122508) (lf 16711983305) (lf 16711983305))) (node (node (lf 936845489248239752) (lf 105562176487435) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11215908654132681342992) (lf 123156845821996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040730831) (lf 1103490769484300296) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7305793441184017317910) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590831888008332066826) (lf 100064014286859) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 8633977046484216512566) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 1103492970789290026) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 891813892429758502) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597587) (lf 3440941) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 12215058486) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231119024) (lf 8855473093253559795784) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 101164197281800) (lf 15369789603) (lf 15369789603))) (node (node (lf 702640716170477700) (lf 3514795) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068262641749675245580) (lf 1026906483658948636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13490512069) (lf 136355548954736) (lf 13490512069) (lf 13490512069)) (node (lf 130307900137643) (lf 7453277316283856453644) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1220629) (lf 131951596797963) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 1035922480751755308) (lf 12953460881) (lf 12953460881)) (node (lf 101553901350691461298454544) (lf 1103486372243030036) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818464107209818288) (lf 765703198936973344) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214830093) (lf 1008916274136809479) (lf 2214830093) (lf 2214830093)) (node (lf 12416639129) (lf 8043744286519220420662) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 134706147819630) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 101166478983210) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3473719) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 15436284006) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161633475) (lf 1053959967663112268) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 8191291192222633558024) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 3260783) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 8412724189696705167388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291233317385788735498) (lf 8634103167064992415834) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218402152620) (lf 7674638249566820237332) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237015) (lf 819749693805658123) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 9150485879449511854132) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 1103512760925143066) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 1071961172301299744) (lf 2040053) (lf 2040053))) (node (node (lf 2080595991) (lf 14362001419) (lf 2080595991) (lf 2080595991)) (node (lf 12819259563) (lf 12885524544) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701911) (lf 134703731114058) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 104465953390654) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 1368201) (lf 1117018062114979940) (lf 1368201) (lf 1368201)) (node (lf 56630151028807) (lf 123159664394326) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 666609716570521612) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 3408249) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 8855301941074556616748) (lf 12819243183) (lf 12819243183)) (node (lf 5436448781) (lf 9150666050922397696102) (lf 5436448781) (lf 5436448781)) (node (lf 69826438291503) (lf 936831191234117654) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6715326495144419672198) (lf 12080021511) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 12080627764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 1103492970386636836) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 792723700276658212) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625612834976808796176) (lf 1106046) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12685058221) (lf 8634103152771341254720) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708973774) (lf 828744803935240200) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211543) (lf 7305793463174249873470) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 1117019160485757030) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356162593) (lf 8265105225299742343240) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101313232) (lf 747672310840082440) (lf 15101313232) (lf 15101313232))) (node (node (lf 1155211) (lf 3359063) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 105563585773596) (lf 11611234467) (lf 11611234467)) (node (lf 44535120453701) (lf 126459138850916) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974473) (lf 855760899175350284) (lf 1974473) (lf 1974473))) (node (node (lf 5570207763) (lf 131950455947275) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 131952938975276) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 1103503963624030216) (lf 14966972615) (lf 14966972615)) (node (lf 202317723467824) (lf 8191246163922941165590) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10537361555) (lf 12885426187) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651925158) (lf 981884780365316150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054346977352) (lf 1103486374122078256) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1720444884026638398) (lf 999900283486847014) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 13423018056) (lf 15369412773) (lf 15369412773)) (node (lf 5033730115) (lf 1053952272424058952) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 7305766411889671651336) (lf 15772442819) (lf 15772442819))) (node (node (lf 139275) (lf 3457381) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 1116978477548535836) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 9150566962934502342742) (lf 13490512009) (lf 13490512009)) (node (lf 129207851638955) (lf 101164465717260) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 99516071190675) (lf 810733703893778460) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497320592) (lf 8043600170231632674868) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085524113) (lf 1103486372377247766) (lf 123709085524113) (lf 123709085524113)) (node (lf 1666396739890462770) (lf 792726996127137824) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 103914386186381) (lf 109960223506504) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288703129) (lf 8634058111277509328950) (lf 106115288703129) (lf 106115288703129)) (node (lf 122060489179290) (lf 134702925807678) (lf 122060489179290) (lf 122060489179290)) (node (lf 3350935) (lf 891813893100847152) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 1245310) (lf 15503515811) (lf 15503515811)) (node (lf 55530505183301) (lf 1053962166686400588) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 5682263784414951669772) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695889) (lf 3375473) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 7379508371979579588652) (lf 3288719403) (lf 3288719403)) (node (lf 981897982089117834) (lf 8855491117547673960538) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929871) (lf 7305793440084505690132) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10256632915856606773254) (lf 11543085063) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347856932) (lf 1008905279020564532) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698602707) (lf 16443179040) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 1071967769371164704) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 15033524320) (lf 6375596055) (lf 6375596055)) (node (lf 104466222563498) (lf 117660629778496) (lf 104466222563498) (lf 104466222563498)) (node (lf 105785658228184424664186958) (lf 134706147213400) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326221) (lf 107764488273988) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 3293511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 1117024659184746608) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 131955757547606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175128805) (lf 6051207673089068548108) (lf 16175128805) (lf 16175128805))) (node (node (lf 2214731785) (lf 3506553) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 8412616112101741101100) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 1117024657439916144) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090855) (lf 6272640665065582018582) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7896026205551422750854) (lf 1026919677798285323) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 8855419039062914973748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631447) (lf 1103478676869480486) (lf 122609976631447) (lf 122609976631447)) (node (lf 25233924214) (lf 855774095059959844) (lf 25233924214) (lf 25233924214))) (node (node (lf 10625756967207516225552) (lf 1117010364392734806) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356211759) (lf 13422395464) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926440472734) (lf 675614716802023432) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326231) (lf 8191246185913173721150) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p38841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5a415d0d3105545de029810b016d436e04f90da893701e424d51758bfa17fc42ec55f0b8110de458885c885f10dc3c6842e911b217c4464801920620028b9c09701f60ad402480a8a2e3122c2c850fda1fa0a6281fc059207d45be17f87128fcf0ad407d90a084a701bc12940d58fce03528b6c053021643128b5c06f06fa432a8b4c1150a2603ca8b3c11522cb14540795163864a03ca8b0c32701e51fce46c87f2a2bf1c5c299515d883e07da8adc09b21ed456643b87c8a2af200c43c5155876e0e7a8a9c077097619b424c51518e2a15228a7c4c10a91453688a81fea26b110c89a50cba1960352851c2e72145451e08a87e0a19b21e4444c90511111f8605182f301e5020603580d50fc2240c3e48081000e44b219ac33501e5179e3cb85e690f7035486681608fcb03543f087e5120623cc3e4887b228e11f2272c0a509c9452e03b82f501e545262568530810b021487c81fea28f002404044e3814a146c271514586fa20928a1c37d21ed450630185e4a27b13f40358443227944fe035913d894e11fa89dc88f0a651fae3f580d4a27303543f089030f92020289bc06b02c144d635384d6a08b183c82251338f9a224a898c7e101a944be19c8434a25b429412948ed920e23b439f512580d64492895c7cd108144a607f912780d60212892c04300f9448e07f82e11049448603590c0a1af107c18e50b38c1e14da412c06b21ae22c44128251002a001c85950d780d61f443fe90d6a197432c12b485b91b2216a85ac0d5216a07fa88fc7f9100942e600d80d521721eca418c8b1106121c647988709103217c44047e38fc60352822c0d50a6e41143f0511da21e109288dd0f903ed446603580f7015201fc88bc7cd0fb10a4604d8290a22b1fe440751139132217c3ef5111906222c43ee510f91f221923ddc7bb1131443625d854891f323ec47c47e98fd20352834c68b0e2520a64149069062d442e143839ea21342441af51078ece175c3ce51058eba1dfa484c90b121242523f7c7ef120a1f2a881c51701e5440629185fc903b042c40e50ff852643f606a90b9105543ee4818828904323cc41050f9901e1f3647987cca1ef01b406a90cd02cd43d6848877ea1e720ac8698318a127424c3bf47d7920a1f5a84fd09f063102e604f80b8a1e3409c45c50dd813601bc10490dd0526207c877c9051055432e8658820a1db027c02e80b9821e02e2875c06f21b943a605284e2a1cf073c0d680d501561f8448187d4a18f03ec15a8318903b027c02980b48f7f029428884e28f7703543df87ea8f63207441287b10f761f2443f90c6a1cb1f9406a50c7a18e0202871c0d508fe1f94870c8f310f5437e41288b110fd43761048252a1b70ab405c50d9888615e424250d780fa00140af50d581520c5c3eb90d3920a20fa868c0a50a2203ca867d0cd01a9432686480d48ff323cc3fc50cd8ff2432e47987e4a1931f9c82f815e908b1eec42250c7801211fa862c09f01711fd648187f4a18701b402180ff218301f4472c0d511ca1f22403c8d9100d42fe25a846c816f027c05b50afa15e207285ec1d702bd42ee481881c900724144014877920621da85cc9050fc542de40581f8a16b239440547fb8ff6236441150b382be01f4858c7f5215f240c3e450ad901a42ae48287eea0a7029482950a98f762092853c90d119b241c46650a5904a03543dd87e8a147082412850a1862e427e06a883d11cb240c3f047c38f86239284ecb050e3214ac588509b8eba1f1c3cd502b847e41b242cc51f0c011f163ae902a842f1f1442c4215842a085c3aa47c78f8e242284cc1710745425e3af877ca12b1d743ce509386c2424647b8849920e2122846c75b21191f0647c87c110ca10823e3c7c711ea1e02847c307084115ee3b584790af542361a48370876b1dc43ab87a5076a1e1a845c75d0f014226108803aa10f1da43ce486190c221464858850a10b24244858846a1070d0c1b050818a86189283fc7c110aa0e0244fc90b113d212e1f083e306ae0aaa19ec8fb10950ca619e832901e541f610c82ff055541ee17d82aaa0f31e642a7c7191212242c46f45458a8a037c2a750778ed2100c1bf5075804200dc2354ec59d8a0ad47e3420f841e08341f2507387c20f94051820d05fa0aaa838c5850afa04d22c9c4510b2541be052851908a21392836c75b077a0fc41b7506b903a41a6481883ca0cf0fb41f250658a3e07ac2c285f8a0c70fcc3ca506180f212543b98492a0bf23643fd505d892a416e331866b0ea941661f5834b06dd415e07280eb0075084610782110ea9415603c85190925414e28d84e4a0a3148c079504f8e921d3c2c7504d89fa14d2454c9031151412e091814ca09314542a650478a6221dc822c903111d08c609f82310075410e17c87108b27029428c84de8b1b164c3a5858ca083186c3ca503d814a112c81e45fb8a2601e425a8449092917de2fd80ef0bed40fe03981130986024a81ec51109bd40ee28984bd092540e62b085630ea61d141b78235849208d401d503787ea1e5281ac77f0c9640ce47b88bb920e22ea818c7530e960edc13183a2a05f1d4c3a581e303ca0e82816c5390a7e03ca815c77f0f3640a647a902792162422812c133034d408e3b18780a0430c4438f501f84260bec133501d86220ae280dc52b0a5e31aa80cc4790965) (ReplayFast.packedGroup 6 0x49b61f88794a4d70fc41b84833919620ca1d0c77702e20e82934c2a320cd1ab636e86aca4cf18cc360526587fa0f82931c1a30b7949863d483390871497e4378890a4bb23dc3c0525b8f521e5219ac6370c6a00ea191c323066949661f68794a4af443c21142bb86220aea92ac2a30d85494e15183dea4a30834155524f813a026c921524d91f2233a925c32b0861492647c8780a48f1454922c54301e5490e31586aea48301bc43f90e1215243940088252a47f027428488b6a47b043c91dc05f016d48e63eb8878a46f06cc05452358c721b02919c7e9086e1032918c045094648be23f922da2b201fa7e2d22b1f9612bc7e2522b894612a47e352298be6489e2af85baa44b16d4812522381be03748cf86390e1d472605491c903f148860c18176a43f107c0e9911aa43b0edc0bf521b83ba0df40af52198abe17a42dd5217832205da8dcc4490b0a46e2891c2e70412448a90ac0fd009613d405651c18d9a4702879c2af040e43ca909c7c900fd484602f90c4a41f010c03f51818c824602906c66f0cea1d52905c45508a61d52904c3f906dd43f604d82e921f9481e8578252a40b113c2355203859a4312719c2891c6548062e981f8a3ff081489290af04a147f61a4836ea3f7147c24d51f9896e12528fbc501116d47d602d90c4a3e700fc25684f523e301fc8f7d117015547b60f58176a16f1fd485b51df88360fbc8ef51eba152428a8f4c0f7007e01f28f3c2eb21c947962d28198a3c30ba440090fb23c2005414c51e3821a017416590c4a3c307640ca51df86a20f928eec41301e5476e17b81ed22cd47660f69050a3af1c4438791d58c721b1a8e9c6170a61474621e847c8e031c0407951cf824605fa8e6c7c3113946160f480752309472e32b8494a3931f5c40651c7889e11ba8e2c523233d41461829050a387147c2c28498a38318cc36351bf8fe21f628dec4b10c2e449c8ddd0f903f146e628f8492a36f1fc409d51b3820a06cc02391b2a36b13d405551b38562448a8d8c513092546be1af884910c610828d6c61703f146ae0b0905f0f6d1cce28985468e631ccc3988794a353170430051a788561e528d2c44908d5468e2589126a22b18342b781f9222a05828d0c8b7216d44ee45b913aa33f0c14388519d828208b401d519b82c2447c0cb51998276465e3f987b6a32b112424d5193841243ec14c51918b02242a8c7c56b0cae126a8c6c07f215e428a8c5c7cd00fd46262909187889212528b4c75b0eae0f3a423c89b108d452621e847ea27f1b3c16942d583d2048c0bb42d185aa1e4c16850f385be43cc1495137911e14c289ac44908dd44c60878548a25b1b3c16b512381524444149482981360abc1038828a23321a4211444f889e11343aa50e783b622da86ec305083543664288846a19703ec02482b521950e961d28178a1af0db40308150874b1ddc1cf439d873a1d341d250d5a1be11fa042c06b010920a616f8828a197025c86a47e7812e1f9a861c06f225942ce03790caa0bb03e4873490b80f24172483c05502a11ec603887b0920b07448614231828e08c2481c103229123ee28090b291e70b8c86b48f1813a44d22f3c50f0bcd23be28390d891d7025c88c48e780f245a246ec1d1226d236e0e8912291b313fc89f48d585ce437203ec06b00f9020e035808280ff01ac03f419581320652128c06f04a102b604b80ac852f026c14b429381360a4a0cbc099032d066604c8198890301c4240447f80e211fa054c0970151135604e84d488fb01c423e448580e21212241c07109050956037825484b301bc12c425780de095a0b3c06d02cd0586036816082c701b40b1416580da05920afc06d02bd134e04e84d28157025c05540af812e02ba14cc09b0531135e04e84d6852b026c14a48c791f6231a42ac8fb10a922f647d88bc906b241c41a47b591e61ed2451c8f31145206647988188fe323cc3f848b7920644c23d7c9030f5d221e48188d490d7240c443486990d621a2427c86b109d20ee435883a916b22dc45a48d191ce2342464c8e7119122164738884917f239c45f489b9216226a465c90b1195230e48588c290bf217c46e48b390be22ca453c85f114d226642f889890eb217c43a48b19162236a40dc8b11035157646c855c915f236445748a591b22292408c8d910211ef648287bc8f6724143d9486f920a21ba40bc905102d1cfe478873e913b23bc39f489b91d61cfa2aec89d0ab91ef644d855c80371ef400d47b98f72006a3dbc7b700351ed63da801a8f671ecc00d47af8f5e006a88dc0ff00d6446a851c06f214542f6090806d2179460e0e79182a2a7144c8a9507d814641f283dc0a320f540ee03c903a89bf029426f40bd813e02f21b9c75b06e50dd63ad837489c30294270426780ee099a155c0a30555125603c849482ef01d40bb417d80ea05f20bfc07502fd024e0398092816b027c05a40bb813e02ea0bdc07502f505e603a81788cab1d6432a43718eb60dc21bbc75b06ed0dbe3ad836e8f0f1d5c3c35025814240920d3c0a1034d125e03c8496893301e424c449380f2124a82cc75b20b141562289054a03f01dc80f5185860a440a414c8290525446e88d807ca307026408e81ab0329021630b84b10109460631f803aa2ff0af48bec84d1073239c41c517b80b602da8bcc3f305a5434e1718105083e)) (q (ReplayFast.packedGroup 6 0x3b8423680771da219143298ecd008608144ad82ad044e205c3e5828725923b5a4adc0d9003a431473a895b056a0a1c76b495b8b96256a9fece6103a239729fdc03f21814fc64e8849d01d603649fd807913a2127407580d909524fc29fdc5471fd94fe62518fdca7ef12749e653f18a8e3f8a9f4c1b3237d27469f884ad09624fa4294852f093a01e4802802d003a28644e853f58eba1e62867c37d05da433a9f8cf1127e24fce2ce89f2a7e34fa403980791c9d4fbe10293b4a7d314bc9f4852913a14fb6016801d0da211b29f4c49f094e129403993e91c914fae22184d2a623075c98853e9805a007424e8a198d2a11ba4c1c0e901ce109c20d496d92da260c1108a18a7cf21241af53e58c5219229f1c2210c9d1946328846ca37f02ac8df813aa7c34f7c718522f8032001c91753df894e12b47ed5239a47202aa9eec6d50f2946be1a191aea46310f491853db80f201dc03984a50962386a423c84706bd3c4678883cd125d4f6693f929ea7af01e40398e5b0cb2393a9e9d12b06314056073807900ea3c84807837d0cb2400486e9014a7a303ac073807900ea17fc9e885fc9e2301cc9e98e3927a63c429eac7650dc641e2788c07500f216347f98fe71e2212a42b886a113654f4e07580e700f201d42ff85fd0ede4f462af8590a79f09643fd8166a79b03ac06c8546a797100c84393c988424f1e4348912a78b0fbc9e1c1a303894f061f48434a77f1b54122927da4fa0dba9dec07700ea0d241d1534981d603649a453bb8f9e21f425393b988fa002403f53b7865e0aaa9dac2e121851ec63d88252a7671d3c3a9821aa7630fb41f053af887a128423e53ad840a4eae1778252a75311fc0698252a74f14c48c5d18b11254e96029810b01254e8e82b8494a743148424a539f8c721b229cec0df01ba1c4a9cdc44b09bd4e6608e81b1032d4e5e17280fb21c94e561f78794a72716c40cc539183ae04840b3538f80da077c3f4538d8ac24e2e22c8754a71316dc2c9538785ce09629c2c1dd02cd4e0e0eb81210356466a999d3330df14e0692b8782a6ff1d549bec51d0d721164270537b991a171c6285379876210ca952c3e925494dde016801d24e211b29bac8f7117619229b9c3e90f294dc63bb8754a0c71eac831536f8ee20ee43c343638e7a0d8a9b6c62b0c914dae1d692aca6d3157c2dd92890b29424622f8648909b213445f864b0e721cf43bf909106c5213642688fd06c64d9e39d877ea3eb1e4c0e391f503894d963bb858aa50b18ac94286a8a6c71b6c31686a8a6c31194233803aa6bf100c211535d80be02f28eac0a5014647529adc43126b30c1c38d53579c2e3e542518f96a6ab3e347cc86a71f414d4e45e88e2a6a318ac325927fa4fe23029a7c09f01461b5412282d8a40f481c03f534d8a561c629a5c0a5014216fa85cc44321714d26394854ca68f1d2c3c353458122063a9a1d0270f354d0636887949d971b643cd4ec99d963b240d68e6aa67f1d8c81a533d8c964cee45f884ca67323dc3bf5337813e02840e4533587ea4c9a8b8c77322e14cce45887e8a663055c1c046618cc21d52997c3cd26494cb6315864aa6571d8c995507fa0fe243a995c3810f02085c480526d8eb649b242ec0a501422172994c3f5038d4c9e04f80a1038d4c963b78786a5330fcc94c53238ede1e943c342198eaa08641f2532181360b7c3f4531f81720fec05b531d8a0a110c24290cd09ad4c6e22684710d0611aa98cc1150a954c5e03782050f5d47e622491f8a62b1424221865909094c4e32c8482a623048443d530f82aa1392986c09d0a0e22da985c2ed03c24392984c0fb020a378a112c20504494c1e0a38376a60b016c98053038c161792980c10d0582431297fc7650f354bf67ef84ad1fd93b6676d84ad1db14bee2908498a5f31cd497bc5130a914bd602b80929213242447a52f38c9e4bc6819877ea5b301d496c52ef8abe498a326c62b0c994bb696580f301420f92975c4eb09ce39ba974cc8b25cf171c62752e5a49a1aaa971c71b25c31f0c47e52dfa4ae408a96ed22d08f94b6e26f86c8a5b301e42c652d7855e0a42879c6a721e53be61038ef8a5ab00fc969c4eb01554b462d884d2a59f19e4133419583ae04840ca5117a22e02a2966c04f02754b2e05182fd01e54b26080807c8fdf12bc3f7807ea58f046c0908e5ea58b0bdc20d47ef8fde04ea961c35900754b0608e813a90f701b443d52bf80ca00ea95ec20705660a4295dc63b25731dd43aa52b781be0374387482b85be0c5c4158290a56b0b7c10382af05254ace38b831ca563078c095817ea55f147c24c52898a324a22867c1d1219e0592956c34907f20dc2955c6ab25530ff414783dea54f0f648ef42cd859a043486252a5881e0d441ef45db8bb61bc43cc52a1a54210e2951c52320854a868ed8624a53f18a4325529d8cba4a6e46188b8a39b473438d5299865610e294bc14506e14a5611b836ea5271e943ca41558abe16f20a7c1550042053a948c6dd0f354a3e17e841aa51b1b2c3ca528b8a461c42944c45109294a1e31286210872476c21952858c9222f446744738f421e52234c469004a11ca941c05f2503112c235527f909e0d7a93ec7510ca949ee1a583e4a4f3025c04d82baa4ef09141ba52758f561872939c7a70f2949c63d3853d0c4949be1a184030701) (q (ReplayFast.packedGroup 6 0x127407580d91dad186625484a3094e1274016801d1bb21944803437b93b6247c293837b0c4912ce17390ea86f7247c03c89171eba03fc7f2861906f64014022807d00ea01e478e8f5d03a203fc03b8fab01d2039c3e7881103fe10741438fcb11b6107c1bc841b1ff90dee03a8079122e3c7448f8f5d00ee3eac7f2852508ba0a042598f85110622ec424828706f63f2a48bc91f093a01e425789171c0a3f6a490c0eb01b24fb42a44917923e12bc4ed861b1242245c03c807700ea3d6478b8fa31b86236c1be873106f2260c7fb49218e6a01e47e289178d2a4dda30dc0d9093a03ac2a4452780f2149c49089171246186c1438fcc924701e41438fc909623f2a490c4a70952248430d8a1f1fd924867f982871fa1149e3d3849d01d6036403b8527094e12a449089230a92404a491c7ab01d2039c03a861b1ec23c8446d837906fa106c80049219f62186c7d7452780f201dc48b85271f5a186c6f749179fca3f9c258861b1fc5149e29382e11256040403c891705023e1248bc4b1122e07748a249178f461eac07480e700f2269420d89171bd20edc49c4917876e24ea293c2e1125604043d187ab01d2039c03c8527122e3d7425891ff06f20df420d89a4922f0814170810111b6245c4828921124644148149086925701e403a8f1d1e3e12c430d8f1a8a4f0b8408087a30f4e1eac0688527134e26a449549a78f5603a40738079143245144d34a2986f2106a50cc07900ea3bca4d4c2e102021eac07480e700f2107c4d3c9a508360de48ff49a59ff6186c7ff492b934a269c4d491050eba1b9c81487988a4f1e8c3d387ab00f212c42818527145626945148f5d083e1f1248fc9db00f201d40398a191bce247c6f78e4d1bf60a0470982050c4a1eac3d387a3050e381c7138107125637ac20f89170a4e26926f5c07300f203a40738e3f076e106a48fcde700e637ac72a84ff05023854312807700e6387c10280751bfe03a407380690f561e9c3d182871c1638ac0e8810705c2245c721841b06f2094441090e51242248c48f87172135245e17081d100d20df420f8251122e42926f5cde700e603a4073807700ea129470e8dfd0ae218943d587a3050e3824714892b1bf237ac6f989a69bf303a40738073135237ce20f83b7083639026f5c10500d21d7488288f5204e1e643ce850d083e245c867492b925624ec49c841f1bd3242488246518ca21e526f3c07900e638c471b84a51c69286603a80731432063c4974a1993b625b472886191bd6036424e80eb0a92186c03c8073143238147718ee71bd212846f34a199bd6036424e80eb0a9201e403b8073005a00746f98e1b0942286470c4df39bd6036424e80eb0a9237cc6fc4e0581b23e0a6fcc07900e63b8c39a87290e6237e41b58e051c8a19647254e0580f201cc2508e531c4d37e6771807900e61cd4394873106d637e471284a11c4d37e6053809700f201d4039806905c24c247298e451bf23814725857103a2143443d88ff002e1212729c073014e4c2403c80750942012c6fd8e0703a2394c8e482b50502384a729c029003a06a40a94deb81b2127407585490e2a186c073807900ee01d40398069005a393c68e8dff1c3e382c0e88ee71bd6025c07c8fbd1c9210f439a87291c564f5c72d82e10a1a43943f187eb21c2222442f84850df215ac352860109c2169472984ef09a53ef606c849d1f0703ac2a4802d003a2862773c0d9003a4c7c05c8ee58da61e52771c07900e6347468b84a11a293b863b18e21a1ea420a708c2b1056a383a6f2cde51c220acc7104e57805a00743ac846e9ca3127407580d900f201cc72c8e51094a395c31087a70a913b7e0d1835107c1270e4e1845f13c537c68dd912493b718644ed4def80f201dc7d593db1f5127467c284b11f0525b6039807912da37c424e8ee7095e274476f496d893a25b425184a91bdd3b5e39885489bdf00b400e846b1dc525b6039896d094237bc6f9c49d13a300b400e846a92db01cc6f9495b8b6e4e6a44dc89b11e924fe2b8893091ff21f4870905f21ca003c0b046198c06186478889d127e6127403993cd1ca922d63a787490b21205e04c905c8c334fc44e8849d127e12a44ad878311fe240445a88690c32173414080eb01b2151c4b6437b840a0b8402180ff11b601f41bd87c90f960d8485d881704524f94129496d81fe01dc03a8f211f5e3e1c0e88043040a01f488d87c9083a42ec4b6842114470bb48a24a1f850e3f3a4b6c0771f5e01d479082e111b6094c1bc901492b724fc25493f113a2127478880eb01b201dc4ad854d1f5e0a047c38043040a0a1c7e7810105c224e403e91ff078e0edc3e490152176094a4adc93f0952128c4e8849d1e2200b400e868b143e256c50c9007269240324adc4a9093a03ac06c80770cb2151c7d7493f9e224fcc9f8895b1dae274424e8f1101d6036403c900f0a9a4d2439a90111f9624fc50f82810d2a3e147ae804300f201dc7d5892102020bbc03a8f1d120a24e403e86ed07861f24511919312da0a8c7de493f80f201dc7d5900f0e6a3f2c03a8f1d1ba21e0c47b88ff109222d430c88db0b9a0dec398836106d60fbc49f4ed793a2127478880eb01b201e49f9900f0d161532768c7a926e53b36424836492b7274424e80eb01b201e44ad85471dc9256e9f889d1093a00b400e84a3279a) (ReplayFast.packedGroup 6 0x18742928718a80f1dcc2c5489b8c5a1d7c44d5405a7da4dde9bb890ea8071b8c84d540183c64ffe09581a6a7ef44243c153f38eba3f3c46753f1919a238438c53ed8eca1b8c3cc4ed9a7da32c26f6ced91bd94fb63718ca8a7d30cf41b24c378dba1bac61b4ce78dba1bac67353db8dba1bac65553d78b3216746064ecd9d9a23da9e6c03b06b24efe2b18754a277042489d52fda5fa38da239c75708e54eee3d38622a7573d640c753a786620b6a949c75725254e5e36d8cae921324243c049ff8dba27fa61dc20d0ca930d661a8c3aa727409c9ba538f8dba426a3e3c7c7220d4e1e46889110f354dde47c9104a6eb1b8c97f4e29866638a29b5c30705b54d3e11d8654a6931d7481a533ba49a1ab2991c069135d4c7e0488188a62704940a953098b32293a6b5d3090c16185c6b5530b85fe1c3a5a1d08b20462d0a984cd690c1e3772981c103274d472607c91c8a42f07ac90b519d847a467288ac1d5222946f608191bca1fb076487e40858206021272bc1031cad382e28e8e0a930704144c140eb8eca03aa97cc10327754b6604b9396a567042495952cf80de4c2a964c0ff03f14a762809302a3670b7c8d94ee3813e3b8a6f9c6cf1be5220e0248882927701bc49d529783b64e4a933c50d262546d607e91b4a4bf045497c5237808e48da8f9c0fd23e523ee08388fa91e7041447948f18a0a23c22f3c1e10bcd23be03888ee91d700fc4754e2789fa389a702c1e71c0948be0f389d0a4570fe494b4939808e24e2912c303259d48862019086a40707b486e51bb821e4c7a8c9c10f24053f261a58fc8a23f1b34933511787ee4d3a875c7a32649436e0a2936a87970f2c99150cf83ce489283ec6bb20f942964a685cf139541467fd90512189083e107805d049541ee345869f0929417687484e108ae498a828c023004a0aac07884e0a02b196418d5013834616fa808c7932003068c7ffc5bd0ea60f927fdc0dd01be0aac01c84e09fe7148c7f3c2ff01e53f6e11082bc9fa33f444b386cd12d13f4636a86cf14293f3e47c877e9f9b0a6c0794fcb86a20e7a7e4c3eb07bd1f963f2800300264b727e2d24d0f013ef691782549f631c7c97087829f5f42c403f4fad8082487a7c1c34b07d60f827aec43d09013d660be91cf032102ee08780ba9e3f0abc86947b18a3a0bfc35e870c863748bc3d841f191261c5c17290e50a6e07c486d831a9e37148c0f685fc9e2f08249c34f0980c2054a779c76b0ec21d9c67c4ee7986a30e436d8c3e986b1b8c36e8c34857f0f9415f90729dcb1ddc2c283a29c0f00fc70348598afa2162771c0730216414272bc4b10c2e14da729c7fb02c9394610282ed04a1392e02a812303020532720c63d007527fe3ae89fe9c5711248d84e298f521cda713c43f09ce134a712c41b07d20f92709c6672741382e35e930e9c13044c26380928427084c83d4e0781ee445c03e4e058a3616dc2fe4dfd87ee4efa6fdc3fb0f4e3b926fcc041259137de091838724411c2e0f4841a8e131c24078870a9be70a8c1694def8c524a7c371929c9bd7447c0cc4de788c2497c2984a2b8ebe18a49ba877e9137226c3bf4a1f8cb24eaa4c1c1b3130528662de84e493ff1f1c3cc49fd903e09424edc1b503f127462db81a693530744082887a934f0a444189320934b077c40cc57902c1089615a820505c2432c4c1841d0fb22064410822504a20d6c1bc83ce93070ad4054496d8622109249fc1d1223507be0f78316923b074407f891c927306cc49c493b813608243d9493981f202aa498c13b12571fc44024923808e03e49f4406980d204dc0398075031224ba490c37d11b524768dd807c92371f2403e4883856a02b23ddc8fd0f0519461bc90b28c371eec29a437b840a0942075c6e30cb503a6371840325fd039e1f781a681b3036471884af1fb5036625484a11c5d01a606c85d125b201dc03a80730ca2186c1bd806901d2142c4418e2b1caa37fc70f810905c215e448d8281271e3854854820504a20de41be8e4301d6039c30e488381d2174496c8073094a15b430f888313f903a603c80730ba24b6403a8e4d1c9e37ec305856f0c3e27f2034c37b0ba24b6403c807500d203a42588f1b0ade24c41e689ff0c3e16744fe40e980f237bc2e88075201e3f2c78e850105c20a044e8861f1eba183c48e890480d3174496c807700ea12a42538faf1e4201a47e740e781d2039c3d5841a80d3142c03481df0af2246c48fc10105c222dc43d87c9000a01f230dd3f701b2174430d87a70c41245e3d5862091071834704465181b2174496c807900ea01cc14386511c6237dc71b818f127d19462e892d900f201d403988831fca3c242b786509107174496c807500e612a478785790ca3063c498437b80f2379c1bd84a90a4f129c7f6437b9fca052e2588fe281d7174496c807500e6382c72a8dff0c1e15e44fe40d992da276c48f837b094e12a407580d9050e3fb206cc49d094612a4328852701d2036403a80730052007444189210f2a0a1c0c78735122e0cfc1fa83f10295245e014801d07ee0fec0a54883850e3f7a075c91f13b6149c31289db123e0dec07584a9094601dc03a8fbd1eb63f7c78c8fa7245603fc0e888db05c245141bc89831ff1193e10490c28c3308841b2933b0c9d03ae24e84a30952194429380eb0c31194672b8dc881d7)))) (q (q (ReplayFast.packedGroup 6 0x1bac31683e3051e1aaaa73c3b721310ece1d983a0a9cb0d0c1c054e3878e0642a70c6dd0e31537e61d82ab29bb008c01c846aa5731d6431892b8a9b72ffc2e58c10a9b31744a1954d786221f02972d2e50efd53568bf835ea9a718b437586aaa9a332742ce8c1ca99f0d0c3b1837ea99b533464e8c950dd6325aa65d4cb17c552f60a894bca99b1f1464e4b7596ea2dac2ce8b4ca99716745e4549b81c2526aa64c51b0bfd531631686db28d1009e050802729714f5ea6493d729890a9696183de805700ac10d82a501e5532663b8c9b0b363042a63c0a10062333aa62cc810b2e306aa61c75d0ec61d7c5e254c18a3652aaa5fc62d0db61aaaa5ec3ef038952ee2e585c516b952e61f083e301464b0a520c5990b3a2902a5bc19f199d2986521859b14c152d606f85f8a967037c90852c386ae4b0aa58c311084152be17982aaa95b0f7c83e8754a15b04ec85681f8a957112c27054a98dba4fd297fc62d0dd64aac97f54578eea515aa53d3c90f35529618894a0a9471b7447b88f5119a409c35685a927e952869719104a93f1b8c38c549d8a42124aa4dc0ed03da212aa44cba70622509ca2f462f851e52222edc6dd0ed244143e288f711fa23d4204840b119a1f0c81386ad0d521c6c38c85db0c5e04244d354998bb21e62a4bc5c716154fa69f48836a92b1b7435487390f35516620792a50eee5162a49c13703893ec6188852f1f6152464699000a91f14bc3b286e30bae41e2a46c2210eba4f9a426c13710994f9e882927fa06a23dc39e93e6a4b3088497993e30e771cec93f4c6980b602d256cc6d324b12aee56c85cd0b962aea56ccc690b9e2b62635c5cb0b8a316a631cc630b8e17146354c6399a6172c631463d8eea18f43aa4cc38bb21754661548b84260f7a465c351119604941f24ccf87ca0f8417e82aa98cb17142e58c6498cf319c2e38ccea9130ff41f154878ea20f7aa42d0330ef9520e031846c96bf1dcc3aa4adb86a2105c1ef4abf96be2afc2e58ada96bf173c2e68c6a95af04149f74ab78806408c96f88f50c12409c8434a939526172c2e68ab69527319c2e78ad6951f2a3c5af85cf15252a3e2e585cd151d52065b085cf1529429e3759441214e4bfa61dcc3b055551fe5d385c517512ad62e38ab4a8fb2e742e38ba69c531b4c71447c18f821dfaa3dcbe128e7171c5eb53bb88360f7a29ec53d277651caa3ccc890b8e3132a3bcc910b8e3152a3acc870b8e312aa39c53d190946be20191aea5e34bc49b654718b8e314a642cc850b8e17146244c85988e172c642546d96d251562e38b5aa8a350c48744c3b8c6e30ea9ddc7bf277550ce37587650f3149761a188ed24b950961319432a0230aac1ef48cb86a20f94a1281a68a7b14f4369901127e651b429e86d3202251445689455159e132c3688ac70da62a1c11088caa8ab1d743688ac70c561b4c543822120695146a2885cf28a95146a36853d0da251c42e7945328a23152a38c6d328df173c583546d8a7a1b4c808946b96b6173c548501191a64042a34c4790b3651a43c048c3918623d2a34c8fd28cf232432d54658442518e314875f2069232e31586870c96232c564508f87fa423aa30c3390861517e9e4940ca8bb1dd41d153658abe4d92465c8b911965102a2dc221284350848115109868644243c04fc59f8a490aa22c3ef03465112a2cc21307623f2a8b0c33b22c1515e1319154a67b4cf4a2354538b9e312a326c75f0efd14f634a853d0c9a4004a298a8715222b1c1108ad127e6513c34e8acea8a71a5429e864d0b9e31545ad8b0720024fcca2994558d3a314aa29cc4b28a30884a27c62b269151363159034a897017405e54498442511e1a1835ea0030fbc800538b88ae4e2aa21c3e92525510631686eb0d51193629e84cb051e1a54a23944311a6193456548d3a0a25102326ca87156a2b1c1109243119e234c45e883b0c9a13e415e54478352173c9f98b0716b6312c31592430442233c45e864aa88b16f43a28794a88714f48288a9128830fbc0d181c6a87f0fa41a8840f07c150ce3ba8fcaa85341a455a85cb158941a62e685cf189114f6a1483ed08e6132c29e906927e650eca1c83ed28822ad456885cb158a50cc3a3875907be50fc563544187da17342e78c4918aa50cc3a3875907be312ca1fc3fd0c5644143d388f71202233443486a908421b64183873705a60b5c2a1943d80ba02da29ed42909960a3c1f6847327e614f4a1dcacf0b9e314aa1ccbd70b9e2a7a9f9cc4f0b9e2b2a29ed3f3156a172c56287a728661d64563862b2486233c45e9091154e14f430e53f38b9a173c6248c5528661d6462593f3248550de19782d2a86b0c1c16954318a221872834c7a9066650c416982d700ba02dc06e810f20d12fc63b08bf0a8671e9c92c54318a22147439b542f8ace06942de542d86a24aeaa15c4510a321382a14c3ed034616f47ff856708ae0a7c27090570166071a88cd0952232244a9a7c44b269d509e5d38403192150961a8841907bd508e83383df03ca069aa10c343221141a68348e28a83f1dcc33e4ecd9d9a1e02a0ec73d0d5d506e0cf81c8a83303bc20d52498eba4922a0bc3f3252526f603489bca5bf100c96f5415806e00940a854138dd63352a08c7570f461e52a07c5610075447688e8780a81b1da4201879aa817066c0e354098f56) (q (ReplayFast.packedGroup 6 0x171455b4a6b91a60f2c1a594ba91a754341e5473b8e76192a3e3c7730eaa18ee31d8e4087971f1c64b8c8528c2234c3e394b707960fbc0d194cd07c250fc52993d7082605fc1e3934491a732141e5953314d60d6c3e383ef0346533483983e107ca52f446983fd082e0a3c1098cc527ae0edc048828d0d3e54a2662d44d1662331411087611d9918f631e803a94d71f1c5358c96a8b3068c1f04a6b8f8e2dac3e38a6b077e294a535c7c714d648ac5294a6baa6651643e38a6b0b4a18ac3ae949707562f8c882903511ee23d4480947f119a409c4348403244210842d482af0d5d29ae3e383ef14a605141ba9073034629aaa30d4592a6632143ae83ef03460f841f283fd051e54b2a2ccc9d0f8f17143e34f83aa6e2c7a484c62b0d52490c14782eb07be0ff4a678209052220b441087b50966088c94f484daa6e2dca423c75d12111eee3dd864a8f8f1f1c42394cd2a663e0ca3094590b3a294458a8c0f04420f1c048884d032151663e3884728b254cca9c875d1f06211ca3094cd22122c52a9dc2e302124282884c221221251faa30d4cd297549261d88b26908f1f1c4238c84964f1ea4a304847aa6654e43ae8f8307de068ca8d943f07c20f942a894f3164e1664a9d8ba518fa08843158846964f0ff4a9e953f164e441c924890eaa7f0a3c1fe81a3289b5134845553d8eba08842e59033189d54b63c0944d91ee23d446690272486425426585d10b7d1f1e3e395331f0654e4a6694bb162a1d74110944d19151f1ea9c952d0f8e321288cc59918e91f1ea9983ef03460f841fe91192a761d743e38b12aa771664589511983461d741f782211d9a1664309860522322f7a766d4931d9954b67c194f2956f2c541108ab728fe2f843029522a9370fbc0d1952d25dd234e1f781a307ca4a3ca4d88d2884b0c448108615084953361f781a3299a333aa6ac34329a954b62fa928e976f1d843b18bb69f8b08b411e803a9f073e0c2e2952c956f1714a3f8ab717c13e0ea9995391f060fbc0d1907306ea051452c83ef034641cc1ba814520b20f94147875d1f8a526c1d5928e9f8b068c97785bf2612132c7e255398b963152a66c1a300724bbc2af85f3299954de1e39260aa1b068c1f7875306a2546c93185c110ba17cc2fa8ceba9da037467554e78eee539a7c1c34b0eb60fbc0d18f8307ca41cca869058aa6b158495d5533879653aaa98d1130a6129aea838a6a8f7722fc3dd49a785be269aa97c2e5213d54b6a838a50a4bb1d8c92e552b8a12134a819c77d20664cb2a94c33f021a071a9a1d34311bd517e20186dd28bd547e06a88af0bc1522e1a8948b1f95211e1a18846a7930c449e454b787de00d4a5b43cb87963212a7bc3ef29ed54762ec922087971d5c1f781a32a3e1dbc977855f043217cc2fa917506a20d64a8e83cb2a51547697783ef0eae157c0d1876f04320d442f985f522ea2174a7680dd25de17cc1f781a319d71384012951c99cf339c6758ceeaa230884a88552982ee1dbca158590aa4f43c49964cbd8baa175c65e55258b8a3382a91d221210a511aa6ac22129a94e1e9c395218c561aaa9f4c22127d20af2460c221057a2304996551f83460fbca8d8753199e0f9401188d3293617fc06f951da18a071a10cc219199d234e0d188d30b7d546e0d183ef24c61704a4d94c887770eec3c3551984424f8c15e88c1907623029a8c34304424d42a85c3112042542c21054bd87de52f466745f98a3617e22b4c0390ad1545e1d795158b96312a1c0c8510701544e34e86d6aa230d0c9ec550fa416126a7d8c6d70f2918460e281c700b605421d7c611190a3ec41d78b6a9f6318447d894f2a9ff53fc51f54c58172071a7d8c3af1909212e3b094c4875f0fbc1a581a31f6241cc82c83e51f061d64a8683af0f5a1e5442585bf0d2f41440e343af8d2e0ebaa86c1a3082610ac9b991f501be3fec8ba9012aa171f0c4334fb18da21a4c7d8550987fa0a3c7e45507878648aa815c34b20550efe1df922aaa0b15843aa55038dba5282a80d0ab10f10ebe1a583ef20e63ec482c83af29ed53fe2cb8a4e8c230d6c30854fd991a0c4458a54fb80be0722a44cc8d162a2f8436e9488a9f31b74a0654f7a51e036c8fa528f87ca4a3c1f054f586221c6aa5ec023006a52f2a77c30f06120352675c6db19d5184634c8610a557238446f88cd204e1e643cf87392555525647088df119a409c35692a929291846a77861129e5212e1f7949b038e47d404f80dd01be212c8ef905122e953ce2e58b5aa9df2dac308c61129d753ac64d54918dba1da43cc4611990a1844a4885d10d2a53bc1f781a3287e53c62e58c4f18aa31445ce94a906862434424949306c153be6428695192e3264a488c9d0ba2537e36e9377a6ee4fd2308c61129d6537aa76c41b109553ae2e58c52a9bf184464d52658a3613827d8c3e507c20bf4a6f4611990a52442e88fb10d2649942e58c4f160e31545eb8c510eba1b7418893f5121e244447c87c30f02184438e526583464992a66c4e10b8149961f78c9d162e325c5f1869319321b7418893f52796244c5d4886906a249942104fb19f623212a48c1a3292216fa7d8d4cd0d2a536c2e5859d160e2f5c7d88c50a9d3172c62754cd87de068c64e8b17192e2f8ca668c99294b1b74a5254cd993a19fc882924d192e3274a668c9507fa) (ReplayFast.packedGroup 6 0x16f427081a120ad4366a2390d924dd06760ce85bcaa8f08d4a99814106e1551608d8a6183a221ea520ca4114c1550e1d1812f0ea95506a94839eaa7f1ddc9df553d828200eaa99c34d069e00eaa94c3532a5154b60f5818eaa530d5401d55238a2a151a48fc06f123d175e2eb8cbeaa3705dc2c6457b8eee158c1aa87548aa7154c2ec857aa9a3534465d50998eee4262a8bc14506ed532ea658beca03314ac80c55139fae54367e1841f1e951f9603887e4a9fb018c23581510692113aa7bc855121d53c609381290ea953b609281c6a1fb082487e534f8162071a7ffc5670b79331e3af8cc6805b0fec31986cf05461b0c016934f03463ffc1f1830503da477a9e8d0fb101500b631986cf05461b0c363851d014a1d64a5d802d0e9a531c9e8934f854618cc36786c70d8614749a784dea3bb10448ee53d1a9760fec0d18fff07c64f448ec54cd83360f8aa63c6cf20c500b605283fb20ce0f7c0cd81a3082203cc01684dea9770fec058833105ad52de2e38a48a8ff1b7483c545ba99a4a42a2ac315134d513636e93e788061f129b7c8bb26d94cde0179336a68b2c4c2cd8afaa67f305c2cd8c7ca6072f242cd8bdea5db31d42cd8c0ea4c34ac40c452458b2247b42c5512f969e42562e38b4a9f6318ac8484f83a5620712766c22127cd33ae0d185c098b30ad47034ab78b8e2d92484c10f2421217638b861a909b1b5ca0847bb8f464dba3c0c0dd01b6106a2edc4e7260516be22484968b5314ec2a192ec8b4f18ac35444d189a231622acc5a70b52176c55b85591d9a42522d4c5a7248a156484a87bb1d99156ea61877c8ab30ebc2d390950ab2156c1ac834b0f560fbc3a3879529761c541a8884d1f060ce430883d90869156e1d785a70f560fbc2ac87471f6115661d785a70f5642541f78ab719d616a42ed885d16461d743158b1512be25845708ae924ba15642ad8781067223dc47a843511762334813885107fa24242d7879c90bb33aca5b83af109b1eac1f7884d225d176e1d787ab07de176a426d26129da1d7438a93350f560fbca2d8979109a184419c819b086a1e041fe841111ea409c3ce85d110ba188a930cb7728b62ed2897d4f10bb7103c89745a98b4e2adc6759095248a16a458a8b1f12be2b8457485db164516a62d494f6a48b0ebc5a1c7ab07de103c9bc45a98b522cf49228bb48b531d8ca2d8b7316ee16a45a1524584421d748194ceb83464d1255bc5a707de1eec4ffc3bd24c11eee2d383af0f561b5c93645a9a92e491481945a7a12a1eec1a583511d9a1eec1a8834b0e8e42541d783ef0b4e1e9c3ca85a928fe53c458a45a9956e41722d3d0950f760d441a594c70e8e0fbc36b879519d616a4a268b1f0b4e2ec23ddc9ff0f764cfc974510983464ba23ddc9ff212a442499f94c50c564254a7b87bb28a953de31587bb16d1169e31585c728ee169c5ad54f196d2516c5d354c7968e2bcca2d8b8aa67f0ebc3d3933ea2130ebc3d383ef0eb61e5488483ef28ee1d74a638780a9db171c5ce54c791ee23d4466902725fe1a2ca3c510987de068c839910906dd3b365b88b1d28b62eba55bc5c716b60884a108b9c93ff3b349bd8ecd212a27fc1f794c7156d53369549520a98f16a45b88b1d291a32d22d4d4c70b522c8aa63c62b0b521eec5bb4ab797d22adc57954c5962a41762e38b068f7708843dd4ecd93fe42541f781a307c20f9463283fd051e029ca62905d19722c7c7668b72a98b2dc458e8cb51d9b08843ae8ecca0bb4e3c5bb88c1164527fe84a905d28ee51ec974937b0b53422c47e87c311ee233431589ff0dba1c6c35485a929f952f67e2836ea947100c21054978dba4b8c8454ab797c22fac5f78ab70eba1b7484590330e36491615794a2a0bb0fbca6381a320e60f841f2836f05fa41741d594eca12b0ebc1f792450e8e4254a4b87a70f2a234ca5dc7a7034642048fa5497a48a42543a383ef0dae1e544698ceb875e1eac1a8875307de068c93185c10bda17ac0528ceaa92b037486254898e621892a3fc3510ea60ebc1f781a324c617042f680a529da03748fa5337803e054499b5245a48a42541d788d328c317a49774c6587de071a39fc769080631922d3c2210ed25124a918343109e169c39f4ec59d8a3e02a26d4891921491684a9244a68b0ebc3d592ab87de4aaa99fc3ef075e068c955cccf0046446282ec3af01de17b482e9012a48b234c6598cbb19021d9c1f783af03460f8466783e507fa008c14793870dba32dc3d39119a98a1892884c3ab29ed42561d783ef2a265042720c5c7188937de13583a2998b0ce439b4c658dba2cc618894a6956f1b7495585a9292929ae06f860091a751c4647485d8a7649121e5d2470c490ebe1e583af19260f2ca8b462f8b3231e21e5c85d0796325a2edc62b24ba27fc2d785da87973214469953310ba0f2c1a8862f04422ea4315933e8c5f0f2c3a981a30b82132c93185d12a6621741f78b310c5e4412469c85d07960d2c5b5485d990a068c1e587530b8229ac97785f30bea174442e88d32a660d443a683ef156e4f440e2942b0b2237dca7887a9065210e25dbc5cb17392ade1e5834b29e518be47b88f5119a409c921862f212929ae53583cb0ea6546ca998351156e171458a4ab78b8a2edc88c910894d70f2c1a587532a3652ea469c8d32a660f2c1a88a6b18ca))) (q (ReplayFast.packedGroup 6 0x44ae8959124a7eb17549fa50ad8236074485656378dba1aaa9dfc5232c5d3a4e31c93be943758dc50d8e92ac831cac3d8563f8012040c03f87d31132140c279915eac7b173c441563b80b602e28fec3ab23f91bfe37f9234ac731e440e2563783663a4a747c1b303563a3ab1ad0f1150158ce1768256a02b143480a56298ae25642970c0f700fd2896289849892df215443282171226215c464876d0c52100ca0680e92442108c21086eb0dea1bdc0ea8307020a0c6441e896f213e58a4037865e92df25bc6f98a249a4f4f1c9af41b1836235140d98d24836306c40d58d26a1ab143421e84a121a93a4e74e81ab1d253c8e104850d21a9286e0d88f22930b4b8438f4971943625c41108984ac630fa421c562f860a1c3ab16c1fd2c572044421562980e211dc45b5627807e02a2544c5c7151158960908160ac4704840cb495b8a36256ab10c51b2735587e01f891ca25744ac18b561d85c642d2777c1d31ddd586e40881feac330bb445b5617896a38aab0ac4430a0a11fab09c03f00fd584606d80ef0a9152ae28894aaac1f132c2dd5609804258220bec1eb02f93a4604d80991d215836401880cac17081c157882aac1300dc236514d83a245340af560781360b7c15790a0ac0b0814129560390ea1f7ab00c3fb0d9e5042affc6a1274957f63d18624a35b041c8d6556582565592afdc51908a2126aafcd24108fe57de00995f58032430a8e9c4a523a556be36695aeabe7143c37e438380da01bc1c155f18e32389c2d355efa74a0a328bcc6d322f1579e3fa83832bce01b42aa87ae964f0f1c59354318bd650c42dd4fc987d247747e487e1086149fe1f485bd0b82146c22591dd29711cee93f87390e7549fe93f877ea7a704049e9807eabdb0fd4a9b453389fa14caaf5c3eb06e91e663af86eb0f3157a63a785bd0b82116493255e786fe0e0c0ee8160abcb146c26f52bb8eb64aeaaf1c5e1032e200c455535b8dc64a7c87888bb07fa23849ad55e18a56117c9a9c71926a61922aefc6dd25e2169c2738718abbb1b8c94f93530e3548ce0f08501246554ee28081e12a75576e1fe824d073d57664648910aba30fc4ae855d787e208fcae855d589ba16eaae9c5630b2143c69ba90f1253d0ea61d4908caba30ea48fe55998c5622fc46895990c95573e36e9567086a0c1ca5053f1a7e21aa2ae6c0651d71572e7bf94d129962dd486cc76921b141fe3b4907f210d457e084915eab9310fc02887b6ab8f06ec0d3513980d644e2ae2c041023a06ac07f81972ac201faaafc1df0ade557aae1c50b275d570627f8571275d4596089807303da4592adfc505088611f2adec4b5237156ee08e81cf032d47c625784ef23e156e630681d5259156de095922eab6b144405d80b7004a01746f984e08fdf01043f755b3887a1284230530b8d7a4c2aad8c10f0a2202dc01284deab5f18cc3614fd79f3a0df47eb55ad820201faad5c63924a956a60d1875307c1569e127865cab4b0fbc1f055a38a1a081486a55a18d7a1382acfc6a50e19567607f81f721f201faacdc3c7031d4ef63bb93bca5c34b843bf53bd87564ef2909c043262e484aaccd521043a0a3c169525387da494aacbd2550546521a92ac6cf24a956561fb8349075a0dc26f7c7651bdd260e0238982a5f313fc97c52b385ca4aca9dfc6cb277d545e1fc951693ff0fc44ff4ee383da3b8a6f9c3ed1be5220e07d8882ab271e8c310525f8976497a91bc0f9246d558e1f5956287771dc43d183ba83e321040f8422581ee0892864c06d21914a1e3d592869be303fc6f848ff80da23fa86ac65921aa287aac8c1d12abd563e256804500fd4c4641187cf00fa001c12952dda5f2129c82f88dd002e001496e433181324c4202bc05721110c86198832101e5563602a8092a52b0fdc94a558b822602442a4558987ee1e52ac3c06308d5561614d83e2a4af495c3bf5583a67e17a4ac0418d82e20632ac0cc170b3a325aabfc5d5210d4e9e05893a6aafb028405285c0aaf705cc2c8954f0b1d55e6a94953e871b0e343aa5577814202940709175269555d60b483a2aae71d2c3a68134804f0fbc05080a301c2038c8ef8026a45348a40795571979e1bac5e8556f8c6e08bc12e8353043555b612e821aaac3200c3e546778cee1d52aaac3f503953e2e0b885909f1316ec2e0922903ce03ca7bfd5551765334e7bf8f891f15330e03181508baf330c2eb8cd2aa8f00ec0cf94b8aa0b0d4484c4ef38eee5412663cef3198d09261249546a5770d2495d41558bd20552a9cc3ef24e54efe37f86c29f671dcc9df4f778142028c1f24f758f1a072a755ceab1eea0ac47b74c9daa72327275cc0a52ac13ace0f683e09d5b3ab47d98eb905663dda756cead055e0ad47594ead9d5a0ac47b84f898f2e3e22ab5c5150bfd402e2e58bd69fff402c3cb900c834306847ff53718abe4dc2ab4c2f305f21b0aab3c3fd0f8955960f18178a36b012c8da556386960dc265fc1e3025605da268ccbf09a233221dfc34b077d5586225803aaabf046c0b0555d86660b6a1c0d4d129864414aaa88f506860e02aadc6a70525556622b84deaaaf0e8c1cf81e902f155565d4859d172129ae06d8a6aaa8f0fe4aa3555383760642aa8c3050e25553e28f8494aa9b1da4937554b8af24c421d2c3a5073955262b381a12a9249942e055498b76) (q (ReplayFast.packedGroup 6 0x36aa2d0c137032106c601581b10b42344468a8d0b064e1d643ab86a30cae1e443c78275050e343468782e1040a094c40f8823104e1f5c452888115222b142558d1b16ae340416d82b51106117c58c4b578a2644c2562c7590eae1a8c3338d211a1e30642cf87170c06151468d4a919a2a345c6408f5c8b4300ac66241b185023442033c7590082013cb35402b826e02440c88281005601040268d0a805702441938137031206441db9661005609d41408287036230c43488ac500ce13243ac805f093a11c454885a10c2e373c68d8b7522b2020a2d0c091064e04dc0c48191076e5984015827505020a1c0d88c310d222b143ab87890c4a326c3ac8c9314563252033c7890c4a12dc2d08b571ac635cc6e5806703aa37c2562c7570f12189409b81892cc201d43ac87910f1e1d6c22e84c90b42019c63b8ac51936324c5b596650912594458b82d301623f32033cd6b00ce359a618c49d021e12ec2608c3d009e30c261ecd151ac636146d08dc301fe0b8480a8fad1b9a46146dc4c319862345c6b2808301fe1f2c3e787ef10de229400b84610b96167a618c10f1862020c6848d0d1a16343c10290d5020a34848c285171a26152c0e9841f0c0607dc2cf88a7102530c63e487cf10ee22949d7859f09f6180c2a541b1812204dc0c8802b050e0a0413a8691076e062424e8327036230c42608c3d1aca358c684804f01061f2c43785cf2b6530f60d4849d0356043cb3087910f1e02ec05b82ad05a600f46648d4f1a92351c1028c3d0106341a61ec7c90fa221dc4228c3d2b7e354c3d890d51aad3326087807503c64ac49ff95b5053648a2618c327012204dc0c8802b0d220a0414381b1035209d424e87590f221e3c264805f152206ac91d935d08e2037406f82ad05a610ec618804101061f243e88877108a2dd461ecda31aa2434c1ed8dba986334346858d172b461c446904a9180be1d646b28d090082020c3e4887716ea11c20d8c4bb036116863a2858520ca4ac4afd85c083631e24312906880cf183430b8dda80571274048813703220edc033804101061f3c452802b0f22072c0c4874505020a1c2d081b103c64ac49ff85bb0bd241a22d0c7910f1e0b6c24e87590eb616845488ac72ca22a1a033c791026e072c3c78d091a020a0414381b31a160b6c68782b5150d00ae048813703220edc0c4849d0082020c3e587d7005606c46188041093a020c3e590ab258100ae3c881370396598403a87410e8a078c95895b70256162c24484870e861d1c25b827505020a1c03384bb022e00ac01d4c319a8a34941408287246e351c15a8d4a972703f4adf84eb24712dd6adf843b089611f427f8dd496af12dc68a49b38206563a193c7912a6e1a7c19348c18be21882429c7290c490c9e4d9965f16ea0c9c42981370eb21d1c3c887570eb63ddc1f083df051e2c9c2e885f10bde17a40798ce9054e0a6c3458cc5070216149ff81cb014e33946408b93186230f45ab88c116052e4e3ac875b220a4ddc6f488f72ae2100c41a8b3b17263f6c5724b278f1218824d9cb75064e1d1c3c8878907c226cc0f3862093670c9c3a3879107c226cc7bf8b2707be3ddc42981370f12420430e853b190603cc88282a711ee23d4664868b119a409c97f8c7aa1031d0c3c4878f0e8a420407992472862146c29181a70d821cdc01a93b6a10333a483fd2b107013dfe3c481a303361884312853b0c0133263ab933f199133a63a0874704c245525bacb7513660c9c67487470f221e2420b85a90c4933a63c481ed0c4126ce034965f13652dd609b838116ea0c9c3c4862107fa17446f48ce58d16470c6628c81183933163ac8468990332046e18dab09520a2c68a4c81894212bc6d6828b1a2d2dd619381370f1218841c08757026e2dd4b1c92b10bd2234a5bac1ed0e8e1e4459385e927fe4a3a593c75719010c9e09b869f064e0e024b7c76324ad0e060c4828b03150c9e345875727ae1d043c4878f0eb61d140ab8171064e0e04593858b0a26148439b832f067225bcae54b278f121e3c2e885230a2a331467243818eae4f5c0b88f7f0eb62dd40ab879129a20e041fe8403164e532a193c75727ae05bcb30965f10a61d1c3c880f3064e0bfc18283de864f214c3ab93d72cc205bcb2f80f3064e1e243c78ce899cb1d5c6728f7e99d3151c39b4ce58eae532c3ad8b750686598ca68485399ca1a7c4294ce58f1242024b7c75b0eae2dd43ac8b2104423292429c75b0eae2dd409b808b27ae06347bf83430f2254dca6587590312055cb3894d10f02572c3b48403043a49bc6898d6120fe214c34584af0c1a22ec1c08ce919ca4f8c4b75671811604dc0c481570eae4f5c0c687912a6e1d6c3ab8b751efe0d0ca6594d10f02100c6b0907f0d1618341c08c26831b0edc0c6566f80b244d2b36c759226959ae2348d14acd3597c3c486210c4a17c481656678b963132b32c16f0311598e201907eacc31d1c3c88f76acbf1d043a2807500f21642b2ec04f2b65596e3ba83a6aa4f549c94856598d9e18e436152e58c5a1b6c97254ad87ba433ca5656578792492ab2ac125245d50d61479434aca7115c2d984e4aca3088439d564f853e419ab26c101224955e6abc803aac97148c28d92349d67079c75956498abe5562b23c60f03f95916035810105be0352865c41f05c6432ab21c793038d) (ReplayFast.packedGroup 6 0xe3c1c983871cca5a74738920b2d3f12ec8d85633a17658cab4ec0c701a613ec25485050a1a39cc73d80a501e60bfc7338209215f09448579126a077114481d569b89f6029427f85010a0639c473c8e7b08a2124c04691d8ad3339ac1c78e64a57f113c95f569783d605e2b4ac2e109fe01c408485230a3a39e4739809d1cc2075487290e12d125a0cadf5693855e399ab32c50b2cca39e2b48c5711ced5a3e081807ead1b39a4b45c2851cd55a262528e768e270bfc28e86bd0e255a1e1578318ad0b0e3c73556838ada39dab40d50f1ce114f6151853d2ca7146cb29567f871239aab3ec06f0fd6430c446801909ad193e04d864eacf7399cb3cc3db1cbd246e12b90b32176000c48d565face6597ab3bc6590a1a4384410847f2ceb006450f567382120bbc2539014ace30abc46a566d8e521522b32c50509fe39cc73a80a522c9598e170806f21861fa484f8203041222c41568e670df20f441ed86a507ae333ab2fcde104ff09fc7355207800600449035145a28a3972b1ccf231cd5581673482e50212129c80a8e652c0a58b61348e6aac0b39a4253871709fe0424731804300fe1f4c44c915f0b9614daaf3c2751cd538260f495cb02ee008473b84a5095239d47048de0ab9739acadac1852b673784ac6c4a91ced4ee618290df2aa13c8e73081cf03aa074c72f8e791cda32fc95881850ad616146f08e771ce212a479190e10f9a4ee2791c3db1cce20b44208f231cca09a41368e631cd2081c96b4f23a56216141ed8e671ce232fc0c28de11cee12a42b5857f0b0e028403a8d231e4639ec8ec9203083a10a41ec8e690eaa0c7438a92229e473c8c93380092459560650f8e70aaef0a2c73548d785e2140c24984950ad6161432b8e791cee1e5c0f086fb253a22bc46b5571830a39aa8a0c659087a1434242507b8ad6161483d8e790a9a143c3cb81e1228154de869841f03a658b2a65c2cb121119863328660a7ff12dc70953e3a7c639242539006a7c7127c2518e54a76f297451f859d14a54ebe1b7908d00c20532764c6d3065e0d8250dca1b1d9143d62be858304293bf607f81f69d0b0fb487a4e7f9cfe0acc1578e849cff39fc1588efca73f343c20f8d12a58316243aa4ee9a5823ba42778e74a58313d42738e72a317040c8c58532a4f707442b88164a4df13fc30b84a50a6d492e02d8152a473139c29986a71122222426a522980c6054a299c4e70a65376e6ed82d8a403075c82f8807102205849008196a43b040c258918b0a6d456602f966ca2af21ec47f801708f943d683381e507bd437e3a886bb1c49435610e8df2a17317f46ea80f2a157044cac650818b9e3132832c191243a06227e6c0a5014602841f38f7f8ea617026edc01f0062376a6fcc1092c15349e69392209be3027c051912c9bb70cbc1254dd581ca55da6e7c3e91eed372e05280a3273d371e8eb86c49b87141485c4d6b814602841a890669acf06b40fc4d5787e6492a6a9c0a301420fb41f14d5187d20f8a6a7c0a301420fac93d48ef91de455c94b4d4b846e545a239c6d308e53526a42936c9a8f0fb416082f707ca079407942a587da351c14f82a49a8f00ec0d294b89a8b18cc01b82a306b249548e090670a3a069426f4d25814602948e04ce985460fb46f982d9021a02da1b0c3f7046e0b4a1a3c34702720d82672c7890c49326e3ac87430e821d5c35182710cf92076160881c990319f4351420b840a082c1af4255840a095263bc76321ea511a5bac73d06bd1ef643b88a08c8f068ca1f45c5a2b256fa1aec10f064f14442a4402b80561d6c5198327005604dc2e28a4f0c8e297c52b875714ba1d6452a8791291a28bc0e58a3f0eb229549d280b1149211a422f8d1519923204345835c8c8f00ac3ac875714aa297451f8a5f0c52441447b88bb08dd171601587590eae1a7c5278a5514ba296c3488a5714be18a488288f5204e23f446487410e8a03ac9f684750ba2162a2d0cdf314b111be8488a48864f00ac516802b0363173c5244067a8c632ba015c0670056021c0d8966d0eb211bc225828b08760c9c3ab86a3050609dc14486571ade36046ce8dad1b5e0814170850504a6437c24241b180ce0a2c3ab802b064e019c04581b10eb21a8c2d08dab0eb231e422f8c448b4336ac25084ab1b5a36c41aec4910a9106c603381b1051636aa0d8c06700560c9c3ac87470eae1d6c6068c1b169a304c39d821f0c8e0d7414586a304ee0a2432b8d81213236745c882e10ec6094c3bf881f104623dc45288ed0b3e171408f84410f79019e0d883270056019c2d08cc518ee332404187cf114a1f2485d8877076e1d643c887570f1e1d6c351827505020a1c32b8b751936306c5a68c1313622e442cf87630686180c3bf873b2ca223dc47a821f0c8e2bec466885105a60a3c6f995812a4223b49d6811f2bcd326e32b8dc31b0a35cc3338c9b2c09332625784b11b8d31de01581b10b42331419387590eae31dc66484af0d4619b43338281050e195c6c28dcd1ae636849d690af1bf133260d883270056019c04187cf114a167c301854499370bbc1708da698ef00ac0d885a1198a0c9c03387590eae320404187c910ee42ec351827505020a1c32b8b751b0e35d46d18c3d840a30c6170825296eb3d7424184811b0a034c00c825296af1f5c49c4ac5895211a46e14a9188d2))))) (q (q (q (ReplayFast.packedGroup 6 0x39941738e6705de39ec35e8e730d4a0bb473683db1cbe0b8473481af005e0b74065969b1bc200a473091471cea034c0678119006e183c2d89297100a20243e6888d1166135c2f08009088615ac738949d093a382a065ce6505de39ec28e8e730a4239c422185231cf200a41738e6705c239a41768e6d01a603340658119006e008401792c307b60f4472f85b1252e2014404888d09ae1a9415f8e63040a1ed4021968aa28f0bbc73d81af0a2e451a987c51d0d724c3aac7c0cf03c23c8c1c58e6caab7182c28088b30b26169490085e0a4374a246f0860b0a02206425b8e6f2b1e48043e488a90bc216942c9520183aa39828a6c06b0a02206487287cd2b1d41160ea9044a207140c28685091cea39c473980a511cd42f628182f121c93ebe17c91029c1703fc03f4c1f85d6556a47fc8ff08f91ffe3d38624849f42a478b41afad6a06bc7058e75096239da0d7ce0b1cea20640d785011cf2093cb618de0849f39dcaf38e651c1639d40d785011cf207b473681eb1cba0df473081e7258e206430b90bd229906be7058e75039a39840d78e6d03d207940f68e5d258e39e43078e770ade1ffc0b041af9c1639d440c824f035e378460f8e612bce399403781cd05da03544088faf1cba07ac73c860f217a07fa8b5c025012542f620f968c9f5f579c7328e0b1cea206460f81cd05da45aa60fce0b1cea2064af38e650132032c72f81e303ca079c72e8e6d1cf2597c83541af9c1639d440c95e71cca06bc04c8003001e397c0f181e51cba39b47d7921a835f39847058e751032093caf38e65039a5b0c0408e7905da39b40f481e51cba397c96391270f9e06bc900481982065ad2127d6b51032579c73282ed049e39b485890bc9033195c40c8e7101de307cb5dd1f91cdd307e02296bc914f01fc004847e9033229c40c4a43893e474240cce0b1cea206472e8e6103d639e43078e770c3e12942b68a4302de307a453ce0b1cea13fc40c8e5d03c6397c04c81cd2bce39940378e61020e07a473682ed21ca43840f58e7901de03b424e90450e2a39dc2b6848324ce195c3888e7a903339dc73085711c1639d4252861710321ffe3ff88a70b3d2066af38e6524f62064b5d568bad163782b5fc37d1ca1382eb5a95e71cca01bc0e68e0b1cda07a40f281ed1cc2397472f92c71cf203fc04c96c92d9a39c4b5f96c720be2374735856b050e38ac7348e6f05c2011486056c79c1639b40f68e7903d239740f292c71cc203fcb6496cd1ce25afc72f80992bce399403781cd0f9e449473196c701a95afe28785071cf65afc73956c7abce399417096c6ad9b382c73681e51cbe026473080ff03da39e40f48e5d258e579c73281cd0a1615e44d2891f20be39a43e791252d955b2624e84c1097639bc73880451f5e2692705ce0b0df55afe2288e129c175b2472e8e6101fe07ac73c81cd083e382c0ff860d1ced382eb648e5d1cc203fc0f18e5f013207ac73c95e71cca0bb403781cd101a202c40890ef116e4c44b5f850b0cae39ec7058e70ad93579c732837d05da398407f892123fe5b22b65c27d1cc55b2673196c784fa39a2b62c72f0a9942c68589126ad7b579c732806f039a430404c8e5f03c60794b5e56c3abce39940e681eb03da3974b60ca231cd95afe06380d32bce39940e6850f1cf207ac0f696bda28a39b2b5dc37d1cd95ae68f284e49c17031c06995e71cca073407785d10a0e39cc22895fb228a078c9878e0b0d4a399c1048298ad6f0404b5a4819839a07a40f281ed1cba4b1c40c8e78a17b07a40f290bd1cb959feb3f8e6cad6b55dc6f056b3915e21f2b58c2751cc95abe1398de0a17b42f472f56ad84da39aab2fc56f1ced560e290849aaa4707a40bf53cf89fa4cce21f84d4a5b709c4734427384e639aa37dce69091f0a1c735448b9cf61c5c28181090cae0b74078856b0916123c72e806d03ba41ac73282fb1cce4c8445886f90df61a9c3cb8e731cf24b6c2c9506b83ba01b41be906b21ca43dc410801504b141ae0078011279d235e38b810905ba0c0417e8e651cce597c73184b320d65a1a247c48f11ad4b6e247828f0d0e39ec2b5865701360b7406e85850bd216dc72e8e5f00da075c89d8e692a46499473a86a50e2e0424999513b85ba0bd417b8e651cda08241be82590ff64e42824c71722751a1e73d80f101ba140c286850f0a1239d47388e791ce6123c2458e770d0e18e474992db0bd21532343c48b20de17a4824868729a21bc4ac18cb2ad5710a490145e58ad6398473b81890c2e161473c850103aa179296bc2df25ad5aa61808d23006a04c4b5487552a7e1dcc13356a9806a0c04338967f04cd5a9e2c28e78a08b140482256a5893a03d473a8113224e3782b51c1ed0d7a46a2b50ce6b04d2398a13fc27f1cc55a7602c846a9f7b0054129472b894e3ef432b872b0e215a6e039811101e558ce0e982e3116d55c604d82e921c902260449632aa8313fc27e85031ce239cc73d86672bf5451e17082e71cd2451c7334089811255c473a4089830a05c403a84ff09fa140c7388e731cf6029422895fb20aa5a6c3ba867901125502b19c191071e39946f0817106f2031c27d8e771a4606441c98387071639b4ab88e7509fe12c473891272a1e1f2432b9632aae305c40b4816d2ae2044c832557182e205b403a83791cee348cab88de10322) (ReplayFast.packedGroup 6 0x399403787eb1132061473886511ce60ca473d812d006e135c32b86e32bf61254838849d097639e447d8e7489af09cc732806f0256397c04c80cb005e00a40d7816901e603d406a8807030a39c43288e73025e04b408c80371a46193c73381990b4a139435f87550b1219ac24d4185865239ec0178029035e05a407980f5030a39b41398e650256397c06586590a1a135a328c3291cf614240178029035e05a407980f504e63994037812b1cbe026409680cb0232194473886b920e2210c73c46b9865239ec28484cb005e00a40d7816901e603d41398e650256397c09780cb0232229c8d48e788ca30ca473d82731cca19647044329835e061473682731cca04ac097812d0196348c82986a506521d5435d90df1cce0de410490a3103e43bc14c432982d241bc38887151a4606bc095812d025e061473690530d7239cc017802901e603d472f80cb02320e6c328841b083a0ca4734831d107e200c94b8e790b0e0f42837cd23035e04ac096812f030a39b482986b91ce6195c9068e091ce11ae635c86bd0ca21d52829c169030a39b4097812d006e348caa88657241a39c470484e11ce538260178029035e05a407980f5030a39b41398e650256397c065850509af135c04c90b32bf20de470448a780de0264421c1db01aa201c94b4673871639aa328c39b1c4905a60b495771bc2040437d416989f6061473680cb02d239ac1c58f2282d313ec1398e6500de04ac72f8099019603543f490e5100e42a487086511cf605a428c85111ce239d432c967509f65a2423f41698256397c04c80cb09f609cc732806f01aa201c3288e7b21ca438406f81851cda04640108e73252e39e428f85151ce239d432c8443227a11fc6f0849d1c1205a404946518232210a0c2c12b1cbe04640c28651100e19cc421c5230a3a0cec73c46738ca2201c0c285e70256397c0ec83fd04e6399404c812f025a032c01a81af1a46210c32b920d1ce2414c7338673114e1a9435e8e791ce6142c2d8967ca0a707640658119006e082432784b30332141440f85a51ce643bc27286a50531229e33986bb0d7a1d542e090fc908700bc01481af01e6194440381850bce04ac72f81d904e63994097812d023200dc421906f244a39cc45391e520a548960958e5f03b2194440381190b5a066287ec5870c0141be0c285e70256397c1398e65006e04b4097802f005206bc07988430ca2201c08c8e790676397c50c88a780de1a9435e90fd1ccd210e69188431cf2142c2838e711ce6560c98792c0908706bc69188431ce213fc73a88a70a0a39ca453c7110a864df43aa85870bfd210e2c295828ca306142f3812b1cbe07641398e6500de0264097812d019600dc014802f035e348c3e780d509f603cc4538e790ca213fc27e8e711ce6161490695fa8ca300dc096812f030a1f3c0958e5f03b2026406582731cca01bc2f380d5005e00a40d784fb01e6229c73c884310460ff401a8e7522ce3984734841f063a1c543288e710a0a39cc38886570966399c35e86728ca3348c32848a79a4614042858e710ca34834b5293a08bcf00a401781af01ea206407985171ce906160958e5f04e63994014802f035e39ec0c280f5103203cc73a85130a2a14447388e791ce616c4b4193152d66179a0c2ce7b0256397c0ec82731cca01bc04c80cb20de451c06a90e5115e43840c2856b0ca239c432c867babea1212328c56b0256397c2c28e790bce16942d885931ce506160958e5f0132032c0ec82731cca01bc8a387eb111a1fa44588037030a39e432886591ce257ec24b969f1ce612dc73a85b11c4e39ba328c797019657cc352867a830b451c01b91fb1ce239ac1398e650cb201bc0958e5f0132032c0ec90e50f9a4384328817d030a56d44538de08ca309cc73286590256397c04c80cb03b219428a3c12d0256143c28685091cf239c473990712bf541be73d82731cca01bc0958037005200bc0d7865720de1dcc33d914709f6143c281850d1cf239d473885ff205a46c28a3c6a50cae39ec72f81d907fa02640658037004200a43f480d51162201c37e87971cf2451cb2587932971451e0ec8119035e4794300467b8256397c0ec83fd04e63994037812d019600d433d506f8cae39ec0958e5f03b20ff41398e6500de04bc09680cb006a348c3aa86390cf719cc73382090cf60a643538e730c9e00dc27d84e08cf702640658119105e43bc40387e30332143428485a51ce241bc7394673a7620aaa139d685025e04b401a8d2304ce09cc73886730cf61d52139cd23025e04b401a8267057e39ec0958e5f0196451c1398de125b648940ed8e790a2a39d4a9fc2712c094b6e08092daa44b348c15f82731bc239ec2868071013219da8a3d6af005e00a40d780f301ea348c097812d006a099c15f8e7b0a1a01c40958e5f0132032c26b8677a182010cb5044d7839e3982065c2dd09ae39ec01a80cb0cee19a4133467781965ab473482e32cfd19c601b8035244a19e435c83550ce1135e26b80ca8ce354fcac144d785ca4b6a19dd2971ce50c8e19d870c857f19c433b40cb85ba00a40178035035e399417782e105ce39ec7348e67019603cc15f82ab06464ada15fce6505ce399c1768e6d07b600dc017802900424b0c06582ef1cf600d40d78d230d760afc73c83d10ac64f342c3813487a35a8c2b38600857f)) (q (ReplayFast.packedGroup 6 0x4e7490193b9084e4b0c9e683d107c919d60978e5d2bce39940b1837d1cda0de47348185085239ec0c9815f1ce200dc0108029005e06bc27d850501e639cc9ce86bd0ca34b0c71241639cd20614af38e6502be39c40978e5d09ae39b40b196651bc2236c73041639cd25adc0b144d7830a5adcaf38e6502c6057c738812f1cba00a401781af09f613fc0798e75022637844908e60830b5adc2148e7b2bce399409781932ae639740eb815f1ce2032c08c81af01e20c1417f8e6d1cce0df40c281630332142c2d28e792ba61802214d5e71cca04bc72e81d702be39c406586590a1a135c3288e692d6e10a41be8f171cd9194626b815f1ce2579c7328659025e39741798e672d2244ea26bc15f1ce2579c7328659025e397408c8029005e06bc26b80f5103203cc73a85150a2239e44778e7289af057c738850d2bce39940978e5d03ae026403680cb0fd242a426b8e690dfa287c35c8de089af04bc72e95e71cca39ac0af8e710a1a075c065809900da1fa4854865904f24eb4731442982be39c4286812f1cba075c06580992bce399432c90b2864719a473d416382be39c40978e5d0132075c08c80cb2d2243da0afc163064655dc6f081630cae057c0978e5d006e348c1be84291cda030c0ef81d71cf2397c28f813102660f6c73384b321761f243289126885304bc72e815f06fa39b406581630cae1fec78b8379035e39ac26b8e690852106a26bc16320e219bc33a852101965adc3fd86572aee37843278e67025e39740af837d1cda00dc0108029005e00d469183db279a397c249809909ad41c606596b70ff6058c32b864f1cce04bc72e815f06fa39b473d90712cc60264b3c507182c619ac3318e7b006e0084014802f006a348c38b8e75279a5a7a78bc2f705fa39a473396b70c9d1feeb5a8f17018e034427d81630cae04bc72e80cb023200dc893849d092615ac3fd81609e2f03440978e5d02321f243fa81610ad63c5caa08e749e2f00dc27d811901a204bc72e87c90fea05842b584bb092509660978e5d005200bc0d791db022a39b48a5837d1cc9058e01b8163092a3c5c0978e5d114e0962837c7150e2e471473d4e09808a462c9c48e7284b300dc0b1849b025e09646f08819092a12742b58e5d023220fe858816084b300dc41f8163825e3974065811909f6147c28c85131cf239cc73a81df013a206443d812f1cba147cb2f8e7882bf04bc72e80cb0232057c27d851f0a32144c73c8e731cea077c04e88192cbe43da0afd6b504b239a4b5b803702be125432b84930196058c3fdd05f26220c8e3368e6484b3096473a803702be12542498029005e06bc3fd811511ce3ebc3f0868684b300dc0af84950cae124c06588191cee55dc6f08e0902c612c473487fd20be0c8c85487cf1cca01fc00382589c1300dc0af84931cee058c82f84b10f9e414a0afc49d02be417c3e795771bc2382473283231cd2414eb5b9126864700bc0d78d230ff60bd48a588e722060c8c73a4e09aaee37840af905f0f9e1ff4854849d0196414c7048e69018e1fea704c49d0196382403f5053ab5a3826003825082bf38240af4f17897639d20b1c12f1cba04642b5816282bf04bc72e811902bd210e90390b28ff704bc72e806d0196046401b905305ea0bdc1798e651cda399c0ee809b1086439440c8e750976124c24a856b0cae4e143fd8f16a0a704bc72e80cb023200dc014802f035e348c079969b01ea378473081d102be432482f809900061f3c72f807f026204cc3284e09825e4ff2453c1d11cc119c6b568e64864713f473d8e730cf219c419148438ff220840b3918f1e2d09fe28f85191cf216c4739427384ce126c1bc856b272106164028821041205a61be8250825f05a40978e7b05fe0c14095812d07cd04be0b4812f1cd20bcc17a8e671cca09cc40f81850cae12ca0c2c273103e05a40978e6905ea39941798e67041256040b4812f1cd20bd4732806f030a04ac72f8099019609cc8a387e3103239d4078803709761252139c12b1cbe05a40978e6905e6399c17a8e650412061407880cb023200dc87788030532066435286a70b4a1394739412f825e39940b483011cda0bec7338273083e3982139d6b72c165a82097d6b7030a05a4078812b1cbe026401b82731cf2143c0978de10dfa39c413f8657107f12fc24a427fad6e09fa37ed6b70cb209fe9f7827e825f0614037812b1cbe026406587e9215204bc7388a1f0d73001c860412f830a04ac72f8099019605a4078812f025a00dc69180810ca312744854081810244e432b80452d7509ce01b86510a06143473a82731ce11946b5b96b5030a01bc0958e5f0132032c872816901e200dc3288e712b1a59da328c5850936124c32b84d7893a02020c2c16901e203740958e5f025e04b40658037005200bc06181db03b239e473691d92aee0c0473d8de11cca06147388329ab1a40520c2cd230b0a416c24d41699cc2061473883291cf600dc0b4850f0a0639e473a82738b0a5a7a0b4c12b1cbe073c35c86511ce60ca473d802f005206bc0b480f301ea09cc732806f0132032c08c803701aa1fa440388b109ae1bf435296b88d73061473886511ce605a40958e5f013204b406580370cae57ec24a907123f212ec25f8e791cde39d48a68de089af04ac72f81cf0132032c0178029035e05a407980f504e6) (q (ReplayFast.packedGroup 6 0x407c7338f1f1cc10a1606e82691cc60e24133901f04064b5c7334259ad42010c07a807e849f5adc3e69126834b1124b5b85370e2e4ffc73d41599cde0114258906f231639cc3e987d1108a1f243fa84b105c25adc0d785192bf647e42b58e6f2ab639e42c28e5d031239b4837831d083a05640d28a2902c906960eb8e091cbd056602287c921761f2c25882e12d6e01ac17e83051cce39ec04d90a30a0622dcb1f81591275062672e81dd228906163e988990f9221ac27e91f91cde4bac022918b087e457c26a87152b3e39ea0b3c4a9095e39c42fd8e6e82c718cc32a412f9cd65ac42478e691cd63984b5b872900de0b8414582811bc2398c1028e77224a1f243e790fb2176204412981630cae39b48e292d71cf2399c09787b11ce5058e0e9841f0c2607fa0afc1d301a504ce22493fe825f075498640d3883e07fa065c1151f5d00be7308de1018e0344069802f00ee032c7328e691cd604bc73696ab06f22092097c0c701a201dc5118e64805f00c40d7802f05f2459a018c0290062007c01980a51ce61414738866709764e8a065c0c701a200a40d7807700f2399473888db1242141403483791cda39cc89392030f9e10740658811258e397c0ff8603026500be7308de11cd200bc27d81af01e604bc732815f02ce058c92386690e21058e1bc8e611bc200bc0ab80d109f606bc2ff85fd02c615ac2d292c71cbe37ac0b241679cda107c6f080c701a658b473186692256407cb49416389f6381473985051ce219e40b3871082bf39846f0812f1cca13ec0d7802f01e6055c0af81631c0a39cc2828e710cf2467c0b3ce770312150434e93b682c706bc96381331cbd057e0d792470cd24712097c02f018e034406981af11b6248473583791cda480c20e842b025e4b1c72f81330c06491c0ff91c5026b204432b93108267034427d85ff1e3615ac2d28deb11b904be27d81af01e600a469183d9019639cc2828e71025e17fc2be8583241a1d549b986b1273904be9239555238a433c90640cbaaaa48ba017c303060a39944908e6c805300dc0af8e71026a397c01484fb0a1614140998e78805300bc1428e79005239ec1e884290ac604bc72e80cb02322984730413389ae39ca014c15f1ce200a47328659050a39e401784290ac604bc72e80cb114e058a017c563005239940af8e71025e3974065802f02ce04cc73d865920d639b417b82fd1cd2399c46b84b31cea209c4409315228239cc81e8e6e82cf03c42b180291cca0a1473c815f1ce204bc72e811901862064b5b8e751cd2096417c82f302ce39ec73387fd0cb2093a099c563005239940978e5d0196046418282ff1cda399c0ee837d22b500be2b180291cca0a1473c81351cbe04bc72e80cb023216dc739809d005e04cc73d83051cda07748a14133805e04d472f82851cf216dc73985a50ac600a4732815f1ce204bc72e80cb0cb241ac98e8e6d0d4e0bf4733402f81e2158c1428e79025e397408c80c310325adc73a8e6904b20be417981671cf6399c3fb8889026a397c0af8e710b4a16dc4788e72805304bc72e815f1ce25a4401482f51cd25adc0978e5d060239b40ee82fb1cce026c0c24029850a39e409a8e5f026604c40978e5d01960464014802f006a06bc69184290ac6121473d82bf07a2148c13380f306f243dc0ee8e6d2d5206945354485890a09dc6f0815f2a7e39c22b1c15f1ce204bcb488e5c89cb146c26bc5b709bd12161428e790852057c738812f1cba00a401781af1cea145473080f303a2044c6f09691050a39e409a8e5f02be39c40978e5d0196046443d87e5013a128c7398e6f0b6e40f2214c029005e06bc07a881901e6145473a4285850a0ceeaf38e64850b39842148e6902be39c419d8e7b0cb204bc72e80cb1cd6121407f8284890b077c2bc816286770cec1e8c1351cbe00dc1e8433b885239a417c85e7067506160658184850b0a146f04429ad6e04bc72e81df02be39c42bc81351cbe032c01b81630cb239ec19d83d1813602747338e730a3a1af40d284e4867704bc72e80cb03be057c7388579030b046443d4163a48257dc242413582be39c40978e5d00da032c04c81d72bce39941e88e6902c65adc32b81351cf215e428587eb110219ea09ac4d71cda00bc1e88e69030a00a40d796b7067610a473d95e71cca04bc0c9815f1ce2397401b8021026a141427f96651ce639d46f08e6111b61ca41bc930b0ca104d601783d11cd2061401481af2d6e0cec079812f1cba075c04c819300da032c08c803700421f8c40192c3033204d42d2856314d5135e1e88e692bce39940978e5d06fa135a1e8c4291cf6579c732812f1cba075c04c815f1ce2032c08c8029005e06bc17c85e7067603cc08a8e7509fe39acaa590c91cf20de41be96ab1cd90cee2148e7b025e39740eb809902be39c403680cb09f6147429185170fd639cc73c8e7511020cea0b1c4291cf604bc72e81d70132057c738806d019639a4b5b86750fd622040b1851d0a46145c7398e791cea0cee22185792d1211f20b1ce69025e3974af38e6502c60df47368379030a064c01b8021005200bc0d78651025e397469181af032655cc2148e7b1cd206140b183792bce39941be8e6d1cd60f4473c802f005203ccb5b81d70196026403686750fc6200c08c939d0d7a0cea1e8c02f005203cc01b8021006a) (ReplayFast.packedGroup 6 0x348c0408e75022a39840c88e69071e0e2c1c983871cca39b4a8782e103a6195c48d40819cee00a40d7817f02f202241bc803101ea037cabb8de11a4612c40408e691cc20644136838b07260e1c7328e6d2a1e0bb40e9865710850206abb852500620c1c08b40318df65adc12c8e71006204bc040851f085639e2040c2591ce21becaf38e65025e056472e81dd1cda06bc0eb8e5f014201e40ef8e7923b239ec0408e750e2e4b2c73382e12d6e0c743e888452d0e39ac1408e6282b305640408e750062096473880790df6579c73282e12aee378401481af02fe0de418e87c92176428c12882571cce001c32b80a32bf646540798e731cde0bfc1e88e7a863b05640408e7504b239c4abb8de10df65adc4d991271cde12740ccc449092505660408e7504b239c403c95771bc21becaf38e652d6e06bc0cc8e6d2596399c0ac8657096642ec13fc7c9034b468c73b4159833239b409780811cea096473895771bc21becaf38e652d6e069472e81df1cf239dc258912723f205620d2c56b010239d401882591ce21becb5b95771bc2161473b8e790962182c90d824f1ce6224c29881a525d5066609782591ce207740f08384825f020473a803104b239c403c86fb2bce399417095771bc25adc01481af0712399c051812f1cde011425689b32272481c3e487d1013a004432b90bb1152211473995fb04a214641bc92cb01e639b417f837d1cf63974959817708061792097c3891cce028c0408e750062096473880790df6579c73282e12aee3784b5b806b035e112409790e5013a39cc28c92cb01e639b417f81990cae122c903849d20a9066612c8e71013a39cc28c91f8825f0e2473380a3010239d412c8e7100f21bec0d7812f0332125496580f3092639b417f848a833304bc41082591ce21464739809d0332125c32b849a833355dc6f0806b0df65adc01895e71cca0b8412c8e710a3239cc04e87e31006147c73c930d107a020473a85211cf61c5c18e841d01e20e2473381af0ad60f4c736841b06f20f6c1288e5f002a09fc0cc43d38df6579c73282e12d6e55dc6f0806b0062096473885191ce602743f588b30a3e39e40408e750a4239ec3cb929d1ced0e260408e750062096473886fb2bce399417095771bc25adc035809b0412193c99090e50cae20c43e689b31cde11240979289274239cc73d86a7053104beabb8de10df612741274081825e123c12c8e710712195c512808107a6480473c43d38b0a4ff21c4c3d31ce639ec12c8e710a2606bc03c848f01020e249658e670d4e579c73280310df60b84259882710be454437c408187a639cc04e849b0df6579c73282e12d6e0f4c739809d2aee378401882591ce2144c040865702ce39da24dc0310df6579c73282e12aee3784b5b806b0d72430a1c4c3891cd9123e12c84bb1ce10f4e12c8e71093609647388657097639ec1e98e6d04b239c482a80310df65adcaf38e6505c215ac8358e5d08a2144cabb8de1262222bc83d43d384b239c428980792aee378437d95e71cca06bc9658e6709764a2432b848f096639bc85d80450f9256b42578e768063096473883d31cea00c42a08e7b0a1239cc24dc4bb25110f4e24d8e790df6579c73282e12d6e55dc6f083d3031239b412c8e7100f2140c27e8e7b1ce602948ec4541835e09647388079006239ec2848e7321a213ec37d95e71cca0b84b5b95771bc20f4c0c48e6d25961a1c26bc4bb20a900c624d8e790df6579c73282e12d6e55dc6f083d3031239b412c8e7100f200c48ec449b8df6579c73282e12d6e55dc6f083d3031239b412c8e7100f206bc280850f0a0e39d473d8e73060a43421e9c2591ce200a40d7849b07a605e224dc2591ce200a40d7808902fe0f4e2c28e790a02143c1e98e74865319641e9425984b239d419483d3825e39ea194d5771bc21becaf38e6505c25adc194425988ea1becaf38e6505c255dc6f096b7035e59cc12c84a709fe39ec18d86570936399c05182ff01e601d472e83d309ae027448c8e730d3e1ec226bc06b09ad0f4e0ee83d31cd9126eaf38e652aee378437d82e109fe5adc253831b0cae59cc73d847504b2082424d8e6d2aa2093c352882d05310f4e69181d703be397c73c91c50e4e1c841e987948937579c7328209013613fcabb8de1094e1bec17096b700d6126c26bc8b709ad126e27f95771bc2129c37d95e71cca0b84b5b849b215d135e3e491268937077472e86fb2bce399417096b706f258e2247d14f1d2652aa215c42b1cd5121615683188857563c0ef8e5c8853129cb4743d18a4a12b4774918b087e5a3c36d87c910d61352113c20500865a3c113881b0fa10e4603c80f3006612521c2d6a71cb90bee17290e4802713fc0e884a50ae20bec009915685f712940e8857111fd09ce27f849f229109667388e652d2a39ecb3996b4830b5ab473b84b10a3e01dc03581af1a4639a40c2849b0b0a43d472e90530f921f343fa82fb04e6397c050825901e50bee40c830105f60c0c7368e671cf6077404d90bc830b1124737804508a239cc73b84b10a3e206403f918b0e2e39ec1818184857f485c73c425984b239a4735828584d2398c3e888450f9243ec1428e6d070a39741c782be8713074c73043858f9243ec1428e6d04d2398c3e888450fea037c69181dd057e0de41c8838502ca15ac2b89680857f)))) (q (q (ReplayFast.packedGroup 6 0x3dbc7078f7123e23db214bc2971032448c3fe82b11d563ab48f88f72903338347b38f6923e23daa14bc2b3040e02a4888829684ab206405487d90faa208487d825522463be414b42559df6095477f484383a242dc0b2426584ca4ecc86b83a2904b07b463281a32406148c30083ef03960f6c412863910861b1a453c4ff25b9217e0e881f890871ddcaac938909be4aec7c59414904b0c140f68c6503463c6c1f78523014258bc939924719c9206e0f683050a46476496580a12652477a40cc0a71cfe3bec15a8f028ffb029c7088de48ff7482c24947ef804600d40a647e58292050431d47bd8f564dca395c6dd2a41031e2cf88a1114621dc407847d01a2031c0fc47278a1618342b6847d0f7a167a390c4bb0e651c0e283860d0bc11c0625795b921f2382a37ec11d0fdd1bee251867a8d73141c9684687838e016c0e241c980c201740e4467ba45a56fa33cc09d1b8519de12e90988ceb04a4a0746738bde187c289858c8bcb0edc2f2467187da0a8c6a2802d284519468b7955107bd193e36794168c7b0d2495d863c8c2704940d345f9a416125a11ac5670aca08d22f3c7a72519179613195048b13175c67845638bda06722a0c3c32a2d12ce36782a307da0b621b1c8bb10920d8c325449b99b6504c66b42438292090a247c1490111122ea23908528190ea6381870086e70fc4ae880610751051e1a483ad028e0dca215c3fb03890f4e3ae8c9087a30fdc11b91fc8487090c04443938a4a187a073c0e707bd0e3e2e98cca8713334465e8ce0870f0fa4219434f869e29721c2c1e70bf10d3e9848a5286771eac1fa84328653396472d87971c850c8e9f184ad1c9d0c763698548863718a49a942fb87ee0d3c0a09276856f0adc8be835e857f1d6cac442858db61c6213fc6d50ca909e636c95ae84a70fbc129426d820a427a134c12123350966367965905a61b649ac42579f06061a129d26319d63acca64424f83da17fa10ac6cf05461b1a0d7c7510e920e7a0d2c50103c222da0c4c3f524b5061609295c682cf041417d41598366432a09ac3f5086904be224958680630be4397833e805f041c8fb402987e20ea200cc7090e2214743634011867639ac00882e1050e39a2008c0192aee04d40188117005e39cc730812f1ce2004472e8de102b2399401487c90fea42ec25d9055251215ac32b8fbd11b900be0088e5d2aee1424283802e805339840ac8e6500223974abb8de1026a00c408b8019025e39c407a807d005212ec0028e6f0bf638ac32b856b2622417c46e4159ad4255dc6f081351cd200c407a91250f9243ec0ac80811ccd05660ac8019025e39c4336901e826b056400c80d10022397401880f501ba55dc6f081af022a440c73a8e7b0a0204d473c8e651cd65aacb60415980320de40ac8e6501a2004472e803101ea55dc4128de082b30de40978e7101a2004472e803101ea55dc6f0962d1cc604d473a91250f921fd40b2856b22a504d60978e712aee378428085031cf239ec33c8184825f004472e957709fe14342858e75005f39ec0178e7881130d2caf54019825e0062040c20725ad006600c80811cca022401880f52aee37840358676810300640088e5d0112229c040412f80224ff2040c0811cd2004472e803101ea037cabb8de100d622dc87290c1123e1f2441080070ad6449c129849d08f2195c24c8e7081030064040808981360264b3d4081802239740188e6103a2045473a80f52aee378403588b704fd00a6abb8de1008a00c407a957700fa378200cc0111cda00c407a95771bc2579c0c48e64802304d404490bb0062006408a8e75010203d406f80dd2aee3784691802906f21ddc0978e65065a428c733835100220bbc73d907d0eaa1cac2c08e70802304bc7328089217600a41bc90a31cce00c400c80810eee04d473080f52aee378403591ff04a2398c0088279116e3f2c0e79678826b00c400c81151cea020427f85012d4e39c2097d6850053006433881af005205dc04488a90062006473081151cea02042b580f501ba55dc6f0812f1ce2161473b81911cf2075494e83c704f2106c0428e631cda101420191fe825f022443b80310032398408a8e75010215ac07a95771bc200a425384ff24ce56fc2418e7b1ce6195cb208e6705ce1f940ea8f23057d02263e480310032045473a80f52aee06946f040199cee39a40448e6505c255dc6f0803101ea04bc2588e75003204d40b3412faaee3784734824f101e006604080191ce2161473c8e771cd200c407a8e6103aa18340ff8e6b083a107c736838b0f01006673480891cca0b84040856b025e1f2443b90bb02b2085419482530032120210ad577022e00c20acd5772b6504beabb8de1006203d473b84a9224d022601481af01125a140bb4089810200c406e8d2302e2022473885810b1208543368266811300c407a95771bc202243e491252d4102260408e690ad600c407a95771bc221dc73595b504d239dc7319125050a195c241850d0645020601481af02fe5a6409780811ce200c4abb80890652045a044c12f1cd20b84abb8de1010239c401481af02fe05e4044803101ea572c18d412f805206bc0bf812f0ce639b2097c031005206bc0bf837901ea55dc6f0812f1cca0bb48ff96ca825f00a40d7968502fd020601481af02fe05e40448379006203d406f95771bc2) (q (ReplayFast.packedGroup 6 0x3ef636d8ee99dd21c627d7cfaf1d7a042475a4faf81f603f47e04f8b8f121e4421c4f898a32592482a4f83a6062fb274bc097013a3a5a7b9c5b30a3655627b8c0a1205e3d9c30941f18a0607c27b7c3ed07bd2eee3b08bba9edb13f42758531222602b2758c09b012e02747584f6b9de655e27b4c0710a1a438a782cf07083e3c127b3c7551e7f159c2b2803a9e6f173c6284f258a061c5c29b4f23917623349b684ed26c53c6e3af92e49e2f085428e92549e230c1c86a4ef18a861cda777ccf72ac239fa775c6cf0c820a8436141d983b2075c0e881dd1e49076677581cf03b23bc2775ceef1dd50f9e1f682a32259039e07383e69e071474ad04e5383ba0df472981689dff028c7f94efd8132439a77dc0f720293be606d80ef0a993ba627386a89d97408c814940c9d5b425c92694be916b22d48274eab8b9e3152750c5cf18893a6e28190489d234b0c947438daa520e32741c0e509b616fc2e091d90e9e1b2273fc04101fe01f273dc09b05be439273cc1150a9939de5208a44890b3fd47bd8fed1fca12147ce48d58f16189245cc8d5117139d66e190cd2b7d39ce1d592ac9ce308ec13f4e6f8c524242736c2a10c8255b2735c08b051939a63fd867c87970f2c2114e678b922dea2cac4950b292ae62e58ab89ccb147426f4e638846443c8824c9199222b42730c037004a054a72fc05502a52a7e54f85c90b9e2f6a45ad54f11693936726880e9cbb164caac85909cb712ec7094e59845608e401d4e4f820a0c5cb1581fe9c9b1fe45304e47a0ea48a2648c5c919212ad655a8ac28607157c2c742e985da0ba47c64267a03e099c18195ae9c8b17a43104e2b825a548a5ddc7630eba2eea671c5d719c52c7e0e78b1e90c31d944304e11839e5712380c0450e0105a617681688027041c0094e0f8a22453a706c10724dd38261f996569bd7074477e4de5813659126f1c50322bd009e01a80269bc30fd49d345598c8a15626e1c50527d5359e27393ce8bf31d0c2fc48af822a22ba521c4ff148500c608a80309a970f0c6a54333866645e2691c03f25c133f628e930a99f715b4ae14cf7835656ea00fc033003d331e3bd8cc699971b4c66546ff8d961bfa67ac0971d2107c608281f080af01cc02b4cf1823646da670c3ef2a8d336e1aa954299a31d84a3440278042552200fc01f004d331e3ae8cc699970fccaae479f8f3e2972632c6c10d8e14847f343858b6e0e125bac06121112c7e07c8d6694c3075cb1248278562589a242c827090a3afa413c205143e42ec3e48049085238dc40f82891f8512161028a1f10422104177821d049a209c7e1828d02121c5c242916c9103017c225846c904f19649d690bb0f92209c004842914c1209e32c93ad104e220446c8a61851238da514c1e52595288e17f86bd24a10c8e19193e3095212942508e4686470c8c51184af09563932511d00309623912191c323200926fe9f08fe28bf31d243a885f8937b112485f491d8eb24d0248dc3fb08e524663d1878691ff1eac1fa92a1067523c6971877e8e1f148c38748ef8dc61f1246bc49f11ad237637187651031236e3ac93dc91af18a432d43238646403a46ac8d519ee1bac67d48d58dba1b8c67a48b999f233fc36d8cfc9167025c03580f727f522be28b96c4903f207c3eb963d22e5218631686eb0cb9214e7c484db01e617d40ce48438d8e1b04412c2ff0e21206e3d5926c90334d0c38c47fd8dc60c6a3cfca3f0b36293a3b9d4ff14a51c9604d90fe8e471b8c9ba95d90cb9086e154821a8c33172c57c460987de068c6674605851a0c0413345e58f4a0fc41e0836f0e9a1e1a2a7d39311710f2e430837e852f1b8ca5042658b962c1a0b1c6cd02c509566f486050c124e02112c04b08c2580c0554077844222ec4248b750c9501a631387391d961b0a00ec30503da31940508069044a1e2400e83cb03da01dc632401d844a1e3c034881b003a0fd40e5830518ca148c13282551c0a0f6c8eb4265834629aa12ac7410f121e3c3ad8745060a148c2f483db23ae4e2426f941519ca164408a818308710896034881b03da319400e83f50396049405083fd0a461b642e881a307b2180478d87ab04ca1ef43b982550eaa59243128525022a14fc2a18439277e0854366822528ee153c3cf4225a8ee328c1128c1908be3142112d377026e2c7c65b83c10c322dca034c1ed18ca01a403bc1a3220101a600e87ab00d2214c8e24069803a01dc1fe86d90d2201a203bc3f50ba21d5c788868f04c900760f68c650a46480c1f781a3033e072c3008225003a01dc9de815080ef07b463281a30a46180411292030eee01d41a88077076e0e8a034c069137a1f144df42658a4647142f39550844b0c140f68c6503463c6c29183ef014208948e295510f4e491c672928c844b206c901852303da31940d186010eee0fbc0e5819f06a20284412878f04aa1d542be822484ab18ec91180550e461c9408b4225860a07b463280a12406068c0cf83db07de072c29186011e36206c41283510f1e54d42f295e50f1603d430187770ad606a42bf862522ca045429f854329fa4efc35286cf04ca00ec01e80610cd2195c1bc83a30d1e089414b825510863a0473f88d484ab3a846f18ea50df63a8a112c255044a206212ace9b10863a0a112c2550ffa247479b82251e7d1ff63fe8a2e9033) (ReplayFast.packedGroup 6 0x1866554861916a12a0e546948d15052f2e47a902711ee2334395950925212e661a583e920da0ef411e90732ac62d3e092814c9037536c4c381f32222206c1de8201066e43d40d191f495531eac3ae81fb0c4a0ff42928135060e26124c3cb4f18022d3c60e8b9b11ea409c47e87c311ee233445d82ad182607cc20e898715522f2c5cacc050b9e2ab2554c8fd0f861b3c55487ab20c62e645ca4bcb8eba1b74a6f92f1265a1cac94885a70e361c6428082070816042427389ab134d2e661f495ab0db21c6c3e2830707fa10d25cac2a307d21d1c3a183df1e2e49542088710969f07cc60e94db06562bfe09a898987fa07ea4c3cb99130e26245ca871b0f8a4ddc38c82e3021248ca578c3c711fd2abe36b87bc953b0f1c76f49bb86960ef494a49b98db2559a0f9cb9115e22a7460e8763220a23d4480902710a221a457f8b4f137626e45e98b55155e100ca0692211d9a55349af84210a1e077c0f9952e969f2f24882890110d223d4428902711ee21243b18403281a488407492911cc6108436c850f169e075463b9083299e06d44a38ad695ff30bc57f8bcc953b2bc454e8b9115e230746009105120221a4a51831115f6443c51f4aff880644143e289010db21b8c36e8869185630b4a5195ab06222bfa5a7d1630e0e2b7a578d0ff182630745c88b4f03460fbc3b1910511ee23345e58bd3168a52345788bcf07fa437c1f184cb051e0a8c9218bd0979f441447a90270f8a4dd494886d9179e56ac5e84bcb91ea409c47b88cd1092068c00f83ef24421744931900120261d4c14784cb28b24a3c921914d0d0e04dc039908316e12d3e0d48bcb220a23d442890270ec6100ca0692210a1e42546108b4f136a03a463b87c12a9a533c731831503a24fba84acc19212a441447a9027080655fc42888f710921d8c39d87c1210655347318223062a42b28b1cb532b562dc287fcc13003e0fbc1a590f5034643fa5e5d1631795090e1a5824324d2067c88150ffa0922e5ca4d928f21fe07b48658558972f068c1f7834b209242f40f6928e972b1b6437186dd172a56ac5cb43038bd20c0a8c5c4dd0d81460614786d307f650da8bec6210bd251ea09ac7ab026943fe1fc879f028a071247fd33511fe245a0fdc1fb1bd12e6e3bf91050ec62e6a383c31129451c16382870701e5301e87f92349803301c5574aa99552173c2e68c0095532aa42e58aa4a2f30c7c19680f2980f173c603516f9812173c5584a9d953a173c5e3432183360c828b3c0432b3945962e38c22a2c7171c5e34b5196a2594457e516196a2172c5a5425f84be4eca8afc31111e139a63a787531cd145360f281c48fdf1fbc1ba500f866e4532039c073201d3bfe0398efe9ee301cc7b84f6780e63d9a79fc0731e7d3dae0398f6a96eb01cc5ba4e5980e63962741c0731d050e36039838c9d2301cc7484c6580e63192429c07310a528a60398a2891ff01cc47f515b80e6458211ac073046919d603986748c7701cc31d47c780e61f1a3f2c0730fc918f6039863c875301cc1d450d180e643428abc073257d453e03995cc819701cc0654d4780e6351a152c07305490cd60398334a17301cc85c514d80e6458a190c0730641452e039927e9f9301cc7e44ce180e6338275cc0731d7109260398248a29301cc8ee514780e654ca2d4c0730b513f160398fc4a28b01cc961514380e64d823f0c0730fc1450603992caa27701cc943512d80e64672891c07323b1447603991da846301cc118503980e640e2079c07301e540b6039902c807701cc01d48c5919a2312889c3ef1bf6179c2ac5111954e173c5ff510f86960f0c94a5103a182495287fd0550cf943f63ad83f9251915a6b088622806b00d42b450f78ba249d287acbff21cf171c6074ff387da3fca871c2a3290e085205ec0bd26ba01740b150df87de56a467550dd8ea633aa86bc3c320b1432e03983eb0346432c9318149201d435647094f4a19b01cc79f95d50075432e1f593c2a193404ca2286b720012aae54682211555430e3aa90c180e6460285fc13f216142f61219088a16301cca5e50af80e608b47e2863f1ecd428e05883e684f30a3c13c50918d9e1e52844c0732002498c14f8f3ea10b01cc0a4953ca0fb048c0bc4fa589463e9283dc27d20b141c63d586249df70bbc77d506f887a568a835c7ab08653b7e3d584389bff091416d42018f560fd421c41fb8ba2245a061c201018607ea4fbcdff06fa390a48ec7a7123927ce36d94f493df0fbc76f49e3a1761f24ad649af824224ba4c6c4ff08f924d640084df125f16940cb46498502022203ac5e926d101ce039807526461a4449a407380e627cc350932280f313a49424073a6461a6c4f180730c9a23dc45d86290c8a19244f7869f135d01ce38a86450ef6195c351864d11ee22ec314864908ba23f43e1807900e61324292949f13ed01d649783b700e925e63af86db11e101d649783c300ea24bc1e689f280eb26344bc87630efe23dc4248075210604dc1c04fd787f61b54a08492f9fae24ba829c0ff02024472827c1d503f13f5e03a8073031d3c3e7eb8f0ea0930d2ca2c502f8f4e0afa814c62908f2192494d80ea9387087482c49af938626ba15fc6d3057d403e3a98f3f200b0aa41f2500380c653ea7f9c2a324d20f8c3a8835103da437492a4fe787ba1d52640c26b1901))) (q (ReplayFast.packedGroup 6 0x1b6c9b184e90e311bb631686ed08f6196a8cec62d0dde569a8a5c23b217d44ae16982db203e57ba85fc62d1e361b6c4bc828f0cba0c1c168824d2bdd235e36d88d7050939a607b8e689f9b0d2c85f4eab9f9a3aaa871c631233918663bd86188487353c1215089a6964222865d34b219542f69a590bc9de31e9c77850b187e64d3a792c1091e49209e07b88269733041c5cc4b8d820e2e32453c0ff114d41261f79048a11b0fb487145f18be2187a704c7a51c11009e01b80269d2f026474b4e2b872a38aa81ac3db2959405627e92389f9355f48a5467980e219e27a5c349275d3a6e1728e9a9a8f027c6a34ecb9a9e3f22734c04b23e1399e0ed95e299e3010467848538abe214a37dc0450df51c0e0ea87029aa70414b19402f83aa00ba674c1052a6d312e3678ce897ef04048954bb985de40525ccc4ff23a52e360ea964696c70274ae442a59aa60a92124c24918c12cce3bd83cf08d22bb47ef4ad99f622d6a4ddc25f029e1dec1e78edd145a06d47a547e59cce2a523e3c7a715b1123e1f68b62877f1d2c734425f8d160efc12f8d4b091e4a1ca14448f877e0f4412f8d4b155d097e1df8237011226ec1a58d4f07a21a143ad868b0d221f1c24781410fca097c3bd879f1a9e0ab45cb8bbb28f651d43c1947711ee23d4466902716662f2c5d78c7d2a3a322a3e3c3bf0d160f444dd8aae84bf2aa412f87c696c73a149dd4b33a51a27b493b8bb096032eec52d8a5f146e296491a8a3c95db117c52443bf8d0a0efa557d2bb1e6d0efe34583be95072b1c625949b16c511be52c8a550c5611ba31ecad1293651da1dfca830c7a436c1df8f36950718f41df8a8317720f0c6518cb1138718ac4e1903495074b0c31e48479a9e2c0231eca5b077f0efc42383ab20b2353c1f583ab211a08b41a4877504c60d540a390db0eb618f431d8f71199d28e651c8c1c908f211c1df4a65aa6a353c858484786921dd41d58263073e0e8c0f48d4f07d641640bc817386921dd41d5826307461d6c0b995351f890efe348877b0c322fdc5dd884714ca2abc1f883bf15da1df45998a8327e52cce5498bcb15752bb61f892c715064cfa557c34b2a0e4aea532cbbb0786416410e8a390efa23dc45d8cb5265a329a51cc59b1905211e5fb86910ef618643ad884714ca297c5578bbb0efa2ccc51c88fd0f861b745e58b8d29ea2bb2532cbbb0b3629a45318a6517964412423cbf70d2229041d78b9914be2ccc4234bf7a586353c58092409667422c3ae8b331796422c480886911fa1f0c5f48b1d1d964082599d08b120221a49608b330e0e2fda920ca2f14b2297c51e8a3706221d7492052bfa57e2ba2968c3af28514b2e11e806306ed4b1e3bd93d6a587353c91250b187d642c21a7c625069d4b069568be4a57f2e2ca528bb49d97528c38b8ecaa5772a649f99439289a2b42635c7ab122e18942f885ef0a7e40b48a483250269319e6358c6684af0fd41e38256a567329c956c6dd1d954a86a748c96a53b0fbc0e5529b83464a3a94bc6eb1d954a36510924f142d09b64f6826d197149fe0c7927f2a4542fe1e183eb217e558a867d0cf0ea92ad655a85cf0b92311a943c3f306562a725dcc7610ec62ee293fc1910246063a12fc29f04bd49de1368cb0a4eb0b849e94eef8b623bba937ceb3251d49b60b78eb30b19499e1a592fe83131b443ac8188a4b753cc5b54bb7976e2ea256acc61047a08b456a4eab87de4514a2c4c6187f248241bb8149228d0dd6842837495ab0fe4842914706e12b467558ad08fdf0d2c1f5905924a20f7a1a6c34d0fdd2a665ce85cf15312af66308abd0b8e2b52630c5cf0b923182926ca6b0c45150611f854097432e842e38bbca4931d743cd4f379e6e2b32923c3bd11fd490620194a3278e4a4291ac403252148ce2cd8ea19d422b02423cba90b9a2a62136c4031d9609b4423522d8b3631e2136c6f3204624044348ecb0a1e4b7ca5181d504d948961e1875b06964164ab1822d047a04fc31d8aa8a447048cb4b521b8b8e2c52903c3fb11b548068b681caa3fb1eac81b51f99e7e16ea8fbc23f23f908061958200a3eb0d441f792fe97a74864a158bd2a3cb599c64a51dd848208bc01d51a78ba2583a6ffc6d51bfd109e21391a6a3b70fe493951d98b9e2a328dbd0851ce515ee3ac86330af546a60b684190739468e3bb957a95732ae464a519d8c6a22d25b1c5c7190d2a5e54b85cf16c52b1ea298ac6a1034204564519b865e37ca8cac3af0c7e3daa55cc5cd1571463e1f4840f2491458e343914da18a4ca287fc1790745437e52a8221145d42563a785ba8c5f18bc649506d882e1064079417986920e2c0bc812306e13b36224949c985f050c0c34a51a96e2942616c6010c4506c60d88a2c985707b40794c219932172c6284c01a05a18925e9c5e926c90e1e20783868c7b1dd413183b706aa1d6c0a3863c86ab0d54aba4bd1aa2a324a5e7d565074d2f36a6c85ba96bf0ff44f74b55881e0ec4a1243ad99b6555a0a3c23d028d08c61fb83492b2a0eb4118836e96a30fb4acb4b01877a558c1a5906d045a08f44dd875b0cea2aa43e387e50c7204fc5cc4aa98cea2d7a541c7ab2b9d261e1479636903715843e34619930e304c60e881b0c322c04a468b548c33206c60e8987182607cc30c8a830b9e2beca468b4a8c331864a468aa922c1) (q (ReplayFast.packedGroup 6 0x23d44288343070623343158d49249e155c9a8821f24ba173c1a385c9036a16ac2aa93810f6a0ffc416888b05225484a959242909721d45b6887510960fdc46b92711665235e3b1877f11ee22ec56c48758ec61dfc47b8849210604dc0d48557278a51d2425c7b9151e1ee454990690aad1ee65e881a924b6155e3b190331a9201443bf88f7119a493c31588f510a221241a19083043e49741c187b90aaa155c8cc455b81ae038c19f43f7a87206c41fb8541081606c442593030ab64f14a3d455b8ec6156c3be484b8ec620c43bf855b826e23dc4249083168d0fde0d8840b0ec6156c4189303290a0fdc5f24831a63e4ac40e281c30f1a188431281eb237600840bf455b8ec604dc0a28e21168d102e8058be2836329640d88a3684db44145d5875d25e223f43e18b9d0d3e13cca708bb0836306c42058763147a1dfc47a9027075e09b446b83ef123909b6136840b147a1d8c3bf890110d223dc46688bb145e295400d92f1265a28cc2ad8a488d071a0ca3c455b8b8e13b492182af08420ff4824942688df5184a3d440b881606c200dc7630efe23dc424908318ee013447a885106860e0c466862b249e4bc410f883111da0d1c2e785c908821edc00d855d10ea166c230440b8ec628f43bf88f5204e102c34a88d68817156c3b1877f11ee22ec42589bb081611bc30c49bb947a1d8c3bf88f5204e1a7c46bca5f246a296a425ca330ec61dfc47b8849210606a41a1944711ea21441c1883114aa1d642ad90270f8e2c04a308a50906301343bf88f7119a18ac92792f1043e23b408f8441232e4b322adca490b96294a1e7c40123410d8601381a30c2109b61368baf04da2a64136836111ae0d841e7825f04da156c47b88cd106208dc36a83f920b20a1c169828f176252fc5d648318ab6530c5d88bab17962ed21b0c361079e20c4205826d0d2a212a205c75b1bf50f3e13683cf0816235e95f8bb09097156446b440b8d2a09b47e183cf8ef60f3c13683ed0f0623f4464840b109608ec36a86850d3644ac1838bb1298642fca4b8bc4909720c41b0826d08161dec1e7884b11af51845d0484b8f0623dc45d8bb1109626ec30c484b976a1b743488a82906309b45db440b8f0623dc45d83ed0ef61a54205821d265a2eaa31ec6dd292e4e3ca54953b0e3109b61368a5888171a2c418426d84da097c31e8fbd0c7a50e2136c26d0816235c42589f291af1dec31e826d04761a141f68831155d18f61b0884b11ae3fd412f9023255a0d2c31e4ff591ae212c1368ff513e71a143b1877d11fa1f0c81192ad164627cc657502399724a5c6554ff58ef60f3c46b876310961df4480886911fa2324136823b0daa1a141f6869b22560c1c3b194a3195e42fc65c48d78ec61df447a902711ee2334205825f07f22fbc9338be68817212c13688d70d0a1d8c3be88f5204e23f43e188f710922fbc5798beb133a2d1c5f39497271e52a4205831306860d7c75682850a02581a541c7091fe9235e3bd83cf0ec6212c3be88fd119209b411d86850d362fac85f8be690971a541364831879e1a7c425426d86c220c4136834b150509b6418826d11ae156412f8fbd95a24a5c84048d797ca1564a1c43f797923ec45eb426d9062097c817826d1f7a0fdc64f9297194d0fde81188fd0f86232447b88bb07ee1d8c6a48fb1189a235c628832f0da656643758c549f7b305494b8c1c84db20c412f902f04da1a7c9598ca284db408c47e87c311ee2334156825f0ec618ac9278d490d3e09b49568c551f7a32ba817c76317ca2f9c315877d11ee23f445d88cd0f864db45eb8fb117921a7c7de8bea90630d8452a87630efa23d442888f7119a212445d856b26da4cb451987b9a89216ae028924f0c561d8c1a19083043e49741c18441023e1ee43db88310aba16ac2d3924305d60a42599cb73255a2dda425c32f0da644aa1b0c36114b115de62785c7278a322a1b0c3610aee2ccc342869517222e945d6884b17613f0e59e8bab1dbb59445744b338aee0d845994ec9a03e0a32599c78311ee22ec5c88bab13773ec45ce4361947a408c47e87c311ee233445d89bb04be0d840d886951f8626ec12f8ec9051e2ccc817942896671b4c81188f7119a476c8f2862d0d561bac64e49bb947a408c47e87c311921d8c3bd8577079e3b7452d8b3313761a8c52b914b20a52cce2bb8a3d1dba296c81188fd0f861d8c5998fc30d0a295c829c62d13e61b6c57d946916253f0e2ac8a54966715dc3bd83cf1dba296c81188fd11921d8c5998685047642fc52b4b339dba15dc30c8b3314a93b763bd8577147a0f3c81188f510a223f446488f7119a1d8c38a868b0d2a2954819862b1a92493c0289239029e3b7452b8a33233a0d0c10f965124ba437c1c18441023e0cbc3dc8fc3108a0c6486390531d7e4e9471b523994aa15643bd83cf08d23f7c6d98dfb29b647c65768a5495b32b645a645778aee2e943b085770d3e2ec48f8869b175547c63c188f7119a35245ce84ed0b4e293e36e8bb48aef293c51e902311fa1f0c47b88cd117615dc12f869f06c3295c52d862d13e63c6c4bc8a2f051e0c1c1b08a490daa3ef49b68a548aef1a4451e902311fa232447b88cd10921d8c34f8a5714b628cc316919d0db64d8c4bc8343288e420c92e865d0cb60c54102804d0aae15dc33c84012655476e3ad91daa3a7) (ReplayFast.packedGroup 6 0x211c1ed90c1003100a61de8ac111fe27fc12295d7048a05ec1de834906e657443ad80290eee471c06b80e50a9a00cca6d83230eee09ac8c883a2805309141b9834902f62b041de8029028257441138a70848b2b041de88ff15820ef40bd83f106de0afc1b8824505f637f488b90392a2e482463084490e9a491215fc7a9057d0dc66a7836f1582352c1b78ac1077a05ec1f88ad5046e4a541958039006e15843a68a6686df40ac1b787a90ad22b021b7cac107e20ef41a58371029205041b78d4f02f61d6c538876f252644b42b087550c7e1b5a538c75b0d46206c56a4a6796020a34922866d0d45293622f8c48882b475420a48c39e1a3f541be8f9a8bcb50ac74992888b2f14542a44569a1fa0eba294c57d0c3d10c631986cd18c9105631c8fb3103600ea1e0d39b10850ace0c593a482f70ef40bd828320b109260f6856882f705ec2f2822784fa0f020bdcac1149a0ef447f859707e2089c96589ff0a8a11a4329907508d657440bd844929b606a420e8a850a5239547908043127e3d82113c41507e247dc20a8ac1077a353c1248635044e1e2c11f8654844f105456083bd1bfa353c12480250072299c83893d70c8a0fc4538823f0d0a058c93e843111860b341388e371fda3dec7db8ebf1f3a0acc1134a71877a299c8388a8294cf2b0492389ff0a8910565608415149b0514a71441593fe293453386a3077a10543d58a8314db186460d4a678f561512526c3f1077a2ccc13e843894973104604852d184d149eab2839c8297052c29345298a5229c42958a4a94832a3c70b441584c61052461c2ab01ba03b40788eca8f73299c53685d91501165e2cb8e768de7230c37945298a5214bc52645979482165a06cc0d90f71291630c8a4495832b04599c3bd20b12c063d2868f08612b061de83f104fa3b7ca144aafa03632da293cfe50a4e38da547cf97094e3e6a00cc0190d852a265439043003218fc82b4a878d861b1405290c087830fc41e087a508712a1670a8f87094e3e12541d3d725f929ce07c90b494a33d9475782b31f1928de51b8e1e93db4cfc65949c3938627b2527c037004a053251bcfa709463eaa20ac3f106921dd41cf841506921dd487f49f38cd6482c82b87fa93db387470c849f1c35270e4e184ad094e3e8a4e1cfa51f51230e77388c28c0b03fc0ff44318c0a10c24dfc5150c4126ee36e8818906326fc41893f91c69165e539859714cd235e7f88fe90d4e3ed20a5c14b1c6a1294718414b8952052a1c7c205103e30c21c4c38f07111ee63dc8fde918730dc62148758a5231c21c4ccc119de17641c4438f997a0e3c1c44831a7be127c717482d86de0dc4030904a8f7338dc2518fe48de730d461f46f18eee05c418146df91861dfa317d46f150d172631686eb286615b432d45ab8d2257ea2bbc1a307de33ac3438f3e84db09b42e78a8884db2a142e48b08836351048d39432803706c400d8bae8363006c0d8857704d910ae2f492190abe10aa2ccc21d057909b600d8a9904da1a5400d81b104da2e2c2cc8ba517622ba43b08311149e23c22ccc7591bf62eec5da877f11fa23d43e1902717620fde36e83f7295109b6136801b175509b600d81b104da15de54c946128f909b600d8b9d174a1d84978845f172209b45da4555843a1cea0d8cbb70037155400d81b127e605142bb455580362dc41a18763212604dc2bb93f28523028c04f82d88037166455785990aaa0a4400d81a90ec61dfc480886911ea409c301946128ee100ca06922129f2528c73186f30de207544f889ed0c5d16662aa801b0b320a4216bc6d30146027c16b45998f4e1d8c3bf88f5204e18842e885e9244251da16bcddb05ad155600d829128f64864a1585e90abe501c26587630b321dfc47b88cd17d64d8c2aa8bfa8b331e9c8be455591ea409c47e87c30dba0fdca48442ba856501a1fbc5d107261c6200dd429075e50a40d88d4b0856006c3bd83f68037155492d801b1925155692d801b2a2910aea1483af285206c46a5925b07da1ee434a8c77043a1b542cc43f78daa1d649ca86950f590a4621581b105220fdc2aa8695155d1556215829103620fdc1e1876313862b1a1fbc14507f2072c1fb81c488570a4488781b087ff08fc86b43f7a2da49821e7cb4d0b362d9a148c2910b5615541fb4291879e2abc14885ab079e1a4c9199110879f0ffc0d4876307ee1dfc47b8849210604dc2d5829103621b7c301883108561b841e793448dc331fc2cd8c18885741fc21546df8ef61a6c9eb462f820a46822d5c5ab07fe2aba2d5c3f7052216ac34a8b328b5716ac0d4860305221d8c1fb877f11ee212484181370d2a18bc4168875079f1d8c3bf88f510a20d0c1c1890110d223f43e188f7106a49e44b694f50622408408386e10dbe0f3c3e048758ec61dfc47b8849210604dc425cb07278a486a416cc510b8e4f14646462f8ec61dfc47b8849210604dc215868520464ab40d194768b5750a41d7925b07f60a4436a83ff18ee08742ccc685184247942cc94351d5916668f289791841155e5608ac908f22a9a1ffc69505230fdc0d8829107fe15563b1877f11ea409c5b3859b169a15549388b7329f22dda2aacb670b322daa1ffc7630efe23dc424801b210618bc09b834710622b1a1a3d22d18250a461fb884b28d62b1c3b1877f11ee21248418c77009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cda0f9c2450a52198c0f982450cc61b5e03383c511a5198e1a583eb034649bc86541f383e6123c122947729861dfc480886911ea409c9bd947d28f6528c074831124362c32247c34b048a08dc1518df3063e123a324c21b0552096c1b3454d997e4a3c0f483e08a5307cc03383c5048a2b44a1d84d9a9861dfc47a902721023cdca1c80e915310dbe00d8ca486db2e5c469436787be106c194c3df03ca0f920f9c69100ce0f140f986a285db4a248c486c083e7019c14581f285ab148c30041f388d2019c0f9884d048a006c1e283c314b907ce16a8067048a07cc1e2854d05da149400d86d714ee32ea176c3670eb6006c176832318350bb6335920b05da0bee249851f0c3d0bb6294905a83e707cc16ac64900cd07ce4fb81f300ce0d9c1b68245078a0f0c143827502820524536863907f21d6c6a782d50436421455489f30f3e0bb44ff8a4b0172198c17d42ed946e1aec16a85250c722914330845b09b2292cb0885490c0203d4a3b836f05da0ca47ff8cd3103647fa522c78311fa1f0c31c874b0cfa1b6438c8a5a93ef07cc033836706da0f141e182750282052431c875b1a9e086c55489f306462912490c0f10be24042426c34b1a9e18e411b8df324aa0a8c1968e850e091b5e5908cb72a162fb21b5ca9b0b9e2e8a0f9c067050202240338275050e15341e183c5048a0dac1b3875b03e650ea331cfa71d8a3c641be8aee83e70b5436b8a4f003607cc3319611251e184c49089f70b1a292c3cf884c94971e042f8854893ef19ac18191b0924307cc28a85e90a921e7cb4f8781109b28dc1b7884d1f8e39247ad89211e31213654c881b93ee0df42518f1c8cc718e419186670cd61d547c488d50d81153603383c50d46019c145806704ea0a0412283c507861d6c2a293b708d2153419186630cce19ac40d801b1b960d2c044821b24164214a14481b955e27fc80346d7949e520a243c0590125019e1f5806682f719040bd4377aad20cfa1b7c48706de0dda2e9c69908d1121e7fb8e3d09523fe21f8d52d27550dce2cb862086df12bc2508e3e85f71e7c7fc42bf89964a120bdd0c105f6028c54340679496019c3ad87a72911019e1b9834b252a4164033824502f61a8400d822d04931824469406786961d6c1b98d4f15aa292c0bd86a107e2019c3bc844f2716482c1229059047a4a5412483e107be066c153902d06dd09263c085d3218a0afa033d059047e0dcc525817b0d4209141f8834b2ac648ac16a8d4f15aa526c243858d0ce63acc94781bb14f23acc2e882830d42087412482a707be0ff436b8de900cd092681680f304fa045a0bdc3f106964164525823f252a05ec42686a282f70d2cab1837324560b541228a4b1a9e2b5430186bb157e2b0456e87a302f6206c3c085f1049215246164abf86e6558c0a09059047a353c8608ad507e20d2c525823f07fa0f7c5608add0f46504435b8abf255e28943114abf88d21e8c55f4adda0b208fc1f886a2958341641f88a4b047e43ac351417b82f642ac9264abfa68e116a1f8c373048a1a3c1a5922b07e22a3e00d8a5c87e31a3c1b98d4f15aa0fc435d88d294cf42ac312481b83520f840dd8a8e87e3206c1b9834b2456558c0a09059047a08b4342868f048a1d6c348827d04d61e7c0f983f10f0217c4234854914cd2a3e7168f431e0e587c75d4a798036234a40dc3730eb6353c1a590592ac62b5411e81411035292e1b98d4f06962b5494a83af190a1aee0d1856509ba170215fc63f057e1b04358c3db2c8517c6078941887e30b541f845d7aa4a33ba2e9d19f060a50621d1c3a327b63b622cacc9f194e1b8c6514589847e058a1ffc0dd01be1c4217dc70921821aec35880e305f50e8e65c939719690dce2eb942907fe1a841d1809106e50e8e6a78fcd006e0d2c1228a790746486426e858887ff50a42ca834b0eb6353c2eb8fcd2416114c228803707fe091433585d321d61e8c5128499149650c41d145d38d461de439885f124320e8a2cac5d70ba60ffc23490590eb60a0c398859494973acc30f45d38bae0ffc234942920b20a0c2e990eb22222a1419145d3a0b20a0c2eb83ff08d2292c6a78fcd006e00e41a582450eb61a8c91285d314ce2a16b0893aa9507137422d4a818622577253cc48724d929de5f68a7188062eca533c28313e60c8a1b9d27f06e527fe4ff8ca4949708f49834a35803622e467c8bf9281a2f0a4ffc45f18a5211e80d8a4a8baf09141a59059047a175c7599059047a558c0a6942f15691b5e53f8a792c6a29da2ebc34b2ac62d3c94745d383e645ba2cac3232221162600d943a8ad3006c55f4561a51e03bc75985948a9b07cc60d43f1aa263c3c51a43bd81da036c19f43a3834e4a3a16accbf05aa0f821bbce4309463ff2122c3f1077a091483d8ede86e70d2c1f092b1031d0dc61fe8ac71e6e42048788ad0848b0ef4122956286df0a0c26442fb8c7e2a1c82b871080cf019c65342459666353c1b4823d045a50a41228c851e7e094a15fc63f0d91091659982371a9e08b4a149085047a19d41d78c8509ba33aa113cc6f0b9e2b720a2c5d70b12338c2e98ccc8053051401483f1077a0a2476f417ba5ea024c02a8376828b0ef4a14802907e205ec0a28d4b240105ee6a78ad5004a00dc4ff802902f60fc49d2809301ba0cdc21c842f0f1641640e38237075e) (ReplayFast.packedGroup 6 0x5e619a8f668283036ca5a413fa04a50042c740898c72301a033c75b044e04fc6a7834b20b2558c56a92952a0e08b411e81410112019c13690eb23290226044822706964a5482c822d027e092409f8227011205e44694245848a071a155c69d29d509b63b8826b2aad09168b682cd051904fe11383eb20b204fc03394290776091212fd4f504d909163b88349105a37da11fc25f007506c636186c50c7e137a09fd43b011304fc1e88088827f04fc11f82448293010c214413f827e1a2c0a48089044e0ca409f81b107d61ddca4584170692416411682ab075e1e9c2d4862483630ca404483eb044e05243bb956320b20d2483981251a9e08f4116803b0eb64e342a6921928510526194808906920fac1139059045a0aacab19073024a08f410e813f0ef60dc486d83af02921e9c20b85a9069e06c21b8c227011204fc194834907d6416411682ab2ac641cc0928d4f047a00ec3ad854d28963cfc34f846928521cc483987a70c3a4abc2db85eb08b6456c3a4948b0506045c83641b1998e0dc4a3a8cc70efa23dc47a88cd204e0dc464f8ca713ce06c465043718efa23dc45d9033253e32a21b7c52707c10ca61b78329027d0dbe113813f0d961d6ca9c8179190909861d486c284bf3cfc5414245844e41620b9ca87014643048c5803a828f39ac079413f827e02241a482270eb605cc3ba826304be18e466d814714ca0eb20a3c25f04c61dd43ad863919b60d241cf83fd28ba07a43bd81472132353c82c8fc5215e1a4490593d714721b8433e875d0db21c145358393103107ce87895db1bdd05ce113824520b208740b98a5f14aa28f45178a5b1502295a0bccd4f0d762b520b9c08921b6089c82c821d03e505261a483eb20b208b415587ef04c20e9209fc0890692089c09f90db07f248240a4877504c651741cf81e902f2353c0b9414981120d24113813f241208b410e8e7302920504122875b1a9e46dc1b8855906de23f43e18ca317ca2c642ca94f486e3430435d8f6b198e1df447b947511764a7ca3c436fa116425c67941b19e7e06c209fc0890692089c09f836f04c651741f5882c86df04fc0448349044e0fac82c95631e960874092837107c10db6126834d8c52197209fc0890692089c3ad81471a9e0fac82c95631f9a08b409f834d0eea50b4131942504be18ec9058f7100e60ff433e86d9213632421a6c245044e02240a3956320b208b410e8d4f1f9a0fac1a4875b069a232c2a6828f0c7e3dac663877d11ee20d454f826d203a2af21b5c52310850d3604481471a9e089c82c9563027e08741a4875b069a1ddc37890af15722a4c55d875f20650d366638ac70efa23dc45d929f210108de37194f4844f0eac04441f3958e518c840408980ce0f14113848f048a006c6a7836d044e08dc04483eb03e61b4c19782db00b6123c1b58561016e4e74778422783e61a540f9834d0eb6089c1d7824500ce0f141b7911306960f0c34f879f29360914113801b0dad089e122875b069a0fac0f986cb24e6089a2c4c5110d8115a62c6879e869b0dac1228067078607cc1e2869505020ca42b087a701120d2c1f5875b149e0d3466789210a9a190c27092190e621de4867861c8ac3019c1e2824503e60ca42b4454d999e0aac309432987d61d6c2f39428855703b4155832886d71a2c0f942278cc632120f9c067078a09142c4801b03e60f0c53f41f383e61a6c12285890036019c1e28cbb0b12091400d8067078a089c6a7836d048a019c1e285890c92206c00d88b906d629c4122801b078a237a1b5c01b178628d459a84032791089e1138589048a006c03383c51975089e113869b03e5089e0f9823f01120d2c1f582450b12019c1e183c510360dac031801b169e0f841f283fd051e089c9ba890d119a52fc53e436b8b12091400d8067078a19241b581f3047e022403383c3149e0fac2c4824500360f1440d88b90e1219241a5854d050e27cc13f8dff0e9e1d2402d8b4f251e15840778eb30f3e286480b85c30f7127ce00d88b9044e237e3b29375103224443e194f5160614ac58742278036089a40dc68503e5192612280670b12006c1e28bec8b13019c1e2881b196e206c65c824500ce0f0c0f985890d3608fc1f586330696192440d88df0cc64dea46fc08900c60d2c1f588df13e61f1246fc08900c61b6488f90751d71206e0f98589047e022412283eb0c660d2c324848f0d361a1403383c50786206c65d824500ce0f141e181f30d0a162434d823f091e02241f586330696192440d89f7146228dca7a88df204e503451d4a37848a019c1e281f30d0a1624247823f01120fac319834b0c920f0c34d881b13ee28c45818b3515de03a448887c3269a2c3a518c0630db21b8c88f8eb90282089a4fbc24500ce0f141e181f30d0a162434d823f091e02241f586330696192440d8bec93e70ff45a783e09037018ca61877f11fa24043e1886913e62fbc40d8eb9223e1b64a7a909c90370d2c1f5812507c20ff440d49f3a9861dfc47a902711fa1f0c4f989f729ea5034572934d15cd27dea6189f30efe2404434806306960fac36c86e3223e3ae409283e107fa10841888b1a93e7018c1a583eb1a4a27cc3e283fd07c2049401d8a4f0d7651ea4f9c6e317cd07ce1228067078a0f0c0f98a8e86d7100c1b5484d9bf21c6a40dc421062228c2294d0810dc6)) (q (ReplayFast.packedGroup 6 0x227c81388fd110a23dc466845d28f251dc12f92ff0179072e1fd81a32bd2419c13f829f070e400c79f40238492058c34a818d198e1dfc47e87c3039601d40bb806706a20fbc011826c83971b8498183a329ea4d12011c3ef06a2009c4f781a30c12106420b91df0046537461d8213038a05441db8244831b05dc3bb869502c601d4124835107de007c0c686d50746072c13f874f0c6a094c8d18a5b14be0cd4059936b2941072e0e58074845b51dc13f86350c6e1a541248075003e05dc1168ce107fa099c9bd422d8daa0fbc059868705b20b6c1ed82870829072e3ac844f240a561c05981ca831b01d4124801f02ee0d443bb869502c61d6411682530eaa539c0c6825d028619d2136d4770f0623d481388f7119a51e497f92e8845b296451e8a5b14be5294517420b937e18920b1c6cd0eb201d41f78795005a18cc34a820b02c6019c34d9075045a330c1e094b31ee9082e0bb86cd02c618cc34a820b04da331c3bf88fd0f8601d434a8163049200b434d822d268a1b8451c9303046e51e2136c0750c661a540b186cd049205dc016869b076e08b4a3d83c128f2037c9bd947728060ddca86425f8b8e4dec87a901918e908b635d95872789082e3bb8171060609b205ecc0518da317c2a98c5680eb08b4663877f11fa23d4464902700ea02f475093f3210217245684075845a331c12486950efe23d481388fd0f86232447b88cd109201d41568067017a3a84a1c946b27e63cdc8408ad106e2474c9488ead10c21bb418a89c1080e082c4d340bd817a01d2116d42902ee01d417680bd8726058a03ac249017a0ca403a869b04bd01d619480750ef608b4349879e845b0ca403a80bd02ee4fcc8408ab50f0623dc47e88f515a22334464902706a21bac43094410f32426c12684cb0ba20ff411685bf0e962f3a194c0bd02ee50a4176cbd3156901d634d9429017a09240bb869504be1ddc0b880751569097e3bd8cc708ca4c0c4f6934514721b8436e915e817b50a434d82490ef602f434a848f04920e8405e869502ee105c1a8816329ba1b3431982ed1a4a1d643bd93711ed60f0402c80df0bde0cfc12f85690716113212fc78311fa1f0ca1c8f3715a214a412f40bd8742058c83a80671c8e1b3431982ed017a09240bb84190d2a0edc0c68329051241920c6c3b72a0a09dc0c643a182ee09241d0869502c618cc36687590ef6119c247c79f08c9119e1a8877726e21d541e080ef204a0f843c686250a2e16221d0c16300ce391c0bb83a105120edc0c843a182ee0d440b180671c8e1b3431982ed017a092434a83b707420ca62329303268a1b841888ed51d6a0ca47df4465998e1df447e87c328723cdc568852929ea18ba1b7c77706dd092634d8248884f41c4213891686e70dcc838444d872e0a32214c3f522c5109e08a859686e34fcc79b949715a109261b8832b0491105632a8271035d0e1e2e094c10b7909261b8824902ee4a94a5794dd0c6e19541d8878b070d0eb62ff956b0a461cda1b8c177054b0ec4207842e84cf500ca3c425382e2438a124c177031209243238c84849350a40c4c6cd0eb21ef20bbc17703122eda10dc28f1e3506260bb83710312006c1fa87ab0d2a2ec45da95cf175d06260bb8bb702ee119ca3e417782ee32140c483710436006c0bb86d51bc20fec0d182a52bd209fc801846b089a3f2210dc371005a0626033817704360dc4342801b03121d8c3bf88f711fa212446687c324b6511c61092a123ca25e478d8249055e0992124c9791e36474c1d6421b8d9a05dc3bd83710d2a086c11ec7ad0eb24e5210dc21b02ee321210dc3710d2a05dc3ac86cd07ea1e540b18d2503461aec80191451d5601cc129821b082a109c2168267265245b414641778eb205dc36a848f08ca05de1b881770d2a09243b1801b20e214949bd8985060e04d41fe81fb28ed05de3b183710eb21b348fe86950efe2404434863302c6092421483ef0d361a1483a83c101e2037c19f921102ee4c0c51c93450e0e1b820bbc6cd02c61a6c319868505da0f0411e85ef02ee16340e5818103060a32124c69506e2119c00d83f50f562bc452c824914b5123e831801a88cb00b41b8442988520dc41fd86d50eb2089c016801a88530dc4293801b0f561a543b1877d00ce10a49bd846507ea23dc4249083026e51dc0e295cf221111961fa8b71091e573c55b44298a4e0dc400d84650851086e319821b0d0a08f2293c6cd06e21d648fe869508ce4dec3b1877d11ea409ca3d947701d21a14a3c44678d9a0dc43ac8d2502c647f41f781a30d76400c03985631d2111961d783f50346590c34380b920e10a960138dd5034657a413f846708ca450c84482a5228a0a7c0f684111c49123e5bf95cf1701116eae78b5888531d648fe43eb87fa4cc21e8c6d50eb2418a1b8c69506e10f1602c84c308d50eae1f8862086e350a479b83ab06e22b449f986dd220a4ddc47e85d10f8650221e1c06728d50eb61578b0a84b705bcacd423d8d9a18cc80f826704b600620bbc6330d9a0f040778177047a1634291911e875750a436687590f7a0dc21d4c2e3083e393a1c9cc4b00be12ca1b8c6850d2a1364568434f995631fc23c8c18865306e42ab42cd840a207c50f426d8ce60f02124d5cf14bd08f61e0962101de546a116d08b11ea409c55a93f3179a4202113c7ab0f29) (q (ReplayFast.packedGroup 6 0x21d4620444d845639b221cc061049510a61a98676884f1d745f843eb854209221c1c45f17ad0dae2078fca86c7067c1f2425386d61b02034c06700d109260d08320845b067c09e81c4831b0cac0c641fb824618420c6c3f5078e10e2060c4ed248501a60c68c9d220a23d442888fd0f8623dc3ae84270656045c0c6825f0c8a10a406080690b3a18640fd8249149214b4a4f822c84930cac1fa83c7012210e4a71878b026e113410e8362845b1a4452b41fb94b62ec41e38091068610bc1f5959a80d3097c64c8c49220a23d481388f711760fd44ef81fb192e1b3c12982a3043a52ec94f864b00d232541fe95ab299a1c120fdd10511fa1f0c47b88cd0eba577a060c429220a23d481388f71176109c19582ad022e063412f841d03f60f1c21783fd1bd21f142e886d90706441c2ea84650182172c1168df3254108b610e82390c964224313925518bd07ee88288f5204e0ab408b841d04be0e0c23385cb018207ec1fe8de90f8a4dd42e885d50db2313cad5822d18b907ee88288f5204e07ec6238c4f04924fd2060d10511ea409c47e87c311ee23343ae95032066493c395821f0c7a030441541fb87ea07ea233c1171841119663f92ef19190e0e88288f510a2409c47b88bb0eba0ab412f83f5083a2ea41a183831932119c3678df104a60a8c232848f843a0ff4034864a88cf441447a902711fa1f0c4ee863d192d119688288f711760fd4367825305462d4410e94bb07c64a7c0cd8705192910a60c6925a884f063423343618346498c3438072845b0fd40d181a10c2107ee0d195a506b218420c6c11704be0634195813507fa4a1c1fa8411122e17446f481fb06c251da0fdd3350d9e531c15187470e8652ec00c418d83f6097c116818d06760a1c09a418da66a0ff42098411031a37a20fdc117084e097c09a83fd03f608b208bc25f2bda297c3d4825f08521b4c08b84651909119e92d965104cb099458b4429885211941d7825e88cb097caf68a5f04be0ce457f422d845a2dda214c25f2bda0ce452f84290d961ea408b8c84885304d44dc83f50d9649cc3a181350d863bc41ed8428878308741e0436785460d9a226c3c701220cac1f982d30d223b22218c86b226d0f564e589c90fd5097e033825e84db155411e425f847a096610e873b28d508f6218806728522b441368259047a097c3ae910511ee23d4466902728d650e49f996510e7618bc10f835107da4bfc84089c10d163cdc36e94df2a064a4439585a703c2141ca2a426d847a51acb28862f06a212cc625926924a637cc136802103ca069c78b85eb09b642521e0d253211e37ca1d0c3fd060e1f0212cc0670b9e51ac5689651220a18bc47b88fd117623343e1825927e618ac9b68fb1048a2a9c34f8f3684b3441447e87c307da1a948cd8df31e6e09641838296847b08f412f83d507860e8432b8f37153250e43b1877f11ea2404813885110d227141e043d58742019c12f85cf0cae3cdc54c943928d6252c3b1877f11ea2404813885110d20f065688c7706864f9caa694a30806488483b86e703be2b5c4b743a195a2097c26c4267820a42b211ec25f0036466c13383a100ce08f45b243a180ce0f54a3542678d160e8412f801b2336019c34f94c304ce4ce21d0c25f0036466c34580670d3e441447b88bb074252341e08afa87430e8454b425f84be50a2220caed147d10c60118ac6882b1b8c66843d5a91a18ba1e0d10511ee22eca4685cf1cde2a2a1d0c5cf1cde2a3212fc023158e097c1ea83a107810f561d887ab081e355a1e0c25f2ba251aa1d5c3c70f5602441d5425f8046097c94383c3158e0e86b28862e84bf008c12f83a1158e019ca35873b043e088c54c93f30ec60d0c315877f1c422ad497888f711fa23d42d288cd11da1f0c428924f023e11041c187b5111657c436e8ad08743008c56383c32ca20e84517425f84be3cda1d0c32b1be5097e345825e87273494218438b8eda46721bbc3d520690dc60839044866710fc80a4329a66a31aa190d34b21990c0e24e8f8285db037c741426d821a351a12fc25f0666407c19c8ccb22ee0a341e38a5f0f5209b436c872926ee1744311426d84be1b4c1f982270666407c19c8ccb22ee1a7c0118469055a1c547148ef10a7602dc012803d092a09b412f8333203e0ce46659177051a0f1c84086eb0b4109b66908da71b9a374c6c784a324e9097ea14833904be0fa454e425f80ce008c12f4267917609b403b826684db2d945c38e6f16b1099e59b8b051cde2c4212fca5f145e2b1ca46946a84a71b3c6f984b31bc2027c059825322923c5c3a890c1033e49a212ccacb159a2b24151825884bb172c4e74253854642346a88b510a3a0c8200cc6cf0546495474287050031092636c8b50848b1b74774423daca22c42116d6511645072e22f8c1c831b40b487b417785ca217208bc1a3288a40dc2e887471bd20ff4ad2408d8a7e023408b40238d0a008a03aceb923f1008e3bd8023049201d434a81770f5a481c1d741778ef601d434a86cd0492008c11e416386a22f3c1f040238d36008a05ec0fd1ed9008e03a802307f609240c68cc70efe23d481388f7119a058c0bb8351003e072c05e933f14724bfca3c40bd804602f40b1807502ee0d44124801f039608b205ec07502c6008c0bb83510492007c0e583fb0d2a0634663877f11ea) (ReplayFast.packedGroup 6 0x13cc6248bd70c2a4d7a11fc0670ee20ee434c823f043a1a3c5e88c2124b632748f281f306824f6211fc68f2852152c64e8c210d322f446ea835323ca1b8c31487650b3a175c075834d08ea093411f8307063e0cb438d885311c222ec9f2851d0d42536a11fc3530d9e0ee43b883fb05b60a3405995ff06aa05ec11f45d78dc61b3c1fd88c9118e244447193ed0e36174418381a1064202cc16d459d8d4211a22aac69917a1152e3ab877128520fec6b581a306a20f9414f95e90d0e3d9a29ec265123650a2242c1a5226d119e0e988b688cb3fcc80044338a7a40021d9d29112221f0c9c39527109a26ea1cec7590aa90d9e1d8929884870d9c929830504850cee3b386dd29310cde07f91a084df019c5b841d980a6464c8dd9040830f1454615414b8136479a061c28903b20f1c19c80c3093a052c28a8187067639e2061c3c7066e0ce40618515030e0cec2a54187a66a4472061c0c3030e0f1c1448e008187061c1e380c3051238c40ecd33503b1095e771801c8187061c1ce83c7066e0c9419c8257018606561448e3b0cb209c470b40c386720c9419b83c7073a065412b8475030e06a420e961510fa21fc40890a901860ecc30b8e370c2e09bc13d8484876738d47f8826f04f63e6c9d68f7884af095c891809f0039095e951852307ea10cc387878b23aa1c148eb81e726521a1c98041d9878e0cac19b851f08ca403a0cac187073a0f1c7194187873a0f1c0d4841d0766449c3e78811032a030c0c38fe90c2e3faa0c3c3c70b3a0ecc89387cf102210740d481950186180c0fb81cf0f961f5c3e4886b10ee061c19581d92b7e15ac2fb85a50b96370a0ecc60300f60f1c12b838903b1095e2c28fe300f606a496a86171d8e554c7994195878e0e747a383c70b3a0ecc89387cb0fae06a40ca92d504ae119c291900f013e3a72233c3c71e9d095e0d483c70b3a0ecc89387cb0fae065496a82571e8a3a7428f809f201d095e1e38bb904e23ce20ecd1cf04ad06561e38f48830f01ec1e3832b066e061c0a1819501fe03dc08190c51d4d06561e3807b030e16741ce81a9066e449c3e587d703b2119c0ca80a10376403c89187b90a3e3d1c2eb92d51e91175e7518bb904e23a620cac467224e1f2c3eb87c9073a06a42eb87990fd6065437747eb9e4e4b547464195900206523ccc3c71e8d175e1e3807b030e050c19583372189119e89387cf10220f1c0d4841d03ee37ac0e78eed224e1f3c40881a9083a37ac0ec87cb0fae0f1c03d81870b3a0e7419b80a10376403c891851f1e16119c7458e89177209c47404467807e02ac2758f0c83b3449c3e788110f961f5c1e3807b030e16741ce81a9066e0c9420e833b2172147c29185d703b206ec2338deb03a63a1c78992d51e29119e23381dd1dea1bbe77b92d51cf9119e03d827108cd175e1e383250b3a0cdc19d90b90a46147c27d91270f9e20443e587d70f9221ac43b807b030e01ac1ce81a9083a07dc2eb81bb0f721e647a98f511eaa3a7c91f84432c2a13ac37784d48f733d7c754803f25a63d8a3ccc06b05e222cc91f8ea48baf0f1c19b807b030e050c195914c8b3b01ec1e3832b066e11960f381eb185e45321d9c0ff02063d221cec3f506560cdc052851b201e079c8b14389828a0eba0a3d00f028d0dae8e884831fc219647ca4253823a06be2d88e66828b0fa420783b120d650a432383e9231e0e741d88b55081e10cc217878b060e05143cc8cc70efe23f43e18271035e1b0436c871b07124ddc2eb4145876a0d441f4840f254a0a9c8c78b5507620e74a148647085e10cc3c587b90c66447c34d82530b3a11947f78271028a0ecc1b547b9883a0ed4207918f16aa0ec4a148647085e06a43cc81450bee3f647a686a304fa0a240e9849d1efa459c71c4799881e0ec4217835107661e621cec2a504e20a943dc83b106a2373ca1f840f07391ee6323836f0f5632121cec36b073a46a4a0084db201d1e66138836a86df103c1f4937886d7103c1f4835106de0daa3bcc1ed22811c961f183e10d6e3dfa391c76906fe53dc843471d8dae31da383c23b00451bb603b90d489d31c7427486a88daf087401146c58efe44143af8c388d27091c119803a8cef196428693b48ceb01c404e850521c919ce170837a8cd7048c2278b748cc701a400d464b80ce496a324c4950cd6242c2be87fa83930724125c20d00ce092a2b1c5632535190e10e8c76859f15fc2c3821080bb01748dd90ed059e4102139c4f5208e09ca31ec66725f518ee07d8e7a8c6f13f427389028c6b011403f89b301fe3cf2300d29b0c01189e61981cb181517be24c849701be45aa2eaca4714f611e4534443988720a322d0d3a529da241a2cec5170e21165e34c94ea8b2b239c33e42e79f2e142c7cf420980de082417387248b1b174483c45898eca1c8a2b4c5d128fd158695795fb092e114c2dd45578ee224622aac6cd23f9154e46286aa889b55a454444198c561b74af0441799ce29ba1f3c22126b509861a8832f0da60f9c9299269054602c420c844d04c100661a8925324d2105c2268019065a428a226c63f033e430472c80b309650d4e1a9844c8a9f18a49ea91a727e115362a793e48a530d4492945278c7e22d228ec45f149a3154a478c4489b3496c110826482db05b40c744679c063a7c79d8f511df63d5a232c84719da)))) (q (q (ReplayFast.packedGroup 6 0xc03f4211857e00747cd80f50a6e3c9438a82111f4100360068f38811f04cc7d0400d812e00747cd8f9f0a020afc06e82ab0ad60b3c435802f00d600040068e1702223e3c0478f9909d602f426a82ad056a0ac43528f6524a23e32047c06b1c2e023c82a42cf857e00747cd80f50f92223c29884f509d63e547cc90550972584c70b42ab9f3e075404b801d1f36140415f80f5059e22dca8f888f0b4a14c427582aa859f0afc00e806b1c2e023c30f89b6857f00747cd80df1b0212747ce84b10956129470b8f951f2e0444085844902663e3c7578f3909263e8438b86170ad60b941aa8f9f059e075448582bf0b0201b47804355803a3e6c7ce84b11c2e04447c784a51f2e12ac7ca81331f420b94281849d01be1124249856b1e72185c0858eaf012e1c5c07a80db23723c0403681d10c360a148d084eb06a73b3c196c28d1f310b3e00e8f9b1f3a12ac7ca84b11c2e01642528f970892035c8a242bf803a3e6c280809701ea186ca8f84eb0b4a0aae2c98f98850b06cc85b959084cb1af41eb96530cc24e72126c44b1e0613842368f8d0d4a194c95a8f64827f3c0c7c6401d821e044c7578e1723d204fc7d081131c2e00740568f9c836f092c7c640ad895e12a47ca803582663e5a00ec7cb0fae1f2443b90fb027e3e840898e17021e3abc01f8f39022a3e3c07a8d81036e033c06881d503a6073c0e88f9f1f263cac780801d07b656dc7c680ad1f324af42778f651f2a00d4ade8f96836f1f3c40887cb0fae1f2440081131c2e3ce40878eaf022a3e3c07a81b71d9e06cc0fb8827083e3e347c983db23063caa0dbcf9d0f961f5c3e48877027e3e840898e17021e3abc01f8f39022a3e3c07a80db049a09947cb81b709823e5467d8f9f051a02a48b98827055a0a12146c1a9035a3cac09289d0836f043c75781131c2e04fc7d087cf10223ce439485450c0606dc96442859eca288c7c64265827e3e842288e5a849b3e64132824d1f2d09967ce87c910ee1f3409f8fa10226385c035810f1d5e025c79c81151f1e036c28295bf2c2a354c31d856b0ada195c7c98f8d1f3e4e748e286b50e5a150c1d6424d827e3e8439482118cce0ffa09fcf9d027e3e5408a8f8f05ca044c70b806b021e3abc01f80971e7203d42578e0b0f9208447cf850f03aa22da108c0f5022a044c0878eaf1e7204fc7ca8e17007e12bc70587cf10221f2c3eb87cd00d63e3c06f8d8104223cac0d681cf1cd2209c0fb92d91f323e3420f850d1ee63e4c7cb83d708a212ec48542118f961f5c3e4813f1f2a04547c782e50226385c035810f1d5e00fc04b8f3901ea08446a988b71f26074478080ad09de3e64adb81a9104e08e2056c0ad056208e61ed8f8c842314342848f9703df4e247cc413f822a3e3c17281131c2e01ac0878eaf007e025c79c80f51b0204fc7cb850d1f3a12a470587c90f961f4443b8d53116e1f5c4228f9303aa073c0e88f9f1e563c0401a8f6522e60ad40f740358256044c06b80350322485cab28777072a0b3c8ab40358256035c01a856b0b0e15fc23e843b16e900d6095811301b6035c7ac8e2b0736455c10885b5006908ae49c8ece827f585c2b584b501be112483085fb022a3e3c17281131c2e043c757803f012e3ce409f91b91e0208ac2848f99207a13942d285e91e5615149c1867f29063b3a115c1d101ea448209fc1131c2e3ce47ce856b022a3e3c172806b021e3abc04b80f501b63e7c306850f03aa4684a8f81a9035a169409f8f2a83eb294c0fa8a2c805b08ac205802d00ce496c1268bb704ca30841888239235e327211cc23929d6019c01682ad09b2155211cc0670472496a132c2ab00ce496c01696510d2a2f42126c06724b608ac2058c85005a50a411c94eb0d3a3084188824d17a201dc4318b5f08410936033925b0b2e08e6642802d28521decb28823917a223dc0118849043a08fe1b28137278908ae01682ad28520e24033925b045601a45db871d17a108ae325859717a250a41fa822b252653aa115d4eb005a0884642942907ea08ac3658c2103461c941fe8c9d21e21a3c8f2422b805a0ab4968402d805a099464e94290456246c610864f25421b7411f8bb70ed20fd43d288db17a2107470483fd076508fe1da822ba9d63214a14864700d22edc5e8802300ce087463b925a805b50a4016826529d63214115823911ea409c4f78179193a0ff4950875d1bd24a442e88c2124c6404c85e843283971a440e54239a9d6441464e422b990a00b4a7582652852006c0bcc1a305461192016c265190a14f4115402787f6068c1a8802d07ca009caf4829f02f2091c801827e8457308411592a10d1e4794316823f176e019c92d8343193a0e8c2d2823929b61a6c5e8824d0ba20a3445f88c911a21f0c9f280eb07161aa4af882850e36474c27f8e75111a181c08485dd07a90a363b49429113a15449314239893a1a3c1158709074608fc9508c9d23ca151431682390abe1a645e8824d0a9e17442979227149a0afa11cd1e50d3212745e884690a3a5784804852f189108ae11f86990d1e50a4146832d069a08e41158248869b1b3c1fd82db227e02cc1f5432d9baa019ca148307065a15445e88c21176e496c64e91e50ed20d0c371862923990cb62dd819d09b645e2146c5d1049b2f446108bb7193a47949ea93ed121a244c45d886927ca) (q (ReplayFast.packedGroup 6 0x23c15f80f50b0a3c040e8883e800708447ca8f9d0012385c0a48eaf1e7200747cd8617021a3e3c035808f057e03d406d80d71b020a347cb84ff00e63e8417287171e4a004c90e888f1e02000c02080431aa622dc7ac8ecf1eca3e4c0e7812307363cac2278b750b6a0612039c0091c2e3ce415f9129003a3e6c1468f9709fe052475782111f2a017c7ce80091c2e3ce430b810d1f1e023c07a8d810f9e1f4c40888991cae1c54039815f1f2501ce06f80d714d6093c8cf93bf0c4a19843c685b500e50a361088f9501be09ce22484b7092508467ce80091c2e05247578f39003a3e6c30b810d1f1e023c15f80dd0c6a1f3c3e9881111323c9431b8fa11f32114410880d10c0a107420f8f930f023b9433391fa8293052479c422b803a13dc7cd41498012385c01f8f9d011e0afc00e8f9b0c2e382c3e587cf0fa61f5c4088899163e3cac1158f9504e613ac0a44273857e00747cd80f501b624e405585311d9e13f4196422b8012385c7ce803f057e382c3e988990f961f5c00e8f9b0c2e023c06d84f5236a18dc49c835283fb0a3476740099f3a023c15f801d1f3603d406d810b1d5e3ce430b80091f2a13d40fe81a9036606b47678f2b051a184c7cc85a509fa10c471341fd82163abc00e8f9b00123e5427a8f9d1e72185c15f80f5236a1f6c3ef8811113214c406891ac801300247cb808f01be360422484b90c9100260858eaf012e3ce40888f8f1f3a023c00e8f9b01ea035c6c0822b1f2a016400484eb1f32112c7b994c12c4213942d28f2b035a073c0fe8cf7032e3b3c08c812121863c042c381812d2d07f627f80710c2e20244038801113203544058e0d061a07f2004c01d1f3613fc79c810b1d5e3e7404782bf01b62e64449889121c222243eb89391d9e04fc004847d0ad615c4780818120f904fe0858eaf1e7224e476780f501b602ac09f81a904cb06b42d2824d8c263caa115cf3902163abc00e8f9b01ea13d40258b991126224487088710fae5704b2e80ab1e023b3c0d48e4a82cf3cac0a4c95b1f3104fe07a80db127202ac6e1835281bb3ce40868f8f0216385c00e8f9b1f2e13fc03882bf01ea037c06e8045246201fc32b87c90fa61f344358899027e1c5438b8fa1238a1c347c986a503a655c46b38f8d0d7a3e6209fc01d1f3621dc521856b1e7204347c784ff00e20afc07a8d810a6614dc7cc8603070a3cac04c81cf1aa6059c73d8f931f4209947c6408f803a3e6c7cf808f0c163e72047cf9f011e3e5c09f8eaf1e72052404b8071003a3e6c28082bf01ea037c0ea822b005e43943f1888f049643bc2988e1709d613d40888f991f2a3e3c02c84c5049908ae0a4801d1f3614041398e1702223e3c17182df1f263e34155889111121f5c1158f99088613ac35c838a845700747cd80f501ba1af416388831eca494415683db045602ba163c4f51e06112c7ca42ab857e00747cd80f51b0214c429b84eb0e2a0b1c7cc4273803a3e6c28082bf01ea092c44984f70a61092e01f82bf0f9a382a0a4c01d1f36140415f80f51f4205247c781111c2e092c7cc84eb055614c2125cfa102923e3c0888e171e7201c415f801d1f36092c13988fb05570aac449427382923e3c79c81d50222385c00e8f9b0a020afc07a80df0dca1ba41398f95055622b42f185a527350aae15f87cd1a45092e70b803f1e72025c00e8f9b057e00bc3e48e0a8293025c038801d1f360afc172871706e23ce209fc08f1f2e01c47cf82bf003a3e6c0868f8f1e7204fc7cc809d02923e84172871706e105267cc810b1c2e00747cd8f9f057e092c0a48f948497140402285da82933e642218f3903aa04347c78071003a3e6c28082bf01ea05247c68e7b21c211f4106c56d1f39052602f8f990216385c00e8f9b041a052416286530495052670b81491ec9083600e8f9b0a020afc07a87c90fa621dc44c913d0a6e195c38a83fe827f3ce40ea810d1f1e01c400e8f9b0a020afc07a813f0f921f4c3e68877113239ec1068f251f1a10ec7818fa0827f3ce40ea810d1f1e01c400e8f9b0a020afc07a8d81027e14dc79287151f420b1c7c68e7b0556438410642c79e061ec4332938a85573ce40858e17057e0024705420d857e00747cd810d1f1e3c947d0850101ea14dc38a810b1c2e236432b83fe827f3ce40858e17003a3e6c15f80f511264384155810d1f1e042c70b801d1f36037c17282df1f423e3435e84e11ff610ec16388d90cae1942047cf9f059e023c7cc8451041a3abc086813e841b3e7c167808f1f3211441068e17022204fe7c782e505be04fc7d0420d811e3e64067801d1f36140415f80f51b023ce410687c90f9e1f4c4548811113214dc2c985a50bc2178c2b586e92bf63e849068f9d0b7256e4115c1ad1e55083679c803f057e382a047c01d1f36140415f808f112622443e688890fae08347c7810d02223abc79c8e17007e382a106c2bf003a3e6c6c082e305ca0b7c7c98fa11f1a0d5475784eb11063d9410683ad1f2a01946918e17071208ac79c43ad9c4e16c41c5c3db1e550e2606f80d7089212e401d849520c219bca7843558216385c7d0801d1f3604cc4d98f94811f0afc00e8f9b01ea14c427584e71d5e3e540868f8f05ca023a167c01d1f363e7c280800d1d5e042c0868f8f0422385c79c801d1f360afc07a82ab80d6224c44787cd005e) (ReplayFast.packedGroup 6 0x12a42e28d228027385c006c4b11f39002627a8224800f019c0a7400380ce0542000c0011d5e042c70b810d1f1e001c7cf8f39003a3e6c15f80f50012000c7c6400980d607542808e7b0f9a44a2001c0011d5e042c70b806b021a3e3c0038f9f1e72075400e8f9b0c1e140400187510e9a1d4c07a8d811fce0f5c7958f930132107cb0e4001800e3e7c79c801d1f36183c28082bf01ea025c11585311122223c44a87d7102200245c680ab0002012401f802f1eca385c13d8f8f061202ba004c00d1d9e3ce400480db035206b4126400d803a3e6c0038f9f1e72183c28082bf01ea011c0d9800d1f2a004ca9880aa8027002400e8f9b01be13ac9cd8f988013001c00187530b4a16f400e8f9b000e3e7c280800307b23e4c1ee81e11f1a0024757810b021a385c7c78f391bca183c20f88110c09002600183d91f260f747c680071f3e078400e8f9b0a0203d40048f8f02223ce470b806b049655c2004c00307b23e4c0038f9f03c200747cd80f51e72183c00480d2801b13d4a9891b48013001c7cf81d5003a3e6c30780970a020afc07a880b102622a444c85e311f614c43cb871509d63e8495b8f990d7a0ba400688b700e23e5a003c003057e00747cd80f500123ce40a480071f2a004c70b8635008a1f243e587cf10021f5c40880351e56015c8da959d03f23abc301810d02823e3c2d2841f032e3e4c090812c80af002453580731d5e3ce401a8f2b03563b3c02d8003024e001c7ca801301ba0afc00e8e170c6a1f2443580571f36035c2d28e271f3211448a3924a806b001c7ca82bf003a004c70b86350f9221ac02b80031f36036c09881a7245e00d2039c0071f2a0afc00e80131c2e18d43e4886b00ae3ce40018f9b01b606b409f8f2b1f3204c40d385a51c4d004e02b8f390006042c7578013035a06cc7958ecf02620d2c72f4013800e3e5400e8f9b02163abc00180091e7205248da87d51002004c71583d914d63c044d78f2a802700747cd810b1d5e001c7ca91b50fb620440888f8f0006002479c814901ea004a02bc0071f2a000c0048f3902920afc00e8f9b01ea06a402b80731e5606a40038f950006002479c8149057e00747cd80f51c2e18d402291f30f921f3cace8eaf1002204408681f91f1e180c20f81411f2616947158197010b048478040738352001c7ca800300123ce40a487510e9a1d4c15f801d1f3603d46c080731c2e01ac31a91f30f9a3abc08680dd1f1e3f9c9c48f8d1f3213f473d40738352001c7ca800300123ce40a482bf003a3e6c07a80578222042c7c78eaf09ea46d43ed87df102222646f18fa104ae004e8ae8f92800f3e740428e1702163abc0888f8f0006002479c8149057e00747cd80f501b6185c02b81ad027e3cac7cc801309fa02f41ee8001000e269c7c64057810a385c0858eaf0006002479c8149003a3e6c8d68813113201cc02b844908963e5c7cc84eb173101ce00e8f9b1e72000c0048149235a20343eb8617010a385c0858eaf02223e3c07a91c9015601cc275844b1f3105260e981d11f2604b67158f0080af042c75780030e9a1d4c06b8d810092011c7b28ecf024e015a042cf39001200747cd80df010a3c047ce812d04e63e5a09fc1b303f904b62b888a6811f3844795408580f60024001812d2d2e0644001800901b604b40bf83491c563e4c79c8f9d010a06a4914408583a600748de8f9a80e7000c06b82b51eca01948a240358b4a023a009c0030ea21d343a98d810562004a004c003003a3e6c2b580091f2a00d470b89b30f921f3c3e988770fea204444c8a431f2e16147ce8f0100e629847c98f2b03ba04c40428f38811f389c7cc40858c2e4b2431b81a9245e3e6201ac0091f2a15ac00182bf003a3e6c07a8111021600d47c78eaf1e723e5c04b84f50b0a3e74780861700da07441428e9b1d9e3e8402a80850fb21f6c3fc881114c2217c79581a906964c4a042c0030e9a00747cd8d81236a48540d481ad055a0ac479583771f1900d60048f9502163abc025801d1f3613d42b58a4310f222243eb813e801300747cd80090a0613fc01a8fa080273f9c7c640099f3a002400980030e9a1d4c06b8059010a16442249144810b3ce40858eaf00b215ac001874d0ea60afc00e8f9b01ae0e540968585248a3e5c0c08ecf0366011c5c98f9908964512009c0090ad6000c00e8f9b1c2e3ce40428f01072a04b42c292171f2e018c97c8811011e073c009408fa35a06a4046c06702a5021679c82bf00e6417c3e7912880e715ac0018a6100270f6479540099e723e4c0098e17022210bc7ce80131c2e04447c7841f05c6074c0048eaf057e00747cd8617012e29cc4d08999011a24a2009c1d300123abc04b8003057e00747cd80f500d600fc7ce86171c161f243e788b710220ba458f83dd1e55002600e8f9b0216043470b8f8f1e72107c0e980851f39000e15f801d1f3603d40478f9d0012385c0a48eaf021a3e3c79c86170006057c00980731c163e4c3e7841f03a6586a0afcd810a0613fc27e8fa11f2e3e642be858326fd01ce0a48eaf04223e5402f8f9d0012385c79c801d1f36185c0868f8f011e3604009921d0e2a1c5c7d091c526361982009c0030ad608447ca8f390012385c047801d1f36035c6c080050082010c7678f6500263e5c4538f010b0e15fc3354013800615ac79c80091c2e))) (q (ReplayFast.packedGroup 6 0x21e443e886f114a118c12f85a2807f0004002917b1d5e11d47ce802d0c0601247808571007e0b9c79c80732caa3caa039ce4d163d01267ce80351f2a12840028e4b1c2e348c3e4887719f63e7cadb8184807f00147ce80351f2a128401686030ae2474443e905f114a29842d18f2b047a04940a040359f3a00140168603000202bc7cb8071007e3e6c91e8eaf012e04347cc8505006a054c70b8d2301ee00743e487cf0ad615b42b8807310223e7c780851503d63ce41f88b1f1e560284079906d05ba119c7c94035815e3e5c002803f1f3648f475780631f3a00b430184a91c2e00d414182891e02019c79c8f651f1e074402482b5239206b49898f2a821b00fc7cd844b0982561a01fc0af1f2e3e74002800109fe129401f8893111e1f348bd8eaf1a46385c0018f011e7215c40e8812c807f02bc7cb81311f3a129427f8063000a00b430181531c2e00fc0888eaf1f32348c23887cf10222294329823d0b4615b47cf84e50219054e0988005000e0244ac34131800a019c7304111805a180c081803f026214c2069cd2302223aba057c0af000a034a090cf9d0962348c3e988990f9e204407b8005005a180c298850109fa3e7c7cc922f021b059c79540af800a000406e8449096e02160918f01024a3cac0eb81191f3a00b430180bd02c21fe4407816680bb3e6c289890a807f0004002917a801b0014016860301ea26cc8998902800b3e746c0802d000a3abc000805b218a37ec0068f95007e3e6c79c81bb1e56073c30181a9020e07e440787cd1366385c409889921c2202c255861f010a01747cb8a430ad602ba02ec05d0b2614c42738f98810b00347ca803f1f3600147578f3903763cac0e7802d0c0606a408381f9101e1f344d98e17101a200c2d2962303b9017628184fd1f423e647718cfd28563e4c7c686a523c100fe0068f95000a3abc79c81bb1e56073c0e0802d0352180c0008d81007e385c02280ff03f2203c3e6807f093a4d5c39892f6807f0014757805b005a00046c0803f0a2612f48628dfb0a9100fe7cb800d1f2a10f47ce8071000a3abc79c81bb1e56073c04c81c100b606a401680011b0243146fd803f23260b2c98090411eca3e347cf8051040e33ec43c87b30006021201fc60300023e3c08281f9101e438467d8f9f0a2a131c2a4400d800a3abc79c81bb1e56073c02d81a9005a00046c0800d121204bc6fd803f1c2e0a2426180351f3a3e3c2a48f01020a145409091151f3d00fe7cb860301fe07e440788110f9a00fc7b2920f09523e7201fc9091b02532c162805d1f1e3e341738de4801b00147578f3903763cac0e781a9005a180c7cd810703f2203c3e6800d007e385c5209128807f3e6c0068f9709fe3ce401686030352041c7ce84a5037900360028eaf00b600b4224800d1c2e12e430f954f0d0a44d2006c0051d5e3ce40dd8f2b039e00b430181a91f36041c0fc880f0f9a44a40068f9a800b00b40d48603007e3e540028e171e72054c7cd800d01ee348c08687cf1f3e2044827415382a63cac79c80051c2e00fc7ca8063005a3e7405080f70352180c000812f1f2e12a469187cb0f9e1f5c40881f92b72074c7cf8f930a2a28a488e8f8d104e3e3a097c4b50a2604ba0a9cf39000a385c01f8f9500c6029c01686030002064c58f81c7101e1e343e68d23093a18947ce8621095214547cb812f8a9217ec33f89bc8027004c7cd40059e7200147cd802d007e3e540a98f9d0352180c0978f97094a13fc0dec1bd03bb000c78041bd83a2217c2b8812d101504be25c812e800b00fc7ca84c3000a04bc7cb4005807e3e5401a8f01035200b4301815309863ce442f880f0ff2202c0e8806d000223fc7ce80970ae2058453080051e5647240de82ad2b0e11a4225891d1f32152428280f10a2e22dc19f815f9f420b947c7403f807e054e07c8f38807f3e740a98f01007e057c0c2cf2b005a180c2578d230f9e20440b3cb1f1e7100fe0a98f0108ba06a40168603000236040f181bd1e7200fc7cb84a102ce13d42778f9b1f3243440018e170e02348c7cf87c90f9e41042db887710221efc0fc82a70d66034456d836b0ad6473a0b3c04b0292057e0018e16807f3ce4050804b035200b43018001007e02ac3ea87db10d620440fc80d103aa074c7cf8f930a3e4e2451491231f324d54999403f89ea13bc7cd803f1f31054e02581a9005a180c0a985710ade3e5c7cf815f1e72217c40687d7015613bc0f7415f9e5604840eb804b035213e405587d51002065c2d285930b5a3e620a9c02d11fe012c0d4815f10fa1f6c0a991b501563e5c7cd84ef1f32164c2d2803f1e56075c134403fa856144c0d4802d000236049c481bd1f3e3ce42f38701007e15220afc1a9005a180c408885f1e71054e21e84a10096180cae0848108fa56fc7cd865701a214347cc8fa11e72472415680311f1e0ac43898f8c8293348c07b91ee8283019c784413f85ba03ca041c0831c2d04c62758eae825b21dc3fa847d002e0582088c00122f504360838d230f961f3c3eb881125aa2c7c0b34003824601540c0800281eb000427a80dda2f63aba06dc3691e11034e0339228817b15ac2b784930a3e3e7a02bc9b30fa622643e788a50b3e18dc2b58056815f15c403981811e0101ce2b685711f3e488c7804057a0aa3e6201fc4bd1c2d00d60c0903e803b) (q (ReplayFast.packedGroup 6 0x9411e810109c22b3c7c783ed0d9e50442399318821b023c6c0800100e63abc0418f9f0a223e7405284cb03423ce40ea80af09c203dc70b80ff000d03de35282dd00a645b401d82ad053a080c7758f8d05264f4404240af8c1a10ec22584511f2a3e5c250856d018d023e6c0800100e63abc0418f9f0a223e749cd859309be3e547cb843b1e72128439340838b6e079c27287bf2b62009431f81bf218a1b3c92a9041220101ce0028ecf014e011c79c80f90366020c7cf80731e56023c78090ad0c063812047d29d2b6d01ce79c80051d9e06cc004811d039e02bc3f892cd00e63e54406903d100624ba041c4cb01ee00147678f9d0002360407c81d50366183400481f90106203c7ca90e119f63e5c25e808e81ef385c07b8006811f114428c906125124154a1585930a92151c7c486390bca3f9c0aa407d9c2e01261448f8e800f3e747cc80a5000a3b3c70b804100d600040248f9b0962182c280807f0f921f3c43b87f5110e2294aaf8f0101fa023c7ca8cfb0b3e3e5c2b5942b0b2657ec35285a50cae199c03e8fa101e60b74af985dd000e277445b40fd8c163e6428c8f970ada167a047cf9d00923e6c3058e17096214040028ecf008201fc3e988990a621f243fa955f1e021f3c452921d0e2a029403580012736169403e80f305ba3bf4795812b011e11a4a6e8141229e3e5c011856d0b45023e70b8f9d1f3612c40028ecf008201fc3e488a910ee182c280921d096e3e5c2b6898d090617842ef844503c2162203ec0051d9e078c0478f38809300147678e170082000428880490a8e127403f87c910ee13040008f9d1f2a33ec3908f968093180c7ce80051d9e385c020807d0f921f3c43b88a500923e542578cfb0b3e3e5c2b584d6809301240008e0e819f001476780410a22144c7cc8f97095215b433d40499c2e01947b280010e2a1cd43948f8f1f420404172964d0fa2211486380490631019632984c108d1005e009849d1eca0ad47c780090e6a1512009cf65056a3e3c0538a511f420024002800109821cd417982ad18320c9c19f80672aaa2aac88f8aad0dba2aca004c0fd1f1e033c70b8009002e0194329801311d60ab415881b681fb09f400b40cf8506005e00b8f65000a3b3c086811d1e5602847cd80fd008e00041448f8f056a45cc7ce8f390fba185c8e48159108a033c0ea8f9306323e7c8918128802f005c7038e16802f048470b80051d9e043408d8f01023a3cac0f1801700123e6c07e8047014e000452887e100fa1f243e588770fae4b547cc81230a32146c7cb8f9f041a2632086c0091f36001476780471f3a04b407a810d024a385a0a0cc19250211a482a852d00ca15ac01185a2826312e4940410d8012043409640f5894a03d47cb412d9f3603f40028ecf008e3e6427591be82531c5c7d040099f363e54004812789563e72004cf9b1f2a001476791b50fb21fc407e92cd002e0022086c4c50219049627b81488247127400080f514821cd419341219c2e3d9462c8f8e82234a0c02f844b0d3611c2086c44b2d3903d624e844b2512000407a8f9b064e19fc23440f58a4a1274b4e801281bb161482a40db800a3b3cac887f70fae13c449c40d3800a39fc7674073800a3b3c0d5811d1f3a01cc9668e1701063e52057c0051d9e20148c1408d8b263e5a042c2f9060a3e3c0308f928107112c1e24073800a3b3c0e791ad1f3601cc07f95b90dfa3e7c7ca95bd207a3e5c2d284a91c2101ce0e780051d9e047478080731c2e03fc67886fd100a3e540cb85a5207901ce002818b1e023b3c08e903f1f2a4b343f687f52c5229847cb856b20750186082915c80bb33eca8092cc80b7000405191231f3e001476785171e7228a408281d51e5606ac2d881f92c1a33da02bc05700e23e3c45b82e505be3e847c688010002016c7cc80a322463e7c0028ecf00ba48ec1ed8eaf1e5616c49cc405d8002016c7cc80a322463e7c0028ecf03520f6c795811d0b62065a02dc44b1e05015e04d809907163e3202ac0051d9e00040ac83a900933abc1569210800f0124003404b89d611ac02f8eae8093112425b82fa806b001476781eb03ce3c0479c8f2b0356217a00ec1a922ed00364d991330c6d001e7ca8f9b1f3a12ac3018007097e3e547cd8f9d095641547cc84e717fd001e70b89b300ae1f4c44c86370b563e62002c001000a00d47ca801d1f2e001c780812300923e6c07a8e4b1c2e04840068eaf0a0213f404f805b18d2492c7cf8f99029a1614228823107e1012602480071e0200d47ca8f9d000a392c70b84af0095012600e8f970a26001c78080351f2a3e74002802d0c061f3c45280490262124c2b58e4b1c2e12bc2d18005000e3c0400e8f97092616040918d811216036c11e4049803a12ec7cb4007806a3e54002802d0c06000402481251e5601540038e17008a020c3e7881122f63ce458f8eae800f01240028007012200747cb8001000a00dc04280dc80ab04a40938037003a3e5c01a8f951f3a360424e84ab00b9012e00280d28093055c0028049031e01540464049829e05340309058807f0114705401d9f3a00d47ca84a1000a00048bd8eaf007e3e6427780491e02392c70b8e691a4600743e4856d10d63e7c6e18f3903d60992024c03f1f321414000800522f63abc01a8f9509de012c21e8f9d094200b4301857123a2) (ReplayFast.packedGroup 6 0x1c7cc809d000a3b3c00087e30fd222dc3eb88451016005c757809f00a600c40d481ab016a3cac15681e701e60be48698f8e8063074c0038f99013a22dc40580610091005e0e980051d9e06cc004923700c207dc1568f8f083a00c200ac0731f26074c7cf80071f3202740028ecf0db20bc400a8f9502223abc02380f90366002400b81211c2e40fc0c595bd1f2e01c42218f69247e065440580611f1d04860358122802f001476781111d5e06cc07c80151f2a01cc7c982f103a63e747cf80071f32027424e80171c2e01ac25490e51f2e33c48dc8f00802f12740888eaf0012001476781b301f200547ca80731f260bc436c81d31f3e001c7cc809d00020164049818b2b7a3e5c03887e323421f5c3018283002e48da088c0151f2a3e747cf80011b02044424e81251c2e02bc7cd85151212048491e412580be000425884a91f3604bc7cb411180e63e4c17881d3000e3e6404e80051d9e044470b806b008203fc091c8e51c15044600a8f9500e63e4c1788f9d1f3e00140008d81021a3e5c03881111f361454484923d098604861fd831d2082151a088c1d3000e3e6404e8001020e185c04191a0821b12e48dc82b2802b01cc7c982f103a63e740038f99013a0014767808f1c2e0054036800b00e23c047cb80f51d5e031c07b84e71f3603f625e89ac81ef001c7cc843f000a3b3c027846110da21cc43587f309a604ec2d281a90356500479540f589de248a00ac0071f3202747ce80731f26074c178808f1c2e0014767801509423e5c0638eaf01f213bc5ab87e2818f12747c98f9d1f3e00149d2828907023e3c21785852386107c3478302802b001c7cc809d1f3a01cc7c981d305e2023c70b8015015304140244015800e3e6404e81d305e2023c70b843f000a3b3c02790e50fc648fc3f8887121de202c23084ef1d5e014c8bb916d03520ab403092cd1f1e00549808c1f1f19023e03584af01fe239401f40739f3a3e7c0038f99000a3b3c00081ed00e614548a08f8d011e3e54027843f0152385c0c8806b095e03fc01f87cb0f9a21bc23084ef1d5e027c8918fa10296073c0e88f2b1e0204ac83691ec81530014767808f1f2a3e7c0038f99000202a47d08ee322463abc05084ef1246047479540a9800a3b3c0478f95009e3e7c0f6800100e614548a08f8d000e3e6417580a9223a028404f8f2b0386286c757891509de205a054c0071f323e3435380051d9e00046c08f8f098e0a0c7b2820723663abc2a380210a91023e7cf8073011e385c26181ed000214548a08f8d05060a247b28f8f015259b47d040a9820a001c7cc800122a243ca047cf9f03da0004039851522823e347ce80071f3202740028ecf01fe023c25480ad1f2e3e84b0b95bd05d615acaa28f00811f03fc0028ecf00823e7c0f6800100e614548a08f8d1c161f2c3eb808f1d5e06cc054882714a209f47c7408f8f9243ec0f680010a2a45047c68007013e24248918187055a4d5416e829480e73e747cf80071f32001476780011f36002430b8eaf013e448c7d080731c2e010400684b11c1648747ca87c90e2e017c87d8f8f218a4c048f182ad1f1a3d941038c1e80e700247578f9d1f36185c0838f9f000e3e640028ecf015e01cc7cb80c71f2a139c04780f4818f131406340f589ce5972063c28900123abc7cf8f9b020e3e7430b80af00e63e5c03880530002027c8918fa1000e3e6404e8f8f0e2e07c460c90e10d3a56fc2b587ff27ad01ce000809f22463e840f680071f32147c03980f322820b7417b8f8d1f1e3c9438b8897066622c47ca86f9089212e48e540af9f3a001424e84ab094a4e947ca8f97011b46e40c54073800e000477181ed22824d5201ec8f31aa620f2017d3011f1900260028ecf03660022010d1771bf645b2003c0731d5e00bc029803d000e04c47ca4007811a06a401e84510a32001c79580211f3e076c0028ecf023a4b3449a87ec811b01cc757802f00a6000405b403d80e63abc0178053000202dc0108f9f1f3a3e5c0028ecf000e3cac08e80731d5e06a402e81111f2900be0108f9f09960432010c021005e16cc00380731d5e00147678001007a013c7ca921129823f247f94021800a3b3c00380211e55020e0d4923a805f146c0038f2b000a3b3c9cd8f95009e008679c811d035624c48c1400780e63abc00080071f3e00bc0d4922f004202da017c0831f363e740038f9f0a3616dc9cd8f95000a3b3c0178f0102364b343f688772b820232017c0071f3e079c28d80731d5e029400280012b6e04ac01792172aa60d4483683a4811f21c44498b98805f01cc75780531f3a020c7cd80071f3e3ce430b85b70256146c9cd8f950956079c052916d2bca4e24874843b1f2e440c063856b05a9001e0418f9b00e63abc7ce84cb000a3b3c3058007011e3ce40ea80af020e07e440787f91146557c78081e3025600bc7ca80f501fa029400080f301ee1382017c1070c1607540fc880f11461fc440580a509960014767800109564b34005800f01fa04fc017408f80e63abc26580831f360074003ce170206001a041c0731d5e132c0008d8101063e7c04781a922ee043670b800701fe3ce2047c08f0b72360400080731d5e020c7cf8f9d021a06748bb923d1e72385c3808f94821b360400080731d5e020c7cf8511099643440869177016e02eca1e8e17000e))))) (q (q (q (ReplayFast.packedGroup 6 0x3600980091d5e002c7cd860f000e3e6428381d509ce003470b8127020e14c444a8811003a07e2010c00b00263e6c3078107000e3e6428380051d9e12740108f95009e10fc2738de6804300847cb849d00260024757800b1f36183c0ea80051d9e000425c8e170106005a010c49d00260024757800b1f3607540038f990002110c0108f951f3a15b44c6887d1022020c8d64021800e3e64221800b00263e6c30781070a0e139c2988893009243844c64015863a02e2009cf9d00263e540038f99087e0014767800b00663cac01a809d0a0e075400a808f1c2e00c40f1805300421694a00804109423e5c28983ef0002360476b404180163e7430685d1000e00046068a3f0e4e3044a828f9721d623fc3108c1b00361e9c1c98618806b001c7cc809d00263e54005850703aa00540478e17087e127425e87271f2d00860038f99013a004c7ca800b0a0e075400a8f9d011e385c30680351142008424e80410b3d00867ce80351142001476780071f32002c0098f9500663cac04e850703aa00540478e170c1a10fc0008d810062014c381859f115612844448f9709a6144c277802080a736042b5856d25623e5c28991b10932114ca164035800e3e6404e80131f2a002c28381d5002a023c70b843f0002360443b886b115233ec26987031f2e13bc020851300431ccc2a480211d5d00ce08e81ab0b624b344958cf6802b004c7ca800b0ba2001c7cc800105ba00542b580351c2e01040248f970a2646c424c803308a603cc7ce80310d1e078c79585c30b624bb46474049841a002a020c4bd008100d600a800b006a12ec020c20d1f2d00d6009807b008100560628013002a385c01a80419c2e3e540028f9d032212bc51f4035800a3b3c0098f95009e002c24e807f0f9e22947ce860d0b3d00560038f9900263e5421f800b002a127425e8f970e4e3e7200ac0151e0200147678035023a3cac0f18056806b005478080351f1e09ec7b280cd018a004c7ca800b03aa001c7cc80051d9e00040208f8d05d20bac1038f931f422d8c8c288af1022028404f86031d1e07e2020c0151e0200d47c782dd00263e5400580051d9e028c0208fa105e23e4c0f488e71f2e012402e8f9c8093001476781a9036620747574041800e3e640058507000a3b3c06588af03c6180c79581ab035d00d600082e305be0b947c98f8d1f42028c8c24015819a001c7cc80131f2a10fc0028ecf009e002c0ea809d023656448d580151c2e036c7578041006a3e3a020c05304f63d94103802e806b002c0038f9905c60b7c1728f931f1a3e8402d860d1f39005682f87cf01a5004e0208f01000a3b3c00580352b221fe440780150092031442f8603002612740038f990002036c75789090a8a151c197851702bd012600580411e0200d40028ecf0236001c7cc850703aa027443d89a901fe01f201ac56b0af200d2020c0150082385c0248f2b0142078c02a8f9c80af028400082dd01e6145c7d082f105d608e47c9405581fe01ac0038f990016141c0ea809d00021834067813f066d012670b80051d9e001c7cc8eef0015010600a80071f32002c28380051d9e3e7430680410092094c795404980b2004c24e80a1025601247cb844929ba00ea024c00b1f3a183400a80071f32141c0ea809d000201c414182891eca3e3c082805523423e4c17291851f4101062b5856d006b585c7cb40139f3a005400581d5000a3b3c30680171c2e004c05481f8802720343eb80131b020014767800b03aa005430680171c2e242415680592376202c81f80071f32141c14487311f1e562c08283a90a263e4c02b8f9680270014767800b03aa005430680171c2e40fc0c58eaf006a070c05081e3050600147679237002a3d94009898301963e3a01ac4c308d20a0c34c80231561005e0208e0b21f24b2200ac0051d9e06a40d9923d1d5d002e0038f99000a3b3c7cf8f9d0016141427e85091f2e3e6c7d08017002a385c0208e0b0f921fd401a8f95096a46e42248f01017a564201acf9f000e3e6400585051f2e13f47cd85091f42005c0028ecf002a385c0208e0b0f9e20443e5886f0f9243ec06884fb000210fc23084ef099e13347578e11013e3cac0f38eff01e6032c7c680851f1e06a495a943d1ec900567cf80071f32002c2828f9709fa3e6c2848fa1000a12f400a8f950062161431e4031800a3b3c0038f991e02062c08d93a501ea3aba00bcf9d000a000424e80ad1c2e18f47098585004a062c0494015811a40fa005cf9d1f3e00547d0800b015a385c00b8f9b001202bc7574017802a3e847ce800b015a385c07c849d00e63e4c0e98f9f000e3e6404e80050002005c7ca903f031607ac8dc8eff1f2e3e3417480710fd2211414182891eca3c7c7c74017802a3e847ce800b015a385c24e80731f3e001c7cc84a11f2e031c31e8eaf0ad6161406d8f00801700547d080731f26074c7ce8f9f000e3e6404e80051d9e00040058e17008203fc70581210f961f3c17182e90fae20447c78eff002e00d40f38eaf0c2e3cac1608f9b03561bf44848f94801700547d080731f2603e4005803105c60122005cf9f000e3e64002806d001601c47808f9701fa3e6c0048eaf021a3e5427380f681fb01c407e8f9681f33e7c2918d81020e03e40828f9b1d5e3e3c39781d9263100c67cf80151f42148c0398f9303a6) (q (ReplayFast.packedGroup 6 0x2d1a08dc34b048504469db8db281fb028c05280e301ca371a01cc0390d9e190415080fc821b00ec8a2964e81fb1b0c73286c681f33efc7e9841f1e8903de69a879481b345241f040538792014a056c06f2c3101ee16d86b105a1014e34e806700a601ec519405380a61a7403dc02d00f602b2029c0530d3a296a029c0530d42174a056c7a5264a0ed41f880ac80a71a8434787a5264a03e402980f701b2289497d92fd1c7612bc7f040f7805a23fc888405381f203dc1ad86e3183a014c3d2868f264a0ed406c8497144a126401b80251bda03bc9d5815081f30a243d2963080f741c403d80ac81ef00b434788ff210102b63d2862080a700b4056813700a502b6056868f14ad02b634e87a5264a02b435087870e9a04dc93587a516ce320c34c8c7f181a31e403a83fd1aae2c4c1f483e6815b00b434c86a10d3a04dc0298a5b147e29548f8902914bd014e3d286a10d3a06440458372809700b4029910511ea409c47e87c311ee22ec02580ad18fa31e462283f71f6231fc9388c0c815b166c0168053220a23d481388fd11921dec07b80fd015a043407c8c18821b00b4938868b182903f64f69271196103de0168053220a23d481388fd0f86012c3bd871507ee32844f68691074632a431480fc80a7012c0168ca71472320c9388761197232d462a877f11ee3c8c3488cae8097014c02580f70a82008c10e810d16ee31dc5da83ef03460d440e383e5058a41ca086c023043a012c02985410d2a03dc88288f710920444086823f16e5044611f8b70821b00b488288f5204e23f43e183f6809700b407b805314b2292452f875d220a23d4813810d14aa1a5452d86dd2522012c1fe89ef0035043652f910511fa1f0c47b88cd0eba1dec3cf8a590c564bc427682452882296c3448a5681ef00b407b811107a60434645877f11ee23f446687c325da51d49bd8c4723a61a0a088c0f725ce171ca3a81110d2a1d84628877f11ea409c19d947681ef4ba4315802d02221d843bf92f111ee23f447a88cd0f86409c07b94768223390463a40f78b3603dc9bd810d0b8e49c45ff410da4e24bb207bc33b048a311a029c0f700a62e542cd8ad30b9e315a029c0f7021a18ac51c80532691043607b8067005a28e41a383cf0eba1a54370810d00361eac83885250ad21882086ca39068e1a5437086dd0ef61e7c1bc91050f8a4ddc47b88fd11ea0ff42e888cd0f86409c38c852506a218743c69457004e4bfc2cd8c7a81ef03dc34d8ac681fb1d84882937711fa15b4a3340f98d2232aa07bc23d27e62b4410e944e81eb07d451e40db80ce2dba069c07710c6238421240d187f64242067c7631f9d01d603a9374819b1b7420194f906861da4486891310922334476886921061aa4223811f084606d48cc407da20a1b74a8188fd0b9a1f149bb82e30b9e1f0c03e8718818f1d141df40c58ec65392030c1d300c102f6289910c817318e429340b587de08b201fc4af007d00ce3af8032815f0edc21440ad8eca1722054c043224102862018de8812718e40bd408d8f463912006c351001a19c2041c76308061f02013cb9118261a64041808f06a21d6488883ef1eee023460480930b8e308c0d183870e96009a049cc0906a253743049164811b0d4488880230e0e08bc046408f98262e440418699011e024c11d802322dd024e34a86850e121bcc8b780230d8a0874140944b11ee3f84760884909f20d940dc8aa4811f304c047822f0046306a047c08f0e0e306a047c351011b182487a40858086278c33940838d32306c011823b048208bc011821d1a4a18cc3ac83511ed61a5460c8c0d0ec2051457d805d179101f60848501090901ee28a958a80eb18a4371890d121e244445d88c70f864f94075849f0e31017e3b686e300bd01ce463836c80bf100c598405d8efe23dc47e88350f86016e80e827929e9015e19582a480ab297412f8a5480a7087411e404f9dd60922025d071122e14942c64049828a01a2020d14920da006a01ac62d0aa6196a019c7650ed63332018c413278100be0d186dd0e56169c14784cb21ba0f92010c1e10819007636887591da1005638295aa8027071c343810f0029003631982150466091c6a284dd0075002e1f4829b08220f8a004c14516e1001e3af86df0cb900163d0932480033ce4000800b03aa004c7cd8009020e183c757800d1f2a48ec0d481f9101e00c40098f9b001a3e540028021000e3e64224804a800b004c0058f9b0c1e1744002861f1391001600580131f36183c08380071f32141c0ea809d000a3b3c00e81b52341007600980091d5e00347ca805f00420074780802f234a00c60098f9b1f2e00c42528f9c8063001c7cc844321c2004c7cd8049131900be00980091d5e00347ca805f013e002c7cd860f020e07542e880071f3200147678001101e224c0fc81ff209a06a40d5830d016a3cac7c782c1059604aca008075276616ea00ec01300163e6c307810703aa0014767801d1f1e00bc7d080310ff2203c4ed4031800a3b3c08d800d1f2a0084018800a805f004c0048eaf001a3e5402f82eb005d00760028ecf023600347ca80210016004c7cd860f020e001c7cc850703aa02740bb8fa1003a14d444987f9006356444d2856b1d9a3e5a00ec0051d9e046c0068f950016004c7cd860f020e075418681ff0266203c7cb87f91349) (ReplayFast.packedGroup 6 0x24066407d801201f201ec00900790586004833682bf002433b40a9801202a20aac0092341054e0048d5282a300240d2414d8012547a0a5c00922710526004921282830024a77413f80124fba09dc009135104c6004891e825f002498b412d80124b3a095c0090f6d04a600487b2824f00243d740d580120352092c00921c9048e00487e8824300243da4117801242ca064c009213d02fe0048904813b00248504017802e36ca04dc523049d02662f48916812f2d3422f8b5a812b088499e408d96fe2cbcb288cd880930c441e988f08073008c469403580ce51b200ec5252bf9005e0158d34801f199c3514009801e002447b801c8013002400e800e801b4d9c1af4009938a00244248835002e003c04a89e500460874064896100ce25eca23800d131d002647a9027106a00240078097013600d412f898f13f2503436c803912c23f6c04c4039802e002420e86cf05462d440bc80be806b005c004841d012a025c04d8351025e173c4a581790d760fbc0d193c512c20f9409b93e9055242144bd401793d6003c00b924f119e23e400ed10513f1005e00b8a15003a1a54510401d801e005c50a80230012289c88288f7106a025c04d82bb047625a200bc00f002e233c47c91050efe1e0c3af804b13d227542e38a0d0b9610ac5094017802e27a400e80390d0a287200ec01713d2007433f89e4803b003c004841d0036005c4f48095013a026c50b89d30eb218c4011821d0d5e1cf42e38a0b06a24dc495c804b046a4fdc4c04017813a026c31686ae8013003c0048017001e267c00e806900121a14007910514390076004899f001e1dfc3af8b5513d1005e32689e88013267c47b88cd0012005c00e800f022e279200ec00f142e0124946401780ce23dc4668849002e007400789810246265200bc145231e26045108035043a027404d941d06bd00264cf800911ee023400b800f00d223d481381211326285450e87630546049c1fe8125141e172c4e641278f364dd436c965913d1048e36b94468243003c383808c802f0fcc0078069119a027404d86ad143a236c3d58016811b003c03488f7119a027404d808d0d5a28740078023043a233404d809d0d5a25cc41a80c9812e026c15e408d801e01a404689671fa21d644ae85cb0f7a2592046c0c900ce0232064c00f00d223dc41a809701360af410e80c9024220d404d8097057a08740078069109208f401183f51326420c0d194928243003c0118a028193003c2e3802313990236007806911ee20d404b809b12fe166401ac023001d002600788f7119a267c01a924f011a59440338008811b267c47b8035119a493c02b800f009225a201ac08d019202343ac83e9028a00d47e88121044e2842090c14504b900d647b8835001e025c04d80348193003c04d8f1b0d0a27a2046c145142a287401cc00f013a026c99d9104806b1b5c15e400f824e00e401a800e8073032401c800f011a17344b2408d819200e4090808d12d504860648039124a032401c89f50776255c350868f12e61a644ac89e9080601d44b340c9805a27d404c80c9024604843dd8926824327d404c80c90246048434c89328247025c04d82bb107623a41dd868f0d3227a4a7a86e3132e048450e40c9819204a4090c09701365352064c0c90d3a2652064c69d077624da007c00f00ce250401c893d13ea048400781231286025c0938945007224f404d89f50d3a254c15d83b9025620e4433842107fa50944f48837117a4a7c064412b801e049c4a28039127a27d4188869d12a5048e00780671282049c4a28039127a025c04d8123025645fca23412b8622254c1108695129d048e0078039127a019c4a0834313ea025c04d82b702430884064c699129d02fe2f881b0807300e405f85cf13a902fe01c800f12a90266033897a807300e42e6800f024200e601c86cf13ea003c1f694112149023634e89f48073003c01c808d024602641f689f5001e027404d86ad0dba234448894f9017e173c4a687a311b6253c31595e10d42251a05fc9f51396262c1dd892c813325442e789ce811b0fb44fa8757011a02644e587c713a502664fa800f08e6173c4a9408d801e048a01cc00f024e251401ac5cf1335003e4fa800f0059005e50985cb13a9005605880b302f2066c0cf82a31be6005401c80930899003e0d480bf001e032404c809d0136180c3d1803507f6246ca08812d059204ac79681bb1da63d040468625093a005c0fc8e23101e130c3f892cd1f7104aeb0087a3025658041fd94110592246cac985b701360264098868d0e120e8c797413186ba57f2096d601025a33d40d18eb10f4604aa096c097013a04b474b83fb28220b0c75b82ad0c0606a41ed8ec319d23a92096c3fb038e58043d181a30257138ca284035824e019c01a408d8f4657f41059130806b1a844bd83ef282200d409686950d9a1a0404689e9025604be2e389d8825b025c04d89c513ca25844d8845f2a3100d61f78035138a026404b85c708d225844f289b113b2088422f81a31e52083c74a4035a822026434a86cd0d0227a4095803513ae26c44f889eb0346158423c86db0e123cd2095c097013625744cd89d3139e0aec41994be806b026c2e389b513f6281c50584790ed61b6c01a41298d3a1a6450b412780a627d2092d4c70e8e494a091c5cd0243172c4a4411d80ce))) (q (ReplayFast.packedGroup 6 0x155c8b0402f831600745a2878b167600bc5b886cf15be2d645a58311279644bc2e785d121922a32017c01d1676062c5a287930f1600bc60988db15be0c44a2f801d16b100be00e8b3b031600745a28b5929f224344668793169644bc2e7802f1519033634c807c803b01f400e86991825007603e8195019a065c582818b17aa01f406980771852238400e9020832f062c0cb8bc700fa06540cb80cd15f21bb40cb86e300fa1a3c601419780fa06540cb85cb019a01f40cd83b90d1e06740cf81a58dc61bb20cfc07d0aae30920cec07d0aae2bf20cdc0cd15f60c4411091af1721065e0c58bc8819b00b406687bb00f903363c9807d08e63064367818b032e2e3c6058c0513562f1c36e862b0916088c10f80cc832f1e4c03e85c72222303c46a95930a2a068c00941958d3a30620c5c05300f9023e05880b30a520d4483692691e2e067c860407d9836023c033807d1826198c01088f71176062c56c8b708327012c2ac418b9836023c03e8c13031609b439d965115f61d7410e8c130cc6008447e87c311ee233445d8c1726da2ffcaef84ed18324604921418b9826198c01088f7117630fc313936c80fb306c047802d00fa191438e802680fb1a5460c806712ea2dc40c58a8d00fa2d620c5c06716e21a5460c818b0f560fd422d418b80ce1c1c56f8b710d2a30645a2831112f21a145a9417b8dba0612047cc1b011e05ec30c8145011e05ec60d818b0c31063e82a8c650c7217e20c5c3510042240443480671826011c5a696510e760f0457d417b811e304c60d86cb031601a4016825f02f61d143a38bff21ce0fbc2b1418ba222306c047818b00ce2bec1fd82d704c1062e01088f700ce304c03b8b4c811f306c033818b0326023c34a8c18811f008447e87c311ee20d40478023043a016c0c7419383160de432280271836019c3838ade831f05145a2418b8d2a062c60c818f18362e4418887630efe240443494a318390646074809c831f306c0338b910046087411d8c7715bd062e60d80671722062c47b8849031e008c10e944722c1063e5c88023043a511c5a28b4b073a47620c5cb9b18350616467890f28b505ee609802d2a72097a07dc0fb056a0c5a0bbc2751b6505ce120802282e30d5c802415181562caa09fd46d28ea01dca62412d8cb2000208ec281023904a66518c9f297e328208ec27d085d035607080e50bfd0276a0692210a1e100c1a18869109e085c2108423288e41dc08281d5027d011e0238be70d0a50e40168be517ae027408e8bed004223f43e188f7119a03540238be717d611bc5ef876102522fa497895df039504a6075947302f22f8208ec0470d1e2f9a075c04717ce1a3c0758be515e62fb4b28811c81d7011c3428be6808f03ac5f2817101aa2fac0948af3008e019c5a380eb17ca1b6c5f4808f013904a60758be502521c1c5f64047808e04a45f6412382121404091404797de02741bc80d517d6267401087c511fa0ff43e18351008e2bcc9298f6f04362fa2023d40503c20a5ca4f82e306261404023840c825303ac34c8be481d72fbc04e80d517d6001c5f681290d422f22003c6e30c520de40108007280a0a5ca3187c511fa19cc46487c3104203aca4f84ff021204b2094c62901aa2fac3718150813b04a45f3817317ca02745e480d517d62f5c1c1852b0ffa2fba0b9c16702e31a645f64167813a2f240948be717161db43bf88f711762f5c7378be500ce008c3218b46825302745e4868f17da059c5f2838302522bcc92c811c825303545f5816717ca02745e4868f17da2e2c3b18bd70a562614183838325e6087412f8bef003604a42e8834d28f5059e08e868f17da1c745c54151abc22f5a04ec69b013904a69bb86d92b5502763508bed17ca2fbc04e869117cd027606a8beb17161d8c3bf88f5204e23f43e1899d293e4fb49ba82970a0204240f0840900ce0274a328b4681ab1a7c5e4869d17da1a545f2868b17ce0e0c515406183a60b8c030881101a902ae13194572aca596a053c84b0c5d008688280210efe1d84641408f801a008a010c77f0ebe44146579105011e1e0c882877b29a2008452f408fa8ee44143788a5e808f10dc091402182e240c48b8400d843a003441b88e300b618cc6928759045e09040a28021051e0ae415e830b0626029c38b84f7008e47741a88bdd1de64ddc5ec85d10bb20c845ed4047828a0874006890f0af6109c3bf88f710920d7c1b2873d068a06e4023808e814f0514120822f0d9a087400688e30e321b6434280a702e651ea053c0a7001a238c2bd84270efe23dc4248365026e06e4094949f01562a8a094caa101570fbca0d408f828a15ec213877f11fa23241bc871709ee02ac3ec87d51042094432e868517f6268c924815126ed008610e800d106e238c02d81451a4a59441bc95af23821b6438d871906160c4c292808f23ba15ec213877f11ee21241af8365068a008415e84f70372011c05587d910420944329812880430874006883711c6016c0a29651238256bc36c87190a4a023c38d830b004250e2094c69b004e384c141826b1385023e1bc845108961a6c14082831062023a010c1451a4a1a9410e800d121e0de48ee857b084e1dfc47b884906be0d941a28137053220bc42d8129249200849bb4129a78a51da006c33d11f20032056c12913f9002600480ac819b) (q (ReplayFast.packedGroup 6 0x5d2008c7590eae009c351865700fa19b428980cb01ee066401791590ad6018c01580111a6503de00e87590eae1a8c32b807d0cda032c25780bb1b0a30f485d87c92c99032e28980271b4a362c1c791311a5501f600e875900fa032a073c2751a2101ce0138da3187a361a004c0090d2201ca069c49d004e382c6ae407f893a195c0138d1d1b4a374426080430202372403f843d0f9221dc85d847f0a1a377c3348d8b019b08149d4407380e602f63ac801d017a3474065cdd1094602fe2348dc8817b00743ac807d1a2e1284b35407d803a1d642578ac480e7003c3ac8513097600740398d0b1af212bc6b981990892520c2b5817480e700243ac84bb003a19b4289865700e61524234810f00fa02ee0138d0f095e368203ec07d095e34341c78d00802334c41c7801080fb36141c78d2880e7009c004866d0cae36946c5838f1a56043c05e400980120196593802c807f345468b8d0b20de3432004c065001e01543ac87570d46127425d8009004e01cc01f807d1a2a34246898d171a164e7c038843d1a2209d468682050176210441081211ca25afc08c83791a0a060c8f640bb85c6434c07d82ad2c76340203ec0270f221e2421a80cb0eb21d5c351849d020201fc3e490bb004e1e443c4843500fa35846af82751ab60214b5f83791a72060c8b4407d8eb21d5c351849d020201fc3e487f509761d1c03e8db91b7610f46d482751b0602145dc82e102920de46e0811922d2060c69f80bf02b629842828d4d1b7a16dc0f387b101cd01ce0398d791a3a36fc6b482e3083e05647d68bf7017634aa039c0270f221e2421a8055019a01cc684939f008d033601387910f1210d4065cd711ab201f620f804680e70404015856b004e1e443c4843500fa358c6b28571087a357c69c827503d601cc6ad407d820201fc3e888450f961f5c4c180cb00fa011c20f8dba819736e4694921f21a602ee0d482ad017501f60158571020215ac21e8047083e34fc6d481eb04ea360c039c08502920de408c817e807f01546978d371a5a340c17181d3083e2fdc88d82ad056a06a405d80108013009c3c88789086a12ec24e800f1b42368c6878da51aba367c6b6843d01fe00fc0e987c910ee42ec6ce82751afe081472896bf275200241bc8d3b08f645a401581831a65015602a8d1500a2342a032c7590eae130435140458f120c140f68c010135003e140800e805f1d644de400f801e01946d5400f9a22003c1358001005e12ec00e84af1b6500be0138d9d020236dc3ac87430e821d5c6408dad093a2ee2007c02704d6003c3a087470eb6367468880011b5a040402282e1094610f400e95ad0d221f243e58db310ee33ec6da91c5073e36a401787b11b22463449d837d023234f40f5817f0ad6005c78481a9243e357a017cdb31a22128c02280271b3a04046d785050df6052c2b581cd0ae23d6469e400f8eb21d5c25d800e804f01f4013875908d20a1c6d58027003a00bc92f8287095a36c2017c2871b5a0a1c013801d094e36c40139661005d015602280431ae500be39a8c9b2c22032a013d66100e600bc0488287004e00b43c4862107e205b4600402f80aa12743ab82870d2209c4144827d1abe00046888d6f01fe0814021920f0f9242ec52e8d111abe06a401383070f221e243c78cc701a603dc01780cc81a7357c0d48027060e1e4409b81c52aca033669e893f02d21f0203ec2870512344202ac7590eae0152017c7910eb655940fd402784e20a240698325004e1a4400e80cd01ca03bc248807d050e00ba066c0d30e8e1e440668f77201d03360138691003a0a240a780d301c204441e380cd1df2040c6d84111804e1a440618757050e04420bac02b1a5d034e013868b004e1d0c069855b077a09c40ba80cb24be507a081c27d0cae34440008d6f0206129c8928dad0f92199c85d93ad1b6d05d60138691003a0a241438db11a2212c46d940d382ea034c0c581ed03d21d043a2858e83170c7c20d4175850e034c0ba8da903161d5c5f684031975062e3a3818a82eb1d1c0ba818ba4a6006a0bac7571765034e0698175004e1d043a3874504c6596c0f6858e81a71d043a380d305ee0bd488540d381a6053e345802681a7009c131869101a6051e672802c81a7045403e80e50a9101f63a1874101961652013c073004e00b2039c7470f220bdc17983de804f1d5c3ac807304fa01f401396690d45030e3c488c080fb1d5c3ac8073050e1a8c2b587910eb60c9403e8017029e00b499b966880fb01f43ab875900e60c941448271050e09f435187410e8a096cb3081470912162c061823c80fb01cc13e8287064a0cac3ac87570d461d6c6b7897100f903363c8913a80fb59a40164073851201ca001c56b0006005a039c2870eb2344439a869f1b6200742568a90805f34446d884a71b59009e3c8878f0522156a00ec01d0d1e01f200ecc15183a009c57d801d00fa0fb4a08802c804f00bc0c58c190dc601cc066801d00fa510c039818b183200bc5c4835100fa1dc401383b9044207ca066c6ed004d01ce00e807d2886019c5a28765005e062c60c86e30622529c1fe8b3b06a201cc0668c1280e701f43b88c190dc61d94a7a83b911c601cc1cf402f81a60334609806700fa5444017418b8d3a01f2069c07d00be0652017c0531689007603e819500ce0074017807d0772) (ReplayFast.packedGroup 6 0x37a43e08315008501161a8877504c60e9cad285810155010e3ae879704aa495c020c1d502a90066021801707f61b3c148801911a651dc00b83fb00861b3c148875d005e003e6f983a1001d00fe4699477220a23d48138067005e2d2401f8045167e4f9c07486d900810116a3b803f00ce25f400c8016807f000c01780671692234c882890110d223f43e1875d002e2b8c188823729ae53d4a518b7d07fa1b6459f863904c60d443ba83ef0eaa19f48aa83a70b02058a01cd477007228144698017220a23d44809027008a006401f40458006234c882890110d223f43e1802f17e6005c5948311296225b402482372042528c1fe8405080e1e5c36c86e719aa041c5de94250c72045c1f7877504c60d441438f910eaa19f475988588087087401c806711a62da439d9474807300bca3d8c8d007208bc10e88d300860114a3b875d00ba000c469863302e634943838aeb004223dc424835f06a21cf47b58685164a2cac20a804b8d360072022c70700ce2cfc571802111ee23f441a87c30dae016a021d47711a6005c38380670352100c0218a0916fe2cbc067808310ca243c1878423281a48840ea850f0282204436b90d92842183442f404391a6020c469870700ce0c4438e8ae2808356ac5be403f802e0fec5de802f17e651dc08d80e9013a2dea017c8d3008a00bc020805700d100be0178145008500be017806711a651dc3ae803f220a0d041a888f711fa23d40348849119a23248138a01177a2dec66a849b19ae18b4a6994412866226c8418c770cb6081c08f8447009a15cc2ae812a808b2d54021c8d300d201060179474807f00bc4699477002e0fd41d791050f5623dc47a836f119a409c0348cd525fe335a017c017005e0e74016402f807e234c033802f0d2a1eac5bf836f0e3a2f0201fc02d11a651dc00b83f50f56573c0338b7106de1c745df402f91a6005c38383ae80570fbca054027820a032200bcc470b9e2b0a00ac06704be08f410e8c772901003e00d82a30d9e0fb41f184b3002a08f2004c10503aa0322001c00900060244007828b097e1a4413b8db71b5a04b452b4003808200740218759000636b42508a90800700240228db10226003c00b801d00861d643a087570f1e00bc2898dab050609dc001803f1449000e0138d9d1ade002413b8001040a003c3a187410e8e1e443ab878f0e8a15ac84c80031a7a163c7298f8b1b5207b48a086c305a6364400d802a808b007402184a5095636b40178daa802f010c00487890eae4edc3cf856b14ce005a021c009051636ca020c28b0011003e004828b001e00b2017c0090eb259ba007c00f19c900ae1578b20801f002426385170012044c2a487291b6236cc015800f1b5900ae0048133097e36ac008c4ab0039003e252869f00390026007869f0011003e0328009017a003c34591c2801f0194004802b001e007400884af0eb200b4004802f08d235040328d6303a202ec3948dcd05ca040428f87410ad617a472e8dc50a1204c40548d8504d635ca017c0270f121e3c39b8133199100460088d05001e007403280090eb21d5c2348d15094227fc68b91c301ba161437f804a802300bc007801d00ca00243ac87410eae1e3c6628d150942345c3948011255e454c01fc089009627fa008c0271a1e002401781570e523484172806d00ca14543a0856b005a180c06185e91a12397408281d11a32142409d833102aa04640088d06805f003c00e8009004e1e243c787371a3612942558d1702663452007cd1d0eb202fc0138da5003a12b40078dd880571a2c957400f8202019403e851f00d600243a0800f1ad21ca42b585851bbe350c17281d1005a180c06185e91cba375c2848331027605846aa8119002306a40d3400f8d162892004c1470012004429c802c801300ac008849d0012003c0178d79098212ec6e4807f007e05dc6c5403f8086009c6d295ad0f9221dc6e8843d0f9a040403587410e8a0b84042906f025e0de46ef8119238a37742c5850b2a4604948e8815d1a8500be01580110012003c017803f09820154020849d01021f2443b90bb00c6127401380451b4635fc6d0843d0199011624e8c3d00e6361421e96151eba33ec23f8d890ad6363428680a5008a363a020c00f00220024015802f007e130402a849d0082028c13a80810f9221dc6af80ff1b5a36ac9188f5d19f614342b58db5008a36da040c0271c1656b46ae404180821f2424e95ad01a5010618084c1093a21dc03180411b2636547ae8cfb087a58542b58d9908fe365c0f6850d014a40b404d8d9a80c712746ba8d73087a58547ae8cfb08fe35dc2b58d7b0a1a02940228d7c808321dc87d806b093a009c10380811b46368421e8f5d024e15ac2b881191a760e5ca91403f89760042017c02d001e0024008802b09820154017849d07fa14943a1878f0a7e2c9c0f691410d8659840c382dd00821e3c3a186c3004e1e4416986570eae22e46d38d7d1b360abc9e988dd167100be32b919e8057004425d802b1a2e34743a187410eae1e3c3a285110a2e145468c86c11a3e162c2dd804b0ada1342015c011097613040078009093a1a448cf8d2101ce00fa008c00f004e1d643ab801d0d46195c0088d0f1a3a342c6628d150942345c289866d1a1a0e3c8988d008023003c00e807d0a2600446bc84af1ae60664017856b00c6)))) (q (q (ReplayFast.packedGroup 6 0x1b64ad58c4c805f001c12f80450cc600b402f86cf01fa01dc039400780ae00bc6288c55000e31343ae802111f201141f6835102f6313c29489b92b5500be12f802f008a0fec2e38017034627bc1fe806b196a37a42e88687211101ae1a8804507f6068c1f2828f004223dc46688bb01824db2017c0451ad6008447a902711ee22ec017807728ed015e03380450da600b40278259008a08f41fd86d300d600b2022c04500d20ec4016840f07d241aa022c02d04be0114a308084808b097c00f8193010619140228067004223dc322813e808b0d441f781a313de020435d817107ca07142bb8687038e42142d986bf260a45b40228057073210e2041c25f003e0fbc0c98bbb0112068c04085ed251e0d6404140898efe23dc3228067027d0216033801720ba5944a36408387de068c35d817100f902061f78360806b1d74201803480ff0f4448b85d1065604d41fe87ab06ce01fc6f48069194d01fe03f82010792297203fc7ab031901f6343803a80ef068c15181791aa242c4176914880eb1b7421094a710c6219c39c88cd0f8613a2039c5c7002d01b619184c90039000e00180d080d7000c939406580061f1a031c00323f9017e0018dfa80b7000c7b5405780060e3202ac003238d013e00195388093000c10c404580061d52021cc77176900fea108bb08027314402e8b06801f019c001803100921d74009803f005a097c00d8043008a2cf44c88dfb001d010e01880430092441447a885111ee212401f802d0c06097c0d48a3308061d74a239083044655343e0826724ad0126018801304be006c5bb8c552ca2171c02a8b22808700fc0188013008604dc0248057009e011202bc02d0c06097c0d4910511ea24048138869008a528c77080a1080650341728ae112ee108c287830f008101260018013003600c412f803f0086050c367813d005a37ec049813700ae441447a90270092503436c925480af00c40098049009f1d8c3bf88f71092420c5bb40438006097c00d804301a23dd4059804f009101560bc8016809f000c3b1825f005a0fec993801b1bf6013c5bb800f801e1cea027c7630efe23d481389010142503402a85d10db2013a02ad46d03224dea024c01b04be05e4a3e40438086011676e8b3c8087097c02185c70089010e3b1877f008623da022d3c5002d010e5ad8077160d00fe00980468073100c47a8901204e2144434809d281a488406294a308461bd437b81df061e055201acc771e221f02018c01300ce00c400a8baa80632f945b6801b00620fbc001802d1756329c58c85e70ec6100ca6b8ca28063000c00d801f005a2eac6fd8763001e31da014c06716d9004e009801980d22952009c01315e200b2009c01300d208f410e8c771755004e0168029002601a45a08763003a2e0c00c877d11fa1f0c5c287ab00620fd45b0852b0e3e0c1c4c48434806300a403494808033166c519802d16f22bc404c87e4802701a4016800306721ea40148b8507d22d842e78a9524e604d401883fd082237a42e886230b5214ec1ec8012802f0064029801728f500be1f786cf054614a4047848f05b1005e033946d005e005c34a8c86802f005c01780190d02321a00bc02f0086005ca3b8c8d1912017c5d3402f805e00d400b9477191a06946444017805a00fc00b8b29003251dc01a8b2b005e2cbc01c86e30c52578458440358d1e006200bc03f006a005c3508018802f000c00e804500321e8c00b80d10d3a0074a3b804908062f045cf8419177d012600e801928ee1a3c646807528f1011600180190f46005c068947719ae2ef462d8769080601143698cd90dba14ac40c40458032005c1fd9410808700d4633803f8d32006201cc6a1003900d63dd8018805f1a7400cd47711a600bc00c948d0069006600c869528e900be58a8003002e00646fd802c8033234c01c8707007e00640338b7a8033234ca3b875d005e00fc00c801b004223f43e188f7119a010c0338b7f2bbe2d72021c03f003209ba01fd37b0032322c017801911a6006c01088f9002e00e41fd94770eba00fca81831528ea00e4469801928ee540c3ae802f0036008447a9027252223f43e194e12952078428082ad11ee233439d821f2bbe1cac4e389a6807f2fcc5fa86dd06a2061201cc8d3003200e40218045007e2cb4a3b80492a0500fe469802f2ca22fcc01f8cd6808b0114a3b80190072234c02b80552a05015e469802f00360084480886911ee20d400b8bf5165a52c480e83ef06a24aa202ac8d30eba00bc00c801b004223dc4248043007223d481388cd002e01241888bf506be4a441f783510e7a0ff44c383de8093234c3ae802f0036008447a902711fa1f0c47b88cd002e2bd44b18b2d061a0c5494894e129520fbc1a883fd080e1404303814d25fe56942b58150808b1b5c46940438072234c017801900ce2d245b88ae3007f0c44a819476807300e40338b7e8073234c1ad808d0dae00bc469801919be006c01088f5204e23dc4668849002e0d7c1a083ef0072337497f94768073234c1ad86850119003e10e800e80334dec017947b11a600e401f965128ee441447a902711fa1f0c4808017032200645758963000e2cac1a880430f8a1c649bb871b07fa101420381090a02181cad2814d0ad602aa021c0030c721dd41a8875504c61d740d486d90dce1ba433e804507fa) (q (ReplayFast.packedGroup 6 0x8141c7881f06f6287c00e8ff10e121a9401482ff060a3ed47ea8209080220a2014c01706f200041708711251617c47f78fd503c21f9c20f8f48804b001c7f68013004a3f8c04d80931c6a3f749d2848705123af434e827705060ffc7e080011ef20b347f84025800e004c0128067005238d49d285ef264a1e342d08f748053001c00992891fda02647ee91870b5e04cc06f80ef0a3e43ac0028ff11fde3d24234860d0726105a012c0171e9203d4011d5fd000d00868a2829f1edd007e00387bb0059006e350800680331a64003401780a6001a00ac0f90126544a009c68f000d003e34e80078082001c053802c801718ac005871927e22384276936e801713cc03c40078082001c00b86d1001600bc00f800f00320054023802900620c441a8801a801f00640208007002e1b4400f800b006a00bc39f8014801b0d0c3b483ca8017001c3668016800f00b4007800700160fbc035800d002605c40108f7707ca1adc0e4808f00c201940e2803b02861842010c3ef00d605c4009875306b2023c052807c801f002c1f7800700d600343c580210ea6003c0479265004a4462010c06b2555007e005802280370fbc03a83fd01460f8200bc007001b01ac00680a501ae038407180e5003e005c03190b8801b006c00583ef001a1d3c3a88749009100360108033009e0fbc005802b002e023c3a983e107ca41cc66793bf0016084c14783fd00e6013c01c800d0d22031a01cc0bb0ca900ae010806307de002c01c800f038e1a1c8289495005500e6010803300d21382019c3ef0016021400780170ea6023434b83e48043002c1d7801b80260fbc0b88687007602d4025401380d20224047400b8016001c035400d805e015c021803f00664e1c00c400b800e0fbc0e3802d00fe007c1f780b301620034042800b0106004a005c02d00fe007c059800d010a02c41f781ed001641b40548e90801b003400780690219002e265802d00fe007c005805f00ae0fbc7f9808524ca4efc0f6802f285641b43bc845901e618ac947803906021d34010801b0cfa00fc9f884f3250900e61fe802f00d60fbc1f287530e9a1d441a8808f001e132ca15802b2406429c180867d0085002e003800a80570fbc1f283e303da4a9a005c6950016007c1f7806b0156236c3d68083010a1a1c0e380b101e60a6c02d83e5066a1d4c1ab808f1d7239c2005c3ef00fe00e403580ab001642c446d807701aa00ac28d808f0ea601a403283e10d26043421680b300f500ae055807f00d6002c858807701aa0fbc079805d229200ac3a9875106b20d5c1f18687058a023c75c827e80ef01dc04090b8807301fc01c40bb8d365372055c06b07de005c006800f014a1d3c22b86d5021a1a4c8018654802f01ac00b40a795e2029a054c069011d029e029804a8147171c03540a18882295204ecebd1f820ad47bc401d88ee007204dc4a900390266257801c8127128400e40918b4a17f200bc5bf002d023e2e08016811b136c00b408989ba005a042c5eb002d020e2f68016810317cc00b40778bea005a039c5e9002d01ae0d1801680d3159400b40658ace005a030c3f906e901761f480d880b70fbc1ac83628073169401c4007800e51c202bc0071949012e0038a5c8087001c6564041800e50ea01fc007117100e60038c62806b001c5f64031800e314a017c007196500a60038bb28047001c5904021800e33fa00dc00718e500660038cba802b001c65b4013ab0a03ca007c5bd002d00360d08016800f001c383800c800f003c0038a54801f00343838013001a001c018800f00ca00b2009c00d00264a1c0164013800e00343838ca700522f9434f800f175600d400d400f800e328c0098351001d004e01088f5204e001c653875d001a4a443e288ef19421b64ad58c9e801f008447b88cd000e00341fe925328ae3dbc1478128801b00b401480131646003c34a8cb9004608bc00a800d06a22b443049476802b003c011821d0026010c0144013801e004c0238189001e1a140098047001e1a541d187c507fa04740114013801e1a54009800f0d0a441447a902711ee233420e801b0746006400a8f3680331f14203840526ee441447e87c3119223dc466841d00360de43ae94f511e21c644af8b1b163a048c316886123d61aaa00accab23ea32c2009c00f0d2a0054009800f00521d74011821d284200bc01f4015801e1a5400a8019009500be02e8ae88027003c011821d00521d74010801311ee173c2e38849002e0d9409b80a700ba4f145664019801e1d742cd80190dae008447b8849001e18cc0b98d2500520d7c1a0802f00ae016a017c00f1626017463f4019801e2ec4011802f15d1005638e8028801f00a40038b19194e27843ae800f17ca00645d58015035200b430180390efd00660168007158e06a43018021120221a4003800f17ca2c644f08ca700321f146f484211cc6143c18783090081006601088f700ce0ff44f7813e801f00b40078007158d003e5a1800f06520eac00c4057855255ba014c3c300ce2ddc016806700ae1c1c570802916e601845b886dd2a061f14183831107fa04d4023406180ce00a45b980570e0e2b841ce80eb06220a5c34280da80af019c0038b6c8053001c34a8028808b0414030402f843a0172003c02f000e097c022802d0cc6017c0348167173a314462a93e70dc6) (ReplayFast.packedGroup 5 0xdfc39181d510ae215446488650cbe1084038802680030a2c00040218062000200ac2870001001e1408000800b0084000c01b004600040078007005e003c00280390046000401f8548800b00140078023000200dc2a24005804600040028113001e00a2002c0230002003c54280332a26001400a817d006a1dca00ad513004600040098a2501f2026c00a80190baa010c2b88f051be9010e63d87fd14c500ce0118001001e0454014c5450a9200cc1054005805a004c01b800f069e003c01b80230002004c5128bb1006600a43a6802f006e3cdc65c803508063f4c0f6800480471494011802c800f001c2a24041806600b200bc0172589001e2ab8006807f005c2f8403d9fae001a01dd601000d00e600b8780806f43ac0034035ab26001a019c7a3000d00c63c28006805f005c023402b802e2ff2014c787000d009600b8af680430f34003401d802e011c2018b3c800b005c2f883ef0c01000600386a1000e1a3c7f680011c6a02647ee85d3000d000600b801d04ee00041418f7900420de40028499092e03bc2f8803702fe230a002c007003a4a240129325000a1e2c0458087005200ac7f883a30d8203f4860816b01710086003801d004a1a740458087005200ac7f882ef06f6208c82f802f01de00c424b803705120e8c7e08021103e3af2018c007005200ac7f882ef06f6208c82f802f01de0394102806f25123fa40128699265e44d43c58fdd087e01441d180ad18ca0464860402f804a12641c8856b02de07340b28f0c805714843884021813e00940459289004217e40c786c9059245b2010c017013e022c0798087091a415c057916d08360082014c0072512009407180ed01e2126424a932f08aa1e2c632870907463fc200ec0071fda3f8c04d80931c6a3f741448fc1003a1a6413b8283110200047bc8fe9005200bc339802b1faa0c1417e8ff11f6a235c32c9670805f001c7f18fed013638d434c827705063de40498fdd11023fa401480f101da0004102960902160a247e0805906f23d24afe802f02fe1dbc02a87530b1602448ba806b016d00be08280011e1a230c0e8830502be3fc2014c017005e0de42828fed013638d404982891f82000417080251e9204140148f0d118615c4198841b03ca3cc2014c017020a141410282e100e206043858edb1faa01340a9802903a600f40228679102a30f450f831b027208a2017c017000e3fb404d8e3501263f741448fc100020164339882320be00ac7ea8f4924f63c34385877106a20152015c2e1005204147a44029904219d40e98f48803b001c7f6809b1c6a1a741448faf1d7a3f0403882831ef2027413b800105c2))) (q (ReplayFast.packedGroup 3 0x34574401796ee004c5b7801f0032003c5b68b73003a005c2a640118a9a004446e40178036025a006ca99007a00ec5ce8bab175e1b740054009803e0024371800f1761002600480670dc6003c5b940098dea1b8c37b8765068600a431480330042005c201800d00de0024aa681570062008c2e8886311da15442ba858f004d005e01983790dd61b8c36c800f0056009400380168067544401440179be62d4492a82a3002e1d4474240238846008c21040298dc6003c01440319a4e008c9e540298032001453a40278dc6003c63f402383a2009a004c21710aa244c432879d08460024210400d8c520d0c2018765001a) (q (ReplayFast.packedGroup 2 0x1f2435290fb256a3eec41285170a4201b2001c00f0082006400b8ca7003e18a400880028017002c00b400d800a296a005c00f000a296c00c801f001a329c314800b002302545da400b8032329c00780410007195c5688b230006315465a83a30015003600d8019003e001452a8009005e1bb401680110806) (ReplayFast.packedGroup 1 0xce004c000800514ad0006000800f001900060058007002a0004007801b0cae000c0048019000a11a40508fc71c923e04806964d0e12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38841 : (runProg 6 (evenMask 217) (s38841,get4 s38841 0) p38841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h42 h46 h64 h80 h84 h93 h102 h106 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,(R Z7787 u108 108),(R u1 Z3 1)⟩,⟨(R Z784 u12 12),Z4625,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1559,(R Z5656 u102 102),Z1559,Z1559⟩,⟨(R Z2453 u127 127),(R (R Z6783 u28 28) u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R Z164 u20 20),Z3651,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4903 u12 12) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1789,(R (R Z5759 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u116 Z2694 116),Z6904,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3864,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5255,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z5954,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2854,(R Z7217 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z574,Z4303,Z574,Z574⟩,⟨(R Z1364 u28 28),(R Z5396 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2230,(R Z6410 u28 28),Z2230,Z2230⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7542 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z4711,Z882,Z882⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5684,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6818,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3725,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,Z4986,Z1056,Z1056⟩,⟨Z1820,(R (R Z5775 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6938 u80 80),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3967,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R (R Z5275 u42 42) u106 106),Z1210,Z1210⟩,⟨(R u71 Z2022 71),Z6026,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2905 116),(R Z7283 u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z632,Z4441,Z632,Z632⟩,⟨Z1390,(R Z5458 u102 102),Z1390,Z1390⟩,⟨(R (R Z2266 u12 12) u42 42),Z6502,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u126 Z3301 126),(R Z7596 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R Z4840 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1668 1),Z5705,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2551 121),Z6851,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z303 7),Z3783,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1105,(R (R Z5012 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u116 Z1856 116),Z5799,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2766 u125 125),(R Z7000 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z472,Z4059,Z472,Z472⟩,⟨Z1235,Z5321,Z1235,Z1235⟩,⟨Z2075,Z6202,Z2075,Z2075⟩,⟨(R u121 Z2949 121),(R Z7428 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z695,(R (R (R Z4513 u42 42) u102 102) u106 106),Z695,Z695⟩,⟨Z1433,Z5485,Z1433,Z1433⟩,⟨(R (R Z2346 u110 110) u125 125),Z6598,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3333,(R Z7692 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R Z4869 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1734 u42 42),(R Z5729 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2640 116),(R Z6886 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3827,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5198 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1920 u102 102),(R Z5836 u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2829,Z7147,Z2829,Z2829⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4215 u42 42) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5367 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z6314 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R (R Z7479 u80 80) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4565 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5609 u42 42) u106 106),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2423,Z6713,Z2423,Z2423⟩,⟨Z3382,(R Z7747 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3449,Z7811,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4637,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1571,(R Z5661 u102 102),Z1571,Z1571⟩,⟨(R u46 Z2458 46),(R Z6788 u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨Z182,Z3663,Z182,Z182⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4929,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1796,(R (R Z5763 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u116 Z2698 116),Z6910,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3880,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,(R Z5260 u102 102),Z1184,Z1184⟩,⟨(R u7 Z1993 7),(R Z5970 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2872 u127 127),(R Z7250 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4323,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1372,Z5431,Z1372,Z1372⟩,⟨Z2235,Z6426,Z2235,Z2235⟩,⟨(R u126 Z3200 126),(R Z7561 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),Z4722,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1637,(R Z5692 u127 127),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6834,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z268,Z3750,Z268,Z268⟩,⟨(R u93 Z1067 93),Z4995,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1827,(R (R Z5779 u42 42) u106 106),Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6945 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3997 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z5286,Z1217,Z1217⟩,⟨Z2041,Z6070,Z2041,Z2041⟩,⟨(R u116 Z2910 116),Z7312,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z652,(R Z4466 u127 127),Z652,Z652⟩,⟨Z1421,(R (R Z5466 u42 42) u106 106),Z1421,Z1421⟩,⟨(R u46 Z2297 46),(R Z6534 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3305 126),Z7613,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,(R (R (R (R Z4849 u12 12) u42 42) u102 102) u106 106),Z910,Z910⟩,⟨(R u65 Z1689 65),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6859 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z3789,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1112,(R (R Z5016 u42 42) u106 106),Z1112,Z1112⟩,⟨(R Z1866 u108 108),Z5812,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2771 u125 125),(R Z7058 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z483,(R Z4079 u102 102),Z483,Z483⟩,⟨(R u121 Z1265 121),Z5344,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2079 u102 102),Z6242,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2955 121),(R (R Z7448 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4525 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1438 84),(R (R Z5588 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6614 u108 108),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3351,Z7713,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R u84 Z998 84),(R (R Z4875 u12 12) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5734 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u116 Z2646 116),Z6890,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3832,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R Z5212 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z1926 46),Z5845,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2834,Z7158,Z2834,Z2834⟩⟩,⟨⟨Z522,Z4239,Z522,Z522⟩,⟨Z1322,(R (R Z5374 u42 42) u106 106),Z1322,Z1322⟩,⟨(R Z2131 u106 106),(R (R Z6334 u80 80) u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3031 57),Z7495,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4571 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5613 u42 42) u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2428,Z6724,Z2428,Z2428⟩,⟨Z3388,(R Z7754 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,(R Z7829 u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4659,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u93 Z1581 93),(R (R Z5665 u42 42) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u46 Z2465 46),Z6795,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u84 Z187 84),Z3690,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1044 u29 29),(R (R Z4942 u42 42) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1808,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1808,Z1808⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6920,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3884,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,(R (R Z5267 u102 102) u127 127),Z1197,Z1197⟩,⟨(R u71 Z2007 71),(R Z5990 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u127 127),(R Z7254 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4332 u42 42) u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1376,(R (R Z5444 u42 42) u106 106),Z1376,Z1376⟩,⟨(R Z2239 u108 108),(R Z6454 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3206 126),Z7585,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,(R (R Z4783 u12 12) u127 127),Z895,Z895⟩,⟨Z1654,Z5696,Z1654,Z1654⟩,⟨(R u121 Z2535 121),(R Z6841 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,⟨Z1079,Z5000,Z1079,Z1079⟩,⟨Z1836,(R (R Z5783 u42 42) u106 106),Z1836,Z1836⟩,⟨Z2746,Z6976,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z430 65),(R Z4014 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R Z5297 u127 127),Z1222,Z1222⟩,⟨Z2052,Z6118,Z2052,Z2052⟩,⟨(R u116 Z2916 116),(R Z7357 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z657,(R (R Z4475 u42 42) u106 106),Z657,Z657⟩,⟨(R u84 Z1425 84),(R (R Z5470 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2310,(R Z6550 u28 28),Z2310,Z2310⟩,⟨Z3318,(R Z7627 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4860 u12 12) u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1698 65),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2598 116),Z6866,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3806,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,(R (R (R Z5020 u42 42) u106 106) u127 127),Z1123,Z1123⟩,⟨Z1879,Z5820,Z1879,Z1879⟩,⟨(R u126 Z2809 126),Z7102,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z490 u106 106),Z4107,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5356,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z7454 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4542 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1475 93),Z5594,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2401,(R Z6638 u108 108),Z2401,Z2401⟩,⟨Z3357,(R Z7727 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3635,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4886 u12 12),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5750 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2652,Z6894,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z3841,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5235,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z1933 46),(R Z5852 u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2839,(R Z7193 u80 80),Z2839,Z2839⟩⟩,⟨⟨Z529,Z4248,Z529,Z529⟩,⟨Z1337,(R (R Z5378 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨(R u121 Z3048 121),(R Z7508 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z768,(R (R Z4579 u42 42) u106 106),Z768,Z768⟩,⟨(R u126 Z1539 126),(R Z5624 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2434,Z6741,Z2434,Z2434⟩,⟨Z3415,(R Z7762 u28 28),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4686,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u93 Z1591 93),(R (R Z5669 u42 42) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2479 u64 64),Z6810,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3696,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z4956 u42 42) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1816,(R (R Z5771 u42 42) u106 106),Z1816,Z1816⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6933 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z387,Z3927,Z387,Z387⟩,⟨(R Z1205 u20 20),(R (R Z5271 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7268 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4421,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1385,Z5451,Z1385,Z1385⟩,⟨Z2248,Z6482,Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7591 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R Z4809 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1658 u80 80),(R Z5701 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2544 121),(R Z6845 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z296 u102 102),Z3775,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5007 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1848,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1848,Z1848⟩,⟨Z2757,(R Z6988 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z446,(R Z4042 u12 12),Z446,Z446⟩,⟨(R u84 Z1226 84),(R Z5312 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2061,(R Z6174 u80 80),Z2061,Z2061⟩,⟨(R u57 Z2939 57),(R (R Z7413 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u46 Z670 46),Z4501,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1429 84),Z5478,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,Z6570,Z2339,Z2339⟩,⟨Z3325,Z7661,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R (R (R Z4864 u12 12) u42 42) u106 106),Z943,Z943⟩,⟨(R u65 Z1704 65),(R Z5723 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6878 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3823,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,Z5038,Z1127,Z1127⟩,⟨Z1909,Z5825,Z1909,Z1909⟩,⟨Z2825,(R Z7129 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z505,Z4207,Z505,Z505⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5362 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2100 57),(R Z6294 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4559 u42 42) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1485 93),(R Z5599 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2413,(R Z6674 u108 108),Z2413,Z2413⟩,⟨Z3375,(R Z7738 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4896 u12 12),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1773,(R (R Z5755 u42 42) u106 106),Z1773,Z1773⟩,⟨Z2658,Z6898,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),Z3860,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5247 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z1942 46),(R Z5868 u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2848,Z7202,Z2848,Z2848⟩⟩,⟨⟨Z541,(R (R Z4274 u42 42) u106 106),Z541,Z541⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨Z2207,(R Z6386 u108 108),Z2207,Z2207⟩,⟨(R Z3069 u127 127),(R Z7526 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4587 u42 42) u106 106) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u126 Z1545 126),Z5645,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2449,Z6756,Z2449,Z2449⟩,⟨Z3425,(R Z7772 u108 108),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,Z7798,(R u1 Z4 1)⟩,⟨Z811,Z4627,Z811,Z811⟩,⟨Z1560,(R Z5658 u102 102),Z1560,Z1560⟩,⟨Z2454,(R Z6784 u80 80),Z2454,Z2454⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3653,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4925,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1790,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1790,Z1790⟩,⟨(R u116 Z2695 116),Z6905,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3866,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5256,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z5958,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2855,Z7227,Z2855,Z2855⟩⟩,⟨⟨Z575,Z4306,Z575,Z575⟩,⟨(R Z1365 u28 28),Z5405,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2232,Z6414,Z2232,Z2232⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7547,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3503,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z4714,Z884,Z884⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5685,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6823,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3727,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1058 93),(R Z4990 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1822,(R (R Z5776 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u116 Z2713 116),(R Z6939 u80 80),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3971 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R (R (R Z5276 u42 42) u106 106) u127 127),Z1212,Z1212⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2907,(R (R Z7297 u28 28) u80 80),Z2907,Z2907⟩⟩,⟨⟨(R u93 Z635 93),Z4449,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1391,(R Z5462 u102 102),Z1391,Z1391⟩,⟨(R Z2267 u12 12),Z6506,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3302 126),Z7605,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R Z4842 u12 12),Z907,Z907⟩,⟨(R u1 Z1672 1),(R Z5706 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z6852 u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z304 7),Z3784,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,(R (R Z5013 u42 42) u106 106),Z1106,Z1106⟩,⟨Z1857,Z5800,Z1857,Z1857⟩,⟨(R Z2767 u125 125),Z7003,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z477,Z4063,Z477,Z477⟩,⟨(R u57 Z1239 57),(R Z5326 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,(R Z6218 u108 108),Z2076,Z2076⟩,⟨(R u121 Z2951 121),(R (R Z7444 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z4514 u42 42) u102 102) u106 106),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u84 Z1434 84),Z5501,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2347 u125 125),Z6602,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3335,(R (R Z7693 u28 28) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R Z4870 u12 12),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1735,(R Z5730 u102 102),Z1735,Z1735⟩,⟨(R u116 Z2642 116),Z6887,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3828,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5200,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1921 u102 102),(R Z5837 u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2830,(R Z7148 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R Z517 u12 12),Z4221,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5368 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2125 121),(R Z6318 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),(R Z7482 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4566 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5610 u42 42) u106 106),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2425,(R Z6716 u80 80),Z2425,Z2425⟩,⟨Z3384,(R Z7749 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R Z7812 u108 108),(R u1 Z9 1)⟩,⟨(R u1 Z825 1),Z4639,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1572,(R (R Z5662 u102 102) u127 127),Z1572,Z1572⟩,⟨Z2459,(R (R Z6789 u80 80) u108 108),Z2459,Z2459⟩⟩,⟨⟨(R u84 Z184 84),Z3665,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4932,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1799,(R (R Z5764 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6916,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1186,(R Z5261 u102 102),Z1186,Z1186⟩,⟨(R u7 Z1995 7),Z5974,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2873 u127 127),(R Z7251 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4327 u102 102),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1373,(R (R Z5433 u42 42) u106 106),Z1373,Z1373⟩,⟨(R Z2236 u108 108),(R Z6434 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3201 126),(R Z7563 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z4726 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1639,Z5693,Z1639,Z1639⟩,⟨(R u57 Z2512 57),(R Z6835 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z269,Z3752,Z269,Z269⟩,⟨Z1072,Z4996,Z1072,Z1072⟩,⟨Z1829,(R (R Z5780 u42 42) u106 106),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6953,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3998 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z5287,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2042,(R Z6086 u108 108),Z2042,Z2042⟩,⟨(R u116 Z2911 116),(R Z7322 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z653,(R Z4469 u102 102),Z653,Z653⟩,⟨(R u84 Z1422 84),(R (R Z5467 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2300 46),(R Z6538 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u126 Z3306 126),(R Z7614 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R (R Z4852 u12 12) u102 102),Z915,Z915⟩,⟨(R u65 Z1692 65),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6862,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3801,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R (R Z5017 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1871,(R Z5815 u127 127),Z1871,Z1871⟩,⟨(R u126 Z2800 126),(R (R Z7072 u28 28) u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z487,(R (R Z4083 u42 42) u106 106),Z487,Z487⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5352 u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2080 u102 102),Z6250,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2956 121),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4527 u102 102),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1439,Z5590,Z1439,Z1439⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6618,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3352,(R Z7714 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4876 u12 12),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5736 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u116 Z2647 116),(R Z6891 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3833,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5214,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,(R Z5846 u127 127),Z1928,Z1928⟩,⟨Z2836,(R Z7173 u80 80),Z2836,Z2836⟩⟩,⟨⟨Z523,Z4243,Z523,Z523⟩,⟨Z1326,(R (R Z5375 u42 42) u106 106),Z1326,Z1326⟩,⟨Z2189,(R Z6338 u80 80),Z2189,Z2189⟩,⟨(R u57 Z3032 57),(R Z7497 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4575 u42 42) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5614 u42 42) u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2429,(R Z6727 u108 108),Z2429,Z2429⟩,⟨Z3390,(R (R Z7755 u28 28) u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3475,(R Z7843 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4671 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u93 Z1582 93),(R (R Z5666 u42 42) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u46 Z2467 46),Z6799,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z189,Z3691,Z189,Z189⟩,⟨Z1046,Z4945,Z1046,Z1046⟩,⟨Z1813,(R (R Z5768 u42 42) u106 106),Z1813,Z1813⟩,⟨(R u116 Z2704 116),(R Z6922 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3886,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,(R (R Z5268 u42 42) u106 106),Z1198,Z1198⟩,⟨(R u71 Z2010 71),Z5994,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2877 u127 127),Z7259,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z599,Z4347,Z599,Z599⟩,⟨Z1377,Z5448,Z1377,Z1377⟩,⟨(R Z2240 u108 108),Z6462,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3208 126),(R Z7588 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R (R Z4789 u12 12) u42 42) u106 106),Z897,Z897⟩,⟨(R Z1655 u80 80),(R Z5697 u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2538 121),(R Z6842 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z290,Z3757,Z290,Z290⟩,⟨Z1082,(R Z5001 u127 127),Z1082,Z1082⟩,⟨(R Z1839 u52 52),(R (R Z5784 u42 42) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2748,(R Z6978 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z431 65),(R Z4027 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,Z5299,Z1223,Z1223⟩,⟨Z2053,Z6126,Z2053,Z2053⟩,⟨(R u116 Z2921 116),(R Z7379 u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z663,Z4478,Z663,Z663⟩,⟨Z1426,(R (R Z5471 u42 42) u106 106),Z1426,Z1426⟩,⟨Z2332,(R (R Z6554 u28 28) u108 108),Z2332,Z2332⟩,⟨Z3319,(R Z7639 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4861 u12 12) u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1700 65),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),(R Z6870 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3809,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,Z5025,Z1124,Z1124⟩,⟨Z1893,Z5821,Z1893,Z1893⟩,⟨(R u126 Z2813 126),Z7112,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z491 u106 106),Z4111,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1276 121),Z5358,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6270,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),(R Z7455 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4543 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1476 93),Z5595,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2402,Z6650,Z2402,Z2402⟩,⟨Z3359,(R Z7734 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3637,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4887 u12 12),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5752 u102 102) u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2655,Z6895,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),Z3854,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R Z5237 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z1935 46),(R Z5856 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2840,(R Z7195 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z535,(R Z4251 u127 127),Z535,Z535⟩,⟨Z1338,(R (R Z5379 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2200,Z6370,Z2200,Z2200⟩,⟨(R u121 Z3058 121),Z7514,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z772,(R (R Z4582 u42 42) u106 106),Z772,Z772⟩,⟨(R u126 Z1541 126),Z5626,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2438,(R Z6744 u108 108),Z2438,Z2438⟩,⟨Z3417,(R (R Z7763 u28 28) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z4688,Z859,Z859⟩,⟨(R Z1604 u127 127),(R (R Z5670 u42 42) u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2488,Z6811,Z2488,Z2488⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3699,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),Z4964,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1817,(R (R Z5772 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6934 u80 80),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3939,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1206,(R (R Z5272 u42 42) u106 106),Z1206,Z1206⟩,⟨(R u71 Z2018 71),Z6010,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7273,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4427 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1386,(R Z5453 u127 127),Z1386,Z1386⟩,⟨Z2250,Z6490,Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7592 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R Z4811 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1659,Z5702,Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6847 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z297 u102 102),Z3776,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5008 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 Z1850 116),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2758,(R Z6992 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4046 u12 12) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u84 Z1227 84),Z5315,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2064,Z6190,Z2064,Z2064⟩,⟨(R u57 Z2941 57),(R Z7414 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z683,Z4503,Z683,Z683⟩,⟨Z1430,(R Z5480 u127 127),Z1430,Z1430⟩,⟨(R (R Z2342 u110 110) u125 125),Z6574,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3326,(R Z7663 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),(R (R (R Z4865 u12 12) u42 42) u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1706,(R Z5726 u102 102),Z1706,Z1706⟩,⟨(R Z2634 u52 52),(R Z6880 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3824,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,Z5040,Z1128,Z1128⟩,⟨Z1911,(R Z5827 u127 127),Z1911,Z1911⟩,⟨Z2826,(R Z7132 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z509,(R Z4210 u102 102),Z509,Z509⟩,⟨Z1288,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1288,Z1288⟩,⟨(R u57 Z2102 57),(R Z6298 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7464 u80 80) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4562 u42 42) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1487 93),(R Z5600 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2415,Z6678,Z2415,Z2415⟩,⟨Z3376,(R Z7741 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u84 Z1008 84),(R (R Z4897 u12 12) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1782,(R (R Z5756 u42 42) u106 106),Z1782,Z1782⟩,⟨Z2659,Z6900,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z337 7),Z3861,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z5248 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z5869,Z1977,Z1977⟩,⟨Z2850,Z7203,Z2850,Z2850⟩⟩,⟨⟨Z543,(R (R Z4275 u42 42) u106 106),Z543,Z543⟩,⟨Z1355,Z5391,Z1355,Z1355⟩,⟨Z2210,Z6390,Z2210,Z2210⟩,⟨Z3071,(R (R Z7527 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z781 u12 12),Z4591,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5646 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2450 u127 127),Z6757,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3427,Z7777,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R Z7799 u108 108),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4628,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1562,(R Z5659 u102 102),Z1562,Z1562⟩,⟨(R u46 Z2455 46),(R Z6785 u80 80),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3656,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),(R Z4926 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1791,(R (R Z5761 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6906,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5257 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z5962,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,(R Z7238 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z580,Z4308,Z580,Z580⟩,⟨Z1369,(R Z5407 u127 127),Z1369,Z1369⟩,⟨Z2233,Z6418,Z2233,Z2233⟩,⟨(R u116 Z3106 116),(R Z7548 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),Z4715,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5688,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6831,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3729,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1060 93),(R Z4991 u102 102),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1823,(R (R Z5777 u42 42) u106 106),Z1823,Z1823⟩,⟨Z2719,(R Z6940 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),(R Z3983 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z5277,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨Z2908,(R Z7298 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u93 Z644 93),Z4458,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1392,(R (R Z5464 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2295,(R Z6518 u108 108),Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z7607,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,(R Z4847 u12 12),Z908,Z908⟩,⟨(R u1 Z1675 1),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2560,Z6856,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z3786,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R (R Z5014 u42 42) u106 106),Z1108,Z1108⟩,⟨(R u116 Z1860 116),(R Z5801 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2769 u125 125),(R Z7012 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z478,Z4071,Z478,Z478⟩,⟨(R u57 Z1244 57),Z5340,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2077 u102 102),(R Z6234 u80 80),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2952 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R Z4515 u42 42) u102 102) u106 106),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u84 Z1435 84),(R Z5502 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6606,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3339,Z7705,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,(R Z4872 u12 12),Z958,Z958⟩,⟨Z1741,(R (R Z5731 u102 102) u127 127),Z1741,Z1741⟩,⟨(R u116 Z2644 116),Z6888,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3829,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5210,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,Z5841,Z1923,Z1923⟩,⟨Z2832,Z7153,Z2832,Z2832⟩⟩,⟨⟨(R Z518 u12 12),Z4227,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5372 u102 102) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z6322 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R Z7491 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4567 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5611 u42 42) u106 106),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2426,Z6720,Z2426,Z2426⟩,⟨Z3385,(R (R Z7750 u28 28) u108 108),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R Z7814 u108 108),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R Z4647 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1574 u29 29),(R (R Z5663 u42 42) u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2461,Z6793,Z2461,Z2461⟩⟩,⟨⟨Z185,Z3670,Z185,Z185⟩,⟨(R u84 Z1017 84),Z4940,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1802,(R (R Z5765 u42 42) u106 106),Z1802,Z1802⟩,⟨(R u116 Z2700 116),(R Z6917 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3882,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,(R Z5263 u102 102),Z1191,Z1191⟩,⟨(R u7 Z1996 7),Z5978,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,(R Z7252 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4330 u42 42) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1374,Z5437,Z1374,Z1374⟩,⟨(R Z2237 u108 108),Z6438,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3203 126),(R Z7568 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),(R (R (R Z4741 u12 12) u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1641,Z5694,Z1641,Z1641⟩,⟨(R u57 Z2518 57),(R Z6839 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z270,Z3753,Z270,Z270⟩,⟨Z1076,Z4998,Z1076,Z1076⟩,⟨Z1831,(R (R Z5781 u42 42) u106 106),Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6955 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4007 u12 12) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5288,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2044,(R Z6110 u80 80),Z2044,Z2044⟩,⟨Z2912,Z7337,Z2912,Z2912⟩⟩,⟨⟨Z654,(R (R Z4473 u42 42) u106 106),Z654,Z654⟩,⟨Z1423,(R (R Z5468 u42 42) u106 106),Z1423,Z1423⟩,⟨(R u46 Z2304 46),(R Z6542 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3315 u127 127),Z7615,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R (R Z4856 u12 12) u102 102),Z917,Z917⟩,⟨(R u65 Z1694 65),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6864,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),Z3803,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1118,(R (R Z5018 u42 42) u106 106),Z1118,Z1118⟩,⟨Z1873,(R Z5816 u127 127),Z1873,Z1873⟩,⟨(R u126 Z2803 126),Z7090,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4095,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 Z1270 121),(R (R Z5353 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,Z6258,Z2081,Z2081⟩,⟨(R u121 Z2957 121),(R (R Z7450 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z705,(R Z4531 u102 102),Z705,Z705⟩,⟨(R u84 Z1440 84),Z5592,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6626,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3353,Z7715,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4881 u12 12),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1761 u102 102),(R Z5743 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2649 116),Z6892,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3835,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5216,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z1929 46),Z5850,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2837,(R Z7178 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z525,Z4246,Z525,Z525⟩,⟨Z1328,(R (R Z5376 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2194,Z6358,Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z7504,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4577 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5615 u42 42) u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2431,(R Z6738 u28 28),Z2431,Z2431⟩,⟨Z3412,(R (R Z7759 u28 28) u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R Z7845 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4679,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1585,(R (R Z5667 u42 42) u106 106),Z1585,Z1585⟩,⟨(R u46 Z2469 46),(R Z6802 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z194,Z3692,Z194,Z194⟩,⟨(R Z1047 u29 29),Z4946,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1814,(R (R Z5769 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6924,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3898,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,(R (R Z5269 u42 42) u106 106),Z1202,Z1202⟩,⟨(R u71 Z2012 71),Z5998,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,Z7260,Z2878,Z2878⟩⟩,⟨⟨(R Z620 u29 29),Z4359,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1379,Z5449,Z1379,Z1379⟩,⟨Z2241,Z6466,Z2241,Z2241⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7589 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z4800 u12 12),Z899,Z899⟩,⟨(R Z1656 u80 80),Z5698,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2541 121),(R Z6843 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z294,Z3762,Z294,Z294⟩,⟨Z1088,(R (R (R Z5002 u42 42) u102 102) u106 106),Z1088,Z1088⟩,⟨Z1845,(R (R (R Z5785 u42 42) u106 106) u127 127),Z1845,Z1845⟩,⟨Z2749,(R Z6982 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z436,(R Z4030 u12 12),Z436,Z436⟩,⟨Z1224,Z5305,Z1224,Z1224⟩,⟨Z2054,(R Z6130 u28 28),Z2054,Z2054⟩,⟨(R u116 Z2923 116),Z7382,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u46 Z665 46),Z4483,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1427,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1427,Z1427⟩,⟨Z2334,(R Z6558 u28 28),Z2334,Z2334⟩,⟨Z3321,(R Z7647 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4862 u12 12) u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z6874 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z317 7),Z3818,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,Z5033,Z1125,Z1125⟩,⟨Z1894,Z5823,Z1894,Z1894⟩,⟨(R u126 Z2816 126),(R Z7118 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4119 u127 127),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1277 121),Z5360,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),(R Z6278 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7456 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4551 u102 102) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1481 93),(R Z5597 u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2404,Z6654,Z2404,Z2404⟩,⟨Z3372,(R Z7736 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3641,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4891 u12 12),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1765,(R (R Z5753 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2656,Z6896,Z2656,Z2656⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨(R u71 Z1161 71),Z5239,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1937,Z5864,Z1937,Z1937⟩,⟨Z2842,(R Z7196 u80 80),Z2842,Z2842⟩⟩,⟨⟨Z538,Z4265,Z538,Z538⟩,⟨Z1339,(R (R Z5380 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2202,Z6374,Z2202,Z2202⟩,⟨(R u121 Z3059 121),Z7516,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z774,(R (R Z4583 u42 42) u106 106),Z774,Z774⟩,⟨(R u126 Z1542 126),Z5628,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2440,(R Z6749 u80 80),Z2440,Z2440⟩,⟨Z3422,(R (R Z7765 u28 28) u108 108),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z4691 u127 127),Z864,Z864⟩,⟨Z1606,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1606,Z1606⟩,⟨(R (R Z2501 u108 108) u110 110),Z6813,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3703,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z4979,Z1053,Z1053⟩,⟨Z1818,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6936 u28 28) u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R (R Z5273 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6014 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7274 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z629,(R (R Z4429 u42 42) u106 106),Z629,Z629⟩,⟨Z1388,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1388,Z1388⟩,⟨Z2259,(R Z6494 u28 28),Z2259,Z2259⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7593 u28 28) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨(R u84 Z904 84),(R (R (R Z4828 u12 12) u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1663 1),Z5703,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6848,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z298 u102 102),Z3778,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5009 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1851,Z5793,Z1851,Z1851⟩,⟨Z2761,(R Z6996 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z467,Z4055,Z467,Z467⟩,⟨Z1228,(R (R Z5317 u42 42) u106 106),Z1228,Z1228⟩,⟨Z2073,(R Z6194 u28 28),Z2073,Z2073⟩,⟨(R u57 Z2946 57),(R Z7418 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z684,Z4506,Z684,Z684⟩,⟨(R u84 Z1431 84),Z5482,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6578,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3327,(R Z7669 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3611,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4866 u12 12) u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1712,(R Z5727 u102 102),Z1712,Z1712⟩,⟨(R Z2635 u52 52),Z6884,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3825,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5049,Z1129,Z1129⟩,⟨Z1914,Z5829,Z1914,Z1914⟩,⟨Z2827,(R (R Z7133 u28 28) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z512,(R Z4211 u102 102),Z512,Z512⟩,⟨Z1296,(R Z5365 u102 102),Z1296,Z1296⟩,⟨(R Z2105 u42 42),(R Z6306 u80 80),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z3019 57),(R (R Z7470 u80 80) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4563 u42 42) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1490 93),(R (R Z5607 u102 102) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2420,(R Z6690 u108 108),Z2420,Z2420⟩,⟨Z3378,(R Z7743 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3647,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4899 u12 12),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1787,(R (R Z5757 u42 42) u106 106),Z1787,Z1787⟩,⟨Z2665,(R Z6902 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),Z3862,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5251,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),(R Z5871 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2851,Z7204,Z2851,Z2851⟩⟩,⟨⟨Z544,Z4284,Z544,Z544⟩,⟨Z1358,Z5392,Z1358,Z1358⟩,⟨Z2226,Z6398,Z2226,Z2226⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7528 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z782,Z4594,Z782,Z782⟩,⟨Z1553,Z5647,Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6759,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3428,(R Z7778 u108 108),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R Z7808 u108 108),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4635,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1563,(R Z5660 u102 102),Z1563,Z1563⟩,⟨(R u46 Z2456 46),(R Z6786 u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u84 Z181 84),Z3661,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4927 u42 42) u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1793,(R (R Z5762 u42 42) u106 106),Z1793,Z1793⟩,⟨(R u116 Z2697 116),Z6908,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R (R (R Z5258 u42 42) u102 102) u106 106),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5966,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,(R Z7248 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R Z593 u80 80),Z4321,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1370,(R Z5411 u127 127),Z1370,Z1370⟩,⟨Z2234,Z6422,Z2234,Z2234⟩,⟨(R Z3120 u108 108),(R Z7557 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R Z4719 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1633,Z5691,Z1633,Z1633⟩,⟨Z2507,Z6832,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3732,Z247,Z247⟩,⟨(R u93 Z1064 93),(R (R Z4992 u42 42) u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1825,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1825,Z1825⟩,⟨Z2735,(R Z6941 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),(R Z3991 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z5281,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2036,(R Z6042 u80 80),Z2036,Z2036⟩,⟨(R u116 Z2909 116),(R Z7302 u80 80),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z647,Z4462,Z647,Z647⟩,⟨Z1393,(R (R Z5465 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u46 Z2296 46),Z6530,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u126 Z3304 126),(R Z7608 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R (R Z4848 u12 12) u127 127),Z909,Z909⟩,⟨(R u1 Z1677 1),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2570,Z6858,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z306 7),Z3787,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1110,(R (R Z5015 u42 42) u106 106),Z1110,Z1110⟩,⟨(R u116 Z1863 116),(R Z5810 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2770 u125 125),(R Z7018 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z480,Z4075,Z480,Z480⟩,⟨(R u57 Z1245 57),(R (R Z5342 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2078 u102 102),Z6238,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2953 121),(R (R Z7447 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4521 u102 102),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u84 Z1437 84),(R Z5587 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6610,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3341,(R Z7708 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z87,Z3617,Z87,Z87⟩,⟨Z969,(R Z4874 u12 12),Z969,Z969⟩,⟨Z1754,(R Z5732 u102 102),Z1754,Z1754⟩,⟨(R u116 Z2645 116),Z6889,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3830,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5211 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z5844,Z1925,Z1925⟩,⟨Z2833,(R Z7154 u108 108),Z2833,Z2833⟩⟩,⟨⟨Z519,Z4231,Z519,Z519⟩,⟨Z1317,(R (R Z5373 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u121 Z2128 121),(R Z6330 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),Z7493,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4568 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5612 u42 42) u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2427,Z6723,Z2427,Z2427⟩,⟨Z3386,(R Z7751 u28 28),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,(R Z7823 u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4651,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u93 Z1580 93),(R (R Z5664 u42 42) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2463,Z6794,Z2463,Z2463⟩⟩,⟨⟨(R u84 Z186 84),Z3689,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1023,(R Z4941 u102 102),Z1023,Z1023⟩,⟨Z1805,(R (R Z5766 u42 42) u106 106),Z1805,Z1805⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6919,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3883,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1196,(R Z5266 u102 102),Z1196,Z1196⟩,⟨(R u7 Z1997 7),Z5986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2875 u127 127),(R (R Z7253 u28 28) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4331 u42 42) u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1375,(R Z5443 u102 102),Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z6446,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3204 126),(R Z7578 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z894 84),(R (R (R Z4774 u12 12) u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1653 u80 80),Z5695,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2525 57),(R Z6840 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z271,Z3754,Z271,Z271⟩,⟨Z1077,Z4999,Z1077,Z1077⟩,⟨Z1833,(R (R (R Z5782 u42 42) u106 106) u127 127),Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4010 u12 12) u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),Z5289,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2047,Z6114,Z2047,Z2047⟩,⟨Z2914,Z7342,Z2914,Z2914⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4474 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1424,(R (R Z5469 u42 42) u106 106),Z1424,Z1424⟩,⟨Z2306,(R Z6546 u28 28),Z2306,Z2306⟩,⟨Z3317,(R Z7623 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R (R (R Z4859 u12 12) u42 42) u106 106),Z935,Z935⟩,⟨(R u65 Z1695 65),(R (R (R Z5713 u42 42) u102 102) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6865 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3805,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R (R Z5019 u42 42) u106 106),Z1121,Z1121⟩,⟨Z1874,Z5817,Z1874,Z1874⟩,⟨(R u126 Z2807 126),(R Z7097 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z489 u106 106),Z4099,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u121 Z1271 121),Z5355,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u102 102),Z6262,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2961 121),(R (R Z7452 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4539 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1443,Z5593,Z1443,Z1443⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6634,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3355,(R Z7723 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3633,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4885 u12 12),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1762 u106 106),(R Z5745 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2651,Z6893,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),Z3839,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5220,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,(R Z5851 u127 127),Z1931,Z1931⟩,⟨Z2838,Z7179,Z2838,Z2838⟩⟩,⟨⟨Z526,Z4247,Z526,Z526⟩,⟨Z1336,(R (R Z5377 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2196,(R Z6362 u28 28),Z2196,Z2196⟩,⟨(R u121 Z3047 121),Z7506,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z761,(R (R Z4578 u42 42) u106 106),Z761,Z761⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2432,Z6740,Z2432,Z2432⟩,⟨Z3413,(R Z7760 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R Z7850 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4683,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u93 Z1590 93),(R (R Z5668 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2472,(R Z6808 u28 28),Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3694,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1048 u29 29),Z4947,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1815,(R (R Z5770 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u116 Z2706 116),Z6926,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z386 u80 80),Z3923,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1203 u20 20),(R (R Z5270 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2013 71),Z6002,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7265,Z2888,Z2888⟩⟩,⟨⟨Z621,(R Z4367 u127 127),Z621,Z621⟩,⟨Z1384,Z5450,Z1384,Z1384⟩,⟨Z2247,Z6470,Z2247,Z2247⟩,⟨Z3231,(R Z7590 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R (R (R Z4803 u12 12) u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1657 u80 80),Z5699,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2542 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3763,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1097 u30 30),(R Z5006 u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u116 Z1847 116),(R (R Z5786 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2755,Z6986,Z2755,Z2755⟩⟩,⟨⟨Z440,(R Z4039 u12 12),Z440,Z440⟩,⟨(R u84 Z1225 84),(R Z5306 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2055,Z6134,Z2055,Z2055⟩,⟨Z2928,(R Z7411 u80 80),Z2928,Z2928⟩⟩,⟨⟨(R u46 Z667 46),Z4485,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 Z1428 84),Z5473,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,(R Z6566 u28 28),Z2336,Z2336⟩,⟨Z3323,(R (R Z7648 u28 28) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4863 u12 12) u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5721 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6875,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z3822,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,Z5036,Z1126,Z1126⟩,⟨Z1897,Z5824,Z1897,Z1897⟩,⟨(R Z2821 u102 102),Z7123,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z493,Z4195,Z493,Z493⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5361,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2099 57),Z6290,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7460 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4555 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1484 93),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2407,(R Z6658 u108 108),Z2407,Z2407⟩,⟨Z3373,(R (R Z7737 u28 28) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4892 u12 12),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1771,(R (R Z5754 u42 42) u106 106),Z1771,Z1771⟩,⟨Z2657,(R Z6897 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5244,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z1939 46),Z5866,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2843,(R Z7197 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z540,(R (R Z4273 u42 42) u106 106),Z540,Z540⟩,⟨Z1340,(R (R (R Z5381 u42 42) u106 106) u127 127),Z1340,Z1340⟩,⟨Z2204,Z6378,Z2204,Z2204⟩,⟨(R u121 Z3060 121),(R Z7518 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4586 u42 42) u106 106) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u126 Z1544 126),Z5639,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2448 u127 127),(R Z6754 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3424,Z7769,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,Z4702,Z873,Z873⟩,⟨Z1614,Z5673,Z1614,Z1614⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6814 u108 108),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3716,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1054 93),(R (R Z4981 u42 42) u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1819,(R (R Z5774 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6937 u80 80),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u1 Z396 1),Z3963,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),(R (R Z5274 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),Z6018,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7275,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4431 u42 42) u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1389,(R Z5456 u102 102),Z1389,Z1389⟩,⟨(R (R Z2264 u12 12) u42 42),Z6498,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7594 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R (R (R Z4839 u12 12) u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1666 1),(R Z5704 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z6849,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3780,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,(R Z5010 u102 102),Z1103,Z1103⟩,⟨(R u116 Z1854 116),Z5794,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2764,(R (R Z6997 u28 28) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,⟨Z1232,Z5319,Z1232,Z1232⟩,⟨Z2074,Z6198,Z2074,Z2074⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7423 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z686,(R Z4510 u127 127),Z686,Z686⟩,⟨Z1432,Z5484,Z1432,Z1432⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6586 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3328,(R Z7690 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),(R (R (R (R Z4867 u12 12) u42 42) u106 106) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1724,(R Z5728 u102 102),Z1724,Z1724⟩,⟨(R Z2637 u52 52),Z6885,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3826,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5196,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1919 u102 102),Z5832,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2828,Z7145,Z2828,Z2828⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4213 u42 42) u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5366 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),(R Z7478 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4564 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5608 u42 42) u106 106),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2422,(R Z6698 u108 108),Z2422,Z2422⟩,⟨Z3380,(R (R Z7744 u28 28) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3649,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1010 84),(R Z4901 u12 12),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1788,(R (R Z5758 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u116 Z2693 116),Z6903,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3863,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5252,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),(R Z5872 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2852,Z7215,Z2852,Z2852⟩⟩,⟨⟨Z545,Z4291,Z545,Z545⟩,⟨(R Z1363 u28 28),Z5394,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2228,Z6406,Z2228,Z2228⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7535 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z783 u12 12),Z4614,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1558,(R (R (R Z5653 u42 42) u102 102) u106 106),Z1558,Z1558⟩,⟨(R Z2452 u127 127),(R Z6760 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3430,Z7779,Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38841 ok38841)
