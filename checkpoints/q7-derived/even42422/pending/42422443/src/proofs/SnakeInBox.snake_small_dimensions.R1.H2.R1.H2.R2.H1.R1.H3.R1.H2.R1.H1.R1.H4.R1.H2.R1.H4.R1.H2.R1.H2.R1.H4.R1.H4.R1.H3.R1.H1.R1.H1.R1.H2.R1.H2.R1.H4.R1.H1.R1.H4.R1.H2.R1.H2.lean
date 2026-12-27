import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s37776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 103914386137229) (lf 900827140340645946) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559963) (lf 131952939040880) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811278492) (lf 7305604282303086018568) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 11342651529) (lf 3342667) (lf 11342651529) (lf 11342651529)) (node (lf 123708011454617) (lf 1144046259834699888) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325103) (lf 666607519627640840) (lf 12819325103) (lf 12819325103)) (node (lf 24428544100) (lf 7305757406889440149516) (lf 24428544100) (lf 24428544100))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 163831125229602) (lf 864785696924631068) (lf 163831125229602) (lf 163831125229602)) (node (lf 13490512009) (lf 891811142040076302) (lf 13490512009) (lf 13490512009)) (node (lf 8389566565) (lf 7674566191972782178324) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520954912905) (lf 1026907585788018718) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466531) (lf 8855337962174994251806) (lf 1466531) (lf 1466531)) (node (lf 6241820693) (lf 12617441340) (lf 6241820693) (lf 6241820693)) (node (lf 17114833089) (lf 103365904662576) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1335435) (lf 3211569) (lf 1335435) (lf 1335435)) (node (lf 86440483642843358226989070) (lf 1035935129564659776) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723839311901) (lf 8855446057362144362542) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101206689) (lf 103363220307976) (lf 15101206689) (lf 15101206689))) (node (node (lf 13758734477) (lf 3440987) (lf 13758734477) (lf 13758734477)) (node (lf 15369412777) (lf 8264852997332330070040) (lf 15369412777) (lf 15369412777)) (node (lf 106115691421873) (lf 990890333439754248) (lf 106115691421873) (lf 106115691421873)) (node (lf 140203773485287) (lf 6493920524759159963662) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108257235091) (lf 878297595049787416) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243471) (lf 8855220867485170778140) (lf 4228243471) (lf 4228243471)) (node (lf 1794243) (lf 9932529684) (lf 1794243) (lf 1794243)) (node (lf 974951) (lf 8781587009179482718228) (lf 974951) (lf 974951))) (node (node (lf 10404224882845128286226) (lf 963877533915988008) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 516153) (lf 7084360464600666636328) (lf 516153) (lf 516153)) (node (lf 15101255893) (lf 1112519963132674118) (lf 15101255893) (lf 15101255893)) (node (lf 3227907) (lf 130854501072956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3391803) (lf 1155205) (lf 1155205)) (node (lf 855771900802154638) (lf 1035944475614822484) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100906021021) (lf 9298239979323086733370) (lf 139100906021021) (lf 139100906021021)) (node (lf 61029808365639) (lf 7305550241306580729868) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 11879440525) (lf 3424615) (lf 11879440525) (lf 11879440525)) (node (lf 6912598055) (lf 8264952076524132401176) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 693631316415168524) (lf 1859779) (lf 1859779)) (node (lf 16175194289) (lf 7305631307199385174030) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 878294296783290396) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715618958) (lf 8265006121918684200988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448519) (lf 1112519960179884058) (lf 14027448519) (lf 14027448519)) (node (lf 16980599019) (lf 7305757414586021543962) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 123158389948512) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564839) (lf 1008901985586118702) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 15973376110) (lf 1794139) (lf 1794139)) (lf 3260685))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 10625756967207516225560) (lf 1035953267949748324) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808193998979228) (lf 1080987063925211232) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16175128777) (lf 7674539165976971395084) (lf 16175128777) (lf 16175128777))) (node (node (lf 14027202697) (lf 3482023) (lf 14027202697) (lf 14027202697)) (node (lf 10920724719606218145800) (lf 8855148809891132719132) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466157489772093634) (lf 9396215820) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2056437) (lf 8117504219226196017166) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 1026927927893983260) (lf 14429642887) (lf 14429642887)) (node (lf 16174686383) (lf 9298239962830412316700) (lf 16174686383) (lf 16174686383)) (node (lf 15101206729) (lf 846773494955343920) (lf 15101206729) (lf 15101206729)) (node (lf 16980549853) (lf 96767761055776) (lf 16980549853) (lf 16980549853))) (node (node (lf 88521223397525) (lf 1080971124630487086) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639529) (lf 954868685662224448) (lf 8120639529) (lf 8120639529)) (node (lf 51133398294557) (lf 6936615357632695353352) (lf 51133398294557) (lf 51133398294557)) (lf 3408153)))) (node (node (node (node (lf 286727) (lf 3424553) (lf 286727) (lf 286727)) (node (lf 6936696433977169445004) (lf 1026922978950807610) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 1144052855360962684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555735073) (lf 8781343808202534502408) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1155211) (lf 3293521) (lf 1155211) (lf 1155211)) (node (lf 319523) (lf 5829873772398985314328) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 1112473779482869768) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 7674737324360576057356) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992653) (lf 1026915283510263836) (lf 12684992653) (lf 12684992653)) (node (lf 1646729) (lf 16577052686) (lf 1646729) (lf 1646729)) (node (lf 7852564533) (lf 7305703368091958116372) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268876937) (lf 1080971123556745246) (lf 10268876937) (lf 10268876937)) (node (lf 11363716799950966136882) (lf 837764099965665320) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916693) (lf 936857582130823238) (lf 14295916693) (lf 14295916693)) (node (lf 16980517089) (lf 8781541988576371720240) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 10551816850382935736334) (lf 1144021520621748288) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11658900736126696767516) (lf 9297996781644673400884) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6913024035) (lf 108860778528776) (lf 6913024035) (lf 6913024035))) (node (node (lf 25840603750407) (lf 3277149) (lf 25840603750407) (lf 25840603750407)) (node (lf 15369347205) (lf 8264898033328603856920) (lf 15369347205) (lf 15369347205)) (node (lf 12953575601) (lf 12013600776) (lf 12953575601) (lf 12953575601)) (node (lf 8855513644349823500462) (lf 8117234003248553295886) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339658901) (lf 900827138058944536) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122137102) (lf 7084360458003596869660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925259) (lf 1071955127537877012) (lf 1925259) (lf 1925259)) (node (lf 2023639) (lf 6493974574551758274586) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 1080971124227833896) (lf 102815008792731) (lf 102815008792731)) (node (lf 516135) (lf 8265042157312772997160) (lf 516135) (lf 516135)) (node (lf 15101255833) (lf 13960110160) (lf 15101255833) (lf 15101255833)) (node (lf 3326211) (lf 120959567364166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3195197) (lf 1543577607) (lf 1543577607)) (node (lf 35736342749213) (lf 1144030866671910996) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557073053) (lf 8855337980866691924032) (lf 106115557073053) (lf 106115557073053)) (node (lf 13208400242012120989734) (lf 5682263784414951669772) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 14026924169) (lf 3195245) (lf 14026924169) (lf 14026924169)) (node (lf 15503532199) (lf 8265006119719660945432) (lf 15503532199) (lf 15503532199)) (node (lf 178126521434116) (lf 1112477078286237708) (lf 178126521434116) (lf 178126521434116)) (node (lf 1974481) (lf 7305703364793423233038) (lf 1974481) (lf 1974481))) (node (node (lf 2080563219) (lf 878297595318222876) (lf 2080563219) (lf 2080563219)) (node (lf 62125695688745) (lf 8855337961075482624028) (lf 62125695688745) (lf 62125695688745)) (node (lf 13893165199) (lf 891811143248035872) (lf 13893165199) (lf 13893165199)) (node (lf 16846250171) (lf 8117459189826991996954) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069837) (lf 131954482970736) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023591) (lf 1135002775152721966) (lf 2023591) (lf 2023591)) (node (lf 6107586587) (lf 5460866824533992112136) (lf 6107586587) (lf 6107586587)) (lf 3211535))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 10805829785) (lf 125353654681700) (lf 10805829785) (lf 10805829785)) (node (lf 4362592287) (lf 135798813253640) (lf 4362592287) (lf 4362592287)) (node (lf 16175112361) (lf 6493974566855176880140) (lf 16175112361) (lf 16175112361))) (node (node (lf 936845489046913160) (lf 3424627) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 11342766217) (lf 6862945485923151052828) (lf 11342766217) (lf 11342766217)) (node (lf 8486466157489704943750) (lf 666610813599121422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056439) (lf 8781641049076476379150) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686381) (lf 7379454321087469649950) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 11811577904) (lf 1728595) (lf 1728595)) (node (lf 1139548161054572732) (lf 103364830920736) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86322065875085) (lf 878307492533633076) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622745) (lf 105564659974208) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 78074452492296) (lf 68725987057693) (lf 68725987057693)) (lf 3162395)))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 8117414155484147122316) (lf 1135014320964337722) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222026805) (lf 837765196256067630) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585320401323032608) (lf 8781370829800298774536) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 147336437276676) (lf 3490133) (lf 147336437276676) (lf 147336437276676)) (node (lf 11611218083) (lf 7379400274593406222360) (lf 11611218083) (lf 11611218083)) (node (lf 35738356260913) (lf 846775145363636232) (lf 35738356260913) (lf 35738356260913)) (node (lf 69826438291503) (lf 8117504218126684389388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 1135001674567352348) (lf 4228259887) (lf 4228259887)) (node (lf 1679555) (lf 846775146168942612) (lf 1679555) (lf 1679555)) (node (lf 16980549813) (lf 8117414150532183326740) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 94569275416616) (lf 12416393353) (lf 12416393353)) (node (lf 12685090997) (lf 963864889532268584) (lf 12685090997) (lf 12685090997)) (node (lf 16443416725) (lf 990900777659367494) (lf 16443416725) (lf 16443416725)) (node (lf 139654890127584) (lf 8781641067768174051376) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 73733) (lf 3522869) (lf 73733) (lf 73733)) (node (lf 88521357582479) (lf 1026930679290298440) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187757) (lf 8855337974269622157364) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504007331) (lf 8781587002582412951560) (lf 15504007331) (lf 15504007331))) (node (node (lf 1216014783430770703) (lf 3375457) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1026915284316078212) (lf 900814493675225112) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 12953559217) (lf 1112519958971924488) (lf 12953559217) (lf 12953559217)) (node (lf 1974385) (lf 6936669404126758780942) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 1026927927625547800) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458762415) (lf 8264979100320919928860) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738445) (lf 846775146571595802) (lf 14832738445) (lf 14832738445)) (node (lf 2056315) (lf 8117288053041151606810) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539944263818) (lf 95669055479854) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515699) (lf 8855446054063609479208) (lf 1515699) (lf 1515699)) (node (lf 14295834777) (lf 1071971072536854608) (lf 14295834777) (lf 14295834777)) (node (lf 3178761) (lf 8781641085360360095824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 53330676293663) (lf 1135024766928781398) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971885) (lf 8855446071655795523656) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040911015) (lf 7305577262904345001996) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805682313) (lf 3342701) (lf 10805682313) (lf 10805682313)) (node (lf 15503515783) (lf 1008889887468552216) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 891789700019830796) (lf 1630279) (lf 1630279)) (node (lf 974965) (lf 8781442890692871716878) (lf 974965) (lf 974965))) (node (node (lf 84023517438318590189256710) (lf 878307490923020316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1369155862660497448) (lf 954848890963263516) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 62128917192777) (lf 990879886938439712) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389615677) (lf 114359544709146) (lf 8389615677) (lf 8389615677))) (node (node (lf 51129505521685) (lf 878300895061114926) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543157) (lf 864793394579767354) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 7674476113383164837896) (lf 16846135515) (lf 16846135515)) (lf 3326223))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 123708011454623) (lf 1144039659006836836) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 630578718045208584) (lf 8523341883) (lf 8523341883)) (node (lf 131956832239784) (lf 8117288045344570212364) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 1515689) (lf 8264898035527627112476) (lf 1515689) (lf 1515689)) (node (lf 44535120453641) (lf 693632411363393550) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859795) (lf 6936669407425293664276) (lf 1859795) (lf 1859795))) (node (node (lf 31337759285257) (lf 107213927727134) (lf 31337759285257) (lf 31337759285257)) (node (lf 8855301943827497320616) (lf 864785697058848798) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150867) (lf 1071953475719815216) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884832141374) (lf 108862389141536) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 121506572230797) (lf 1026919680415924276) (lf 121506572230797) (lf 121506572230797)) (node (lf 864792845361676440) (lf 109962706485320) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12839492372788973043740) (lf 6936642379230459625480) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3293467)))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 18144022454287) (lf 963877535526600768) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 900815591039369262) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305041) (lf 96766150443016) (lf 15101305041) (lf 15101305041))) (node (node (lf 10537246853) (lf 3424599) (lf 10537246853) (lf 10537246853)) (node (lf 15369412771) (lf 774706007527112728) (lf 15369412771) (lf 15369412771)) (node (lf 11806208975238779568160) (lf 1112497968739041288) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13503584177088541343790) (lf 8781641047976964751372) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 83418980840616371454885892) (lf 3506559) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 61026184060967) (lf 7084333436405832597532) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695939) (lf 936847138716516372) (lf 1695939) (lf 1695939)) (node (lf 1135041811574325428) (lf 8117459186528457113620) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 50029859676187) (lf 878304193193394216) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058197) (lf 1144008874627416104) (lf 12685058197) (lf 12685058197)) (node (lf 1540295949585891350) (lf 13288529990) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139654084690112) (lf 108864268189756) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 9463472261) (lf 9463472261)) (node (lf 7010483411371519295630) (lf 1135017070347386952) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399665309) (lf 864793391090106426) (lf 103916399665309) (lf 103916399665309)) (node (lf 958565) (lf 5460875833932270125068) (lf 958565) (lf 958565))) (node (node (lf 11745353871) (lf 3228003) (lf 11745353871) (lf 11745353871)) (node (lf 1368103) (lf 1135001674298916888) (lf 1368103) (lf 1368103)) (node (lf 12953460897) (lf 666609718650896396) (lf 12953460897) (lf 12953460897)) (node (lf 7583965233) (lf 84671925010446) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957885309074) (lf 1135014318682636312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855780697969049742) (lf 9371783744745506291740) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465167) (lf 990890334647713818) (lf 5436465167) (lf 5436465167)) (node (lf 8523833435) (lf 7305703371390492999706) (lf 8523833435) (lf 8523833435))) (node (node (lf 18143888236565) (lf 107215270019136) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023609) (lf 864786797510000686) (lf 2023609) (lf 2023609)) (node (lf 123159665344664) (lf 1071977664975962163) (lf 123159665344664) (lf 123159665344664)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 53330676293657) (lf 1080987068958376032) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697964) (lf 9298239993616737894484) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870067985174806694) (lf 5903651734897633214476) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071629) (lf 3309935) (lf 14027071629) (lf 14027071629)) (node (lf 31339370061833) (lf 6420178592157042720796) (lf 31339370061833) (lf 31339370061833)) (node (lf 12027736546106405347334) (lf 990890333708189708) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1007699) (lf 7674737325460087685134) (lf 1007699) (lf 1007699))) (node (node (lf 10671546515) (lf 954870333855924252) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 1008892086491807772) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513271053890756680) (lf 16577200160) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 14020088513050675216444) (lf 130852219371546) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 33537050976269) (lf 954870335063883822) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543145) (lf 102266125090874) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 5460875831733246869512) (lf 1810525) (lf 1810525)) (lf 3277077))) (node (node (node (lf 9740205152083657170948) (lf 3195211) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12953329821) (lf 1135033563021803622) (lf 12953329821) (lf 12953329821)) (node (lf 12953575611) (lf 639585921863368712) (lf 12953575611) (lf 12953575611)) (node (lf 131956697792680) (lf 7305703363693911605260) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 12416524425) (lf 9371702679952213475356) (lf 12416524425) (lf 12416524425)) (node (lf 14027399367) (lf 806232303759261710) (lf 14027399367) (lf 14027399367)) (node (lf 8389599349) (lf 8781343814799604269076) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929301) (lf 878307491057238046) (lf 88520954929301) (lf 88520954929301)) (node (lf 417827) (lf 8855247890182446678046) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 990895278289027123) (lf 1744981) (lf 1744981)) (node (lf 17114718399) (lf 120957017227296) (lf 17114718399) (lf 17114718399))) (node (node (lf 121506840682645) (lf 107214464286772) (lf 121506840682645) (lf 121506840682645)) (node (lf 8254890043) (lf 1144030865128407124) (lf 8254890043) (lf 8254890043)) (node (lf 139103053717661) (lf 8781316786604770230280) (lf 139103053717661) (lf 139103053717661)) (lf 3490079))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 155653) (lf 155653)) (node (lf 121506572181645) (lf 954870335869190202) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001394393243) (lf 1135039059036438640) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 7674539163777948139528) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 13490135177) (lf 3178833) (lf 13490135177) (lf 13490135177)) (node (lf 15101075617) (lf 138551552344184) (lf 15101075617) (lf 15101075617)) (node (lf 12819325087) (lf 1112470480947937288) (lf 12819325087) (lf 12819325087)) (node (lf 24428642416) (lf 8117414146134136815628) (lf 24428642416) (lf 24428642416))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 900814493943660572) (lf 12685025453) (lf 12685025453)) (node (lf 1712329) (lf 1112497969141694478) (lf 1712329) (lf 1712329)) (node (lf 8389566549) (lf 8117288049742616723476) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349909) (lf 1026927928028200990) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466515) (lf 8855446048566051340318) (lf 1466515) (lf 1466515)) (node (lf 7852433429) (lf 16577429564) (lf 7852433429) (lf 7852433429)) (node (lf 17114734817) (lf 7674737344151785357360) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1597579) (lf 3244337) (lf 1597579) (lf 1597579)) (node (lf 10551816850933027127318) (lf 1080971125838446656) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570810909) (lf 1008901982096457774) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843361) (lf 8781496930589865377800) (lf 1843361) (lf 1843361))) (node (node (lf 112711552966797) (lf 3490139) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369314437) (lf 8855148807692109463576) (lf 15369314437) (lf 15369314437)) (node (lf 106115691421857) (lf 990866692798906376) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203773452463) (lf 6936642382528994508814) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 878300893584719896) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468943) (lf 783712105122873372) (lf 7449468943) (lf 7449468943)) (node (lf 1925315) (lf 12013699092) (lf 1925315) (lf 1925315)) (node (lf 974935) (lf 120956211920916) (lf 974935) (lf 974935))) (node (node (lf 10404368998033204142098) (lf 1008913530189774888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 466983) (lf 7379535391378320605224) (lf 466983) (lf 466983)) (node (lf 14430150857) (lf 990906279244038224) (lf 14430150857) (lf 14430150857)) (node (lf 3252619) (lf 8117504250012521594950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1220741) (lf 3440955) (lf 1220741) (lf 1220741)) (node (lf 855771350710796430) (lf 1080980471888609364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557138605) (lf 7822320312737077985344) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029808136231) (lf 8117206980551277395980) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026924173) (lf 3457383) (lf 14026924173) (lf 14026924173)) (node (lf 11342766243) (lf 8855247886883911794712) (lf 11342766243) (lf 11342766243)) (node (lf 6778691657) (lf 1112473779751305228) (lf 6778691657) (lf 6778691657)) (node (lf 16175194321) (lf 8117288046444081840142) (lf 16175194321) (lf 16175194321))) (node (node (lf 1677910035) (lf 94568470110236) (lf 1677910035) (lf 1677910035)) (node (lf 1071961176664227982) (lf 8855301932278463594524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730831) (lf 846764694902824992) (lf 16040730831) (lf 16040730831)) (node (lf 16980599003) (lf 8117414153830718210074) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025429) (lf 125355869429860) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564823) (lf 1026916384095633454) (lf 1564823) (lf 1564823)) (node (lf 6241869907) (lf 15972884590) (lf 6241869907) (lf 6241869907)) (lf 3293453))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 10625756967207516209176) (lf 1035953271707844708) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 1135033558257041510) (lf 1564735) (lf 1564735)) (node (lf 16175128745) (lf 8117261023746805940236) (lf 16175128745) (lf 16175128745))) (node (node (lf 14027202721) (lf 3506545) (lf 14027202721) (lf 14027202721)) (node (lf 1333096279248805896) (lf 9297870667660967264284) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 7896134315035445444742) (lf 16577036300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007267) (lf 114358739402766) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 1080971123422527516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 9372026939125384740892) (lf 106114751766697) (lf 106114751766697)) (node (lf 16174948553) (lf 936845484885434416) (lf 16174948553) (lf 16174948553)) (node (lf 16980549821) (lf 8781442900588476366880) (lf 16980549821) (lf 16980549821))) (node (node (lf 88521223397517) (lf 107214061633582) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639513) (lf 963875884916981824) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 7305550239107557474312) (lf 68725718605853) (lf 68725718605853)) (lf 3473689)))) (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (node (lf 8117288054694580748428) (lf 1026927929907249210) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1126003273486450842) (lf 7379508373079091216430) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 193520556802128) (lf 7674566185375712411656) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1171595) (lf 3342673) (lf 1171595) (lf 1171595)) (node (lf 811043) (lf 6198808653873847435288) (lf 811043) (lf 811043)) (node (lf 17114325151) (lf 720650710592782344) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574823) (lf 8117459182130410602508) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (node (lf 103365905588364) (lf 1035922482765021212) (lf 103365905588364) (lf 103365905588364)) (node (lf 745551) (lf 1071955127135223822) (lf 745551) (lf 745551)) (node (lf 7852433461) (lf 8117360107336654782484) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 107212987891742) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025198314593337364) (lf 864785697729937448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 1112503470458011718) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980517057) (lf 8117504237917893689392) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357615255) (lf 954873085252239432) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900734477227950108) (lf 7379562419573154644020) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1594330349893869602) (lf 8781541966586139164680) (lf 1594330349893869602) (lf 1594330349893869602))) (node (node (lf 1215997190170861574) (lf 3293533) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 15369412741) (lf 783720903363379224) (lf 15369412741) (lf 15369412741)) (node (lf 12953575585) (lf 9127780360) (lf 12953575585) (lf 12953575585)) (node (lf 9372026984762365821102) (lf 81373390077966) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108525703317) (lf 954870333587488792) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524477583) (lf 8855247889082935050268) (lf 97318524477583) (lf 97318524477583)) (node (lf 8634058124478226382986) (lf 792718200235491354) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 206716307161204) (lf 6936696432321592819738) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 102815008776339) (lf 107213658980392) (lf 102815008776339) (lf 102815008776339)) (node (lf 516119) (lf 8855337967672552390696) (lf 516119) (lf 516119)) (node (lf 14430052505) (lf 13959618640) (lf 14430052505) (lf 14430052505)) (node (lf 3514795) (lf 8781641079862801956934) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (node (lf 53328528793629) (lf 1008923977362178134) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472877) (lf 900825486644019264) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040911075) (lf 5903624713299868942348) (lf 16040911075) (lf 16040911075))) (node (node (lf 11879587983) (lf 3244397) (lf 11879587983) (lf 11879587983)) (node (lf 11745419427) (lf 8265042148516679974936) (lf 11745419427) (lf 11745419427)) (node (lf 178127595175940) (lf 1112485874379390988) (lf 178127595175940) (lf 178127595175940)) (node (lf 1974449) (lf 7674638246268285353998) (lf 1974449) (lf 1974449))) (node (node (lf 5838659603) (lf 878300893853155356) (lf 5838659603) (lf 5838659603)) (node (lf 62126769446959) (lf 8265096193911231774748) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714383) (lf 936847139521822752) (lf 16040714383) (lf 16040714383)) (node (lf 9372081034554964132026) (lf 108861986488346) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569883) (lf 13087637624) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023575) (lf 837768498280611892) (lf 2023575) (lf 2023575)) (node (lf 8255135771) (lf 5903588682303826657288) (lf 8255135771) (lf 8255135771)) (lf 3244303))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106113677910169) (lf 125357412778084) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 98416626425882) (lf 8523358271) (lf 8523358271)) (node (lf 15369576617) (lf 6936696424625011425292) (lf 15369576617) (lf 15369576617))) (node (node (lf 936845490254889100) (lf 3473779) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 11879653513) (lf 7084306414808068325404) (lf 11879653513) (lf 11879653513)) (node (lf 1646665) (lf 806225706689396750) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 130851414065166) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768329) (lf 1144021518205829148) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460905) (lf 8264898036627138740254) (lf 12953460905) (lf 12953460905)) (node (lf 5839167571) (lf 12013928496) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 8781496943784004911136) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 900827139937992756) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526441) (lf 1135012670757371968) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 8781289765007005958152) (lf 68725718556701) (lf 68725718556701)) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 8117414157133615890572) (lf 1144021520219095098) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222026781) (lf 7379562416274619760686) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305041) (lf 7305703361494888349704) (lf 15101305041) (lf 15101305041))) (node (node (lf 17985282052) (lf 3539285) (lf 17985282052) (lf 17985282052)) (node (lf 15369314467) (lf 8264843990133075312664) (lf 15369314467) (lf 15369314467)) (node (lf 35738222010417) (lf 1112492471180820488) (lf 35738222010417) (lf 35738222010417)) (node (lf 13503584177088541540430) (lf 114358605185036) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719375) (lf 1144008873822109724) (lf 3288719375) (lf 3288719375)) (node (lf 1794253) (lf 846758101792555028) (lf 1794253) (lf 1794253)) (node (lf 16443547861) (lf 103364025614356) (lf 16443547861) (lf 16443547861))) (node (node (lf 6789122479188201341064) (lf 107213927809064) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 1026915284315570216) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 1112510067527876678) (lf 134705007206549) (lf 134705007206549)) (node (lf 139654890127552) (lf 130853695766576) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 105014166282383) (lf 1035937878545055816) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187741) (lf 8855446060660679245876) (lf 106115557187741) (lf 106115557187741)) (node (lf 8634112179769926238370) (lf 120955406614536) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9961593105864873598982) (lf 3440993) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1026919682362589316) (lf 954857689203769368) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 12953559201) (lf 806222408020246540) (lf 12953559201) (lf 12953559201)) (node (lf 7584211025) (lf 7305604285601620901902) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136348821) (lf 1035935126880305176) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403519221903) (lf 8412553052910864777244) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 891811142845382682) (lf 1695823) (lf 1695823)) (node (lf 8523849851) (lf 87971265249306) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618171440365453450) (lf 107214062059566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564857) (lf 9298194933431208296488) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 1071971068510322768) (lf 15101141145) (lf 15101141145)) (node (lf 3211529) (lf 130855843250256) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 35736342732825) (lf 1026943869671735392) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971869) (lf 1080973869785677896) (lf 139100905971869) (lf 139100905971869)) (node (lf 15503777959) (lf 7674512144379207122956) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879424137) (lf 3162479) (lf 11879424137) (lf 11879424137)) (node (lf 8486285992611741450374) (lf 1080947481506611224) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 1112497969007476748) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007733) (lf 8117414147233648443406) (lf 1007733) (lf 1007733))) (node (node (lf 10268893331) (lf 900805696709787676) (lf 10268893331) (lf 10268893331)) (node (lf 1369155863667154990) (lf 9298113862040845713436) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1513262256791076936) (lf 10737836064) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566557) (lf 8781587012478017601562) (lf 8389566557) (lf 8389566557))) (node (node (lf 33537319477261) (lf 878304193596047406) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639465) (lf 900822191598796858) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 8117197971152999383048) (lf 14832853147) (lf 14832853147)) (lf 3178773))) (node (node (node (lf 9740205143286557491204) (lf 3490121) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10805813401) (lf 1144039662764933220) (lf 10805813401) (lf 10805813401)) (node (lf 4228243487) (lf 806221308240166920) (lf 4228243487) (lf 4228243487)) (node (lf 1080990369708572840) (lf 87970325725196) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 1384585) (lf 8855193845887406506012) (lf 1384585) (lf 1384585)) (node (lf 5436416009) (lf 806229005224329230) (lf 5436416009) (lf 5436416009)) (node (lf 1728691) (lf 7674539170375017906196) (lf 1728691) (lf 1728691))) (node (node (lf 31338296188937) (lf 878297595452440606) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466419) (lf 1080958479173025822) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1112519961656279088) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 8781541979780278698016) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121508719730843) (lf 1026927929504596020) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 1035944474071318612) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 7674512142180183867400) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 1335431) (lf 1335431)) (node (lf 18144022421519) (lf 1008913531800387648) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860061) (lf 9371846805035894243374) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890896033) (lf 8781442887394336833544) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11610988677) (lf 3473751) (lf 11610988677) (lf 11610988677)) (node (lf 12148121769) (lf 6641539518842936737816) (lf 12148121769) (lf 12148121769)) (node (lf 11806208975238779502624) (lf 936847137911209992) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 140203907735783) (lf 130851279847436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980840616371656237060) (lf 878287699444989976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 61027123601455) (lf 7379481341585722294300) (lf 61027123601455) (lf 61027123601455)) (node (lf 1794255) (lf 936830094340128788) (lf 1794255) (lf 1794255)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 878307491728326696) (lf 50031738724379) (lf 50031738724379)) (node (lf 134702859460757) (lf 7379481348182792060968) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134471) (lf 16577511494) (lf 14430134471) (lf 14430134471)) (node (lf 138554573062336) (lf 114361826410556) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 10000343173) (lf 10000343173)) (node (lf 720663361889681550) (lf 1144024269602144328) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139100906021045) (lf 8855337977568157040698) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 5682236762817187397644) (lf 1876195) (lf 1876195))) (node (node (lf 7600842271574514024582) (lf 3309923) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3154452519) (lf 6641611576436974796824) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 1112470481216372748) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1657386792661942320) (lf 8781343811501069385742) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7822230218758660702340) (lf 1144021517937393688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071961176731410598) (lf 7379562406379015110684) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 12013748250) (lf 7449731143) (lf 7449731143)) (node (lf 8523833403) (lf 8117360110635189665818) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888236557) (lf 109964250415176) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 900815594529030190) (lf 1564851) (lf 1564851)) (node (lf 117661972889752) (lf 1071977669606621276) (lf 117661972889752) (lf 117661972889752)) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 10625612834976808796184) (lf 123158389522528) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697948) (lf 9372026969911710318676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16175128805) (lf 6493947545257412608012) (lf 16175128805) (lf 16175128805))) (node (node (lf 14027202701) (lf 3342703) (lf 14027202701) (lf 14027202701)) (node (lf 1333096279248805926) (lf 6862900449926877265948) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 12027736550504451858438) (lf 1112510063635562508) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811091) (lf 8117459183229922230286) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 1008892087766876188) (lf 14429642899) (lf 14429642899)) (node (lf 11879702697) (lf 9371954881531346681884) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 1071944679626792992) (lf 14027432137) (lf 14027432137)) (node (lf 16980599005) (lf 6936768493214165762080) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237020685) (lf 1008913530592428078) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543129) (lf 1135009372222488634) (lf 4362543129) (lf 4362543129)) (node (lf 53332555817045) (lf 5682236760618164142088) (lf 53332555817045) (lf 53332555817045)) (lf 3326229))) (node (node (node (lf 10268778631) (lf 3244363) (lf 10268778631) (lf 10268778631)) (node (lf 15100813469) (lf 131950724448368) (lf 15100813469) (lf 15100813469)) (node (lf 12953575599) (lf 1112467182413004808) (lf 12953575599) (lf 12953575599)) (node (lf 16040943843) (lf 8117360102938608271372) (lf 16040943843) (lf 16040943843))) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (node (lf 19998818338) (lf 783720903631814684) (lf 19998818338) (lf 19998818338)) (node (lf 114912455614601) (lf 720654013691068430) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121131109) (lf 6493974571253223391252) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 900827138461597726) (lf 10268893333) (lf 10268893333)) (node (lf 417811) (lf 7379562407478526738462) (lf 417811) (lf 417811)) (node (lf 6241820755) (lf 990895280101228604) (lf 6241820755) (lf 6241820755)) (node (lf 1148555360443678910) (lf 8781641058972081029152) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 103914654638221) (lf 1135014320561684532) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228341787) (lf 1080981569856733270) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976811344076) (lf 5903651732698609958920) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3522847))))) (node (node (node (node (node (lf 286725) (lf 3375401) (lf 286725) (lf 286725)) (node (lf 121508719730837) (lf 963877535123947578) (lf 121508719730837) (lf 121508719730837)) (node (lf 855787295844221082) (lf 1144046258291196016) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976408625308) (lf 8117261021547782684680) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 13490266249) (lf 3211601) (lf 13490266249) (lf 13490266249)) (node (lf 8265006124671624773784) (lf 139651063988344) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325179) (lf 693629112828510216) (lf 17114325179) (lf 17114325179)) (node (lf 24428642404) (lf 103363488743436) (lf 24428642404) (lf 24428642404))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 11879686285) (lf 954857689472204828) (lf 11879686285) (lf 11879686285)) (node (lf 14027399305) (lf 936847138313863182) (lf 14027399305) (lf 14027399305)) (node (lf 8389566517) (lf 87970862596116) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 1035935127282958366) (lf 10805780629) (lf 10805780629)) (node (lf 1482805) (lf 1008893186003435550) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 936857579513495603) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114734785) (lf 8117459201921619902512) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 10551816850933027127310) (lf 107215269593152) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 11658630518499585720348) (lf 1135002771931463726) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6913040483) (lf 7674737322161552801800) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046286980775231620) (lf 3178845) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148121733) (lf 711652312061558808) (lf 12148121733) (lf 12148121733)) (node (lf 12953575613) (lf 1112510063367127048) (lf 12953575613) (lf 12953575613)) (node (lf 9372026984762366017742) (lf 7305577264003856629774) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525670547) (lf 878304192119652376) (lf 117108525670547) (lf 117108525670547)) (node (lf 61026049777679) (lf 9297942725255005323292) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925339) (lf 9933086740) (lf 1925339) (lf 1925339)) (node (lf 2089207) (lf 8781641052375011262484) (lf 2089207) (lf 2089207))) (node (node (lf 10404369013426501156891) (lf 1026913083346157608) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 466967) (lf 837761897721184296) (lf 466967) (lf 466967)) (node (lf 14430150809) (lf 1112510068198965328) (lf 14430150809) (lf 14430150809)) (node (lf 3293443) (lf 114362497499206) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 1318945) (lf 116561319755860) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 8265042170506912530496) (lf 106115557138589) (lf 106115557138589)) (node (lf 13208400242012121219110) (lf 78074720927756) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10805698697) (lf 3506535) (lf 10805698697) (lf 10805698697)) (node (lf 11745435815) (lf 7379562404179991855128) (lf 11745435815) (lf 11745435815)) (node (lf 6778593285) (lf 806232303625043980) (lf 6778593285) (lf 6778593285)) (node (lf 16175194289) (lf 87970459942926) (lf 16175194289) (lf 16175194289))) (node (node (lf 2080579607) (lf 107213927710748) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 864776898415689756) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 846764698862321696) (lf 14027448463) (lf 14027448463)) (node (lf 16980598971) (lf 103364428267546) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069845) (lf 125357413204068) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023615) (lf 1080959579624177710) (lf 2023615) (lf 2023615)) (node (lf 8255152219) (lf 16577839214) (lf 8255152219) (lf 8255152219)) (lf 3326221))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 10805829789) (lf 1080989264223535204) (lf 10805829789) (lf 10805829789)) (node (lf 4362592315) (lf 1135039055815180400) (lf 4362592315) (lf 4362592315)) (node (lf 15503794345) (lf 84671790792716) (lf 15503794345) (lf 15503794345))) (node (node (lf 792721504878035080) (lf 3359091) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1384615) (lf 774711505353768988) (lf 1384615) (lf 1384615)) (node (lf 8486430125394151096454) (lf 1071955127001006092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007251) (lf 8781587005880947834894) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 85771236081692) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 1134992876326813724) (lf 11879686313) (lf 11879686313)) (node (lf 16175079633) (lf 936845487502917680) (lf 16175079633) (lf 16175079633)) (node (lf 16980353213) (lf 7305757417884556427296) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914654638235) (lf 1135014320159031342) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 1035933478955040832) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 7674485120582419595272) (lf 68725987057749) (lf 68725987057749)) (lf 3490073)))) (node (node (node (node (lf 1161947396767268868) (lf 3506473) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 8117414157133615939732) (lf 1080971125435793466) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1126004372998078618) (lf 8264952088618760306734) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520556802080) (lf 8117288043145546956808) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 1269899) (lf 3391829) (lf 1269899) (lf 1269899)) (node (lf 1368227) (lf 774704908015468568) (lf 1368227) (lf 1368227)) (node (lf 9371810785588751483038) (lf 1112477078017802248) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129856897071) (lf 108861046964236) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 1080958479038808092) (lf 1433647) (lf 1433647)) (node (lf 22146662478) (lf 806229005626982420) (lf 22146662478) (lf 22146662478)) (node (lf 16980549861) (lf 96766955749396) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780617) (lf 1135014319085289502) (lf 10805780617) (lf 10805780617)) (node (lf 11363716797751741530132) (lf 900814494748966952) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16443482325) (lf 990900775847247923) (lf 16443482325) (lf 16443482325)) (node (lf 16980385985) (lf 114361021104176) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 88521357615247) (lf 963880284506996808) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658900736126696718364) (lf 7822284277342989189172) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15504023779) (lf 8117504215927661133832) (lf 15504023779) (lf 15504023779))) (node (node (lf 1216014782356905990) (lf 3342685) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 810742502202294404) (lf 810742501127651352) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 106115557171361) (lf 16577003528) (lf 106115557171361) (lf 106115557171361)) (node (lf 9372026984762097385646) (lf 8781316789903305113614) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516071190661) (lf 1008913529116033048) (lf 99516071190661) (lf 99516071190661)) (node (lf 131403519221927) (lf 9297969746852769595420) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832771277) (lf 792718204798894106) (lf 14832771277) (lf 14832771277)) (node (lf 1693419988264583224) (lf 7305631313796454940698) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6862900449933387776138) (lf 1135014319756378152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 319511) (lf 9298059825442386935848) (lf 319511) (lf 319511)) (node (lf 15101239497) (lf 16577593424) (lf 15101239497) (lf 15101239497)) (node (lf 3547567) (lf 130855172161606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3309885) (lf 4764803079) (lf 4764803079)) (node (lf 35736342749209) (lf 1080981571400237142) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472861) (lf 9298059838636526469184) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504007367) (lf 6493920523659648335884) (lf 15504007367) (lf 15504007367))) (node (node (lf 14027071631) (lf 3260781) (lf 14027071631) (lf 14027071631)) (node (lf 15503515811) (lf 8855337958876459368472) (lf 15503515811) (lf 15503515811)) (node (lf 1459221260487163908) (lf 846775145632071692) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16174948529) (lf 8117360104038119899150) (lf 16174948529) (lf 16174948529))) (node (node (lf 2080563207) (lf 837755301926486044) (lf 2080563207) (lf 2080563207)) (node (lf 62126769446953) (lf 8412670146501176623132) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 1112503467907874848) (lf 1712209) (lf 1712209)) (node (lf 2072701) (lf 8781541976481743814682) (lf 2072701) (lf 2072701))) (node (node (lf 18143888187405) (lf 138551552737404) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361316282518) (lf 1080962878159061044) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12765696388745191374874) (lf 6493884492663606050824) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3260687))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 12953329823) (lf 1135032459752079460) (lf 12953329823) (lf 12953329823)) (node (lf 4228341807) (lf 114361222750288) (lf 4228341807) (lf 4228341807)) (node (lf 16174882985) (lf 7305631306099873546252) (lf 16174882985) (lf 16174882985))) (node (node (lf 936845490254889096) (lf 3506547) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 1450153) (lf 7379454319987958022172) (lf 1450153) (lf 1450153)) (node (lf 5436416071) (lf 666610818162524174) (lf 5436416071) (lf 5436416071)) (node (lf 2056403) (lf 5903651739295679725588) (lf 2056403) (lf 2056403))) (node (node (lf 18143619751945) (lf 878294296917508126) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686377) (lf 783720903766032414) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 11812134960) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884832141422) (lf 7674737335355692335136) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 121506572230805) (lf 954870335466537012) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526425) (lf 1144019870012129344) (lf 12953526425) (lf 12953526425)) (node (lf 12839366271999406669852) (lf 5682263782215928414216) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 8412616113201252728878) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843421) (lf 7674638242969750470664) (lf 1843421) (lf 1843421))) (node (node (lf 17985404941) (lf 3359063) (lf 17985404941) (lf 17985404941)) (node (lf 12148121763) (lf 9297861658262689251352) (lf 12148121763) (lf 12148121763)) (node (lf 35738221944865) (lf 891787497708085256) (lf 35738221944865) (lf 35738221944865)) (node (lf 13503584177088541540398) (lf 8781587004781436207116) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 83418980840616371656237074) (lf 3441023) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7449485359) (lf 6641611578635998052380) (lf 7449485359) (lf 7449485359)) (node (lf 1925325) (lf 891811142442729492) (lf 1925325) (lf 1925325)) (node (lf 16443547829) (lf 8781496937186935144468) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 878297596123529256) (lf 1269787) (lf 1269787)) (node (lf 12416622741) (lf 1080958479844114472) (lf 12416622741) (lf 12416622741)) (node (lf 1098999269653364884) (lf 13288128563) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139654889996480) (lf 7674737350748855124028) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 106501) (lf 3408183) (lf 106501) (lf 106501)) (node (lf 87421577519247) (lf 1080973874818842696) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472891) (lf 7379562422871689527354) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 8781641045777941495816) (lf 1876069) (lf 1876069))) (node (node (lf 10671480967) (lf 3490145) (lf 10671480967) (lf 10671480967)) (node (lf 1026919682631024772) (lf 1080958478770372632) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 12953526449) (lf 666609714087493644) (lf 12953526449) (lf 12953526449)) (node (lf 7584210993) (lf 7674539167076483022862) (lf 7584210993) (lf 7584210993))) (node (node (lf 6641530511650192507012) (lf 1080971123154092056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403384938639) (lf 8855274910680699322396) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465223) (lf 1112497969947000858) (lf 5436465223) (lf 5436465223)) (node (lf 8389615707) (lf 8781370839695903424538) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618172539877081226) (lf 107214464712756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515687) (lf 1080956277599633448) (lf 1515687) (lf 1515687)) (node (lf 123159665344712) (lf 14764703795) (lf 123159665344712) (lf 123159665344712)) (node (lf 3227913) (lf 130856648556636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 4764917767) (lf 4764917767)) (node (lf 53328528777241) (lf 1026943873429831776) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905906333) (lf 9298239987019668127816) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143526599) (lf 8117234002149041668108) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026907785) (lf 3211631) (lf 14026907785) (lf 14026907785)) (node (lf 1384489) (lf 6198817663272125448220) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854519879) (lf 936847138179645452) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 958547) (lf 103363622961166) (lf 958547) (lf 958547))) (node (node (lf 10671562903) (lf 900827138327379996) (lf 10671562903) (lf 10671562903)) (node (lf 1369155863667154984) (lf 9371900838335818137628) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1513271052884099144) (lf 12013797408) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8389566525) (lf 120956614574106) (lf 8389566525) (lf 8389566525))) (node (node (lf 51129505521677) (lf 878307492130979886) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825639449) (lf 954865387127341114) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 76974940848136) (lf 14698569883) (lf 14698569883)) (lf 3195157))) (node (node (node (lf 9740205152082650513412) (lf 3539273) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106113677893785) (lf 1080990367493259366) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 630578722608611336) (lf 8523341871) (lf 8523341871)) (node (lf 126459139653800) (lf 8781370831999322030092) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 5570207763) (lf 3408249) (lf 5570207763) (lf 5570207763)) (node (lf 12416589993) (lf 756690507358601244) (lf 12416589993) (lf 12416589993)) (node (lf 1477224663142154248) (lf 1112473779885522958) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9224480056518695862450) (lf 8117261028144852451348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428900450345598996) (lf 878300893987373086) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 434227) (lf 783713204634501150) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 891816092325429308) (lf 14430134419) (lf 14430134419)) (node (lf 17114816751) (lf 8117504229121800667168) (lf 17114816751) (lf 17114816751))) (node (node (lf 88521223348365) (lf 1035935128759353396) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228358203) (lf 1080980470345105492) (lf 4228358203) (lf 4228358203)) (node (lf 123709890928797) (lf 8117233999950018412552) (lf 123709890928797) (lf 123709890928797)) (lf 3359007)))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 1597575) (lf 1597575)) (node (lf 34636831121423) (lf 1026926277485690944) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221977629) (lf 9298113871936450363438) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101304993) (lf 7305757404690416893960) (lf 15101304993) (lf 15101304993))) (node (node (lf 11611119757) (lf 3490135) (lf 11611119757) (lf 11611119757)) (node (lf 11611218053) (lf 7084261376612771282968) (lf 11611218053) (lf 11611218053)) (node (lf 11806208975238511067168) (lf 1112503466297262088) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 132507192058031) (lf 5682263785514463297550) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657363) (lf 878288798956634136) (lf 86321931657363) (lf 86321931657363)) (node (lf 61026184060943) (lf 7822203199355556839452) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925327) (lf 1112503467102568468) (lf 1925327) (lf 1925327)) (node (lf 991351) (lf 8117504222524730900500) (lf 991351) (lf 991351))) (node (node (lf 50031738740763) (lf 900827139132686376) (lf 50031738740763) (lf 50031738740763)) (node (lf 16443154581) (lf 8264925063722461151272) (lf 16443154581) (lf 16443154581)) (node (lf 14430036119) (lf 1071965574978715718) (lf 14430036119) (lf 14430036119)) (node (lf 3162371) (lf 120958896275516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122437) (lf 3522871) (lf 1122437) (lf 1122437)) (node (lf 855771900802187414) (lf 1008922877850550356) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399599773) (lf 8855392020763685584954) (lf 103916399599773) (lf 103916399599773)) (node (lf 2007269) (lf 6493893502061884063756) (lf 2007269) (lf 2007269))) (node (node (lf 9597722761) (lf 3359079) (lf 9597722761) (lf 9597722761)) (node (lf 6912548903) (lf 783709906099617816) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 693631311851765772) (lf 1630403) (lf 1630403)) (node (lf 1974511) (lf 6493974567954688507918) (lf 1974511) (lf 1974511))) (node (node (lf 7822230220957683957892) (lf 878288799225069596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1071953480082833550) (lf 7822284264148849655836) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5302181903) (lf 16577151002) (lf 5302181903) (lf 5302181903)) (node (lf 8255135803) (lf 96767358402586) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477275) (lf 116561320181844) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466535) (lf 954858790057574446) (lf 1466535) (lf 1466535)) (node (lf 123159665246360) (lf 1071977665580089436) (lf 123159665246360) (lf 123159665246360)) (lf 3195149))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 10625756950164884652056) (lf 1135030264486920288) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 1135023662652391508) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023753) (lf 6936669403027247153164) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879587977) (lf 3441009) (lf 11879587977) (lf 11879587977)) (node (lf 1333091880732508168) (lf 7084261378811794538524) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12027736550504854511622) (lf 9395658764) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 111830139851395718072385586) (lf 108861181181966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546503) (lf 1008913529384468508) (lf 10671546503) (lf 10671546503)) (node (lf 12953460911) (lf 1026906485001322524) (lf 12953460911) (lf 12953460911)) (node (lf 15101206733) (lf 1071944680231256096) (lf 15101206733) (lf 15101206733)) (node (lf 16980598973) (lf 7305703374689027883040) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384569877) (lf 1026916381881040942) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120705081) (lf 1144016571477246010) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 5903597689503081414664) (lf 68725987057755) (lf 68725987057755)) (lf 3162391))) (node (node (node (lf 110511187370119) (lf 3260747) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953329817) (lf 131954482544752) (lf 12953329817) (lf 12953329817)) (node (lf 12953575583) (lf 666607515064238088) (lf 12953575583) (lf 12953575583)) (node (lf 16846282987) (lf 96766418878476) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 19998916654) (lf 810742501396086812) (lf 19998916654) (lf 19998916654)) (node (lf 1646791) (lf 1112485874513608718) (lf 1646791) (lf 1646791)) (node (lf 8121131093) (lf 6936696429023057936404) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 954870333990141982) (lf 10805780631) (lf 10805780631)) (node (lf 1482931) (lf 8265006123018195828766) (lf 1482931) (lf 1482931)) (node (lf 5704933397) (lf 12616958003) (lf 5704933397) (lf 5704933397)) (node (lf 17114833137) (lf 130852622024736) (lf 17114833137) (lf 17114833137))) (node (node (lf 121506840682637) (lf 1144021519816441908) (lf 121506840682637) (lf 121506840682637)) (node (lf 8254873627) (lf 1080987067414872160) (lf 8254873627) (lf 8254873627)) (node (lf 8265136760400524181660) (lf 6493947543058389352456) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178785))))) (node (node (node (node (node (lf 155655) (lf 3408169) (lf 155655) (lf 155655)) (node (lf 121508719730829) (lf 1008913531397734458) (lf 121508719730829) (lf 121508719730829)) (node (lf 1126004373065261234) (lf 139649520484472) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 84671522357256) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793297612932) (lf 3244369) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1335331) (lf 1144052856904466556) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 806229004821676040) (lf 12819226783) (lf 12819226783)) (node (lf 200119438671972) (lf 8781496932788888633356) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (node (lf 103915728511117) (lf 1008900885000749084) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399305) (lf 12013649934) (lf 14027399305) (lf 14027399305)) (node (lf 7852564565) (lf 8781370836397368541204) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094446217) (lf 1080950781316562974) (lf 101715094446217) (lf 101715094446217)) (node (lf 64325524299797) (lf 783720904437121064) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832804051) (lf 936857586157355078) (lf 14832804051) (lf 14832804051)) (node (lf 17114603713) (lf 108863462883376) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1597587) (lf 3326257) (lf 1597587) (lf 1597587)) (node (lf 10551816850933027094542) (lf 1135014321366990912) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 11658900736126696767540) (lf 8855274923874838855732) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6778806307) (lf 8117459179931387346952) (lf 6778806307) (lf 6778806307))) (node (node (lf 1171471) (lf 3195229) (lf 1171471) (lf 1171471)) (node (lf 15369412781) (lf 774711505085333528) (lf 15369412781) (lf 15369412781)) (node (lf 106115691323553) (lf 9127223304) (lf 106115691323553) (lf 106115691323553)) (node (lf 9372026984762366017710) (lf 7674512145478718750734) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86321931657349) (lf 878307490654584856) (lf 86321931657349) (lf 86321931657349)) (node (lf 61027123585039) (lf 9371729701549977747484) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794187) (lf 16577101844) (lf 1794187) (lf 1794187)) (node (lf 2023655) (lf 130851816718356) (lf 2023655) (lf 2023655))) (node (node (lf 10404369013426366930962) (lf 1026927928699289640) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 417831) (lf 7379562412976084877352) (lf 417831) (lf 417831)) (node (lf 15101255881) (lf 13959299123) (lf 15101255881) (lf 15101255881)) (node (lf 3318163) (lf 8781587036667273412678) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3178813) (lf 1006706695) (lf 1006706695)) (node (lf 18144022470681) (lf 1135023667417153620) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472885) (lf 8412616123096857378880) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208400238163494748198) (lf 8781289767206029213708) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11879440521) (lf 3178861) (lf 11879440521) (lf 11879440521)) (node (lf 11342766215) (lf 7822284261949826400280) (lf 11342766215) (lf 11342766215)) (node (lf 178127595274312) (lf 720652914179440652) (lf 178127595274312) (lf 178127595274312)) (node (lf 132507191877809) (lf 8781370833098833657870) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838675991) (lf 783712106397941788) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622121) (lf 9298023790048298139676) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 891800691847618592) (lf 16040714439) (lf 16040714439)) (node (lf 17114816699) (lf 7674737332057157451802) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537051025421) (lf 131952939196528) (lf 33537051025421) (lf 33537051025421)) (node (lf 1368215) (lf 95669055324206) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 5239505895649074839560) (lf 6241869851) (lf 6241869851)) (lf 3162383))) (node (node (node (lf 13355901063) (lf 3293509) (lf 13355901063) (lf 13355901063)) (node (lf 106113677910173) (lf 1080989267981631588) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 9372081028500401651824) (lf 4362592303) (lf 4362592303)) (node (lf 16175112393) (lf 8781343810401557757964) (lf 16175112393) (lf 16175112393))) (node (node (lf 936836692953890952) (lf 3391859) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 11879653543) (lf 6420223628153316507676) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1112519959240359948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007219) (lf 120955809267726) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768341) (lf 107212853674012) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 1144000075715772444) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906966728) (lf 990888683031461936) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 139104664395965) (lf 8117414157129253093408) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506840682651) (lf 878304193998700596) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622761) (lf 1080969475228827712) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 8117206978352254140424) (lf 53332555767837) (lf 53332555767837)) (lf 3522841)))) (node (node (node (node (lf 1106053) (lf 3522857) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615939724) (lf 107214866939962) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548349) (lf 7084387489496965791790) (lf 1548349) (lf 1548349)) (node (lf 193520556703776) (lf 87970057289736) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 1859747) (lf 7084252369413516525592) (lf 1859747) (lf 1859747)) (node (lf 1581121) (lf 806241099449761800) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 8781541968785162420236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 94568469954588) (lf 3288719399) (lf 3288719399)) (node (lf 1695949) (lf 846758097833058324) (lf 1695949) (lf 1695949)) (node (lf 16980549845) (lf 7305757411287486660628) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416458905) (lf 1144021518340046878) (lf 12416458905) (lf 12416458905)) (node (lf 11363716799950764785684) (lf 954857690277511208) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14832803989) (lf 990900781685899334) (lf 14832803989) (lf 14832803989)) (node (lf 16175079617) (lf 120958090969136) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 1409359877) (lf 1409359877)) (node (lf 105014166282395) (lf 1008916280780783688) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187765) (lf 8412580087702768582708) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772475619) (lf 114358336749576) (lf 15772475619) (lf 15772475619))) (node (node (lf 1216014783430647814) (lf 3318163) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1026919682631073954) (lf 864785696656195608) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 12953559225) (lf 1071955126732570632) (lf 12953559225) (lf 12953559225)) (node (lf 9372022478413690945710) (lf 6493947546356924235790) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108257235077) (lf 1026904287253135384) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015240155279) (lf 7084387479601361141788) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432077) (lf 1112485875318915098) (lf 14027432077) (lf 14027432077)) (node (lf 206716307161144) (lf 7674566195271317061658) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 8043492070650799079562) (lf 1144021519011135528) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 93696104730989123072213014) (lf 9298113868637915480104) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239449) (lf 1071971067906097203) (lf 15101239449) (lf 15101239449)) (node (lf 3383707) (lf 120960238452816) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3326269) (lf 1543626759) (lf 1543626759)) (node (lf 53328528793625) (lf 117660831383638) (lf 53328528793625) (lf 53328528793625)) (node (lf 103915996946589) (lf 9298239982621621616704) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040911047) (lf 6936642381429482881036) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027202703) (lf 3309933) (lf 14027202703) (lf 14027202703)) (node (lf 15503581351) (lf 8855446045267516456984) (lf 15503581351) (lf 15503581351)) (node (lf 178127595274244) (lf 891811141905858572) (lf 178127595274244) (lf 178127595274244)) (node (lf 16174948529) (lf 96766553096206) (lf 16174948529) (lf 16174948529))) (node (node (lf 5838725143) (lf 878304192388087836) (lf 5838725143) (lf 5838725143)) (node (lf 1369129474381430824) (lf 8855392004271011168284) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53331750412361) (lf 990879885126164512) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389615709) (lf 8117504225823265783834) (lf 8389615709) (lf 8389615709))) (node (node (lf 33537319477269) (lf 139651064365182) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515577) (lf 1135006073687605300) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 7305541231908302716936) (lf 14832853203) (lf 14832853203)) (lf 3293455))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 40134926082057) (lf 40134926082057)) (node (lf 15100813471) (lf 1135032463510175844) (lf 15100813471) (lf 15100813471)) (node (lf 4228341791) (lf 2023475) (lf 4228341791) (lf 4228341791)) (node (lf 131956832239816) (lf 7674566187574735667212) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 936845490254872712) (lf 3539315) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 12416524425) (lf 7822176177757792567324) (lf 12416524425) (lf 12416524425)) (node (lf 4899528713) (lf 1112470481350590478) (lf 4899528713) (lf 4899528713)) (node (lf 2056371) (lf 6493947549655459119124) (lf 2056371) (lf 2056371))) (node (node (lf 31338296188949) (lf 94568604327966) (lf 31338296188949) (lf 31338296188949)) (node (lf 16174817457) (lf 837764099294576670) (lf 16174817457) (lf 16174817457)) (node (lf 6107619411) (lf 16577331248) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529086) (lf 8117459193125526880288) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 103914386186381) (lf 1008913530995081268) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416524441) (lf 1080973873275338824) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861148) (lf 6493920521460625080328) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 18144022454295) (lf 954870336271843392) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504349) (lf 8855337970971087274030) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101304993) (lf 8117360100739585015816) (lf 15101304993) (lf 15101304993))) (node (node (lf 147336437276676) (lf 3408215) (lf 147336437276676) (lf 147336437276676)) (node (lf 15369347235) (lf 6198817661073102192664) (lf 15369347235) (lf 15369347235)) (node (lf 11806208975238779568176) (lf 891811141637423112) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13503521126143398363182) (lf 120955675049996) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 26941189316623) (lf 6862972507520915324956) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679499) (lf 1112497969544347668) (lf 1679499) (lf 1679499)) (node (lf 16443416757) (lf 7674737328758622568468) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 878300894658461736) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443187381) (lf 1135001675372658728) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 13289021510) (lf 1761367) (lf 1761367)) (node (lf 1144052859925168320) (lf 8117459208518689669180) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 172037) (lf 3424567) (lf 172037) (lf 172037)) (node (lf 105014032031887) (lf 109964249989192) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399665325) (lf 8265006138411358617658) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 130851011411976) (lf 827491) (lf 827491))) (node (node (lf 11745222791) (lf 3514795) (lf 11745222791) (lf 11745222791)) (node (lf 1026919682631073924) (lf 94568201519128) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 12953526433) (lf 806225706555179020) (lf 12953526433) (lf 12953526433)) (node (lf 62129856716849) (lf 8117261024846317568014) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822122132367603810436) (lf 107212585238552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131404458745999) (lf 837755300651417628) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449747535) (lf 936847139119169562) (lf 7449747535) (lf 7449747535)) (node (lf 8389615675) (lf 6936768489915630878746) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 107214867365946) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 810743601981456430) (lf 1515671) (lf 1515671)) (node (lf 1008923978503880856) (lf 14765416540) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3260681))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 53330676293661) (lf 1035951072684589152) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084401006900703232156) (lf 1080980466855444564) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143297191) (lf 81373255860236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587981) (lf 3285391) (lf 11879587981) (lf 11879587981)) (node (lf 26940786663433) (lf 774706007795548188) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027664488512367419398) (lf 1112503466565697548) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1007715) (lf 8781496933888400261134) (lf 1007715) (lf 1007715))) (node (node (lf 14429659287) (lf 954848892238331932) (lf 14429659287) (lf 14429659287)) (node (lf 11879702701) (lf 8855446047466539712540) (lf 11879702701) (lf 11879702701)) (node (lf 1513271053890756686) (lf 10738393120) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389369917) (lf 8781641055673546145818) (lf 8389369917) (lf 8389369917))) (node (node (lf 51131384602653) (lf 900827139535339566) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639541) (lf 1080966176693944378) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 8781280757807751200776) (lf 16846119067) (lf 16846119067)) (lf 3227925))) (node (node (node (lf 9740205152083657170950) (lf 3162443) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 123705863938201) (lf 126456924405862) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341855) (lf 806222407751811080) (lf 8523341855) (lf 8523341855)) (node (lf 131956832010408) (lf 6936768482219049484300) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (node (lf 11879653513) (lf 9297915703657241051164) (lf 11879653513) (lf 11879653513)) (node (lf 14027399367) (lf 720654009127665678) (lf 14027399367) (lf 14027399367)) (node (lf 2007157) (lf 84672327663636) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598984) (lf 878304192522305566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 483379) (lf 8264952079822667284510) (lf 483379) (lf 483379)) (node (lf 8043744303020015894674) (lf 1112497972228702268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816703) (lf 114359947362336) (lf 17114816703) (lf 17114816703))) (node (node (lf 103914654638229) (lf 1080971125033140276) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094124059) (lf 116559776251988) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218653) (lf 81372987424776) (lf 139103322218653) (lf 139103322218653)) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 34636696870927) (lf 1026927930309902400) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311925) (lf 9371900848231422787630) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843409) (lf 8117414143935113560072) (lf 1843409) (lf 1843409))) (node (node (lf 13758603405) (lf 3539287) (lf 13758603405) (lf 13758603405)) (node (lf 15369347241) (lf 7379409281792660979736) (lf 15369347241) (lf 15369347241)) (node (lf 11806208974138999439392) (lf 990866690986631176) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 140203907735727) (lf 5903624714399380570126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190675) (lf 107213927677976) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154436111) (lf 8264925057125391384604) (lf 3154436111) (lf 3154436111)) (node (lf 1695883) (lf 990890334245060628) (lf 1695883) (lf 1695883)) (node (lf 1040503) (lf 114359142055956) (lf 1040503) (lf 1040503))) (node (node (lf 50031738707987) (lf 954870334661230632) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424759956) (lf 9297942731852075089960) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 1071965570952183878) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 8781641074365243818044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 855771900802187406) (lf 1026937276360065108) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100906021037) (lf 9298113878533520130106) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 6936615359831718608908) (lf 1892455) (lf 1892455))) (node (node (lf 10805698701) (lf 3408231) (lf 10805698701) (lf 10805698701)) (node (lf 6912532515) (lf 7084360455804573614104) (lf 6912532515) (lf 6912532515)) (node (lf 1728707) (lf 806229005090111500) (lf 1728707) (lf 1728707)) (node (lf 16175194321) (lf 6936696425724523053070) (lf 16175194321) (lf 16175194321))) (node (node (lf 7822230220957885309060) (lf 756690508633669660) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1071961176731410574) (lf 7896071240443822080028) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 1071955127940530202) (lf 7449731087) (lf 7449731087)) (node (lf 17114833147) (lf 8781442897289941483546) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521691) (lf 117660831809622) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466519) (lf 963865989312331822) (lf 1466519) (lf 1466519)) (node (lf 123159531028632) (lf 15972810803) (lf 123159531028632) (lf 123159531028632)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 10625756967207516225564) (lf 1144037463741677664) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 9372081013107238862932) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023721) (lf 7305604284502109274124) (lf 15504023721) (lf 15504023721))) (node (node (lf 14027071625) (lf 3457393) (lf 14027071625) (lf 14027071625)) (node (lf 1333096278779019272) (lf 8264852999531353325596) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 127008023060679) (lf 12013633548) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023669) (lf 8781541969884674048014) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 1026906486276390940) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607919) (lf 1080949680529866780) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948557) (lf 846773490995847216) (lf 16174948557) (lf 16174948557)) (node (lf 139105067049149) (lf 8117360113933724549152) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 1026927929101942830) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825541145) (lf 900825490133680192) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605909) (lf 6493893499862860808200) (lf 68725718605909) (lf 68725718605909)) (lf 3375385))) (node (node (node (lf 10268778629) (lf 3293515) (lf 10268778629) (lf 10268778629)) (node (lf 15100813465) (lf 1135039060579942512) (lf 15100813465) (lf 15100813465)) (node (lf 17114341567) (lf 806225706286743560) (lf 17114341567) (lf 17114341567)) (node (lf 8389533797) (lf 8781442889593360089100) (lf 8389533797) (lf 8389533797))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 19998916642) (lf 837764099160358940) (lf 19998916642) (lf 19998916642)) (node (lf 13490512009) (lf 846775145766289422) (lf 13490512009) (lf 13490512009)) (node (lf 8121131061) (lf 7305631310497920057364) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893321) (lf 1008913529518686238) (lf 10268893321) (lf 10268893321)) (node (lf 1532083) (lf 8265042151815214858270) (lf 1532083) (lf 1532083)) (node (lf 7852499029) (lf 12617932860) (lf 7852499029) (lf 7852499029)) (node (lf 17114833121) (lf 8117414165925346115632) (lf 17114833121) (lf 17114833121))) (node (node (lf 121508719763613) (lf 878307492936286266) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550665754) (lf 125355869274212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 6936669400828223897608) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p37776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e445550ff895612dc1e650fd8a22145c87dc383070200aa87ccfcd0d0543de1c883f0a1eb059412c808721e70b541aa50f18e9a1a0a877c79b0d3e1e52876c8af104943ae44588ad0aa6142c2f650e9806a42a2873c2f9030e021a872c033039a0242118c23104660f32870c2bd0539437e3048558a1a300cc04b8fcd0d0142e645788ce880b0dfc21b839f080a010c14a80fb00553bee399871f0d1e1dba73bc37d02520fa41cf4e4d9cee393486f81b7129a42e4293851701123bec30090d1030a0a1277dd0b91ec2187477d81c91f1d3bee0448e7c9cef39dc726894d036e022485c90df1df643441cc90e0a1c7188c3cd50e1811a004400f808b08b604d4241817904851f1e03987c712021ec2868ce6903923d7a77dce4d036e149c28b858f0c05393686f81b72172149c28b80891df639a472681c521a239ea77dd0df036e42e429385170392070478590d11df5437e0468f3ca1bb1f1442888819102143279bc861110939de0db90b90a4e145c0468e771e52434479b50db806a024c2a990d98f8a21444454e77a172022473b8e69038e3d6a73bc5170a4e06dc0448e7721a3185c300494d8a4e145c04490d1050609e430090d9129a3cdc73bd0db0396072473b50db9cf6071c7bf4f37811a022479b494da1b241248688279129a02347c083f71e79436625990d0a1af022c1ac50d581261efc03a87b591e21ed279bcf371cb6077c79d50d386720b3c35250d1a1723d82867c08b0112431686280eaa19b0fac0435073a0e6243a865c68321931f24863c9031191410e821838aa17b04ac10550778112022c83b50b9a17a091485c86c9218b145c044851f0116159c28280e4a1870bcc15643ff86ee065c1ff50c1837e42fe1bb83fea17b187c85c50bb9222243a85cc2450112022c07550b781e6068a85ad0a7012542ce0488003034542c63e4886192062182857c6bf0acd42b60d190ab9fa21eea854c0910992429e3e2885110d1429629e805309b202b4851c86f11e21f2a850cfd50159427e47c882ca13b04341c5483f922220fa84dc71d0e5d42662438338a12f053c44a5095811a10ec8085093839237ea1acc47b06b1424682c838a91cb23941c5508f8c961bd21acc2c506b20ce2846c51f0a2e422e2818566a0b70dd437f905aa113063414250878b0e1bd282dc71d07ae416a842c5710b3d420e0c28134a103122434f82c5068541fe24486a8a0fb0224185507b831204ea44ac71d0dfa3f243969073112941be16d8fdd875e3f744024fff875e3ffc3fb504d83ba398a817d04d205d20c6242906e8f5b1eb4418438b86ea0e2a83cc909111941d673684ed1cdd4136082808d01124134046808920e941de2b280eaa0eb07340dc81d11cc51f961be844707ca1c441cf47ab8e3a1f943d588fd0e5941ce48888f2a0c70f8438e906291c34184170480b91c2202a838c08d011608ea837c08d06fe1d1c206506d821e179c0cb8ef4a0d7215c47bc8f911ed41a60bb9067a05623f2832c69f06794126046837f2091418e170872d20c3202c47088faa0bf0df41f2839ea0bb0f8438e83750dfe416e396838920b320ac47a505782aa122c11c423f8b1e04f211dc23b078608fa826d04d03b640c60e28e58a05f0234044902f206141563de905392061ffa828cef103923c42827c3f71e65216e3d6885aa0630234044904ea05f40bc818504fa05e3bd2826c08d011239c478181c11e61412e30985fca09311e420250479136230e47088c291cb41140ba47e192121f823d7c7af11ca1b72822c82b0fc1410e42a882b921220aa419c7af10660eba820c857101323e4404503f922222f281ec175075e3f743ef4fe39fc63f2246fc8e111bd3bb60ea8eeca0771bbc1e650398e7e1bd281bc509206b0634043503389da325a818ceed03aa3922817d02d1c9606fc72a502d839206ec781502b8f561f92814c37f0e4a1d1c37a433f8e42189419f50278312021a812c8bd12221f7a811c8bd12222012810c9111129407e6e884ed1b9d0cfe2698646867b0cf41e0833ea03b132480c8112a0370a34169501990ca1f6646b87d8a02f174c0d75015845e08ac0d9901386fe101c37483cca0230dfc3a2840a97430f741eb8ba0a01f0dfc202500d8e1e1da2805c467093a0ebc7ee8852a013391477381df1da9401e3bc8798a00b12d425483cca0073bac29b8ee2a003232c40dc8f110c50ca619483af10363ffe47c883689cb12f4272481d8e3e11d43b98329122e238440e4ffd870605647e24ffb86a23fe63de890310413fde1f78fc49feb24044084ff38062132a7f8c0930f471efc3d1886309953fbe3e08fed91ae22a23d3c7a7102d204e48188129fd70c740574fcf9f9e204a7f4c7570d093f9e18a82fa9fcb16647f1c6dd112e3f8648488e690d724044354fdf8d6a1a027eec91110653f6e014801b0c9e13927ecc81112021eea7ebc053015d3f563dd8fd392021f1a7e8c9010fd13f3e48187c89f9b233c45787c29f9717943818758916b22dc45a4fc98ad616627e3c11d024e00aa7e2c72705920f327e1c4850e8e1022151c54b01750a4e14982a300553f06234825109393efe39286a31f7b0b3c32c4c2f87ae0f746174fbb8b3e055c2df4fb9813a09cc10942f585ea0b9c1e64fb787a2104424b429d8c4a1912148c291053a00aa395c71d0e55) (ReplayFast.packedGroup 6 0x14d47d9863722f617641a28533215243a429285d10faa1aa43bc9170a2fb14f429a8ee30a2a1d543a8874d0bb214ec29a83450a663ecc7498f77006a12540e980930f861ef445789030d7a233c41287ff0d021f541a983550c6a18dc3ba8779061a0b5489686a9042a097c8b890e922f713ac33c51718d7a36b46d58da70af2182c45988f922e223a42b486dca2f300d404990a7099217942ad8c50847f08fc7cc51779fe622128aac8c9120622128a6c5250d551f563cb914d0d55109e3d9807992061f5203bc079000201da11fc23f084e45528bac5030b7d45ce1e184baa15300d430085fb036e15e48544427884e184c8b78426a2e3192c3cd84bb07620f9438c86f4a2df14b4299908b8d92422a8b6c8f10fad45ae47b88b2a2d322cc44cc8f91131459e162833aa2cb00640da916386fe101a8afc6c90acd109e2138fa4a2b705b485b825b0fd224043fe4427847e109c8aac7571f512cd635e8790905b0fdc4168b34884f14e42139155017e3b728aac4270a6208fc3a68f7122aa08548af84950a723b7429881bd22b642dc3f489010ffa096c0b680bd1c5145567b885310e9a45548afcf4b22bb07c42e986150c01455629c8edd0a621d348aa915b9e36080c30a9160900721444015155837a14cc05e8e29092a022428580f302da00bc8aa88f10fae04441c28419034e1fa40208901118e207c340835306aa18d418682d522ba0aca8aac7ed22bd39062958bd18cfa19ec37a4b2f97a202745974427847e109c7209154a25b022c89651558eae3a2a8a7c49504bd109e11f842722aa1d34746861d22b6174c8a78f4b012a1eec48087e922be3c6c0fc91618b1e18128afc50b01e60fdc0d3515d803602ea8adc74d0a1618042fd81b703f2079c2bc80951e363d2c01980f30f761efc48088f10fd21f5c0d3841902314556213851321ea45547d25159a1fe1e6a8abc41505f9455611f874d1d1a00d404987c510a221a430e85391dba031471484f3099215e42ff82792211454e18582b0884f109c7d2514587ca12ea213cf711d1a074c29c8edd01160d1407580ef00b214cc7b88e8d092a02543e187bd115e240c41287ff06a60c3421350f59f4a223629b8fac8fc31f8444646a186162f9a213c0bb007a085412d825f0a1243d211fcf99047e109c06c86a11f49440e0b281369f2b1b8c37587689c83441c7d44427847e1a847d280df084d24f649e826d12a108fe8818f7103ae073c0de8495036e39047ca823f062645128a4c1b3035e1804241912b8e8a101a752c4c10de908fe0448eb31d4a08fc76d51039c823e543508f7122061a0c46688d711520c4c895852f0a66142c18a8edf0d7e140c2b386070c2617bc76d512b86263b62881c49522893906720914903a63a32720cf9522061254895890310420d4c34188cf115e1f0c04a83131c8121264818848a2a30fb425d514b872a04ea7cacf95017e452a85bc50b216d453e74681c71e954536186848f06a5452e7ca80c5084f3a348918e28847f1a0c01f80fb0ba623340d988d707e6212c2138385047d3e563508f9501863e928a2c353104244be481912a9f2b1a848978e811f2a448c0648e1ca25f022c8a281b72292125489781d3039e075c7288e8b0d0603ec2e988cd0366235c1f9884b084e0e14021823ea29339b48a3c0352219451634188cf115e1f0c04a8e8ca2873db40de8f46a28302f40618e24a2071a0c8818e6ca27b21443e246a18d4242ce29c8edc844f142c1134c4f838e0252350c6a1042a142c627822d1f321a0c7a580bf21663a32627cf991ee21a0c46788af0f86313c71480bd22423a32627cf710d06233446b88a9189e3ea424a85371192240c4108353061a212c3ff8d971f5a022c35082150a66448c7468041227a06dc0de81cf1e963c6c11b80fb0ba606cc2038749227f1af43ba86aaa27b096c216816502da0e1478d82030b1e04fa89dc8d7100144e64108352a2670c348998353226f2044480881ea25f074c0de8e5ea167071c8594ff39206229a416c09d17ad1b4641b882d075e1b441c646a18a721a8476e4c4f8a1644da350cf990d42031471486a1224602fc7464863918223e448a46a1a25e02f4714912f011614cc2858f71092a1a0c46488cb119a240c47888d71042221443188a906a60d5418682d50176003c00d801d00c6018435091371f511a8635084f30ab11a8629b8fad0d7a365c6cd85330c0e153c7f986a10c9614942e785d10d56167c37a87790ec216341e68c4f07da16e2350c5310a5619f433d86a10f321e443b086f50b0e17f4101809d20be0ab27f9c6710c6a3fca89bc609225144d64668fed0bdd44ce186913187ee0bf2897c08b0a9a0d142998f71092a44ac481882106a60c34896c0bb00b203ba895c8c90d0544a60eb85eea24f0234892c0fb202d448e016910ca243074c04a511f805a024a88ec5150a1e193c36086a8a23716342dc5119870a0aca88bc02d00e944560d8801907e602ec18682fca22712cc3ca5111826e111409d50ad8376439407990ac8fdf235c3f74fff812a1eec48087e9044f0fdc0d24149834a069c0a48fff044d1d8e3ae87630de9443e28a850f0d7a193c35250b3918e233c48088af0fd21f0c859510da1f2024a885c74d2211441e3ab9106a2131af43cd510783be441634191039f9a0252880c5f10d06)) (q (ReplayFast.packedGroup 6 0x6f41fb8814904b3ddc24a83450a663a4c899912d03a61f0c18688af0616233c4128817109a0bec342834f085a0a1c31a82d5070a0aba3f8c23f0d7243d4358874d0fe2085405c90851eee19fc88280bd0a6238bc80e915d1ea1407624a81bd22b63c7c30a82030a6236b46d48533203a181429285d10b9e164c84786a8a20b3ddc24a8e932266074c3e287bd10a2240c43487ff04b6453c0b28607006a3fc426784eb2209421610a874d0d723f0c298914122ba421288dc2fd05fe0d24002800900e142162988f6d092a1d3428591431e8e456c78b820322c2181c8d84fc39eda12546c58215068a03bc744912103a61ef448187ff04b6453c0b286070a1216f42df815f21091fc63a6823f0d7243d404586b10a6646d46d4867f230a14c43f88b2f8ba607c480b81b10032009c05d852b066e19f420347f18fe218543c847f19eee3d440de80bd1c5e12546d68da921ea0d1429987790eea3f0c1fb8b2f0f0e12ec1db83eb07da1fc480e85250b9e1aa42cf864b22361bd23f8c3f70a160c3435191310cee204440b84eb120222bc42f87f1034e000c26551859eee12546d68da901160d1429980ef226644b43e1830d115e0c2c4128817069e0bf489882fb05aa0fcc7a882870ba606c40da803d055a0ac431e863b03da040482f86f50eea46128dac23f23671ae47d250f5a1ea14ec7d951b187ee06943f489010ffa097a797c2f9079920b679781d310593cbe73781c71e5d46be3d387f0907b0ebc42e883c8d43450c35051ad80ea01c427581650b7d1fae48187eaa35746ac0e581d71e5d46ae7ba81bd1e9d46a6012813aa34f0fac25d51a5922a468e47b872aa34316242c886f4a0a7414c4534ff78b7e19e47fb866ea24719e433b862d0cb11a867b68f47092a211a11fc6a1047e14f48918ed4a32345e47358e5d037e3a0a8bcd179037607547a151799ece072479551238d42124c11f80c31d0a46447ce80c91c42448c281861f0a763e8436185330ace13bc8bc519f8f66467648187bca32314b429d8fa10a661afc281916f8c32159a8a4c165220b15e42df46a1892608fc29e86a12322441406c81b71a0e391480481c703b214b430d8eb91d5602342e980fb2291441629e916f1dce1d5c88280d91c89466e01a8096a2df186c8b7519986fe3f0a8cbc26d0f3122a645488d710c9464e8c98e97039639928c9c1c703be3d528c8c493019a1a828c6c7570d051a86249823f0a7a14cc8c686a11dce3b143ab81d70d0644d44678607115e1f0c04a8e450a5e422a350c4930186124c30f85330926422c299823f0a7646342499191232614543619195092a0d142ad86a109760edc1dc83ed0b7a42142df51958ef20cdc35551939f6a441c74d51919ef2030c8838e72a31b124c309918ca30f11f48c38240a31f45cc0c9440986fe120c204518da2de124a8c5c019003a06d429584790cfa459272cce5903a606f40eb8e629cb3462c0ef81cb1cb1462e73881c71e6144d62858757226946261bf8408a30f0edc25d51718dea2f44260852a9fff44ec12d46d1892a0d4a249c23f0a6a3e6c11f853d0a6a3b8c36880bf0925230647c88c089271b4411f85350926209e10a822d1ea23a4c0e3850b1ffd124e11f85350926209c892cfaf03be3a4a413c1b701163a4c0e381d91ea2449478f47d790a2209a249c6d1018a08fc29a8e2f092608fc29a86d10fae3ebc749875722451f5e29a9189011614cc7498da91b5a448c04a874d0f8622bc30e882506a60c3405d806300c21af48ac4493847e1b440458535018a45c429a8e2f0922124c24785351d26448c016861d012a1d3420a87bb0f7a1efc480890311e21fa43d987d7230e3d440f385d30bfe405c142857901e203ec0b281131e3d461e29a8dab1b4e0134122853d0a1605240d382d701e601c48c38f1ea31314ec29a8fb2a30f05940fc8284a30b1af43c95135a26a1a0a8bdc09d15692dce04e8b728da308fc29a86d11f35239e47386dc8da308fc29a850b0da245ec7d78f770eae075c24a8683119a235c42588a9085a10a42f883850af20fdc7a891810b023c7a423c3f70fab142c3ea48158852212c42388d7120220543f49183834e002c17f5181807e07a407d813ca2ff18fc338517d80360ac28bdc6d1047e14d48b8cfaf220e3a4a3fcc8b70ff11b4630a86d0905b06f473047d5885206947e888468da308fc29e85350faa45c477180890d06233446b884b1192240c41087ff0a6a36a47bb882d0eb61b440db81bd039e3d4478f85d301f606cc80b8483080d1b4624a85d90a6610a4216838522f608546d3835306aa096c12f82bb08da0f4c05e8e2f02da05ac368860b11f222ca8bdc49501120d4c1aa830d05aa02ec00c800f00360ab404e901707ee3d428b8c7d50d06233c45787c3047e44ce29a8e9322423dda3eac23f0a7a14d477187d50e9a08fc416c5351eee14d429891330a763ecc35e882ca26706dc0de86010ba63d42416c5350a6602f471784951b5214ec7d9901d0a4a174c7a891330d563f0c416501d8a6214d430085fb040607c42bc8f1f1ea203cc01b816d09de40723eac23f0a7a14d4771823f22fa1d543a8874d0a7614d41a285331f663a4c7bb849503a644843e187bd115e240c41287ff06a60c34896821504be1af429a8e93104a0d5416a8353061a233c34086350a76) (q (ReplayFast.packedGroup 6 0x1ea2427c851109d206642888188fe721443f947db90a21f6a3e8c8510fa120ee481883a801b240c00645cd916e173244ec8b71139224645b889090e722dc43948b99212239a457c909120d210648488408feb24443fa462b915e18aa426c8af109921ee478887a8f4323c43d0486f91e221ba41bc901106d054648081508f3b24043ce48a39202234a36ec8ef0db9228647686dc90ff23a436e487d91d61b72315c8bb0c5521ee45c862a8b9b228c2e6487991421732286c87d0a1921de43d850c907721e4286483990fe143241bc8770a190ebe41d83ae906b20e41d747dd906e0eba3cfc835075d05463ee8150801b1e7c00647a98f5200323d2c7a500191e863d0800c8f3b1e74006490f8a7a3f5a46cc4751df5235e0469016919f0f845d041b1811a06c20d6c08d035906ce04681b2836b02340da44e9897a13a2270c4bd09c10a8e04582a28177022c05d440d86fe1032205c37f08151dee392877a835f02340d74577897e15da052c0890149040e1c18102873f0df41cf48cd8e4e3ef232cc7270cb1139e25e84e689c712f42714633898218ca464c5471fb5167e394859e917b15e42fe4183879a060c1ca8134915b21843d948a78d961e622e7c5d10b9d212e31a82b0908f143c28d85fc904f0cac80d4825915e23623dec9030f79205e02182b0902b014c3d987c910da01cc03a80ad015e135c0a38473057620023dec7bd0125204602d805d0799200688b80730fe30f7c83747e98e9a17042fd47c5a0460b6a3dcd0010d011cbe2bc82c2856f13b401a82b70aa90e5e03982f990a21ee2161c59702ca16da15bc885233a0242157c4f10aa908fe28587570bdd08a602691168293140c2de4099813205247cd4227875e1b747f0883482931ae411f409f85e20f3204cc099018a02fc04f823f0d723e94717804d104e02fc74980c51c5e00b404987c3115e233c34286350f7a240c3d987c510a222b44268817048a0d142858149044e44947d785ef0be208a416a834d085a0e141858015856e005415742298af2181c8d64227811614cc0f385d3222a405a0a4c02d01261f0c45788171ea205241a59130813f0264062823f0d7243d420380bf0c3a1d341228e931c5e19fc01680930f8a2144434809f0292079c2e985ff0af2133a0a4c02d01261ef448187b30f7624043f487c3115e213440b8dab1b4e029c2858f51038e44c41fb8311061e109488d83d50291027e247910881371c343b44099847e1ae417c91b31eee3ebc0eb84951b5a36a4203808b0d620d1404c8215016a02e404d80bd1c5e013404f8237046a089c78f803f01f607a411484bb07ca0fb409a422992a22c64015834915d60b0c1e6818b07ce04d2113c50b02da00bc12d87ff1002240c46b88c9114e1edc34285ef0be201cc31a86070af213ac7fb409f842a3ddc7d781d7092a211c7a8409b9eee075c24a83450a1603bc89987c30f8a1eec3de88af10a22404481884d115a1fa43ff842d0be2089c12d83850af204347a881651e3e03ec01d813a813308fc35c82f923663ddc7d781d7092a101c87a808b0d620d142998815104a026411480bb0032026c5718add035e1e048a6409b817a38bc045809f013a026c5b891950a4a462a114c0bd1c5e3ddc6d4808b066e1cbc895809b15ba06b425d83ed01f62a240b68f1e81373ddc04e81e916e23c7c25d83ed02da2a6204cc23f0d720be48d98f77092a3ebc20381d721ea209405e8e2f009a1ac440a8dad1b52022c1a28533013202ec00c806300c2026c0d785250bae17548ca86ab0b3e0f3457b8781079e403459f8b45212e2cf204dc08b0176018403180bd1c5e3ddc04f809d03d23c7c0b6809b076646540c9852523162aba04dc09d003236b46d483cd0fe20f3c04d81b50e8a459204dc5250bae1754355900d0b3e1e045f48be1212e2f8a04ccfaf1eee075c05e8e2f032a36b46d480a701160cd419b872f013244ac0d881ad0bae009407f8769079a1c3404d801304522c2204dc09b072e0bc41594099861a06547bb809d013207a478f816d005e08a434288c711922334480890311ae20443d9884b05f601c42168287075b0b541c282ac845336ac31a822909760f941f582b684531a245f486fb0e5623cc488890f117a1fd411483a908ee2a52114c68904521dcc1d68a9597da0a743518be48e5f3ddc6d58da70fe22d1c5b284bb07ca0fb41e78b2d152a1cbc37f816d20b20e323f8cf77013a07a45f58f1f09760fb40b68ab88d4308d41e644078eae3eba17cc23f0d7243d404585330fe22cbc10a80b90d4236a46d68f77092a0be42988e410ba608dc0f88b250c062bdc0e784071e3d390624a8f51037a211a2e7c5cf0de90be67bb84951b5a36a405c821501161ac41a2853301de3a4c89981d30f861eec3de88af1202240c46787e90ffe1a14113914f0c6a3d44303830b046e08d417c8e41164a2c0428a87810d5539066d485f90a123fda17cc34517922fac1a484bb05f22e5a350cb2f01721fc411f86b921ea022c2998f6d1b0e362c24a8fc30a621a842e9823703e22c943018af7039e3c5c203c0fb0b16164c0d98bd1227e101a592c5d30ec21d6c592840703652c9601381011c812bde1a28b47164a12ec1a483eb15ed1a8610a86a0965f1fc411f86b921ea022c29991b51b523ddc24a88250a622cbc40ac50b1ea2) (ReplayFast.packedGroup 6 0x18348b48598a52f01340189297253f220c443886b0f6a136426b807300ea0af41ef814709924a7616d88052537408445d529986f2003294bc5530c0e0abc01884c90af2132c31a804d0d6647c441d85c10bfa07f40f88efd1e56010418282ed01e649ce93982b0a3e301343d9886d00e601d426c83df23e14a563da9102a5273f5c473457f809a15fa948d21f17d94a2e92c928b1f314a3e2ed84c8a51713ac9458e84a51b05d481288e68fc700c43f1528b809a00c404991ef8f761efc8ce886b0f6a221426c807300ea0abc1ef86b323dd1f8e02687b310da01cc03a84d909ae051c1ef8175057a1f8c944c80b05b54a1e31a92858c7e0b5433852838ba617f28f7c2bd23de23ba940c5250bf949fe396906b092d49f601f8203014949ee0178a98a4f307a45f65277805a49d60ea8090a0b349942a943af875e1fe482c8222831f063c0be83cca20b44143d85273850e0032938c7a10f7d045e88c8116a4df4414441526d8fa2222a935c8831fa62f92934c2190159499e3048552a4cb0be44455263809a46d601691b4a4c321bc4435177a2ee17ca92fc8890aa9497686c8092a4b7171c41d52598a6a3e6292bc033012549567e9881ea1cf057c01581b3059a120c87383cca4a70c4c7e98ff524a324447f5524f8032021a926c3b707660902858c0310a7a13bc5f290b10995492e7208838a4070c3490152498e8a4622091c02b02460ad2194c46d0651491e29d883aa48b0be403a5131a262132a80ad0150d01490e41e88fea483014c29e80aca47f167427151038062132488180728aff17142e1803109de135c03981470afd440e2bc91028aff132426584d709b215fc3128fe4a47b0f1c120523b863a02c291cc31305f547560d991d5035d484602f9210a46f002c17d4feb8a7e3faa91acfd3246148ce1eb872ca4630c8c487522f878e0cea915c1f10ba648ac295522d90ca21a43ec82f9244b48940895221806e01342779220a4571854914c6010bfa1c3c3a086f4a44f13f41fe5225800e01ca911c8b51141488654c88ad2315487e24181b2a31700dc8c5521d842a097290dc2190a7e02c490cc697104a1f3a8f1c04723c5485e017804715321ecc3d887eb1fa6478a90ac21917c90eb61d68070a4270b5415652118a020ff2797c2e91e5d05fe0c8817f0799483e1f4839ea41b130c50f520b81020aca904c335066e0f32903c1ed240b03ec0d947498a5606cc3a49162a407085405d5201853200aa8ffc6150b7d47f61d9823ca3f718542fd51b5839a46d454c514b8316452a896c337225947e6030806307991a8611b86a0a3ef17242e591f58b0a47ce44888a0a3e30af48f7c7c511cd41e62b585990b0a41e444b50f58b8e086487a81a2a3db006c15951eb831605ec1e64fd985fe3f6404a51e982e620f444f50278076409a8f3c03d010e0bac07551e580d20f328f1c219216e02b28f0c0f30225477e07d91dd8076163c0c48136a3b7014c29e8219037647660568fd50121475e30181b323ab120c44651d3808e01ca8e8c7a301212a660b680728f4b18d487043fd8a8e2a621fdc7a70f49089e1fd83fd044d429e8538fb68fdb45b43f651cf806a46ca8e6c1350e2e04da8e5c4d9061a18fc35451b3a366024a8e4c2d500e9471e147864d0c65471607e8576a387009415851c185da19e240bc817073d04fe26c90a3121d04e609f8013027146fe3de87c8a37b175437a4fc9845a3f228ddc59f0b7146e631f84d8a36f12044464397872e21c28dad19f012143a60ed858121d146ce48487baa363160408951ad9faa243a54ac7c30f761e9c7e98a94a32b0024057518b8b0213228c2c9070f92467404a51658f76025a8b0c79b0f321cfc3bd515d84ca02ea8adc4850e8e1dea5b8c53f16e120d64618834a29b3f6417d4fe18a7e3f828a1c7ef0a19450645684c8a27f171c0d3513390d244f4048513190d6217a425c287109544ae00480aaa24b00fc09e511b8c4616fa88ac0f3038a068a882cfd3015943d63f787cd015943863a68684a11f1c4c2ca508b8c9e1382842c85f20b3171c41b502d80be00aa811c31310761f24057501d915a132a80bc4ef0991405641b88c69fe30bec40c88809fc3011c7f54ba1851e2e827edc6230b793f5e45c88be9f9307845f64fc38a92019418680ba9f7b0a340154fbb83b600cc04b4fb78b02133a77dc85b0db9060e02181829c83209434b4bed81f606ba5f5c02d01212fa62a3864f0d512f9602380ac97c7151c2714ba18c76192c3194b71808e0c8c0574b47808e02ba5a2c54900ca02ea59fc31305f92cbe1798086965b1d1c2429162964b0c744874af7800e02b2571c31d0d312ae627e84e49533193c27240b3801202ca54ac0af1223002417d49099fa6241e189890e920722bc3ac4901862602ba400c02d100123e6046901491e306e48ad48ef806a3fc2476c7291f750abe29a82ae91d7152c8ca48e98c3e422a33ec67d227d239e39090e091a70704816429d8e420a72323c7210c8d192639086488c8b1c8432245998e46166245dc7231f911cb638e872c8ee31c7c3b847738e3e1dca3b6c71f0ed91dbe38f876e871f0dd41c7438986ea0e221c6c375071922de2328fb6911b0dfc895487fa1ea217629a888c901f217440747fb90ba1fea3f3c85d0fcd214647c887e8fbb23e43ee47a990a2)))) (q (q (ReplayFast.packedGroup 6 0x13c10d80aca20b4414039517d801e45f29cec7cf104a1a629cdc53b26cd4e662a084fb272f017c27253958a72011c2aa9393a4ca01d20d2c5c7043206929c8c3f70396069a115c0ff045606ba9c7c39905594e3603283fca71707240d153898c6a00529c3c26f01754e161eb838ca7071d5c87c538186ee11bc41e537f857a4dea9bec4770ee54dee31286468cab152c032865509c94de629b86b30aad0b0e3df87b50f7621ac026853b00e60b0c26b53778a6e15528e5c9150ee11fbe0298fd310d6472c057450d87ee143441c87ef0f4e460a9bac49506a94dce2e381bf03454dc60e98096a6df4554340536d806213cc264536b806a13229b4cd13053945be296916ea6cf013426c48bd836e22f29b2c52d11d14d8e3718594a6c3187c364879aa6bf187c2df535d820215da9add2db01290ca619482fea6b314dc793516987aa45a29abc14f11754d56399876ca3cb019c8f2528383e24a0a9a9c08107de064a9a8c5410b3d4d3e2cb81650b714156131905521c94d3627980470a721eec3df8fd30f6a02bc05680752646051423982bb07be40f282cd05900e54d2e28281890b7d4d2647685b4a68f01342778072a68b012c419534385da00528d4c04323520ad29a0c2db267f418439652a9813a0c2a594c38d10562ca2616c56b0b092ca647a92a8958f08dc8b14abf96522afc085810918592afe5478abf021e2b1a99ec0650a92138a845c54721154cee1b58678a67313cc2a953378a6e1adc2aa53358c2e4ab2999c21903414cc6021813b004a0aca59ec53d259d2ca65478b29021a2cf2997c5390aa54cae37e872c825f14c410380a4824304bc090802aa617011c8828074979f03cc019930b034d2f2e1be8bcb26562f3c20d8afca65b019455c532b9796106420b8b1097970dfc1be8bdb1796108c57f531786fe0df498b53298ec21e6a993d01d00e54c96018901d264713cc0188072a64300d4049531f8a7202ba3e3c0470f8e02ba98ec047009a340298dc6bd0cf144961be838322494c663b285fea62f07fc259876508b54c560db85fe8f570f8c08687aaa62748447cc5311808e014c6e751d1806a4742987c15b00554c3601e82b2a6171fbc3e08096a613011c05553078e664a7c3ac88af122522c685d88b0a0170d1c15d900aa60b14e40585303806e1322980c555006e4b0a584cb0d161219fc58852338dfe48ca46ec8f711b94bfe41f8904a5fb00d485a84c8a5f714d42aa52f98e4e1c9435252f7808e01d297ac06709c94bce0218134a5e303e409a52ef809a35e292fc353092643b492f52ed83863e6a975c811010d4ba63dd8092a5cf167c26fc4df0b7d42be2a190aea5cb14dc41b52e38d72155a850c04721414b8635a8682a5bf07dc2598284a5bb076c7dd92db9fde17b296cd2cb09da4b5e44288612315181602984d88bff17fc2898604a2570c4c1a98821103e204c7e9912b05f5485e0dc9216a4370c7490d52d5806a49d2969cfed0be543e687c8096a5a3079c46b52cf80a6135a88ac5c7222922a626488a90bd94b3686c8556a59713b49334393872604d2964c04d09ad4b1e2e392c590762212961cf3709914b060e4919aa57f00d40ed90dda1ba02428f1c16d037203cc08987d31fa63f448f152bd801e00642e981f10366235c0528601090610fc44652bb901621f295cc2bd05bd4ade37d872aa083410424e4177828a093c0bb47438e821d0c29552b584d202e412052b388ea1dba958c31505f94abe2768552a55b14c40fe85fca55713cc47752a98dfe1cb2953c73b217d4a9623c9188a5431c0c2f58758a53f1ccc3b7529b8e060f6c20f909c8f571bf43d58174a52f11ac24c528b88d2126292cc4531ced47c63888e76a2d304340ba4409835210227bfc4691eb70f743968f2ba0d61262778c6230b7135ee35c82ae9af314e42aa926d015d35863df919d103647c42654d5fa4c20aba0a5cf9b029638826a2c48b0ef5052e945925902963e623f1c16b075f239c462889d11750e960a3817525361f7a0a5c14b09d60ebc1d287e31abe35847bf92a124ce220c4438d4390d61ed42bf47e38062132c31b92a10fc61ed444392671f391f8e026803100ea0b5493d84c909961c1c31a8041060a0ac405282870fc6220c9338f111af235ec8fb81e91e851f8e026803100e605ac93d84c909961c1c435879d09b2135c1bd90790e4215fa1d7cf810296013401884eb01ae03046a18d451ece3afc778885f10d221847e982f90fc6243c056807302e205a418f83ae9de33d9c950918b00820c142e38efd014a07a479543af86420eba687c5fd0c0a17043a68a99906e21de4638682829713ac7ad814b074b0134018885f10d2206c43582f909b2135c039807502d605cc1d246db9182226432286db0b310e9615e88770ade1664944889a829700c426584c9009a18dc950929f0b8215e438385d9009a154c15786070d6617f48f881b7040607c403c88131a1e05b454c87b110d6136426b8d13053a22fc462882b113a22ec1d2814b07120442689c28905820bea687cd131a1e47dc7784f5b8bb2013401884eb252e3d6c0fe861722d200c426485790bfa1704950c031099620ec8f888850d660aba94bc03109d64a8494b803f04064a8e18280a4a543176402684eb22d3217c434881b10d60be444384d700e6154c0a388370ade) (ReplayFast.packedGroup 6 0x466a3d4c53906f60de402384f3006215543d4888aa5af0dec1ba92cf82da0442893c1ed224d4a0e0269322a4d74b5c93352458a6a13c49b3522582fe021a8f8c86111a947860dc90b6a3af23dc42149099212220a8dbc8831fa622144098313122224028d1c473057605144005191823e00aa875c065244d435e3d789050eb13a9625f8ea4a1a714c410180fb0ba6475c93c50cf808a440a862c1e901f6440a3edc60909e600c42c0816d03a243ac17c87db244942560dc91e0a0fb4dbc1575071868a052a82bc5370d6615527dec5a109c129c629c926b24cd29b642f886910363f4c17c8887015e01d41a4855494d314c49414a65a31605d2529c4ef259d287629c92668d5b491443446a7887e46da28ec6ad0a3a1a9a504c0fb035927c625e80691f79277639b87588e131c241c549c3811a02244d2ce592321260608785e71859257e38b8131241d09de0948276925f0f8439640118022270a418c3e3265500464978a1d14d2004448a88f706be269414d940086bf0f8484d4011811a0d7c5368011081e40444188a08925f0044207892f06d241f2497c35f14da0044207808d2022282420889f10826257c8f8892f13ba294c12c83db053626944c08a7108e229941a6849d10a642ec9f649dd811a0d7c5368011081e4044504841312be188c9fc4981811a0d7c5368011081e404450487810efe1df450e8a5314d229942098465082226041ee895f138627c447f91f10536216c49789a504b20d3424e443590ae008647b909a8023277421a8a1d0022282482b802093bb277483e89c293bb10d450e834513ba415e42b88f7130329a421bc3dd213510d61af8a6d01161e045388435141211c421b9057097220c48388913130221049538ed504323da282bc35f14da1e045388435141211c43c6878b1062244c42092a7219e09b413c93f1130110de1af8a6d0f1a1e2c044808b096212cc8624435811a10d4808402188ca10dc529802121a61262010c35f14da095c4af8455138500461af8a6d004200449f2909505692776046835f14da4044504846521a6125a418c35f14da1e04538838f88e24f521afca690df20d7c4ee91a312150d7e3a6835f071e28743c388311412022420784190836270c4f8895f061612e49ec49dd86be0e3c50e8a690df21e1c529883114121cdc04680890eb217642f4895f1386112418584b9041d0e3e1af883114121054232838f14a6277449782591eb629a24eec38f14a60d7c4188a0908ca1054046808b14d23d6c122825120ae26021c7c35f10622824232841521a6435c21b435f86be28741c789dd27ae103c20a93c8a7af0d7c3a6879514e20d7c50e846b086e214c530d0bb27d110de31190d30c3e022404593d6871f29c41af8a1d08d60224045838f086e298430f862321a6435c9ebc497068a03aa86bc85711ee4ff453450d387ba29a221bc437138529861af874d0f2910de20f829b13e10e3e1c786f914d10e3e4d2835f143a0d1c1ec8a6914e20d7c50e846b0e9a0234044872d0f2a23fc311861510b6125c2078421041e257a1afc35f071e27721afca710e66022c86b89a5086e0d7c534833d0df20f84344872d11e642ec3b6443788f60d74294851f0116434c19e438f94e21ccc3a6808908ea298453288d9122620ac42088af27fe50144e1843727ae0c2c2248a0913e2103c4af87050eb242fc0e2838ea80b0d8c4e153ff934a0d249ff894c94c311d43998a690df229844d283e10e5a4f84479540382be090a530ca6914c246949594a618d22198c53053c9a7922822a00d23313e14ffe1b389c2a4ff051c0ba50778dfe49fa726c06f05c110de4188a7127ca29b4044830b081e10c421e8437143a257c4f8846b1c9a0f443828389105220ac85d8855253e126483b86b514c94f5e044836727ad41de1b4808900420044045824520ee0394529825704b2257c497844f24154ff637c872ca7f71c141c553f988aa17dc9fc53ed8e76119404593ed0ede2774344835706794fe60468089041e257c2099190a7ef1bfc1c453f5825208229f9c15504714fc60cb895ea7df42ec94f53ed8d1e1cec95953c9811a4f229f5c737217d4fa63998770a7cf120420650a18a722fae8508beaa7cb023421f9010a7c742ec3b753e1a1761dc29efcff505f94f763968759273b22bc47a538b8a7e4e727adc6f91eb542ae2e3938b215602529edc7650c014f662938517011a0224104820f026617ea9ebc44306154f5639d8770a7a313e41fe41a3a7a2068a3eec04f00a21f729e9c2f301c9410618f83d920820b6a3f7c53d0fdd4f4628580aca79f1c5c099905ea79b40143c953cba17620129e4c481201d09de0468089041209dc10881290a4e145c1f481ff073e47c438b85faa31f0fb413a918ea723171c1fb9391235e4ac29e3c58f0b7d4f16058925506a50bbe01e839105de0ab29e1c35107b20d4a9e0c207274d4efe0f880a4a77b15c42cf53bb85ca4ee6329901aa76f1d9c37a534580924d129dac4eb27194ece1c882f105594ec67e98900a7573f8418e93aaa75f0c4c9d6c901275749541a853a780824e9a9d4c6090aad4e9e18480a48fd303cc03c87eb1092044c0d384290af21fa29d2c75b0de94e4e02684f127260aba9ced39d015d48d691a8882a74703cc03c87eb109204440d0824d08494e86291802aa73f)) (q (ReplayFast.packedGroup 6 0x1b41438381051a0bfc5f0817f06ee11f4660946f8c0e4422660d47904ba06e466052258a1248920d5d46f1d1905660ac81aaa8f3218440990c70d0220ec341922b0e6a18dc31c94790992000426b84d90ade3f5c9b454798e6a15b444bc8b9117e225c9b484d909aa01542cc546f817a51baa3bc5c703961432a3ac5c7090151bea378e7ca8e715e42634fc3842a3f0aa38c025055951be0a8946f11124cdc9088e9aa8df1ae485c84bd1dda00f427f854900b2139427186830e9a0bcc32980870b5205fca36d469168a11f42458794a8d3122423d879482a30544a3484e928d751ac64e84ef1b1551ae27984ed193113a62a484e8a8d30544a348cd7817a335aa34c7290e4e13ac02c84e709da02f4669545d837e00c40b680f323614ae671292b91c614f2e2778fa4a57314ec915c6b5104a43b485c83150d061a6434b835106a64f0ca0093cb2571054604581512456335405e8c9b09de361c25e8065008243ea915c4f309da32a491580bd199d48ae02c808b097a43ec01c8cde82a30544915945d28c5414e13190530be52a6635a8a988e8717f4a0785870b1a404437a894f0e85519e30a85fe88bf0c241cc820108bd51861cc8458816b07a407d804107324e9c09a8513031649e405a9460a1a7163c9e090d2a8cb3e6c04c8480a8c73e942778e2ea89f513c30a875b0ec2421c534546181f6010404585110a2600ac93c828d0d41235e0aa80ff11ad4efe29893bea8bb02f4a2e545f916a182aa2ed22b1d250ba617486510ced516e0f98615263151662e393a928974b94441544786124dba57ecafd20b62c3a04fc2e5013d490e07f81b4a45713b427981511c5202f427681511d192f8602c803d010e0bcc02c8be1066a44b6328901a97c306440bf86a122590546a23944b02a203ba559d0c7104105460a88f8c890306f42864151a8b21ad4275938d0a92019427286530c9a18fc2718597097a022c2ce859b1c5e3ddc6d38dab062a05447a8804117c202ec19d847b090212248808f9b06122acc46388d11fea1f5c7f38351050e0b54015936f02052ace340868309861d3422c8795073216a42d08f1f02da2aca880c49507ee0d4c9ef881e97c302e411e848308fa122c6078f9b06122f1432d8bc30ec61e54261863917c1303e24a83f7181d05467bb86b528be142c0a880bb067611ec240945324863ebc78f81d10b0244043a6875728b905460ca8dab1b4e3ddc35a808b042a1a841e781512456516c7d74151862a231c4688ff511461f5c7f392b10d2a0d4c1a8800900160a24232873b092a01bc0a890bf10821e7aa2dc6830e9a1d5ca2d8f9aa8bf0c5435a869711aa236c86388130fae4ac41a983f3091e1a0c1a9874d092a51767cd81ef06121172a2dc309072212bca05545989d64e347d9545781f607a409b522b8a6248aaa2ac0fb03d64bcaa29c1f128a3174c0d8544f8a6207c4a26c615281d512ea2380bd1d25511ea2384f301de386427984eb271a38dc29b86b90a920194272863f1c1e0c5434b88db104a1f5c4448353275212547199449a7823882a23c0bd1cfa13ac2a4806509ca18fc9c6803d05e6021c05e8e7302ca1ae474d81890a6e0c5472b8697006e235446d8825218e01e440987d711123f7c7f383530aae130c00582570225511618a86968357120c0d5823ca48707a45044b078b522c1a5f0c5a90b421e3c5fb8ab3177a2f841ee872d02d60c3c1889242a8871a5ca20c8a3103d50fea0785fd0ece173aa1ed40f28771d842e7540f8c0217fc2c685cea40f174c9034f3183a607647804eed8116016401e90fa91a7234c77681cd03b63cc2776c8d31dda3bd2900c2ab2401470e00991c2a3930df41c082b4a2f301148e4917c9cb3023c72c91789fdf074c0ef8f749ecf084ca07820e9e0700d40e48f031fde025a781c5c7039217ba274c7270e5201942744efd9e06077c0ed8efc9e073d9c0ec8f02a8733dac0ef8f7aa86f071c0ec8deca86b171c70354338a6e3ed2a18c5351c5150be01a942da4ba155277fceff23163dbaa15c5370a6a3dcaa14c72709d1509e29d92c8a3530e648d48015284b059416a8076a84705b493d9421800e0442a0fc5c71ea150761c1837f0365506e2768554a83313b497d54178c3e159aa0ac0fb03d6010c1cc813ca37b175c8de4f3789923cdc2ac52cda59a0242a09c59b0de9504600b80290559503e07d81b4a81b1ca40af83cca81711640d48460a8131c9c338540787320052805c3d9201543d60df90f493031c2c4c050ab839242aa95ec53125794b2e29a92caa64b13cc9924bcf83822f3a7bfc6f91efd2b8e35a8ae2a5af00bc96b4a538a7a294a0d2c1bf0349501637d872ca6e300b49b851e3805e478a95ac48725693ede01b8fb6a7ef0f5c9fb540188d64fa2302c53d0c094e1637f9384a54f11c495347b98f72132a93ec53124f94f0629893c0a79f11149e752598e2249625d0c67b17414ffe9ff8554902f205c00a53ff9e6e132a9fcc5090cf14fc61bb837905fd477e0f691dea7db055412051e782ca479a9f2c5d303ce18029ecc54122dd4f5e23d8340a7ab1ad434b53c980be13fc17990268727062c1c9538f83c208bc5048479050949c61bd8379006a49c48cd507fa0fe1a92873c4e3007612f404680fb0ba6439c46b536f80864e3a853c035214e3eea45ed36b117a) (q (ReplayFast.packedGroup 6 0x200c44387b5102614c469082611aee080ca334d778d72431c341874d10c24db42bc9359107634962e091fa84c305b493d807700120bec186834704c22d12690c6b9110a00c443084cb0c6e4db438388870f6a222441290ed0bb202643cf8c931f59326612f8c990d7234846bd90df21d63ea2690cc991a42326434490eb19471ae444290c70d0600c443084cb0c6e4db43838099194620ec2ef87350ada324c6c68d9123e9348618488870f6a00c44428861099618d48bc936d0af246a434492270062221443084cb19463484692946f1e35328e35c8885218e1a0c0188861099618dc9b68707110e1ed440987db02da49ec2be8c931b1a01dc00480491b220b6417d82ff06221cdc45c4c99a7821ae464c90d70aa923c624a91011f8623c264cc6b90d1217646498031110a21849b684cb0af218d464693c1110a1ae46bb93c1110a326435c90c70d061d3444490ed26ea0b54368830d092a43ac9e08531013234546518ba10c2a06dca074c998d7232646bbd0d71997431c341883b0e9a17046404c99a1d63c3a649c535009a332a646c88510c24db42bc888b1006221c3da8813218e1ae40b6927b00ee002402282fb0d060c341a3874d0546098610a826104b6181c98a4c69862a440236ec2d505651abe2bc9330861f163c30a830e88bf0fdc3f4430f8bfe50ec2fe425f84be13a46468c990d7214d42aa88851112220c863886b061e3294935918d1906324c10093a70a1e14548a7804109d21c9439386af061a35da187c4e9193214d435c8555110621ac44490ed110a204c8638c690e364f0422f8c930d121b74368800500020c3c34082ff09ae136441b829d0c7218dc1fc856f1fad097e12f8e0ea8432f3482d8c00a3e747cc616425f84be508499b8e36a84337e4444914fa45638da22fc45f1bf314dc71b445fa7822214430881308be15e498184c9000a3f9c17f8e231bf20fcc1fb92071c11117e442883b0b821ae444290c70d061d3429891fa84bf1ae412f855521be14d48a790eb1c4d097e12f888510c2204c86386b90d021a0c31a874d229e5084a2484c9000a0bfc1f98df708be435aa24c5791bee31f471087571c6550868c58e32a29f4f0486bd0eb0131097e36e8005006e221440990c70d720bec17f868310760c341f9874d0b82097c6fb845f1c420fdc3ab92051c09097e35c8885218e1a0c3a683f30d0218d44458803111243b42a59449092a4dd41fb841b05aa097c86b8ded190e164c2c5867d17421bd286bc53128a607c410a86010c0e453a651c88b10062214863868310761d342e0825e8dbb221443084cb0c6e13243838579218e1ae441d86830b8215b43a687350bbe1b740828c811946327c8fa4c818a62080c3014c7d80820c24a4b46dda1d6221441d886109921ae486386830bbe1cd42b684cb0c6e1c1c36e8c7d190247d236ec8851076218426486b9218e1a0c2ef87350e9a15b42e084cb0c6e18d438385791116200c441886b111243b403c868921ae388424a86d126ea073c186830f05aa097c7138ca3193e1b7445c880f117e0b7c322816f07a6508426c425f8a62180c2fd860704be0854151809d22f9435e442883b10c2132435c90c70d06177c39a856d099618dc383840f2782328c64f90d6a9371254a4cc31506a5525e1008399292b04f401282b4a65b041c3ce520583d2481277dc315256220dc341835327861a6439b84150ada3bec94b4d138a924cb23cfc86126da204c86386b9062a4fc417d82fd288a20ec34193c306a6344c004873708ca1c842b69323117205ac3cf5493835603baa37c6370c7200c435c8d7b0a6a4e4c4428883218e218441d886b0d064db42b6873525264d9a66bd0210b31332e01882af27262214441888705ae218443587b50992132c9b392c924f61c1c14e8c2d112223120d5c1ab19ae02f46654d77a1da204c863868105f60d44a378635050e0b546bb949186120ac2669c7690f25332e0d58ccb09d2334c29a86b92836221486387270d0218d41798cbd8a1219d20d5c0bd0355061e0c38cbc835706ac7494b2f807a142459741ab817a06aaa47c5c725c948be1e1922ea91b3fd417d548b88fa112425d5489883e416aa43c81305f5521683082dea9070df41c082b2a9031acc7c9547f8a6a3e1aa3ec6091f1d51ee35893f8a8f318fca224311861e0c443cf51ff87e60c028dcc509204d06ae0d58e7c832314240c891fe9fc707ac0d94be185620acc1cc830a835706ac73944d589b21354349805525ca1ce47f141ab835605448dc8be0a8df43b440990c724561a0417d83512786002414482df09b2201481f9368a3730c3429a86b92836220c43588851026431c17985090d020bec31a8009237219d28a9c6350d013306419880505bd2f8635c81ab0a6a506c44290c70d0218d45f08889104a0bcc28486750c7e511474d4cbd872a4bca5f0c05905461ae40d585352836221486386810c6a0bcc01e8151197a51ec5f09152997b0bcc02c8509204e14d435c941b110621ac444888500da32e465a947897c30bcc01e80590a12021c0b285350d72506c44290c70d061d343408635042a152c4458803110621ac444806d28f60acc158837d08862f84a37825d198206e465e547b85e600f402c8509010e059429a86b92836221486386830e9a08542a5888b1006220c43588131112) (ReplayFast.packedGroup 6 0xc435c8555110a2184265863726da1c1c4418889104a43b440990c7048a22b467087a11d352a462a48ab8915b00c42aa888510c2132c9b688870f6a220c435868921d63a340269393075f4b2426c9283028e0eba427d2c50aa905460a88dd48fab08b4968430f92be0e7c38885fe83571d943cd4151818a012205ac47b067501260a881ab0092524c05a8f8c84c7132c800868484c30a1c88c423f8a16172c94984d8816b3ddc1318e2f006202d47cd823f0f66212443084c90af2098418747b78d6a5262187c4951f5e075c3ab842d08520e141fb91811ea108fe7178263016a3e6c1308495007e00c47d781d70eae08fc7a880fb03d20c3c0b2813725e615e41c284c908bf10b44278868861f07a407d803f011601cc022804d1f4a12f42a484fd0056138c5818a91052a16948c0423f892a0c3c3ab81d728ea0fdc214823f0fa90c3e0398007009a3e9487593911f650986298858f0406434c892858f1b5a3d4430a830f0bfa0a3c31d85250b8218cc3269464816b00c463e88ad10ce217c0048045000e1e9c7e88201274e00fc87e850f278236b47d780b51ea24dcc10a82610175098e7178d911aba3e6c298849500623c7c0b681cf1b421ecc3db88612276132413185790c0e29a422f8f509b43125493d8009009a3e948758fb30d6a3f9c89b94989b234f046aecfaf19963c7a456c03118fa22b403a807305aa05946a848ab839e044a11fc84d049e22ac11f4d5b90d615fc41b4d5184020e64a23802525e5353e29d88369a8722749ab4d25913a1662665c03102da462c2c081d12459328e1cc8201008204e409e8165004a01dc16a944698fb132c26486350af231f264cd18b20325172649c75715310c46039807502ca0b549984261861a0bea024c1ab02a2524c024826106221fa629b8f92862301247b0804904c2010470c803101161fa44428883110e0c4443087b526da132c2bc86351f26324c64c8f0d18fa03ec0f49181220644941ca804d25ca170493c81b3046e458c37486a113e23e1a64ccf8f291e3cf2649c7db1f1d1fa6a408554862301241308e19110a220c863886126da15e41888f928e8714c40f885d321e2180a188c6b30a621a0c18892e48b9b1734450426184c201248758f610a961a24045874328fe1fa49338f8e8fd351fc7c38031110a218426588870f6a220c435804d26ce4a0c03a87c591ce0af40b987c48e8751fc3a18883192621ac2cb92c91f0d1d0e9e0853128fe00c499c86071ade35ac7c38f81009a2e84a278f3d09020fdc0de85c10e86080c786816d24f603cc3d987eb0fd209440d04c93910a221c43087b526da15e43f1816525063e1a3cfc30d0a391d464428883110e21846a1883a84c3012470c425fa31616040e892d310c90126024825f04c21d4499b90eb1ef91d4612f804904c22214444888321da20943a890eb0f3e43ac0188861099618dc31c936d0d72204c86386831076177c6a78d511df63dea3a8c25f0092098487587510f3f14dc7be47518f3e097a130c2611af63dc2130c6b9006222144448883218e204c43090ed104a4db426585790c6a3264130942b0ea2324c77f8f6f18fa46347b24c938062132c31b863926da21ac6494751a85600c44428861099618d49b685791ef61d448c58c7d1e0d098664c8031110a2184265863526da15e486386b90d12098477f8f6f18fa1a0c04c85df10750986018888510c2132c9b688870f6a220c43586b90a6a4e4c964936725060b64391814711ce2314815826102e932669e080990f3d324e35c8c8da5921c8c3d047e38c2a16e23d0d3f11df51d46018888510c2132c31b863926da220c43590c70d7235746ad8f731ed64e4c96493670d0615ac47387511fad1e7e298888510c24db42bc90c70d721a0c41d83118e9a3492130c107009a00c444288610996221c3d0837928dd012612f804909d21ae413083111af6437c6c9431180622214444888710c243b441287b526da132c3838637062213a43cf87db0062221443084cb0c6a4db42bc86b9194631f43f18d168f3f1e7c6c9426184be012427486b9278202642aa8c8d0d120982646c6b909d24f0404c8555110a21849b685790bb2324c6d08c8d1996345a640c6bd0ce11f8e018888510c2132c9b688870f6a220c435853527264a0c96487e326cd23c68788c808f3f00c44428861099618dc9b68707110e1ed4444882521da1ae429a879f1925012612f8c9911e201226c6c6b926e9012635c8049266e437c7da40498d7200c43dc86370c722214444888721da20943da8049062314dc3cf40498d7200c43dc8635110a21849b685790c7218dc44490ed104a221c3da8049062231f486386831b1a20ec7d08757286536362ef856d0e6a36e46de91f4862321849b686b9218e1a0c9ac879f1076177c7924049910a21849b686b9218e1a0c44387b5102600c43dc86370c721f6c0b6927b0afa01dc004804905b20bec17f8fe706ee1cdc6de88b9062123c664c86b904be4f046c693370aaa156404c86070d7200c43dc86351b220104032808b097a43ec9e0853111e24d64101858f0bfa14948e3943c9f870a3c3194d918a621ae40f885d314d218042bc874d26da400434148f19f4223c47ac4d8d9932098612f93c104c135de30a8d21a5924d3c94142618d72221486386830e9a21849b685791116))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc31b8639006a024c3df87b503fe0b5c16c92fd1bf209143dd8143020e024c3dd886b0f861e9c41290ed21721ad429d8c8c820f012427792fd0af200d4026807303fe21ac7e88167011e3c8487491530afa041c0b4810b1f620a1c30b8daf1b6618d416a914b00261f547a98227047e069a0b8c14302ce0c64024803501264ae43e141439dda37e40b88185048a1a240b38fa50133012401a80930f7e1ed43dd886b0086041404784ef009a07fc47792fd00e60b5416c86350af24cc45f08399050e02643ce84d902864a32118c1850b1e35720b8c31902ce05c47178f1f1bf2059c9e58230854b188c87f9007013d08c603180450036003c024803501261efc3da8167011e23bc97e911721d201cc31a857905aa08c40b2917d05660c2c2278443050a185c7d74171809200d404987bf0f6a0c640b3817105aa38bc0ff8fa484531a1431a866e83ff13bc114417182ce3bb49e581671e3e0a94186804925fa15e447786370c7218d401a80930f7e3bb43da87c30f4e37e40b3808f21d215f40ff8d851b123e8c17d82fd0c2e0024143828900e6452c0b881690026089c3ea8f4683ff15e404987bf0f6a1eec435808f009a01cc0b280b91f5e185c55f801503fe026445641ff83fe3bfc88c4abf861607fc88c844b050908c615882b322f20c2c1be861704610a9677681671e3e44b42a58df9017609a4136915d270e012497e857911de18d401a80930f7e1ed43dd8167011e43a47d2804d045201cc8a9810d02160a1c55f91a9054a45e28d4cafb068e2c0255fcb15068e2afa8bcc2b10566452c185837d04630e446d28230a2a74cb4039514b85620acc185845122313d76021914a9ddb059c18c8e2e9bf30c647ae80488633031418c4ab98d422d1218ccdf90a9213fc02c84e30092059c55c85a9006a024c3e190b909ca194c87584e9097a00f41798eed244a3ecc35a83189bf337e40b38f76a1fb14243f450e78b3e16ea7fdc37d027537e602481671bf22ae47fd803501261f0c03690e69ff701641518337066a36b46d4817e9bf3012401a80930f8244ec3e1806d02ce2ae40c48ffb1bf2439e7d9887f24553fee0e68f1e9bf3059410a850904ba096c303848f1b5a36a435e879905d21de40bf4ab980b22cba2acc59f0b6906462e981b482cf064427981671c320314024819102ce3fec6fc854909d60164271859b0b3a13942748f611f261acc29b90e70f861eec3df919d21724b948b688850aae4ea43038f8f0ab23c340e68d6d1ad22ae40b28b2ea1cf35ac272803521ca4b540488f0d1f1e06dc0dd90e71e792ae601a868115721a0a7fdd0eb1bf306442768f8702cf1ae40b34dbda1360c6e839876e82cf01240c884f309d600d40b38245018a36f4032854909ca18fc04987c30f76467485c8825110a4ed46fc85571c6e4b9466086830d261cd418d85dd11631dc4458860c9b7b064427984ed02ce03147144d619ff6024a0b3c049011e059c0774cc18a6e1a5a42ec4ed09e638a20b3c167097a3bb40c884eb0a92016427284e309d2012401a80930f8642e43298b2f0b5205fc18cc6830e9a51b20b3c049032213b47b88059165e062401a8093233a22143e190b90f7613b427984eb1b32365478d831910ba3eb42ab93a925c24b947ef8701098618dc0b3431985e6454c98d416f83124f1a0b3c0930f8642e497087350f7e45b487681cd01ea044c12c816f02ce0d4c1aa831b0632330255cc7010e6a130c31b811301eb03d407985cc8fd318d498d45598312163c9734191809206442ac90fd0fd21ac43598e191ac2188c01a92ab01264bf431a87bf0af21ed48a784fd1b7a2ae47c4514f8b7e509433c4d61a29e00d404986b31ac243ac7c347e9809215648bc87e9285d45e6a17914fa1d651fa55cc03501264bf43dd87bf0af22ae289bc63f24892f3e29a8d608ab3012435c803501264674442855925fa155488685e50e9a181c299850b25f64cdc3e190ed0af243f489b914f00ca3ed42ff911903f2079c8ae8fa126b23d641868bcf082a0d4a8a7c09922323eaa89bd0eb0e9a181c04c8fa9223307fc2ff50fd809206447aec08f01dd3c261f283cc83230314784819121d652040248f09032200d48758093233a22143f4855483233c242a484ff00b2138c2ce84e509d2012401a86b901264bf43dd919d0af23f4444293370aaa156488686070e9a17948758dc11f6a3df40c88b2f0ca60f340c494691e4e2d1410a86a123c23d62784c059009243f488c91371eba3e2435985370aaa22148ce8b2f21ca0624784428f851e196289bc509006a024c477919d0c6a221497d86b1224b0bcc33c511991de444e31a90dea1fb012401a86b9012623bc8ce8635110a155442e90df8a12435e179931aa04b165c2da50198c6a19e20a8d25d25f5012602480bf02a1400631191129ecb0fdc9584f25830a07d409a4eff8fca0a120a8c1511d253bee2c8839d02751a7e34f86a30ce136f629b85351f11054602480bf02a136e62f284c89b431d5c3434151809205442798d91818a37520a8c1511cf91f9e44f87e714c935760fc81369a4306140fb8399027131f696492830b2e059477847a191ce409453243af809a0eba0a8c1510f420122581cbd120fd0ebe01883af00e91e863d085371d3614d48758e8c95731ed44358d20915b4b242cb85b88f43) (ReplayFast.packedGroup 6 0x46d478d5271a37a0d1401a823f01262f3c94692b905da4b0c19986c1072a08cc10a87c122761efc8b687b525fa3c6c7cc8687839a05b4a11868704b50e5618191e084674aac31a91bd006a08fc1a28093179e4a3495c82ed25861b04a048333225a152c3df881b0f6a1eec7e887c30f4e010c803948306320e5405d804500c208cc03a9323079a06dc0b5846324e23664968c80105120aec17d4395842a1a847cc92931e950c661ca818b06314b0e01a8093068a08fc5e78faca5734a341a28035047e024c5e782111ee144b6031912ca527071c8fb528d85da4aac31a928989fa48b63658678a4571a8407d8f5ca3ef0fdc8fac2ff001606828f0c4b106e146f6047821101cd334e36f86e90e4a334a108c0cb042146a6377877a830707840c151a389ee1392854c74d215146566c384ef193545e61f09340a2cb3304412888920ad457e1e08658a2bb34fc6a083cca29f0c0c1b8514b90ca1f6408d51198e2a483a3b3c75f0ece173c37a85870b36211c2bb801909c54216842918aa20b186c29686009d6b011c8824ea79d6a0704753510ba896415a0c1c0fb030510b6247842ca19f076404b50b7a23e467c8e950078606501a7ecc7250f313ec629c942c9dff14fc02387bb0f7e3f4c3da80ad015e3ec40394c7b8c6a429a343c1d9021a104403980091fb1147636585470c9e3bfc97a851d05e9136e359868286231acc340421181ba136c108831109721b2c176861d01c631ec3438c9d1936401c01a8e31210f14fc1918a94a00f1b2c275861d09724ca41768ba122121e6433b875b0ef2194437a818f0b0e16fa77fc6cb1b3d1a1e30e86cb09724ca4275803509da3bfc3434f538f321e6c790c73f09121dea343c2ed0d9600d404987c30f7e42e440d87990f3619e4392873f0e9a18d431d8687099e1acc2bc8caf1c56504c2da4eff85da12e404987c321723bfa63dcde518f631dc99484eb09da378c3cc879b0cf21cfc31d86f50b0e166c2da431181ba0c42781c7571e0532c68de81b48623136c1088f2101c638bc01a8093233a22143e190b909d61b2c25c84ed06221acc9bc86830c0e1d343cd4311995e32c41888e2a9e43136c17684b9006a024c3e190b909d63bfe98d86350d0a188c8854a95952a024a76fc7391fad18b6961855489b70374071821109b618b436582ed006a024c3dd8fd30f861e9c76f8e3106460bec29f91949dbf00d404987bb10d623bc31a823f0cf219c427e863f0c0a38aa6c2c88d165a1e5a316c2ed006a23bc04986350f763c844358c810c7e181471444df83be4e0a26dc21101ba37a2108c2110972447c3e190b90c463612188c6cb0972188c3cd87990e7e0bb433c86770c5a18f432986f50ed2166c1818fdb06e212240c7421189be038c26d8f53008e0bb436584b9006a023c88f88ef25fa1eec3df86350af221ac3da807302ca188c884931b19023bc43cc8eff09fa18fc39f83710c0a0c0c3b48b2d0dca1c44973831102b6057c1428211036a170476f8fa321d23c5a76fc539106d136e76f804701c61b2c1a28035223e23bc97e87bf0c6a15e43da807300ea188c26d44df8c3a12e401a80930f8642e46c284de9b3f193c33b451d86621de428e4d8589d61b2c3cd874d0d0a18d48e044df806a024c07188ef25fa18d47a984df006a024c3dd8fd30f7e1ed4023807300ea0b54477863507be21ac1a28f21190218fc3028fa50a7202b45a3814508e60aec16d88051b2a366441944df8f7e1ed401a804700e601d42bc861d01c61b2c1a284db85aa059402387bb10d63bc433885970c7e136c26f8047233a22143df87b50f763f4c6c2853920ae02b45a38dbf1b3e468a6c2c0470f7e1ed43dd8fd31b0a36247d3853f015a2d1c7d8c14508e60c944004bcf806a2f3a7a9cedf11de18d401a809301c60bb479087bb10d6320431f8ee3248a3b72790c6cb05da3b9632786709dbf23bc31a86cb05da19e417688ef0c6a00d4049919d110a1eec43580e30d9613f4338863f1dca415c9228ede9dcb3b949cd8ed89dff1a7c3cc4eed87ee071c9ef9164917b467443088bc9bf3062c2c885be9b6716348434daf8a5a357630c90ae991b01942714be18e3e1c843494abf8ba607cc30048ad8d9219e2447c39928a918ae145862a8fab1b2430f914e8f7314b430c915e8d5f13a46c943a58d661ee218cc03509964dac31a86ae847f1acc29b942c84670064867422da6fe500434a411780160a1c08b417387e6481a0b4c2052631059e2e391f68287223c0b9928881330624597404982ce3e3404c8065009200d46fc80930f8642e4876882502d21ad4970874d152218fc0a1830d06a61a542478318828702642a4806509fa138c2ce8a910ca6012401a80930f8642e40b492e10e9a08fc6fc84e9097a059c0458b4522ba0854119822d1e3e050c0218f5121f6060c7d780f1215508fe024803501261f0c41290ed21721eec6fc809900ca059c0b486b525c21d3411f830d06a6123c548863f0d2a0c663b586230f2908fe7e88065168a08541168a910c7e3d440e090b7288905a60b381691f65069e311879882e3079ca284169a1d602620a1c6170b1e17fa083c5df23ed02660b38fa502e237e41228049006a024c3df87b50f7613bc02681ff25fa01cc16c8165020e04140a1853b0131050e43583a52591041e024817109de)) (q (ReplayFast.packedGroup 6 0x1a1c7494cb585da45fa63ac03109de14ec35983a520ae18e431b88851112220c863881310c2491c412886b09b64fc49b68be1284e1cd42b691f298e34d9c31a8cb489ab0134157926524f508ce0b3883a80ab030402a80c709aa3744729802f009a39bc0b684ef046618d499343d382024f1a1cbc74d0f2108ce26a8055018e374427782331cdd0c3e1f4830e84670bb40638dd11ca605b4017804d046618fc1cb939a86330f4c18c44d580aa134434480c705da31c464e8e0b1be631d426a8635197346f427580350d96185489183c7076a064c2df90e50af250ec3df44d589aa46f263ac0c71be638b49ef84eb18f6050a638c0c709de1a1a26ac4eb02870bb4916405580aa031c0a18dc9006e031c63a8c7105da13b482b88851112220c43088250992132c2c1857d0c6a18dc26a8cb58c7e08ca26ac86b0d6614ec26a414380aa13b41a2804d0062414465a85d90d66415c9c988851106221c430886b0f6a4db42659245284e49ec94187070c86050c6164cb5809a13b429d947b196a32e472a87518ea2415a828d05109da415c4428883110e218443587b526da509c94185790fc54146828805589da031c02a54938d9619e431a90d083571b2c0d55287809a13b44428883110e218443587b5099649149438074a0a3392c276853b1ce2462c40d888720a2154aa3fc7630f3551ee359927b24ca4dda931c4ef24c551d66658e90a50b4a149b3546f81f63f8a3f1c59702ca1f8a180c00b0601519e8a19114a0331b2c80c546587c20b6aa2ac7570be5514620c82fea8973d44a3a8faea2ab455418851afa35e0682661ccc3197e0f32a24c03d22fd511e2848676a877206c26750518c1239ca7a1c1c11e853bd682881c703be3bd29dbc15504792afe3b28abe8ebf1d7c9db5437839a075478e503b8dd240eaa19d0b7224550968538f1aa6634cc476181d31da5504e2c580fd026d4e461cc9390a127424c0ea81bb1c09501ea1b8dff038237c29efce2d21d237ca9c8c04327214f66023927aa78f161c2bb4171845e10040b84af784322bdc9b953918996132431a85792929412e29685d30b1e412a9c3c535255d4e0e77592111db941560e69054a6eb18d4a3d51318c7e18d48988604879f15041e7536b8a8223a29afc57926b3140c9af534f96e23eb298ac3df008e2d1c05682bb26294d3625c879aa68303ec0f081b291f323e40d751838a16460a998c1d503be3afa997cc2d028e1f82996c5250c054c6629b8eea8d1b00d404987bf1036132c3dd886b1fa64bf43468fb085fb447c01a82fd26994c560a2847320791f863f08174a5f7140c2c78613108e45ba973c1e102694b4e29e8f98a5a308649b952c38312223a95dc50109c51a363468d42a5730e649b78025031204d2849d0931c1939067208866a55718d49fc479f8c7e1e7a6a1c605167a490448782c1053a350c462528d88fe1aaa938c05f237148ae7988f9a9b130cb46c44ffb87063fea8dec05511de18d417b86cb27f146d60f58beca10f00d4843517f86fa0e0415650b78e4e19da0d5c4b103553c2600d80989b130cc41e6468d921e1a34302405591de18d402a4d1b83aa07346fa405585da1cf402a4c6d83a6075470f4bcf843247da413c6cd100313e49ec47d58c6a1cf628188ac8e37140c8b7468780aa00d404987bf0f6a140c97e857911de18d43ea43f586fa3c221e7c4f90acd0c6695d82da85fb024c8ce88850f763f4c29c90b717ca093c99740578962118202ac0551c5e01548de805705da0bf41fa8b45079e0c648da8045009a0a8c7d34319868a00d404982fd05da0fd43df87b510361f0c3d38687009a07fc0398dab1b4e36a46d68f1f1f6605ac89682a3063201841e6846325a11a1e5a28fa4879f00d48de805711de024c3df87b500aa0bf417683f5168a45b43e187a70f7618dc31c92fd068a1a2443f88370ada0f3c0e6816d236a4b5ca1180770012013402583d305fe362416d873d25750f3e97e803501261eec3df881b0f6a1f0c3d388ef0c724fc401a8fa5009a0f3c0b5807287eb00d4477863507ea0c3404987c30f4e24448da43f5861a024c3e187a705f60a1c78f804306ae0ac217ec2ed006a024c3e0913b0f7e45b43da92fd0af223bc31a821505fa0fd47cd871b0d8244b4a048687100236a49158f1e9003074c01a8d5a8e37085401a80930f8244ec3df916d0f6a1eec97e917f046e08d43438fb310d615e40458da91b5a3c7c02180fb1eba0f34031882713e218fc9cd8fa487eb0bb4181832885fb085401a80930f7e206c3da87c30f4e23bc31a8345061a0cac5e78f9b22fe4fc417d82fd00120a241fa807302d6200438d8c6d0d420c648da8d1aa2ff074c6adc0930f763f443e187a723ee3d425e7c30d01261f0c3d3900705f600248da8f1e879f21ac9cd872110d614eca138d5b20f10ca636591e084671b2c338405780aa08447bb405585da08cc9389431237a08cc93888ef0c6a00d40498bcf0a960ccc02a80bb008a1b043dd886b1c5245fc26c4055a8622f3c4778635006a024c3dd886b1fa21f0c3d3823f1c5232a410a8333225a1b04a0480a7068a0e547108cab194e4a4c6408e070c7e1a8426c83cf0012015c02a8329122149c611991bd21d62f3e01a823f1c6d08ce8de8345006a08fc0498bcf251a4ae496183330a9608cc93880bb008a) (q (ReplayFast.packedGroup 6 0x324256dc0d319bd1ff666f85ed155a34ea2f6c53904322b6c65a8cd9037e171c64e8c731932182437983bf0ffa220c452825d143a4de42f6816509d633942bc921121cd32d610c8539196a03cc6c585c722864dca6c5c089043214e46c58fd3242a49046508d8f1ba300e455b4d8b8f62362c0698ca09b17011c6adc16d264532d60698cb499a314e492d4cb5996a347c64e8c7e996b086429c803f196a328430481bf0b8e32643fe88a504ba17b40b285791ff532d66db8c9d8a7208645f2925b0f912b6e1dd83bf032a08e456d8cde96df0c140208cb495b74f0464e821906fe35fc0de8adb013a2dba65cc88326f132761fb8d7e99333f4c7e88af6991b0eec1df837f07062c1e12081ac96030baca244afd89e640ca56bcad71ad6031c65487ed19bd2b5e0608d6a956f0e041c184bd20592ab60f887d8952312f41c08383007640b2453c58f114d2a361e888d78822410c45b48ab83e61f62453c03b03123fea433c7050e6e215c429909f107e0e2c85f810510cb065410547d98ba65072197c13707d204f211bc1bb1e91050e7e683108097012c19780551d1a031c3f68e2880970cbc0a180c71baa012c19781430fb21acc444882500ca2a4431f8cc1061a2d1466f888510c20414279803126da132c31a86370c72219473282370a9213f4646859d09d20bd491648658a6e1acc444882517c2220c9728cdd02cd050e4328143110a4674990414380ca15242748689018e4de482b8607195213ac54886cb191a194c0a1859d20092196016925d0fb11fb627991bc8fb31acc29b84f30aa90cbe02a832f1f491a4e07d84031fc50cbe1978e928afb075ca2a432f80ca1524274804b0d120cbc2be8da91f5e2a4427e86530c9a441c6468f9b0b3a166c36590050fb115f6032854909fa1394646859b0b3a1ac419784e90d1236a4329864d0afa40140a186070d263e6c3ecc7630f26456c18194608d273d447818fae8afb36a42a484fd191a167403284e50d621a2432986930b4215f2349c4fd1b5201942a484e50ca603ec646859d09d23d74a36432f8c2a152427e8c8d0b3a019454886cb09d21a243298da9065d1a1e38a86f48afb13a4197d005028745843cc832f09162d12025c14300aa012c0638df70d66031c2be8dcf237a07342758e6f21a115f69e380650a9213a43598537018e46f487284eb0f86467464684e5104a221431f86530aae33043498607061a1dac5a2815f19524014453404b828601543ec86b30a6e031c1a284f300621a1c2aa8cd11ca222143ed88611d164db426585790b0615f431b883b0096073c0dc8e8128b6397a025c6b30a6e155444387b5110a01e4863804b0e6a136a3ecc6b30a6e13cc01883198aaa221443088650995012e93d804b02da01dca1192d70631044645581110986107c3424143818e38bc749814305da0154063802d01261efc8b687d91e2e43540b684eb0fda3e8c80c90a68fdb3c5c0e68d8b06060bb434487ed1e8e03cc08984c319711fb620781f3151a235c0c9839115f91f660a187d9286e152418182ed018e1a1c2758c8d1e3e05b43f6820b16022a3456b815723fa064a3f6c0c70d0e13ac3ec816d00ca15242728653191a13a4344859d0606103c17686cb09620ca4916832f22c218d42d490a7156e368c82d946d07222ab23ecc0c70d0e13ac34486cb0eca46a20a1c2ed018e1f640a18df31ba238b43f691bc82871f641768055018e050c78b8e891f4643543f6d0a7096b13ac80c414382861f643f684b51ca63a4464c8e608fdb050c3ec82131f36219c1768b01160e394c7488e61222a1fb4a2e4b079f3600b46ad4b018a9213ac6468065042a02ec1ab835d15ca2c040378251160e2a320a1c7d9028612d4a3a8e52896b031c34341439f36219c3ec82130d121b2c2a484eb191a0bb4063814315ca01bc54681570b52064c1d984b522c1050e1ab80650a9213943298c8d09d212f4176808b168a08dc1b3814305520a9c8b090fb0b520fc435047d980aa1a2406387d91ba2389464e8c9b237a13ac032854909ca1934329949719190f4e2cd83d290cf3cc40e78e528fb30bb402a80c70fb2219c2758f9b293a4dc43e186cb0d125142a36c6a1079a0cbc05d5451a17213ac0a186350d0a1d348d4c0650a9213943268653191a13a42ce859b0c2a51443c8946d23515276032854909ca19343298c8d09d21a2466a94978b3a166ca28c2ed0d96401491686150c7a1e648b087770de94a2680c868090cf13ac3448f171d12362c80c8cb88fb3031c02a90d50fb23e6a432c63525111f6606380310d0e394c0e792890c6a132c131886710ca21a43d387d905f249eca11800928a14a261769288a1ab1a1c74440558182015266bc0c71c1d01560638c751c1e31d402a810521aa335c63a8f76a84f136c85c8889055d435663a8e7299af00b4278804d0a76435404987bb0f7e21ac3da942700e6051c1ef883702ea15bc3efccd70fbd5256016823e98eb030463a547ba91e220a63ad47b09da031c63a8e2ea8f731d48de93c6a8e718d4a39543b89da46f29efd01906214f1e0638dd4a737081489153278d6641f2891c04306060bb41cc9122a3e7146c3015123827a00949b74e6f8c6a050a0b4c61502d131d606080551cde0414277853b18ea499c44290c710c220ec9b690518bbe136a737c4ef018e) (ReplayFast.packedGroup 6 0x43ce2978e8521a243547d080c924223b548c28f98a1ab1b24868852f1d0a00d435a85030aba024c88687c30e9a42e48768fdf0c6a1e6c456848f21e543460f38f9d1f02038c7b480db019e03847428ed51c4249dc3dd8fd321aa14542ad855f237a13bc7cc90d11fff193c7ff8be8a1ab43547d090e78a8623a286acf8101b63a140f38f9d01c63da40708e2124ee1eec7e980cf16e23b52868cb711f413ffe1ad867683cf3ffc76a81e7019a3da27ffc1e71ed2186c2968fff0a7e4b4c7d0903389f242ba7ffc1e71ed203647428fff1f0240cc06f8e20a067011c99093b10f753ffe0f382111ed1079e0f38f450a5a3ffc819820301aa030c7108ed5043243445f287c90c26163c2fe85c11075434681980c31daa14b429f92d31f4213e46ae50339d0a428476a81e71e8a08640dd80352336476c3dd8f991fa640cc710921101c23e847c090ad8a7e48ea819c1e71e8a3a1401a90a11daa476c7cc84f90376466c3dd8fd3043214b45f2853f1aba3e827ffc1e721423b541228f131ffe3a1410480330c26079c7a28219037214b485691db0b823e64300903310013ffe0f38f4526ca15047cc8fff218703547104fff89de485a3e6cfff0f9942862a2936483cf184c8048f9903ce3da429690c314d23d247428f1324c6388428290d122de03847c090a10d7e3e82868c52d0c26430c7a48f1320123e640f38f6914d23a149318e210a8a150c76a8fa121a24392861d0091f32079c7b485790b1e3c4c9b285450a863b547d090c31d0a0734931919b1c4243463dd8fd3164a03847c050c3806e40247cc81e71ed2035471090a389de05b48a091d2a143498c8728e210f7603247e98b251da940ce358874d21f1079e0f380d91d09079e0f380df1c4214b42e9861b0bfa15e48048f9909de4bf2804c54109f21ee27e4c59f0b790bf671085d903aa07240ed8f691e8a3c4c17e8f9b20663da404790090a7a3f22819c4ef006213242bc902d830a18848ba500989de0134018885f10d23f4c17c8073222e3da40478d7d1b024c547e4c0cd20110bf62ec808f1c4213bc6be8d81020a14d417e90091f92170481692af0bce4bf2816c535258940662c092dc9fc7428c59e462f890e0d02295c0352266133a1e9c4bd011207c42e9861307a614ac95e92290c5e13927a4c5d303da17f2349c5d70d253d1e01791529e630c4c54a4f25809203a257bc7eb1fa62bda77fc7bb1fa63f8477f4f178d6a4632781c6b91cdf4ea4730c885218e463272ecfcd25a90b0e2bc82c29ca707bc9d34e51843249026f9c24d2515374602183990569367e7418e4f038a39726c7c03d23da021a6c5c1c90121056e2ba815b020535d602092a29abf18549ed4d5b9abe491263dc16518f535262bc81189a7701942a484e49a3f07e40c28d1e830300ec1be838303024b9a699c37d0706420a698c0051fcd347e2c781389a2b13f46cf4c81809a4a0c99287b10c6a21ac89b8c8099ff0df41c1803f1e4933e61c0837d00860aca65ac5c125593276279933724da3f8264cc031006e31fa64bc8870f6a220c43583ae992306347ed47d983ce1f6263dc5792235303e2618118968f0634284911a9683063428485b6951f031c024496fa68a214a088ca8f0a9a04441a2896f01d52ade18a8ab696031dec3c84adb80624a1a55bc3131a1522a6304803724d6160428588a885fb13cc17e496f92de0da408880bd156e35245488cf895af14d496c4ab782220d144b780bd06d200e41dd83b1156e12ec56b8345077a0eec19c837f1a0235d435c8539062646dc60793a91a662ab46c74ad787020df429a8a9119fe1ae4a0d88851112431c87686811b1a18d436e4a9189da014c5484ab780720e041be830921852a4635c83131af12a3e0888345130f1534024496f82220d14452c54d0ffb012407644d589e213523edc4f124f5091e3ed824f048e2d023edcac904962a3a2f6d2550da10fee1fd82fe822335ac56b81111aa90da60448dd08223341c2f691bd0bda04440dd80950fb614e410c87bb1fa602b402287c122760eec1df8195047200f4275838107061ff41b48365010e059412e8551130e262401547fd92e225bc87d47db822208642f681bb214232a2088c5ed0222014c69d853906fe0e0c64681b7012a1eec7e987fc822334ec08885ed191a06dc54887bb233a3f4c4428ca90a720dfc1c190a1168e085418687db036a36dc29286092752365c9bc86b117d23702088c5ed02221eec4528c8d152306dc04a48a596020c0c8908d308223229408847db86fe0e0c0c841118fb63f4c2f6808f0a7215341bf83831a66323490385d3036e07cc68a81b50066439410a87c30f7e1f0405690b922da44ec0228007237a13ac6ba91e70222096a3edcfd30a721f6c0568d971b6e17b429c8d3b042a0dfc1c1808d036a2a442e092bf1a451f6e2f687db114b17b41de83bb07620efc01e9211156e0234843915c8fb701146db91bd09d60bdc813922d18f634522f6ccdf0bda0c1458045ed99be1f6c044853907020e0c2f688a5008a014c0238c97097a010401548a59fa60dfc1c187fd815a08540da85c1106d17b62f68d3a8fb71ff466f85ed0a721ec444188a515b61f6c6468d39190e182499c47db8fb634e465081e9008e356c68f47db9a7607a40f786090a721f6c99c8c7e8fb718243ed85810afa)))) (q (q (ReplayFast.packedGroup 6 0x23404481b712be17f425c89a484ef257c19585170a4e09dc13e893f1386180c3c685fc927f0d741b5832b04ee0d144af8957127e251c9438964a56b0aec8bc528785764a1a957ce7500aa39b2195c6cb06554a963c785fea5471454996482d905a3e6a94ac36724f912a628784e486570cac38a86df06fa19e425482f486570fa41cf818505da42dc25483e9073e047c73b815906fa401414692950656018c8c885190a4202ec0d9823ca52b0fa41cf818906fa4a54802506186be4184a3252959cee0fa41cf867704d6146428888e91aea039a948c0e7134a018c0d9852124014a0606d80cf094e2c1c4d2526b8e4a11fc1fa525d8d1e4c1a92ac47b0e4e0b3c1fa4a7b94f629f49004239960e08e2253c47d094e28244d2514384ea04a40c9504d8dbe06141cf42098252084a0c8c21303220822824d049209a39240e58e54a09b070c826504983b23bd281dc39f0dca040a135c2cd04d5404e2f585e9147909ae168919082b311e482483e924aa450c8b1903b04d600740ac49afa8ca1be4940426ba4ba41241f4847922c640ec13584bb0dc20e7c15c86e9165a223480991910d960fa425d837d05ea0d144af926b135e291c4d68a83250f1bf48bc5281a0c21caa4d7c9cb0df21cac47988fb2176202ca328995135223644d7526b8f220df417a82a724cb16cc33c525d87d211e48b1903b04d612ec92a914306560902673ccc90096339a92ad2551ced09ae13582752287497423c914317da403a8a1c51b0a42450a92fc745254949761f48479073e49563709162912b053c1f08894a4771d5c0ee858116a548a62d584e50b3d056623c901304d609040ac84bb00c6031c01580430325404e1469012a32304b48c851fd858a02e431751f78b2e3f6a8a1c513228547b628d88e88fcf14bc47445338a6a00c4277804d270e14cc4428883110e218443587b509924b2403a857b028e0f7c3f38598a3cf13ec2a087b88f4700c43d1911e827f014c29e813ea35b14e48db92e299a314e410c80ad19a21f228d4c68f08ea1dce39690730ee5461629690aea2ef0bcc39e51758c1245dc9334143828602528aecf2f010d456628a9280a2ab1fac40991f6a2a7431c342449f893e1cb248bc73b0edd235e1ee86ff11ad237e347876f0d76237c48b5143a01e458c07d85d70e9144de0239022a26714e457b8a1ca25b14e49638554a24349049369386a22b218494a510f8d7e200265cd2e51971430e8aa93789fcb013429948dd828e3f9224fc8dd0d75126e37586ed0b3e0f1c32c427188fa09c412043a1893e0e8424d509187a2410c94b5059850612ea7d0cb2706922d8a4e3c6ff136342449194991938e26441a489b09f3b05b48e94f9983aa07347884df387b637ca63ac24518e93e06172912c9df7010c77d4f6984ce522a571c53f15c53d1606191149e2703ec9484ee587c24ff276ac1552569352e0888d4a902b14f440a4e858a9a497a3a4c08d0e91089e1bb82269c43073c9d141238086048a6c1c61f215d35fe40f83509a871dd43524cc18972438a640cfd310d6350a09fc6ab0d4a0c3431f813e95b31acc66043af80663cc20f3cad91d0a32047d083af03ce3e6c9088f9909da46f47c086b902a1320656c8e85075e32047c080c7210e3b52346c4ed0d1932060f38f9b15b23a1435b8c8102a300d4276815099033e6456c8e85006a079c7cd86b70a6e0ebc2808093210e1f0c76a882528f234ea56cc3af15b202f476a4ad983ce3e6c64085370d120ebc01c8d831afe029c7108ee51f021adc18e833d24a646dc463881f20ae4de4a0d84db06a60d4427586071f321d3424782d500be021c9dc80d1013a05fc3ca8f690916095c1288ad89dcb0c14710c0a719021a241d780391c423da47728f9d0a62029406981f11f023d1411d831d04320cf45b64ee59c423da40f38f9b19021acc29b83af2752220c06992531f01388606883ae990332047c08fa1075e079c7cd8e211daa14e477286b928364c4a772c1e71f3614e464091b71f01388605e83ae95ef221457b88829903034c1d7c1e71f36430c74291151daa14e471083af20b23e021d7c1e71f36388401884f3221e3e8436082ed19022214441888710c221ac3da84c9099618d41d78ee51f3132068618e8501ae3da40f38f9b1c420bb418284f3221e3e846c18d7f24ce3e74456927d1f323c4c0b68c80a21f430c74281e7221e3b5488ac0c10091443e710804703ce3e6c86ac6b309e60c8c6bc50d18aaa49948e950c383ce3e6c71087ed011e079c792505983ce3e6c6c0c4f31afb14e435c91b70aa922b627e851c8a6714d4278905887fb432459242fda0fe0ce20f3c3fd05fa3a146c08d7d03ce3e7486885330a863e842a08f990a8a3b5459287d10f9221843e587b510de430c2bf888085fb43440f38f9d115a388401690d51f320ff42a285431daa3e847f087c9233a0bf404850d58a820ff61fe88e8915b0ff486881e71f3a141430f90af1f4223a406f85450a823da476a8f9925aa0c748d643fda1aa3e8435f85030a5e3a1401a85150a1e079c6c18d7f0c3e024c3dd88ad01be03347108ed521e63e641fe864f221e019c034866f0eea026c8ac50f389de1fba456c52f1d0a434401a850301261efc3da90d51f420d140f38f9d1ed207548798e2101ca43ac7cc84ef03fe23bc16a86351159) (q (ReplayFast.packedGroup 6 0x1c0c5b24275a1760e3a104cb1116262c3c8d293e8814309d49fa407d8146270c583846319ce49ac4af8089014214c4187827524b239dc09486e90dca1bdc38a806d0c2a47ec9a9852100fa18c414a808306362e4c5e1820917fd0c6e18d8bf709862fc218dc72b11e623ec85d880b094e130c18d8b8f09c70f8415d82de86370c6c9f48c1c894f1cac47d880b171a0f8416f82bb17750c6e60d84c3183d01f602f807d0ab10c3e13e80a112be0c3c3c592a4861f028467381c70146270c29884a724fa0c3c4af8b0708c649ac0ac861516622d6c14d873b06350c3e05085d90112071c583846319ce49ac13b815912be181c18785ff0aee49f413e82a705360a543c5919100f620745748aef09c62bd240ec81d14122be459b8b670e761d0257cc3e12655282647e88b50c163d14464c54d01d9207658e8b5516a22d3c5a683e10df646a218dcb5b163e2d2c5ac8b5715e21bf4347831b125d1d065b38b2316be2bd41c7868f05760d2448a88df103a20242a680a705ba01b407644e38dfa1cac47988fb2176202c1c78b2715f23e8415d9464835b2ce459b8771122a23dc95b835f16660a8457440a181420624050812d01460df458383c521fe06b413b904906fa2c1c1e290ff014204b405181ad04ee138c39e87fc89c70a9c7a140a181460df458383c521fe06b40e38ce71386129c1f4819300da0e7c37b80a126a62b94587872b07c223ec40582df05762bea253c3e9032601b41cf86f7008202249a980a5052a01ec318894912ce2504104c2bb0e560f84a4241ad82520832051cb0708fa05644af80a30a2a14940d881b504ea496473b81290e2a47ec9a98fb92385028e583847d04ee05640d68513036206d473b86e90e2a028c18582088147028c104c2f3238506b6583847d19ce49ac13b815912be123c0d6827524b239dc09486e90dca1c542718791094e08249a98509094e00f42da80bd1f7201ec06a91c3056206d428d859f245218fc46486b10e82400c767904d1dd51d063a08a091ec23e4c7c6860906462f02504c313177a2f242f28bc08e831ac477944e3835a04a413a8e770e2a1e3c2d993530cf1129e2e985fa835b138c3c7874109c61ac46738159160e11f40d8851b035a006405d83e914120e7c38a86f712be04042e987e5038e49ac13b8e67245218fc33184a703ce123c185827d0326035459a8ef31e5239a491d8f049e532d645988b5b1deb1cac839838e9de73b9c7c78fb50a7e4132734c60924763c7a733c95f0b691d060ac8b0708fa0fa450480830956064a271cce702b22c1c23e81b10a3606b400c83e914120e7c38a86e30fca49ac35587910b6616a427141c7960e11f4673926b02b20fa40db87410f1e071c50481ad03620e7c2d480190a36149437187150b661aac271c4e31cb7196433741c792be09dc9358ce70e820a043c7878d038e270c583847d1cb606dc04480411e8a0294288852f01da020403d92010a1e40ea72dc2a70e821e3c14d9264838f06dc4d292a3038e143c8f94741836e2c1c23e8ce724d609dc0ac895f1de63bd45048741134a17fc8ac88470f16071e355830b03ce071c73391931cb6074c7944e679cce074c79a41c7837a071c7348e7523271ad418a8bc48e833bd40c48740a287020433a47418e823bcc13b87fc8e831d0493586c90f211d0604481b71dea09dc779895f0f161d0493e8577052a464403d8f4501da2004035504da88a5104a4c4741836e09dc7798ef5025a1d04040904985363d0e052852f0ff91d066738b0708fa3bcc77a81b704ee1e2c38887690e823e54044811f025a3d0c052850f0a2214bc81d920100f61ff281dc67922fa020c05d80ec9e8709dc779878b160e0a9c33c80830a0613f433880ed11d6196277acef3036e0c3c7a18ef503cd3d0e0f381dd03ae3c12796c31322013bd67bc81cf1e453bce2558b069c1b4bb47a74dfb9f3607740e58ef29b3f464c0f34b0787d209dc5834ce784ee0fa423d8b07897641341fa463187d24644015803d03250a3e31884fd0cb109de13b895f068a0a3c176836706ba205e40b8b0e93870fa408f903a927f252415d8940902f2b94582928715f509de13b80830dd30fa48a1428f8d960a3a253d1c303590cae14682b0851f0bb41478715094e1ba4392893f06561da43c8432b87d20bb41478715073e129c49f83c9023e0cac0db827709d6257c94a884722b24be425c8577240201f428184fd00d646f467345778a2214842fe44a786fa0fa4176828f0c761c5425385cf073e047c13b81b712be16cc2d585ff0aee4e92253c3e905da0a3c38a839f023e0aac1b3832b036e09dc0ac808309fa205c1e084a7014a0304288806b2401205e13b82ed07d20a3c38a839f010609f427e815906ce0d7408f81b7250219741558635065605941fa92912036029406080450a1e145458386a9102e079a4b2c1bf1d61205e8d5881703ae072c6fd8f2d264e3cd240bcf55037a4c94706428f8ce250241b3832b036e09dc0ac83e924aa09f404181930a0613f4096881712ca0294060850f0a221454135926b00d61aac147919092cb047c0db83e906fa26940738a0903661a84290826a902f0fa413b85b306ce06dc4af837d0bfe1c4440b828d2009255e82489571dea076c7a14957a092367a4a3c509032524fe2d98276865709dc2d985270a2e) (ReplayFast.packedGroup 6 0x1247ef8d05118e3f4c7f041f98d7a1ac41c0837d02220ffc98b87d9088a06dc0fc81fd1a5234446868cb7189e050c8ce8635110a4ddc279930d18fd111608886bd0d6235ac1ff931706fa347c6948d11088a1a0c340874d0c6a2f2c097830a888b04443ec8d0d118e23447e9913d189e32dc0688c7f1fc202fc67543ff9a46044422283ff03ee079a1ffc3ff02211116088844519fe36ec8838ce4888b04442228cff19b20ffc0db81430c6a33e2222c111231a231c88383ff022207d40f0948f197d0ffe0218d3287d31a04155c635025d0a660248cb2852b10d424c426b8bd21d620cfc681219224020adcfcf263d04be0209482823f14e4798410188e60514419407f801a067c17f407d89e604b203dc07d00f60fa4135892e80f7063408f807f00fa110c222842f088e04bc1cc807b02b6040428b85271abe40bc4a1415b85420e6438a840f004e14442908d5f0e8206cc195852912b2259c4b4894f12820a5457c85e51385040603d807d073201fc1558299025e1294258811f088a10bc01582a10e2a0df431d850902b642dc08188b102021bd42eb88e082b71b244a9412f80fa110c2228039014a144403d812f011201fc38a839924020ffc03e83990886111401c80a5085e01ec03f80890a2248042898083017a129408f85b502b6238612081b0902f00d485a84ce8e8312fc28886010b2914a64ae895b24010fd615582990e2a0df490085290e820a063a58ea484eb0a5437c8b5284e34e740d6411f8b5e01f4221842f0f0e09c4482894d023e17ac40b82750e4e2e3c5fc8bf717aa2fcc77284710d164fbc4794275902e09c4482811f0bd625343c3807d094a16bc221842f07ea0ae413a806d05010d7e77283e111c10a065c78bf917ee2f5477283e10e6611c447988fb2176202c3b786b505c109d603e828107d224ba08fc07d0b5e01fc223811f04ea0a845d7427580fa111c2d7811f085e30fc3c3835e823f01f4221842f088e2f6c3c3811f04e90ba615e906284eb01f422384431811047e4a6807d094a01fc20784710e7609d447989550ede244c42092a7023e0a843c78aee823f241413881c5037e1e1c3c7807d094a12c414083e906fa1c9c7e283f505a2047c0c98f070b660ba24aac07d088e1a3c345895515f2309492a8c6292ab01fc03e844707d225541508bb292ab0df492a8fc5173d253648282710f0e1e3c2d7807d085e111c4aa894d11e642ec4c885eb18ce0e3c620499198b60e3c61e495598ca17ac62b494d80fa16bc223878f0e561bf437c8c58920b01f4222878f088e10bc221878715fe25345af8b6316c209d44798904929b01f4223842f088a110c3c38aff161e2c4458986f90e6e11c44a688f321761dbc46c868b15f64954585494d8e562c3a482c6f90e55225615e946486bf317c62e827511e60d7a40bc2a100fd0c3e37e872a84e31e1c3c7807d09620a042d7860700fe110c222842f088e103c2478165129a0a842d9861504e20c3c40b832b032a22545c78b97171224145cc48958656065444a8bf717f22f541af91d7254d22561958195112a2f5c6018c05120b241497f92a6912b0cac0ca834912aa2414485889511ee0d7c5ec495594c22f22482c70313212256485890511ee20fc1af92a7180d205e5878b0516222bfc57286fd12a90c3e7858e7b20aa3d7a138c3e90502253430a85b300fa111c221878f0f0e12c403f82a10556064c2d485af088a10bc20780a5017a144c13881b10cee49541878f0b1ebe3cec0dc8816861f2bd41878bf5171e0d245de430f861e2e5c5c48b8717322e54381847124b90c3e1878bc7112a2db2187c34918022f5c6018c050dfa11c41874af597f62efc1a48b9095df16cc33b4a61a4aa19da11bcf6f046e3a2a469c0371f6e16048a5432b91a60cac7318e55037239c2504d01f09e63a42458c0c9151d01fe4a6807e86570cac8188e4a865707440df8e4880ff0fa413e819300f601fc9a988b1065601f24e1d39d13b90cae33a872708860df4252832b244926460d692a10e662f724aac73707c24f724a9c0ef151e03aa4a6c39900f9251e27791bc925f0e640c948b184d601f41f48399128d207629780a484d712cc03e412d8a72434208fc07d0736047c0968443085e111c1be872724aa0fd416687410a521d2c752826b13222532294c52927411d062938521005518c631886788dd300e409746319f8a19ba081c15b020615cc2da44a79ef23a5c0dd8f5487ff15cc2ca427789e650ba03ec3e904ee01f41e0827d09750c6e39984771161082623783fe838f11dc9f441ad883627720acc72b22d61832051c94f12b225ac4b386fd1de900464b08011005502864a98955005501f6051807d0142071c5838463078a339c935827702b2257c1be8209094e1b4c18d90ff0f1606b43188b5d05421d02318c95f0da606b418d86fd16aa2d341c782a1122a2bbc47b835e894f09dc104878d0fca028c03e80a1038e2c1c23e83c519ce49ac0ac837d094e43fc388895f031203bc072854d168a1cac79488fd116a182c2ec85030b6a167c37687688ab31a3c95944a7838e2c1c051807d014249ac0ac8ce70412118c13b8b37161e2d9c39d829b04fa1e2c3a0431b8df61c1c5a8420984ee01f41858208861f24bc53088f28413257c0e380a300fa02845828b0708c649ac10482958dfa))) (q (ReplayFast.packedGroup 6 0x1eec9298e090a8619ec8c284eb0ac613dc3f78e0086e707340e08f330586037c0718dfc858707340e08f33006607640db863306e61d9c16180cd1d610b0e296861b019a33d46798b670586038c75742c38dc6024c3e190b919e633d4296861b0a0642bc75d92e105863f7c3a68eb30c6a1394882476786e62d6c0e681c11e66041475380cb00910dce5ad81c11ea207640f38767117a140c0db81c10066073479986330a5a186c8578b6316c21f1c5b3837318d62d9469f47c78e5234d46a085bd0a7a0c740b287c696cf503ca1f85870ebd2d860238b6096c718cc2968503039a0704799861b215e1d9c45e8033008e2d8c5b0cb61237e3faa5b1c1cd03823ccc319863b0a5a140c30d90af16c52d9677f809296c706dc0e681c11e6618cc3b388bd0c36011c0198b631f8618fc3de87c910da3fac3028f4c96c745642bc92fc8ecf06dc31981cd03823ccc30d852d0a0615045ae83cf025e1d9c3718033215e2d8c31d864d09ca4bd427085fd0b4a19d404f84a3050a08548df8be496c714fc7ac48bd8a06070401981cd1e6618cc30d88bd16c6038c2778f38917b14b430d90af16c6038c6968d2b1e723cfc40a88bd0b82491a5b1c52d215e209c8438f3e8ecf1d9ca074b6189de3d325aec7290e4e1382319c1c103b63d52272c51b0a4a173c3268633003613925adc7ed0a9a01b4047898701d12d66087838a96ab05542458fc496a70fbc2de4b5184024e9a5a7c5110a3223a24e3c3d7138d2d3629184c1097e146431e865d1a861bd25a5c53509e2499a59cc53101492cde15d834928c92cce1608691053921160ab92288ff311bc85f82230ff22112598c2bb068e0b6a593c88d165a1e5258fc4671eb52c76000926e962712e43cc415b8a720c8c54a80050002056c17d4b0f9fbe231c4688fd3227a3fac00080929617017c280808694db011c29c803109e629b2583c0fb03d200fc88a42098e6e0822582c0b920c903f607e8043040a0e642c5813c95df00d45774aff8062407497b465780d2195c2724af98706060257ac29f0cdd2bbe3f792e895cb42bc3278fbc956f1ad49d54a618a5e4daa4c8c6b908892606698809292b704240ba906724652556211810f0a5125361f189438df24f72497c3dd12330924945490584a63d6a470c3dd04ae3cac99548a78e0a107c1c4489384b21262448c3d10e16260420e88930f5a0e2a440c27b10670274109482f88ee4d5c9f4889d12311f760d487d9817208ea36cc161261d16160a2824f22d1110622092488a531c0c1c5882f0f5a224448685850db21d62293c13702760e6410744fb8a8213ec2b345178a7214dc723444789de4d9a0dfc3bd07760ec41df8cc3037e33621d7c1d5037634e2035c3af1ad6036c6b5806b237a337a035c29900d632a42778d9680d7337c1d7812f100201ac434913d0a2e0a646db8ca924ee3552035c3af025e20040358d6b06fa36dc9a18d6b07020df431a8fb705da348c02182ac80d7149c2758d6b088e0c0c15483af053214a4067852d025e184c38d851900d514a637786e70ed20ebc6b5812f0c3e0d9c3cd45279ad6111c18182a90c6a0ebc14c91bd18e6333401884cb04c621a43a6875705f233640678cb30a4e33147ce91d3196e05942c78ffa8a4f1864097934c888f35ac17684468a2f0ebc0718d6a888f1cf41d743ff8a7e22021f4c2d524590ebe6d48d6b16de35ac088821119bd0a6614c80dd1ad50a666b5811101c236a2035c12f077a0efc1e7856700d60a621d2c5ad0f350e0e16a873c825f1b2c09742c3805a13bc16192fc86d313dc69d4181805a060404942aba23e3f347ef412f8d9204ba0fcc31d0a7e4eb2097c12f1b5106068cf81fe825f04bc16a86bd0d62198c33682f3030201240fc8caf191e31dc18e92531afd07e601884f303f24e54022931d19d6139425e80430533147c87d41818d621af409786630cd219b417983bd02220b541df8181011201048e4829915fa0aac05f806a85570104044838106fe0df41c1829113d6280451b809d20b6105c0504299897a34ec87d8045053200bc0fc4299995e323c63b8537156e4eb20fcc4f300ea4e543da8d0b110e4dda0c0c1811a7607e46398cb3005e08fe279939483f300cc92b87bb0f7e1ed40fc823f09e6323c9298c7683f332bc68584f325ed060657e8181006e054411f8d9c830331cc667802f272504be35e86b11ad606040fc812f05320124685853907d20ebc6724299853200dc15583a485330444062837307fe234489e844509da34041b492570531111629b88c711462f8446887d71fa60c745718feb06a64f0c23592e50fba1ce48e543ff86220aae31a82aa87fb1f748e543e981a20442155c03d290504be35e81f9030235ac3588049025e32bc63b9253118e1eec155925718e50aae1558310825f04bc685804709e62adc6bc412f89e6525482b88851106431c7e983111fc218d40978cb283f335ac35e86b11b6207e40248c9b1a0a3f843e4919d218e447c1f48cd483f307e45478d0483f31af46b58db103020e041be831d0a7e00f415980370c6a07e47ef83fd1b0d07e61b48a9519a906066b586bd03f236c468c83ff1936229c6d1844503023412222c0592371060668c8cf90d7a36c431a853f06fe3f7c46388d1106e44f42e085c71a6e06049028d4b25aa33521ffccf90c6a) (q (ReplayFast.packedGroup 6 0x3e8626084bf0ec63d0c37a4f9d802e009c4ac813712ad3e6647f909a9f03005c25f8027210616527a6c3b9078a12ea7a1c521004e1d143ad81b313493ce60958f358e1e17e2798c70f18e517e625f85f90b293326664895c9e5711f40aa82389e5317a43064f078e5a23cc85d94009c2b13bc70a4eff802225a277ec67f0022106c5054ef38d6639fa70ac4ed1c293b2e37f893291bf237c4d64c0798b6301a759ca6f13e6107c50f4ea78052005c1594e91935a19fc4d44e839d0619fc535905b13e53a0e4fb905b14f939ae4da905b139500460148017003a009c008867f12c51a1e26084bf06fa1a1a734cb2d18b7368c62d4e678e4a1e4a731c23b02c5395659885bc98bf0c541918eca9653130425e8c5e92670f5c59442678a42009c0da8267036518be499893b0c5e24da727c3e30e59392e1f183db14491db638286f913f118be37c91a50e66071c48e8691124218bc344876c8d231a449594e49858a4f5a317c2c50c5d38161ee849d10ae23dc39686f90df629ba700c4bf097a1b8a657c9cd195e27226feca37140227ac20c89c69b7725dc20c89749b6323fc42d8b9e9b47107c20a89e6951b283c54689f8973f0f642328415173d2d662328415092d237e4cb841f13350a0623a88de837711fc14041a38376068a5aac031268d2cc61f78b54815311cc05443af8e162d620dfc3af037d1f7613287dc960b0f64598436186c22c121eac3d52139224608788909b3b0f8c93f4d7f806a132a6b0c63b238d350e2a091a28413106c104428f859a0a3a6a0c03f28ad34fe1ad91fc866b0cd47c04d3980d24eea32bc5470cad15fe285857e87a713dc1e94d378d823ffa433c41910cd041e381810681eb0dec07a4d358d665162699c51328790ade29a82b6915307444544d29805e4b3a025c24500953446556944e9a1706cc1954cd999b228f211bc511097a3e5c9d38236999b12fc09985f5199929660138521036629644fb8a0d12c6290c83689889a0b251420d89b69a030a0c13c895c99ff10bc1fa42818a4614841e28479050133e652384c314dd33d651d8a7309862922679c9c5098626f2675c9df098627624bec983098625f2673ca330cc62672672c43d1659336e28893a699b3130c52a4cd594ce130c5214ccf897e333638b8594999327bc0878a3c96df2dbc4f68109125533166438594998725d4087897c832f26240cb8a0c997f0d1c95a4c2587be30923d5c989126a29f452189f7028a1eaa62ec029002e1c3462e4cbb85da504265bcb2d187d32ce291851908f64a32657c67f1389325e288801706ce0292647c017003a09f4043469d8a22005c34e4c87802e009c09a85af02791a7613c80a487471c3c2ca42e3898212f434e88cc85bb0b8c1d182dc98ff2cb45074c77802e007481b4c738e4a1cfc75248a787a2229a635c5e512b9319e1cd813a98cb394410c8c63a2aa1f225fcc52117f1317e164865898bb1c441594c5b93d210644ff4c59a41a285a62bc9b9082a2732627c9b9082226d2620c9b5187f26dc20c89cc917b182445e4c3d8fde220a614c03114da13242658539192e35ea613c6b72835309615d8c1f8202205640282da8f7b1ef440a4bbf87c22efa60ed2871af1306e0c783f0981316049804c07944e27ec2088a10980b3f5488f4c0392a227fc20d8a268347002c0048fd11fa6068a5ffc05f25752fee191930497f3009c0d7843d03692406592926d266d068e10c81a284bf336c664825f197507760ee890103a6075c0e78e5497ef0f2c12046d38da61dc25fac6b503f20c740008d60874f18944608851074e0a72135c6f90e6609aa1a0c3b3076a02e41a08bf38d124d52133c47d04ce12ea0a6c10d02992fc639992a097bb41ac5cb4bdb88f60d745ec49b187c626c25ecc27d22a12f5e210841d18512f5635a8bcb888a136a0eecefd1202392c0ee8e7097931d143b44bc38826107461343ab8df23d6c39683ab20d124065e18f9912023a0a5e1cefd1cd52efe99f82e29767410c1d04baf87be5012472c3d502121c1421188e4871b04141c64b9f869a125a5ccc1a9081925562f5895489071c5c2df44418352120c220436387d60d8c25d4865848a21925cbc467092d110e1f2844309752e4e0b68b28972345445c7c40f20b52e2615e82e08dab053c49783dd10ae23dc44c85990daa1cb24a6c737129924f61f18b5a8ff3065c3fc4221a3f202ea0a6c3d527f502a6054814d0441161648d893d129625a44ac83d50b0a043482293fa96df043c085892296db065c1258f3296cb3d141954b638e420b04080494d8bd225325b0c14527012d6e834872c93631bfc08489b095ef1c7c23b824f028a05dc41e82d71ec124060e881d71c9d22f629c8af70aad164e0f6904a8b17162c2c991708f8f3f8418e853f24311b761898f31000a000417d8fcf120118ce39485bc86e70a1c36e41698b1e05a2161c4b321c507060e681c100663ccc16183730c66380c1088dfd023e01246ed476784fe021a319c633039a070406e8f328c6718cc1b981cd03823ccc0ec81b70092185c0f38765096606342848fdb21121e5424594028dc7057c2cf469b8d361e5233dc09321b24b8a272c05f165d0dce16181cd03823ccc0ed837301be38121b9c2c3039a07047998033020a06dc30d852d06e6037c643940719122d9c06680931bb6) (ReplayFast.packedGroup 6 0x426c47f885b16b228043a38b988d1728545178a3707ba00a400b801d004e1e54345825704a20964050897b1252496422089eb1f86280483588b68d1728ec2358a3707ba127442990bb10ae23dc51b86d30e590a560e2834108e20a5450a8a2f146e0f743be8a390daa236484d88ff10b62674345897b2516103c20f895f13d51a2e0e28a2f068228542388295146e1df451c86d511b20f7484d899d11fa22d40148017003a009c3458f2901411a2e0aa826902561a2a4cec029002e0074013824504ae0944050897b02560554345d353133a0d1c34548d9946e28e450a83dd145e28ac2f2932b11fa22d446c825112f6238670085b491b3183451746d58b7e28543be8a39098212fc36a841f082a27ac500871720511b565178a37142a1df451c892904b23dfc58f897b0d170d844eb4295825e28545178a3b08d628dc3ca83dd0d161b54494825905291b565178a3b098200a400b84bf003a009c46c8a2b1e7216940508a2d04ae1b540f3897b0ec609a46ac48d987ba11ac0148017003a009c99588e111e623fc05090bb10b64a5c128897b08824122345ca3707ba04bc25f84bd0d162364515932b11e640844dd925913d61044500844112f623b49ab8a2c9377103c29085110052005c00e8027014217f420e841313d628043888bc891b3103c0148017003a009c79c895f014210744f5468b898200a400b84bf003a009c2df870f0c661bd43a28a010822104c4f585f9014111c61a081c50f3211c41a081c50f3511c62388341142a07147ec84c1097e31cc3b1871113d63f1446c44718682285451b837d06fe27ac500835f8822416a1a0c3410f020d043c58a31068207142888029002e007428c80270ace28dc673835f06fa0ec41dd89eb17b212ec1eb8929048a09b413c897b014205144ad435f947628d451b85230a320d7c23889d70d561a3c1a4899d13762ca414d8a3313d60b0491988f3207e42ec32286d70ab111c61a08a310a3207142888567146a339c3458b3707d611c2673c511002e113422584b3172302944a94b37946a1a2c1a081c50a3214442b38a310982005c25f801d17210d7e1a08a3b038a28d428c85110ace28c42608017097e00741af868b166e2e4685b876300922f6c2388087096e03b2345c4c1097a1a2434588cd14652cde1f58523098212fc28c84710ec64be46b9447188f628dc5ed84bb125209b41f1909b12f623cc85d937c86bf0d0451d81c5146a146428885670e3e28c429184c1097e275c355868f1ae635c43b180491da20d7c16a8b290cde18d457f82f31c350d7e51b8a35097a2674a1982bb07c20ed41e084bb17b22cdc1368929100a04044bd434194620d7c51c8341146e1be423f847117b224a472788f3107e2e4444684ba972314840148017003a009c136827912f602840d7820923322802446c4bf097a0edc2cf4471868228dc23f84b308e224a444689ba88e30d7c1a08a3708fe055c03d8b9113d50d7e51c8341146e1e1451a8519038a14442b384c1097a11c45198fbf13ae16f413e882f133a0d2415d835f00da1ff4518c367137523665968a0088e30d040e287850a3214442b38471105e16f2446c40f0052005c00e8027088611244f589b1014120be1b5808104fa1ff2238c63f06821e1433b4341838a11c44ce8a3914761ccc1a08a33146e1e441f082e32136275c479847527c10d0651c8a3b0e6628bc0148017003a009c51b87910df20dbc39588f311ea42ec4578691038e275c4bd946904da0d0425d840f071e09ac5008433014111c651c8a3b05aa11c451a8ce7146e1be48d287330d22071c9aa89d712f61a2469f4471838a1ac43c841c5a05e40dc51b9043147607141ee83e307ae285449489eb0f1a16bc03d8a391456055c0aa8a2d105e25ea0e2ca37146a28ec0148017003a009c4468a1506d60a0c3c683eb14721be4399872d11e623d441f90bb115e23644eb847b0976103c3ac89bb088610c42248a011bfa028423881c5217d223651b8a351476130425f848f0f26426c47988ff207e42ec42d904b081e4134500837f0e8a28c44f587110dea0f144464a31a09a28043a2840f1476148c0148017003a1464013841d014226ec2fb86a701361aac4eb8a3116522ccc519504d882227ac14d89baa09711ac24b834b13ae26ec3539049871e2802822c73708ca42fa821d02f206e1dfc51c9043053e26ea821ca350cfe28c281bca37205e19e48178a35133a40dc50a878d0f0e28e451d8ee511e642ec46c89d70c3e11ec1ae902f009240ee33b83390ca20cf281bc99d07c240bc51a84c1097e0d34035903714721c343bf8a3b08d6426c47f885b092e42dc37a875b207627ac15389baa077103c38684111792280281bc48f146a1d347728e670f2623fc42d8b9f14021d1c34389eb2063107c82e502f946e1e3c3c48783142a28e451d8f0787ba1be4783501d9ffe2912801c967083a27e27ffca37098629aa7fdc929098624c27eac3dd082241da7e7c37d0e221bd27dcc73b08e2130425e85590ede3ee44ea4fcd87a210441c44a13941a284c2ac89d294e73f344fb491794e6245c5054fcd93fa130425e85590ede2744344868b119a27d27e2c41103cd3f0e79c92330e5a1bf44f649bf88d611945094971939626f44b889bf07ba425a7ded287136517e609985f89f731a2434588cd1441)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8417484d31216427c47b8437253648cc49b8273068a11c221bc43713f1134e097826505ae008417484d30eda1c9426084bf0eb21cc4369c63d0de9134e2f2858114b6271c4f742e98eda29144f683dd0e5a08de47a882b114d008616b80a1025e09940e28021046e0ba41a28cf3089e4aa2241ca030986282a174c725098212fc38b813320521bd466787310bb20ba41ee894285d304cc66785d90e2e296c5078a6b08ca1c043ac890d10b60b84369893685c3392c449423780420b5c132877d0a421444300823714b6259c14a8a0f1ffe29ac12b85e908ca291438089dd0262243449b885b1c96126211bc2650efa008416b83dd0df21cb447f885b046e120c0978725098212fc81486f50e620ba211bc3dd0a42144430080a10262066c48c82e083372564261896080430b5c05082650efa1ac439285210a2212fc00e85190cb61a1c3988747004218040cd83dd0df20ba44228237213623d44578fcb0eb217a44ac81318262333a11bc6f907ba009c29081b30e62295c503895d14961194269872d1eb623cc122883f218208da174c2e9140e24b44ae846512090ba637c83dd213623d445787590bd2253c48d846504b23d6a0cdc7310c6a296c4b38a0f04ae17a423282e9126e392c24c885310b220fc45a90bf0c22066c2a7901485d329dc25f801d0a3212f44228a4f09a63ea2010c2650e4a1a1c3ba871505ae07141a2802105d21b4e094920f089e272a174c345097e12f415085bd1356167c1a3922f13c5008639286870e62005c00e83dd0df2008439688f5115e1d642ec82a10d92021c0248f2501da16fc0fa8cce80431c9434387310cb612fc00e851902522114174802112150ba637c87590bb2333c2da42d784ca1df40e28725150629741ee909b11e623d447f883f1056216c16b86d30daa2844232849904a2263424593f713f61a1c39882e88dab1df439287470d0e416c4fd46d38efa103c3698a11090a2c9a369c41118ae0a9c4fd42d7814204bc3be8a8314ba0f7484d88ff10b623d441588f3107e1c9426084bf097a29bc2618a4705ae27ec38b90290dea2844398877705d2103c209895f12d204cc21ac39f076e3f22174c465217e12640ca824504a209644c693b712710b5e3be89cd27ee0dd481f83dd003a14642078495083a10444b48a110e8e0cfc20489e5131a02ec1a389ad0cc629e41608b63053a24e418e82731d89099609780a104ca289c79883a118b1099650d80a1144a1c740e2874d0df21b4c50f84c3256e285c47a88fd11fe20ac457902b05d227fc21a871711b226e42078c030daa39dc1328927053625e4725817716c20b5c4cd42e9943e130c50b84c1097e1d1c81484850e2e0ba2369ca1b0df21d34392872b11ea20ac45788e10e8e121434382e993d24fdc2079162838b04bc05085210a22130425f84bd038a286c51286d30cb628841d08a270df21cac47a882b115e23848148713142e17ec2f286690d96266c7c284ef05d1238651386f913fe10d446c82a718ad236639b8fcb13ba285c2ec85e9199e04cc4a846d3838a286c0508a25025e130425f8a1f09861bec50b8f31144e1af495b88f511fa22bc81586d30e2e238481489ff137223642078c0312be099414d892712f2266c0378e4b02ed1b4e09784c3142e3cc495b88f510561b4a470c12f1e62289c51286fb1436130425f8717205227fc4dc86d511b327740f385e9089e254236ac027081e300c4af8133013a064470085bc8da7289c8ad843593d2316c9fb433f8e8e2cb49f3836117f1071605084c1097e0714122877d086a296c52e83dd0df20cfc52a872d098623fc51e885b16b2281c8148717093b52244f7433f94b61df452e86f907ba04bc392833f0e5a28f447a88ff1056216c5ac8a070e8e121434389ef083e4fec94d8497172e3324496846913b625fc05c81a927e510d621a81c504ae259c12286cb08e31b244a9809d139510d60e2825904a209141ee909b11fe216c1a08435093a11c2345c017003a1b2c3648669009203b41208155010d127624586cb0d92012412081550b7911c61ee877d131a2d644bb86bd22b510d670085a512390d0625f84bd26910b86470897c838b04bc05081c514b60f74170833f147a1bf439688ff10b60d021d0c70d18e50d061d0849d081e11945968a06867f296c1ee84c1097e3cc43898a5d20521be4503872d20d62d62170ca5b07ba04bc52a84c30df628f47988e050e5a0ea4234846711e625fc4ed903f1c020b8c525833f14ad07160e283d907ba0f444d589f90536272a14ac725098212fc3a390290d0e1c5c80e41c58efa07141d08fc1093a103c2338465052a27944b989d308421d1c2048948852b1df40e2849d08ca3f04877915b12ee380476a85bc838b028442b88c111ee202484d81c5014229ac26084bd052a29dc3318fbf13562c144f1429585c213bc9bf829485c32e2414ac9ab06da1b24024908113c60b049bd82f31c2907163be885711ee426c5418859116a202425e865b14ee071414a8b890cd226aa14ac4f309de1b247b641c58cd226ac15e8e4d05c224dc27982730c2217a44b340a1838a28bc1a08a1508e20a5451b83dd0d161df451c86d3086a00a400b801d004e2d641d08fc11402103c210897b0e8e102405046d39472285451b83dd0052005c00e802704ae0944050897b0916) (ReplayFast.packedGroup 6 0x840548133021e1e04511410f81520e841bf802102662834392873f0d0e27dc1af810e8267008408780a9074201ac392873f0d0e144428c8133069a1dfc2b386b9052a26d414f8996852b028425e837f1b0e13bc64d905b08220bcc4cc413382660284010810f01520e841bf87250e7e1a1c38685110a3212f44f489ff24661dfc47e8567143622d42a88d8709de326c14a8d1905d2285c2c0860a85d312fc2ca8f350eca254420b8f9a852b007404c41338f0202a2087c0a9074201ac0108a7d0f0228941a6833e8153008429084c1097e02a41c281330f0e0a54207810f06c229f45128a83148a0f443899029141e116422d8465013a09ec2d785f5126e219c2ca8df305d251bc4c587d913c50d860548b8f05290b5e05c9098821f0a5420780a902661e1c38582d706c2289491989c711ea160408788af13ba25444ff843d13710d8601080a9052a0b5c1b0948914f90d86054829505ae103c1b0905b07a21c2c2078363126e106442b8855213e22bc1c583af0b02259c4ee8a0f087a272a20cc2e9092e278c2348ed513150d8e1e8870b070a4a6c086882b0a522ecc54688550bd60934174896713161f744f1436181520a541a68b8f067f272c14f89aa85d30d2c5cb4295815204cc3c38295144e079c2088b2d14210a563c3829485c312f431a8017097e009c7cd84ed09e6387430a8f9705c2291440b85af0e263a042ca809d02690b8600b8027097a15e42c0907b1e1d0a561c28e6903cd04ce05480210142144428c85670f3604cc53f8a5d0aa20a5416bcb8f15050a5623f8f9b196e0e1400b802706ce2f640a68225826a07e42df414d86ce2f6400b801d05ad04ce010879b08fe146428885670152028400b801d0266296c1eb923311ea20ac17089c106ce2f64496814d084625746808294829b1c141c28635097a3e6c1c5814d09da089440b809d1d010b8691988f510560f5c3828385081e0e2c11284491381089608281f9199104ce054870500420b8453e83d7213623d4415822500420b8453e80a907ae426c47e902b0f3604cc4e480a109e6008423f836717b224d40bb898904da12ec44685bc85c3008428c85110ace02a4050855105c20ba47cd841918fd0ba62a8879b0a42144401384bd0966272c22484310c0206cc4b385e91f463dd47a784ef04aa06e4716893703123c72170c0a90e0a028491988f510560f5c2a88133044b103c1c441f98a420d82099c0210f3611fc28c85110ace02a400b801d1f36108c20c8cb706ce2f6409982d7129d04ce26084bf20521c4c2df40a9804202842888519015207e423f87870ace04cc4fb876d13de27e42a8872b11ea23f445788b5044a26d400b801d06ce2f64491826512960b5e13c8295813a0d8c04380ee84cb17a412a8610844b26d422484311296279c2f481ac826700840fc87870e4a1a1c3ba84bd054204cca19849b078e01ec2de41f981520084392822513d21a1c3a389ff054e04cc62b81f8844b02a411282a70e4a1a1c3a38021026607e420a89b6846f0ed41f39432844b02a41128021136a39a414f8236844b02a411289e90042103c11b829f136908de4fc89f7098212f44cb8677069a3efc0e289d0844b103c010813303f31c943438775098212f47df8b2903f2288c53e89e113520d1c0e241f98e4a1a1c3ba8b29097a13047df874703f227544f189d3132a36c477241f98e4a1a1c3ba8b2903f20d2c1a4899a83f312f426087250d0e1dd432c82b9165207e451289af133507e60e282a71395071637c83dd17ba1cb2054c0a913f504ce150867681530a9c4e640218f0a1e0c13282d70042107c20a80a913f20a5450740a981420b5c1328021083e10542108237038a1254248840f0efa1ac40998da3136a10dc3a3919908120cfc479819512ea274481f87f5068e02a446f866313ea0b040fc829d0cd23aca0fcc1f9044904ce25f84bd05d20b8438b813312be10d2174c7250d0e1d1c15389b685c31be40508cd909060b842f2815885c326f419f89d9068e0a6c4cf42378e4a130425f894b129e1d1c81486870e2e066a010c2d704ca008411b82e105d212721b0c7130e810ba613280a105ae008411b82e107ba1484288877d0c021db435884bd213623cc47a88fd207e22bc45a82e91296095c2f48f5b163e18443ac83a913a213b42a786d70e6a43bc323924b1f550ba613282d7004208dca4482e194b6259c4fc825707a2134c48c84991316119c1b089e2846f0b5c010876d04ca0ba411b8a5b13f20f441708a0f0e8e121423886d509a7134c42b4471890a1d1c132846908e11b5624c825108e32e644c542e187a2119439b847114d60b8436a89dd0bb2272c453809d105220ac41f8855217e219424c46d59216134e84f88a685c30f44082812b0e1224dc415885505c111c623284bf0e26229c41587ad10aa243417089dd126e17640958594846f0b5c010876d04ca0f7439688f504ca0ba416b802109a61b5411b85d911fe216c479883f0e9e39ac04e847113ce119485f8f5b05c2065412290bd124511c63a3843d067e10244e8847112e91b5641588a713dd134e457882b0eda1d644ee8731114e279c735843d067e10244e8897513de11c61288b1e85d30b5c010876d014209943be84c1097e0ba426184710e3233647ff8c2f2052179484d89c3090511c60e2826505ae)) (q (ReplayFast.packedGroup 6 0x43e36587fc818b031401084c10052005c25e810f0f221e541b786bd02ee1ff40a080810cea19641e3807b0565050601080c5021e1e540bb820d0042043c3ca80c502ee050425281e682ef12cc0f341418042043c3ca879106de1af40248e4907d6198c09780c5015214842888017004e1ff44a984bb00da071c0528443026a1d0436f86f70b7a3cbc0af81410352099c0bb8a83126e259c4fc88e504aa296a0bbc72b11e623f481f90bb2056066c0bb426793c624844e889b11291071e03687910cc604bc25f8207013a08042ca86df0dee16f4797815f028206a44e5872b11e623f481f90bb205605dc0cd89e5038e25ca0bbca5f127605dc4c7419b966629e40e38984821f00842918519021e1e3c0cd86790212099602483590d5504c621980a4821f02a42d780210c4608343c986cb0c460992062c021018a04c43c9810f041a0db4132c2f30ff9083600b801d010e48b43fe410f821e16bc0544131821e031420780a90f1e066c2d7813083371e3c99d4131802e007402480ed010e0fac25d8cb30211043e062840f004202a400b84bf003a12f43c88795025e0dbc3fe8131021e0fb45ec812b08f206ec133858d041904c601080c50f221e541b787fd081e02a429085110052005c300819b0262482a0cdc7910f2a0dbc00b84bf003a12f4087c08707d612ec1e18fc8818b008405085210a2212fc25e82450c461e443ca827d04f218042de859f0282031449c8a8314de0f8c37d8b5b09e64f2a062c4bd097e188c290826d04fa09e42de859f078e009c0d7840f021e03440628d9f12cd043e3118521004e09e413681af09560dbc122840f0042130425e86bd1e4a19643ab869d0cea0a6c8078dbb021e106c21189e6821f25ac18d895c818b188c1b7806d018a323c33186f9097a12fc010827d0b7a167c0a08245127a18ba054c0a90c460d02054c0a1004233d405482650d9633e480e8017003a043c364804912a603b47838c590f1e336495b88f311ea42ec45781c712fa11f40cd840f22a2433425d419b898609ac4de809d0335043e80e80a104ca33e437c80a9147e043c2a6856519b21794395945f11f9043e0108265203a028467c86f9015233d408786cb0e56012447990bb053a1ccc3318a630d220cf4675429d8042099480e80a119f21be439588f3217633d439980a90cea0b8c67584750ee1099605487890681043e14e901d0142099451f86fd0d1202a40108cf50f16043c62c429da03a099451f86fd234a00840508cf517e633e2132c6890152008467a901d0142130c1328cf90e664adc479903f21761dbc95983a913b20a741718a4084cb0284054802119ea4074132878b18b1099637d8689021f0f7423587728153008467a901d0142148c28c80a9021e31641ee846b02121a2435582650986501447990bb0ede1cec24186a7137909962358a3f061e23cc85d89170d4e2712087c0a900421e3428c85110ace148c08486ab06ba339c5ed85be821319e4594866e815319bc80e80a119f2008467a8cd50f221e4c33c83eb06d62ca43448cb320b2103c054867f147d02a667c830f11e623d485d88af253e2fc423b8caf03363da44be402184ca02a4084901d0142008466a810f0e4a130425f801d0a3212f433c866f1f7e2ca434482e9017625f43c3877518b20f742348ceb069601ac70286f5048a093437b8361093e02042a6835f01d90d867fd892a85d3099430f8e010152008433786790212028425e85bb01022cc457e919484cb0424010810f0a2214642b383610f3620bc2df417787c605da0d4ca6b126229544c183e3049e2d6a084c7250352043c01082e9098212fc1b080a90cde2ca43ba86f50dee1e6c23f85190a22159c41780a1195e04241b18a6714d624c452a8e4f0aa223f445a826512c211240a64363821202a4010810f195e1c940d482e9098212fc1b0866f16521dd437a87170f3611fc28c85110ace19fc74189f7081e108c0a68962821302a4010810f195e1c940d482e9098212fc1b0866f16521dd437a87170dee1e6c23f85190a22159c4178a83127227ec499905b0212103c0a6896886c302a401086788353008405484c1097a0d7c0d483c10ef2396a1afc0a90042043c33c833f86ca32ba0d4c0210152043c19f872503520edc00b801d0c3e16bc311804922ba03b20d4c787004202a408781a90c3e16bc2d08623009203b4036836106be2a0c513896914a224e495b83dd028e094c834435f802219fc53e8a2306be24d21b0ca6f143e29ac498896106bf0f742108253075506a62d78ccd04f61e1c01080a9021e0cfc00e80270c3e16840248953013a18c40b1823b281606a40f38c5b187e27ea19fc37d0dce01ac1a2861f0c4604cc4a9809d195d04ce25f86151989043e3bf810f0152008439280a10a22130425f85190ace04cc1748f310ec6335466c85511f361044596848285d3146401085110ace02a405084bf097a0efc33c859f05d204446488afc85d3028425e8d8709de326c04085bc8267043c392873f052a02a401080a1098212f44f989f7098627b4798806b069619bc7df89d0821f1c9439f82950266043c3c089e8852b130425f8fce82671e04512410f815202840878f310f023162087c0a1004202a4288851906fe1b9c3bf87812466159c50d89ff1446316447a855105d220ac08293848153) (q (ReplayFast.packedGroup 6 0x4a82112c3d9213623d44159031148e25a420e83ae838f26ac4d68997133e25040ddc8cf12a9053601080a90046066c3fe8141002e0074043902712a60124014814d055a0084054819b00de02842908027013a06cc0dd87950b5e16a411d826704ca09c41ec909b11ea20ac0e3894b129e09d47e641c783ce104c5eb41bb897e12f43c781f92691066e00b80270c461e5413e827904490536010814d20020c244a9414d804604260a094108047050405486350042028428880170046007401384bd070a0a9c08483f528d6021c63b902702ca254c88c80a50dd206dc11c88d31a3a13b468b410981520a9c38a814100de04bc010801d02121e540dd842f07ca2f6425d8b2f0d3a3c92084c511002e007431181090ffa029404384391ced05060378669015101ee03780a90a42009c345921f047501be0108017003a0504037807b0cee05343c987910506066c04381c6841325044a8834d12c505360a6852300f602a438694110cee01bc0a080210a22007428c84bd11d209ac3558237073e46e410481a70ff909ae288851911d2012400e82cf06720ecc23d839f0f3246e431187fc847336942768d9280f701bc0a681410152008431e82f305e201ec10487990c46071a104c5110a321e342b380491e4a1a74076407b8f261e4482c83bb037501be1a2806b029a02a401084c1097e12f4176823904121c5485b86770dea1cc40378371119a1a244e583e11f32203c4e783e128ca0ea46de406f815208e41048715068a01ac26084bf00420bb485b86f50e6219dc0508523002e007428c8027097a0d743558659078e0ae403d808720c229ec54289e3126e1a3c140806f09da38aa11cc2ed029a264a104c14d0052005c909414d815218d401080a10a46130425f801d0a3212f4104874d0e1a0a9c14f90b70cee05343cc860704720d141ab830500d61aac37a86590e621d6c3a282b90c4609fc2bc85950266205c30f8105204e06dc80f907514120a74037826b20a509fe05482090e1a1304010814d047212f414f86770a32148c1ab86ab0cb20ae485b84bf068a01ac37a87450e620a9c0a0827e853b26ac4cc899b11ae265a13fc27f1332266c7e2899684ff09ac5128a17250e2752135c9bf07b20b6c40288092176215c50988b714e508e6010814d0f3202a4104870d054e0504185809d0266188c0548209028208e401085190a461c34260829f097a0f04a1986ab0616027424383370d1242dc25f83bb0dea1cc423183c3029a1e6415380a10b3e09945a780ed00da099c1ec8271213609ac47993e3149109c680182e084d70c3c37e88f3177e42ec1a6876f1501099e14e899e84cb289450b8a1904e225e211cc021029a02a4104870d053e19dc85b82a7028218d40508523002e007428c8265010e22c411c903b0d5508e63cc827f1162181c26084bf004e12f44668659078e0ef437a87450616027406a82390b3e16bc1338f8d09da430c7c4426784ce0a741358a7d149a09c44c4429d935626844b68271919e425a135c349069a2752133c99f142e0d1c4ec4265804205343cc814106163d145a7862301d9053605482090e1a0a7c85b82a70282008429185110a3212f43c683670ace01240a694330d5632cc81d414d86ce130425f83bd076a0f0437a8bd9097605343ad8f8122350826054829f028200843c9879106ce08241418f4d0152148c00b8519004e12f433b819b28661aac659905908860ec4132813b04ce09ac2918521098212fc807874b0da509ae290802705ae06ba133c14d0c322202132c36720b20ec410482831e9a148c2908511098212fc28c80270e261bd43a5900f067202e40d788e9029908261da83c120b1066e29184c10a3212f45ed91510d56457a0a0c0a902820a7c20782a11cd5050601081410f221e4c00b90b7033645fc1be82830a421124a0e826704ca082437c86fd148d099e373837d0265066e01081410f2612c42528791050602a42918521098212fc013819b0892110c21881b30e961bd437b87130412099600b8027027a1484288860312ce336c19542098862112410489ed13f6279c4a5830f0bd609c2104c449002e009c09e85210a22180c21881b3081e271c91983d711e623d441f882b115e08341d78b6f16ca280c5238f2b0412330a106c94f12b225a42c089dc833700840a08793033602a20e3c61f0ff9066e011801d004e33fca084141898200a400b84bd038e05041a282ed06060ca40358677216e4ecc6c488cc828300840a087990a221464474819a838f130425f83bf07961d8a0cdc623018b0124288895301da4e9c18482f30189050628885190f1a12c42b38ce68213005c00e89530ece3c92062c453282102a605486c90a3202a42889416815302a401080a10a4214442608017097e009c25e80c50e9a1c3c0a0819b02121e64358812f0d7a1b2c02487fd1e4a51ac3b186f50e8a1d6c2ca818503ea481409a80a5053619d431f81c70d0608342798ed91f4e1f1c7c1420d9c2632547128e2b088a378a0e3c049097a13bc2768e151c06379471684930b8e06a602990228213050406280210a46146431187890cf20424355835b0ff9066e06280210a4614643c5867902120dac1324141818a066c393866f0f1205020cdc19b0152031438784c1097e007437a875b013216520cdc12f2249050639391430c65) (ReplayFast.packedGroup 6 0x31428c802109d61d3429184bd038e3ea477386b9027e509c7da41c7804213ac25e81bb1dba1ae48968f4a83772b6c6bd419b8a46146425e8f3d1f0e3e3c767912d027e52020cbc13101ae3e340a08131017e03442908511004e12f47d78fa51c5e3b8c026853d274e47547a885c72045050609880d1002e035c05f8023004e15dc1188140829b12f47428e191f0e4bbc7674141804215e4275875b028205346d68d6f097a132440d8887195a29b46bd8d02829b00c401b8c82828315e426084bd1b6601ac64c84c9103632a46d48d97110e35ea098c13100421424099c6cb1e4904c601180c5162604c2011c623028200842d98511003a008c7a28d75165e03b2011c521004e050401180210266114438885ad0b66005c09b839f07720a543a281b30eb60a6c3c4837d0f1a3e844a98f9d12ce250410483570dfa24fc8bc41418042008c099809d0bee114413d81b70f120a6c38883850b66181c06284eb0e9a148c29085110982007428c84bd054e2f244a98f67068a0d5c35586710cb20f1c1e0887f04822cbc0a5814121b6154c95788851106221c7f9884910c221ac3da842b06ee05340258e98829b12f42f78ce11d1a15fc6ea414192a612f48de92af1d2a31d474441338042008c09980270b66005c2d681370a220294388852102820e7c1dc82950e8a1d6c0d98957128905060118027026600842d980170b5a04dc28880a506fa181c275874d0a42130425f843b0eca1d8c0d981410c6a188c19591d104bd050601480170562188c17689528267008c38880210b6603142fc87890f1a04cc5148a17144a249c511883111e642ec8108fb913fe11043a28979052a4d5c3948a18826717dc01184530e2209ec3c4878d19a617e41be80210b4e02843fe82ed06e202a45a68971090e02e491e8342815300a400b82b0804700842d98017004e008c2d6813b015217dc22a88808153008400b802903765042011c0210b661e3401180a90e8a16b44ac894b12a2246c385814107aa20ac47a923312cd02a601181c70042144400b8027026a16b45b780a90eba1d6c4ab80a5060a3bbc0f381cb1e1502a60108027002e04d42d68b6f0046071c054875d0eb637ec78e40a9804216b401187450f1a03143c486b916de2a044fb8a23015224d4521870b04a64242011c1c70042005c0138225004604bc03585b3026a16b40998b6f1a32343408886b904de065a099c027002e04d409789591296258c48d86b9021a3462011c1c70f1a031401085230a321e2401192f90d561a943328509003a009c31185b30b4e1ff41f88d890666398a011c225038e1e340108511098212fc25e8023078e0f241e08ea50ec61c3c05086230b4e1ff411e834505ce09940a6814a8047188c26084bd0cb21e24112878d0046185409981dd0336115c0f341dd86ca1ff2099c6710136115c3fe8357229d008e26084bd0cb208943c68021010a08dc099802308ad04ce010870d1d4a04cc1e28729010a08943c6809b151e0774132814d03cd08de3c48670844b071c1bf84c1097e103420583c50ec504c60988020838f148401381b3038e10fc8ea41dd84de1d845fb8ea4838f1484a0e8027098212fc0e3876323a9071e2908027035e09bc0e38511002e0294303802109d61d3430a8c87237a097a0e3c511002e2e42074c0bb0a12039a062c0c50e4a1cfc14a80210052005c07481bb8cd60ad20cdcc4f136d04c62848f2481d30314392873f052a5042062c7250e7e031404e80a11e4a0d141b2806b18ba3a92062c0c50f021dfc392873f052a008407486f70e1e1d8400b8027027a1424098819b0ffa03041a2836506ae07744a08949256a259a0cdc511097a03b41a28b2d029605344f489ff082e25420a6c1411296104c4f34141883a10444a74131802e009c09e8521021216ac13481af233204c40a089f9149e296c512889112cd050618788f311fe408442d8141029a252c4f48975082624ba0a6c521004e06bc7e28979143641b44a8414192ee4d5c502413193da280c7e28a16821312fc25e85b90dc60a12074c7810efe1cfc01085210a22130425f8027205231cc3b481b3077e0eec03585fd068a16c402485090ffa090c14240c58e4a008426084bf0ec61154035834500920d142888509274e03a2054cbc314450286284802080f72174a31406f94fe289c1a689ac80470c0c06240218a22005c00e80a900de1b2c01186690d920084153807b010e028492c8b9080f702a403786cb00460084153870d0d921e2428880171e4a029492c85f90b7d008603780a90d961b243348029002e0ab401080a11e4a027403d40a180de02a43348c7680f7008403780a90d96008c260870d0d921e2409780a1097e12f4a3586f50eb63e049a4402180de02a436580230cd200a400b82ad0d92012435e865b0f160084290801d004e254c062809d23aa0cf4808901b021201ec246410980de02a436580230cd2005c00e86c90ffa021c02486bd0e9a04bc358817f18de34246d68dc5179635ba011c5110a3223a401080a90046066c0a08511002e00744a987fd010e0534084847917b210c409841098282005c00e808700421e542d78109013a071c5138a25142e27a40dd8950838f05040e383d9044a27e45228a8312aa259a112c141038e0f64010909b11ea22bc11289fd13f627b44a587330842)))) (q (q (ReplayFast.packedGroup 6 0x11841e38357067100761bf8023004216cc008801d004e058c0428d8908c2103413d81ef12a502165fc93e6810700a401180110f36079c22c845b013a09ec1818952805300440118c068023020c05480110042158c2d8866d09d60dbc09786b1010a123c01185210a2200a400e80270cc2012405086010b461424087826d095612dc259816303ce03a41e682d3061a053420340e98022008404185a306de043c284856309d61ac425e8cad1b5a07746cd40a180220dbc0504011810a020c01180210f22004413c93cf01d2042c08740118106021401085b1004602a43c885110982005c25f8519004e12f4008871303f240a409a8399054e341405288e90a12052c1a28f248023020c04280210b62168c01180a90f221484013815900220434122826d096606bc8cc81310cfe29345068989028e1cdc20d87f88263004452a8a6714d6282c77e894c821b008c6578367038d042e1b5835d23c2079c5968c4081d30d9c22492a88153008c5418023010a29740418021015219b42d889ad127203a43338a6f175e23f48158ea7279e333c4b485a3020a09546ce8a5081d3008c04280830a42144430093cf13f648cc01188fd116a40ac47d880b11e642ec47f80830a4202142888601279e27ec37f837504f2176452e8021015216c449c866d135a0f841b78785150e2bdc1c7860d131a28445c987dd09c62792054c0210e3a021404180230a42144426084bf004e12f43c8872508fe168c2d88a5112720f8c0a3909b11fe02a4300858f0b1a09e49e7902913f628441ba80e9135a042c1b38449013a050425d81911b660ed43ba8659230e29e405c82bd13ca11b441e40a98046020c01085b11272168c528808514ba23f481580a913f64f3c6678969020a09546ce40a98046008404185a314a216c449c8147010a2974054896904f2042c0cb81051d95042e01189cc81d3008c0428a5d010600842d889390b4629440a380a912d209e41b5810e81530f8c12a895a810b020c2d680208107020c3c38083004606a4051810d010a291c52289590df21cac47a88af035a280c2178b2c810b020c05480e90046148428885fb033611fc04281a90146043409884c1097e160c085896912ce258c18788f50cfe22bc4b087152052417c207820c8217042c49b8935061e24e447a88af098212fc381867f126206b438a9029124904c601085110a3212f478c8f0b11d2142478e81bb1be904360d4808308fe03a40cd802301520824207810d09760edc25f84bd23750436207847f010a148428885fb0a32009c122826d0f5606bc8cc8131021a3c2c47486b91e3904365b7891b021a252a104c1a9010611fc074819b010a008c29085110bf6123c10484b31e222dbc2c28cc8841303a40e3c10f004106a607480a1804209e40874085802e009c04280a083370084074827d021d065e224883282b324d433f89308263291c4ac841b1405043e288851911d2066a074c36b06ba0d9c1a289cb137a3ef44c940a98f0a020a051c0a3148e25a42f38a5c8147404c63589588107020c01085610506028c0cd40a1802e009c09d80a12289028e0418023004216cc3c7835d06ce32bc4e5865d139a26cc05489cf137a247c39980a30ab102a65408a43126a29d43998691014741cc41840838042008c05480a3010609f40878790814702a427580230a4214442fd8017004e12f40748245096609e425b826d095604dc0d78b3510fe04c41cf86f70dc246240518159202628445418ef5150d05660ac8f22814709e405141599c1a008c3c886b102b104c601180170f22199c3368029056503a601180a90f220dbc0cd40c5876e45ca054c0230ac61e42050c017004e4442042c279026d008e5a78023018a02143cc80210cce19b40988029002e0284099809d05610216042878b015102160988279004202141b587fc815304c413c80a9068a071a054c13104f200840cd852306ce0d7428c80c50d5604c42268279091e06dc011802109d61d3428884bd01d2034c0a5887f015218d4a0883850fca07a494a819728963dda0cbc1971c1e38cc304917514b6268c94389da832f00c422f84ca81530d9c05440e986ba04c413c8021003a14640cb8e0101d1065e1b381310046065c2dc92591975065e098870f0bf232ea098c023018a00842758521004e04c40cb87990352082464b8367096247544a28f43134a1d848de8ce31d49082609881c7833600820d4c023018a065c3cc8131077601ac0a0834519cd066e28487fc832f04c4050810e82830ec40358345097504c60138021026206a42d580170b4604dc0a080d7017e14440528023018a13ac2908197038e06bc142844b0fca497c3c58a590d72066a0e3ce01035105662aa888510c200dc98193ff0e0e042c49b8159125906a60cb80230a4203140a084bd004204c406880d7017e144400b80a509d6009c0e38269232e1ac42dc85790e1e1af47c0887f08a218b45e48031036606a470c41c7832e14840a080210262034406b80bf09d61d3401381af038e1ac41048f3d1f1e44b47674209817e034425e81a904123ea477394271851082625e81dd1e9644b476e41dd806214d4157862d110e15e43da8ef102ca4a0a0d4c4bd1c6638a4a188de9286a06a20e3c0c50a3212f401084eb0e9a148c0cd81c71c6638a4a188de9286a2a6409f8e36838f) (q (ReplayFast.packedGroup 6 0x44149426f80223f1a135c011052100ae008802a82a30724799413d827a50ec09e854d0092054434686b91d79099e35c942c84cb00ec95c425fa66e2214123d19d1026260211ec54d00b30164075423985e64fe20b9cf65256205cc799405980b2026209ec13d1ce5083635b820c846f51ec82b41c58a720712119d00728e6448a0ddc4ed028104f609e80d3037504f609e8f60843f5134699875b1b6617f20a0d23124da415a09ec13d27820502106c31d1af105060a08f7084130c747b287a71fea204c3e78839103e23548568feb0b964f0c34c821f07f907e68788600838f2e8468841418282153407681c70d72506444290c70d72444c34041c79522071a0eec63f1979071e0a0853503ba3b1c27681ac827b3d8409e81c71ee207e4548868902823b0467d8cf70a6a13b435c8555110a220c863881310c221ac184918b1d3e08049c8800109b21a04341883b0c6e18e49b4874f0b863f5a0e3c1c7028208245488d471ee60c7410681ef044b0cf48d6899109b617a41848afa841b3dcc18e8f330b8e0ffc3e8881924a10826a1581411d823b1c10484ed184e0804442881310c20c246989390838f05040e34209a8563b047638e9f0d6e13b4604413d9ec207e409e8a911ee104f60a08ec11d7e14d427686b90279071ea1581c71edd07e60a08f6f15223b0a0eecebf038a3daa0e3cec31ef60716592926d184d05060a08cd7130d06ee0a08e0e835b0c5435b93371d0a2214863881322ae136a0d4cf651e6505760268fd310d64c7c3cf9244825b356c16084f1272604b41ef8c1e828305740a0419b8a6a13c41578d5b27fe18b49c988851106221c473883b10d61ed4462856d25922d5444e81470b3105060a08f71287639ca0cbc53509e20abc44281910a6505760ae8141060a01049df8f330a6235d40db927d27823dc429a81970d622b6c99c8f710a6a013401884f11e66176430688b31aa6355c0f38f05209e143407983fb0b92172c14588510eaa18e413141978062010429a84f1055e356c9ff862d02b2221439086390c6e0dec079823282bb3dc40a0815d0d620d1429a80c11ef23b1456d93390062013429a84f11aa6355c0c887b30f922d5403a931f184a49020c8c861251e20ea0bac2ed056219c4147922c82c7053c0b1822282bb0c141a282ed02b9058e3fb88990b3105762788535055e220c43592c9110e1ed46ad8041009a00c49ff862d16aa4e4c31a83df028e0af415882db050e20348158f4702e905067b086b91ee2050429a84f1006218b4a0c85791106221c43587b525921f8c5aa4159809a14d427882af27264ffc44282d50c6a49ca0a0cf7102823d820a6c53509e21d420a5c7a127fd050601886b9028213c429a82af110621ac964804d110e1ed40398147110a21849c982d90c5a29942bd87de828314d42a68f5f009235ec8db8ec2815b011c29c8883110e3f4c3da80af015a4bdc8e98321063e05143f8413d9cc2155209bc6a31e4104ce1bc837b0f3904c61238251049a0924549411b840649f404485d30215045601884ce821f06f45e7410d80923b3a085c01101f600fc90281af1e260904926815502ba4734202813482131ad43e340038236000c08a40e980a614f487a800323b502a600882cd05a200aa051c69b0f35028627b933c81071de4355406f827a16c409a40298eae079a013c555225e2212011c2071abd008630491ac803b2644340401789e2407a008c021003a008c008879b0052005c011801d067e009a014c01d002e008c00884c1097a00843cd87930ce216cc7df806f143e29bc5358931134e277c2338347038a38142078421082a09340418a0b0052260a037c4bd0982007401180110f26005c3388fbf00de1c04748867f1446278465f8a7c810b14d49c3926109b101be25e84c1003a008c0088793002e19c47df89ad150601bc4f286fb2569020e00e801700463bfa014c7470811007601086cb003a009e311810e803b008c00886bd0042158c25e887f003a1b2c02484eb0d621e543b5915b021e142409980290aaa222444388250f6a020c084809d03f6009a041c0230a4214442fd84bd02ca09cc05180831db62d546f34083810601f6018807c810738d45718e168053004404180290211020e04e81fb01063e6a014c0230a4214442fd827301463eba013c08303cd00760088023004216b43ca85630a1204cc365810f0b6215e402486bd09d61ac42908511097a009c3008285042a21fc9d3801d0aaa18b401488850062431c6f0918d1bcd0076024833d1f363ecc62f801d129100a62aa8b1d0c59009e0f181fb03ea07f48cc8ccf0052079a00ec0110046279421089d4802f005c3338020802f005c0118011074a008200bc5110a3223a400e82a7004600440108793003a130425f871520521e6c32e866b002e117413d810f068a272c4de830f11f623fc405885b004e02144d6889514f102164dc89b7173e264a013c9a9112a29d200bc4c1004600440108793097e007438a90290106399c34384bd0eea21fc3cd85b30c0e13ac31a8017004e3e6c2a9888510c2132c0188037010a04dc13d80210a2212f42849071021d02162848df0810700440118c57136d0076011802100221e6c3c985b30cba19ac1f88083165a12143a380230042169c0088e670a4614643bd86a9003a09bc3ee80b90482) (ReplayFast.packedGroup 6 0xfc8c6803122064e4c07d82d51aa23ac2148c4f10a6a415c441886b2592221c3da888510c21acc0e28ecd00621324265928327261c1c616814705b21f820d9c4d1035905d60d98d7a829b0134017816d029a1f6a083d3c1008214c409e88a5060a35d493e93bf036e041c2768175028238246328e2282eb071415a8ef918ca3c52083c531018213b46ba81b700820c149df927d278214d40838deb1bb637846ec86b320ae00dc1fb93ff110a388431a83852685041e026810709aa05b40ba4107806214d47568ced19d23a8c74e86b30a1a356c31694270c82041a0bad3250d6205d209fc1ad1d5902166f084d51d450016147813d027e021400292cb09da0b443608291110621ac302863f05e6511a168c291014e09ea148d2cb110a13b414880c71c890a46430853521be18d44c38e3d15ae131c78182d11c7215e471f94151c750a3e09e813f052202140028dd500a6182429a84f1169629c44428883043608744308fd310d6243c964924505821c8c1474291827a04fc965813d010a001409f88870f6a220c435888510c21824344853505a6371c278804d0fb60a449418e391e060b440b28e3f111e38ea169c8870f6a220c43588851baa2184304868905a504fe0428e97000b0b8c06982e3027e04f400286c1060a0b5c0eb92cb0eae0bb444288831092454c7e98635121e4d0c1868385085a0dc216bd2cb06521b041a28535110a220c443886110763f4c43587b50b82490410a92790c121a2456b832b05220b5a194d2cb05da0c141a2805319a2182434488831fa6243c1868329110e1ed4441886b110a21841488dfe8657145428784ed187a4b2a171c13f027a001496588831fa6490410a8535110a20ec2e08609235a014c6688ad704bb3cf493c8f0c800b04fc09e800501a603049658689068a182429a88851106221c4458ff310c2496c43587b510060a4463c8ad704ba3762002c4ed000906ce35c81b2800b04fc09e86890222229429a9267110a20ec2e0925b102615345478ad7000a3abc7508cfd030d001629a9267110a20ec2e185c524b6220c4358813218e182435c8f030d021a0c31c85df1e6e001400082ff05f6136423693eb0e420e9c42142d18a6a4b1c93341b38a6a221441d90c70d06177c442886126d904fe09e82e309da04fc069831a827f0c6c09f8e330d120ad4791413f9c661a2429a813f1eaa086472887c90f963f4c43087b51106154c01890b126da18e4168413f8d8207a407d8d750a1e144c28a81b30fde04fc596823390be08ca0cdc03103350c6e6be8f8e85c70b8c06982f30a9a2a3c76686b92832221486390fd0d01061e020808903d203ec90281871e260fcc40882ff050e00aa173c6b92832220c43588851026431c29a883b0d061a042e485cb0e0218dc44b42e385c2030477342e18d120a9e2a680491bce3b3401886b9033509960248eb6829b109c84a4085827a0b8c042814d04ca3a6c30482a684cb06ec74c414d8a6a390c72386090d6634d49bc84ed15ae38ec4428e3910c20c6c71e8e6f1c7e07ac1194085827a05341328609054e0534132808505c2034c7c942e192124b2a042c60900a613b49658085224222144418721043608744308fd310d6243c59e82c1051e38da132c14d03763ed20a6c2e105ce053417980d30c124de44428ad704ca0a0c75042658a6a34d4359831b1d5e099473781e684cb07a41848264863718249bc82e98506221214ecf1307990a0e2768813218e1acc29a8fe710761a0c00285df0c59053646486b30a6a18249bc8889104a2f844458803110e1ed4441886b110a21847f98d3515ae09746ec8ce9029909762768609053a376c0f48d750a2649e410a82331bc2075c2be828304b908ce1768232853b13b4304804d26da4c8c2bc8165194635046788eb10afe0a72173c53515ae4b2c7568885218e0b9c6f582f305d2034c76842e98d723c0c76b830907324e2434042e7a596221c3da888310d622144308ad71d5a13b4304853526da0a442bc8f0319463b5a170cee905ce0bcc17080d31d990b862769057111243b44428813218e1acc02082e11fce1a0476982870c6a5242173c4ed20ae221c3da888310d6221443085351bce0134018936d25921f6c99184cb028e18e483c41758c6a05d2171c13d05c6153417380550a9a2a3c71b42e78a9a01545a588870f6a220c435888510c21824169c54d05a60122171c54d00aa3ed208bc005022d0b8635b949a85af394c6f842d3868a0a42168c4ed056a474c127816b248241e47f142cd8fd6204c8fa42b9837a31920e2c1c50a6a1acc2769057111220945f080310f5204b215ac05309da49ec0b687b30f624c944308c812605008e298802285670b0445d90470c89015602a8048855f1ae477942a7a46a4de203fc81300fe20ea150c0210279077631a81dc853f0f647ee8b04853b1d5c894429581f63c4c1394293964a0c742f6429189da01340188fe5248a01d43e284ca825b014c82b86b3110635e47e9812d24810a3e0188fe526da04cc8f493568507059414142858026493a141c5791a810a061a48bb884ff075c4b2427d8fd2429a09ec13d1ee1058e35980530a6a415c11b8d79110a220c19392471fa621ac2e1924102c6135a13dc54d01d5004600886d8824300440904275802243ea139c0110e91048e008812284e3))) (q (ReplayFast.packedGroup 6 0x409426e42618dca4d220fac6171681071e99087bf103635fc31a87bb10d64a140c041ad891e1e6a0cdc60903aa4b320a6c53509e200b4133414b801a39f2096c7650585009e69288c4801b04b40138041060a4efc276800c810b526c0f3402789da1534042810d025a00340f885d30a6214d430a86010e9a1ae401340859afa0214096800d1afa35bc0e3412d89da023c26882d1011e1344002854d009204b40fa853502963b3475486b9006e15543168883110e15e443587b501a231f4148414b863604b604784d1025a001209fc0530a6a1ae481191ad120e1774865412d81a204b404784d101ae0a3a096c08f09a20a3c2768245029602fc096814d027d065e34185e315f505362a6810d0a6a1ae4604413f83ea376475080310d72065a096c195048a14d4096918b0b0200dc42f862d0d6601ca096c1f51afa3c32083d3bd1fb502160a08f9280e73f4c435832a801b0034039808501823ae2039c4d1029601cc06b813f00da041c268807301ae04f409f800d03ea1a2415a8ef680e701cc0068d2b027e34b40fa8eef005e04b479f84d11742053415a813c829b01cc006814b1a5e35ac29881fd04c904fe006808501a6381a099c53103fa35d2042c00d00e63cf2006c14b010a066c09993c1027e053400681e6829b07d40608eaa8267066c042807302964f040f38329001b06f4026853501e613543ed814d005e1acc3d987b10266003403c886b1a524b2492283870e4615ac15f86290c8a22fc45c85cb0a19066e0cd813f0182034c6f4419b80e604fc70c80bd1d9d04fe042814b27820ae40f34085810a134406b813c810b153404280730219021609f808500e607147c9413f8296134409e81fd00e601ac29886171ade0a9a042c4d1027a034470c80738a6a1ae42aa88831fa6222487688851092204c8638073029604fc03680850d721344039813d027e13541a28336810b4f0402086b909a204f41a281f51ca2021424a8d8d037a098209fc14b278214d435c855511063f4c44490ed110a212440990c700e615340cd813f035a0b9c5478d7d1d610b9e05e86b90a6a155444490ed09a201cc09e86d11b1a0b544428861006e132c31a8d7d0a120c5498d8eba835b052c9e081e70a6a1ae42aa84d100e604f4442813f0372204c424888921da218424a8d8d05aa010401b81ad099504fe1a28337029601cc29a86b90aaa221486388131092222487688831fa6066c9e084d1027a07d42a68e51027e2a3c751413f829601cc29a86b90aaa221486388131092222487688831fa6066c05e86b90a6a15542688073027a220c7e98e5102964f040fa813f03ea14d435c855511063f4c7288ce919da1a24173419ba7821ae4268813d068a07d42a6819b05d237fc02486d10626376a174d3c10d72134409e834503ea06e472882e9010b1534024808485d3010435c84951b1a098616a8681035b0fdc31a82ff04c210920cdcded1ca201246ec4073829601cc19c93c1017e1ae426882e91d6206b40cd42e9809a08346144073829609142ec833900e60ba219cc535029607f4068853103ea1ae42aa888510c2431c0ac86830b821d343018df70af24c0a153cba1043d099630b821e80e700bc02685351af61ae40ac88851106221c6ad907d0b961724863886b02661ed439086250d064b24039870111b906ce25981a682b31ae4427414b811e134400280d7029615340ac8f3b1afa09920acc54d009201040fa831b1d523b3401b80f30d72034414882a702b20c240d98ed2829714d40a580370b0218b435c908501ae3cf20a5c14b01ae0cde0fa854d00923bbc6be8e9c829709140fa833701ae08dc0a58f0c866f035c0fa854d00920cdc0688dd8866f07d419b80d11bdd0cde02985c70a6a408a0a5c6b902950cae920890f0c0a2cf423982c1029e088c36d87f686533c340fac4ed03ea434c19583370652035c2a6810d065607d40e2832900d6035c68f86170b1e0e746b78f93255a2e842e7433780da0cda195c33901a60ca42a6810d03ea0ce406983290a620cac5a881e709a204f415c8f3c86730cac19bc1f5040614c42a68d750ff90cae06880d71c320ca629a86b90aaa221486386b903ea14d441d85c10b1e23c2174c031009a14d435c8d7b272618b49ff8883110e0b64383886b0f6a4b24997932285c7217c8c542918a9a012470b8d7d1bcd07d604784d1000a034404784d1000a035c276829103ea35f470c85350062014c04784d1000a091408281970d622b6c9c381911ada35a43d987c910da4c8c03a9241121e18141ef82bd028a0c8481e429185220b5a170c0491bbd0b5e2a6810c85230a4416b41838456060a16bc54d05a701246f4429182ea07d20a5c5350aaa220c43592c91ab6221c3da888510c200c49419393028e0b640a541f583ea0b84276831a83eb0b4c04784d1000a02fc276808f09a200140fa829105ae35f47c942d781a237aa148c29105a7023c26882d181ae0012148c1f5052213b404784d1000a058c05f82d082c709140b142d1811e134400282d101a2377a168c2e920ad0a460fa808f09a20014276854d028201240688de683eb023c268800501ae153402481f5052205d47c9429189e23e446148ee883eb023c2688005017e13c404784d1000a07d41228105052206140b184f1046e415c44387b5110a218486386b3009a) (q (ReplayFast.packedGroup 6 0x409c9fc94471e3e0cce31a863f1c823eda196cfa5065a2c92194cf8d00923b8c7d783211b5a36a419983291c5e369c6d58fa50a7a241c3e487cb10c21ed4437857f10750cce77192111f4a241c196c7c910c20bcc7d7832d27f2062431a8d5103ce1d5c8a9432d9f5e3c7c195d2ab1f6d0c860248ee31d260c848438fb286433a4c0248ee31b5a36a41908e2f02e23e94194c64f0a8e489c68a84fd05ce19bc033863d1606027a0b8c53d02e10c86024831b9dc63e3474982fda422473c7d2418d83ce1254189912b06a6440410a88211ea2204c0c6945285eb1f441ff4247862a091c89c42ef8a7e4852174c6351f6d076627e81d904450b9e2cd84e083cb07940d842e38116027c030826a855f13a455c407380e650e2009c013055d071639281c480af174402b42e189e62bfa168c0430a4d0b0e2a083d2858313f469b42bf8a6e34d215bd0b31f49072e15b81df0396397a15cc58923890ade7408f4103923e5a15ac13d1ed90abe2ba80118022167a14cc05f09fe40d2148c05f03b213fc111428f806200dc01a8dc88507151c32b827b96ba088a133c18500a908f6a3e8f608447479491f83cc840b004ca3841c7838e3ff20e0c657038107de20a8ae9068e2c5a0fac1f516862bcc1a38b2083eb07d41a5834915d507d6573834d163104e62c8813883b31ca4a1441c78916121c35541c58e1e40e20e0d40d23ca2f8a0a7c069029d06ee3048e0e833b489c03382f51a2906463048ee682f3010c1cc81f702f24bc20c6c3f3167d05fe0ef81c91d6105d631a84cc82e313bc0e3416f8066433a0aec4ef02b9059e6c592751e65058e37686e10b2905763f782e2829f0bf4354414d80621ab4265414b8d8247020a0c1c91c0d0036176914e800b0504002800d029a00b402684f10a6a47ba0a0c005223e0032083c2ed096900360028107287600345488e18820f0014276800d0a6a041c01a854d04ce0b8209fc185111d04b6284861502dd00360068107a876001207ec6c5068a0a64175803d060612c48a7830d065a0cc417d828702fe0bbc975400d801a13440434055873207dc979400d80aa003411e407f8152196202ac0550d1a001202ac07f000a14d42a684d109da00d402482671ad63a8467e81db038207640e680551d9901fe276800505e601fa02ac1e700aa04f203fc2b726ea4742039c1d503a63e7a02ac17105e600f4284818d165e4bac02e84ad0722306a00bc88f03cd00160028055014e00340398017038a0502039c00500da01fc175850909da0d1403980550d6614d482b910b11063f4c435939f167a15bc2cc889b10160b743658baa80ff01cc02a80a7048a003413d4005800a06ea02bc75b23f50156148800500e60914006854d00aa3a6a002c4ed000a01cc1228111001a01fc6718ba101fa041c72b805703ce0ae473285d3224e481c07d81ed042a2cb48ea91210c0e2cd2083c073001a03f417686c10d120ad401b8dd50a124c6c898944681fb00346be8e7c80ff03f409f8107020a0014039800d0a6a163c9cd8dd5009a39146708cdd03ce152c199867d025a3994240807f0f6621b46bb407f8062218403f936d09960a2c31c8166827f041c1768073001a14d46ea804d1cae49ec0b687b1264a21ac638412da24e2b1c9034107801a15345478e4481fb00342a680778092391202bc303040a03f41cc875f00ad00162688073048a0012039c14b09a204f403986170bb204fc2788107068a01ac0b1800d0a6a1b1425c8ce119ba338c03b85530c1a2e84176812d1982069c99488b303ce2cb43a6875b0dea23dc018856904c618d431c8637256e1a7c42883f9182230e45d28321208101de2788535110a220c443883b1fa621ac0ae87b5121e490459e86050eea1de41608321029e15bc2cc889f11321fec41e88b3044618340ca819d081a30dc80583db00ed01ce0a5813f009a13c4083834502c61a2400685351d2e33740398553006206443d987c910da4a0c03a890f248218141ef8b63057a2052039c535110a220c92d80728297041c268813d01960a4209fc10709a20a3c09e4107801a39f4548800d0a9a041c0248e3c820f07d427885351af6220c43592c90b2e221c3da888510c2041c26882830279041e0b18689001a05d408384f1027e30a473d413f829604fc0ba410789a204f40068107010e374a083c17509a204f4006813f1b9a021e01e82f3031a1424043805b0a1206340838b46846318d46d04175801a07d44c38e3d02ea390a0fac4d1027a003429a81f51c7a371c01e82f3031a142404380450d7213b4a0c888310d647dc26b41f589a204f40068d9082c7058c0ddc00d1d35058e268813d001a15340b180cb037613c406e901e83771acc82b88870f6a220c4428861068a03740a0886b0a6a4b246ad864300624db4941939307be051c94e4141801a05046e3416389a204f4006898702c60abc15f81f5037638f20fac4ed0a6a15544418fd310d62c94179803d001a14d40c68509165e0a14022823109ae38e42cb93010af207d215fc00d057e005e2a684d1002d0afe268813d0a6a155415f88851106221c026886110d61ed426b859705074db4941857902ca185c2dc416389da00344c382831cf6058c71e4283a0ae220c7e98885001a2c941418e42857f00346e389011b990a460068e44851f003406e8dd484cb) (ReplayFast.packedGroup 6 0x35e45f2814507be0c9c192906e815b0c6406080ad053201ac1a040ad86ce0a64056831882ef1b040bb40ad81ae00c400284f30d820bb468a813d143a36646ca80ac86cf0a6400281351f510a661b7831906ce3bac14c837901ae3aac01884f3046e1acc3168eb909e6415c44588030af2220c0f48d411aea4b940b285130bb617845f6921d1d890de601884f30b021acc316436786de0c6406b83671efa011c27988a9226628747ac8885110e2c1c7934371807e43121b3c539006213cc1b3436f9dce3ed402390d486331fb418c800500d60ca619c8e8c86330c6419487ed0a9a0014747804b019604f2194c7ed0652145c01884f3000a3a3c1b3c6b320ae18b4442910b218e414218cc31906ce0db63f68e9a86cf1fb42a6804b06cb032c73943198fda3a6c3f68517006213cc359831882b7373c0ad8de286c701ac19c4333860e081c1994361837a0864631926886bf07c46ba435d87d201c2136c72904d90d662a686b100390d5e0028e2a8687001476e4341800a0ce476e433f8a6e1acc73743398a8e13f419bcb5d0a390cce913800f014a1454160422385da34520a1d0f7044504d617686c11a29041e08381428103244498f4015861200e410083991ba200540128081026908e611c91b4865b1ad478b831d11a21f5c368432b8d7a0072149c6b505250ca60028e8a861f143c9cb42fd8b8e072496d92c085eb3ec4a1685371da10ba62d28bfe809f1f0c02787ba85c33f64a3f42bd895a128c1e642a785e6363a09cc39b02710a962e38f4a853314e498c42919ff20d3a141c1a7160109b639384e6817f02fc442404fa1da20947e9804e847f00c411f423b84da361208fc035023d08e678993ed111d079690881e5165d08be28482f30c7619e210fc2f31615067e0cf88c7001252320f2c01b031b16fc0c685bc83670bd47f040b18f9202c20d3c79b08fe1e420c6c5710021060e789818282e31e6c09b879882b32f141a38be681a308bc20081e48007426c919830f07c6000a009c025002502fe0049486804712bc2528282803b05c40ac801d000a3e1c01180bf1d9e14e406884fd1c3213cc018804702ee3e4c3598c530c5a30749ca417789fa193c68a866f05aa18d4170415982e205dc00e802303fa034429880bf0476185c0c681591afa13f42798cad1952087c326863b0cdd05660688de909e605620c6c1fd244e003c0d98b3882b3034435c8de91dd6187401885370c5a05642bc8cb4810f063404341778472008c00e817101a20a440bb8fb51dce32747194177800a0a6427e86b902ee069c29c84f3006201f463d862c834f3bac31184f3006214dc8858c510bb618b20bbc6b9194e37a471b86230a720c740bb8009067a30847f885dd17a905f627e817d0b3a3f6a0bbc31d1fd64e2c3e4876b218e069c78b8176853338a476e8c9d1f590a46068823b053235f42798290853313f42a38b5d0c9e4bd432b8d0721fe0ce468a4291a44e003c00c84fd0a8e2d7432792f505ce195c654862321fe19bc88481a70e1a1de43ba833723c908ee0028edd00f635f211cc023017e0072011c0231e4906ce32784fd15ea3452011c01d0046063601e82f30531008e043801d82e2254c00e87fd004614c46b78111021a029c0028f8724223e4c359861505e64fe431d821f067a02741918bc4804706cc07680051f0e08f47c7805f24223e4c9bc888510c20bcc04c93f905d23c3200ec23b009205c40118ec501da354c35c92111efa007431a8238804705c411d82910092254c07686b90222008c29b818d063a4f0417981e7057a1b4431f9442831b48442988d090c2a0bcc9fc863b043e0cf404e9192804748446e28eeb00460bcc0f393f90c7634447968f5880471854011851b031908ee148804912a605c4076813d000a1ae408882f3047618ec9fc423b8c2a3b746cd85311a22087c11d8f4b04322dca148c04901da05c435c80490522017c90882a51ef23b147be8539063a0bcc04c93f9288e0ccc78242a582e20124148921100be1ae41798099054a14dc15e863f054e4ea46da8ee727f218d400e42a7910a22244308825054e0b1e18e8ad8857b140433b42a79dce0cac75542a59dd600860108fb4852304f40028fa900423b720fcd2111f2506ce053810c831b13f45ae8bff272e166c329864d0ec61e6c25284af052105c67c680491dc606cc0c6861d02e214c40fe80d11c5e0a947d986b50a7e3f843e490c7107617040fc42a583fa14c430e8dad1b520a9a0b8c0491dc63e346d38dab1b5a36a4749803501261f0c3dd90ed104a3f4c0278fb305fa38bc0b882a51f49013e35a831d0a7e2c3c5fa8feb15c62c9485693c30d2e0af49bf804f08ee20d20c6c7fd03660b1c7c680491dc63ddc1948fb30d6a4f040c6432983663e340248ee324223e9429e805305e6241c3e487cb10c221bc30a812d0a124fe4a238f1f0c6a18fc01b8321899e0c6e26e857920490b1e0248ee31d2600d404987bf0f6a421c7d9831b1c5e011c30a81711f4a193c27e8d150cde0b5431a80712292205a0d9c0491dc63e347d78321065a0344717804706523ecc35a831d1fc24e2c3e4876b218e3c5c0d98f9a854b489c68a82c700ce0a9219cc09f0ef2069a19bc18f0ed2446c0fd8393211d0cb63fe80491dc60ca47d9853f1f1a0c7435a8faf06420bcc196805f0a02))))) (q (q (q (ReplayFast.packedGroup 6 0x3d820a2c0bd1d8904063a68f330ba6040208fc00101a602b62a68001015a021c4a940ad800215345478e450002001474682f724223a6c28080ac8013182435c8008817f077405f410d851621ea083c6b906261b44040881e820307c430040bf8d6614dc18e82c711b620943eb87d111120d4c856825125c502b61918081118e4f7a040cfd31fea020203ec3230d66415c05f8d7880ef021c000404f8626067c34040099e06075c89a40018012013c0028e29015a01dc08380010666068203bc107015a066c000c04f1c66013c08081a900fa46b4056804f000213b403b8e290202044419c400180fa35f403e8539009e04040d48553110a21848c581070002029c41d85c1286a37dc0f7823882030434004c345001201da000c07d0a72013c000810103524b8c442919d26423752080c005009e0514714400182020d14004807d009e00041ab8dd7023e068203ec04f0a9a01f41a2804900020cac6f5407d809e02b403582db00ee030400283391bc501de02780011c6d013e03e8d8100fa0d14000854d00920cac77540098a9a0caa000c54d00120d143fe8009009e06ec000853100ee185c9f2874d09b6494c46340778002013c03b8143a782079a03bc1bb00121adc03b8537081e0bd2000c1bb033213ac00480050a9a0d140248077009e1a2400081e303f6389c6528ca103ee387c729833d0a1e144c69c822b01a20af404f818f028507de6508c9f194a0014713831d0d6e0d14344899109b61d34311817d067a34e492990ff103e1e543db835122b6108416a81f683f7002418e854d068a012403b804f0d12329c180822503cd00060dd8077000238cc27580090376001418e86b700ee013c29b94351c520ffc649924b0fa2079c31f931f00820c240fd8045095202920ddc54d00120d14024825e833335f4004400180120c7435b8077266e08348859165110a220c00387210fd63f4c00090ad06ee327c6428199227d002608380ad00121a240cd400980ee38cc0dd804f020e08dc0f786b3021a01dc29b8e0f0c124ea465c8885110617044098fd306462fec98f8215001247fc0d841bb8376097e03b8de8846f01dc7198077046e0afc703423780ee043470741bb809e030405641a9837638ca03bc04f0a9a01f41a280770ff9056e0d48ebe80ef13cc01885370d6e18b42bc854d068a012403b93350b82442a03bc077193a3b9c27980310a6e1adc3168579266e221c3da888510c2220c64e85811d56078c2798089007e0dc407d9181008a4b94015832f0732170414688f880ef13cc01885370d6e18b464e80771dce08dc2c08e9c80ef13cc01885370d6e18b42bc9337110e1ed44428813218e327403b8eb719463d947694077846e3c5c6518eb0809f01dc0278dd480030c7435b80050a6e4cdc106910b22ca22240008051104a4ffc3168ae30c7218dc9bd856d1dbd013e2a6815b068a012435b807704be14dc01a80930cf61f0c3dd90ed104a3f4c5f08de9063a013c856835304a2322a0adc00500ee097c2a680ad034204f4025815a80ef14dc2a6807d193a0d1435b827700ed097e080825f1baa421c2a6834505a5097e64e854d068a097c03b43018eae2f5217acca703ce32ac1048e0685330b14110425f89e6097a0d0c107015a01f403581451baa46f414c819b8eca12c43658615034e45820a2c07d1baa01ac03e80ad021a05147078e33237a068401a819b0d6638dc14cc4eb047f151c19b414580fa043470780ad028a43ac03e8e36834314e46f44107847e02b40d081070a620d7a083c00500fa38a408383630159041e0f3807d015a043417a8299020e375417fd0871c6d0bd66e58e11237a1acc275932105da1f0c85c9288820f371c6f581d3020e46f214ac5d303da0a520d0c10d015a01f403582db0342079c0028e2905ea322445642f58182383c0de8de90a720b361fb8219059a1f249348009000e46bc17f41a180fa02b408682db03ce381c0608e0f1c6e06f40d08de885b7153408682db01cd06861fb821903410b6e00280ad00fa0b6c7148dd5276a46f216dc10d015a01f47078299828a38da11fc07d1c6602b403e806b047e001419c8e28847f043403e8e0f1c6e0cfc0f341a186462fec3e487eb10260c040d041458a9a012a086c10101ae02b2080c0ad00fa08446ea40ad9c3201f62a680ad0ffa02b42a6807d006213cc035861d021a07f4080801d0d6218b42bc92ad22b217fc3b08d6f0b9e0cac6b08144821b02b42a6801d06561ac42a68049006213cc17a810c828b153402480051d920a647c4410d8a9a012473f82991c7901f603e80ad114904062a68539021901f605682450a9a0074358854d009213cc7678539008e01f46bc823f0f52155415d83df110a220c16d88611fa620144068be5205604040a28a651acd02b605680c1063200143f68e8c863302b418c90eb0a9a012c1b643198fda0d920bbc3f7230502b618c8305015a0c640bb8325000a091493e804127824efc755816d09e63b740f38eb907ee13f45588bd3201e0f0c1d98192864b035c7624177863202b4192830509e60014035927d00824efc0bb92171e9634f414c88ad1eb105de0028f1b053205dc79343258632035c09e829902ee3df218cc4f3237a391414c80051d1a05dc74d42998d6614dc2799057111220945f088831fa6011c11f807d0f52) (ReplayFast.packedGroup 6 0x4d601c800300da0684088811f199613ac03d823f065500e606e80388267150c36391bd09d645ba01cc003007204d40358133006213bc8de8145027a1ef201cc0dd007204d61a2832a8073037401c806b026702fc03e819f115900e606e81070006045c05f84ef007204cc08840398a62485c1af80bc800700e400181350296473c714414b8072000c0868e19237a13ac6fb86c70a8645bc71990a7023318d40a54039807204640b7c52f21cd04660018dd481bb150c35f871a80730434001c1350232000c01c80e11e36473c7864039826a04640018039057e3ea4853863522ed00e608c800301c214146d78039214e18d486b4039a39e3e3a001c1070232000c19591bd09d60bdc13e811e80070cac06e82f70d8204648de84eb026a000c15a853d00a600e49168615288e06a40dd86350c7e05bc29587bb0af221ac1324003a37a13ac14a819110e6238c47e8875101e43943df916d039a1b0417b83450d12000c0cc82dd17690a5687287bb10d6073436082f70a7a014c9168615288e18d431f831b0a55046609a829501aa395c08c80df1ce5046607082bf0a0a360c746855d0d7e00dc1618e7d0b02074428280370626241c3e480791026218417d8fb7001618d4089811902ca0e1415342c380a614f42828e7b120e1f243e582f310c221bc39e94470c6a18fc19042bf8a5a14146ae4295852a0caa15ec4950eae10a20dcc0f303724cca158c5c70432519a150c0530a7a241c9d7804f0f920b5431a881305620a1c91c429581a6045a139c11f0eae098a11bc237022104d609a8273052a48446fb8e19014e443c71986dd0a164064303814e852b4844086427384e6484427b82771ba90a4e310814e851713dc13bc52f1b0509ce09a832a84d3223c1348bec84db021c086414f8d7e40cc28a85430c9e053c9e8423da42203920cdc19b0479097e0988a8915ba059412c81ec84a708647ac41f78a5a07da11ec52d0a860a520cdc8ab033507b65508b7d04a62b7a0cdc52d0a86174c0f680fb224e481c78982730482100c1e58619033508762a184f915c9066e2e9808d0b163d220c3cf591f5a38dc01691da802b066c6a5853f0d6a061c79985c728ee40540d486350029061e0c392c30351061e78b8c93118e17047fa818680a31ad418e853f092a0a4c36893c51042207c10e90c71fa6228c3418fdf1fd64f54571863700a24fa44318646846f086405e4225a8ee3cca10fd25b0f9249a2106c1eb0471042e0f4810a84132ab4104401f8baa4d72009c01f0025042e046810a833b1b040ce4059810e01620c1c1e10305082629882c2839717640e541fb8a26159a0dec1bd010107e660b8b9b069a304a0fbc619157d078e10c8e64837b06f416641dda4a621da000c001283d074e000882c8377000491541ab80023fba0d4c0011f3506860008da8833f00046d6419b800235320ccc0010d75065e000860e8323000427a418f80023e2a0a2c0011ac904f60008d62823f00047d7411780023a4a088c0011eed04360008e2e820f000478f410180023c0207ec0011f6503ae0008e30817f00047c640bd80023d42040c0011c0501f60008fa480ef0004716405f8002382a010c0011dc500260008ee0800b48b431a80808003002402f800500ee00042a68a8f0042023c17983430a0203ac938807d0d664e0a03eceab039a524a02fc00100ee15345478ec50043002429c86dd0012029c04780010a9a008404380ea8043000403e805f0132000403e9211001214e41758005017a00d404987bb106e2a5418f830d210e36fc8de84eb1b863c9c0e6922d0d9618d41ca90a703ce0b3401040bd8002484410880ada10e3df2042c74d034d020679390a71f6901f60028f8700020024002807d26421f0c3d391bd09d6366c84380fd1f5901f60028211027a14e400082eb26421f0c85c87bb237a13ac6cc8d9503ce20dc0e982cd0d9648b4a2386350c7e205c342862b0ada177c38187350b9900e630a81aa80434c843e190b90f7e205c342856d0b061cd443c88c110a219240864009800202b408f808706b2008401c807d0102134490880bd067a000476293831dce064415f937900120c5475c888503ce32e4863830903de065a01cc021023e0d640008087015a01f404084d1017a4e0c0008039043e059405e82f3017e4f040f3808518d2208475c90c700f2204c08d86810e863f9c75586350af2045a05fc1450001020601080010a9a2a3c1a1407d823e0b5c010c001023e021c1ac80ad00fa020405f81010002044490880208203041c00040bf8a7200041798101017e013a088c00505423ea2080c0010072021c09e850100be09b418e8689014e0bcc0888f791aa60c040f38309067a34e49299225103e118c5ea83531eb62f1a040c07d015a02040c793c10201063e0008087020f04f49088f7c810302b49e0807d0102040608381e6810302b49e0807d023e0d6400080870a6214e46ab8d5303ce26448d682090d06181c080407d823e0d6400080ad031e001403e80810a720004043823d0aae222441280051f1e3e1c45e85011e7a0cfc19181e715b2394c31f830e80fb001408f800100fa02060fc8f8680fb047c056818f000a000417980391f0e35bc02f821f02ca0c8c03e8081118e1f4c18880990c6a13142618f0d197a42543268d111e79063e08f8001010e)) (q (ReplayFast.packedGroup 6 0x1603d8003015a05b4023803321ca1efc3da807105aa021408984f7020a1764002407b80f6029c04780e5026b059c0898085242202b42728165210e038487287c30f7e1e9c8b68fb51f2604d40a74167810a479c089415196d22ea41288ba6815b01ec056414f8066076c8d8413d80063dca089c00300f602b409e81131f0e04f408990e50f763f4c00192311f2504f609e92630006021407082fe827b43943dd8fd3000602149a780e11c51044e189908721ca1eec7e98003121e3eb2087d3d30e79021684380ea80f7421c075800300f6043c0898fb51f761f047f681db1b82370c6e28dbf0c4209142c090a7239e18d431b86391f5a1cf409e817d0d92021404f407b81c601ec0018f9280f701ec5b88c0500f504ee0b293588227038c001813b2012000c08781128277421c7c94113a39e3eb2087c07b008e30147f540eb800603f2073c0031c6d01ee843800300f6020e04380ea80f7037c71b405d8d6a0d4ca00869880b702543e18055862a1ad485c90ed0f4e3f7c1a88fe70c6a0dca01dc079102648dc08940298d6a3c5c559949a803f166c00f401d8c6a205a001c01d000600ec05380118c42038c0a740038052004400180a7011e0392001c03b003a000c1a2806b0d8e151c27b8b5d27a2193c845819d0032003c173833120fe44745e89033043a16a43378715027500ee00e84fd003a0cac2a38b5d068a01ac4564029a4220072011c02305c1007635e801c804b07540a8401d803a140c00180250076061431090af0a26446c7ed85790b12167c1df81690022000c06e808f26421eec3e080831fda3ea415281cb005217c2012c01d0076000c2818621211a06140218055004a063201dc05b003a0044001808f014e0394281803b0312187c8468f090319016e00e80110006038402d91bd01c6037403d80fb00b9020e4358fd30a8623a428a92f90c3e14f4029890f061a1aa4355863f0ca21de426e91eb0b2e052203dc34500d6140c176931b0c6a01ec2bc881680f7140c17686770ca2150c474851525f24d647ae817b23d63624041405d9cb2466c3e187bb0f4e3f4402e84ef1e963dc408781e680bb00d402e8e3280b70044001805b0039017684994351c5214f486e405b868a01ac01a80e30a0603742a1808f014e0bb40379007216e18d402d8579099e14ac434913d02ce129a02dc3030732010c156828d040a3d74168817b23d63624250914e803b007400882110022000c8de807b014e0bb48de84eb216e039c0d4803502ee2e841a2806b03120264142804500ba016c77d819123be06ac8ec821519622cb45e493cc8323023c11b81d323b105de053853d056d039e176808f06064dbc00d809901cd05a60f0822a8023000c0bb801102d2150c06c80df0c421afc28185670a2a37540188185014e053c74684ef21e6217c9af84c882ef004407181698656004406b811680df03ec02181eb0732223ca0a820d00de16bc0fd41398a26083208cc63505aa0532059c17728ed004605980110232036c0884011816600440018139023200c403680a7068a036c03581a9033e05a405e88ad008e01f429e836082d3036c0d4834500d61b0408d81e901f60ce408f807b04e6075c31a83051aea2c240b0c51323a904e60018119040200fc03680db060e1b04052850f0a2a0b0403e807b027104660b7832a816739cc008806d014e000c05980e50232078c08b86c719c60d140358503029622b47464119822e029c0cd834500d600c419c8e8d09de045c28181e71d2e1d5c08c8262829713bc29e803117ca42c498587cb0c6a0b54437814b0ce502ce7398117000600440b4806d014e02cc0f18e651d2e03943638cdf19c6140c0b087c9261239441868e8d17d244748459033043a489c2d4859b0032003c6338bd082c3337c67188ad1d1a14f492d40b38022045c001806d014e07ac64680b301ca150c00186c719c607ac4568e8d09de04e68798232816707ac6468525236a3c4c12093ed0796057c09c82b917a100460b0816f02c200440c88dd51ce606640f18e651cfa3a5c2e380b30a7a48447464199800602340c4803b0a0a187c0f2419182c203846ea4161822e057419540b3862620ec7f887c90165004606e8003022e05743fe850904064774012803f0312504c2c78089242200442dd415d81a6043209ac00b247100e6277853d006205b49ec8eb50f661ec410d88611fa621ac26584c9121e294c22386370565000e01c81350a86000c03680a70d7e140c0b78e5702ba03943108293215e3c6c28a84ef15dd05766938d23237a13bc28e8f1a829718fc223413d8be617c40cb85c50b86488a01cc003027a04d401c8047014e052c0ae806d011e03947dd87bf0f6a43a427590a70c6a076c35f80310c424234149931b05aa01c40b285bf1fb6004c2b8859f07460584871826b04f22c220aecfbb0f7e1ed487484ef09d6429c31a803104221afc0ae82231ee105760b6835c829704d4001813d011e00e403680a702963e3c8e78fa9052603920a5cdb7237a13bc19c8fa8827b04d401c80030296064409e86bf0a86029c281862101b242bc28a829302ba3a3209ec003007204d409e81918296038c1a2806b01b639cc91083288297150c3f38e96828b0b543ea413d80da140c13b80a701c904d6083813d026a0844195413d820e04d408b80d70655) (q (ReplayFast.packedGroup 6 0x218443788c50992294c44e857b0b31009e01f853d002a011c00b803109de0534985807504361ecc3d888611fa621ac264890f088e294c2bd83170c4a009c3224069807e005400b922100063c9a01fc0031f5a0004530800c802b000c00a8e36802f003400b80d90001005e000800d01b63d8400680a70006000406d833d0a06005c00a852f063a187c36483cf1c1e3dc435a84ef182d005e0018f7c802b003406a8000801b000400680df000a39cc00180051d36005401f800d0312001473e8007065a005c732403f8a7e0054000800d01be00140538e7d1cae0c74179810f003e18d431f8fb723e24f5200ac0150019007e3649446801b00fc00080e3000a39cc01f80010d9a140c0348005068a01ac00185d919c60034040801f1cae4884746854100be019c1769005245a1e6c8b087990eee026a00fc001007e0014671807b068a01ac00185d9014e020c7ca80fb011a1b3428182ed008648b433b807f01521c342a0801f00ce1bd4802873f0f31020e07d85030d9a0234071879b034e0a0c3c8836b0dd6175c8ad8677036a010c9f6824100fe16740a440818c3e0002006c03f0002000c366861f09623d4c006407b8006001474d803f0002038c0028e73000a001c7324069800a375201fc0051baa001401f803b021239f2033c3b70786019c0ec405f80d2194c6a1403f807e000c0028e9b000a39f4000863f1a8601a4007854109ee4bd43908b5d09a200147f086b5036601643e485c10b8e170c2e290c710c2337c7328cdd231a079c03d8e571f6e18e431b887d10a2230c48a937b07521dc201fc0010a06000c002805f0c7e00fc6eb8dcf1b9a14fc35a831d0d2e236c3e88b24807f017c31f8003000200c4040853d09de111c436886b007e218416a87d5013102060028e8f021239e202fc0051baa017c42f803101020014337863501323a3202fc081000a4c440018fd300be13bc33781190ced0206364800080bf00147478fe11cf100fe3d8803125ed00ee00280031d35005607080018002001408b40018002035c088803f00760054083403f81a6000201dc0eb064614fc0e88581021a011c057803b0f91005602f801501d6001c05e4015800200540d4803f04020c1c0528513014e083202fc03f002a06a41008001060e029428980d301d614fc053805f008e0c8c05787c9041a020a00ac01503ae044200ac00101d614fc00a8757044a07a407d8084802b005401f800101d614fc3ab8081008e0c8c05787c9060a431c4098afb0d0a0bec1ad884a810b103c1828d7502c22c42040c15d00010056075832303d2000429f8757002a011c05787c9218e204c34282fb0c6a0a1c0008089060a0bb48be8122802b14fc06981bc8003000404080a7015606a400a81391ca5005605581a9000204fc0404001817e03ac29f8015000244dc136401581d602fc18e853f002a021405e401581d602fc04080a7002a03b2055c0bf010203ac055832d002a02c2003c5c70a7e087c1ff80070fe64b42040c081035202b405f80eb065a0442058c0eb0162231c7e98fe1065a017a058cf1701d502b604081a9017e02ae0758f17118e3f4c7f0826c810302fc055808701020c2407580ad032a03ac35a831d0006029c05885e303b9020607580e7010200040d940e781d6171c056c1b3021902ae08380ad015607440538003017e03ac18e833d06122bec0f780bc816302f40f7833d15f502b605580eb017e1ad418e8003014e040479980410612394c19e850f01da160415082f3177a0ad41748b0a815702fc075831d0a7e02ac0428100815703ac29f82b1022100be017816d075a34a201dc02f02da00ea04cc4ef0995021610c925b0161020e92d8f3280f703ec0f5839305390166023831d27150066358871a800b00140018019210e03f2019ce5d1fd100660709087000601b400c80df01050066019800300323d8c0c4803509ca01ea00cc033031200d4001808f26421f0c3dd884d1fa6021402c8dc51f5a3e4c6e091db248202647ac82150032477c4478efb1f6a01cc0f382bd07e61b241178cb0810b4f24019407ba36604f2019d087000600ca002d0870009007e2c4801e80df45841b59432800b000c0028fb5000603f407380030066163c2c98f5900de3e4c0718f7d104e061a037c02d0626024c8a68eed0f76068c0f38d211ef9001600180051e4e000c07e807b00063d6407d806f03aa077c7be826703cd01be073800323361f0c85c807b1eb2029c04291d109de3eb42a0806f0d090216073800323361efc3da807b1eb2011c31a80850706445a042d19b0f823fb43e1884d008603ec0468dc11b8a029c27784c31f5a15044f8806f0be2142c2e08beb030608547be820d036a079c1f9842904a217ca037c75703ce04fc364806e80f7039c0018dbf005a07246c585c71b8637043df87c110363fb4281807b1f5a1504042857905fa04542f886070c6a1d34364873d034e0bc4172827a810b039c001802d1b86362c3e0913b0f763f447e981c9011e0214055902d1ef902ae0ca85d91b7e011c122825325a2069405580f101ee11b415d82d102ca0a7c12d4085805a011c6c587bf0f6a04ec038407b805a362c3df87b50f763f4c002853d16aa03a498a81fe80673c9c002c005000604d417f4005800602b487287bb1fa62dc403d80030226021400288271f69) (ReplayFast.packedGroup 6 0x1ad400b871b1002020c423802f01b215e402684ef00f60142000c0db000e008401886130a5e009c9e080d900021a0c3a68058800300f446388cb11a23fd48b687d71fce4ac400081730f6e002c53480850822104c6a440278c26036c344833d00a60c54037874d0d0623443eb835304ae009a037c6130a5e01668f6860080a71a2406d80d28043036c0578689011a4f0406c86b500b2014c0588021039e01bc069c33d062a03463648b2080df036c05793c101b2014c04686b503e201bc6348058817b1b248bd40b1a7820164122811b18d201ba057c0d5001902ae3678006815301340a640a58de24d8a03dd14124f50026364800880f31efc40d8fb700ef18d408740258a5a144c0db81d503b601dc04280250472029203bc1c903b6077c0db851301be01dc037805904d2008203bc1db03be06dc2af855d0a2601dc04080a9030a2fb49a0938f047501de88f87c32172038c0e481db036e157c2ae851300ee507411580d104d201ec04f873d09661e94871407780ee021c0c2817900860e6402a84b3009e02ac03c8779048502b60868a8f001902ae31192de800300040ad40a9800205fa053c00104fd02960009330813300046834093800237aa046c0011bbd02260008eaa810f000474e408580023a7a041c0011d4102060008ea280f70004677407980023aea03bc0011d5d01be0008dda80b300046f0405380023772028c0011d79012e0008e44808f0004775403f80023b1a01ec0011d7d00ee0008edc807300047624037800237a2017c0011d9100860008dd8803f0004684401b9dda480c94940198222012c07e400fa156085c113400d80020082004c0e1000203542ec806d001a0024722800f0e9a451a007c0010a5a159c28d8601036e035472280950f8642e47ef86352249003635880030c2614b427d868900190026064800780023b3a001c003000e00240008ecd0192063a004c001000e031c0708008800f000403b80031c2e033c6f340038006001c54780c9000f000418a8689068a0cf4004803d0d6a141c06a80df1c863b0c01a8093048e1f0c3df800721721e9c02a916d1da63f7c7f3838507321b240058ea9182e073460740078002002424a80df1d8500160008ee6800700046f380770186374c35a93210f8642e49708fdf0e021e9c8768315048e3f9c958835127860a2439b841505be240c40340018006000400f80051c65000e002800300023ed40038fe10f961ed43e48079021218fc0238019007214bc0028001007603646a18f79001e006c01b81e706124e9c7298b51036e3d5479180f3005d00ee01d800500023ea201dc0070d6a01640d9873900623f843e5886f0f6a1f2443081090e42011c0008b5514a613bc320856f028e166426484cb113a18e483c80f52532228201cc00500dd007e0028001023e035400cc03f000b001400c80031d36001c00f80871ce600dc0f386b5022e14b43098ce319be00e49cc863f0c9a486c5b381f31cc900e600280190006001c1a2801f001a045a00fc0050032045c30980031d36001c6ea80311fc2140c3e487cb10c21ed4437801f1d1a13bc5aa8a530e5e132200fc0050032402408b40198006006400f80fd01aa38da00fc143003e006401b803901aa383a01cc0d9003d00de0288006803f001c00c826d02224f0402881e68033001c9e081e700321ad418e8fe100b21f243e7876b218e43b43688353091e007c088861700a5007e0038019156e0b54084863f002b140c00a40198a62000c07e861300323eb429e80d91efa00e40428f268033000c80480fc800f01ec0038019003e010459c401f810601ec00380bf01b23d8406a8e1901123c3401d81f1040e3cf404081e68033020c05f8007003203647b040198106001c05f80d51c3200642bc807b01123c3401b91e321463cf400f8f868033001c04e8083000e01ec01d80bf0c2614c429f88470032343a044c083000e01ec01d80bf0c2614c429f80858406005c2c786b11a1d020e03d800701b6021406b804127820c140f3927d277e020a042c0d3000d020e01d8111021a02f40838081838603cc0b682ef01021f2403c87eb1a5210440dc408184321f341774007800e001473e4007800a045c03d8005000e209c746400780f6184c01d80050a061b3407080071ba900ee01d80031f26000c06d80fc80f700fc037800101b63e3a037c001023d01a6367880101c2184c296850301c623a4037806926b216f42c3935080df0f0c1e3806e80d3064c9a983b52865014e8788794809f1b243cc403f8002001474b4007800e48c200fc2090a8213dc5ae401784064bea003c7cb10de014c29e84ef09b2294c31f859700621f243e588610f6a474c03a8165000d00363648613211a140c01e82f3025a08bc00f943300fe0f1c1e08285020645840fb8bd8800f16dc16a857902ea19ca000c001001a036c00340158d9219da003c015007e001c02386b50a7e00040278145275d001e00b8015007e001c1968001001a14bc0f38e530002003406a8e06807f0004006852f007e4dac7c3403f802e0004006852f0a061b2447480d50a3638640a59221042a086412e40278d92308200ac0150006003400080db1f2500560018017000200342978069002a085412991ed24f1005600a8027007e13bc018853d002e490485290b11d6a1f243e588e702d6)))) (q (q (ReplayFast.packedGroup 6 0xa8c000405b8176000202bc0b700010156031800080a70184000404b80123e3a023c0091ec100fe002826e807b002405f403b80120cea01cc009061500de0048f86806b0324000402b800a00aa016c0cd0001009611a8000803f02e40004019801239f200bc0c3000100462a48000801b1514000400b80ca0002004c00b002e00240008011001a43ac03e401780020044004808f0031004600080cf0002030408b400d8002031c4a380028017032c0004009819e0002002c08b00030014006861f00024d2c2bc80e101be00240258077102d00160028009009600342818041001600d42a186bf002e145497c802523361efc3da881b003e0044072851d0075004600680110075007e006850300060024025894716aa405c63d80e4802f001400590e700190026006852f0a0600146c180d5001500160028009000200342c786130a5a037428180350f72015c36493590a3e150442382830b6a047409381b70e9a23b404886f10f8601fc85c822880130004006858f0c2614b40258203108e23a2003c25f026207b412a825715390006003804b002e0004044803b001200f40014009801a037c0448007000203840044007800e05bc0064017802e003427b80070a862d7404c851c802f001c00f80170479007e003828b0019005e149800c800300040024007800200340028089008e002c00b80df000e002602581db233601e40064007801a038400540018002003401f802d0003001c0048001003e00e400680df001a186c01a852d0006011c88f86b50f7600dc01d84ef1a9e17040354037a0120032000c04b0012003406c800100190026004800d006e00fe09980db009500de004802d80d20032004c009001a03741228047002e0392004c01f001a14143098009008d007e06e800c8003000406e803e801f0d1c5d5400b801600dc0258003003e003404c800701560bb410889470072187c01d873d0a82017c31a8067006640140f38f53229d002e02386b5006e012c001911f0f8642e434087a7104a003c00586271fcd003e38f8721062a1a52005c047006e012c35a8247006e0d14005824501c9002e00580470d6a00dc0258003223e1f0c3d390ed005a443488392b108ca003c42085c3062a4ac49e19045093207242bd885926b622d40cb400f808e1ad401b804b0006447c3e190b90d022094876802d221a244c45f8315001d002e02380370096000c35a9107223e1f0c3d393f121da00b4886874f0ea61ebc42888531086002a007c6b500ba0d4c1a8853b0459002e18a92b11fce091c9e18465208a002c144800f093100de00b8046800700dc029808100e201bc086800300b6033470781d500aa38dc04a87c32172151419a8ba100f61d5c34286350e7a23a428a808280f7079c029c00300b6014ca0a405b995a016c0388081028200d404b87c30f761e9c7e881e70166381a02ac071010200d402a809680b701c40408141000601bc70c80430732016c71b810d0d8632a4001854500a60cd403d88e88103020471940038102021408680030d7e32946508df700e2151402980871c1e43943e190b9066a140c47493590c3e14542da88eb02ae0f347fb83ed0c6a43848844087819a0432042c10d019a37dc03890e909d6429c31a810d00a64d6439e861f26a6055c2da4081a142043203dd3590a2a23ac8f5405580de1f0c85c8e191e2e079a029c10d006e428403d8e3700f6043404680530d6a020402a8163051e01c487c874d0d92187c141405580a63754040808d0d6a01ec001803509be025c0f387c300860152040c07b000604340298dd5006e07540668e0e80f700dc2bc8071021a01ec30f86c30082150c0378053019a4bf42758d830a26145497c88eb102e4c8431a87c321da43ac39e866f0592192c04080870c62021404680930b12014459a87990ec60312049d0eb010e19bc47592f90416024c051879902e20e8c11085711ca9024e16a92f9091e0d3c18686ab04421e040e382e3161102360378e18810b192c16486c311d6150c97c861f0082020c0b180850d4203fc9218221035e10cc0b84087876e4ef45a94085a01a469c3cd40838d8623ac2a192f90c3e010402880450f321a4c8d340819c1e01048498c6d1a361a4c022407b9b5e13ac97e407180a63752037c037019e0432029c06f001a14bc873805280df030c086406ba152443202cc299079901561cc805480a7000404940518d7e23ac3ba8045a3d646849ac4041813203346aa812f0082150c38d90eb01860324281861f0de60efc2cf85b50af2360c28986e70b2a16f4095941d19be00d40458381024201140b281bf012214ac3df86350f6a1cf416a807119510106035861f07761bbc3bd80990186370466f86b5025e00d41cb910c807b13bc874402f8a96150c0064003800638d2013cac5188a093c5bd402189de02a200bc00d0003000406d80068003005c01e86b5068a008412280010a5e1a240208027067a0c5401781b703a2207404088e90a36042a01ec0170042000405386b5068a1a2419e8315005f0344364809d1789009e01080290001005e18483450d12005a010c0d90071005e19e86c92325000600280db000e00040fe80390002081c0f380210d6a0004101820703e2036c057849518d2021c0b6809d0d1202f48c7833d062a2ee2000c0210c26036c01880010d62) (q (ReplayFast.packedGroup 6 0x156007849500aa0d2c02b89c71846095c59140578106003a02ac00f00aa271c619825716550156046800e800f01a439f848f002600fc002800f0006008c01b84950c3e0414006824500b6014c281807d000e015422a805706960214765808d96be095c6304085801e2de41248b2a80af003c02b89c70107303412b8b1480af003c5ba824916450156007849528420d2c5e389c7176d001630f8fd9001a013c2818057003e001201fc0690006008c01b848f0c3e3f643cc873f00c2122401d801f001e095c12880830026010402a8057007e0b2c8f54083803e2b841a68ad480db0164041406180b2003c0018023006e187c247806104ae07d4036808388aa026c39e4055801e0964128805480d3187c0d6405595460d3454b403b807601541a68063803e2e0a02ac01f16d500ee0098041001e123c1268249007647ac02a82cb007e2bc41a68b5680c301841a6834b1739018661083471761008e30f80130082123c27b808d0112166c02c87990f3605c439f806b0916351404a80231bf21da2009c48f0d92187c027879b0e7e004c0348d451ea601aa009c059001e000c247804f0c3e1b243cd85030082091400980a5038a15c42de806322c20f0c1d9806080c7016430f850300260294247804f0d921e6c02081c50ae216f47ec8003001a003c122877900c64d4c5a9808502aa020a031c05900260294247804f0c3e1b243cd8041038a15cc0078003004e014439f850300fa00dc289824500c5004e0078003004e123c02780510c3e1b243cd873f0a0601f401b8513048a4d642da934902ae004c378935300c700547df809100c610fc036400f809200b4007407d80b21da48068260801f044400780271ce5010e03e859b0c3e0104364804328fd003e001803d091e025c7be806900a23dc4277800e812f4c843e190b925c21d349b0409183ea1154036c06d02b20d34140406d972a2e1c1a58b8a80bb0174186834e806b009c01a4039804e00e2031c059036e342a02cc0910091010e326808080772b24567834d155100ae0168e72804f005c024400788a60e441cc8061000d003e2ae855b0a5a157c2898017005a010c013803d001e007c01d8063005601b45bd8bdf00b21a9c59d8c3503622db2036c34d171a2da402c86a715da06c45b68ba280c72ea41a68c44805700b42ad803b0006009c01e855f0aba010c0078057003e14b4289801700c60b641a68bdf189a1e5c0158b3b0bd239c433f87a280572dec6728c351ece1cdc237840f089e30ac382838910521eb441f890d27d619fc7e58195188e310c1058297055200aa031c55b013a2eb201dc55b0abe010c013803d001e007c2ae852d0a26005c0168c510f362fbc5c080590d4e2d240d88b6d1875009e021855d0ab6157c0138c511892094412c825717022b345a4801f001e305c2338c530f36110492c8c3b1faa30c2013c02d002e000c289855f0a5a156c2ae8043004e1e642ae855f0076122c3cd8003006e1cfc034877a8077156c0018037010201ac16784890d4600ea013c00f003e054401382d9069a31145bd8bdf04962cec02c8c4d0f2e33947b38c35081e113c39b846f18561c141c488290f5a20fc48693eb1f96065485e8c4280b31a9c22a8f66808700b400b80030abe156c16a806d0a5a157400f8097014200f435a80430f460262021c63502e219ba002c043000a122402c80f900c502162448057003e0fbc0538043000a01640a98063810a018c351866e814301b42af855d0f323f640508057003e156c001802d004e028c053c3ef00c2054c09b80630cdd028e162848900ae010c00291ea804f028c0138a9f04a22b2a051c165004e09641268b7e8143157c2ae879a813b00f433f86b511de02660018017005a39d401080691cd9025e18682d518a231245c0846904a2025c62a8031007a0d44410919d10c2447c6dc8e70812f00c401e830d05aa2fbc1a886a7053620844118c3b186246743da837708220f4488f80750932331c4b7406d8aba156c2af8003002e00b40368c5118921e6c5f7809904ae025c5a4409997de0a6c61883d106ea305c23382d50062314c38e8e73223e1efc3da8075268a23cc919406d8ab601b45ef806d0ab6005c625829b18562e3c01c406d8ab6157c036809915ea2eea04cc06d0ab630641ee855d0a5a157c00b802d0f362eec14d8c0b0dfe197c60a940511ea20ac04c8b1b08aa0e341094099883a416a04bc455007101b62ae855f00060d2c01b806b0f361e6439f80691a89003e0fc806d001e3122036c34906962e9a033cab5155e0d34553406180da064a01ac06d00c1000e01a800280030104000404580820112011c0670045025603b81c08023004413d404f8c3e013a017c02f0d51011e01792f8807b00f40168046806f006401b803d012713bc477863515f1006601e8017003101a627c8068812314b4028408f892a0a449b8402b824a00aa028c00d11d10006028800080b30164000408d86d2000200dc01b0001002600480b481170abc000408981420002043c0090189021600491668107088400040819a76000203fc335000101f699e800080f7482400040798d5e0002024c0010012012203bc4e9000101c6689800080df43ac000406b968a0002034d38d0001019e32a8000800b001413a406591d60002031c00504e1018600480ee80bb) (ReplayFast.packedGroup 5 0x1ac403b800b000e008c008801703ce01f43ab8579102e17c431a85c700f63d6416a82f1001a023a003c027005a0054003803d008239cc037802100c1001e0258007002a00fa004c02300da01f42bc8571102e167c31a805302be01ec16a8004800f00ec00a8059004a01bc0408653002200e400386b500ce00248c940078046005402c8011004a0204329806f001600ec0138031005a018c0398057223e1f0c3dd87c121da1e9c7e8913b000e005c02d807d0af2205c31a807b05aa0bc402a800d861a0032010c6b501110056277802700be23bc0228180802713bc02680350026111c31f80150cde0b5431a802080931ad41558043008b18d416a807a800b001402e402b80560122001c003009100b6016804880030004024401b808a0122003c0070035005600a8048809f013c0244089800a091a006c00d0115021600691ea81070224024407da6b2012203dc73d009101e6006807a80b3016403c4075801a027a039c05900e501b60a4804880a3014402440698d860122033c00517cd012e02c804a80c7016474c406180b23dea02fc0591d2d016e02c8f5680af01647cf4055800a0d3a021c00506a9010602c8f6e807f01647d4403b8d92012201ac5030091009627b80488047187c024401f8126012200bc005000e059412d821500b62f6c0b840118092003402f84f700861294257801080270124018886d10e2218417c84cb028a01d2007c00902e100360208048800f00340244005801e0914002803501590016364861f0026000c082800f091e008c01b8495000a062c3cc879b0e7e001c1a5801700c20f9c00f82591846271c606401f957a271c55d40178026000c0118037000e0d3430f848f000a1e6c3cc873f0316003c24a8fd9020a005c012825704a2007c01d8a8b00da019a01dc3e7138e00ea00fc01f154900ee00f8a9a804b005c009818b0766003c24a810500762b441f389c71581005e1d9800f092a004c0828259049a00ec1f3801f170a271c5bb4007802600140c5800f0c3e001c00b8259049a018a00bc00f159e094400f8aa2800f187c24780050f361e6439f80130316003c0018023006e1254082806100ae0f9c12c8ac3138e2b4a002c48f009e123c009803f000a01a40078003004600dc24a861f002e041439f80070916015403e834b004a308c5e089c705363032012c013020a003c12c8025178e2aac4e38129176d01f6009810500aa003c24a801700ae0964012810518022ad44e381291799009602c8041048a115404d820f004a140c3184057801e125463089c718660a6c5fe4055801e015414d8057161a095c5fe4057801e0d2c57d82571781))) (q (ReplayFast.packedGroup 3 0x194023802300fe2e84042801b000201b4376804f166a167c3ae8086801b002c013800d1d1a003401d8027002614ec74d400d801600dc00f800d1f59002e005803d000e005403b807101061674011806f007600440f380330c6a01ec007807500d6122c23e804e801f0b3c00740158032002e005806f004e00b47398f7d001b447c3e190ed0091002e013800b0ffe467488f800c8017002c013800d80ee004403780071d3600a40f3400b801601dc003911f0f8642e4876804305aa004403d823103cd002e00386b50016075c0ea807700de009c0088e8680171ad403780271d36447c3e08fed004a0204329806f0d6a) (q (ReplayFast.packedGroup 2 0x488f87c321da0024003805302aa055c00285b505aa15e400e931a800f003403480510a2a0194016800b006e000488f87c321da00240078007003e00d49a9931b0c6a5092007c04702f6062c04280790ca200ba000c00d005a002c01380070056003c91080011cad003e013800b1d19000603480510a2a) (ReplayFast.packedGroup 0 0x30046002c01b800d006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37776 : (runProg 6 (evenMask 217) (s37776,get4 s37776 0) p37776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 46] [58] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h38 h47 h52 h54 h72 h82 h85 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s37776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z714,Z4476,Z714,Z714⟩,⟨Z1476,(R (R Z5503 u22 22) u124 124),Z1476,Z1476⟩,⟨Z2379,Z6770,Z2379,Z2379⟩⟩,⟨⟨(R u72 Z184 72),Z3670,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z822,Z4720,Z822,Z822⟩,⟨(R u91 Z1590 91),Z5963,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z6983,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R Z5091 u22 22),(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u116 Z1854 116),Z6134,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2951 57),Z7194,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z602,Z4230,Z602,Z602⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5273,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u34 Z2135 34),(R (R Z6515 u47 47) u111 111),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u128 Z3294 128),(R (R Z7638 u47 47) u111 111),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z745,Z4536,Z745,Z745⟩,⟨Z1516,Z5568,Z1516,Z1516⟩,⟨(R u108 Z2479 108),(R (R Z6834 u47 47) u111 111),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u72 Z289 72),Z3737,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u82 Z924 82),Z4930,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1634,Z6006,Z1634,Z1634⟩,⟨Z2843,Z7041,Z2843,Z2843⟩⟩,⟨⟨Z489,Z4068,Z489,Z489⟩,⟨(R u21 Z1162 21),Z5111,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1898 101),(R (R Z6213 u47 47) u111 111),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7270,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4284,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1363 27),Z5341,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2250 108),Z6596,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3321,(R (R Z7725 u47 47) u111 111),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3591,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z775 u111 111),Z4604,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1536,Z5703,Z1536,Z1536⟩,⟨Z2606,Z6892,Z2606,Z2606⟩⟩,⟨⟨(R u72 Z382 72),Z3787,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u27 Z954 27),Z4984,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6039,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2892 116),Z7073,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,⟨Z1199,Z5141,Z1199,Z1199⟩,⟨(R u101 Z1985 101),Z6288,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z3136 121),Z7344,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z676,(R Z4344 u22 22),Z676,Z676⟩,⟨(R u91 Z1387 91),(R Z5424 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,(R (R Z6682 u47 47) u111 111),Z2276,Z2276⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z802 u8 8),Z4674,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1552,(R Z5847 u124 124),Z1552,Z1552⟩,⟨(R u116 Z2679 116),Z6924,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u72 Z398 72),Z3830,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1014 u52 52),Z5069,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1812,(R (R Z6083 u47 47) u111 111),Z1812,Z1812⟩,⟨(R u121 Z2931 121),Z7146,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4168,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u72 Z1237 72),Z5188,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u72 Z2055 72),Z6451,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u128 Z3196 128),(R (R Z7429 u47 47) u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z698,Z4408,Z698,Z698⟩,⟨(R u27 Z1403 27),(R Z5455 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2336,Z6737,Z2336,Z2336⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3510,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z718,Z4490,Z718,Z718⟩,⟨Z1496,(R Z5508 u22 22),Z1496,Z1496⟩,⟨Z2450,Z6777,Z2450,Z2450⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3694,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4904,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1597 91),Z5968,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2806,Z7001,Z2806,Z2806⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨(R u82 Z1138 82),(R Z5096 u22 22),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6152 u47 47) u111 111),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2955 57),Z7229,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4240,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1329 u18 18),(R Z5315 u22 22),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2147 108),Z6571,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u128 Z3304 128),Z7658,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z750 u47 47),Z4552,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1524 u22 22),Z5596,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u57 Z2503 57),(R (R Z6851 u47 47) u111 111),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z317,Z3746,Z317,Z317⟩,⟨(R u82 Z928 82),Z4945,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u128 Z1641 128),(R (R Z6010 u47 47) u111 111),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2855,Z7047,Z2855,Z2855⟩⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,⟨Z1173,Z5116,Z1173,Z1173⟩,⟨(R u101 Z1903 101),Z6226,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7295,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z647,Z4300,Z647,Z647⟩,⟨(R u27 Z1371 27),Z5375,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2256 108),(R (R Z6610 u47 47) u111 111),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3327,(R (R Z7782 u47 47) u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3599,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z780,Z4620,Z780,Z780⟩,⟨Z1540,Z5713,Z1540,Z1540⟩,⟨(R Z2619 u52 52),Z6901,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u72 Z386 72),Z3811,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z971 91),Z5005,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z6044,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7109,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u27 Z524 27),Z4136,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1208,Z5153,Z1208,Z1208⟩,⟨(R u101 Z1997 101),Z6314,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3149 121),Z7364,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z680,(R Z4356 u22 22),Z680,Z680⟩,⟨(R u91 Z1391 91),(R Z5429 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2294 37),Z6714,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z808 72),(R Z4682 u124 124),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1559 27),Z5874,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2686 116),Z6934,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u72 Z402 72),Z3837,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u116 Z1025 116),Z5076,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1817,Z6101,Z1817,Z1817⟩,⟨(R u121 Z2935 121),Z7161,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z567,Z4184,Z567,Z567⟩,⟨(R u72 Z1243 72),Z5198,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2064,(R (R Z6473 u47 47) u111 111),Z2064,Z2064⟩,⟨(R Z3209 u118 118),(R (R Z7439 u47 47) u111 111),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z702,Z4428,Z702,Z702⟩,⟨(R u91 Z1423 91),(R (R Z5461 u22 22) u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,(R (R Z6743 u47 47) u111 111),Z2345,Z2345⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z722,Z4508,Z722,Z722⟩,⟨Z1501,(R Z5529 u124 124),Z1501,Z1501⟩,⟨(R (R Z2461 u44 44) u64 64),Z6791,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3713,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z910 82),Z4911,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1608,Z5986,Z1608,Z1608⟩,⟨Z2824,Z7010,Z2824,Z2824⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨(R u21 Z1150 21),(R Z5100 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1890 101),Z6190,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2979 121),Z7242,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4254 u22 22),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u82 Z1344 82),(R Z5319 u22 22),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2159 108),Z6579,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7676,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3570,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z755,Z4568,Z755,Z755⟩,⟨Z1528,Z5613,Z1528,Z1528⟩,⟨(R u121 Z2529 121),Z6861,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3758,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u82 Z932 82),(R Z4956 u22 22),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u128 Z1647 128),Z6024,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2859,Z7057,Z2859,Z2859⟩⟩,⟨⟨Z501,Z4100,Z501,Z501⟩,⟨Z1183,Z5131,Z1183,Z1183⟩,⟨(R u101 Z1940 101),Z6250,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z3105,Z7301,Z3105,Z3105⟩⟩,⟨⟨Z668,(R Z4314 u22 22),Z668,Z668⟩,⟨(R u91 Z1378 91),Z5399,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2264 108),Z6622,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3351,Z7806,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z787,Z4644,Z787,Z787⟩,⟨Z1544,Z5770,Z1544,Z1544⟩,⟨(R u116 Z2627 116),Z6908,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u72 Z390 72),Z3817,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 Z982 91),(R Z5039 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,Z6067,Z1765,Z1765⟩,⟨(R u57 Z2914 57),Z7116,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5162 u124 124),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2028,Z6327,Z2028,Z2028⟩,⟨(R u54 Z3167 54),(R (R Z7372 u47 47) u111 111),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z684,Z4372,Z684,Z684⟩,⟨(R u27 Z1395 27),(R Z5443 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z6723,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3390⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3651,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z813,Z4690,Z813,Z813⟩,⟨(R u27 Z1566 27),Z5953,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6940,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨(R u116 (R u82 Z1030 82) 116),Z5081,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z1825,Z6105,Z1825,Z1825⟩,⟨(R u121 Z2942 121),Z7177,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z579,(R Z4196 u22 22),Z579,Z579⟩,⟨Z1249,(R Z5211 u22 22),Z1249,Z1249⟩,⟨(R u121 Z2093 121),Z6485,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7456 u47 47) u111 111),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z706,Z4446,Z706,Z706⟩,⟨(R Z1446 u124 124),(R (R Z5470 u22 22) u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R Z2354 u38 38),Z6753,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z726,Z4524,Z726,Z726⟩,⟨Z1507,(R Z5548 u124 124),Z1507,Z1507⟩,⟨(R u128 Z2475 128),(R (R Z6824 u47 47) u111 111),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u72 Z284 72),Z3719,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u82 Z918 82),(R Z4922 u22 22),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1629 u64 64),Z5996,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2830 u53 53),Z7025,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨Z484,Z3885,Z484,Z484⟩,⟨Z1155,Z5104,Z1155,Z1155⟩,⟨(R u101 Z1894 101),Z6202,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2998 u124 124),Z7259,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z622,Z4268,Z622,Z622⟩,⟨(R u82 Z1350 82),(R Z5326 u22 22),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z6583 u47 47) u111 111),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u128 (R Z3315 u124 124) 128),(R (R Z7700 u47 47) u111 111),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z771,Z4584,Z771,Z771⟩,⟨Z1532,(R Z5660 u124 124),Z1532,Z1532⟩,⟨(R u54 (R u34 Z2558 34) 54),Z6884,(R u54 (R u34 Z2558 34) 54),(R u54 (R u34 Z2558 34) 54)⟩⟩,⟨⟨(R u72 Z334 72),Z3769,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z936,(R Z4964 u22 22),Z936,Z936⟩,⟨(R u128 Z1652 128),Z6035,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u54 Z2875 54),(R (R Z7063 u47 47) u111 111),(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z508,Z4116,Z508,Z508⟩,⟨(R Z1195 u85 85),Z5137,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1962 37),Z6270,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z3117 57),Z7334,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z672,(R Z4328 u22 22),Z672,Z672⟩,⟨(R u91 Z1382 91),(R Z5420 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6665,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z796,Z4660,Z796,Z796⟩,⟨Z1548,Z5812,Z1548,Z1548⟩,⟨Z2646,Z6917,Z2646,Z2646⟩⟩,⟨⟨(R u72 Z394 72),Z3824,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1006,Z5059,Z1006,Z1006⟩,⟨(R Z1788 u33 33),Z6078,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u57 Z2924 57),Z7137,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4156,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,(R Z5175 u124 124),Z1232,Z1232⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6332 u47 47) u111 111),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R Z3181 u64 64),(R (R Z7390 u47 47) u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z688,Z4388,Z688,Z688⟩,⟨(R u27 Z1399 27),(R (R Z5451 u22 22) u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z6731,Z2329,Z2329⟩,Z3417⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3663,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u72 Z817 72),Z4704,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1580 91),Z5959,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R u116 Z2699 116) u124 124),Z6973,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u116 Z1035 116),Z5087,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1850 116),Z6110,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2947 57),Z7186,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z592,Z4212,Z592,Z592⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5243,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,Z6509,Z2117,Z2117⟩,⟨(R u128 Z3246 128),(R (R Z7474 u47 47) u111 111),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z710,(R Z4460 u124 124),Z710,Z710⟩,⟨(R u21 Z1456 21),(R Z5480 u22 22),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2374,Z6762,Z2374,Z2374⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z715,Z4480,Z715,Z715⟩,⟨Z1483,(R Z5504 u22 22),Z1483,Z1483⟩,⟨Z2380,Z6771,Z2380,Z2380⟩⟩,⟨⟨(R u72 Z185 72),Z3689,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u72 Z823 72),(R Z4724 u124 124),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1591 91),Z5964,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z6986,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨(R u82 Z1132 82),(R Z5092 u22 22),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6136,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2952 57),Z7196,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z603,Z4232,Z603,Z603⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5294,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u34 Z2137 34),(R (R Z6516 u47 47) u111 111),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u128 Z3298 128),Z7652,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z747 u47 47),Z4540,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1519,(R Z5569 u124 124),Z1519,Z1519⟩,⟨(R u128 (R u108 Z2480 108) 128),Z6837,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨Z293,Z3739,Z293,Z293⟩,⟨(R u82 Z925 82),Z4933,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1635,Z6007,Z1635,Z1635⟩,⟨Z2850,Z7042,Z2850,Z2850⟩⟩,⟨⟨Z491,Z4072,Z491,Z491⟩,⟨(R u21 Z1164 21),(R Z5112 u124 124),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1899 101),(R (R Z6214 u47 47) u111 111),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7278 u47 47) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4288,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1364 27),Z5353,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2251 108),Z6606,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3322,Z7770,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3593,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z776 u111 111),Z4608,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1537,Z5708,Z1537,Z1537⟩,⟨Z2613,Z6895,Z2613,Z2613⟩⟩,⟨⟨(R u72 Z383 72),Z3789,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z964 91),Z4987,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u34 Z1726 34),Z6040,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u128 Z2893 128),Z7076,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4130 u22 22),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1200 u85 85),Z5144,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1987 101),Z6305,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z3137 121),Z7347,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z677,(R Z4346 u22 22),Z677,Z677⟩,⟨(R u91 Z1388 91),(R Z5425 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2281 37),(R (R Z6683 u47 47) u111 111),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z803 u8 8),Z4676,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,(R Z5866 u124 124),Z1553,Z1553⟩,⟨(R u116 Z2680 116),Z6926,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u72 Z399 72),Z3831,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5071,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1813,(R (R Z6084 u47 47) u111 111),Z1813,Z1813⟩,⟨(R u121 Z2932 121),(R (R Z7147 u47 47) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,Z4176,Z560,Z560⟩,⟨Z1238,Z5189,Z1238,Z1238⟩,⟨(R u72 Z2056 72),Z6461,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u128 Z3197 128),Z7432,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z699,(R Z4412 u124 124),Z699,Z699⟩,⟨(R u27 Z1404 27),(R Z5456 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2339,Z6739,Z2339,Z2339⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z719,Z4492,Z719,Z719⟩,⟨(R Z1498 u85 85),Z5511,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6785,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3696,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4905,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1598 91),Z5969,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2811,Z7003,Z2811,Z2811⟩⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z5097 u22 22),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u37 Z1879 37),Z6162,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2956 57),Z7232,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4244 u124 124),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1330,(R Z5316 u22 22),Z1330,Z1330⟩,⟨Z2150,Z6572,Z2150,Z2150⟩,⟨(R u128 Z3305 128),Z7661,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z751,Z4556,Z751,Z751⟩,⟨(R Z1525 u22 22),Z5598,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2511 u33 33) u53 53),Z6854,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3747,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u82 Z929 82),(R Z4952 u22 22),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u128 Z1642 128),(R (R Z6011 u47 47) u111 111),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2856,(R (R Z7048 u47 47) u111 111),Z2856,Z2856⟩⟩,⟨⟨Z498,Z4088,Z498,Z498⟩,⟨Z1180,Z5123,Z1180,Z1180⟩,⟨(R u101 Z1904 101),Z6245,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7296,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z656,(R Z4304 u124 124),Z656,Z656⟩,⟨(R u27 Z1372 27),Z5378,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2258 108),(R (R Z6611 u47 47) u111 111),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3337,Z7785,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z781,Z4624,Z781,Z781⟩,⟨Z1541,(R Z5714 u124 124),Z1541,Z1541⟩,⟨(R u116 Z2621 116),Z6902,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u72 Z387 72),Z3813,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u91 Z973 91),Z5014,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6056,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7110,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u27 Z528 27),Z4140,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1210,Z5158,Z1210,Z1210⟩,⟨(R u101 Z2000 101),Z6318,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z3155,(R (R Z7365 u47 47) u111 111),Z3155,Z3155⟩⟩,⟨⟨Z681,(R (R Z4360 u22 22) u124 124),Z681,Z681⟩,⟨(R u91 Z1392 91),(R Z5431 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2296 37),Z6716,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3385⟩⟩,⟨⟨⟨Z139,Z3642,Z139,Z139⟩,⟨Z809,(R Z4684 u124 124),Z809,Z809⟩,⟨(R u27 Z1560 27),Z5891,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2689 116),Z6935,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u72 Z403 72),Z3839,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u82 Z1027 82),Z5077,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨(R u121 Z2939 121),(R (R Z7165 u47 47) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z570,Z4188,Z570,Z570⟩,⟨(R u72 Z1244 72),Z5201,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u57 Z2067 57),(R (R Z6474 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3211,Z7442,Z3211,Z3211⟩⟩,⟨⟨Z703,Z4432,Z703,Z703⟩,⟨(R u91 Z1425 91),(R Z5462 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,Z6746,Z2348,Z2348⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z723,Z4512,Z723,Z723⟩,⟨Z1503,Z5532,Z1503,Z1503⟩,⟨(R u108 Z2472 108),Z6820,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3715,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z913 82),Z4914,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1617,Z5988,Z1617,Z1617⟩,⟨(R Z2827 u53 53),(R (R Z7011 u47 47) u111 111),(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,⟨(R u21 Z1151 21),(R Z5101 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1891 101),Z6191,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2980 121),(R (R Z7243 u47 47) u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z612,(R Z4256 u22 22),Z612,Z612⟩,⟨Z1345,(R Z5321 u22 22),Z1345,Z1345⟩,⟨Z2162,Z6580,Z2162,Z2162⟩,⟨(R u128 (R Z3312 u124 124) 128),(R (R Z7680 u47 47) u111 111),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,Z4572,Z758,Z758⟩,⟨Z1529,Z5634,Z1529,Z1529⟩,⟨Z2537,(R (R Z6869 u47 47) u111 111),Z2537,Z2537⟩⟩,⟨⟨(R Z326 u5 5),Z3760,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u82 Z933 82),(R Z4957 u22 22),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u128 Z1648 128),Z6030,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u54 Z2862 54),Z7059,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z504,Z4104,Z504,Z504⟩,⟨Z1184,Z5132,Z1184,Z1184⟩,⟨Z1958,Z6258,Z1958,Z1958⟩,⟨(R u57 Z3106 57),(R (R Z7302 u47 47) u111 111),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z669,(R Z4316 u22 22),Z669,Z669⟩,⟨(R u91 Z1379 91),Z5410,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),Z6623,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3352,(R (R Z7810 u47 47) u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z789,Z4650,Z789,Z789⟩,⟨Z1545,(R Z5783 u124 124),Z1545,Z1545⟩,⟨(R u116 Z2630 116),Z6909,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u72 Z391 72),Z3818,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z985,(R Z5051 u124 124),Z985,Z985⟩,⟨Z1773,Z6068,Z1773,Z1773⟩,⟨(R u57 Z2915 57),Z7122,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4150,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5163,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6329 u47 47) u111 111),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u54 Z3175 54),Z7375,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z685,Z4376,Z685,Z685⟩,⟨(R u27 Z1396 27),(R Z5444 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),Z6725,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3412⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3658,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u72 Z814 72),Z4692,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u27 Z1570 27),Z5954,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2696 116),(R (R Z6941 u47 47) u111 111),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3858,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u116 (R u82 Z1031 82) 116),Z5084,(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨(R u34 Z1831 34),Z6106,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u121 Z2944 121),Z7180,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z582,Z4200,Z582,Z582⟩,⟨Z1254,(R Z5218 u22 22),Z1254,Z1254⟩,⟨(R u121 Z2100 121),Z6488,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z3236 u47 47) u64 64),Z7459,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨Z707,Z4448,Z707,Z707⟩,⟨Z1447,(R Z5476 u22 22),Z1447,Z1447⟩,⟨(R Z2355 u38 38),Z6756,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z729,Z4528,Z729,Z729⟩,⟨Z1510,Z5550,Z1510,Z1510⟩,⟨Z2476,Z6827,Z2476,Z2476⟩⟩,⟨⟨(R u72 Z285 72),Z3721,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u82 Z920 82),Z4924,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1630 u64 64),Z5998,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2837,(R (R Z7029 u47 47) u111 111),Z2837,Z2837⟩⟩,⟨⟨Z485,Z4052,Z485,Z485⟩,⟨Z1157,Z5105,Z1157,Z1157⟩,⟨(R u101 Z1895 101),Z6203,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2999,(R (R Z7260 u47 47) u111 111),Z2999,Z2999⟩⟩,⟨⟨Z628,Z4272,Z628,Z628⟩,⟨Z1352,Z5330,Z1352,Z1352⟩,⟨(R u108 Z2198 108),(R (R Z6584 u47 47) u111 111),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u128 (R Z3316 u124 124) 128),(R (R Z7707 u47 47) u111 111),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u111 111),Z4588,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1533,Z5668,Z1533,Z1533⟩,⟨(R u116 (R u82 Z2571 82) 116),Z6885,(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩⟩,⟨⟨Z352,Z3773,Z352,Z352⟩,⟨(R u27 Z941 27),Z4966,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,Z6036,Z1653,Z1653⟩,⟨(R (R Z2884 u52 52) u64 64),Z7066,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,⟨(R Z1196 u85 85),Z5138,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1970 37),(R (R Z6274 u47 47) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z3118 57),Z7337,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z673,(R Z4332 u22 22),Z673,Z673⟩,⟨(R u91 Z1383 91),(R Z5421 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6666,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z798 u8 8),(R Z4664 u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1549,Z5813,Z1549,Z1549⟩,⟨(R u116 Z2674 116),Z6920,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u72 Z395 72),Z3825,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R (R Z1011 u18 18) u52 52),Z5061,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R Z1789 u33 33),Z6080,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u57 Z2926 57),Z7139,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4162,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u72 Z1233 72),Z5177,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u72 Z2050 72),Z6341,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u128 Z3187 128),Z7423,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨Z689,Z4396,Z689,Z689⟩,⟨(R u27 Z1400 27),(R Z5452 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2330,Z6732,Z2330,Z2330⟩,Z3420⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3665,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u72 Z818 72),(R Z4710 u124 124),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u91 Z1584 91),Z5960,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2738 101),Z6976,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3862,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z5088 u22 22),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z1851,Z6111,Z1851,Z1851⟩,⟨(R u57 Z2948 57),Z7190,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4216,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5258,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u34 Z2122 34),Z6511,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R Z3263 u111 111),Z7477,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z711,Z4464,Z711,Z711⟩,⟨(R u21 Z1461 21),(R Z5484 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2376,Z6764,Z2376,Z2376⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z716,Z4484,Z716,Z716⟩,⟨(R Z1494 u85 85),(R Z5505 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2381,Z6773,Z2381,Z2381⟩⟩,⟨⟨(R u72 Z186 72),Z3690,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z826,(R Z4728 u124 124),Z826,Z826⟩,⟨(R u91 Z1592 91),Z5965,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R (R Z6987 u47 47) u111 111),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨(R u82 Z1133 82),(R Z5093 u22 22),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u108 Z1862 108),Z6138,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2953 57),(R (R Z7197 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4236,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1307,(R Z5295 u124 124),Z1307,Z1307⟩,⟨(R Z2140 u44 44),Z6569,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u128 Z3299 128),Z7654,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z748 u47 47),(R Z4544 u124 124),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R Z1521 u22 22),(R Z5584 u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u57 Z2490 57),Z6848,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z298,Z3742,Z298,Z298⟩,⟨(R u82 Z926 82),(R Z4934 u124 124),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u128 Z1636 128),Z6008,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2853,Z7044,Z2853,Z2853⟩⟩,⟨⟨Z492,Z4076,Z492,Z492⟩,⟨Z1167,Z5113,Z1167,Z1167⟩,⟨(R u101 Z1901 101),(R (R Z6215 u47 47) u111 111),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7281,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4290,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1365 27),(R Z5360 u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2253 108),Z6608,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3325,(R (R Z7771 u47 47) u111 111),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨Z777,(R Z4612 u124 124),Z777,Z777⟩,⟨Z1538,Z5710,Z1538,Z1538⟩,⟨(R Z2616 u52 52),(R (R Z6896 u47 47) u111 111),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u72 Z384 72),Z3791,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u91 Z967 91),Z5002,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z1728 34),Z6042,(R u34 Z1728 34),(R u34 Z1728 34)⟩,⟨(R u128 Z2894 128),(R (R Z7077 u47 47) u111 111),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4132 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,(R Z5145 u124 124),Z1201,Z1201⟩,⟨(R u101 Z1988 101),Z6307,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z3138 121),(R (R Z7348 u47 47) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z678,(R Z4348 u22 22),Z678,Z678⟩,⟨(R u91 Z1389 91),(R Z5427 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2284 37),(R (R Z6684 u47 47) u111 111),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z805 72),Z4678,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1554 27),(R Z5869 u124 124),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2683 116),(R (R Z6927 u47 47) u111 111),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u72 Z400 72),Z3833,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u116 (R u82 Z1019 82) 116),(R Z5073 u22 22),(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1814,Z6094,Z1814,Z1814⟩,⟨(R u121 Z2933 121),Z7150,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z565,(R Z4178 u124 124),Z565,Z565⟩,⟨(R u72 Z1239 72),(R Z5190 u124 124),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u72 Z2057 72),Z6463,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u128 Z3200 128),Z7435,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z700,Z4416,Z700,Z700⟩,⟨(R u91 Z1421 91),(R Z5459 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,Z6740,Z2341,Z2341⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3514,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z720,Z4500,Z720,Z720⟩,⟨(R Z1499 u85 85),Z5514,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6787,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3708,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z4906 u22 22),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1603,Z5972,Z1603,Z1603⟩,⟨Z2813,(R (R Z7004 u47 47) u111 111),Z2813,Z2813⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1148,(R Z5098 u22 22),Z1148,Z1148⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z6170,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53)⟩,⟨(R u121 Z2977 121),(R (R Z7233 u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4248,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1331 u18 18),(R Z5317 u22 22),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2155 108),Z6577,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u128 Z3306 128),(R (R Z7662 u47 47) u111 111),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z752,Z4560,Z752,Z752⟩,⟨(R Z1526 u22 22),Z5599,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u121 Z2516 121),Z6857,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3749,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u82 Z930 82),(R Z4953 u22 22),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1644,(R (R Z6012 u47 47) u111 111),Z1644,Z1644⟩,⟨Z2857,Z7051,Z2857,Z2857⟩⟩,⟨⟨Z499,Z4096,Z499,Z499⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨(R u101 Z1933 101),Z6247,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7298,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z665,Z4308,Z665,Z665⟩,⟨(R u27 Z1374 27),Z5380,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2260 108),(R (R Z6612 u47 47) u111 111),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3339,(R (R Z7789 u47 47) u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z783,Z4636,Z783,Z783⟩,⟨Z1542,Z5715,Z1542,Z1542⟩,⟨(R u116 Z2623 116),Z6905,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u72 Z388 72),Z3814,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u91 Z977 91),Z5017,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6058,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u116 Z2904 116),Z7112,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u27 Z529 27),Z4142,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1219,Z5159,Z1219,Z1219⟩,⟨Z2011,Z6320,Z2011,Z2011⟩,⟨Z3158,Z7368,Z3158,Z3158⟩⟩,⟨⟨Z682,(R Z4364 u22 22),Z682,Z682⟩,⟨(R u91 Z1393 91),(R Z5439 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2299 u47 47),Z6719,(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3386⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨(R u72 Z811 72),Z4686,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1564 27),Z5923,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2692 116),Z6937,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u72 Z404 72),Z3840,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u116 (R u82 Z1028 82) 116),Z5078,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R u34 Z1819 34),Z6103,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u121 Z2940 121),Z7173,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z576,Z4192,Z576,Z576⟩,⟨(R u72 Z1246 72),(R Z5208 u22 22),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u57 Z2070 57),(R (R Z6475 u47 47) u111 111),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7453,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z704,Z4436,Z704,Z704⟩,⟨(R u91 Z1426 91),(R Z5463 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2351 u38 38),Z6748,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z724,Z4516,Z724,Z724⟩,⟨Z1504,Z5545,Z1504,Z1504⟩,⟨(R u128 (R u108 Z2473 108) 128),Z6821,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3716,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u82 Z914 82),Z4919,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1620,Z5993,Z1620,Z1620⟩,⟨(R Z2828 u53 53),Z7014,(R Z2828 u53 53),(R Z2828 u53 53)⟩⟩,⟨⟨Z482,Z3883,Z482,Z482⟩,⟨(R u21 Z1152 21),Z5102,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1892 101),Z6198,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2981 121),Z7246,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4260,Z618,Z618⟩,⟨(R u82 Z1347 82),(R Z5323 u22 22),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2168 u98 98),(R (R Z6581 u47 47) u111 111),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7697,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3574,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z761,Z4576,Z761,Z761⟩,⟨Z1530,Z5653,Z1530,Z1530⟩,⟨Z2541,Z6872,Z2541,Z2541⟩⟩,⟨⟨(R u72 Z331 72),Z3762,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u82 Z934 82),(R Z4962 u22 22),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u128 Z1650 128),Z6033,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u54 Z2863 54),Z7060,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,⟨Z1193,Z5134,Z1193,Z1193⟩,⟨(R u37 Z1959 37),Z6260,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z3111 57),Z7305,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z670,(R Z4320 u22 22),Z670,Z670⟩,⟨(R u91 Z1380 91),(R Z5412 u124 124),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z6653 u47 47) u111 111),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,⟨Z3353,(R (R Z7835 u47 47) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z790,Z4652,Z790,Z790⟩,⟨Z1546,Z5784,Z1546,Z1546⟩,⟨Z2632,Z6911,Z2632,Z2632⟩⟩,⟨⟨(R u72 Z392 72),Z3820,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z989,Z5057,Z989,Z989⟩,⟨(R Z1786 u33 33),Z6070,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u57 Z2917 57),(R (R Z7123 u47 47) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4152,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5164,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6330 u47 47) u111 111),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u54 Z3176 54),(R (R Z7383 u47 47) u111 111),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z686,Z4380,Z686,Z686⟩,⟨(R u27 Z1397 27),(R Z5445 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),(R (R Z6726 u47 47) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3413⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3660,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z815,Z4696,Z815,Z815⟩,⟨(R u27 Z1571 27),Z5955,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R u116 Z2697 116) u124 124),Z6944,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z3859,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u116 Z1033 116),(R Z5085 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6108,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2945 121),Z7182,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4204,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5232 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),Z6498,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u128 Z3239 128),Z7462,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z708,Z4452,Z708,Z708⟩,⟨(R u21 Z1449 21),(R Z5477 u22 22),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2368,Z6758,Z2368,Z2368⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z732,Z4530,Z732,Z732⟩,⟨Z1512,Z5557,Z1512,Z1512⟩,⟨(R u128 Z2477 128),Z6830,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u72 Z287 72),Z3722,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u82 Z921 82),Z4926,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1631 u64 64),Z6000,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2839,Z7037,Z2839,Z2839⟩⟩,⟨⟨Z486,Z4056,Z486,Z486⟩,⟨Z1158,Z5106,Z1158,Z1158⟩,⟨(R u101 Z1896 101),Z6204,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7266,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z634,Z4276,Z634,Z634⟩,⟨(R u82 Z1353 82),Z5333,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2205 108),Z6594,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3317,(R (R Z7718 u47 47) u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3579,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z773 u111 111),Z4596,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1534,Z5676,Z1534,Z1534⟩,⟨(R u116 (R u82 Z2582 82) 116),Z6889,(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩⟩,⟨⟨(R u72 Z380 72),Z3784,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z945 27),(R Z4976 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6037,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7070,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z510,Z4124,Z510,Z510⟩,⟨(R Z1197 u85 85),Z5139,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1971 37),(R (R Z6276 u47 47) u111 111),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z3124 57),(R (R Z7338 u47 47) u111 111),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z674,(R Z4336 u22 22),Z674,Z674⟩,⟨(R u91 Z1384 91),(R Z5422 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6667,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z799 u8 8),Z4668,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,(R Z5814 u124 124),Z1550,Z1550⟩,⟨(R u116 Z2676 116),Z6921,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u72 Z396 72),Z3828,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R (R Z1012 u18 18) u52 52),Z5062,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R Z1791 u33 33),(R (R Z6081 u47 47) u111 111),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u57 Z2929 57),(R (R Z7140 u47 47) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4164,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1235 72),(R Z5180 u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u72 Z2052 72),Z6343,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u128 Z3188 128),Z7425,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z690,Z4398,Z690,Z690⟩,⟨(R u27 Z1401 27),(R Z5453 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,Z6733,Z2332,Z2332⟩,Z3422⟩⟩,⟨⟨⟨Z176,Z3666,Z176,Z176⟩,⟨(R u72 Z820 72),(R Z4712 u124 124),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1585 91),Z5961,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2740 101),(R (R Z6977 u47 47) u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3863,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R Z5089 u22 22),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6124,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2949 57),Z7191,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4220,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5261,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u34 Z2126 34),(R (R Z6513 u47 47) u111 111),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u128 Z3292 128),(R (R Z7481 u47 47) u111 111),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z712,Z4468,Z712,Z712⟩,⟨(R u21 Z1467 21),(R Z5490 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2377,Z6767,Z2377,Z2377⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3509,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z717,Z4488,Z717,Z717⟩,⟨(R Z1495 u85 85),(R (R Z5507 u22 22) u124 124),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2435,(R (R Z6774 u47 47) u111 111),Z2435,Z2435⟩⟩,⟨⟨Z191,Z3691,Z191,Z191⟩,⟨Z830,Z4732,Z830,Z830⟩,⟨(R u91 Z1596 91),Z5966,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),Z6990,(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,⟨Z1135,(R Z5095 u22 22),Z1135,Z1135⟩,⟨(R u116 Z1863 116),(R (R Z6150 u47 47) u111 111),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2954 57),Z7200,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z605,Z4238,Z605,Z605⟩,⟨Z1326,(R Z5313 u22 22),Z1326,Z1326⟩,⟨(R u108 Z2144 108),Z6570,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u128 Z3300 128),(R (R Z7655 u47 47) u111 111),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z749 u47 47),Z4548,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R Z1522 u22 22),Z5594,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u57 Z2497 57),Z6850,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z300,Z3743,Z300,Z300⟩,⟨(R u82 Z927 82),(R Z4937 u22 22),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1640,(R (R Z6009 u47 47) u111 111),Z1640,Z1640⟩,⟨Z2854,Z7045,Z2854,Z2854⟩⟩,⟨⟨Z496,Z4080,Z496,Z496⟩,⟨Z1168,Z5114,Z1168,Z1168⟩,⟨(R u101 Z1902 101),(R (R Z6216 u47 47) u111 111),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7285 u47 47) u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4292,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1368 27),Z5363,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2254 108),(R (R Z6609 u47 47) u111 111),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3326,Z7774,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z778,Z4616,Z778,Z778⟩,⟨Z1539,Z5711,Z1539,Z1539⟩,⟨(R Z2618 u52 52),Z6899,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u72 Z385 72),Z3810,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z970 91),Z5003,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z6043,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨Z2895,Z7080,Z2895,Z2895⟩⟩,⟨⟨(R u27 Z522 27),Z4134,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1206,Z5146,Z1206,Z1206⟩,⟨(R u101 Z1996 101),Z6313,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z3144 121),Z7362,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z679,(R Z4354 u22 22),Z679,Z679⟩,⟨(R u91 Z1390 91),(R (R Z5428 u22 22) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z6713,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z806,Z4680,Z806,Z806⟩,⟨(R u27 Z1558 27),Z5871,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2685 116),Z6930,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u72 Z401 72),Z3835,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u116 Z1022 116),Z5074,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1815,Z6096,Z1815,Z1815⟩,⟨(R u121 Z2934 121),(R (R Z7158 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z566,(R Z4180 u124 124),Z566,Z566⟩,⟨(R u72 Z1241 72),(R Z5191 u124 124),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2058,Z6471,Z2058,Z2058⟩,⟨Z3203,Z7438,Z3203,Z3203⟩⟩,⟨⟨Z701,Z4424,Z701,Z701⟩,⟨(R u91 Z1422 91),(R Z5460 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,Z6742,Z2342,Z2342⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3515,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z721,(R Z4504 u124 124),Z721,Z721⟩,⟨Z1500,Z5521,Z1500,Z1500⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z6788 u47 47) u111 111),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z247,Z3712,Z247,Z247⟩,⟨(R u82 (R u65 Z866 65) 82),Z4910,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1606,Z5982,Z1606,Z1606⟩,⟨Z2815,Z7007,Z2815,Z2815⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨(R u21 Z1149 21),(R (R Z5099 u22 22) u124 124),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1889 101),Z6189,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2978 121),Z7239,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4252,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1332 u18 18),(R Z5318 u22 22),(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R u108 Z2156 108),Z6578,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u128 Z3310 128),(R (R Z7673 u47 47) u111 111),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z753,Z4564,Z753,Z753⟩,⟨Z1527,Z5602,Z1527,Z1527⟩,⟨(R u121 Z2525 121),(R (R Z6858 u47 47) u111 111),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3756,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u82 Z931 82),(R Z4955 u22 22),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u128 Z1645 128),Z6022,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2858,Z7056,Z2858,Z2858⟩⟩,⟨⟨Z500,Z4098,Z500,Z500⟩,⟨Z1182,Z5127,Z1182,Z1182⟩,⟨(R u101 Z1935 101),Z6248,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7299,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z666,Z4312,Z666,Z666⟩,⟨(R u27 Z1377 27),Z5388,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2262 108),Z6621,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3341,(R (R Z7803 u47 47) u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3604,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z784,(R Z4640 u124 124),Z784,Z784⟩,⟨Z1543,Z5748,Z1543,Z1543⟩,⟨(R u116 Z2626 116),Z6906,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u72 Z389 72),Z3816,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u91 Z980 91),Z5038,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6066,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u128 Z2905 128),(R (R Z7113 u47 47) u111 111),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u27 Z531 27),Z4144,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5161,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2016,Z6325,Z2016,Z2016⟩,⟨(R u54 Z3166 54),Z7371,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z683,(R Z4368 u22 22),Z683,Z683⟩,⟨Z1394,(R Z5441 u22 22),Z1394,Z1394⟩,⟨(R u101 Z2307 101),Z6722,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3388⟩⟩,⟨⟨⟨Z161,Z3645,Z161,Z161⟩,⟨(R u72 Z812 72),Z4688,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1565 27),(R (R Z5934 u47 47) u111 111),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R u116 Z2694 116) u124 124),Z6938,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u72 Z405 72),Z3841,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u82 Z1029 82),Z5079,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u34 Z1822 34),Z6104,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u121 Z2941 121),Z7176,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z577,(R Z4194 u22 22),Z577,Z577⟩,⟨(R u72 Z1247 72),(R Z5210 u22 22),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u57 Z2076 57),(R (R Z6476 u47 47) u111 111),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z3233 u64 64),Z7455,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z705,Z4444,Z705,Z705⟩,⟨(R u91 Z1428 91),(R Z5469 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2353 u38 38),Z6752,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z725,Z4520,Z725,Z725⟩,⟨Z1506,Z5547,Z1506,Z1506⟩,⟨(R u108 Z2474 108),Z6823,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3718,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u82 Z916 82),Z4921,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1628 u64 64),Z5994,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2829 u53 53),(R (R Z7022 u47 47) u111 111),(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨Z483,Z3884,Z483,Z483⟩,⟨Z1154,Z5103,Z1154,Z1154⟩,⟨(R u101 Z1893 101),Z6200,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2982 121),Z7257,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,Z4264,Z621,Z621⟩,⟨(R u82 Z1348 82),(R Z5325 u22 22),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2170,(R (R Z6582 u47 47) u111 111),Z2170,Z2170⟩,⟨(R u128 Z3314 128),Z7699,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3575,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z764,(R Z4580 u124 124),Z764,Z764⟩,⟨Z1531,Z5656,Z1531,Z1531⟩,⟨(R u54 (R u34 Z2547 34) 54),(R (R Z6876 u47 47) u111 111),(R u54 (R u34 Z2547 34) 54),(R u54 (R u34 Z2547 34) 54)⟩⟩,⟨⟨(R u72 Z332 72),Z3763,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u82 Z935 82),(R (R Z4963 u22 22) u124 124),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u128 Z1651 128),Z6034,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2869,Z7062,Z2869,Z2869⟩⟩,⟨⟨Z507,(R Z4112 u124 124),Z507,Z507⟩,⟨Z1194,(R Z5135 u124 124),Z1194,Z1194⟩,⟨(R u37 Z1961 37),Z6262,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z3112 57),Z7332,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,(R Z4324 u22 22),Z671,Z671⟩,⟨(R u91 Z1381 91),(R Z5418 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2271 108),(R (R Z6654 u47 47) u111 111),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z793,Z4656,Z793,Z793⟩,⟨Z1547,(R Z5811 u124 124),Z1547,Z1547⟩,⟨Z2639,(R (R Z6912 u47 47) u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z393 72),Z3823,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z995,(R Z5058 u22 22),Z995,Z995⟩,⟨(R Z1787 u33 33),Z6072,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u57 Z2923 57),Z7126,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4154,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u72 Z1230 72),Z5174,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6331 u47 47) u111 111),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u54 Z3178 54),Z7386,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z687,Z4384,Z687,Z687⟩,⟨(R u27 Z1398 27),(R Z5450 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z6729,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3415⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3661,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z816,(R Z4700 u124 124),Z816,Z816⟩,⟨(R u27 Z1572 27),Z5958,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R u116 Z2698 116) u124 124),Z6971,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u1 Z417 1),Z3860,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u116 Z1034 116),Z5086,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1849 108),Z6109,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2946,(R (R Z7183 u47 47) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u44 44),Z4208,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5240,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2112,Z6500,Z2112,Z2112⟩,⟨(R u128 Z3241 128),(R (R Z7463 u47 47) u111 111),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z709,Z4456,Z709,Z709⟩,⟨(R u21 Z1455 21),(R (R Z5478 u22 22) u124 124),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2371,(R (R Z6759 u47 47) u111 111),Z2371,Z2371⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z738,Z4532,Z738,Z738⟩,⟨Z1513,Z5558,Z1513,Z1513⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6833,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R u72 Z288 72),Z3724,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u82 Z922 82),Z4927,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1632 u64 64),Z6005,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2841,Z7038,Z2841,Z2841⟩⟩,⟨⟨Z488,(R Z4064 u22 22),Z488,Z488⟩,⟨(R u21 Z1160 21),Z5108,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1897 101),Z6210,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7267 u47 47) u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z637,Z4280,Z637,Z637⟩,⟨Z1356,Z5338,Z1356,Z1356⟩,⟨(R Z2222 u111 111),Z6595,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3319,Z7721,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z774 u111 111),Z4600,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1535,Z5678,Z1535,Z1535⟩,⟨Z2594,Z6890,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z381 72),Z3786,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u27 Z951 27),Z4980,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6038,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2891 116),Z7071,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z511,Z4126,Z511,Z511⟩,⟨(R Z1198 u85 85),Z5140,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),Z6286,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3132 121),Z7341,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z675,(R Z4340 u22 22),Z675,Z675⟩,⟨(R u91 Z1385 91),(R Z5423 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 Z2275 108) u124 124),(R (R Z6681 u47 47) u111 111),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z801 u8 8),Z4672,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,Z5816,Z1551,Z1551⟩,⟨(R u116 Z2677 116),Z6923,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u72 Z397 72),Z3829,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R Z1013 u18 18) u52 52),Z5066,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1799,(R (R Z6082 u47 47) u111 111),Z1799,Z1799⟩,⟨(R u121 Z2930 121),Z7143,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4166,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1236,(R Z5187 u124 124),Z1236,Z1236⟩,⟨(R u72 Z2053 72),Z6449,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z3194,Z7428,Z3194,Z3194⟩⟩,⟨⟨Z691,Z4400,Z691,Z691⟩,⟨(R u27 Z1402 27),(R Z5454 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2335,Z6736,Z2335,Z2335⟩,Z3432⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3668,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u72 Z821 72),Z4716,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1586 91),Z5962,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u54 Z2764 54),Z6980,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3864,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z5090 u22 22),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u108 Z1853 108),Z6126,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2950 57),Z7193,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4228,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5270,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u34 Z2134 34),(R (R Z6514 u47 47) u111 111),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u128 Z3293 128),Z7637,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z713,Z4472,Z713,Z713⟩,⟨Z1470,(R (R Z5496 u22 22) u124 124),Z1470,Z1470⟩,⟨Z2378,Z6768,Z2378,Z2378⟩,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37776 ok37776)
