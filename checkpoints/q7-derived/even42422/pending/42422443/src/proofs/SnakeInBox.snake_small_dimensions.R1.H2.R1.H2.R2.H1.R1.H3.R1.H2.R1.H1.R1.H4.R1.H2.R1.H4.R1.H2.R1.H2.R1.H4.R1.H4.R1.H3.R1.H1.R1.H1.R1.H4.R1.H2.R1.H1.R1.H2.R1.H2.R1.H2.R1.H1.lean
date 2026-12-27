import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s39049 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 12550791341) (lf 1144046257217454108) (lf 12550791341) (lf 12550791341)) (node (lf 1035945575865450695) (lf 1062952878165819452) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139104127639781) (lf 1071944679627030560) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 96767761850508) (lf 3195245) (lf 96767761850508) (lf 96767761850508)) (node (lf 106114751766673) (lf 9297996777246626889772) (lf 106114751766673) (lf 106114751766673)) (node (lf 7852499029) (lf 1071944679626637320) (lf 7852499029) (lf 7852499029)) (node (lf 8389566549) (lf 1071986461069115472) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521691) (lf 702645114417414168) (lf 51129505521691) (lf 51129505521691)) (node (lf 9150449853405299277976) (lf 12012601352) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861204) (lf 8781370831999322030092) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719037)) (node (node (lf 53330676293661) (lf 1135012668878323776) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 103366105989134) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 1153024867290284046) (lf 15504023779) (lf 15504023779)) (lf 3227907))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 7315365933) (lf 7084324435803647606824) (lf 7315365933) (lf 7315365933)) (node (lf 876635) (lf 130853897093200) (lf 876635) (lf 876635)) (node (lf 13503584176538450182222) (lf 8117459201921619902512) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5704687645) (lf 3539315) (lf 5704687645) (lf 5704687645)) (node (lf 1482931) (lf 9298023803242437673012) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 1153024867290284040) (lf 14967038103) (lf 14967038103)) (lf 1040503)) (node (node (lf 51131384569869) (lf 1116978479159509020) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 5369126920) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344076) (lf 8191246158425383026700) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 69826438225983)) (node (node (lf 106113677861009) (lf 5829873772398985314328) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862567457) (lf 1112477079225761818) (lf 70922862567457) (lf 70922862567457)) (node (lf 6912794663) (lf 1062971565098647566) (lf 6912794663) (lf 6912794663)) (lf 3244301))) (node (node (node (lf 1188972293469052934) (lf 3293521) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 34637904994319) (lf 7379562412976084877352) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465223) (lf 999876089398525960) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 8117459208518689669180) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 1080973874617188416) (lf 1564857) (lf 1564857)) (node (lf 16711950537) (lf 1062971565098647560) (lf 16711950537) (lf 16711950537)) (lf 8389615723)) (node (node (lf 990895282853224588) (lf 1026913083681701928) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 95509714816837451367415836) (lf 806229005090111500) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862815) (lf 9445795892225754628108) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841377)) (node (node (lf 3557138473) (lf 7379454319987958022172) (lf 3557138473) (lf 3557138473)) (node (lf 141300197728433) (lf 87966299349024) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121000009) (lf 8117414153830718210074) (lf 8121000009) (lf 8121000009)) (lf 3424537))) (node (node (node (lf 112711552868493) (lf 3342685) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622121) (lf 9298194933431208296488) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513262256791076936) (lf 792718200033984520) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007219) (lf 1071965570347958342) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957988797898440714) (lf 1134992876326379548) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639541) (lf 1117024664016584800) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 1152998479010840588) (lf 6107586587) (lf 6107586587)) (lf 68727732019293)) (node (node (lf 122606352326811) (lf 810743600102408238) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697964) (lf 1112510063635562508) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555735073) (lf 1062937480237678606) (lf 53332555735073) (lf 53332555735073)) (lf 141304358969537)) (node (node (lf 2751782921) (lf 9297969746852769595420) (lf 2751782921) (lf 2751782921)) (node (lf 15369576581) (lf 96765009854512) (lf 15369576581) (lf 15369576581)) (node (lf 15906726115) (lf 8707863086577828479002) (lf 15906726115) (lf 15906726115)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 128654538801314) (lf 1080956280149180446) (lf 128654538801314) (lf 128654538801314)) (node (lf 1035945575865442438) (lf 108863664291910) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 139104396091565) (lf 8781641058972081029152) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 221203) (lf 3342701) (lf 221203) (lf 221203)) (node (lf 132504104607889) (lf 1080990365949673516) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804051) (lf 96762392346632) (lf 14832804051) (lf 14832804051)) (node (lf 16980582645) (lf 8781650099156684619868) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025421) (lf 837753103238774808) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 84670381506568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043740) (lf 792710505600253964) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527069)) (node (node (lf 10625756967207516225564) (lf 131955623592020) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819226783) (lf 5369126926) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 1062958370958917646) (lf 15504007331) (lf 15504007331)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 11879686285) (lf 8412490009113151242280) (lf 11879686285) (lf 11879686285)) (node (lf 1925325) (lf 1071977669606621276) (lf 1925325) (lf 1925325)) (node (lf 140203907735787) (lf 990888681219424304) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1243039680132513810) (lf 3424633) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1482805) (lf 1080987067951611956) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 1062958370958917640) (lf 16711868629) (lf 16711868629)) (lf 2089207)) (node (node (lf 103914386186381) (lf 810734804009386014) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 120952453488648) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 990868890010124300) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358985951)) (node (node (lf 8265006124671624773784) (lf 7379454317788934766616) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96716463925156082222497824) (lf 891811142845382682) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 131407143297191) (lf 1153051255569743886) (lf 131407143297191) (lf 131407143297191)) (lf 3162383))) (node (node (node (lf 1188989886728962057) (lf 3375445) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11142112670088899641358) (lf 9298059825442386935848) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989319) (lf 84664140283912) (lf 6375989319) (lf 6375989319)) (node (lf 141303419347121) (lf 999902477678149692) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1677910025) (lf 3277185) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 1117024661869101120) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227720) (lf 1153051255569743880) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8255266875)) (node (node (lf 52229017165851) (lf 1134999474738790440) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021045) (lf 806241099718197260) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194654) (lf 84667764260878) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023611969)) (node (node (lf 1315106070263562274) (lf 1080956280014962716) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 141300197695649) (lf 1062947929088426016) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621361843396968520) (lf 8117459189826991996954) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3244315))) (node (node (node (lf 918828892453732493) (lf 3318163) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1369129474381430828) (lf 1144046258022760488) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184724396580936) (lf 990876586591076360) (lf 184724396580936) (lf 184724396580936)) (node (lf 2056419) (lf 9445723866517553774662) (lf 2056419) (lf 2056419))) (node (node (lf 120407194837147) (lf 864783491928686632) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825541145) (lf 1135039062794535012) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 7305604284502109274124) (lf 16846135515) (lf 16846135515)) (lf 68727329366109)) (node (node (lf 999887088878043286) (lf 900818891184865332) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1564735) (lf 1071955127001006092) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 96762392346638) (lf 15101321437) (lf 15101321437)) (lf 141304224686305)) (node (node (lf 401449) (lf 1080969474154692636) (lf 401449) (lf 401449)) (node (lf 125358017413252) (lf 999897535378866224) (lf 125358017413252) (lf 125358017413252)) (node (lf 16846282987) (lf 8117360113933724549152) (lf 16846282987) (lf 16846282987)) (lf 3326245)))) (node (node (node (node (lf 9518817198302440800262) (lf 3277117) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1417261) (lf 7896017198347805163550) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 120958292295760) (lf 4899528713) (lf 4899528713)) (node (lf 9298240007368016167084) (lf 9445732852826087604256) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 9371981913024715604014) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443482325) (lf 1071953475719790600) (lf 16443482325) (lf 16443482325)) (lf 16980549861)) (node (node (lf 4093911069) (lf 774704907478728732) (lf 4093911069) (lf 4093911069)) (node (lf 16845873339) (lf 98418102239240) (lf 16845873339) (lf 16845873339)) (node (lf 139103053766869) (lf 8781442889593360089100) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345131228)) (node (node (lf 106113677910161) (lf 1135030261064368224) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581121) (lf 120958292295694) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 122052099571726) (lf 893029) (lf 893029)) (lf 3178761))) (node (node (node (lf 4764852231) (lf 3244363) (lf 4764852231) (lf 4764852231)) (node (lf 15906218125) (lf 7084360464600666636328) (lf 15906218125) (lf 15906218125)) (node (lf 128657491869900) (lf 76966753566728) (lf 128657491869900) (lf 128657491869900)) (node (lf 140203907735727) (lf 1153018270220681264) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 103366442524850) (lf 1144046258828066868) (lf 103366442524850) (lf 103366442524850)) (node (lf 14430052505) (lf 122052099571720) (lf 14430052505) (lf 14430052505)) (lf 8658034805)) (node (node (lf 121506840682637) (lf 774711504548495400) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 122057803939848) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 1152998479011381260) (lf 69825498701911) (lf 69825498701911)) (lf 140203773386943)) (node (node (lf 1335331) (lf 1080987066072563736) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268019740704) (lf 84670381948954) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1108016365720617126) (lf 8707583863400931000346) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293455))) (node (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 9298122875837170237480) (lf 16040468655) (lf 16040468655)) (node (lf 6375989263) (lf 108856348885000) (lf 6375989263) (lf 6375989263)) (node (lf 140753663541424) (lf 8707854098070271393852) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10330428900450345598984) (lf 105562780491840) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564823) (lf 1080989268317077576) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 792710503452491788) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16980598971)) (node (node (lf 17044242358287) (lf 837764098355052588) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472885) (lf 1112497969007476748) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 1071941381091704846) (lf 1843297) (lf 1843297)) (lf 70926620958785)) (node (node (lf 3154452519) (lf 6641602571436743295004) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 846775148047990832) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843262521384) (lf 990876586591518746) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3440927))) (node (node (node (lf 9961448981879698046982) (lf 3408231) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132503030849709) (lf 7379508371979579588652) (lf 132503030849709) (lf 132503030849709)) (node (lf 102157552558725185994768402) (lf 1153006175592333320) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1859763) (lf 9445795924111591833670) (lf 1859763) (lf 1859763))) (node (node (lf 981871590655615122) (lf 1144013269854871604) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 1135043461646352504) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 8781343810401557757964) (lf 14967070875) (lf 14967070875)) (lf 141304224768237)) (node (node (lf 1318945) (lf 1144013271063314484) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 1152998479011700748) (lf 8523358271) (lf 8523358271)) (node (lf 15101321377) (lf 1071953475719790606) (lf 15101321377) (lf 15101321377)) (lf 141303419248833)) (node (node (lf 3288670217) (lf 9150485866255372320796) (lf 3288670217) (lf 3288670217)) (node (lf 56630687899719) (lf 1071955129416925232) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 846764696245076000) (lf 1941613) (lf 1941613)) (lf 3506479)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 1080987066475216926) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 129749620490291) (lf 745551) (lf 745551)) (node (lf 9298240007367613317292) (lf 8117414165925346115632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3557007379) (lf 3359091) (lf 3557007379) (lf 3557007379)) (node (lf 434227) (lf 1080966177230372916) (lf 434227) (lf 434227)) (node (lf 12618104419007622332438) (lf 990895278289027080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16443547829)) (node (node (lf 51131384602653) (lf 900805697045331996) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029082) (lf 108856349188104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218701) (lf 8707709956493916209164) (lf 139103322218701) (lf 139103322218701)) (lf 9335178535360133824700)) (node (node (lf 106113677893785) (lf 139654084034686) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222010401) (lf 135805524606990) (lf 35738222010401) (lf 35738222010401)) (node (lf 134156258156770) (lf 999920069864292366) (lf 134156258156770) (lf 134156258156770)) (lf 3293449))) (node (node (node (lf 13356032135) (lf 3178833) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 1080962877890134056) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611405) (lf 846753699786227720) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017710) (lf 8707863098672456384560) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893319) (lf 3539325) (lf 10268893319) (lf 10268893319)) (node (lf 134153036538034) (lf 1080987068354265146) (lf 134153036538034) (lf 134153036538034)) (node (lf 15101239449) (lf 999920069864292360) (lf 15101239449) (lf 15101239449)) (lf 17249018101)) (node (node (lf 990879889489084556) (lf 864783497096069160) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810925) (lf 130853897093128) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451359) (lf 9445723834631716569100) (lf 69825364451359) (lf 69825364451359)) (lf 9445881518900173848766)) (node (node (lf 1859747) (lf 6641539521041959993372) (lf 1859747) (lf 1859747)) (node (lf 141300197744801) (lf 1062947928685772826) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040425) (lf 8117360110635189665818) (lf 6913040425) (lf 6913040425)) (lf 3227925))) (node (node (node (lf 1206988891270258698) (lf 3195229) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040583343) (lf 9298167911833444024360) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 129749619949576) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 9445795918614033694780) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 756690503801831452) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 1080987070099095636) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255152219) (lf 990868890009583628) (lf 8255152219) (lf 8255152219)) (lf 16846119099)) (node (node (lf 52231030431759) (lf 131952939237420) (lf 52231030431759) (lf 52231030431759)) (node (lf 103915996946589) (lf 135799081926668) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 891800691847462926) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002361)) (node (node (lf 15503515811) (lf 7896017197248293535772) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 891809491229130800) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 1153006175592775706) (lf 8255283307) (lf 8255283307)) (lf 3244321))) (node (node (node (lf 81605370723245044522893318) (lf 3309929) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132504104607919) (lf 1080962878158569516) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 87966299193352) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 1153042459476590672) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 1008916274136809539) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 76969236594696) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 720652911562194956) (lf 1810525) (lf 1810525)) (lf 139105067180221)) (node (node (lf 53328528793625) (lf 1135009370343440442) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341871) (lf 98417028366350) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474209) (lf 990895278289027086) (lf 141302345474209) (lf 141302345474209)) (lf 9482770504547611443392)) (node (node (lf 11812544678) (lf 9371954881531346681884) (lf 11812544678) (lf 11812544678)) (node (lf 98531217821732469624815622) (lf 103359462211635) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639370194860933164) (lf 891800692518862880) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3309873))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 155655) (lf 155655)) (node (lf 15772016813) (lf 9372062967922403770396) (lf 15772016813) (lf 15772016813)) (node (lf 963883583378350214) (lf 1112518862949941308) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 130307900350637) (lf 1153009474127659040) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 11812470929) (lf 3244397) (lf 11812470929) (lf 11812470929)) (node (lf 132503030833297) (lf 9298023798844391161900) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531287651155091538) (lf 1153009474127265800) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8389566517) (lf 1153051255569743952) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946378253) (lf 711652313672171544) (lf 1946378253) (lf 1946378253)) (node (lf 1531963) (lf 16576004104) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 9445453618654073847820) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224653533)) (node (node (lf 53330676293657) (lf 1144019868133081152) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 135802302988302) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 108857020432398) (lf 15772459235) (lf 15772459235)) (lf 3260675))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 7379472340983537303592) (lf 7315234829) (lf 7315234829)) (node (lf 12175328519692063621130) (lf 135805658841168) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503516619794991923246) (lf 8191246178216592326704) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1243022086335823890) (lf 3252619) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1532083) (lf 9371810779537410097204) (lf 1532083) (lf 1532083)) (node (lf 14430036119) (lf 108857020432392) (lf 14430036119) (lf 14430036119)) (lf 974951)) (node (node (lf 88521223397517) (lf 1134992877669023772) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 12013142024) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265136760400524181660) (lf 8707754992490189996044) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 115457138711704186634747966)) (node (node (lf 123705863905425) (lf 6641530511643681980440) (lf 123705863905425) (lf 123705863905425)) (node (lf 35737953509409) (lf 806241100657721370) (lf 35737953509409) (lf 35737953509409)) (node (lf 61029808365639) (lf 1071978764487606286) (lf 61029808365639) (lf 61029808365639)) (lf 3260685))) (node (node (node (lf 1188989885655097350) (lf 3342673) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 61026184060943) (lf 8265006128515753967656) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376005711) (lf 1062926485121237000) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363565) (lf 8707755018878469062716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642887) (lf 3473791) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 1080987068756918336) (lf 1515687) (lf 1515687)) (node (lf 15101141145) (lf 1071978764487606280) (lf 15101141145) (lf 15101141145)) (lf 8389615675)) (node (node (lf 1302559) (lf 1035920282936459304) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 1112473779751305228) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699514015) (lf 720660604922314766) (lf 140202699514015) (lf 140202699514015)) (lf 70927023841345)) (node (node (lf 6778429485) (lf 8264898035527627112476) (lf 6778429485) (lf 6778429485)) (node (lf 141300197728417) (lf 98417028759584) (lf 141300197728417) (lf 141300197728417)) (node (lf 8120999977) (lf 8707709964190497603610) (lf 8120999977) (lf 8120999977)) (lf 3490073))) (node (node (node (lf 774704907479523460) (lf 3162463) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416605737) (lf 9371981909726180720680) (lf 35737416605737) (lf 35737416605737)) (node (lf 184723389923400) (lf 846761396367736840) (lf 184723389923400) (lf 184723389923400)) (node (lf 2056439) (lf 1153030364848586822) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897410068490) (lf 1144000075715338268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543145) (lf 1135039062526099552) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 5903651734897633214476) (lf 8255135771) (lf 8255135771)) (lf 70926889492573)) (node (node (lf 122606352326807) (lf 864786795630952494) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697948) (lf 999897532962947084) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313249) (lf 1071944679626637326) (lf 70925010313249) (lf 70925010313249)) (lf 141304358904001)) (node (node (lf 2751782921) (lf 9371756723147742019612) (lf 2751782921) (lf 2751782921)) (node (lf 15369674885) (lf 135801497845808) (lf 15369674885) (lf 15369674885)) (node (lf 16846266603) (lf 8781713113267584204826) (lf 16846266603) (lf 16846266603)) (lf 3227941)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 128655344124076) (lf 6641602572536254922782) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646665) (lf 108859637760070) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 9445723845626832846880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 679955) (lf 3162479) (lf 679955) (lf 679955)) (node (lf 7084346957107568115856) (lf 1117024660526923820) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1810645) (lf 990888681219162120) (lf 1810645) (lf 1810645)) (node (lf 16712114405) (lf 9445732885811436437596) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069837) (lf 131951597060120) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751532957909018) (lf 135800021008392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492374438441811996) (lf 8117360102938608271372) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104664527037)) (node (node (lf 10625756967207516209176) (lf 1026943870007279712) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 12013142030) (lf 17114325167) (lf 17114325167)) (node (lf 1053968771944571042) (lf 1071965570347876366) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 15906250925) (lf 8486276985408123666472) (lf 15906250925) (lf 15906250925)) (node (lf 1794255) (lf 1062971569863491678) (lf 1794255) (lf 1794255)) (node (lf 140203907735783) (lf 999895880608383024) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1243039680132513816) (lf 3449251) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 466997) (lf 1080989266974900276) (lf 466997) (lf 466997)) (node (lf 14430150809) (lf 1071965570347876360) (lf 14430150809) (lf 14430150809)) (lf 2023655)) (node (node (lf 121506572230797) (lf 864777999537930270) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 120958292295688) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976408625308) (lf 999876089399083020) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358887647)) (node (node (lf 8265006124671624773776) (lf 8264898033328603856920) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288241712) (lf 1112497969947000858) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108016365720846534) (lf 7305631313796454940698) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211535))) (node (node (node (lf 106507) (lf 3424597) (lf 106507) (lf 106507)) (node (lf 11142328850567662002214) (lf 9371846801737359360040) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731143) (lf 87963077820424) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541484) (lf 1062952873400860732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2214797321) (lf 3309953) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 1135039060378615872) (lf 1466535) (lf 1466535)) (node (lf 1008923978503880856) (lf 1153052355081388040) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114833147)) (node (node (lf 18144022421519) (lf 1144006673993547816) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399599773) (lf 792710508217499660) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161129118) (lf 990876586591076366) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889590881)) (node (node (lf 1315106070263595042) (lf 9150341751067296202780) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 141300197630113) (lf 1112518861070893088) (lf 141300197630113) (lf 141300197630113)) (node (lf 1621361843396968488) (lf 8707755000186771390490) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3277083))) (node (node (node (lf 918828892453707908) (lf 3342687) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369129474381430824) (lf 6641611587432091074604) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1728595) (lf 999883785980035080) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 8707863110767084290118) (lf 2056403) (lf 2056403))) (node (node (lf 120409073885339) (lf 810742495423397932) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639513) (lf 1144046262049292388) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 693631313797922828) (lf 14832853147) (lf 14832853147)) (lf 68726792364093)) (node (node (lf 999903581619609754) (lf 1008905282241953844) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4362592315) (lf 1112519959240359948) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 990888681219162126) (lf 141302345490653) (lf 141302345490653)) (lf 141304224686273)) (node (node (lf 3825541129) (lf 9298023790048298139676) (lf 3825541129) (lf 3825541129)) (node (lf 125358554284164) (lf 1112511165563125808) (lf 125358554284164) (lf 125358554284164)) (node (lf 1958123) (lf 8191147090228696973344) (lf 1958123) (lf 1958123)) (lf 3408175)))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 1106053) (lf 1106053)) (node (lf 4094042157) (lf 8264952079822667284510) (lf 4094042157) (lf 4094042157)) (node (lf 5436416009) (lf 135804450734160) (lf 5436416009) (lf 5436416009)) (node (lf 8855504637150434525356) (lf 8781713116566119088160) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 945853788618670227) (lf 3309935) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8855301943827497287824) (lf 1144046258425413678) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1761367) (lf 1153018270220419080) (lf 1761367) (lf 1761367)) (lf 16980549845)) (node (node (lf 6241394717) (lf 810733704497758236) (lf 6241394717) (lf 6241394717)) (node (lf 12819325083) (lf 135801497583624) (lf 12819325083) (lf 12819325083)) (node (lf 121510733455517) (lf 7305757406889440149516) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345131196)) (node (node (lf 123705863954577) (lf 1144037460319125600) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356260913) (lf 122057803939854) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852630117) (lf 129749620490254) (lf 7852630117) (lf 7852630117)) (lf 3211529))) (node (node (node (lf 4764917767) (lf 3260747) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511117) (lf 7379508369780556333096) (lf 103915728511117) (lf 103915728511117)) (node (lf 1810637) (lf 693631310173929480) (lf 1810637) (lf 1810637)) (node (lf 132507191861423) (lf 8191345257408394657840) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 1098981675520925874) (lf 9372080995515052818484) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868569) (lf 129749620490248) (lf 16711868569) (lf 16711868569)) (lf 8121131065)) (node (node (lf 121508719763613) (lf 783718703803252776) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 135804584968200) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 8191345237617185357836) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106334)) (node (node (lf 319523) (lf 1135039057694261272) (lf 319523) (lf 319523)) (node (lf 106115691421857) (lf 135800021450778) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 6936768489915630878746) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326223))) (node (node (node (lf 147336437276682) (lf 3473751) (lf 147336437276682) (lf 147336437276682)) (node (lf 131403519221927) (lf 8412724196293774934056) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731087) (lf 5368823816) (lf 7449731087) (lf 7449731087)) (node (lf 140753663525040) (lf 8781641074365243818044) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10805780631) (lf 16107307019) (lf 10805780631) (lf 10805780631)) (node (lf 2023615) (lf 1080990367828721736) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 846753699786244108) (lf 1794139) (lf 1794139)) (lf 17114816747)) (node (node (lf 34636696870927) (lf 864785696119324716) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557073053) (lf 76971183071244) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051153) (lf 1153006175592333326) (lf 53332690051153) (lf 53332690051153)) (lf 14167680482238421467232)) (node (node (lf 6912548903) (lf 9297933718055750565916) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 1112492473865175088) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925227) (lf 999883785980477466) (lf 1925227) (lf 1925227)) (lf 3490079))) (node (node (node (lf 9961593097067773902854) (lf 3539303) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318524493969) (lf 8264952087519248678956) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150867) (lf 792721498568917000) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 999920069864292432) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952629915) (lf 900825483422752832) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 1144050660901109880) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 9445426597056309575692) (lf 14698569883) (lf 14698569883)) (lf 141304224768221)) (node (node (lf 18144022470681) (lf 864793392700719162) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 1153057303689166860) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490593) (lf 1153018270220419086) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171700960)) (node (node (lf 3825541129) (lf 1080987066340999196) (lf 3825541129) (lf 3825541129)) (node (lf 98531217821735768226848834) (lf 1153019922709741616) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792478821) (lf 8117414157129253093408) (lf 68726792478821) (lf 68726792478821)) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 9371981904228622581790) (lf 59927477755949) (lf 59927477755949)) (node (lf 876623) (lf 129754385449040) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 8707709976285125509168) (lf 1957999) (lf 1957999))) (node (node (lf 3557007385) (lf 3391859) (lf 3557007385) (lf 3557007385)) (node (lf 483379) (lf 9297996781644673400884) (lf 483379) (lf 483379)) (node (lf 14967038163) (lf 999902477677985800) (lf 14967038163) (lf 14967038163)) (lf 16443416757)) (node (node (lf 4093878285) (lf 963856091828633628) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 108863664209928) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 8781496932788888633356) (lf 139103322218653) (lf 139103322218653)) (lf 9445872510601273245884)) (node (node (lf 106113677893777) (lf 1135043455203901560) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862567481) (lf 130853897093134) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892455) (lf 1062970465587003406) (lf 1892455) (lf 1892455)) (lf 3326217))) (node (node (node (lf 108862792450183) (lf 3211601) (lf 108862792450183) (lf 108862792450183)) (node (lf 1062952877965025420) (lf 9297969753449839362088) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832738445) (lf 891789696731021320) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 8781650074967428808752) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 516153) (lf 1135039059975962682) (lf 516153) (lf 516153)) (node (lf 16711852233) (lf 1062970465587003400) (lf 16711852233) (lf 16711852233)) (lf 17249018041)) (node (node (lf 990895282853224602) (lf 900812294115098664) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 95507501207548606221221916) (lf 140749501890568) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825364418591) (lf 8707863078881247084556) (lf 69825364418591) (lf 69825364418591)) (lf 9408965512754617893054)) (node (node (lf 3020234787) (lf 6346436651858344083484) (lf 3020234787) (lf 3020234787)) (node (lf 106115557171377) (lf 1112518860668239898) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121016393) (lf 8707655920994969059354) (lf 8121016393) (lf 8121016393)) (lf 3277077))) (node (node (node (lf 86321394720901) (lf 3244381) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176731410598) (lf 9371954888128416448552) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130856783569094) (lf 130849265795080) (lf 130856783569094) (lf 130856783569094)) (node (lf 2056437) (lf 990900775847329862) (lf 2056437) (lf 2056437))) (node (node (lf 85231410240267290920763402) (lf 864776894858919964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 1144046260975550548) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 999876089398542348) (lf 6241869851) (lf 6241869851)) (lf 9372081034554964132026)) (node (node (lf 86441664369572614550798358) (lf 1116987275252531244) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971885) (lf 990868890009886732) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332689952801) (lf 87966299193358) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002353)) (node (node (lf 15503581351) (lf 8264952078723155656732) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 1112497971423395888) (lf 680003) (lf 680003)) (node (lf 8255299691) (lf 8191345245313766752282) (lf 8255299691) (lf 8255299691)) (lf 3277089))) (node (node (node (lf 97317584773261) (lf 3391851) (lf 97317584773261) (lf 97317584773261)) (node (lf 132503030849681) (lf 9297969755648862617644) (lf 132503030849681) (lf 132503030849681)) (node (lf 981902380739747986) (lf 990879885126008840) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121131093) (lf 1062971565098647632) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214830107) (lf 131956428505155) (lf 2214830107) (lf 2214830107)) (node (lf 12416524441) (lf 98415686025224) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 8117288045344570212364) (lf 68725987057755) (lf 68725987057755)) (lf 139105067049149)) (node (node (lf 53330676293663) (lf 1008911879311720512) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 135800423710734) (lf 12953575611) (lf 12953575611)) (node (lf 17248821409) (lf 999902477677985806) (lf 17248821409) (lf 17248821409)) (lf 9482761497348356702400)) (node (node (lf 12349415590) (lf 9150620974244193681436) (lf 12349415590) (lf 12349415590)) (node (lf 98531217821735768159698950) (lf 103366106153020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399517228) (lf 990879885126402080) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3326257))))) (node (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 15772115117) (lf 6346436652957855711262) (lf 15772115117) (lf 15772115117)) (node (lf 1035941177416278150) (lf 1071960077420576828) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104396091621) (lf 8191345248612301635616) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96767761850508) (lf 3260781) (lf 96767761850508) (lf 96767761850508)) (node (lf 106114751733905) (lf 1080973873275011116) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804051) (lf 846773490995822600) (lf 14832804051) (lf 14832804051)) (node (lf 7852564565) (lf 1153052355081388112) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093878299) (lf 756688309945958424) (lf 4093878299) (lf 4093878299)) (node (lf 11584834534455804051482) (lf 84665818103816) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 105181121531399715726983196) (lf 6936768482219049484300) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 141304224653501)) (node (node (lf 10625612834976808796184) (lf 1008916277358231624) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325087) (lf 108863664209934) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 990900775847247886) (lf 15369789603) (lf 15369789603)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723149) (lf 7822194198753371848744) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695949) (lf 999920075568562268) (lf 1695949) (lf 1695949)) (node (lf 13503584176538449985582) (lf 8707755012281399296048) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1243039678521868306) (lf 3375481) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1466531) (lf 8486403092794760036404) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 990900775847247880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974935)) (node (node (lf 103914654638235) (lf 1144000076923781148) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504365) (lf 7986610184) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344028) (lf 8781541968785162420236) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457138711704186634616894)) (node (node (lf 123708011454609) (lf 1080950782188306456) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862534689) (lf 846775146571595802) (lf 70922862534689) (lf 70922862534689)) (node (lf 108203214782563297027211302) (lf 1153043558988234766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293453))) (node (node (node (lf 1188989886728839174) (lf 3195219) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 61026049777679) (lf 1080969474959999016) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747535) (lf 1071933684510195720) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 8781541995173441486908) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 9298167925027583557696) (lf 1515671) (lf 1515671)) (node (lf 16711950489) (lf 1153043558988234760) (lf 16711950489) (lf 16711950489)) (lf 8523833435)) (node (node (lf 18144022454287) (lf 131952670801960) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187741) (lf 806232303625043980) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194702) (lf 792718200033984526) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023808609)) (node (node (lf 1315079681447624738) (lf 8412471988117571960860) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 106115288670369) (lf 87968916832288) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778593321) (lf 8781496940485470027802) (lf 6778593321) (lf 6778593321)) (lf 3162395))) (node (node (node (lf 918820095555379332) (lf 3211615) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11215908654132681343016) (lf 1117024660258488360) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 184724396580942) (lf 891797393312530440) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023651) (lf 8191345269503022563398) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 131951999082526) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543129) (lf 1144046261780856928) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 6493947545257412608012) (lf 14967087323) (lf 14967087323)) (lf 70926889492541)) (node (node (lf 122608365609119) (lf 837768496401563700) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 1112511163147206668) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010214945) (lf 846773490995822606) (lf 70925010214945) (lf 70925010214945)) (lf 141304224751857)) (node (node (lf 3825606697) (lf 7084387479601361141788) (lf 3825606697) (lf 3825606697)) (node (lf 125358554317000) (lf 990890336124108848) (lf 125358554317000) (lf 125358554317000)) (node (lf 1941739) (lf 6936768493214165762080) (lf 1941739) (lf 1941739)) (lf 3260709)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 128655344107682) (lf 9297933719155262193694) (lf 128655344107682) (lf 128655344107682)) (node (lf 5436416071) (lf 135802974240838) (lf 5436416071) (lf 5436416071)) (node (lf 139104127590573) (lf 8707863089876363362336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812127763) (lf 3211631) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 1144046258291195948) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443482325) (lf 999895880608120840) (lf 16443482325) (lf 16443482325)) (node (lf 16712114389) (lf 8781713149551467921500) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569883) (lf 711654512695427100) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819341499) (lf 98417028366344) (lf 12819341499) (lf 12819341499)) (node (lf 139103322218715) (lf 8191147079233580695564) (lf 139103322218715) (lf 139103322218715)) (lf 139104664395965)) (node (node (lf 88521357631641) (lf 131956428898400) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 7986610190) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1153030364848504846) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 3162443) (lf 1543626759) (lf 1543626759)) (node (lf 12684992653) (lf 1080958479843557416) (lf 12684992653) (lf 12684992653)) (node (lf 1925327) (lf 1071986465699643500) (lf 1925327) (lf 1925327)) (node (lf 132507192058031) (lf 1062946276331094064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 499765) (lf 1080990366486544436) (lf 499765) (lf 499765)) (node (lf 16711950551) (lf 1153030364848504840) (lf 16711950551) (lf 16711950551)) (lf 2023639)) (node (node (lf 121508719730843) (lf 900806796556959774) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 135804450734088) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 1062926485121794060) (lf 1826911) (lf 1826911)) (lf 141304358887615)) (node (node (lf 8265006124671624741008) (lf 6641602569237720039448) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288241696) (lf 84667764465690) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720846502) (lf 720660608143589402) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244303))) (node (node (node (lf 122891) (lf 3359063) (lf 122891) (lf 122891)) (node (lf 11879702695) (lf 1080980470076440616) (lf 11879702695) (lf 11879702695)) (node (lf 5302181903) (lf 96760244584456) (lf 5302181903) (lf 5302181903)) (node (lf 132507124990128) (lf 1071960072789819452) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3825475609) (lf 86871082819614) (lf 3825475609) (lf 3825475609)) (node (lf 1466519) (lf 1144046259633373248) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227672) (lf 693631310173945868) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980599019)) (node (node (lf 34636831121423) (lf 783720902826508332) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 846753699786547212) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918370892693662) (lf 999883785980035086) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889590849)) (node (node (lf 1315106070263595048) (lf 9297915703657241051164) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 7121298999747529801888) (lf 1071955128343183392) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621351947657871400) (lf 8781541976481743814682) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3293467))) (node (node (node (lf 43432789794823) (lf 3440993) (lf 43432789794823) (lf 43432789794823)) (node (lf 1369129474381414440) (lf 6862999537914772619308) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839167571) (lf 1062934181702746120) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 8781650087062056714310) (lf 2056371) (lf 2056371))) (node (node (lf 120409073901723) (lf 864785690951942188) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 1117024664419237990) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 8117261023746805940236) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658419772)) (node (node (lf 999903581619609750) (lf 131953476108340) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592303) (lf 1152998479011143692) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212065) (lf 999895880608120846) (lf 123710025212065) (lf 123710025212065)) (lf 141303956250849)) (node (node (lf 466985) (lf 9371810766343270563868) (lf 466985) (lf 466985)) (node (lf 125358554316932) (lf 1062947930162167856) (lf 125358554316932) (lf 125358554316932)) (node (lf 1925347) (lf 8707655924293503942688) (lf 1925347) (lf 1925347)) (lf 3440943)))) (node (node (node (node (lf 1204357) (lf 3326269) (lf 1204357) (lf 1204357)) (node (lf 3288702989) (lf 8486313008707584557086) (lf 3288702989) (lf 3288702989)) (node (lf 1646791) (lf 122057803939920) (lf 1646791) (lf 1646791)) (node (lf 9298240007368015970476) (lf 7305757426680649449520) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1946361875) (lf 3342703) (lf 1946361875) (lf 1946361875)) (node (lf 8855301943827363070096) (lf 7084387492795500675124) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 52232641470535) (lf 891816085010481160) (lf 52232641470535) (lf 52232641470535)) (lf 16980549813)) (node (node (lf 33537319477261) (lf 837755302262030364) (lf 33537319477261) (lf 33537319477261)) (node (lf 16845889723) (lf 103366105989128) (lf 16845889723) (lf 16845889723)) (node (lf 139103053766813) (lf 846753701128798220) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345000124)) (node (node (lf 123708011454623) (lf 136355549151352) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862583869) (lf 129754385448974) (lf 70922862583869) (lf 70922862583869)) (node (lf 15906676963) (lf 130849266335758) (lf 15906676963) (lf 15906676963)) (lf 3227913))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 130304812916909) (lf 8264952085320225423400) (lf 130304812916909) (lf 130304812916909)) (node (lf 1941709) (lf 720652908340805640) (lf 1941709) (lf 1941709)) (node (lf 140203773452463) (lf 8707854091473201627184) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675520925874) (lf 1080969476167958586) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101239497) (lf 130849266335752) (lf 15101239497) (lf 15101239497)) (lf 8658034745)) (node (node (lf 121508719730829) (lf 810740301567524904) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 129754385448968) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 8707854071681992327180) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099734106302)) (node (node (lf 811043) (lf 1144046256949018648) (lf 811043) (lf 811043)) (node (lf 106115691323553) (lf 990890334647713818) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121016421) (lf 7305703371390492999706) (lf 8121016421) (lf 8121016421)) (lf 3178773))) (node (node (node (lf 147337511018506) (lf 3539287) (lf 147337511018506) (lf 147337511018506)) (node (lf 131404458762415) (lf 1080987067146305576) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972615) (lf 120952453185544) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 8707863105269526151228) (lf 1007699) (lf 1007699))) (node (node (lf 12416458905) (lf 16107307075) (lf 12416458905) (lf 12416458905)) (node (lf 1368215) (lf 1117024662405972040) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 891789696731037708) (lf 6376104027) (lf 6376104027)) (lf 17114816731)) (node (node (lf 52228882915343) (lf 1008900884195442732) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 98415686582284) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329693) (lf 792721498568917006) (lf 70925010329693) (lf 70925010329693)) (lf 14167680482238421270592)) (node (node (lf 6912598055) (lf 6862999529118679597084) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933327044768) (lf 891809487940640816) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 1062934181703188506) (lf 7449976939) (lf 7449976939)) (lf 3178785))) (node (node (node (lf 9961593105863866925062) (lf 3211625) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849705) (lf 8412526040109193527340) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 846764694902669320) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 1062970465587003472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983818403986) (lf 131954280783936) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526441) (lf 1144052859924365436) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 6493974566855176880140) (lf 16846119067) (lf 16846119067)) (lf 141304224768189)) (node (node (lf 53328528793629) (lf 1008908580776837178) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341883) (lf 84665818103822) (lf 8523341883) (lf 8523341883)) (node (lf 17248821469) (lf 891816085010481166) (lf 17248821469) (lf 17248821469)) (lf 9482770506747171569856)) (node (node (lf 101166882300070) (lf 9150593952646429409308) (lf 101166882300070) (lf 101166882300070)) (node (lf 98530627489893313900199942) (lf 891816092325429308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792478765) (lf 8707709967489032486944) (lf 68726792478765) (lf 68726792478765)) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 1144046257351671838) (lf 59926672416781) (lf 59926672416781)) (node (lf 647179) (lf 129750358917200) (lf 647179) (lf 647179)) (node (lf 69826438324271) (lf 8781496952580097933360) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5704491033) (lf 3424627) (lf 5704491033) (lf 5704491033)) (node (lf 417827) (lf 8486367063997741006900) (lf 417827) (lf 417827)) (node (lf 14430134471) (lf 1062952873400696840) (lf 14430134471) (lf 14430134471)) (lf 9298276040562678857908)) (node (node (lf 6241361933) (lf 1008892088102420508) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026805) (lf 108859637678088) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 891789697402585100) (lf 139103053717661) (lf 139103053717661)) (lf 2089087)) (node (node (lf 123705863938193) (lf 1144050654458658936) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738221944865) (lf 135805658841102) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913024071) (lf 1071977664975962126) (lf 6913024071) (lf 6913024071)) (lf 3178765))) (node (node (node (lf 22541666164743) (lf 3244369) (lf 22541666164743) (lf 22541666164743)) (node (lf 1433647) (lf 7084387486198430908456) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 76971182751752) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762365821102) (lf 8781713125362212110384) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 1144046259230720058) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14295834777) (lf 1071977664975962120) (lf 14295834777) (lf 14295834777)) (lf 1153058410315284664)) (node (node (lf 8117414157133615939724) (lf 954855489643642920) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919687708) (lf 98415686041612) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 105784551419033653416149022) (lf 8781650055176219508748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2105473)) (node (node (lf 3557105699) (lf 6641584557038233780252) (lf 3557105699) (lf 3557105699)) (node (lf 141300197728441) (lf 806241101060374560) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121016361) (lf 7305757414586021543962) (lf 8121016361) (lf 8121016361)) (lf 3293461))) (node (node (node (lf 95117487743109) (lf 3277149) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 1080989266169593896) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 140746078404616) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 999907975236288582) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 1035913683047833628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 1080987070233313366) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 1062926485121253388) (lf 8255168603) (lf 8255168603)) (lf 2072701)) (node (node (lf 88521357615255) (lf 1135001673762045996) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905906333) (lf 990890333708189708) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329633) (lf 990879885126008846) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002305)) (node (node (lf 15503515783) (lf 1080962877084827676) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 96762392371248) (lf 811075) (lf 811075)) (node (lf 13355992209000642732130) (lf 8707854079378573721626) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3326241))) (node (node (node (lf 10738606220) (lf 3441003) (lf 10738606220) (lf 10738606220)) (node (lf 97318390276241) (lf 9371756731943835041836) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 999887084514967560) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 1071978764487606352) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236557) (lf 138554572243011) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 76973799997448) (lf 16711622825) (lf 16711622825)) (node (lf 53332555816989) (lf 8191075021639542636556) (lf 53332555816989) (lf 53332555816989)) (lf 141304224719085)) (node (node (lf 35736342732825) (lf 131954281414720) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 98418102239246) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 1062952873400696846) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162371)) (node (node (lf 101166882300070) (lf 1117024659453181980) (lf 101166882300070) (lf 101166882300070)) (node (lf 127008023060679) (lf 103362079621180) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788191944845590572) (lf 999887084515360800) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359031))))) (node (node (node (node (node (lf 548871) (lf 3359035) (lf 548871) (lf 548871)) (node (lf 102266259734690) (lf 6641584558137745408030) (lf 102266259734690) (lf 102266259734690)) (node (lf 1035945575462789254) (lf 108857020432435) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507057823917) (lf 8707854082677108604960) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 1080987067414741036) (lf 132503030800529) (lf 132503030800529)) (node (lf 1745107) (lf 891809487940616200) (lf 1745107) (lf 1745107)) (node (lf 7852433461) (lf 8707863122861712195676) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241361947) (lf 810731505474502680) (lf 6241361947) (lf 6241361947)) (node (lf 11585104751533025091634) (lf 98416625664008) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441861148) (lf 7305703363693911605260) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224522429)) (node (node (lf 10625756950164884652056) (lf 131954818285640) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 135802974158862) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 999907975236206606) (lf 15772475619) (lf 15772475619)) (lf 3318163))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 12685025453) (lf 8264916056523206393896) (lf 12685025453) (lf 12685025453)) (node (lf 1794253) (lf 1062970470351863900) (lf 1794253) (lf 1794253)) (node (lf 13503584176538181550126) (lf 8781541988576371720240) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1243039680132481042) (lf 3408249) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 1466515) (lf 1080973873811882036) (lf 1466515) (lf 1466515)) (node (lf 14430150857) (lf 999907975236206600) (lf 14430150857) (lf 14430150857)) (lf 2040055)) (node (node (lf 121506840682651) (lf 756691608480841758) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504349) (lf 16576544776) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 9445624755439914237964) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358985967)) (node (node (lf 8264866511433774596240) (lf 6346436649659320827928) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862469153) (lf 1112492472388780058) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143526599) (lf 1071986461069115406) (lf 131407143526599) (lf 131407143526599)) (lf 3326221))) (node (node (node (lf 9740205152083657170950) (lf 3342675) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61027123585039) (lf 1080973873006575656) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465167) (lf 1152998479010824200) (lf 5436465167) (lf 5436465167)) (node (lf 141303419363505) (lf 990895278289190972) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 3211649) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 1080990367291850816) (lf 2023609) (lf 2023609)) (node (lf 16711753881) (lf 1071986461069115400) (lf 16711753881) (lf 16711753881)) (lf 8523833403)) (node (node (lf 34636831121435) (lf 1116985076229275688) (lf 34636831121435) (lf 34636831121435)) (node (lf 139101174472891) (lf 792710503654096908) (lf 139101174472891) (lf 139101174472891)) (node (lf 8265145767599913156766) (lf 891797393312530446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023808577)) (node (node (lf 1315106069726691362) (lf 8486258964412544385052) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 141300197695665) (lf 135800424103968) (lf 141300197695665) (lf 141300197695665)) (node (lf 8120770601) (lf 891797393983979546) (lf 8120770601) (lf 8120770601)) (lf 3195163))) (node (node (node (lf 918828891648401540) (lf 3277151) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369121227842879528) (lf 1135039058768003112) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1513262256791076936) (lf 84667764260872) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023635) (lf 8707854103567829532742) (lf 2023635) (lf 2023635))) (node (node (lf 102815008792731) (lf 774711499381112872) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 1117024664285020260) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 6936669403027247153164) (lf 14832853203) (lf 14832853203)) (lf 70926889361469)) (node (node (lf 855771900802187414) (lf 864790094165835828) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808193998979228) (lf 1062947927746248716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12987084341976316379168) (lf 891809487940616206) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 141304224751809)) (node (node (lf 3288670217) (lf 9297996768450533867548) (lf 3288670217) (lf 3288670217)) (node (lf 116561924391044) (lf 999895880608145456) (lf 116561924391044) (lf 116561924391044)) (node (lf 16040943843) (lf 792721500716531744) (lf 16040943843) (lf 16040943843)) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3195197) (lf 548899) (lf 548899)) (node (lf 128655344124066) (lf 6641611579735509680158) (lf 128655344124066) (lf 128655344124066)) (node (lf 44535120453641) (lf 999907980940656710) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167116) (lf 8781650066171335786528) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10403111059) (lf 3260783) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 1080969475362652206) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 2007253) (lf 1062946276330831880) (lf 2007253) (lf 2007253)) (node (lf 16712114357) (lf 9445804943405474496604) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214830093) (lf 756690508969213980) (lf 2214830093) (lf 2214830093)) (node (lf 12685107355) (lf 135800423710728) (lf 12685107355) (lf 12685107355)) (node (lf 123709890977949) (lf 8707655913298387664908) (lf 123709890977949) (lf 123709890977949)) (lf 139104127525053)) (node (node (lf 88521357631633) (lf 1117015862554853472) (lf 88521357631633) (lf 88521357631633)) (node (lf 9371810785588751483038) (lf 16576544782) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7315693667) (lf 120952453726222) (lf 7315693667) (lf 7315693667)) (lf 3383707))) (node (node (node (lf 2617368583) (lf 3195211) (lf 2617368583) (lf 2617368583)) (node (lf 15906349229) (lf 9297933724652820332584) (lf 15906349229) (lf 15906349229)) (node (lf 1925339) (lf 1153051258992459884) (lf 1925339) (lf 1925339)) (node (lf 140203907735759) (lf 1071953475720052784) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1677910023) (lf 3219847) (lf 1677910023) (lf 1677910023)) (node (lf 958517) (lf 1135039059573309492) (lf 958517) (lf 958517)) (node (lf 16711868617) (lf 120952453726216) (lf 16711868617) (lf 16711868617)) (lf 2039929)) (node (node (lf 103914654638221) (lf 131951999713310) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 122052099334152) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034719) (lf 1071933684510752780) (lf 53332690034719) (lf 53332690034719)) (lf 140204578824415)) (node (node (lf 8265006124671490523280) (lf 8412526029114077249560) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268288176160) (lf 98416626106394) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1108012517094375590) (lf 8117288053041151606810) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260687))) (node (node (node (lf 221195) (lf 3408215) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1080981569588084776) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 103358119657480) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 1153024867290447932) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 3825410057) (lf 92368640958504) (lf 3825410057) (lf 3825410057)) (node (lf 1564839) (lf 1080987069293789256) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 720652908340822028) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16980599003)) (node (node (lf 52229017165839) (lf 810742500590780460) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021021) (lf 846775145632071692) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371950412022486253726) (lf 1062934181702746126) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889394241)) (node (node (lf 2751782947) (lf 9371702679952213475356) (lf 2751782947) (lf 2751782947)) (node (lf 9445602264933595545776) (lf 1112519960582537248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361843396739112) (lf 9445624763136495632410) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3326235))) (node (node (node (lf 43433863667727) (lf 3514795) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524526737) (lf 7084360466799689891884) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 1071941381091704840) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 9445732873716808532038) (lf 1859795) (lf 1859795))) (node (node (lf 837756402579759250) (lf 1144008871808360492) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 1144046262183510118) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 8707556834106585333772) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672658288700)) (node (node (lf 999903581552459926) (lf 1135006071808557108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 1153019920293822476) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 1062946276330831886) (lf 17248821471) (lf 17248821471)) (lf 141303956250817)) (node (node (lf 335881) (lf 8486403079600620503068) (lf 335881) (lf 335881)) (node (lf 1630279) (lf 1112518862144634928) (lf 1630279) (lf 1630279)) (node (lf 2056427) (lf 7305757417884556427296) (lf 2056427) (lf 2056427)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 7315267629) (lf 9371756724247253647390) (lf 7315267629) (lf 7315267629)) (node (lf 647235) (lf 135804584968272) (lf 647235) (lf 647235)) (node (lf 9298226494919463764140) (lf 846773492338098224) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3556974611) (lf 3482023) (lf 3556974611) (lf 3556974611)) (node (lf 1466419) (lf 8486340042399976734772) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 103359462211592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443547861)) (node (node (lf 51129505521677) (lf 864776900026302492) (lf 51129505521677) (lf 51129505521677)) (node (lf 16845856923) (lf 135802302988296) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218709) (lf 8117414146134136815628) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513899808129212)) (node (node (lf 88521223381137) (lf 138554572406908) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738222010417) (lf 129750358917134) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 140746078945294) (lf 16443613413) (lf 16443613413)) (lf 3260681))) (node (node (node (lf 13355901063) (lf 3342667) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577741) (lf 8486313014205142695976) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679501) (lf 792710503452475400) (lf 1679501) (lf 1679501)) (node (lf 9372026984762366017742) (lf 8781641067768174051376) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 134152768102578) (lf 9298023806540972556346) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711950549) (lf 140746078945288) (lf 16711950549) (lf 16711950549)) (lf 13872528070710259515448)) (node (node (lf 846764701413228684) (lf 837761899331797032) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311917) (lf 135805524606984) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364451415) (lf 8781641047976964751372) (lf 69825364451415) (lf 69825364451415)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 6198817663272125448220) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 999897533902471194) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040457) (lf 792718202181648410) (lf 6913040457) (lf 6913040457)) (lf 3195157))) (node (node (node (lf 1206988891270258698) (lf 3178845) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040452263) (lf 9150593959243499175976) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 122052099031048) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 8781713131959281877052) (lf 679987) (lf 679987))) (node (node (lf 101165808427158) (lf 711654507528044572) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023575) (lf 1144046260170244168) (lf 2023575) (lf 2023575)) (node (lf 6241869907) (lf 76971182768140) (lf 6241869907) (lf 6241869907)) (lf 17114816699)) (node (node (lf 52228882882575) (lf 1035922481959714860) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472861) (lf 76973800554508) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051105) (lf 846764694902669326) (lf 53332690051105) (lf 53332690051105)) (lf 14167680481138641207360)) (node (node (lf 11745435815) (lf 7084360458003596869660) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 891811144321777712) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315742819) (lf 1071941381092147226) (lf 7315742819) (lf 7315742819)) (lf 3211553))) (node (node (node (lf 9961593105864873598986) (lf 3228009) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783057) (lf 8486313016404165951532) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698602707) (lf 891800691847462920) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 1071977664975962192) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952621714) (lf 1008916274136809483) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526425) (lf 98418102820912) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 6936696424625011425292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180253)) (node (node (lf 35736342749209) (lf 1035930178541109306) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 98416625664014) (lf 4228243487) (lf 4228243487)) (node (lf 15101304993) (lf 103359462211598) (lf 15101304993) (lf 15101304993)) (lf 9482770506746634698944)) (node (node (lf 101166882300070) (lf 9298167905236374257692) (lf 101166882300070) (lf 101166882300070)) (node (lf 98531217785703672605851654) (lf 1112497972228702268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399517284) (lf 8781496943784004911136) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244337)))) (node (node (node (node (lf 89070240841860) (lf 3522881) (lf 89070240841860) (lf 89070240841860)) (node (lf 4094009357) (lf 6641602578033813061672) (lf 4094009357) (lf 4094009357)) (node (lf 876611) (lf 135805524607056) (lf 876611) (lf 876611)) (node (lf 69826438291503) (lf 891809488611885104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704687641) (lf 3473779) (lf 5704687641) (lf 5704687641)) (node (lf 417811) (lf 1080969475765305396) (lf 417811) (lf 417811)) (node (lf 14967038151) (lf 1071960072789655560) (lf 14967038151) (lf 14967038151)) (lf 991351)) (node (node (lf 6241624093) (lf 131951865495580) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026797) (lf 135802974158856) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053652125) (lf 8117459182130410602508) (lf 139103053652125) (lf 139103053652125)) (lf 70927023726687)) (node (node (lf 123708011454621) (lf 1144052853481914492) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567473) (lf 140749501890574) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449927751) (lf 1153042459476590606) (lf 7449927751) (lf 7449927751)) (lf 3195149))) (node (node (node (lf 40134926082057) (lf 3260753) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189316623) (lf 1080966176425066536) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 990868890009567240) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 891816085681651772) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546503) (lf 3408255) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 8265042170506912530496) (lf 1515699) (lf 1515699)) (node (lf 16711852185) (lf 1153042459476590600) (lf 16711852185) (lf 16711852185)) (lf 8523849851)) (node (node (lf 990895282651873420) (lf 1008898685172187176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95509714830349899919622172) (lf 135799081385996) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664121374) (lf 9445732841830971326476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841401)) (node (node (lf 6778429475) (lf 7084306414808068325404) (lf 6778429475) (lf 6778429475)) (node (lf 106115557105825) (lf 846775146974248992) (lf 106115557105825) (lf 106115557105825)) (node (lf 6912811049) (lf 846761397710192666) (lf 6912811049) (lf 6912811049)) (lf 3326229))) (node (node (node (lf 95118293082253) (lf 3293533) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 1080990365681238056) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791076936) (lf 720660604922314760) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007251) (lf 1062958370958999622) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897477251082) (lf 131951864864796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639449) (lf 1080990369439334496) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 1071933684510212108) (lf 6376087579) (lf 6376087579)) (lf 70926889607261)) (node (node (lf 105014166282395) (lf 1144008873016803372) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 990868891822161932) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313297) (lf 999887084514967566) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969585)) (node (node (lf 1384489) (lf 9150395794262824747036) (lf 1384489) (lf 1384489)) (node (lf 15369674953) (lf 98418102501424) (lf 15369674953) (lf 15369674953)) (node (lf 16040960235) (lf 8781641055673546145818) (lf 16040960235) (lf 16040960235)) (lf 3178789))) (node (node (node (lf 11812348044) (lf 3178861) (lf 11812348044) (lf 11812348044)) (node (lf 132503030833321) (lf 7084387488397454164012) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241820755) (lf 1062937480237678600) (lf 6241820755) (lf 6241820755)) (node (lf 8389566565) (lf 1153043558988234832) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477275) (lf 139654083887171) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622809) (lf 135799081369608) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 8707583855704349605900) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719069)) (node (node (lf 53328528777241) (lf 1116998270368809024) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 135801497583630) (lf 12953575583) (lf 12953575583)) (node (lf 6778806307) (lf 1071960072789655566) (lf 6778806307) (lf 6778806307)) (lf 3195139)) (node (node (lf 12349472937) (lf 1135039057962696732) (lf 12349472937) (lf 12349472937)) (node (lf 127008023109831) (lf 135802303152188) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399468076) (lf 1062937480238071840) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p39049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28360dc820e80c306846c18f8d1f2e328c012841b1cbe17ec44088af0fea21fc45687c50f52114472e84531cc210fc21384290876018472d8faf1ea6398c38b839f141a01bc1344f538ae63d4a7d7cd8308a2397420e8419028605840388dc7047a043406f830304153e5e0d08f969f5b1cc42a54fab8cba19a438c4fa989ca10c27ccc72b0c793e5e68e811b1f313e367cb81a11f2206847c6839d0836397c2fd88851122204415683429f4f3a8c43f480f915e203a7d2c5550a0d3e8e17a83ce9e9310747a44fa1877206b27cfc01b1eed3e7600a80f49f3710bc1074f99883a106c72f8f411a393e5e0888f8c9f2b08f47674f9388fa14227c8c21b1cbd3e3e27880f69f1b06846fc4f8791222042463c8170f4d068620d8447118e06846c48d750bf621fc45687c5088e110c6c38f871ab205846a38105088e110c6c381611a8e050c78b4f878222111c442889110ba3e1c6c2888710d21e947ba8cd50876110c6c384e5073a220445787d7028606242a8845d1a8e04ac7c5c48b0a453dd620e8f749e2f107420c8f169f1322443ed445d883a106422e4f4f8bd608ec1054859915e216243ac5eb0c7911767a7887e8343111c22288c7088610fc20d84190342362c6c48d871b1a35d4562872b0bf636144408885115e22443fa887510ba3e1c6ac85730a96109c21784f11a8e0434283850908ba11f421f841d08363d0c66a8c511d9e08f4320859b03e21734010858d07d93e1e20c85611f013e0e4428ec90a0d3dee2f584309ef315bc2a54ac589ca1cac2b5854a918f084c10b8e428343106c7bc85fb088e09747bd8d75073e06823abc56d1f0d068622384431b0e11146c588851122217444088af118e20ec39e843f08323e0c2b88f871b0a1c5c2af850108d21d5c4c88ac508fa102c35781a109a13e1e21d813109ca152c29185270e5e3e1634987129f071cf46ac83d3010615944c0897b0ad21c5a7c0c1190a0d3dfe20984689efb0e7c0f8826c9ef73de42238f6d19a93de62238d889eef17ac1074f75822a015a7b9c4f101e13dc6234826d1edf3cdc4204f6d88363d2a7b5c6ad0d52153a7b4c6ad0d5215127b3c0530f3a1e7c45688af0f8a1e4c06e800300893d9602a879d115a1f140818f169ec707c40fc8a469ec301543cf88af0f263d7e0f380449ebb0c3c0794f5b888e35d23e5c8910f953d6631e864704753d5e323863c9eab127c2a24f538e56152a37ac6f50e0219d27a8c1e91db53c4e07e8f129e9f22b43e28f169e9b1aec2674f4b9e7e01527a1c6eb1e853d2674f80569e8f3cac42f43b987720f2416c4f45854e0a9400f4f43823a08947a0c0531e7f3a7c2fd4ed983e23b6279ec7a510d2221c74c4f3b8dba17ea79cc77b0c621dd279bc8690ff13cd621e806a9e6710e47614f318096043c0294f2f8ac211a2796c0591d3e17e2795c869110d153621b806a8a93153421585488c5f10b421785468c5318bc31484309de71aa41c38ef28e6f1aa439b434d869a1b443894f298f5222b43c84f27858a0b040b74f258ada149a41bc83708453c8e02a8f2188c23c7e3d3881710853c763d080451e37228c3ca48bd915e22023b1c3810ec60f52184c29b061122ee16282c102cd1af645e88ba85fb1a9c17e86bc9e33137c0aa80dc833f067c1e94f178112037278ac48b07cd3c4e044805301ba3c46751879c9e1f0b540b34f0d904e228c3d648b990c622b441c481f903e208445c4807917a201a785c6a70d793bc63538ef09e13127c2a34f07890a19d2782c6a705fa3bc2781c66b0e293c061c5863a82d71a440b548c38d2a0ada3e8c15b057a230c3e84eff823e33b21a8c6a90d961cca15ac2a106a20bb434a82b49deb1aac77a4efd903a22a645588a885a31a4438a42b985420ae20b5c6050e2505a60b482d102d5338e0838ce29df7061c77cc79f115e1f5a3c6c78d103d3bde0818d328f8322ac3e048998d4e1a3c17986bc8f1f1e3c44c86589deb16042d74ef38dae1cda3fec78f0ffa0af2778c6890d791f0e34c82b68f171e2c3e142b385420aca15bc2a1056d28f6361830785360c1a426c8bd109928c636587348f7722443dd471b89d603c2158c2a105611c5e38d865b0e2d26fe4df8a31064e28f2777c6910e323bb633485989dd71a4c38c4ee986da3b9e1d88ead857a3ab440c43d78d5607642c485ac87a70f5c16083d29dcb0b0416781fa95e32b24578874315e53b8e09883c7804201921dbc3c7076e0b6243cc49f08051e1e3c3887883fb0bd40fe8ee1859e0f3a749c0211d253b7e15e87ed118722ac4004897804210dc03347ef918607fe44b87ee83f307e416181fe9dbb076c2c085ac9db7085476cc0551daf099c76ac79f115e1fd2769c4111d693b46128863a9d9f07c41334ecd8a0e3b2e3d18ec991222172763c1ef038d3b160f780449d8717942184ec1837219d275fc2310c251f9e43487e69d7b13b433a4ebb848601d275cc4f108613a7674e80549d6f1bac2fe40558096015275ac02b008901d60268074909f19644278eb3916a226a758c8ad10453abe45787929d5b22f43fe4eab8196061a754c03100e93a9e3ce8ea5915a1ea2751c8ad0f893a863e388af0f553a7e44388690f493a760e38e9b8f421f8e45187e29d3316442fc4e9788da125a74ac3870dae0c62749c43707d13a4616e831d0755) (ReplayFast.packedGroup 6 0x12c80447958f2a221a440c5d50c491e563ca8e1708160134231883b115e22048028d05026200842a68211086615dc245852b07da403e36e900b8b1a17fa2e4c59f0b911e56771879510463452771c433169b01ec7714823992e102c018804d07b2014c3d3879d0f3e205c45688af10561ea43c983f507ee3aa4039804506ee02cc5fc8bfd0b3e403a3cac40b006201341ec8463107220f445688a30f52208c3ca8ea900e60fd41fb837701661a94802900b00f630e45a6859f1da6403e0ea81f3201b0af440088ab0fda092a805cfaf1872102c762500588164014231479b902e1e6a804d0051ffd221e443803108660f642bb848b07ce008468a8c39081e3ffc41c883d115a228c411879507ea010c24980c70995221e02688871c9e014c3d388171086400a803c1270e35401641d8ff300a5400e20684629fff103c2314887886601342bb848b07ce0f9400b858d00a6221c3d3879f0dba205c457852110861e4c2728fff200307bc7694fff992e326c2ac8464910f013402987a50f3a21a445688870f5217fc2fb8ea90422174c11e82089ffb1a443894ffb8bd609441044ff98dd6141a759c2bd0cb23acc3ff4fdf89ce19d27eecfdd022a3f7a7eeccf9021236b2402c2bd104220123e3c8af0f8d1f6e7ee87da9fef3fdc08681191b593fde6fd80ff1ba128362f68a0c9feb1e4c7f9c8af0f3d3fc608f81051a953a561518e949fdf1b5439b4fed8dd617ea7f5c1f100aa3b54136431985460e1418c4f5b883610643758f5a9fc31bac4c04f4983d2071a7a0c98312f61d144bf4d9f8fea09b242ec5630a0d1fe615183188faf1b943758d9e88bb3e240c243f9873a09a2030c5ef0ce9015e030844d088235dc3eb8061089a11242208d911b260fe40b08d49020a110422684491b2205846a481430436106c02b8d8f0dd6117202bc441089a11246c8844b1b2a015c0b08d490286086c20d843b02623c9436e845d88ba17ea02bc1611a92050c10d841b19ae3d242fd86e51b2e1cac5c7843f083a106402b87a50f3a21a445687f90f8a037c181832304d208f47f043f980c2112c22684411b2a11246c887d7087e0fe408d8cd70eae047c6c743f980c211342208d930436112c6ca84491b221f5c21f841b08323d0466b87571b1e1bac2fd887f1102221445688af1122208c3fa885d0a0e15441fc4f95873e0cfa1fcc441089a314c1fc8f7d1b2d0fe6220844d18a600ac2258d950892364421f84170e563d4c2a4842f09263e54320859b08220fe23abcac50ead3d0610d841d08363d047a18d8e9e8310fc20e841b158a3d046cb4fe98bd6082a7f3c11b023e34a23fdc8170ff50f3e0d581a705ee0f3a7a0c6e51e813f963cf88af0f26226a7c1c0c701493dd623986749eb73e0c2fd489b83e23b4a3ebc06108821f5c2268d7690df226c32c47d780c2113422484411b2201843eb8441089a364a408c8a30f2a3b4a3ebcf7500c21134220841b0832086c437839d1eb6050c6c786eb023217ec4408885115e22443eb881110ba0d0c284809f03093f862f58fe09eb70e7410d844b089a110421f841b083204445c78d8f1b2a1bac2fd8881110a22bc44887f51022217419f8507060615442b18d970e56152c2178f5b1fc3190410781b9036e16ba437c061089a11046ad47d390de1f4a7bac061089a11242208d910ad23dd27efc0ff19d53dd6030844b089a1124220843f1fbe3dd46c88d9509ca10ec7bd4f75889a110420d8cd71b26356c6cb821d0dca3cfc7ba4fdf80c211342208d9300c2112c2268449088210fc20d821b1fbe17ec43f8885115a22443e288111fc210ec5c78b8b1b2236546ad84e5158a0e740a181111e2e0cfc6a48303025603d429380910dfe3ef27f1cfc90ce93f8620d821b1fbe17ec44388690f4a0184226844119ae3dd46ad4fdf8dba01842268449088210cc6c884e503413f7644887969fb7140c7ecc85910753f5e09d80649fab2204457883a9eb708f4134406180c23d6c71f4fcb88663f2a7e9c7930f6f22bc3db4fd1818e06b27e7c26d0f2a228c3fb4fcb9f9614827e6c49109123e427e5c49109123ef23dcc8a30f71214645588509f9317b42184fc78bde17b433a4fc5830a3f0e3e288ad0fa93de63958f789e4b13947924fc190861f7640b87dc9f7f0ab40514fbd88623e462f485e70ce901860308f911f7a397c3758e5a9f7b01847c884471b121bac6c24fbb873a06227dcc303041d3e467c88fb79f2e39742288d829f2f111c2218d869f2310cc21f84e51f22360c2298f7b1cc13e462238d89088e139421980610dba1b946c6856b0343122c29040618342018471f4f8d82c23dca030c1a11f220182757ceaf110101867cb8f8d0342106c20c8e5f1b0617ec4408885115e22443c9885d00c23ebc72d8437023e142423e802107ce102c6518fb5804a3d7a7d7c43b1dc5018620d81a11cbe17ec44088af0fea21fc45687c51b06114472e84531cc210fc65180611f5e396c2f58fb51d72371a7dac10d03ce099c0378f169f670c0c1064fb189e203ca7d7c0610342360c7c68f971946009420d8e5f0bf621fc45687a908a239742298e61087e04c42b684e50a4e148c3498faf0e2617a47d44faf8d26360c2288e5d09ca15b42298e611812303421f841d0de61cac5628545028605940b0847300e20c6433a823d0bce)) (q (ReplayFast.packedGroup 6 0x1abc2e58c968d5f154446885068b97088c3d287871e5619fc71f87a708ae174c12886dd0dc617cc72783cb0c8e1dec31d86af0b3607bc2e5467f8f423c6c80043af84ba1e9479588c702e22fe45fe85f90bf619fc37186e11c9e0f2c3239019106e0f741ed88e511ea19641b7878d075d406626984d5113e3922141c0ed1c8e392c141811d20323c660a1879d1d4a400a457cea309b640ac06e42839c9639340768e4717f22ff41418e17043a22bc46dc11d00b122be121821d0baa1e943ce8f191e563cdc4498ea50bf6099c1348ac50c4601d403b86e30dc2074c1b782e30e4a00b42b9c7ff11810a0e7258e4d01da391c14188af0ae6047480c457384ba1754025817117f22ff43d2879d1e56088c2fc85fb0cfe1b8c3708e4f079615cc72484d510020f741ed86590f1a047446b88db02b20eba817c47d0a0540b675184db01c240ae0068800a053136c784c08901c122be72580f9115e4062476c59f07ed22be7258e4d0baa03b472387a51e5622bc2fd88d18dc615ec727428381da391c7258283202e39342ea87a50f423cac78d82230bf217ec3718e4f079606a40638c97004a01042e28042916b1c7431042839c9603e480c8e4d116a38fc72585d501da391c3d2879d1e5622bc2fc85fb0cfe1b8c3708e4f07963a9412e8e4700a2012c0b88bf917fa325c0128075048e3c2472484d510020f741ed86590f1a0ebc47a88d1050623b2813cea309b620041ee800d07b60384812c659101a0c1a784c455027e13c478448b59c9603b472388b5202d408e08e8052a033088c02c48b580620f642ea804b0f4a1e744498eb110021354724859f0c420fec38e84930a9103b66bb88b5028622bc076841908a239240b087a91b7d22d66bb88b501d9404626f87a8a007325c7ffc02500e53eb610e8054913b115c2014795804a01d2076c0ed1aed152e40f86ee81db22bc02a889d02861e5412e80510f3a3a94751807300ee00c411e82431c7e39347a780ed1b7e3eb42a5901881db014412e8f4f0bd6115c0764fad88ae2fec5ff83190db21b447e5489d8aee22722a5c3030a96137c039800301c52276457879504ba22740288c9700fe06ac1c88fea9ecb1eac7f9805481db03b47a9c43308613cb611d82089e331e7475287a51126012c2ea8243158a01d403b8539000e2002789c2431d513a5e0aa88911d23000c0394ac58baa090c312454b828603640aa8e951c9215b427284590a95232e01288c98f3a3a9403a489d81f222bc02c88c91aee232c07c88af00b21e7475181271b7e02244488e490ada012c6df808901f2392c02c879d1c2e3a8c4488e4909ca227471f88b302861ea42108591115522ce22a88b2913b3a941ec80311d521df4039823d048606c40a18e4d08b222747bb854b0dae1fe2465c0f9115e016412e8795119335dc07c879d1d46049c6df8f17028622d621f844d08a238fc724856d1167139478448af8446392a456c04f1e2522ae0258f2c910f110444348a38882400a450c4411ffd227e22c8f52913b11647d64891809e3c6243cc45510f1169635185a486170a6c185430585360c1224bc6a5092d222e3528e968d6f1a7c35b44998d4a1262392c6a10e491c8e350872287f70f641fd40e3809e038a06dc04f01b5038602780e081bf013c06f43f387b20fca1fbc3d907ed037602780dc80ef013403b4071809a01c203cc04d00f101ce026807287eb0f641fa484b86d63a42029c04b00a50166025805890431164562480d90422032422c8ab10891ffe45587fe902f22ac4254789902e1e2240ac81710291fa640b87e88f9f205c3e747bf902e1efa3d9c8170f6520c64578830905b22bc416477f915e1dfa3f0c8af0fc121be45a886e906722d4419487d916a22ca404c8b5101121a643488ca902721a4409487b912223223c0c8a30f0121de4518876904f228c4134801915a20023bec8ad0ef9218e456888a908f22b4431465991421962422c89d0cb120d644f86588bbb21f42ee483390f61772238c84708e120c64228470884720cc211482f9062108a416c82f0845200e41a8422900320b421142bd90060af23ffc80105791e0e3ff82bc80231e0c008477f8efe00423c4c78900211e163c280108f031e04008477d8efa0042754c44d009a3aa2518c6a914613b763558edc8e671aa4399473b8d521cea39ac6a90e691ce6354873881270a9c04945af8d5616ba2d9c6ab0b6516ae35585aa8b5b1aac2d645b18d5616c2252c6ad09491e5670b87951dc63452433c89110cd1ea60258f648f2b1e5471f8d7720221ea407c901ea02335dc3ca8e3f20221ea27efc45708611f162748fde8f531f143d490219b7e407e275901d8aee3e2e2198f8aa037161400f47c5824e36fc3d4c0890096325c02980250f3a22b43d487c500e63c640a18e4909ca15b4809c4551e111e5670b8ee31a2a1e546bb5005884a10ac291489390d2224a411c48b07d91e7e38f86248f2b1e7c3ca47a78b2217fa3cfc79f0af2122c21980f920251e7e0268c9700a61e7c45787930f4e205c41580311046104480250198ada392280ac6d104191e5672587951c2e3b8c80a8d14a02f088c02a5015886603e42bb848b2027148c2759011820636fa804c3b504aa0a4a802c3d907ea010c24980c70aee122c26547958f2a35948028ee319a540166bb8c4f110f) (q (ReplayFast.packedGroup 6 0x22e045814301da34547678c9700f6385c7ff87ad1e361ec479b87ab0fc21f1c012818f0d5e21cc725804d086e008410b81e7008a010420583e90b1a07340e3800b001e20b42e985d90baa026c06e8dbf04ce05848208e489d9f03b468a8ecf078d3c5675280729da707e44874ecf81161abc439814301da345446c87cb0f5e050c8014a378f961ebc03948d981f2048c8188dbe90e7136c26a8dbf02c23922357c6af1c8d20c63d580728eaf15dc29346af81da345464b80250876022c0a18ee30042385c03987ad1e36079c022840b1e2917ce37185fe88d701ec11481b5002e018a157c5f30a1106d61148ffa813303c46df408b9aee03b468a8021086e392c35780f9078e01ac03d82111c2e325c0f3808b001e107c2c88095838e1f8c44185f8811703b468a80f9078e01ec21b8e4b0eae008403582111d9e17ac81e81071b7e3ae47248e17192e079c2f58025009a186c04a87930f221e6c3f0882d1d4a175c2ec807500e608f4120823f02ae022c00580990389022e3f085eb17f62fe45fe8bff206e06c41078317036a0fa41f3858d08fa1a5c0e682ab055e201432c846b1062022c33a84931c7e160422b8400836b1f840da85a58b2207320dacbf917fa0aac15788050cb2022c20a8e3e812b385c64b81e7004a01345fd8bf917fa2ffc0208045013603240678095081640dc1f483e7090e06c40d981b50b1a1a5c0e682b90fbe3a9403a823d0482083c402831710e619d42c081f91da6169451b478d8b221732357c0ed1a2a1e341e3807b1c2e325c0f386af03f22362357c0ed1a2a3b3c3ab84371c961e341e3802100d6084403d85eb207a1abc6df8eb91c92385c64b81e7004a013481f800b208640e43c98041008a025c20583e907ce1a5c15c89bd83f226f2821c00b105a20dc3c987e90082025c0e2503f9c2e325c0f380250bd6186c81f85d9205641060268c97004a385c0f39037036a06cc0d88bf917fa08f4120820f062e41043c987910f6e1f8442c8ea5057a01cc15582af02ae1e0c437847f106214cc2815041836a06cc70b8c9703ce2fec5fc8bfd17fe010402280c9019e102c40283e907ce21cc24386970cea16040fc89c71da6169275cc4591d7140fe026802503ce40dc41b88010f7e1fa443f82bd037e17e281ec4d309aa10c422c8e488d5f03b468a878d078e01ec70b8c97086e392c3ab802100d6084476785eb0d5d40e63f08859207140de3be87910fbe01140e3840b0b1a0fa2357c1e7004a40f4357902b80ea1e263d88f3704cd1abe2ec808909b6079c012804d17f22ff411e8241047e1e2443086af206e06c4107830301c21f343e48f371e360104063902b035140de04481e70efa40dc3c880c9008140f626d804d105a20dc3d58789047a01d23c6c78d192d40ee34b85988f173a8403c42bd839a02a40f2c58d08fa0fb20dec1b303ca06f415e878b014540e60e3858d0be63e4c1f6503781121df400887df0f9640a4183880b0ffe0aac0f281c49e331b8c2fd478d81da34540918dbf0eae392c76780251e32385c3c6805f042e17ac0f38fb303f2239a810c49f08013ece04484db009a233c11e80750f561f1c3bf902903623eca467c209041606c418187810f9203823c6cf191c2e00943ab80ed1a2a048c6df84db009a392c7678897042217ac0f3878d047a40840fc88ce8f1b009403a87ab0f621eb442c8f371e361abc3c68264a06b0e447e850218112136c3c488610d5e40d43e390210efd40d63c987f50082031c0d6902b872209b23c4c0890f9e1e24810d0291f7306c47dc475781da34547238c971d9e35dc01287571c9204c4815807302aa4082815c0ed1a2a10ec0108e4b206a01ec70b82172056325c6bb80250f5a3c6c3d587e103ce0104022840b07d2163404d81cca06b03b47d78d14a05703b468a81311d9e1d5c7248d77192e0094815902102aa01cc819c7ab0f8e40c604480dca05703b468a813109a640723abc4590ead3b3e7678d768f171e2c068502790ae140a80cc47d07cd3b3e7268f191c2e3cf41218c9711ca1ec479b8ece9e931efc4444f3d9e32385c10b8e4a878f10dc1e34f1981da345447ac07b11d708a444b48e5804a3aea471c4531aed206e085805881db03b46bb4809875a202440d48c58c8215242cd828389260fea076c0ed1c8e392c141822311b6106c1118f3c850703b47238e4b04460a0c78c88da90e3136c06f42839c96088c0768e470506236a1d7c80d11890a0e0768e47023a392c1d78e17043a1e8c76487a51e5603b472388710aa20a0c46fc5fb11bb10842834871875e385c725821d0f423c6c028887088e3005c1044283875e385c725821d0f3a3a943d287e71e6e03b4723805102e22fe45fe86e30506174c2f988dd047a11c244fc4f1113d237603b807504ce09a4017802d06de0b8c468cead075911c611d820903623d22045c47f092a022c2384871992e01fc0128feb03e21e361c88fd100810a0e0768e470506392c3718e4f20321ba437083af1c2e08743ce8ea5118e186c028804b17f22ff441b83d907ba001c1ed807300ea21bc11e823f048222fc43885a5204e1c8c7a78dbf0f1a237c46e862b11c51e365fc8bfd01d6227c72481570f060b6c155823b056223aa1d7c28301da391c725811d075d172e34585810b310ebe72387a31d92012c11183af0842) (ReplayFast.packedGroup 6 0x32c85bc1ef008142d60128c96a167126c23d50b180621134857c14501fa42b60398ea700a542ae2ef8eb8a1531bdc84390930ce9429e0658900a14b009402150a38bd63ae2850c0530f42427e78d909d8196010a84cc5550a010546010809984621532036c06d02a2026421e909921370084035509980da08c404c5097887a01ec11b8068a12b136c08580e0a12706e42c5509182aa1ea2847c08701e142361268208a11711440aa8076a11315e429343f38896167c1f950878bc6178433a50858206014a841c699057142061158ffaa0ff02240818890a0fb19243818614a0f70fdc11e859b0c7541ce2f185e12085417e3e286750bc610c2825c4350861385e27a831701e92ff62288794813334545fe8e47013201fc64b8e1703e205440fc811d121d026668a8bfd1c8e026481bd03d0f55026664b8d151aee2ff481b904b1c7e01b404c864508ae177c21a802520be41a61158612a0bf10d42188bfb17fe16542cb905f00260f9c50290431c9213d4839505f97f62ffc43c84031c9211dc228867500e613d482f4099804a05440368e4d08a641a4039801d00360f5c0a18879080a392421581550131412e7238c97082207bc8258eb4a0f3239483bcf29008141d625f81aea0e736fc514c45114512ff681b8bfca0e307e449d4bfd80da10e40a88bfb17fe15dc80e848b0a5613a427383e50e122ff2837c5df1fbd41b61fb8f0d1d5141ae27484eb0ff13d8610a8f60a0d3114c3ca823d20cf17941158208a0cb03540d75037882a40da831c4350b2a165c1ef87c50a5218042185061842a015282fc1551b7d41762798674a06f40dc6bb505b8e121f142185059842a415e828889a81db112c2cf80eca0ab040c81850539fea014a81bd0371a2941467fa8054a06f40dc7238c971c7e00ac20581ef008a412e3c9903d9fe6408a81bce3f089a325c015840b02a207bc80e804509ca13ac3c88e491b7e3a94514c15500e528961188066940b0fa41f390510861211636085dd908a17724d3c1e91dae0162473c6fd0ce906fe381860e837b1eac7f9805882a335dc81e8e3f192e05440988e47024636fc26d806d087a06f407c8021205e385c0f385e50462412c0338ecf11ca063c0cb82b91c9a115c21881f9004a02240278bfb17fe239c4d38a05143e40dc0aa81bf013e39245148a2520a313bc2ca9042a07b325c01281510262391c0918dbf00da03e41ec844d0bca08c47d9502f80f610fe11b889682a301b42f28d15037a03e464b81510456385c02c879d1d46414471f8d77087e391c75288e51c9a10d481e87a11e36079c0128045081601fc3d18ec90f4a3cdc0fc8945086a181c321860904da0f9472789490e9e40ba828c1bd01f22042827c77b0ef24126365873a9d8f0e1c36b873a91db112c4764ec18b0216b20a8c1bd02a2325c70b81e700fe11ce0fc893082a301b42f28435192e34540de80f900b21e943f38d7702a23fec32281b11d82184a0a8cd15037a03e40a880590f3a3a8c03685e5087e11ca0a8cc971a2a06f407c8e3f02a2385c408c1e710220162474c3170419054671f806d0bca23a40d88ffb1c9a05446bb48e980da38fc21a88e9192d3b062c68ec691d310440f7802b07b2012c0de806d11d2071c0e2858d0c261914726844b0b3e0fdc412882b0efe1e6c04b804691d306f407c87e30f42016220bc5df0c8a184a0dec06d192e17940de81231b7e02240988e4709b6013c21e821101f22fec5ff8021112e3b3c03d819b1c2e35dc0f38025209238fc82588e51c9a115c21888e9082e11444678e4904b213b427787f91d8141360dc820c91d317941088fb300ea097c0fc88e891cb114c472504b804a02243d587ad0f8e3c6c0708891008a0c0c724840b041a006c43c504987b211347d944238f96108a823c4151d253f967f28052a08b137c41b87cf01b906f60de8d76a087121c2478674a083136c070503f89aa140a801c8c700a510fe07c806d024e36fc0448891087d2fe63ce8052818b128c06241bd9a2a084407c806d086a06f42ef82151c2e09447fd86450416005c30a86d11d9e2fe414681df192e3b943fc80eb0862115c0298e3f102320443d04bf98da20ed41e587f9024e1c520dece4d042201b40de8bf90bca11ce68a80f91c9a114c21a8bfb17fe325c0299003004a07bc3d0823d1e36082c10480450036005c0dc83d70816101c76783e708e619d418b813ea0730e0c3fc5003992e232c0294f3d81d613cc27a8ec19d820832767c4350b2e185c34983ec97fb165433a4bf99c7e054472648d98d261c520dec45300da03e40938dbf02a238fc0de843f9c92107627284551e6506f6044815511221f2c3d7900282a3114c2cf8031192e07bc20880ed808a0fdc045ceb10f2101be30b851d07d901b60768d15011610fc723806d00f6325c6bb8f3d086e114472484531c9a385c20d84191c9616440f385eb0bf23ae443f88891b7e3a8c3fd826700de21ca036c0ed1a2a0f1c6bb808b01da34540918dbf011203e420e841b0832105c725817117f22ff444b82110452385c2c885f910fe220c4448ea30f721fec46c815102a601bc036878104ce079c0de447588ea024a471c72b0a8910fe04588e31c9a03b468a843b087e17ac21884e51c9211446bb408b811635da439c089020e037218cc6d906311abe05d80bf003d)))) (q (q (ReplayFast.packedGroup 6 0x1aa30cc30f01e9184630884290c314646056817901a11b3636686cf0861463e1bc8722a31b10ec0988522a317164474f437b86f61fe28c4c6bf0e453bf63a682e70d6e3bf41d65187907a118a8c2c44708c6451403a51838bbe18528c0c6cb0e6d3e9626a8fa48c5301340aa84df0c5201ca8bdc07b00d1418e272845908612fd65fa9063190945de3e286f70a41418e64a840b00da418c8bb8211045244bc61c5177993211048bb8c390042153444b807b18ea313c89f8031107204ec7528eb1217623b464d90a3193d45de5fb88a2a0c701b464a84410816418c61c802104523b8c2a68c7501f204ac6318c4f028a022401880730f561eb43e3882717f603744768c9b09a6327c8b7c4591ef5418e64a806d20c60844897506380da2c5464a8b17081645bc64e88a3107620e47f98eb100a603e48318c9f11da00c4627516f914637be41d8ff3202d2fd6205806d22de38545fa8e4122ee344c114889700f637bc6ba9179888e009484fd09f227d45de81181ef22f21e8278ece9d00aa001478e4bf7a07a20ea5fac40b17ee2fd46894bf7804208a4771854d1bde03e40958dbd220a35d25fac40b00da2fd4108822b00aa390c3d28ff30b223cac41d8463083617e25facbf517ee102c03681ef22f645dc02287931fe6014c02a80f90446390c8318e4522ff111423150638bca418a8bec5911d3945ee0f7883d22f33c6c0229177804a35d28bac58d01360722889c3d9222545ce8a28ea8a2e3154c22f516fa27a01b2831c2510c8a105c7fd820b0c2a418c0db870308b23bd47798638a2db00ac8b288eca2d703e444351698b9a1e1c41451678aee049c2908e95085619028b2ceb1107222828b1c55f08bd44d62ba9134a2c3174c36e8614a2bf049c8aec4eb0a45456e2178522a2b315ac4715157a2aa3c7c89f5155822e014a8a9d13b08c145460989096a29f13ac07a514d81aa034c16c48e388b2238a8a5cf150f2145260a18820a28f14842f0c5e30bc23c1e2488f06a28b1ecc421514390723a947ff4831811220c28a0c14500e544fe2b084608fd31fa4444511391da1754889513da002228c89dc79b1085395672b8e591caa3944395845909ca151289cc72b0a9144de01590a0a26b1c0c2905133904e20f2898cf1f00a53a7e2fc8e9f00a944be451912d9e3e0152895c4db105941160449044a25300ac451909fa13e20f2893c26700ee449675287f2a24711440a78076a1f73a9488c4d1589e205b2314c7b3106d01b60368d150c5203e41e390fb0105448634c82b2a1f7345431480f921f5447e0e380050089289621e8a24a23b160433a510b89de442a88dc4ef09da38fa88cc031089a01ca889c827105d44462518402a1eb14f424984029f7b115c7de50db848601da75dc4531d75392621d812b00c9391e1218ea90f5a209c4764df18dc6158c2854dbf8b0e10226bbc49f0b5a10225ffcbff0149325e29385230d261b3433a4bff8006010a5fdc08921ad1b5e36b83870e691f6e11b806687573ab41d541878fb6061a314cd7721ea391c64b8629082a01b46f880cb004a443472490db1b7e13c468a8e93086e00841f384550862160c22a8d15086e10c45fd8bff221f17bc82150db80da37c468a8021086e022426d8145220a037420587c907ce1ee486d510d829e155c8614e4d89ea13cc71fc5950b2e19d2314cc971c7e01b46f886291c9a26ce0158411222118a668a90f5192e38fc8878d770c5210dc01083e708fa01b46f88e47005611348898dbf13663ae488b8e489367345421b802107ce3a4c5fd8bff0b0617a4821462980da37c4723802b089a444c6df80cb1a2a10dc205909d0f223a9475890bb1ffe0fd47248143092613c42a3854f086244347238d15086e177c314872b1c96393c38b86e3098626ca888d09d0f223ac4476510f992e38fc87a8e471aee44448875117a07e42ec88ac7b310c1443e68a843700420f9c23e802b00da37c4208909d0f261e4442c8eb1207e443a889c0892191444664b806d1be200ac205909d0f223a9475890bb221f392422c910d91da3932885c5ef0861442644987b0a20f009478b5105804a42743c987910f8e3a9478b5103889a44060a28ffea1ff04ac87c50f59a2a008421b90f521fb122c20a83e6a1eb43f468a90f51b7e04ac1e3806d010543f668a90f51b7e04ac87dc021086e43e6114806aa1eb38fc87a8c96a1ef08a40334831809e0f6401881450efe20c287ac06d1be2032c01590f51a2a008421b848b07ce102c0f78046a1eb01b46f887930f221f1c7528f171aed345668a8d76a1e715a429050f18b1a3a72877c2a9038943b62ea85f8a1d73fcc79850e989ca10e42b48523091a121486850e789b6435c2ab90e59d46409a871c6910b3143862728f32a1bf113c40047bf8f7e218286ec5690a4540fe2ab903ea1b701b46f8847d019642d2406c14909be22b232cc80d0cb143660f78048a1af052426f80dc9157175445550d58aea1482850c10f2141434e015909ca1a3421c21850cf900a215424b888b09ae140a866c4db028a0374865cfc3030d432626d8145146e0372863cf911d7143160a18072a18742ec860c187217f3e243d750bd80720b6285dc45121793c5e0a28f1700e542d604480a49a2b345485a90baa17b053c03950bb80da37c479887a11e3601b46f88c972173) (q (ReplayFast.packedGroup 6 0xc7454040b5816a29fc1948a6e816b0c8c1998a6c80bb122c02e85250262034a02ecad1097e017421387030dfe096401083ed0b3219940dc8581016a1444275842f08562b9c05cce950c8102d605c80b5003d144606a825684b31bfc3818ad109d213ac21784270856096428983ec84b31bfc38184e909d610bc21580170a221aac12c8ae704123a547ac425984a2096411d87f90419144e2cc81b90b02144628886370c763a5428945118c8e1d6c11d8641041a09643fc40d395a2034c02e84e909d61494906920f03321dec79c86431e9d12fe33082a323960944152842f041a034c213842b097e105424590fd15a2004c010823b080a1c0c28844bf8cc20a8c8e58251054a10bc10682cb059a034c27384e5094a476401084bf0476122c34e83e10991131e2238074897f198415f82a302661afa259c05708c5034e35386b900ba0bfc275842f0856034c26384bf09661f145688257141a3a5431e876515a2283421784270a4a459c2c083e484af095c12c82d895a304cc4abc7070a4912ce35c86a700ba131c25984bf12ad269e0f48a5c92af47dc21782a3041a08448e58251047a19c421384eb09ca10ac1f283e70b32004c01087030806149407c91f900b21e747528ea315a2269c5be469d8e0647b2289c20d04a208ea02ecf2d09d613a402e813302621454905869d04ba255c02e80f90a261a748fe821d00b21e9479b8f2d0a2a08f413483910d723ce28fec05d026647f411e869d04ba482c28980f900a61e9479b88bf240947f634e825d24163cb427584e900ba04cc098851512ad144e34e825d24163cb427584e900ba04cc098851501f2139428991fd047a255e7a786b9241d144e34e825d24163cb4213842f09d613a402e813302621454289823b042e255c7a78209241e005c34583ec92af095c12c87f9041a005c1f6868b1e7214440cd83c912ae256c0fb85bd1261478641c84648d3b3cb435c869c9d2f3a8c75284511d2d47463e5883e92e33fcc41d84628d3b25c49058f2d09d613a402e813302621454289869d241a483c7a78f3907920ac24b8d20b1e5a13ac274805d026604c428a80f909ca1a2c906920f1e9e08f48e8897100da35a47158db71c5a0894901497189ca13ac274805d026604c428a8f2d0d164834905920f1e9e08f48e88f3903361a642c6851301f2134c4b88631240d25c60298ff310761e7475187a51e5647846b28d451ada35bc112808920aa038422185ff0652119429a8970a3c3111c8f08462a41f3a541bd8774a41b0f2c323877aa4173cb402e85150a26190c8f686990d161dec0cd920792da242c04f8988a3c3102c26851d78c86460a796c42f00ba144c79691cb04a248048fb91e1041a084428a8513026203e48f69201047a139c274920723ae2cf471f51d789d6139c27491d7168238fa8ebc4e509ce13a48eb8b631c7d481e8f692072416139c27484eb09ca134c71f8be921222e8a905c4e709d22df471f520780b21e9479b9206a4130ab40f481cca40f08f4902c1e904cd480e0de908aa4031ab435384cca3ff00940188c3aa3fb337469d91d719dd478679691cb04a201740988133085e47dc8f051fb817a007a8fccb4116c6475c59e51f7854a06e43e251cba3962b9a796c42f09d613a402e8133026214541518e950ff20dec3bb82d304b2190c32387c503723cb28fac7cb0f4601628e5c42f08561aac3548640a3131a6c15b48bf842a087c70d46bf87861c1c15b836286331bfc34b852480e3009403841a787120e147bb416f8d7e4624377887d117d02fe24687c480bb139427581a7085e122c29287030e0e1bfc18c91cb23ea05bc16682d7017e02ec3e28ae70372094400f820d099a1d9c02e81aea3eb0b4c1c48ae684c309840e88ee8a3e7111c03b51f19076228a8f7c031089a01e22e1c44708c517062e085c2a3db10bc21386430c1d47466728cd1011247428f5c44108c547a635586a90c6d479e0188025190d47960128044a3c710bc213806b002e08328f0c23b0419477e0848058a3bb00dc20251db882600948c251d19a1a474468251d9859a00ec7a241a7834e47528ebc089239947562458524a3a702248e8c1052399473e13491251d5147368458c0f9d422242573cf77141a0a943e245118c6a18b43b941a7835213ac27483c306f60f2c0d3842f08561c0c28886ff0ece1d743b58637239a1332568cea9181e41fc5d445c18b8229942e28ae68b83171c2e08a5c8b87291c56885c315a9473635584e709ca10bc1fe82cd018602f43e281b9041a007c02ec05d04750ff625283fd09a1472e35684eb09ca03040b7831905920e2450687c4a39317542228800a38f009478a879c9eaf1cac7ab51c58286151a8e1c1430359470608e90231d96140a8dfc4d5088620b28dec49f11c546ee25484028a5700c41fb45258a4a109c295510581f644128dcc0fd043a01628dbc313062e1cd28dac71f0a7d46ce09a823300d10bee17d81fa9e7f3cfc02c51b180620fd28d7c4f102c2151a8d6c08909b640a405483290a1146ae375850890e7136c43951a98462469e2f2820ca34b205443051a38af60f0c0d751a18f9e21828cfcf1f08c946762148427061e466e07a9199803a08328cbc02b07e946560858052a20f032c07d8089014a1ed47528ea3220d464e009801909d604ac21880f5040a) (ReplayFast.packedGroup 6 0x4c3e27290f2a61b13ac0968528861b089c186824f040d4c2e2f2830d04154c2611c8066a60f155c982c4d52381391e0188e468507166c1418546a607090c76d5301a4ea3c7c94851d1a5be47445fd4ec389e211547614d8188aa10c2650cd8119414bfe40c83aca5fb3fd40245171888645c297dc02521754be626a8506a5ef1e3c45886ee97f703ec5fd50b581f642d297ac413130d4bce0f39246a5e3216445e8503084217e2977d07b0f214bb600281c6a5d71f8c3fb52e98b1a43b2887c4311f92443a973c89b1fea3eb2972c3d909aa112440051138822444a971c58d07c94b86275812720394b7e2ad8468a5bb08c444b52db89aa142296cc47d238147e628184431d9247e296bc41308c143d62f282089c9f114487a4d819c9e360496ac1ef249d43f621990fca287111c8a1913e88cf10ec23352d38042122c26644cb893e132a968c447227d437e2288072a187135486f4723881a23b2363c41111d918fe0a790c2875f0dd43638307075e1c8a31cc63f085a18e2967c11d02363262966c4350b314b2e39c8ef307020d92964c6c30ddd207e173867906461b0c1d6881f0dd90ace34a82b2a58f040c6e852c582664ae2691c67d1a454b0e1c58738a38f111c453d1c700a521f635b86ef10fa229a92cc45324b14b068a2908aa57f3a6c0e54efd8cf23bf295ec6f50ee94aee2b681a8a5731c1c29352b78d8e1c92829c02520a6011295ac41123614ac695880dc87a300b401787fe815f0dfc1e84029815e00a2959c2f30d1e0aca83dc44d20f500a605680292563106403952af8c921c1430a52ad9e360102955ce970f6a028a954c70f0c294a9e0038074a54b09b476a8058a547076c12d468b8d160bf2950c7b310d547be0aa88911d4247ba94fc35307a54a7642c8506a53744b42325299914646c441c529780ee449413451f19fe647c294ac83b1fe64182949c39f0dce1d52948c11700b145ce8b988a2a51f099c1718268a51b08b4289528b84260fe2944c12b00d518662758618a50f1c3433a4f5d89d604b47ae528583ce0854136408d9d2a1522014c08d015a0372013c02700514a0e25185a905b14a0610992268f13239412187888ff311443fc527f83ce493a93ec44724ed49ee1168068a4f33e4483152778826118a93ac56108c949ce065839d031549c6207909c9d57044c755526f85e20ac2936c0cb009149ae2ad925b08c9408622a9020a4b3496403a5205893e48128dbd1b701ed49a61898206a4cf00c44764fd99fb2141a932c02d029601ca8a5d14b0085498e06381a8a4c3009484e525f88d2497641e8f1b1d89496e875883aa4b31ec44498624a4af006c1eb8404a4ab112c90e45ab8b0216aa023c0471fa6028a045c08b008d494e1039251803a03d2927c41324954936156896ea497111c012924988c644ec0225247881e228489d8eb4a48b136c0a280dea48705140449224a48303dc00e820681db00ac20880ec80c704bc1198062a47f023c0ae80f0a47b0bbc1584f7988b23de291dcecb00b148e68cf9022a46f154c91ac44308c948ce37585d51e7d48c60a78258a45f1114232522d861e082a8d8c44d236148ae4608724a0f700c47528eb120f601d2914c43d047201a2913c39d04d9489626d810101b9488e08c855709aa3fe2910c11500b1487e7ea85f8a1eb13544238ea50aae42ec0a7802321e946c67588ea5006246c403984932389487601583f6a4371b742fb52198b2a165c3e28520a42f106c11185f8a42b045c7f2521384f245340d652119dba0f92906c1172007141c8018860a2bb024423d5135882a21e2788cf1100a542f62728f59887244d2725c0b31115348e17086b694db007404781a702d9146601b90bc899b10dc1f34467825645721fac5190eca1c2434986910e1a1a2412e8f59241a392c21991fd0d3a10cc20a8bf507ea046c02987a50f421f9c78d81ef055a29b21facd23088200ac80087911e363ac441e83f508ce124c2b28559099a33fc69d8197241f139480e4e4ba41a10cc8fe869d1c9634b420a821f0236397c33f8058a41b32cc64e843323fa1a7420a8c431952046c4b8c053088225c28c3c025088e010c78d91869eb31a4c3488f58a4170ab410989d0a40f046c0878df4a40b139422a85449f470a147d1520382123a5a8fec02107d9454e01284470ffb454c021402980521ff28fcc83f08c11466349869523f21d9438486910e1a15dc28c4f219e42014a4d1c5eb1fbd146628d851907ca0fb420580210aa247f44d1810f022234624d1c9a30aa2481490149a39c9632cc06589a2a40b20ec4218ff30fba014c68c8c430742032c0c552038aa211a28fecdf51bfe33fc08d80531fe620ec23451f98a321a4c34884c307c947d678d883d08d1472e20a83e4a2cf0ab44894f5988161a7272cc43307d91d9638687090dfe39643498691199207bc3b24f3985020f4a796c14501b52b9e18f8966950711348d84a8181123efa4d1c2ad134529fe22384608ecb10cc1f6876507ca00843d287a108160ab46a087e71e3629b6022821f117f00140e247f982aa3ffa3b2c43307da00846a086bf82361ae610f80588d3b10cc1f2467b8cf61ada2a0c541071a1ce2289c43b026a01aa288c69f05d602b43ff44bf910e327212cc02522960112070c08923ea0382069c8bf1a1d02d605a8a8314f6))) (q (ReplayFast.packedGroup 6 0xa4c1c0863c84a7094c12a5467821e0162768c5eb1da1519611e807684ab095416c4619825a1862928c30f245a081c2179250a8c70c0ca30c2511eed517e2b788e2a8bb1cac43a542780aa3fcc41d879d1d4a111ca138fff02f229fa43ac25110e9516e758879ca8b30f041465457888e20ec41c883d1fe63a9478d80531ffe05cc85254558dca0e841a1545389e215bc80940b7816e035aa28c71d1e821d1c3a4898ea89f0a8c152820ea89b04840848dd0a89721048bf54498ab2117aa23c1612025230e1b288c306bd51162288800a8871b8c9d45441855a0732a1fc1c7036250f61138ffaa87745340d744238096137c211907ea8731bec38687c50cea121424e900508f6006420154378baa17daa1ac11b00d9452e012914a8a031354280543381c2354aa18c57727d950be2108500a85b135464d542b8baa1b9408d8f3ea853046c02c542780aa3fd485254258d4e1aa43bc5423888e4da2941c161024a0c3c7d8477788ae1dec3bb86bb0e5a146420192830809508628c8878a83f08f48e6541d8666253a1d8c8190761506e0908c4ea833417407b5233824248caa0bc1432025505608590529e2b050c78a541382063522a08c1b1041d503e0a181a8a81b045c42ec6e310b91a8635086a30c41502e275812d0a4d01861078a0d00c1502607e9130a80f11149b454058046101297ec1e725fa418297cc55725f14e263839388a807138c8185401821203f46fa53ff8af61dda9c7c127271d4ff61e1812503514fee08e86e31e7d4fe6224935ca7ef07c407653f5a1da22244638faca7df03f478893eea2730e9c0c545db8ade44e226ec5db09ba20029f9c1db0b614fc627580f6a7df03f486b4ed79dae3eb29f1c44527c54fb60998524a7d745340d4525ba4b645fa9f4c56508d14f9e15182a51eed4f96092842f01e54f8e2ea8622a7c33d1c2ff53df9d9220fc8b84fa18af63e829eecfd508bd4f6e7ce8c84a7b338842cf8e36a7af1ab43548548a7ab086c9e453d38b3e17329e8c55f08d14f3e375810d0a0d4f3610885faa7973f542ff53c98dd617fa9e3cf9d1b6d2a0607f80cb15014f162ea90c2a7870e7c70153c18f261f1c5fd53bf9f3a37527e2c1491f8a2fea9dec5d5089620029ddc5d5089620b29dcc3810e7149e641e8f2e8dff1bfc93c53b78a4212a43b952278436489a9dac49b11c54ece3738acaa7631bfc29053a1809e4e829d7c55318f94eb610d93ab8dd64ea62ea85faa1e7139436e90f2a74f086c37588df8232237a9d2c55b1a754e8e3c788a4a743136c8e45045809e41129cfc5611c654e6e395939a9edf3dbc133539d8aa6140a9cdc56f0ef10fe610d83f89fdb086c7f6503181f640c29cbc4db272d205640a8888a73346742ff53978202140a944c43b2511255e096857512ad4e562b4843b09ca04d42915393887604ac2758528a723052426f853ca3c7013c26f842317f546769c8826c9f3b08b41878129233a478c7ce806aa72322f43fa538f89d603ca9aec04f26b94e361878364a717325c2185389825a14921bfc37f07994e1e1d3826ca43f487c91a533388764cca9c2c0bf0a461c343e240bf8a4e02fc29253838ac64e061d081889b5f040c087811d1b5d4dfe26d810b0a0d4df66568559194d0d9e1df8366a6f7109c2178614a6f34de408481211bbd4de66e2810b1ca54dde08e811b1be54dd626d84d518d54dce22284431d114dc6222844119554dbe2a9855f19894db62208443194d4dae11a870f0c214da68968462a6cf320c2af8c7aa0d317948344e118aa6157c70853658d5610229b1c2352551417e21c905ea6c310e4307842f0a414ce62129338a6bf319c5fd8cb0a6bb137c400535b89b613546e953598292037a9abc2a7054603d2745c55b0aca3a2a82ec4f520b940e61069039041148d62ad9234a6ab3fcc9a653278bca4c9a9a9c01d01dd4d46213842f0c2d4d3e2058878a69b20ec91b534b90763fcc35f5349a33e014a9a3c425085a185a9a2c4850a514d0e35680c105b14d063829180a67f0a3c14882f585ea07ea99ec4390e1e04cc792533b8206036a3cfc44f0f3d4c2e97288389e3f455478f92749173106c45c5233844a48ca130c2e304c118a62288628906311344184f1781f63c5a864c10121913cf62178f3ca19b0404866502d809e40b2457c04f115d4b2e1a892ca903f1d3440f523188a248c2536ca6d02d1464e21d9192a123137c84840e1820603828b6c41322d9462e111918aa1cf04048734d7788aa35da7a1c04b1e8549160809244a3bf08948ef51d98596476202ec57900b94c26117930aa56f10f4984406380f6018a295c44d0a550dd61ba92b695a315e456851b3887646ca859c4ed2165227e0b0889ea053041c81444cd804213328fec43723f9424e2f69092a3130bc48c45339885a185299bc99d13061d344cf52a988724aa299ac77d0f220112999c4eb1fbd4cc627581270a4d4cbe1be825aa65b1c3c986532b8bca1852994c4d50a79187630e853ea64f0c3c8cc80ee917313542a9861d246e22e429f53258aaa46d2991c2111ff54c86128922c85370a7c14d90409e033c0431b4011802202a298fc23d24594c76272856d0a454c6e2af8464a6334a5423147d98f721f62008c7bb00214c5e2b085028a9b00842a653158196028a989c4e91c7d4c46220840f2439) (q (ReplayFast.packedGroup 6 0x147e58692d516f1138e21c906e87ab104c79043638256539a1abc441081e00ac84f417996fa2ef458881790aa2032c184c41322a50c160a18f8e852f27ac19489e483870e843738aa0830704b4a734179977a0b2415f82cd0542020c8538b4903060f340e1856117ca043c79887a10f720a5c489812d17460224051817929dd0a5e5de90a716920b2415f8183079a020c0e183d50ac22f94383855b17d21394798879d1d46043c39e831b15ee19c4165829705460c1448a8979025a1a0c5d1933b1e12050c27084e31042404c97b8bf117ae16cc2d18976860b2ef404190a70306070c2b08be505920afc1ea83cd0e0e1cf418d8305114a22c4691830913361dbc4cb4305977a429c5a482c9057e060c1e6808303860f542b08be50e0e156c39e831b0d7a0dd418288b70612267c3b1899686131a0c9644305821e1cf44548d23060a0d4c492876112410c16182895f0ec2256a182c2a50546088c10685e517d9070e16482bf07aa1cf41e6831b07222d245de82a3054225d44b581c313221b0c341835701f20d4c18285f10dda22dc45888a9100e1af41b18f3102721e8c06c8f8906120dcc0c4436386ae0a844b582a312ea1cf40968ba301124fbc1ba89930ec2348c4c74357923a045c07e8be529ce2e8a182c2a50546263410685eb0c99070e383835717ca045c48e4183977a429c5a4808305460a8428f8bd10ebe060c5f28561022e25d44b5891d06d6152c4c8835d03861ea44258819100e0d8c18247a98cda198415282a30e7a1c44300820c83872ef40c18be50ac2020c8538b49022e247428f8bd10ebe152c4c8835d12aa0a844b581c31315152e150896b054625d41b58b49177a2f9408b891d0cc20afc2a587a91095152e3618819100e0c241b1c0d90271060e5de8083214e2d2428f875f17a20a8c15084f9030625d44b583630d861a0c40b854b1095205e33082bf0f531cf43a68f0b131d0d8e4c887070e1e194c4c6418389f22f4415182a10aca05ec0c1818117e61c1c1b18361025a08445d180590f5202243ce87a109c23a8c3dc933b014a028c4258687103a205c241475f97a20a8c150897312ce25ec2b285610ab62fcc5f2870713021b0c34186ef116e22c445486bd1a460dd44bf89830ebe25f228fcbbd214e2d2404182a305420454a7694f112e6259c4bd8325065215942b0855b00b226045f98be517d21e94381851f0a2a3cac5f693a922de2fc2a78d0a716922ef408a808329e205ec5be91c7162153c615182a112ea0c744b550a7a14e2f4416482bf079a020c5de82a3054253c45f2856112ea25ac18e897aa9e3020c16482bf214e0f345e88bbd022253b409582cd05420ab44b5896702f653be0b38928a9db0a8c150891512260c7448b50a781062ef415f82cd29da04d4a738ba31622035c07d90a6a9db2f940418bbd054a0a9c1e38021003e04a40118ba301122df422390c8a9d708e479a54e981124322a73c4eb26ad539609a8f8aa9c7017c0a0542da85a3262a70c001000e47220c3c1870091537e2c6847d07d552ce08c94b2a43710cc245930f24361a722c3c5870b59537673c85571cfd536e7f9883b24ed536611392528123127404853a1a74220e2a6bc223280d527ea4f8828a9ab10ac29454d3a37e20ec8b8544ba1da3caca25549188fa1332048c0912921534682183e6a99f414402154c58c925312a66c0912165532e36e850aa99315d4381843926c21784307540b8872502a90dc58d2435531e24585750c921c0c7ac93612627139c98954c58e061842a61c79d1d621b1e01586c688e30f941f5842908e121960a48bfb09be219240ac111055a08843728814a983179482554bf855a3262a5ec30301ed44de20791368fb710f43ed54bb89b6040442e51138056112c88954b983de03b2a49c6e5292552de3719436a4ab089c91651698b3e10440f7859122d24952045c411005607bc04588ec902b515440a85fea96b088c33fc67f00a952ce375850aa4a713ac09692528ae71a5415c4399873215ca9c8d39117f55026a049234a96319248345391a72221ae3e7886aa95f159423254ad915e215a83ec42d084a41f28f5d1eb226623b29e9c40d27a552762c8949c9f7f04447df54ab855a072a95fc11b055a4afc02c54a99faa43b2a53c5cd294b21dc41e48658f8e219429f47e5884214fa3ddc7bb0fc9528e2b0855319f952860818dc0a9130474a444f038cbe3c0a3e1c7c306c1527e4498620a677022499d540b8e1e502aa4ec22311554a1e00581ca8df71bec9434e8b8ac23a2aa4dc5631ce536ae08781031b5552661138208a92f18042904d579aae357408a8d7895a72b5456985bd148d525608d810318c55006a008dc3022a36c2a49c3a1067d03d668a80f4a923121423d5269849e49a2748c1451d224892a47c5eb20c50d161a280f6a91b087c036548b812203d201ec1c5000600f40515253861e494aa44c11b1ca1521e0858e96a90b405481c5483851a06941475481a6de32e42ac8cbea8ff08ac30a4d57822e04846ab547d8dce3e92265c571099551ee2178528a8f311146d1547788a2452a12ad1e904a951d62c69068a8e705149125471849e4c220bfc565197d05d60ba817f229551967529464a8df1c3c21c8616a8db077c14651b588a6137c0aa91b4a8d71cac6505469829e446212ac2d904a6) (ReplayFast.packedGroup 6 0x267c02a87a11e36205c4d2c0251343104c762499f842a087c5e885a31801264611e898f8bca513a4c5c23d27cd205e0108b35162a0ab42d1881692c71714a11481785960afc15081f5162201fc0f489348edf17940c0944e8ec70ab450f451f82063c4482a44698aa64c12101c5d52315060611e8f5081d3080c07482a50546060411e8469167a090c7bb8b6888d3147c074881716f22e5410e846910763fcc02c91b901f21d8c5bb44698ede205c5bc9235172611a45c288a1160111a64c584691e5e258c2728b909317104c58049638aa215948de8b9e8edf03a428f8817172a08745bc8181047a2e6ca278445085210bc4b187a51fe63cac41d93a924ea119436e876f1721258e074851f102e2e5410e946716f1205e0c0823d0a3e03a415282a30486060c10e8f77289e2f342e98429085e015422387a51fe63cac41d85fb24ea119436e8c290edf15440d04183854a0a8c7bb8c2c8303147c10180e904ba1fcc108818316ce2f240c08b94830703a47a881828303111c0c0805500ee1e947f98f37107609a40bd846483031eac3d88ea51fe63cdc41c805904d20604232418381d209743f9821104060b241668b45167a111c3b7929700ee0e747528b4f107249d42328b5d0306205a3b7cb3d028a1dba0c1c18302cd147e4b3851e8fef3f040c4451f840603a415282a30bca083c11e851f1ea22d3a28fc0e90fee0e7412e82c9057e0f3410189630102147a4b1c0e90fee0e744b1825d05920afc1e68609040603a412e808512f9260e10889628fef1fdc4b3c22f12c70a9415191a68fef2efc074820304ba020412e82cb057e0a8458681f503ce0ab449a420381d209743fb8202925b04a43b147f7845a1fce16582c9054a0a8c103820d0bd6096a28fc2a30542259c4b983291301080e074851f04ba0b2415f83cd0fe61fdc074839d0bd6097416582bf12ea084410181f5125a258c0f38b3892c703a41ce8211057e0b2c12e81f5125a020c4b1824303ce2c023fbc7f30bd603a428f830504ba30144ba82110fed25d604188968fef03a43fb824317011fce4bc80e90a3e097416482bf079a0c1415282a3041a083c108823d0fe61fde074802304ba0b2c15f8b1503ea079c4ba82670fee3c6c0208b8102ee111c89347f3854a0a8c1068211060a097416582bf073a07d449682a50546083c11e802303ce2cd41fc87f31d4a131c580497ba24a0fe24bcc2a5054646a24bac2c9057e0f340418938925b0a8c1508a21137e017c49c490786660c8c54c48079d4a20e4451417988421422074c1790a3e201c074430580423d12074c0e9172a2c042098305167a0a941538021003e008c0da8b9b24ba45fa182c907088a0c12483cb011193088c3af47a98ac248ba3afc41326d10c1640c8b9a81d3111c3d480e9028a03f41828211054a0a8c029879d28ca081a182c7a901d203f402c80e9028a1ea407e879d088e3a94039802322323a5c8e382c9059a03640b3805100fa2c6c598934f082a24b2074c7a901d200c4182875f081e509a3afcb07088e1d8c07c80590f3a3fcc752883b00e642ec0a1890724ea1d7a182c0e900621ea422382a5054608441118bb90ec603e4103823d1192014a074c7a901d22ee45838223130503a63d484470ce20b2c16482cd0ec603e4798879d1fe63a9441d897b12f2260c58d83050046262c0b680e912ea2cac24f88791aee15a4471840b27d22cea4c5c90724ea2caa182c2a3054e0c124c1c413284d25ee59a8025238e42ec0a188a492f30844223822512f604b44bc8f1f165525e622382a5054625e24bdc2a505462c544bcc79512ef08f4103490785460a9c9f848a585460a9c5dc8f8f18551ea64528977088e0a9415387a9120e008c010801e920f3a9415282a3054e01cc03a8143047a3e6c07b47a98f522294483897912ee3a9422382a505462c1c0128075047a04ec119820692f31d8c5da8bb90cda198415182a1078e153411982810e322e94375811913ce278418e89ea92ef241c3c8883912ea2cac01284132139241e45287a905920b341b18167120e1e445838025213a256e20592d2920f0d8c2238ea5120e053c5db84e5160e15a48098ba91213103c89449079ffe2c1a452c7a9088e2d043b7876301f2256c0968b4f120e3a9445249078faa0afc16682a3054201f457d80d7019624240c2831d120d256e2238b5d12b6111c452cfff15f51ea622388a512ee2d743d48903888e240a4bbc145088e02244bb92250f9620fc93a4977922a2caa4bac44724e9256e7528903907249d2452c2c9059a03640b388a512062cd448ad105220e102ca484903922a05144ad82bf059a0a8406b890301962c54114897492b703ec0a282bf059a035c150895b00be25d415282a3162a081c065827b134925d615682211415256e15089b91342032c1568b14922b0a9415182a1236604d4119835f04ee081a452c2c9059a03640b38b67088e20645b488a522022bea452cea5102e212e41c922e90330a941519460902f3a9441c87ab117a15942ad8b6f16c620845b485d522fe102c90d48078b4605e23d4cea51d463a423b7c14305460a9c59e8b41029e03dc2788b628ec70b2416682a3054e03bc68a93568ec343ec3ce4305a17601cc1828b308ebf0a8c1538bb51f1e3092376c6eb2499168e15282a30456469a2a5c23d1eed))))) (q (q (q (ReplayFast.packedGroup 6 0x418474e87a1000a4ab225fc47d204d0a9e64e8d7d0826009422382a71bea12fc600909f1ca130065ca8c9b01963bea153ce571a3244e46e18123078e01ec70d8c9d1afa300420982a6980332746008c9b1c86300c72851399afa32746008c9b1c863944892c7f902aa1eac80fc7c710e5395e64e8e431ca2300464d8e571b8639548ca4e57993a390c7288c011936407c0298e559fe620ec601c41322e1300672a84bf08aa300c6008e571a3210dc20a913520423a4c1f380390b02123c243904309de10c47de85869caf390c7288e55097e300c60090230f3a3a9420a8571226a40840118d7d088e01cc0a19013084e13bc1f38bc907d1395625f80132269390e25f8e43172a326a721ce431caa35f2721ce431a321e7421985770916457c8924e559c8634642198ea30aee122c8af907f1b85390e25f87fd804243f225fc7fd1bea390c64e84bf1a324bcc47a8e1a8ffb390c64e802b081e110484f84bf1a3210dc7218c03180239443fe848b0aa2156c2b28c9b19424c3c4d98e571caa44a624d86fe897f44a425f8e42a25344a46fa901f0206370a80fc0f9203e5222894c171240d44968428dc2a23b13948c6506d80621cac22c863d0c6e08f42cd906c8ffb01b401587fca19711440268ea51002001c85d506597f6156c07d80cb21950f261e49064a1f70f649de4f5788b23d5a87bc3cb27fd43ae94a88a2a1bf07a44518591294a4f4a5dbc83b176e20e286ed27525e220ea86dc2310c2d1f461bb82e903a203243e842a7854e20f23fec0cb0ff9429e2098a20a13701546bdcff3107649f264dcd7b19364b5403647fd8882103c3fe50898cde166282ac6371e023fba81bc3a7194140661218f50a00f121c1f34fcd88a6436a22ec45d0f5d3f0630290e29f37089c9904ecd823a3b3446d4f8f82421ae27c1c59f0baa112c31146318c620e2c39a4383870608327a2caf11e8a230e3a388c29e8b1cfc56548c38e9a2bd21d9c2c107660e0c4614f2f8fce071a788c11322193bee0a7914a9b0305544398ea12231348e01c85869a2b053c59a8ce7a1d61eaa617c22d0a9930b60878efb1e6130ae0958237213530a63819088984f4484307483f8aa613542818ec9107e48da612c58d23f930168fe854d0c1a14a25f9c0cb0c7d2fc671f8e9297db122ca6485970b2a1f147ac4be989ca122c86e4be58b4e40ea5ebc58108092f3622c86410c761cac3294bc98b02410a502c01314092efe0a08fb0977b13c46c04bb98472144a5dbc7c71d4a3a422f6c5e50bda16625dac13524f52ea6097927a974705848034b9f8ad61394471872b09361bfc9db4b95a26a004c87e4b9388b251725c8c067002e40e25c2c4ed09de10bc22c872b0c86475c30986370dfa44725c0cfcd169d2de611c8b778e0a475a4c0c71707a626025b7c21d25221e943d18f2b1d923c64210940c8b5f273402f89488b1307642c485ae96d3051488c4b6791ba17f25b1c21301692d7668b810719cd264e39f8980897751444c94475897646ea072c0bb01ca11d25a7c43320c52d1621c870323ad11e6084821900b102f62b19138812711e405e8092968308a48bd4b3b8aea4ae259ac02521bd2cc68b29310961b060c510c2232316106c9b449bf8246425a4c8c70f27d922fe0f789be914b04bc9144817a2fe451447247f3855a28e23b7c5df0872418a234c2a3054208cc51042a79e363ed20c1c8bf166a22fc4528c270ede11a45f68183088e205c16582cd004a01d43d58ff310b21edc3e3902316ce0c1421b803b082a0f9c23e82a701f2047c035822d18010a9e07482a3054e1fcc4c88bb901de4d5c0b084d3273a30aa4c8c0e90112136c4399029014a02a428485030286031c19485510abe30040d483c3185d1fce091812f177246b4600462f84221fca0c1c23d0486060a234c817132243f431788bf08d22ee44c8876f102e03a461384db020e2cc45b390230f3a3a8c74b90551856050c586847d082a15c41f3842720252c3645f8c27102e11a45dc862f16622d9c81187a10f72041c0448f8316192cc621b90f6961b1dbc45f862f166a00942348bb9184e136c22380e9204647043ce85510abe3a9461780730796470a317c8bf114a18bc61348a59322205c87e462f932222fc2348bb90ede03a403d8b6702162cd4029879d1d2e30ac22380251d4a01cc0a18075047a0a941518571093e18bc1074469932222fc3b78447102e03a415282a3054e007c011846901de539c5868143184e01ec039903716cd11a645f8817054a0a9c00f802301b21dbc22380e9054603e4091812716ce309c029879d1d4a01cc0a180f7114a1054213901908d12c3645f8817054a0a9c00f80230ede111c15183c701de539c5b38143184e2bde81b80729323205c8ec48bf8ede22fc0128447132126963d68f1b134922fe2d18979131e2c440c08afa8edf22fc5ca8b7d12f21dbc59e49bf83d22c4245fc5a31729205e40b88bf12ce2e5245fc81701d20a8c1508447117e259c59a89bf0f2a1eac7f9906100aa014c5f6821101f228861df835e937f0a94151823d0306081c121822717d922fe40b802112ce2d9a40bc817004222fc59e8025088e2d9c4c8c991133f01d47528791134122fe40b899f00aa1e943d087e71e3626fc5c082ad117d2796278816101ed00f6002803c917f07bc45f89a0937f) (q (ReplayFast.packedGroup 6 0x306c38c8c110dda01b245fcb3d01d107d6338866103ea16642f8894283eb07d42c8894283eb0b2c15f81f5117e00ec52e462f844202d201dc98f0c5e00ea4c7c5a30076084415282a3173600ec60d8bdf0446263a5efc22316a92df603d88968593104ca03403b96fa00ec1648bdf16aa168c1018c1a9197232c02a4bdf859208a416482a505462e6e44b827b040d2df601d81830baa462c07482c9167b23d44c7cafb25aa2cf2350c23d041d00ee01d8b3900762e6c01d92d51841152e2ab932886e3090c229902a860b11142ea887f10c61a8444487fb1d4a090c5628ebb00ee09a4947837129c214e41e886c524550b361cf8268859300ec326803b05960b2412d898e8077152c4bc854b0ce219842cc8e93060a0b2c166841500752c460f4902a8a970a941518b1116aa2bec59e854b23b52c465888b4993163d42588c81917be2df45a4909b1621250e0c18bde9283251c4a185b51281327609783c6990b165c8684c2d9916047461b4a5f9bd6297c6f44c038bda082a5d0c103021e2e824e3c9c725512d766d78b5d19da03ec67d4bd39e262f4675287b496bb044c671442388a2108a569c1ef186d273e08381031a7126de21a83ec9243273c29a89b68c07248c492873f124116f62de860294bf155c2a98de693f713ac29049f1884a53521eac3d5054d03fe07f82a7023204346d840ff854e381c07f8ddc93df047c03649cb9942326c2ac806c87ab50041ea40f581ea272c08e94a0939703d45ae49c7885251ea443cfdd00d91dce35386a90ee5171e4438ad30b76171c52f45bd8b7a16ec2e389c68b7b27042de89ee910f2b4c57685bf14c9180e4f889cb0b7e27ea1eaccef01fe33fa07ac11b020a3bfa077c0f501dd03960368c9d185a37941ea83c7024636cc04480e519363ebc70c80f92676133423e8f2f1ac90f560728c9b190a30b46f28d0507aa38649708db31d4235921eac06d1a0a32140728c9b1aca11442a983d481cb039470a8b951c3211546168de50ae2127c8d78db3020e44d401c8415204201b46428c9d17a62f442098919027e10dc2668e93090e123c60140e5985a37942b8806d190a3274207860322d63864443916d1a0a38741e3812326761334049898501ca157ca3585488c0741c40368c85193a2f4c5e8916b1c3245b470e8459110e341401088972676007c2668e930b0a123c3018598a2d730b46f28571190a32747d784e51f1645ac682507187de004c8388e19091610cc5fa83e6a0e332140369071110e3412838cc8500da103c64e933b03de41c2443c11d110d4f9e8d88790a59b10344519133150544de26f851ea1cb4b341f34f2f89b622442a990e48f0b3cbc3c24c2d985a4f9c70c843317ea4f9c70c8c85185a38549698d05226e01b2616d3e71c3201b42458b95082a13346428c9b1a0a156c0658c2d029e35929f3c06d27ce35929f8c5eb17994f9e9f38e15081a4f9c70a803125a220f478d93f8a7cf4fc4968883d1e364f9c01193f9a13a32129f8c41319094f9e0898561190a0094065863f226a326a391c0310e454ef600e9418a22f044c88b4c9d993a01fa99ac6e31f493276642806d193a44f470a4c9d9aca01b46428413266a38640128c9d193645c441e93b79e36268264ed33b1d26133434b843717a62f4443c8487193917a620084030b02077433a8ec109ea17a47ef533b886e10545fa5335a676341401093352676341421d83ef17ea4cec9698d04a75310eca47539d89ca4d5e098901c9047008421d88228bc310ec2f0949723f94d3e36e93a8a677014403f5335a1fa3852993c1550a3d4c860a18b34a38b0134752880100e6134c8e25305829e51da8a5c031081a452c39152f79d4e42ea7b2cf6521754b2600b81b49207111c0a280731d4a240a956c14f1f994a1e88c8a830a66118293dcef30c7149761288fe88da71b4c3994a0588aa44d420a8a050072161c810524d855a489694380a8a3b3075c12d4edf9dbe09228adc42922b547262f2820aa3871b6481c51c183d207bc6454eed8cb63bb2337c66f0cd213da5b3c859117a2d9a8dec2cf058207d28ddc22d0411434688d90d0a35b111c5db92d08c07446c301904aa35307bc82951a78bbe1164825517b8ac23dfa8b7c5eb169d459607c854c9097472442551538062409a8a5d1330b8544e69aa90229d4341fc75087f89e4313c48094e31823a3c826b9c57109e2511a1eac11d07a9324e6498e3125aa35ca88ec4471e3d427ea54922ea0933e445a74ee7891a4c3a72bc01d01ed18c62a3854909de18c2171c2ef0565074e35182e303a63b9a54ac38b20910ce61b98a3c86570ce41958a9480c30c5c03046db885610b436d4af18e8e299254dc31f066e0cbc54d48c39cae2bc44618acca0cb42ec752883908164b7a813d2df228a42ea7d9c3d90056103c99a4f9b804208c404c8f67912e04c40414f45a176451491a4eb583ce3ad277dc14920c90f262bd83c89caf1c747a24c2b887a30aa614c439185139461ec93f89c8708bc9934e118ac2384240fc36b103d2b162298ac49c3715b488e4469825e11a25bcc43d16f1024627980909beb17ac7cd4bc381d22f0a60dc1831835370e0838fb2919f013c46748c588b223126bec04f1ecd325e2178c96854f0a9c0364d1981963c4264ed0210072300e2c08ec1208613bc7de4c0183ce) (ReplayFast.packedGroup 6 0xc1a069c2a70426034a173c2e70cf50c1e361836b06460c1a8dec1d7237a096a958c0fd256142fe2f290bea55f04cc95951fb846a4aba19bc56b23f50cae19b832a976b10ec5da48b38ad222ca3b3c6890ecd385622b8e14a9eb005c5124777a84a1dda836c44d20d94d162739344970b109c5c252bf843e4afa64bc429192d30162198c04a8571114a5744dd844a50aa227c44f09b93f1607d8fc4a7770f649dd538382324e0a904c21324111fc60aa8c5e8fa71f4c3f854f3841e08b474a4ee185863b82a78c64520d153be0a790aca9db521498754e78112113401890c8a9ab20f478d9260a99305144034bb78ac22edaa54c00b0389529678d889a97f346c45fc52b1801600147518ea52561321621a8c8493cf33ac0838d28852f0a5c18e833313cd472e219848b23953f8e27584e28913139424884891fc552860a18e42a3371794187822f1caf395c10650bf861e08bc8cd4fb182c23ec27ddd0bf1f75527e8b0883aa5630514958549999ee525e0a0891ea8931354a3553778886512267bd377022233da31bc1db1dea18daa47c11d200551ee03f898ca8ef004c00a849d08f610ac201546b8aaa400a81ed03d1049519e78390b2a8cb16fc544546185ae05b2264c6a709912a2e5458a8d0e8a2a1aa2ed11b086a0fa2a23c2cf0e5a16b29f0c4cd1d2611f42c693e10a113b5e10e82431dad4bde97b8f309e3322f442c855f0dc650bc78c5445917602ba3acc6cb0d121d643895377a6ee33dc08f8cfa8e331b4438c4cf799ee043c0898d1699ef4ddc67b47678ece250aa13c51d1dd53ce634586108ee306943b88f38a8271464204468d8d1a250aa00c10319d94ffe00e8f7686ff22ec1bf41db8c6e076c31e4fe3a2163f8a9fcc43507cd2ede2238bb708c94a961ce811525494b069609236a7eb17547a553ed89d21b34294538b89d214a295cc44725352e960db81fa86ab2b84571874d1585040e1aa8103292a2e940878c5f23124ae29c2c48b28614ae69c28c6ca56715e495c52958c561dd28cfd19f1f593fa694a84649edb4acc2684ba5820604741aa8c688b873a942ea8801000e3aea1b3c59f293e1b1a1aac3550b86504a1aacba50b86043c0818c5f0236014407c802500da15dc1b38db700fe46246ea8fad043a1e747528ebb1bae122ca1886dd1eda01cc03a8143047a06ac1a383551fd146262bb870f09164fb21b3c57717662ebc1df93851baa10e43878235267a02fc9f683670cba0adc8c493f4a70b405c11187a509163caca1886dd0f4d02fe05f9385090a1bea9a8c6dd1e494c4e2f2822f25514b1e3e2938aa48f1ab435584009b7b4c4c9a84ba7842a38725d2c11d258e170e2e1811d02064b546a545c38236170c5d290a7054d2e9607c811b0206043c62f85c3174a2e9c21c901d0916139c2748e3f07ca07bc20a92471b79170e087810318be122ca18870f0dba03e480e84e508264fe410a8103082603e40878c5f203a139424594310dba1c3c9fc85c3044636ea9fcd36908863db46f045c38aee0efc2e1848b28621c3c1118d4e9e2b01742934c01842a30022e1c447004a461c2e180c710723c540d453f59e4e06a299dc64523054ca616282c102d91806300860b0861469e0f48944938f1c3c4e3511ba236469a977c221055a43b47a480a895db0fbc2cf85ab15d94b8e1089368a5a310842fb509989aa1b8c84c52c583ce0c1286cc41321b14a3e220840f227d48ae0949229846615327c2c6cd1f0901ae21d806a8a5f20ec41c882d1d4a14bc0394efd86da3bf2721c1251c8547ee27292c4a3f3111c039914525a1458642c882d22c2141a8f5c2371e692c3626a8b0c8173162405c516b8196461a868c6e327c24cd2866c55309aa47e25f9c55717e541f623e92e2a0e308749fa50518a7e08f438e863ca06710348f54fef845641f47994fdd842e03927edc2171c393ebea428614900f201c88c4f998bca10f42184f55981e1fe2797c213054d350e3fc815509be40ca501c209041606e4188904293f3154c91c49f593f2280c3a489f493f31d1c3a889f898bf350c62f4eff8aa6295270ec1f10f113866160825a9c2b00e42d484049bd716348234de59fb6117a6d9c23d1b6308c487a4305804a47947948eba84d3090c43f88891e560c1443187fb10822b141348749245d36be2c693f49b5b4d5480b4d65a4964614231918703c207ac41c8ea500e60ddc056900c9a87350c96a8dac9a0b177c322936299c73c343634bdf80564bbc0224b9b9eee526474a4b3d88b2190c7cc4b0d809a51121c5c38b0d96460451887150ede1c4a4c7c7592301250e17c8f0a87030e047f7468f89de1512179c68f05e60ada061c0c323f524b636983510c2922fe209917e9033111498d46ed88fa30922ddc13524510bf630d873d0e3e0d4456b8aef0b7616fc57982fd14d119b604490cc8c5f175422988368b470ab4557446989aa154c80142a5854a07d21b1c56f1ea90b2e07e814512190afe8288ec4854b206410385a318360a9458684132316175459c42a585960afc0fd803b0ce2198459181ef0b46306c2cc859114b90a8e8989276840f22fc1038b5485431c7c4324207854a0a8c23485a3045223ac1038b2317162f0c13b82a1122a2eba150cc1b0cda198415182a106c624b438c862f00d911a63368661054201ec81784691dc6))) (q (ReplayFast.packedGroup 6 0x1f840e64b7584621794a7a8fae8d83048c7c646819d4a06c46d98ea88bbb110489f883b0f8e2dd441c8eb1117a21642b083d92ae631645cb8d4f22da465c98884db0a224e5c2ce85070d821a0423685dcaaef55dcab99574aaef400462c5575a002313aab9c56125a155c689e8c4c9e5f085c797556f914644f441d8841193222f43f08f372a1553ce128925d1d2a18e2a17c14503de09625bac29b16e9214e12581ff10a54c2ea7986409e334c2c8b841e5917a17cc0f28f189fdb1baca178fec9fa700ac0658fd324e155b621b90a2aad72424634545f89e2517a7e9cfd321694b4696895698dda52caab3c4f129814b4637592d11f013dae16b82d302ce3daaaaed55d18655596219955aaabf13acaaf55638aca156c69f55618bca08bca37555f825a42faaaec4eb1ef506fe2ef81beaab713947bd48e3887613942b49395261e238c7fe5559a51a313aaabc7b71f7d2cee21d8b3a95031edc5405037a06e324c1d080e4aaab1d0c4cc55538aea1c0c21d82370c9255469bd86150ee6451a773c7091dcd4906113830f2481553e88c8ea9028608f49ffd3ff01ed55368518c9a91bf1bac2b092751076216445e88deaa9710842fd54699076210c42c87b70fba142c055833303154a3e7ce82a693bb25b453c805f13b93af62f5845922163af28a1c00b2955433e9158129081f020c1e341eba8d244549114173a51e20e47528ea91d624c440ea86a3081e11048cb883d1e3620ec42c9143029605340189027009a15841ec91e5214a0a740f58173219d4eae11093aaaa933f749d580e4aa8f31247ce8c4e9f031bac7c0524d84420444926554581964c124bdcf13048625eaaa1c4590d9a3af2aa0c5e523f5434e8698c54a9971794a654ebf887a179475f5037873a40da873c47d21cd3af622c91e91d7a10c2a9fc213055a1b9c1a1553d82320404631484590b2040426d8511108a141a895c6dd25f11446027912a851f0a3c2888c76aa6708241a58f76aa27116488542f58c8a0bd28f0d5131ead43ae1158b4485eb08d437c9182851f54cc288840d23c230d48758a2118fe191403e822b04a2419c148828f036e0bd238cc71913c154ee188820caa73157c9a453f1847a166c9f848c5828608f446250eb8a2231cc8759538916b224c45a8544aa7347842888c34aa6b20e491b5443a8863f5440c434589e20d147b94e0b9c22382aa99c5112a663202768c6471da1527e0d881b49bcb13546f251e1a93e23aca9a949f0042392462f83c701f21444625895b088e478423188390bd63a5c5a78c7ca3c3144463b8c4b006254d44ad8c7323c23202607cc0f145154de2c486409727191c5c953a1a74245faa9ad49f0a2231dc63d889704224b7463f9535045a31d2a9ac6eb2795527ea4f843b0a22020c63b83d9189600c4a9a8021045243e412885eb251203e45a78c5f18fa022426f88ceaa6b14446408c772a67452c625549f8a22020c63b83d9189600c42238c7b293e08cc7ce8c5f22963204a98c5eb1b85527e2888c7b18ee31d4a4f8c7f0dd608849e5c8a30b224f2aa4fc0830a2231ec63b83d91896111c0268b0f01d208dc21e854d01f2452c6408645082e446c63e840d293d47861219184883f3a5c2ac91e0812b003c20f8094aa5f103407286eb0882118c41d88bd1fba1e9aa96ceeb09a154ae10b93f4aa530ae453c552784361bac9f0506d8bbe41b2a92c6e70abe3f6453f506d8c8641b2a91d3ad043609a28e1c8190dce157c7ec4f0f87123c3c12d4a37a3860832438ca3710e1548623e90ccaa3f0084946551d8436542e2c881e92a15546e26a85530a0d54663db87e10579545e2c68822a947216c3dc80aa9e1b53d46d848218bca3eba2b5c02b09ca20842b588e30286124c0398f0d232d457611985129ab3528c67d4b31820a350a450d04322b9144689e8d5883e714cc8cb40498b1a476c4038377166216840159033114220f478d88410f0e1a8c20794f9049607cc3f680490a221742a8ac089119d0fd61fa8712aa2710bc7bc551190a2125aa4fc4d522e2154ca4f515989ca45625f6c64317d9543e1cf826ca99708c48fe847d087a153430b80f9299544ee89d9170aa1b04847fc53dd8dd617ec7ad93dc9acb00942238d649ab34b546ac550b8bfe0734199826caa13197c27b550785721d8e109876291cf1bc447344cf89a23dd426755059fe620ec45f491180fa244214fc5e5041d0a7614e829f0ef9540e34d82ef056d0ace1ad82b281c7038c0018a28aa030554228810b215950ae27a8fbc9eeb1a5c7ba53c989b622b293cc83b22f53b862c893c89dbb32342058e2b1dba3c6c93c4edda0021054711499b845a039245bc7430e8e266a458d13128551b5e36b876f1de50776177912083b33b84997401f83b2077400f46bd916e22c445486bd0d6e0aec39245c18b8e3b742e04eb5881e3ad2a53c591294e228a1fbc44107ee228aa7fc10300b106f607e81bd16d153f6226926522323aa40a6900ca52b4a543bd54f9900e4b348b980b329f13b7e1bc8edea9f70c3c0929353a6a6083aa7cc377201953de1e1877a9fbb08847ee4b3b826a2ceaa77c22500b14fd62ea82690bf144ce08b94ee89931ab426443f7a2660fda959ccbd19762b146454ff798da32ec63f91ad18b1202611293f48d873fdc036467b825253aa183c36b1012) (q (ReplayFast.packedGroup 6 0x179411b8645036a4aa4314c58929e513862e6804918c1120e0988c61212e31b2024c48312120122241c2bd09c2120c2b5c1352451120e270856b0092120c451883d1e3620ec3f088bd07b208a4aba808901f608842c88e9921da52ac2108c5b000a2112270c5cd0092120c8e8856b009e0af422088a31076210441c88931d6218a46b885d520664eec7c1859f07e600d401984e10c420de412495110fd918a621d85eb20c635b22b5d4c900930af421d83ef051e04c45a085cd2ae20af41f7828f0b9a18a43918049273a45b471d404987de0a3c61785cd09060fbc14786290e460af42f884410ad62f9c02488228e47022460781052af118a615e83ef051e04c42a6821100621734241843b07b2213464885d522fe18a441d8c8d117a1c8a426c089185e17ac0728b4f020a303c646484980ba4aba2b5c131087615aa391d34f1e491a1e5c08e1a8ad7386c22c856b1f0a3c92241c2bd17de2a9439180fb0112013c27c844107b2316401592711fa63bec3c987910f6e1f1c758829d262a465c98886870d4a11b42ce8483109221343c78e4b28051c8e07d808916d2441460787ad1d4a330441388390e462a0c9f48cc7092645646644aa59bc62fbc0c182bd08760084411915d0b2e0ae471c8e3d154a00ac93889b30f262a046bf4aa587de16ac62d8c4f0b3e0ab48e88aad154a315c30283df261d38f615e818317de378c71c802122ba08dc2a683ef0112173421d876f267614742668bf51c7a00ac93880cb2aae1e4a71ed1d118ad38e607d8089046e2da48828c0f0f5a3a9441388390e464fa471c9553199538e63b78b451989378e2e68dc117de0af421d84411046323c01592711fa63bec4d9879108fa38e471e8eb12a26465c24988e29b833e6c15e4bef8b9a0af41f7828f1dc655c4abc810501123b8c0c18c0f1b72323c5f78e392972386c5c08e3c9b733b8c7cd45cd857a17341f7828f12123704010928d1b7137062e682bd0882118c41d83ef051e20e47528b690fc20fbc14789091046163490480212ab136e64118c630b1a07a490492eb250136ce411843b1702544c824849b11c5173697982bd0262153410884410b9a118c4208f3710761f8445e8db3185e542c6314db3887604c4617854d0422110423188411e6e20ec3f088bd1b66542c6274db38882118c41c8ea510823cdc41d87e1117a00c4514950b27964d4464d45cd857a04c421d8441030617342a682111b6631b45dd8d4f005615dc80e91d5085610bc273882303e2391c34892c72056378c2c08585047a4c2a6d9cb0905792f4e2ac8f7e8b9b0af45848bd3004210ec61782a7011217325e9c18317a630bc1534bd3820a022462c8b37055a303c6608e1b08fa2e040548bd3198d2c2612e8f9a8bbb17949548820857b0fbc2ee828f057a55ac45188391d4a2da441e8f1b21a525d611689748bbb23d415e85dd185e44f47ee956f1915177647a8021057a17746ee94eb1b8236e401085e504623b3c0fc91c12a0d2c1615c8a1e8bbb008421b82bd0112177465d8e35185e0a9c2e6c1050b99289622c8f7b0bd628da2eec089004210dc15e94eb144a02640cd80f90bba35ac62a85cd1af117768e080210462179476782b9013203e4044804f181e08c42ee91e51f661a043c845dd9916326465c8213055a29bc1cf8cbf20da391c65e45cd83ce3ad41098db2857b0fbc15e85cd23760a3c2ee93a1088244fc41c8eb11d4a20ec3f0825d06ae2c145848c490e4614ac63785a1036a53f40d881ed055616440e453a186ae31b22eec2bd237611041f7828f227e20ec3e388590ac210dc2e6825d07b246b4080939708fa13342ee93f117ea4e8411983572052316c181925ca7e30fbc14783571fed46ee47a82bc908b09442f588ce8b9b0af422083ef0b9a40bc147913f10723ac41ab83ef205e0a3c11b85f1030610f46248b0b0062409c3918c6b18de1b2688d84168b9b0af411b843d08820f641f7804f09b640bc44b854d051e03e42b0913f10761f1c8b0827b20520c0c8e442bd857a173434fd13d18c1173615e85cd2ae23604018903325aa0fdc8b98c8d27e232422e6c2bd088255ecab842bd908a0af21b9c561051d0af697988a310823cdc41d87e1117a0af463682170b2207a474c950b04ce071c2e98c63047a06c48dd42bd914620ec3e3887320520dcc1ec84410a221b24083829b0112008421b88410f0e1f843db885907de07a415e9411051e15849cb847d08fe12048fe858d0ba2173434f859d20495046451883b0f6e1f8421b8021011207a408382bd0f8e40a418183d9088214442e9804f25e650446178c4ea823228c41d83d9006245cc3bf823d2821025e0f488a310861f7441d87e107b201340189173047a36c40d881c703921dfc12f80970315211621e92f3114620ec3f087b7004221140f4957d18c655fe95b94eb010555f608f8213055a52a415e4845914620ec3e3810705360f642208089004210f42f892f310821e1c3f087b710b20fbc0f4957d057a55fc1478561272e11f423f848123fa16349e985d10b9a1a7c2ce8844aaff53ac62742bd84260ab415e557d888255ee1ec80311b8555e60728c2f825e30baa75c12f29d5370e2f282311b853ebe15c848f1f1b1a648fe4db3855a54643c9408d846236c4105801729ea02640ce812f0119303e0188c0e972f) (ReplayFast.packedGroup 6 0x323c64884350bbe11bc64690ab18c2042c4b8446f806211042a991712a023c8c41c8c610422087c75280e5263e3aa215dc29923e236ca14cc40d144223141f78dc10866122c15d803108de44bc108821f10661c3c14c9385261a19546374833842209745fa8c9f1ff61fae00b93f888df331c2f58b4f1982409c14792e118da055489b42bb8866370420688c5053a44bc108821f18b60a64627429d944231620eac28f081a00c48138a21009611041ec88a322e64b341fb883903aa1a942ce8ea5053a53f493282bb08dd1956858828e88df092c3f687eb10a2125c32a846f106620026e0c40d1442060c22084330916228c9b4883b0422085410f8ff31626323c07280530e1e03e46de8528918b10341f7917f10763fcc4628f31051d2316206917f10763fcc029916d229623148118c549b6741848118d6a984b1ca437890f697df022408280a897cf089c46741f39d4a3ac40f99118977708ac99d4283850618ea5a6cdbd1e652d0638785e508b636f47a9431584560c546014b3d855a046c0554aad82064d22552d1bf26990c1e19183069213557c08148c5a5c2040a0bcc6eb02f23d0a429c6fd0c1d138675284e0879f049c94183ce909b0484a3e47658bbe2cf235bc2150abe4ae2270c4f509c10a7e0d8829e8d4700c47528eb100ea231488c45cd847625621fad04307c90e8e00a90f885331c3c99d4097a59243e2024c0970532008421d840d21fe012215ec48b1f1615d41fa85288533103404b804902e704ac27583c7203a020a04bc40d012d04a626a85531fb248da053c7e70399025e04b80a7227a3152053c097014e04a422083ef00920eb4147913f107a3c6c800883b0f6e21649158021086e31648f587db046e03e4aba82ad02e6316c819859f000602a423e91fd0b2e16ac15c8aad0c920a2462e83a1153905ce855933b2256315a094c097009211041f78129051e44fc41d883d0f6e1f8478d9001004210dc8678c4d0556313a094c0a7012e0124091854d046235bc9798c58814f025c02483ef0be2228c41d883d10b222f478d80a7051e03342e6922b2aed03362c88561114621043c38f3710761f8445e821703d217cc08993cb1d32529c13681cd0ba24bc437486e10bae1a8c1d1829908fe4e8c35b40a79146210479b883b0fc222f406c8123078e153403d82112ae24bcca859546812f029c1f782bd051e00c40248021012e03340948173245647ac07c8765206632f23b2c0311366498406581ef1ca61e4c156869f8f6e1f8402380ab001611f461281c882e7025c0668031206638dc9798cbc82533a344d98cba819b025c0108437014e0fbc15e828f006201240668129245605cc855823723d6105c64d8cb901f216341568483a4c2032c0f78793008e1f8455241738092029c04b80cd086e05ca094c43707de0a3c0b990ab1c66228c0f488411e6e04a20b9d0a31d0d03361f782bd22a60a3a04bc0a707de0af41478031009211048fc913f204e40cc41c8eb10a562a0c35185a102e6025c12e922b0906033464f4483a45609741f7828f006240cc21b80cd193642ac15340cd90723a94754814d019a214c725409787de0a3c42081731e6e20ec42c80310d3e120c0f49281251e044c2b094cb0b1a025a34fc3ef051e21040b98f37006240cc01084370d3e323c8558edd099a11f4066867b01c9033641c804d00620f6414e81131d4a1584a3480cd29f91a7e1f7828f086e07a4094d2810e45029e1f782bd00620fdc2d092cd114620ec3f087b7051e201c0a5814d230a20e48199027025209740534129886e1a7c1f782bd1146210479b803107ee40cc147804902521d949ec81e9244e3e74729476587de0af401883f70b42228c4208f3710761f843db88bd051e201c0a5814d259a461441c9033204e01243b28217014d1d9674c85d31d7238cca858722825310dc451883b117a2164018903307de0a3c81380492ae6103c0948c9f0e473e74aa6469f87de0af4451883d1e36498414742bd80920af41d6c12300f60f1a15ec049057a44f41d68c8b0b9b3e74a9743ad857a012409181710a9a08441d68049024615341088f9d2add0eb6010843700620fdc2d092cd0d4a228c4208f3710761f8445e9185100e0ddc0598839009a0f640f281e90b22542c13681cd05ba0eb414e8eac89c30c5caa74483a066324215ed2d5009210dc01082bd1976323c0f488a310761edc3f08f9d2afa0a9a15ec04902460542155c1e92af9012615580490b9a0af421d8d4509c22d341f7848289c301241558c488907242414742ab89c200c424185cd057a0fbc771828f204e228c8198807107620e48c292cd07ee0ddc0a587b70fc21684053c6a51d4a00c402683d90b220a7412594fd0fda033415581ed10a20724005888b014d138602485cd0d3d120e3b284e10906012415e8d4f0e4652e46a8472387de1c8a3b2c3ef109a0a3c27084830056012415e876524e2032c4d987930f6e1f84010882303de45742c68dc516170ab47df8aa5801607223b2c84d07de0a3c241818300920af421d8aa5177607bc80092311e36378441e8db317024fa43b2930e954b0fbc2708723057921362708ee3057913862e680491b8236ea241c04918920af42e6804909060fbc01884e1051e060c6368b0b0e4631bc47688271046165c2ca883d0f8a4fa47f78c708e47)))) (q (q (ReplayFast.packedGroup 6 0x1e8c7648fa52236364235ed00119111a961f080331ad10f8601981e90bbe0f8401082311d9e097433e806d0572084c15681f9143d19f6010957e87c31a9412e83e10cfa00cc10a86bd00da046c02c87a11e36226c65746bd806607a46098c110062113402685df07b208bc815823d0412280c91681b1002e26dc6e8858d01121e1233ec5df0cfa00841188ecf04ba00cc0fc85372afe541c03646b58412184c0d890f08cfb1a9412e83e10bbe00cc33e806d0432048482b80590f4a3cdc03f81f90a6e543c65b8643234d19f60198967045e07a410a90610f3a3a94754823d041206c400b8e9d0b1a26dc33e8a028d671f8490446b1946e10c2352c5f1030e00cc82c8c528cfb415c59345c9830e0f862ef80331a1230f40f8841100fe10d4694803107b247943c987911d4a3ac4754852b047a166c0fc893b0b9224c4117806d0cf20ab41f0893505e625022e4c2110426172403646798f6e1f84abe45c99a5248b467589e709b654520c3c0331b2612542e48237030d17262e484948caf1b34a8487148b9300cc6b48d8f087a314c0f8889b00421e4c3db87e10cae020ca7585c88caf008421e92b70b9355f403645b39c9a10c22d0c1e901c9167603690372786379a29bc1ef03d23222280c6cd0e29130e1948936892f07c45694187840e00cc21a85df0c8a105c99d858d0b2e165424a8b7d0a9a550c6ad80f91b1e314c6c880cb082240040f785570f26061c3db87e1029235249158b0b00d912560198cd688db0b3c77a8f00853315d414c44418bc63c1a166c2190599103621990a2803f007c2d943f78dca3e521f9c6f321a90bae21c932c85c3410c397868e837f10e432181be85bb46c43c8889a85b7154c2804249a94a1eb20f6d145246d075626d93ce8167190c4a24033a27a00ca024c5e5049100ce0f6803303aa10340248c31006240cc62285df0166191416d8c4108b241b483d8971188d0b6e019804903aa07b461880312066311405986450bbe0134206844107b214b42a984d522e21f4c41c8ea51d6241ec21a8ea9145214ac215823d1866166c31c954f1de647ec61c811f04564582059c04903aa07b461880312066311457c8afd0066103461b81f900fe07a4451894512764b348b983f71072190c11f82410b3616747528c472232157c059893f0986130425a8905128e250449e82eb0d621814236878312921b7c437424b8af62952124c22f245907fe71f83e483db00cc0ea8049187e17c40c1840d07de07fc01881ed188a0a7461b81f900fe07a44a2876f0c86310462390270ab20a3c2bb893e83db452c0ff40cdaac2326a019c1d5009200cc6214035a126410a019c59105ba228c41d88391d6221043c387e103aa103402480cd006600d40ff8031230a4b34295823d0d4a16841248af929f217ac16d81ed0ba20b8435a81cd188e08441108647041230e45d2945884930b742c880cd006a07540248c4483ff07540248c30806b228c41c8eb11082224c41d88bd081a11042cf92670baa40cc1f99437296e3e0c31080350dc20de439287ef049100ce16e80cd0b22228c41c8eb110821e1c0ea840d009200cc5a38b4b1a2217ac668804d0062201c8c292cd0a560ddc11e859b0b3a16841258bcd29f207fc68681ed1e3212542e885d90d6620d2066c8a310821e1c79b883b0fc222f42c8840d03d2085c066950b0ba2099c9e58efd04d900ce0ea804921be2d1c5a5803285bb07540248c4305ba07540248537188a30fc2c888a310723ac4420878704ba075420680490b9230c48b992cd100e14ac11e86a50166050c1bb85a104961fb442884970cae53e40f685d10d6a31048f08c468b9307540248c31114620e475281d500920fbc0188f4514520a3c9708c328a6f228c4208787112620ec45e88390b221034220859f0baa40cc87694370b920fcc31094e1044219e4362873f0d7a1bba1f9c8a310723ac44208893081a11042cf85d520660fcc310853729c100ce2c888a310723ac4420878711261034220859f24ce175481993d31f06188401a803303da3b7a16ec1d5009230dc0ea8049188607a420688a30b22085c9e5883b108222f43f08f370f0e542c2fc81cd04da17442ec867d05ba1d3443e429d8872177c3228251045641a487a933b168a1a442c481b905391f4e22087ab104a20ec94346559c7e424a0adc24b0fa6056a1c3c4350e0615e4aa842bb8c264cec2cb859504a2419c2c4829c83ab44f40ea429d84a24974aa1927a85331c1c8ea41d58882103498c88c507de0a740ea838705760a741f7840d05322fdc32a85df0c8a10d45108183118a0944115912f20d2419c92e933b043e165c2ca85890da2550c31c86a91de6410c8fd88328cab00c42068a21088217ac1288655198215c422c8f571992157c9a4929909e2040a32ac5532a023c8c32a8c6c97ef1034510818307de32ec5968251045644bc21a864520ce4cec20b821f0b12446c64c863928e24d021c3c29d05760a642068a21118a110465e8cc7086a08ac2f2912f043e327c8fd8ccb0abe45cc9a4823d245a040a14ec2bb053210345108183118a0fbc62d8c55053a191421a8251045641a4833925d26762c0c88d85890dba315c31c8469070e4d04a0d429d881a0a724b8c83927a1195610f8df5054d11be5fb917085770a64220840d2632288446282bb1916) (q (ReplayFast.packedGroup 6 0x16cc61981550522311c8b1901f107521f60c084470c8a0a4462391631076216420a8a85046a30e43b2c11f28f91ade20993188a3f183c36e8ecc830305cc28f8afd0302329493f8d84830305cc0c086b724fe361c8308ff310763d4420993d1047a1d946c646b79caa41820c0cc510d6e32b48308ff3107648dc65381810ec9147e0b98ba502e62bf45a3887d02e6147c20981ef170a359ca0a8db4970b07bc20981730be2060c96a8b871b0e351c21a91950216136c3d08ff31afa3c6c41d814321b24f440658d8d170a0a3a28fc1730be2060c6538c65163e314464384db232a10d4223879d1fe63a94751883b1d22147c1478143170a4c6c6564b858ae2177c1e591fb1ef21d9409f8b8504de06aa43ec173174a05cc26a887d082631949938c5090fb21f48b84ccb83de47925fbcca7113e32b25efcdf519292d1e5a38173086a42ac65392d51b0d2d1e0b98b47190e359c5a58e20968f05cc5a38ba4977700948994ba5994a2dd696a8d849697009457c4b47886a04742348b0b8dba2eea57eccd525aa30ea57cc9a1082644ea177c2ef03ed2b4e22b8a83a1d621424b8c2152571250608b8561127b110c9a440afa65202ba482c5650ab639ba1e6c2c30799239e71091ad1b69231633c883a91471e943f3920891433cdca87487d820644c2438c05d1e6521be22b92471c2a190c2bd83b911ce1dda428c64504564974779887485230f2c322825104560a4220fc447083d1cbe156811b0e5d1b1610f821501c91ac641d885905b518ce452843d0bbe08c4a7a86c51b6201a431981230d6120d62ef8459170a10c2419c15510e51eee15692090f7602a2403c6e71fb2458a3f8c6dd0dce47b469847ef845e54ea3f6c10d11211f4e3a38a008e5f52a405446c5887a08c4362812300d11b1621e8b74830f047c1cf86e71f4a4694a9f417382e6097415283ef053a061a35ec55d27011a9622680310d891a0610f9090892b04346754173830e1af40198173092a1a0466b469b88720ae434d87090a5112560b980331ad2177c21c86bd02e61254831803304622d146c886a518a6356c6a48d9701960e9c7e246a58d7a05cc6dc84948d0308c4095843900d24b84041417388721af434090ab02e600cc29b8d2b187a1044970923119f11a0621c85df20c600cc29b81f90d0205a404189270e4a1a92340c031009a1af401983d90e5e32c46e98d2b200202243c987910d021dfa397c57700661af439787d30a9a475430688228fa700cc61e8ceb0f0b400479487f88f0708e4954472f81f204c461e8d4319d51c960a787f08dbf54643fa438188560e0431e46bd8dbe00cc35e8de71912177c21a818720c638ac2088537246235a235ec18700661b7c35e87931fe615dc24592e11322040c35c806c8dbf014436f8085042a061c019872503f214dc2ef843920c624c463c8b23164e2fb42458cb7074e4e1c4a289390fea18241e987c7261a4d7a392c215030e079c01584390066122c20880450f263fcc02c94350e1e4c3408146df842a061c01986df16462c9c2bb8bed09164b8465b89910a6e525403680591daa543a36fc02b042a061c019857703f2122c4c8806d0dbe102c7af87930de73fcca1446df806601b424581e708720f942cb82b908220ab451946cb845e21340364505825e01b2241c125217d0f862aa8d30830f00cc2418caf08220f8471486450bbe061c6c7844d03de40045ef82590f261e4421a842b08b2050c7f98ea51d6239cc754852b1d4248c411e859b1ba237ec31c87250a0a50d402c41878066120c657841107c238a432285df0be2061c694844d03de400412c879120f611647398155246237444df8dfa8d7b00cc35e46a5889a00cc6588dd31bfa1044a17448389061a941f086cb20461e7421a86f308b21b7a379cea51d5208f432285df07de1bca36fc6df20461e747528ea9047a1e8c76487a11e36047432285df00661cbc800878300da087ca3e8cb7079608aca3686b48f07177c11a91fb267632dc36e8fa48e5f00cc8008cb08e4b087c6fa806c8dbf00c401990230f423c6c8008cb125ee31e2365c033023a32242e4c4112351120e1f082a50d4a11342ef80330b921914241902f16b230f420890010f223a94758907b1d522a0c90e842b08b208f4249859b1a5618e46c08ceb045610d420b933b0b2e165436588a10ce9141609291fb0dbd120e21a8031089a00cc2418725004208dc2a68417267604ec2ca85050df2102c20893f9164e410a392ccf929d233aa282c0330a0a2f1c62f8d81223637f2282c031089a00cca748c671766032c88d93051ba5120e3228435006200cc8558725004208dc91591eb082e4cec03680f90b1a1b743978483081610449fc8cb108fa13542ab90bb222a1412397c03318f240040f782ad0f261f84a4f81c8890700c42268033055a120c65884d50aae053c85d87ad0f5e209c433852b0a7e166c38e82510c711c9661e8cf91a3234aa2e4c3e10d4a00c422685f100660f642e48c8908221c946f381510246370c6db4725886a24540658db7260a42ac71546f38c76162484046ef825e425a36fcef301e51b160a288708d4b17c40c380330d4a01b40198c53043e19fa280c4350bbe3b3c30986170c861402352c3e1054a10d42f881870bbe00cc352864523f608d48c186131b2e2e3c36e811d2046) (ReplayFast.packedGroup 6 0x1b26322825d054a105454142f58002115c2ef864523d2097415282f50422087c0368a85086a1b22542c43516ee214217aca850816097415282f495fb09741528b84950b10d402a87a11e3607bc3228ec5000a51d474e4a83886a115c2ef91e90b66412c30783e907ca004c34984050b4e4172429c5b310a6417235ecebd10a1125e37393830742050ca5e833e819b053c08a86bc800305cc066849718762c7c00085f103062a0c64390611fe620ec3b7936d08ca2fb49be4a83950a125e0668ccb15fe115c00085f10306125c66580cd150630dc0f48afc9a330e7c2ac8f70892f102c24b4ccb800234646654d3f845e24c268cc4570816491c2f881831e6613a42738460999700040668a8319961dbc68c4ccb88ae17c40c1844319961c3c9b48211042a2c4c5a64d19991a315c22393189997110c569c6c526d12a0e0c0800088d31dbc54140cd819a11a40008173082607bc66a91e51e3620f456981f900fe25143b786431a424ddc6934ad3950a033620980cc892f472c87e848b0b2e1654a3b905e819b11a406681f900fe125c6e240cd819a2b4c0004b47837e165c2ca87c509c52b4e2968ad2819b104c2348001087217c40c18b47092e41bc3b784e909ce2d946868cdb1c7e3ed40df8799019a34fc79b82132a1d2d1e22b85f1030634145c2446988d200040b98b4708860a7435b8beba5aa359a5a3c469000205cc5a3876f16ff361c93f8e22968f11a4542c29d0001147e6658d86853b17c40c1829c88d300040c084690826110c22b84390be2060c2ef93690d6e084436284310e1e4b545bf8dbc88d3104c000818108ae10e42f881830bbe10c43b784e909ce147c10a8beb08d1147e0f78f1d0b1a472a234c2110d8a38fca3744619c7e472a0c0c76f15a500062f88183030200042308469165a147c37e8cb908862a1464581f9238241847f9883b08ca52043218b0b80fe2512542c40b05eb115c17a451f830200042308469150a32e4221851f2632322a28fc43508ae177c585821f0a3e3262585ccb9086a110c22b85f10306177c5a38f22950b2a14645821528463152542c5f103062cb421a85df0c8a3154223911b25c6184a234d2d5000211a422186b708c235ac0c084570be2060c5424469a5aa11840c0846909e92bf60fc807f1b8911a622b85df0c8a47a42f881830dfa3662230c00103021184234807f03f244e422b85f103062bf468c840b248e2c2c0f48971128a190c37e94809a33111c2f8818326322c4c585c6fd19192bf62f8818316061bf462b446988c200040c084570be2060c2ef864523d22bf45858553086a4ae41088613230616cc36e810308d12c2e585840b08ae17c40c182f49617115c2ef864523d217c40c186fd08ae17c40c185df086a2c2c5a3cd7d29012c2e2238a7f1e4620ec10f8ff3161646546354b0b9bea326a57ec461000206045a38c570886154c22b85f10306346421a85df0c8a47a42f8818315fa3c8c62482110b66184a57ec4db02162c2c801451fa3f62142230c18108c213d603f8de088c3104c000846f25aa00040c08afd08c2408c22b85df0c8a47a42f881830f423c6c4d080230dfa157c22b85f10306369420a889d080a169c27a4461886a115c2ef864523d217c40c18461232a015410884170b663702230c43508ae177c32291e903de104c2f881830f421e8c7f98f1b1d9220ec4d08461000a106428f82112676105c36e85b326fe370637e8d4c8a3f19142ef8e9d0b1a147a57ec4570bbe19148f485f103062bf42b08dc095fb115c2ef864523d217c40c18afd1b831bf46af4afd8c8a07bc20985df22aa045c8ab87a108323c6c80189a10dba001421a933b0c1e08448784a85882a0bd2437c1431fa113d624e84a310dd00060c08001187e336457e8d33004a111c5b084570be2060c2ef841303de268412c87911e360554752883d19da01d49bb823d1a72412c21a85b30c8647b427a84f315092bf65b08afc87eb10d42d984f507e900060c0800100fe37046f0c41303de07e46e2c415127537066188447000230dc57f807f030217c40c181e903f225143218c47263620e47528dc10dfa31026e0c643188e2bfc22b85df082a061c61c8db3047a18b4a0280749b6708bc21a8a0321ea0a4600b83e680030a440c0800108ae177c32291e90be2060c96a86fd19b535f68fd8b848003060422b85f10306000468cc40b05eb0bd45c2400183020a4422b9171107a3c6c41d87e109aa154c22184350c8a17c40c181ef15f243640028001000e2e1411a841722ea45825c2c4350bbe19148f488750456497483485b31d290a460c0829118822d1e22b85df0c8a47a457ec5f103061bf24b5c2350d911bf689a841500265172148c4d50aa630c4322818108ae177c1488c35029e54d4367c4471d4a211c82891f2852306042f881830522102c17a8c39055a047c3678c470dce04a2367c5f103060bd461c811f0aa619141e5857b0eee1b7437e951b0572215c367896a8523060426a85530be2060c53f829110721b3c623841505ea30e408f95248d9f10d422b85df0c8a47a48fd8c3910fa30cc2d98fdf082e183c36784f304de2a1637e86750b4e18ea43ec10d1d2d0bd621a84570bbe19148f4823505ea105c71f85950b2e121ca3b90e48523060421a844708ae177c32291e90be2060c43e8211082e))) (q (ReplayFast.packedGroup 6 0x10f483784570ede177c3228237267647a45a2905b0b4e415227bc39d0ab63dc2273c47d082a133223bc83d1e36032c86c41c98ac24d9a046c5f1030602340e48417800208e4010957f064710f42ef8459086213b4322841723d232120e4c001011a05cc19181c9194a329c91b8021107653ac33d87c7051e2fec6324323800202345bc817303920c8c7328e69082607bc9bb883d1e3647946c24461819600947884323839200040468173004255fc01094eb051e08e42a680f9087a4cec36e84131f2e44fc41d883d10b23c6ca8d851e83930004046867d031f115c5bc8850811b02342f88183000205cc0c78ca5163e072422c802122360c8a0e4c173192a000465381c9190e10f40f492371076008433c41c9994e10f411b933b0dba153407c8128831f00042f88183031e072421e85df08b210c42769513011a05cc23b927f004217c40c18bdb08c111de0008173011a10f40c795130be2060c01085df08b210c42768b8708c338fc191c2310a01072621e85df08b210c4a898645046e47a427b418f811a00040b9818f03920c8a20fc6b122e10c8e7cb8323238239946c2841304b248c40aa828f004202640918dc8864707e421e8021070208c444b854d09c606745bf855306460c9e5a58d668647079c1098a26839305cc0468f97000207247328d85082607bc12c923102aa0a3c4df8dc8839302340e48001046e0bb632286291ff50726000843d046e105c99d864502e602340c7858d1f2e49741288ffb012e1b440d8858902460b4431c828f0eba158414682ed03be0ab40e442ed8fce210496b418f9c8235d45a58c9a811b000421e808d2a2642ac19184570bbe127c1188a251722006c00b8083081202642b884e7031e1522159c945145a28fc02f89c9064e0c841968a39148a299c17682b2870308c4234408d811a0c8c000843d07020084271843d20de17c40c1866f08ae105492384cd20861b64366848f057211f401082310c6602648eb819b083e2d8c64c8c9b18c6041c41f441f991603946308c93189a323408f841e811b0c8c000843d20de115c2f881830bbe0e0423b9513046228945c88607002e02640ce818f27ae20d4230849f0c620232303c083027601a2287c1650e62152227bc83508c111de000843d20de0e04337832308ae008423b86430cae138c2f88183082a491c26684f70db2410a27bc1f90be2060c20a84cd1d26123c821860705721b5444b854d033606740f784f70a1e15642af8c9b16c638ca287c6bd148513de6508b63192511de0008381087a41bc2ef8231146e115c00d937b0d9a13dc23b84151139139e31a8e952391138e0418fd688c3184c168937a87030c8c1c0800108c211a644b854d0246020a230c607208d0e0600085f10306115c2ef91e9087a16cc75f43238be2060c17ac45717090aee2b093ae830300944cf40b3a7be546a000c1730002060468e8ca30576387c10a81f903de01543d28f3700fe24c4117806d2a1e02cc73142bb800205cc0c08d1d0c8a05cc60485df086a0bd4036823523f60aea17ac173194610d432281ef0bbe087c11582510d6906fe4a78951063a254a0c0c00105ea06fc5aa8b5903021c3c271822f1b7906060df82f508ae00040368181042611a46844181800206fc61e81ef05ea000466b806d1fc633ac5ac8c3d16aa0604684876f1a561fe45a387b1114234c20dfc2f5000206fc682870f0a6e07e403f84e31a7e08545f18211130636f20facff500b106fe17a8457000201b410f83230a6e07e403f876f09c613a427383810212016448787a50f3a14542878f370fce07d4a8784610c8606fc3b988710b1a38fc0e38b8b25622f0a230cd971d2e39fa0facbe303e90e067f18baf17661182191c18105e907d60fa846085eb000417a853703f20c8c5aa8c3d1a522d641c08cd70d9233ac89286fd1a551b262ef8457209610d45ac8b550b6608bc187820d0c2e06e4385905c8d7b29643a18a5a87030004684806d042634a403f8931070233ac08686bc8703177c22b904b086a2d645aa85b30fe22514304894886470bd40fc80010a6e01fc19186cb0d920e0464446c980fe1b241c08e288d9301fc1c081f517c635a46db80252a021b22365c32305ea07e4000853700fe01b43658dd102121af2365c06d02421af609f890e86470bd40fc80010a6e01fc21a90ab064632bc6448cb1042a251402a89310c861e8c65b8ec90d950c8e21a85df08ae0bd40fc80010a6e01fc82583230d7a08444c1821517c616cc91689450c2e18b4385909320b91af603f8d3e8703085469f432385ea07e4000853700fe01b436283231c5225143218e792a1e1bcc3fa432385ea07e403f80010a6e1b14498806d0bbe115c8258121121e03ac49b83810c8618244a486e706463fac649438180fe177c22b904b01d624dc36280550f423c6c3d28f37000201b421a90ab23d2214c4b58265127208f435e838092d70c7419189350ae6252235ed44f141a1af2429c1f51ad22a0c20591e48d931bf471542f588ae177c32291e905ea2bf421a825d054a25aa17ac00105ea30f46948d2b19ae1b248928cea8d7b10d442942f588ae000417a8a85086a097415286450422087c20b933b00da16542cb87050d792a16629843508ae177c32291e904ba0a9402a8a851962446ca784a858f3a32bc364948718cd) (q (ReplayFast.packedGroup 6 0x421c23d801527f10d1e06884350e7a000411a892d0afa15644c68235150e1cf41b783bb04ee0ea4289834723910ea64a18ef10b2e18421b7c5590e7a181c0c78f05113221c20e0c1c1155105f60be812881a300043ab825d063610d439e8235125a0efc38f855906aa266404ecacd02e206740d18193140226d450e82e506de02b41d4881d0f82034404d809d15622b6c17984b52a061d1c01f894e8eaf110c2ac8001205e1d5c66f92d518891d5e00087572472367496a8cbc8fa7110c3e94a378b2e250a513c21f055a51940e64a2588a64402511c115116127a638785130d4e265621c870f046a4d8c9bd914690ab1cf442a40cd9df203321aac73d132a2b941c8835125860d5479c828c90ab2b3439c8ec70da627a2427c06d0872000410f89c8900b1b4c39986d508611266427849886530e841944061a832007403043a590aa0e944024a19a6961192502cae527720d44501c76f06a927f6085934893d30d441608c270c71277e10a8a8c93ab1ac403649cf8066321a4e4c92d1519229668d8d370dce0ece08f812883b31c7c39e81d9047a36c44ce801729d5076639e8001076601b41cf88a52586076456648a595264ee454743b38e7a000411c812f114a4b2c2aa8a93195e0ecc0f391d914d126fe39c92c32611267e1098e1c914b10f44528239133e24b45728a8d034a097c566499f887a229411c812f125a2b945468a93034a0ecc56691d904c629a24cec43d0462179475f861523921b44168499595ca4ee4561475788721c3c099823526f61d5a358c6e70d6125964b2806c93273b1c96191c893070d44572497f8ff225ce95091b492d75284619496582421b9ca244951833a241a4a7ca4515e229a2483ca8710e32aa40e08a548cf719ec11c933926f63e6233dc87110a219ec45bc07f114307e429b89448cf700049dc80330cf6182c0d285130c5a15642af8e891b324064699467b886a250c346859707ca01fc26084150cf62632438c00110a2214c3b7807f0a3d214e03f849490a310d411a932a906b12549dc860a8a772b9450c853b15b91d460c788350ea21d245794835831e2b343a28ac8903f0494a4543498da20d2438a47f1a0061064a9c474795822b543a38ad6865f2564197897c8fdf39dc2aa8e7c8fa7119441d8859155a34dc69e8cf1020e546a3c1c9fd0fa627a2196c32306591dbe39c87330582196c785475d8ade4ed233dc67b1cb6155472e4743931a26543a28998839313e40e446a5885641521fbc21b07ed19ce08086a48ccf192461245dd887217721b3c44b06cd18ce339866680c319ac03044e98e7a18ca062c03701890d8e22a836287e713a41f947318d5a3dd237ec42f146d1bce2f787ee8ddf10e4773452f88a214ba2e1c04d0b851b6630d8aec8d97513c50142fd8a5a0bf2364c6fd1409199e3339466891310cc24446bd84324a922f0c42f0bc1018633180608d6b00045e6462f809a18ba358c1212005197632e86690e291a2e28d857c8cfb02044c6467b8abe15647324657851e37e2196cacb13d20cb455a4639873e0ca2252c9430d160a52061c0c3094918d631c86330c6a526c6fe451395c2144c571464588ae3854321d2470bbd18e602d94dd1c0512ee7a0945109761d444ce46358aba15546fd46338aca38442ac8e048c6318c42af85591dee5002318c9cf020633ca316c62d0aaa157c715462d9c661564714462994be156c9cf460b932a266439f89968c0f2b9457187431585177e28c911105b1147e4be9555132d144e39f8ae4865f0cbc4b644e389c625f2280cfe700d9138e4ca87471331130e4a9941d12b912564cb89950e9a25f223ac93509862522192c0e503e231d20dfc325037d0ca655a8a9f06522b2a046ce150119105e0af808c88134cdc45b899312fd0f863569364864b0f841928ae687c32594197897286570cbc18f8a988647241c557831d15750bd617a806c852f0a5c4ef89d713c2207c4ea42f5a89a125469442ed9a520f8469542578c161b34168418f95ca2b843a38ac2816b063c05a832b15420c9455b418f87222a6c05a41738ab631ea046d3430a32227202dce8b1c1500060468173031e000402d876f1cba328c0f78d8312b648c46dc8df880b7063c04681731cb6000402d8d830cfa02340b9818f19460094000823918121bbc6fc8113019644341918e5c80b702340b9818f194607bc72d80010bbe01b411882571b8e04341768e1f03f2084c4dd8931055a016c0cd425782e6063c0468d83000208c408f8469031e02340b980010bbe10f475c8e5d1946009404b812317e637e20c7c001031e095c2ef8457081200040c782570bbe181a12bc25d054a147a0cdcecf1609063e000819b031e19f20cdc00100420bd4046806d031e14dc0fc843d20de115c2ef84e3046225e451b863301323b3c280801b0372066c0cb82b9082e102c92384cd113a11d42518f7506021b6412b8c02882f10545118a41065e28ca17ac18f0702000214ec02508a247947948074831f000412e82a5053a105c0c7429d84ba0a9417a408d8a260004046829d1f3516ee77d8d468a2700042f88183011a147c2ef84570c52102611c85130f0616ec3878013002e020c6d8862d080a102425394308c53177c00085f10306023428f8607887a41bc99984e9087a08c451b8b91002e020c09880988a3f) (ReplayFast.packedGroup 6 0x64c0c8902f004247ac07c81950a3a14548fe84cd0c02105422d419580be1cf40008635032a1c7c1984195800239dc65a8e011b2a00945f9419180021cf40c9835100be064438781950e3e07042ae81d719f2213c4cc827d18f207bc53441d780be064c0c880010e7a0d440ca871f0e1e10d44cc825703ae2724306828104fa2bac3a88a690b723bc457782c3239616c212bc06d187a335c9708b3119d5075e02f948c8383000419841958e1e01b40008d2f032a157470092e11bae087c08480590f3a3a5c6ca41958e1e01b40ca8767043e1d0c1408a8a8323000439e819306a2017c0c8871f066226642aa8caf03de29a41428f050ea10646000873d03260d4402f8d2f1cee1fbc26a8191000239dc36e81c1241a38020e0c1950ece0efca468a8a832b000439e87511e0a29540f78cb483270974152805f086a1cf40008195046e40bc30a81930aba18d45e385e0832718442cb84350e7a24b40c989430a25065612e82a50002065438f81c1066207dc35481d683ef1cf457a874f0e962b341a48af28383065438f805f086a1cf4000833105da2144036821f03810656000805f18460974152819503af122c0d2c43524324d820cac05f000234bc73b87ef09aa0d1c0c8c23513a9027638f873d0989017e02f873d03220274068c0d10c1a225c2a6819d0d15034601089b7096a3a4a04ec19100021cf402f835101a210d404e857d0e1e0f4c0fc808512fa138c4a2903711321294192860d065d02760c880010e7a017c1a880d1032a075c38f89990aee000439e8351034a2b3404e81f9098a0e7c2d0894e83af06540c8805f0dba03442bb800104ae1b141dd41958322000439e805f06a21b740688559086a1c3c0ca871f1332131404e81a5033a068c3c18acd136a026c558835b1392097c1318a93129e075c177419580021f4c09281f900fe251448f81e9238204746884191800203442ac83310e3e05f600081f914aa07a40f78c9080bf00042ac817d0e3e0cc406884350e7a06440ca81f707a615f417c848b052a230c496880500be27c20fbc001052a10d439e818f0e723b1c36993b9125a0b3c160860f05f2017c89081f7065a16845228a650e9a299a0cac73d000206541e9808505f1065639e8001098a063c9dc8852832300042ac817d0e3e0cc439e8191004253ac5dc857c832300042ac817d0e3e0cc4068873d032213140428834832300042ac817d0e3e0cc439e84c5137e063a0bec0d10ab21cf40008033032205f40ca83d30afa122c17c808500420a548fe90fd1186165c1478e451d8e0ae419442f98e7a12543b7851e832b00042ac80d1032205f40ca85770e7a000414a818f2586267214ac4b7098213320cac0010ab203440c8817d068e08442bb825682fb1cf40c9817d07a506462ac84350e7a00040c88021047253ac5dc892d0c2215f43038a370a25064601980d1088600040ca8295032202140fc8415128a261c0f4841319210ad639e8ae30662064c39f834915c10a562ac80010aee05f20cac0d10ab21cf40ca857d0cf9065639e867a8323389c65586b71a49063e46181a50c1505f621a873d15c60cc40c9898d0e7e1c740c88ae10a761a344a184af0b2e0f92068c18f0ab21cf400080d10e3e0cc42be848b02fa143428d8c0500021cf41a88194838308ac4e4419580fa26620bec73d086a00040be873927724b0c4968ee5046e01f4149417d8e7a10d400084c513320d5446140d1831e034439e8001032a0d440be857d0a1a146c28b8c0503820a5415a807d1312247c050896c852b01f427141c180fa0a520bec559131a05f40e0873d11323bc455482ff091626c404f8ad882fb15644c685f103061cf40be81c18ea20a041428a8714aa0ad40e0417d8cba3c0c36e86a711321a2477887670cea2aa417f8ac30da226c455c831d1bee05f472941958002063c2218559086a1cf40ca857d05f20ea49dc892d092a08dc03e43a98e7a1564221819505f2230c21a860b06ab0a0499542f9891617c40c184350d4e129425684c10b2a165c26683e70f8a3c2c0098529058600cc07c8ec12692101c69241958e7a0cc40c9871d0a260be40ca83a886931a344a1859726c10c8604e8998831f063c38f855906410a5621a8f050ece0a5430684a486631cf4502432184ba1cf400083550e8e0d444cc8577013b0694566819d14021cf404e833106422ac455e869506911d1e0008355086a1cf426287470e721b4c1678ee50c1e3b04402845b082a171a3a3c999034a230a262c76f1132131425b8ab1136a027c56d43558e7a0d544c18194894b12dc26083e486df1cf400088c30e724b0c16782c103f60a4a0c9c73d0325063e115818e84af110c2ac8001253622920cac73d131a0a040c9ca030c0d063e06885590be2060c00081930aee10d439e892d068e1c24543898d20d216540c783b5056a3e8c438418f931a1cf40c786a711323c143e289512039064e00080d1205e10d439e892d068e1b741dd9069086a15641a3873d06de165c12b82d1032610ac3688194877734dc1d98d1a832b24f407c80f326f1064e39e8193032a1294271436f8e7a263483482d10da2472413b8273031e22644834347886a4caa068c0d1086a1cf40008235125a15642f88183068e1c3c9b1936b13d24dec2cb848b138e04d41b7807d0c150dbe35384ad0982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x335214ac8d311aa097c61a855b246a263441d88390aea30fc26a8295237e31142e98c3108ae053c367432d8ab63562192c4eb0866268a17ac193058600cc04280d108860bd4192828f120a467a192c0d103260b0c04282f5088610544c38413064a320a17ac44305ea0a3c192c55b233d0bd610e895901d2105411d825f05ea472c2ba82990e0e16344c680f906a61ddc2ad88ab19010bd62218fe902e7154c0b942c385ea0b0c19243298b22447a192cc4703ce01fc15942c385ea064c0688443058641847f4879d29023a8c9708c7120fe3172161c44305850bd60c980d1064a07e42bd83290066110c17a840b08c620ec7f9906103f2347c0f48efe864b03440c981f9064a0ca62458ad10476085c0f48a2c864b10542bd832503f207a45238a550aa6104c61f432583f244e48e08b0a8647080c65e4319823e20fa17cc6eb07650bd6221803305ea00cc2218553159e104c91c8c3a85eb329468f82c3843a1d7a14bc41318a9064e0c980d11d060a5c1618cb31bfe0bd472f82f91cea122c2ba846720024f046ea42f99cbe32cc01581e7004210dc06580410f261f1c33c8bfb277e0a9a17ac02121fa39d4065811305ea364a161c29703263a0c06882c31cbe15ec6598411089240043c88d9303e60be2161ccb3058608440fc8c1b183e105474984cd2076364c2c085831c3a171c74086bb08ae385478085de8587153407c81231b26350c6ea4297852e0b0a177c169124d0a5e0c9829719650b9e2bc813307860c6483a8ad0852f064c0688e83052e39d41738e5f1a5a085444d88110f2603e47f992e10532375423c806c85cf34b424592e123962b446ea858d00da228c23c42979a5a085465981e700aa1e747528d9300fe11440129501166a1e544728dd5028608f474085eb29f608ec23941a5824a247a0c9c1930a6e07e417780d1082a22dc9698e93099a40ec33286710b020c942e3857b0d7612a417c8a4f080e14cc298851914120e340d241938a6e07e4177817101a222dc14b819309f204c49698823091615dc8ea840b0b1a293417c86dd0ace4e642ff886d110622a443b82e70ba1064e29b81f9064a064c1768e5b185e01b47778322864b39e4617806d0e2e0c8e3758a66832707e429b857b05f230bc0368323091e064a191c06d089214dc0fc91fd099a1634777840b14ce1bac6578d8f241207cc3ef4321824248eca8643198af21c1ca7b42ff8cbe422217cc1f90a6e295217ac02522190bbe04188a085db16444d342e38dd6047c9f042c3810a228215ac1f1056707e44a242ab836207f214bc211043614142a642958baa235486141d789021e3a068c0d103ae3234140d2d51ad9075e06881d71982104c0f880331cd607e420a8a4683af098c0688033050207e40f48295082a3a4c2668a470b1a40ec20981d70b4e115c6178c9b04360acc5168205040218ea14acb7f194d098e03f8262850b00cc65384130066288469042818106098a13ec5812075098e0fc91a684bf105497a42578b22427a0fec21d03d245f20fbc21703ce30bc64d82ad03bb4f543f481cc83b330bc3dc87e32afa326a0ebcb2f18ae54ac66141c1a2863efa0cac24327c506462ea824308a641c476b85b90c4503460688e2b1cf639fc45b951f193607a42c881910af204c40fc8a5d0632064e15c87f2832339ec2c881e91936086c6fe839d04da1acc3fa418f88ae017602e8f7a81a3063c7398e2b1cf6064421b802101a2326c9d688830f721f8c15541919cf6080c695418f831e39f47398e2b1cf6064464d8eef03d2164452e82e3055a2aaa0c8c6dd1c56085c2c885ff10fe3a8c0c98dfd03223e746e992431b21063e73e8e731c5639ec0c78c9b0dd607a42c88a6715d207742d14191832238aa0c7ce7b1ce638ac0c78193985e0646695859103d2085c7d68e9d1ea21e7400581b1047a3a8c7bb8303061e42546e9418f9cf6164471581e9042e39cc6fe80d11a56045c9488e9d1ea21e7400581b1047a3a8c7bb830f060641046e940d19cf638ac0f4821703f202761168a2c80bf017c39e800101a21c7c04e8351034a097439e817d013a00041a880d10e3e0c842be409d80be10d439e8001013a0644036818f0e723b1c36993b90582183c890863906464ecc71441918e7a05f433d857c831f0274068871f00be0692079c4b7031d0276068817d0e7a15f40b8805f086a00042f8902f10a201b404e87391d8e1b4c9dc87330a821dbc36a82c10c1e0dbc890819d052e03cc17a409d8e7a15f404e818e81a31cf40be855100be000473b84d50322034436e8001291e34ba0c8c73d02fa000402f8e770afa064471781e90cf6017c03686e703f2299a0c8c05f000240bc42889651a5d05f602f873d000206440be81930e3e06541a881a583f214dc534419580021cf4198843503ee1ccc36a81a0832705f4000873d0322017c6108c231c5e064c2ae8e01091632d44c881a503e207e4036835114d20e7c3a28a450ece29920c9c0011c5e1cf415a870f00da0e7c5618cb503fa07c452a417d80021cf40c8805f02fa1c7c198862d0aaa18d40c98351038207640ca41c180021cf41a88435045e01b4657839f03e221540fe8a68832b1cf44ef82ec832718b41a384350e7a0004117806d073e21549dc8af50bca1d2c3078a3715e505f6000819100be1fbc0be41918002) (ReplayFast.packedGroup 6 0x48410c80590f4a1e8c7958ec902f118367a184210641182e10981e9055a1b7c13346078b2248220bcc12127aa537c0bc46018926050c2ed45e1888a35c2173c44305cd177e156811b0145174609383170b9b466470b45c7888e48dc26a85c31071064610e819100a9077610d82ad03d216440ee45b992e6422a2b3c6530002194229dc6f90c2914e623e930e879f15b40b0938f06260f3a0d1c197034627ca22fd3dd1eb610847ec845e8a3f111c2218cda896f1e9479587a6883f00cc6c243d187a23aea19cc4db011221cc8148509014a02a419c82df10161f048c8419183221e921dec44d0d450b9e2239478832735a40aa8db681a71d8402c40d18326027406880d31c5a0b9c010803321fa3892173ce2d1c6a323c5a58d6e81a7034404e81931c5a324c68780d31bda0ef404294091b7615d42459389096d034e0c9809d19260ef417380d30a3d0ef6068809d032638b471a91391a1d0e660a48bfb1f863aaa0c9c3bd03e6027464980d103260e64019802121fa4b4c6b3828f23ce41921cccd691bce15d42458c8908ce24546db4193813a0e640c98d6b03e637a431483bd01a2322c041802501960f1c07c863e83270ef4068809d03e60e6420f8539077a034420a8193099914e604185c6864f427c193883e883f00cc6b3828f17aa2f641bc80e51f3a239c6da840b1206133400190e6873307cc1de809d01a22f845ee8de71c5235a41bc806d083e387c6b4845109aa155c20a84cd08fa044c281911710ae001c727839908ae38ba1cccd690c5e1ecc3e78e91278d0de6228855709aa488c1bc88570baa432a1bcc14f09aa488c08c885710c23a9442390cb0fba42ec93280770a7e17640c4802f231e0de41cc441f829e0134224855709aa44643d587af10b24eec43392230a7e01b41d78f9d0ce636da0f9c3bd013a324c0f980d0875345c441d88bd10b2154c26a8507083e03e423e854d23fa08448054327842245920f9c02103e615ec19383a921fa322c201d2d51ad50ea622180331c420d5624592d306aa47f2193c1f30aa60c9c1d484028a1b19bc7de4403989a013420a84cd1d26154c26a857b0a1a32441b781f9207629542d385bf15bd0c9e0f989cf00660c9a0f9cc2f03e5029e2c882ad014e1f320f9c57b191235a422881f325c24b4c6db840b02aa14dc12c41f39ad2100c20584151c3e039471486eb08a232240fc8537200216443c881f314b23bbc529440381ca38a437584d5191235a401284511d2613342c6847d091e047c284885f10ae3cac752887d00e601d46db8143047a11a409182110bfa174c15c9353055a1c621dec09d0a76159c1de8085186e00cc12f8d06877b159c068853b0a72027464980850b72173438385750866122c20a90fd2396435400994770856101420185cb09460ff43bd83bd01ad17362e3841512824bd464545c7882a4bd463945b980660214147855b281236d42e385b91c41171e4a0828e8b7315d4096810f1239168e6f7922e8acf034429d8539013a324c173856705ce342c2bd855328f50b9e03f82e68acf0274068853b2272429c645454184464ae229dc09d01a2342429d8c891bce34546b4453b813a14e464980d11a12322403f8d69004a14ec1738e288a7715ec22883c32a0236dc09281ab02862bda29cc09d01ca088428fc23b00fe256228cc6ab080d11ce0f784728a2f10448cb451389aa154c190450d91f6212a0c8c89303211416905923d1375138e7e685390b8512be2578f5c898b164490b44c1a4061e748ef44b781a61732257ca6d0c3112b60128f44868f00cc66a432f8826409a131c3470b85092e2288bba834b04740d2419388fa0cba04ec24b013a064c0198ca924fe3622125c263004243f412544a5804a079c7978370849703440c9809d0496098c20a84a5099a11f404183c7130e263407c81f9097220fc4a2890b007e32ea125c09d0326034412584150af607e40f48a55148e154c14b92d5197512962a9855b1c0d0eee10c80548753104c1b7c4150af62b3a14ac3c9082e06aa125ccc924fe36a204ec29503260344125809d0042208c1b7828f246a00cc41d8841117a1f8479b83a907674a34a8e8c94875348d44208f370ab600840fc81f114aa489c946857519410dbe2c68437088604c42a6821103f200cc1b78465213e20ec45e85ff0dba0ea46568cab0af23c521d4c03303e229542bc92d51b190dbe221855125a60d56098854d0422102c1ef84631faa0d22161cc2f192902760688193052a092c0fc803305860a3c2ad92351076216445e8355194a4b4410b81e9013a32521aac28f246a20f478d83548587064c01980d1052a092c617836f0aa648dc41d8859117a1f8419885a1192a085c1618af886df00cc5d2435583e2104c936424b852a008487e824a869347f48078524868f2b1429c8fcc84970a540c980d10496020c1e380f9082a3a4c266869708fa20fc1a482b9068d0d268678169125e1c946ae8c551df6352a125c29501a2092c0c942db84364fd2125cc2f082a3a4c266858d0d2e11f415c83470aa6092c37593d51e8e0b6a125c1f90b42092c650434783f247045238a39082652fa198d3d50dda3fb2197c113107d0bd669385791a3d0b0e2c892ec852b064c06882c305ea00cc0428295188e097c69342958066021414a828f187648d441c8ea525f6)) (q (ReplayFast.packedGroup 6 0x17c06441af86be0bc40d7468d886a4842238ccef19fe3bec69d405f8da21114152805f25aa11c43918233219e153407c868d0e96158493a883b1086216445e87dd082a3a4c266858d08fa52dc41f9317272e354c2698d4d0ade505c755474b8c36105474984cd08fa20fc36f8d5e8d1b1a346b0846f082a52443a5447180be23d42388021086e13e409d90f888e30a94368805f25aa23d42228021086e43e407c8415099a1aac23e883f1abe326c2b0847124e91d3630b86130c9223623a5c83f1abd1b7e20a86df226911c6065946886df00842f28ecf086e1154825910b09da1bf400d81b907c219d202fc6d100be0dbc238450d8282248a238c07d082a13e467b81410a190dbe02f86d1088a186c152836f08e21d0e919854505811cd60dc820888e34b54669861b082615143a18cda86df017c36884450c360a9423892d519ba334c209854519b6154c26a811f100e3384324836e8c73410ca3b85ad882a401a238c05f0da20a9430d85450c721114160c9f91935017e02f82c125aa1a3466742d3824a4e3202fc05f0baa1b4430d82a5082a151416092d519b6104c113855322e211c4670857b11ee0b4a2a2c41508aa44d424f85712042491c00980391d8216b41f48669084e404c2a281650e6a50848a68f4c88e32104449883b117a21642ea9099296e1e7c23e858d047a11c202fc6d10c3613e4152841505821d2c21a846f25aa2cfc66d81ef08261794a3891fb1b661ce4670805f0e3e09d4525474ba5aa3372237c435082a11ba3a3c12524a11d0e8b8883b117a4eaa0fdc6bb03f51b4616086d100664b5447a8cd48e4701ec64e4719851e1c2e209916a8d9f535445f46cd8aa61a2e22292388cdf4b546a34653844a183231dc6e30251147e00d943c8a1f10dc3669427098b3bbc8fe40c9a5aa0322237c455248e1b221bbc10b2005056e22c82e1082a491a056c025088e104c93e91db107620e48c3924b1fe63a940f1919500e60ddc056815a85a7154c8b888f90cdd032616980c9054a00cc26286e908de337c6d380330dd2104c21a8b9d0d92143a237c00119ba104c0008b9905c211bc6d044c5898a429c66f450f88de368a190c2250641131685384c48997157c37187f0898b00cc1528cd5167e105420982e10a3e118c420883d0f0e3c6c4d08457004610142cd81ef0f190b8620a8e1508ae15c424f90210a1e169c8a682e109950b4e064807d05a61314012867b0c76340432990228c7700041478415082633fc1478025088e13e408e8e3108de42b448c85511c1a050c7908138898b1b3c262862d19bd13162b080330dd2000466e91551fe620ec000841508264f448b889851b5215bc6d042d3a5aa0b4a22fcd7b20450b4e064863b08be337c6b182d32329117e064863b08be46543d28f2b0446131222fc07d199e117c669868b22f616440f7883b0fc250fa345c21104a250f40db917b267e20ec32388592976338231dc63b19be18b46b1463b8c7633343168c5e8c7713e4345831b08be355c02982250c75117e3758ccf0ac2117a345c4f90e161a2c6fa8d568e171c2c345863b00a51c2e111868b9bea334a286c4131231032647a80c885ff115c21b84151d26133492382ff0d2e40ec1ee850c8193032496a868a8ddb105489a8e930dbf408401c8ec08d171a2c6b180331b1615840658415099a11f4369d3970f7e42d2345c68b0da30c24147468b820e0a941848b7b082a104c266847d07ba43346af43dd882a133474984372042544c5e443579d262f24266430981961a2c8bd40c9854a03241848c5f0cf635440008d4e86130f74147837306ae032c18486e887bb48ac21b83dd0cf61b44369811f1c262f3c36f46e99b1600046c446df8d92105470784cd08265482369d22b086e00041538bcb023e105474984cd08fa1a5c2438413219a431c70643dd87ba1b3e6b080011ac50f760898021086e104c1ee8da7173a1b2420a8da32a424fe21eec43700022e6420a8e93099a11f434b8487219a431c6d040c98192317c08983dc8d5310dc36740c9a45610dc354828f0da21bac08f80c90da503ae114925d012e03ac7bd40c9804a111c20991db08c6461c925812903a220e40648ea500e60ddc0ad46d38d9e358a368cdf70d9f08a42f5925d012e03ac7ef46a9a45610dc15283570d521a9c0658d751c8a009478887228d531a9c35446b38226528ca5946a9819648ac21b84151d26133434b84870d5200947888c9b0d5713c422a9247221d1aa66bf8b831f7a08a479e80968d4f15848bd86a39076216445e92d087bb00cc2b080cb07ba0c246a343dd8196104c8bd883b107a1edc78d841529222ffa1edc5d509b61114917884b107620e41ee83db10b240b42838a3d0dd21b8432c468d88ee22fa345c83d1e364362344c22111bd19f626a90ca8cf7104c8bc466fa37e20ea332c125044e494222fc2210232117a32fc12126aa1ae232ec22b2391194e9db87a08c7f405c7f9883b0f4a3cac2c8921724e918ee3d28f2b098b13143af445f8826117a31cc1212a0a014a316d15505a73fcc93c42c1aa0a408a12dc967045e1794024830f041a00740db81b904b64cbc16982c10712466ca0c84270e161f0c30b4629a75a090c44487fb07f1184608c8557029e3eec95643eb8bfe17ec2c684211f260faa19bc433066d183e2a98de482f3) (q (ReplayFast.packedGroup 6 0x10dc1d690cf051e325409490a3194d04a608c863b06f1038e01980e3016a32ac6288c6511d601ec1b98129195248bc5db883b051e216439181d5192904a68178bb7051d038e05a82a500660eb41b9828f219e32ac64a80e319521a8c91740e3875a0a3c62890cf06e61ea441d88391086216440787dd0192329c11b8c9502322c7c01085e529963b3c2ca82b9055a038c65683a127061b9c19e814306064ef410640e38c9215bc55440c99d4a032205ac0b501c600cc61d8c510252157c2a984b7195904a622389fd18c9038e01980b501c6157c1b9855317ed038e05a812901c512de5c98ca682530004654865317bd02d615280b501c60d5c0948033040632a21abc033195504a60719371086a00cc58f8c65021648e42af8553195a329c0298ff3107608ac2f294b123f616548bf840b0252199c1b941298bca40e482187ea816b4dc407180b506e648e205ac0b5006632ac0948ca924664a0c64a4129806632ac8118ff31076206465687a50fce10d43249283045652c464a858d0b56289c8bf40e3806630ea05ad371006630ec4fc8ca68073017c152803901c604a405a42c1828a102c43984cd1d4612fa094c00109f21aa417f40ff886e03aa05acc5b088e02d407f8c9f0e46433c6408bb718dd03fe47a8c810ac21a8c93a40b598b6111c663902f19022edc93a8c6f1076433c42c84370bca2ef405a40e3854a00e4160812901c601f407f8357096e13bc31f8c4a89df111c6fa8251287a089c0db933f0c8e072455644b79bea19921abc0ff18b6447464040ff858231146188c35176e12da071c2a500720b0409480e301fe13bc62c8dad06ad13be0ad84ef1b5a37d46359375044e4974281c30304460382277c15b198248dc41c94871bea31b207fc0ff18b5038e15280390582311461880e302b63102071c4d5246e20ec41c87c71d4a089c6fa925d18660c0c0aa80e2896f37d461942c182520b0425b8c39189e447463a44b7896e13bc2818f43044a106c98085130c1a31f45c981c88a073164223875689df316c6638c81088e089446f44b79862310c61a84470d110b0609482c11862313c62c82250a260d5e0ad8c5685830b040adc15b0a890b062238357058230e21abc357024213bc11286eb096e0162277c9f919810d5e62182f9188104a60008c5b188a111c0948f1f190104a600080ff81fe111c4fc40ff8a8a330a01cc03901fe1c8c11990cf0a9a03e409441a3804644d2094c129054a115421b841520423a4c26692470b02442c8214129a6ea0aec222846510762164273850281ff00e422282a5034603fc09488f506ae199434a86aa86af15842e68b0f082a408427783568d2b119441d8859117a1a52355cc4f18ea2edc63146658cca316234ad2d10d29199663f8bb718d904a601c82a5034604a407f45cd88aa15440e48f6906c61054810872906ad04a621b82a5082a1aac26640ff8b9a03fc6278c5718923164375810d025103fe2e688f50576111427c8465107620e442c86652a7a03fc63a869583aa317a332c2bb26ea13e4281850708fa13342058ff70dd6538463a8f45193517361d682bb088a13e4232883b10b21054266847d0a1631d4a168113262d142e08f883f0a161bac66041a388de00848f5902f09f204ec81782bb088a119441d8859016b40bc15d802123d603e411b87db086e532c2cb82b9082a16b4266847d107e142c64d86dd016a2ccc18b8bf0816b472413b80b48193053c064867c80730a940d1803887eb165c2ca801728ee1bcc33a435f882a0fd20d1c35f03461a2c2b0820318fd068e23781a286bf068c30d85448347068c15d868a835f04941df8227061e0b4c1af86950b99068e0d181af0cca1d2a179c30312ed06be0d18125077e186c27c8227061e4944169835f152a1a5415b82f30d161544a4081af04f61de22d1c5a318b11d2e2228203155a1d0e2a98cc08ccb111421a85e523f64dbc55645cd8e2217bc2e643f58bca0c3c241820d085606e41fa403998620a940d1861b0e86310c2ea8665188200e46198bb70a8a30d201cc2a5034630c41528743188617543328c4108aa186c113830f082a44d481092570072161c1064665809a2a9491b800710723d147528c351452131c619823d0cc91d0e21a874308de31023a1c4450aa6135491b8839108e17948fd8c47236a1c7c619853f0286053c7218c348d9305149e441a38d92068c222861b0e8648e43b7855324661e0a3a1c4450c3627e42a287671935068e3a18c390e96310c61c84f901ea30cc26d91c3188e192421a861b29621b7c20a857b055a068c62047438e861b2603e84f919ee050436484450e9e1d5c9198f1f18e91d5e78f8c7e8e9f247c32481c924711b2627c8cf700fa050461a8561123a247c61c8aff09f21b2462186eb12461da438b46c9886a1924364857c8e87111430d87570e861d3a3c1c54519351d3e22287830e9e27e46b98c9a8f07186c3b7d0231fe620ec91b854519811d3e3a78767886a13e42229239055a087ca408649296208ac3b0c5972a511d5e61c811f0eae310c37581291ae631023abcc39023e186c20a85451882135415691c3188e19242bd81a38aa620fc4c68aa908fa068c7b6474f88aa559a3a5c6eb0baa111430d8c31186604342a28c4102aa52b4a8d46d1888a4d22178c5e528fd032645c91f280bf) (ReplayFast.packedGroup 6 0x461441c8ea5166a055c925826111e614bc55f4181891643f420a91cb0aee51dc05a40f18d5a146205fc1330aee132405f900517ad0306275812d261a03c48a7838502da0b5c06086fb0b02101a077c617268e0f8484340b58b2a165c2458435099245dc71f405b80b603bc05a818103fe01f419684330502154424590fd082a472c0098017061a3bb439d82a30c964bd2151c70707821dd486a85cb085610120ffc1ff02660a042a89385091643f420a91cb099240140098bd7287107fe6cd8e871d4237720c0ccef1a6a337469d87f91d4a20e423881331a76104c9bb82991a8102d611382e7086a17948fd80b5030207fcab0870f054615441b280f900a63fcc41d84630816122c2648dbd0a410d9621a85270a4a10ac6de83df248d0a8e21a934901f2122c2948ba11b7907fe31a8b5d2691060621a85e523f6462417382810c620a8a05ac4350bca47ec05a956123120d9424590fd082a005ca3b90670de638fc11e8b3f16d62d0c5b285b916e502d605a8d330ab234e2077c22703fe03bc0c0832d1eba18649298389017702ec0b6432d9b363a1c2568e0683034b84113812524a208f417381811b3503be187822705ce10d4aaf85e528e247ec106801d002e06e4767825f0c6a4d2407c90bf01de0b5c82e425f861e1794106801b06be120c21583e083ff07fc69a8619002a43f20ffc2272abe2d841af832c80b70b9c02d825f08be07fc1ea82a283ff10d411585e501ca07fa22fc471086a08ac2f2832d01cb122c87e8137002e03921d4c72516690cb619680b484bf016c12f82e729b60e1e081805286f319241c341ff85ce536c0ff428185ce2ab212fc37904be33bc1538cdd166234ea12fc551086a08ac2f282810916097c87e40478112041415680468503345c20a828086f30de46778cdd1a761fe475288391efd0de621a822b0bca02d424590fd0aee097e00b94850dfa1482072d039290a4e2a02dc2e701ca01f412f837900b6481c151405b8aa210d4115805b09d63fbc4e5821f12b2122c8e5860513f5016e274805b19ee1924a4b437985ce4d2490382e708ca20ec7f9805504224d2407c843503fe13ac24590fd0122472c2948015002e165c2ca86f70e3649a4a30867483ff1afc0ff425f84be0cb427583651fde4e9467f4365aac633f42ac8d02865b0cb4699425f84be33fc66e84ad1a75097e11585e5016a122c87e8091082a472c009801720ce08343468317080e1ab471f40e581ca097c97093731a6a5224151425f84be4b8420a937305024d2c93b433d8c921d84a5842819a66104c2ac82ad03de34e43248aa7247a291a072c0e504bf4b840ffd2d51af103969709373143202d666c8413004a497a02fc5e504561d3201cc03900be02d407281ff16260a9401983dd190d07fe6468553189a111c232883b0f8e07fc4198c6083ff00046268447191a154c232883b10b200cc6438c8d0aa61054266847d0a164f6a072c05f007202d461b80e518c2042c62681ff0066321c63082a506f107fe6468e972a69039661b8001191e313422381ff04be31cc2b0865306ca039212fc001186e07fc64784f9113e30b42658c9283ff31342238280816b00e402f825f19220cf46468c4d054a00cc64383a90066321c648833d191a1114234821103fe323c05a8c73219e237c07241ff8066321c22a8b1303fd0cf619e8c8f09aa154c626804d109648bc003883b107222f47528a2918c23e74aa4433d804255fc0728c4d246e20e443e838118c1097e01c805f186e324422282a5189a00cc643825f191e48cc072833d06ca0ea66308379976e056c6394365a5063c7c639433d888a0a064fc8c8c84bf313412f8c8d067a31cc1408bb718c10a0621a8280867b00cc643825f191a0b06152815a850300cc7618c8684bf1b346484205a5060a3a02fc05f007200cc5f541ff854a04a20f9c5670c561aec95e41ed87861bd41b241298042026411885e51f323b3c79e40b3886a178c83981fe80bf00e402f812900024b546b780b30106355444b86a7133502ce00092d51ade017c0f68d45054a104c61780e5021a1bac05982c083db048c0008d6f09f23e7407281ed0dd635b444f85670e2e047c4ff41ed81ca1bac20983a8825300e402f81290106225c10892d51ae235542b081ed1ade37ac84f41ed80be075604192dc825300e4094805f054a4b540ea81ed1a8a056c0278d6d1ae235bc2ea864d01a2104c39e86e30e3e534c47f835111f907b66b78d7108d2084405a94430c9a07ca0eac05f00420a94a7583811a8a07540568d6c83ab0084a7580e5021a104c273860e816b048c21b8bbd040a3ec2056c23106dd017e02f80ad08be18b46aa40ad99a219ec67a405f854a017c05a81ed03aa02b416041d583aa07b6221855303da097c22f81ed99a233940f687f8816b017c05a82a502b60a0205ac0b50aa604a496a825f93fa351205accd1224a339202fc05f016902b630d81710159017e02f800108be429c6b740b580fe02d4326825e8583056c6b641d5854a056c6864129888e178205ac4350bca2ef4140805f0cbe096c072405fa5aa334201cc05f007202d2071c103293a31b205ac0b501c600cc628812918ca136c0ea8c950e460a3c1b991ad02020b020eac4db000232a4114925d16fa0c0c1478373248a46847c0412998a200046548b1d1632)))) (q (q (ReplayFast.packedGroup 6 0x5145ca8c4102d223348f14297854a0a5c15e92e118de040c842879d1d2e0c8e5ca8cc2857b0af497085f10866038c20a90fd0916472c009858d017e525402988ab0f3a089474b8c9a857b17c4219845509ca15b47e48f6909121484871869d0816535a14bc2a525c22e546208c450baa10cc6198089082a43f424591cb002602fc61c8221020a3a647d38890818330fc14b8c55064603040008cbb1bea088ca1192b90816056c15e432398f6000465d8223257205cc2b28cb9172632fa15ec34729010a5e62a8c3f052e32ec65e82bd00fa30fc63d810f116232fc32484350bca47eca4b42bd886a32f42228b2d0456179415e8bbd06be3264967821f055a4d2419e9480857b31a408190850f3a3a5c2378cb8852f0c8c61f40c198d2040c842879d1d2e056c65c405b8072016c06082bd052e107c771828f0066008411485eb25122d3c2dd8d8685ab1a44160ceed0e250af602d80c1054a1ff412ac43708ae000407582fe840b0ae42488f8c8183016c01c8255054a10dc01082c125a63b8c8ae840b17ea208c147858d00660b540608d89170e531c1028d8c8183208c060802122ba122c21b8c2b09d604ac7248529057a19a487140c19dc60a3c01992d3081624540658dcb17560304a6385651b9d0b56147803325a6102c16a8d8b061b0884a2542d580664b4c205848b004a409c3678e6d0ad2119c48a8dcc8583107c14bc8f50e31095602d8039054a0952143c12b09d6024421d8455093e15a45de91931ed236fc64b42818876115424f84e51ed622cc140843111760e34a09816705aa161a12ac02121fa09541438d9b205e11bc6ae8297061a3662143c415086e008487e83e7091e23d4160922b065e3a4c15c86df095a3a1c64d8287087d0cbe7038df3087e0ae4143c41303de0ab4553828714650b06012802121fa0b0448a8ddd08de0cbc6ed42c1804243f47038c5f08de47ac0448e0501f23d5212ac4151d26163421b802107ce11f487e92d51b3a09546ae80cb0582352c9158d790222088415690ed1e9202aa160d0fd1df61b7c6cc4255875a1c8c6a58d7901123fc4977417582560e8c38d405b858200cc02d800100720a9412a838506660a3c1ea80330002111c01283650826515c53f93e9204e05d47388e6b2292471a199c3850866095403e800108ae10548e590fd1dda004c00b84050b4e172c2cc90e30cee1a6430d82511ef650f47bb84eb20d604dc74a837b02060da448b891312462494301833302dd0e1600092d5071109561c28255071e000401983d5a14e36221c7c2550066000484d822325c2372c2f58b4f1d4239aa12ad2e10aee000422b8415239643f470a92471dda004c202889d0b4e172c25190e3099e3f2c8ea80d5229a0bec0cc842f09a606340cb825304aa4a54145862b042212ec1c78303213650ca1c2c03300020e146c283651ccd0e1600083850713366c14b8a20870b056c000844706ca3a1c209909b03de087c12c82a702aa37d46ee43658446426a1a3c457248e385432383cb0af61ddc196ced110ea3eac3ac94470e4e0b268a6952c858300e402d82c105920cb4147803319aa00948b7832f1a410cb6160916f068e4b8424580331a4233a43fc8ea5107202247aa81051a262b445e98d2685930b041648b9525aa333c66d8413061b11dc96f42c9854a115c16080010c3643f420a91cb0aee004c70a9247080a3bb42d385cb21c6133c8ea8199229a0bec0cb9295201218ac2048ce116e22db42098d6485834b5466c42a38c9215d44ca42858e06192417842818ad24812130c39124c5081623b93e8818347d486c405b8072016c14080c125aa08141a380331b1200cc6c58445117e1d7c41d821f1fe635d4029955f267a36aa102d2d504c200cc6c58033088a22fc3af883b044a3fcc6ba80531e620814081428180b600e4152828125aa2e542378d9a85030a041528285172a36740ad8d5d052e496a142cb95004a111c1408285202e1e747f98ea5107601cc0a182c11c124404a578ddf28a63a3a142c41329ad0a061408b9519b10a061528b9502b61c2c67d41ff82c24e3a02dc039054a016c0608261006607fc14082031b150a06142802505023d141474281a5c200cc33789a50ff107fe13080330182116c96a8d8b1b120b245c38211043e07fc6ba4261a5aa0d1a0ffc70f169903060198b7480b700e4152805b05ce232406040bb9eba186412780ba81830a940ff843305ce122c87e84152396005400994770b1a4b5466f8cdb0baa09846678efb243e333411080c119a509862ea84152396163487e8013091610cc97080bf199a334c11090ed10fe220c9ae87e3001e52aa0ffc2e704c2105446485f105ce336469b8d33004a3d1467d81ff1a7215644bf81af19d907fe0128d371a663d1467d83bf0baa1cf40ff4261882a098414082a31af236743eb8808854709842f882e7054601f431a857d0c962632151c5f10c96104c012918524924da411e81df04220894a4189cb159d0a0613082811af236741128297280d0a0613082e70826118c8c39369107620e4a2b80c7044a3fcc7528df31936014c59a83cb0af603e4a07426185ce345c66c8d371a6617541308d390ab21b9438f84651076210445e889310d217dc31085b50ea509860128f4519f6175439e83cb03ff15ec20980251e8a01345ad8b5f08c6) (q (ReplayFast.packedGroup 6 0x60c01c825d015a0b9c010957f050e31548e08cbd1972326412182130462449c234815518d10a1e01c825d004255fc118809908d203e420a8e93099a163423e883f193631ac04487ba84fb07a413e40ad80720974010957f087a17945de80ac8193000404f8183007211bc143817306be03241a3435f86be00e2064c001067a20e43458c31186a0324620434798aa25c461f42878306027c2378001007209741a3800100720a1c2a98cc318ae40646204287800200e4143835f98b625c4622428780721a2c6188c4104860a1c0f48c39042609f21a3cc55187e47049818cbc867b11949178333888e316a18cc4a9080d09f67b7922e813f0c3401090fd061a027c01c827d082a49fc010843707ce11f401c825d03f207c418c8413054e24ec617808284fb0c340108437013e10548108e9304fa0f9a18ccd9b0632368204fc30d0306027c0cecb090071027e01c81f104ba08c42f288970a9a0084234808301f206740cb957f06de493c01c825d03f207c4209800105ce3b3c15c8333013e35e415682130335027e3078553146a027c4d543338ec6326a15ac25d05690cbe83e81cc8657104c962430d8072097427a42bb8ac2156c6cc419590f24084011859b1d7644240ca42938032008c8628f728393442403a417382e60aec65c417fa6ce07240bf4287a46e20e475282431f9a4b044b542858bca436a140c7431975095e223844318ad0936884888083ff419c13d882082c307fc1898ba3003a15b40b093d7024e139491f9067049a453416c83c52575095632680d08253192438194c50aea18549bd87730a42160c22040b388720a1202dc49f0a9d00e6059805b0072322c094802104a904a602d80b3186e313409480b300b600046478039191600cc64384570866405c3ce8ea3172a3dec64684eb20fe3182094c05b016604a46484255806643f4643412980b602cc0198c87189a30dc01c8c8b054a04a46468203191e09542ad818118e50956223805b016600e4645934925722424362412980b602cc0198c8700722e54645409388aa43a4098809281c700845dc85e5046204a47998ecf23ee1bf2059c05b01c602cc96a80330ffa359a102c455025202b2071c05b00fe4b540198de11acd0306099931c8167016c01c840281270a1c140405b80b600e404980b30182038c01988230b1a00046548ee3051e00848ae8c950222081411082ad102a32b432389dc81c70a9401988230b1a3b8c147802122ba2c7c6288c9501c630ac8f58c6501f2051496994c7081632b42b293e907421fda071ccab192a32a4969840b0619030601c805b012602cc15280c101c60a3c2198033163e30ec6288447021e4d242ad8565194e32b43238b9e81c700cc00080d5187631448b78ca7044642449708c64818300e402d809301660a941ab80c1051e00cc61d80e301aa095463284eb2abe3fbc64a8a23195909560198b1f01fa22c4a638cac81c700cc6288c3b0baa00cc11194d7202e4ae420587a50ab63cac90d8ca681830d5c15280c10066038a078d33d1681038e06a822b06f230ec628918925c208ac2198c95292a087c36882ad28464df420586ef09160ae434e930f14f216547e040d5806632a2060c3570baa00cc8c58c3a816700cc652409380b600e415280c1004243f412a88f5165a008421b8c55012632ec20a846f0b5a32e40598bf11d26165c01091eb046e10fc06a922b062e326415c91c9055a09dc13d8a9f065629e206ac0f9165a31a409d8089283e36ca049cc7b18aa32f401085f1082a3a4c26686df207632e42c081731e8a03540118c992036101c867809281ab088412b40c180b600e415280e30002030406a80f10526316462590171fe620ec91a8b9518ad0a4e2238457000210cc1498c7f1e62105487e848b23962e543ce8ff300263304423883b113a10142ad814f295e124c2d3853d1992438c26990d48527000422b8433082a43f424591cb0026005c20285a721c615042a889fb0a4a50f409b40f19862111c61a84570866105487e8b950026310444e855b09264e44aae40d58002030406a8c3118b243f45ca92e1002e315c624822309be518c07040d588ae00040608433088e03c420a90fd0916472c5ca857725c23854923801328ee02fca4a889d080a128c2d385cb07fa438c06a914d05f6149412983b5032e4a54149862b269212ec4e58cc9198a13046384297a3ee50f2078c457000210cc20a90fd0916472c5ca857725c2004ca3b80bf188230cc44e84051872022425185cb07fa0ab408280c72555038e152803900b60304071829701e230c462d8b031896043c45894c718b90a5e0c080f198622e540788c5b1896315c2ad85a281e343f400984152396122c21992e1017e525462d949d18b10396112942881c70a9402d803901820a5c071832f088e10cc20a90fd0916472c5ca8013002e51dc078833304561794072433398fe49ac660432f98862bfc219822b0bca105487e848b2396005ca3b80e59c7e0834379831701c9038e0718181198d038e1978433082a43f424591cb172a4b840c08013017e038c6608681054d0cbe0c08c42857b02240aa80dd10d646d214bc2a500b600e40608297057a111c1018c81021e4d242ad8322857b31142ea8297186a0af487e91cb172a00542c68c410c32487c1108c38857b30d403e84471866) (ReplayFast.packedGroup 6 0x264232883b108220e445e87e11e6e211c7bd81f909a613ac10b951d0b2207a461985ff039a09b4133894502aa1a0c1b685670a7e1cf40b742a783b203540648c41186200e412e8257013217c462282a7067a0aee2ac8254854f210441c889303c90a6e0ec80c901aa310404c829b05f230e214dc31b03b20354064803904ba30c462085530132171c62292371072210479b883b117a115c03f81f9042e16440f485f30bfe09b4133893f128a311c3b689471dfa09f620a8e4e81ab008487e80d484c7547464d41e59d4a098a06ac0d508ae10dc01080c9013200e412e85f103ca15440b994810e7a10542d680d11d26133470a924700761a5c14082b9207607e417f85a7024617a48ee84ab09520ee40d48301082d079613e80d50192095c01c825d0132119441d8841117a1f8479b828103ca547464c41e5813200e423288411e6e20ec45e883908ae10dc01080c904ba17c40568c9b162e2c5410b81f90b4216440f2826704da17fc65084150b5a0bfc74984cd1c9e1a5c63a8efd0bd215ec2548a5684fb032412b803904ba315c62a8553015a0a0462740d58192026401c825d04fa1054749858d01aa0a0414d8cbd16520b6c64c429b819200e404c8553165e330ca918c9a81ab032462d8c5701aa315213ec0c904ae00e412e80990be21194420883911263a9413e8281053632e465e84e325650a6e0648099007202b464d85c7193d0a06617897484fb032462d8c5718aa105406a41d9972a03240ec8c31088e2bec01c8099187e0a04232883b1072216445e8ea504fa105443c815b0036008c61a84c7176e4e9c11e8c3318720a1e1878f7684fb07640648c3f04fa0a0606481d915f615840ad8c3484fb07640648c45186200e419e88391d4a068c75d41d98dda10dc22a955b0dda02642f881d9086e1bb485180990be203a417f41d9882a40840ad8e930b4e19842cc4147832a2c02027c4450baa013c14d83db028e22ba064c099214e032401c81d9006649fc66a41d981920c32079c645058a3e82064c41301e600840648039013217c4946805703b103ce01c927f04fa104c0648039013217c40798c2f096509f606480330cae032401983091b090676276875c8193008487e81f7082600e40f880c9013217c413e825d03f2115c20a8e93099a0674841903b007628cc2c082ff0802048c25589c1013626a213ec03904ba07e420981f1010637120fbcc2f007209744ba41d988c603ce41e8f1b10761f840f882170651032606480f28343086ca2540f3807202640d085d5117e20ec45e80f2834300cc96a8d8a81e7085c74c40c98ffa008421b841507ce0fa424786df013217c401c825d0c9a034439e843700420fa41f381f903e20ad477680c901061ccc388855901e629520cec25d1ec50356266847d1d26163404c8553064d0326749858d086e008401c80990192035410b81e721da1e2444181d91b3103560fb8e8881930b9c266847d1d26163401c825d0132020c44b83c7042203e406490ed213e21fc75288e50576357a064c0991d12383c2b090dc815b026401c84651076027e42c88bd0661026604f80ad01aa00cc04f80ad0192008401c8001195610d412e8231013203e4628957f08d2090c64a8c650307022430540c9815a027c61d8435163e000465581830072418410a87a50f42501c3f387b9081617940f48f51047a36cc64a872f20fa4822056c0390066027c0648039013e02b42098033102e36220c0c021086e55f2056c181033a02b20c0c0390066027c06484130072027c056844508720004019818304ba0a040c085970b2a0684989955f0ca24c645a88d2119d21f149578efb051d068604f80ad030216542cb8281007207c421c84f90066060c13e8b511a2634843e2821309ee34641478d2705ea1c0c0d04181807255840c04281807209740fc81f1000201fc0c082b51276558432883df217909f6222825d15a5060640b8445006609745698cd4815b00cc04f80ad25aa1ba2056c0ad013e00e40f880330302104c1828d84830300e40f8809f004200e412e957f087a104c019924b22fe23146ba40ad807200cc04f80ad019349fc37440ad80720cac22280390066027c35b8cd4813f03243fe80ad013e310c0648039015a027c62c90610f3a3fcc751883b0302330491a8c7f25c241fc6364181972a032604f80ad0192008421b8cbb007206046609237107607a413e8679054d09f6056809f197603246178f9d0cc90606056809f0302331c0648b3703060f720c0c0c9015a027c65d8c5900720974121818119820a049608c6d08d2084413e4181815a00e430d818304ba07e432681e9128a056c04140c9815a027c6218cbb18b2111c01c8b37030641847f9883b0192331c4b8927505020b8463f40c99fe620ec3ce8ea5015a027c01c8c591d7648bc0119135050102b6056819d0306027c056841d007200040648c45198641847f9883b000248d40c08c808193060c04f80ad00720324000825d03f20d7c989822f2abe194438780390486107412e807f08720a1c1a38aff186636f40f48155255e0bba1afc03904ba07e406480390486097403f8347187207a410982671262251449983710fea182410080050fc243bc23a4347a03200e2143c0391ea23102064c001083a0b9c01c8c5718623fa42ad8181189502b60648001013e))) (q (ReplayFast.packedGroup 6 0x1c941b24553843e1afc3d287a10fce1ee42a7cb3d20fa15168a185de8a8308ac2ee43cd84060eca1bed32f06fa0f3229fc02503ce41e229ec29b122a0be229bc14f064503560a2808901a914be1f08915065507061218f1322123e0a0c9c221038100ce01981928a0300cc2804529806614da28cc0330b39144e019935a8a1700cc36144ff8066279a27bc033110d13d601989ee89df00cca1a44ed80664d7a274c0331761138e0198bac899f00cc59044cb80662c8a264c0331839131e0198e80898700cc59344bf80662eca25dc033183d12de0198c1280db00cc03644b380662d52256c03316a512560198d2e892300cc5ab4489806634b2241c033182911de0198c0a88eb00cc700447180663082232c0331719118e0198c1888bf00cc603444780662f02222c0331789110e0198c3c888300cc67c441f806633aa209c0331a6110260198c22880700cc60b440180662f1a1fec033171d0f860198cb287b700cc72f43d5806639ea1dac0331d050ece0198dfe875f00cc71643a3806638ba1c7c0331c510e360198be0871300cc5ee438580662f8a1bdc0331a510de60198e7486e700cc6084371806639e21b7c0331ce50da60198d2a86cb00cc6fe4363806632c21afc0331cf90d5e0198cb486ab00cc73b434980663a121a3c0331c550cf60198de6867300cc7014333806637ea198c0331a910cae0198dd4865300cc6eb432780662eba191c0331ba50c560198dd0861b00cc6ec43098066319a182c0331b8d0be60198db685ef00cc73042f580663972177c03319450b9e0198d1c85c300cc72d42db8066387a169c03318190b160198e62858700cc65742bb806632da153c03318f10a6e0198c88851f00cc592426b80663422134c03316b1098e0198d9484af00cc6ad423b806636420fbc0331b1d07ce0198b8a83d300cc5c441b58066360a0d5c03318a506860198cd6833300cc6c941978066365a0cac0331ad106160198c891c8e328a0bfc4551f5105ce01980f9024e33ac04481550f1622420b7c303047a19720a3c39d04d504a6115906704ea2082074c439025103560c287d90145032624693b0817306d405c925c815b093c18a4099877e089c16940858de60c4436581b7265e0d82027c3d7211a3b0201cc71f04a900ce019841b009e462c04c403381aa00e402780330132032404280e9194a122c056814725c231948b7937d15a232548ef87a51e563cdc3f3951c828f02b40648033010a03a4652843301aa068463b40e98072013c01980c9010a035430d8099043a014412e9301051e03a42a9855f194e32b412b872b113e0164632879d1d4601fc0fc902903ba07a41d7894a81d348e4027408581aa00e40278099043a014412e85f1082a115c92380e9086643f424591cb172a004ca3b889d080a467c25185a70b961544871859909a247544fd86610d32021405f8199032e08ec94a84c31395021604280d7026e0bdc0f9849501a103a606a8457082a491c01c804f0132087402880c904ba17c4056855100fe03a40a394810e7a034401d816f18aa32e48488c6902e60f0c09281ab0792057c0464173807202640278fad0f4a1f9c0648607193105be06480ad01d2051c04c803904ba013c028807f0aa604747d687a51e563cdc3f3816f18d6098c12e812503f207a4487416f8072026402780ad0aa603a40a380c91f5a1e8c76487a10f721e7475187a50fce3cdc795811d043a098c18d833909fe1e9a0a3c0d50072013c04c821d0192056c89a8d7316022cac4c58b070046131c753881a81d3154406a8457082a491c06480e902fe05cc3959135093e40841b180130d1e169c21394d081ab032406a84450665035601c804f0066026410e80c901aa0d5c6288ed712c641c206ac039009e026410e816f01aa051c0fb8daf2395051e20a80c9007202640a3815a81ab05bc20a80d5009e026401c81952396163483841958072026410e80c902e60654625930118a905be06a80c90072097404c85f1167209a4640815b02dd09a606a80390132013c10e80c92602156c1918cbc84af03e408e920f194907de01c809901aa032412e85f12902076639e825482df0aec66140d58072013c04c821d019244b419e40ad807202648cf804f81aa032404c803318762c6c58f8437009e02b4652816f0aa20684147868726da0d520d0c0c9163e2c6c2ad8565194e32b45c084e5261e1d7437f416f813200e4064816f26da11944208f3710761f8445e8033015a329401083b282df032401980ad194a4ea402740ad809e03240198099007202b42a9855f06e6329c656889f18ca136c6288447185e325408695270816118c2c8883b117a4f52056c1f70066032404c80390be2325402b80ac809f03240198b19013200e4655804f194a05bc2a881a1051e04c4628854d042209a42458348834305bc0648033009e329465580390132156c2b28ca7195a13949698b3b1046102c64a858d034105be0648033195602640278ca5004200e49468c950436545c84f404f806603246558b1900720264027837318a2548c161404f806603246559371163a026423280ad107620e464a87c7185e3e7463b8c650202013a06ac0c903b20354620829b187e10cc153816f0ab2156c623818f186905be0ec80d501920a6c61f82a708ae186c219803904ba01fc6208c3104ae) (q (ReplayFast.packedGroup 6 0x1f422182690002122401f84f904ba0a940168113019637d40a0806d12021bac491871728be06740ed84b109563e44214869107c9076e0ed945e807f0974152803f015507468b7802c815702ac1bd80ff862a245416140ab800200b422c84330ad21394245930f1ed202ac331939523fa544c2f38ffd0d22067433a40ab972a110c20f82e70822441201fc02d08b200fc07f837a807f00b4278800108b215a45ca82c108860b9c2088676805b02ac01682a706ca3a8462f803f09de04742578332807f02ac000802d07660d9422882a7004a014403e8053215a1e8c764803f0666135499a833903a2050403686eb0642248c29a89250eb652620e8c02d06ca02ac02982a70f3a3a945fe823d1d42317c00083b31bea0c3c19e82ab1eed00fe016836501560a9c00083b300a61e747528bfd0f4a1f9c0128451215a055c0ac8ea118be111c222805100fa186c257806d044a00fc2058415299e414c32b80cf03a24164806403f80da122c21983e5210616342a982ad039a00fc4b4402d815600b42ac824b06c60c8c08780250c1d092e228810f1e62229c3ce8ea309d900b60558001005a0d8c1ea810f004a032c850805308161e943d08f2b1e3601040f5836f049601b411286eb0bfd092e055810f06c6032c01280530f423c6c0208df50a5107ae1ea80510866122c1f380150446154c036812d12ae4c34386914f069a2442016c0ab000207ac08b824b07c2408c016879d08ae09f20f5c0ab029e114408792f7114e00c4161832505dd00b60f593070aae13540a7845108ee117c81192f7090211fc801879d000e00b43708847161a152c2eb849883d71144018913281571a2c0f5868f01560ea41b2833309aa120c8928c5e8b3b041c7aa4483882a0ccc00083b3219e01b408f86eb07db08849f043a987da18841d487ab0f8e118433643ed81561054266848f086e0004867806d07da118408c83d509061bac2ce8faf1dd6138611082ad03250fb620a84cd08fa0dbc065811125f60ab42ee40ab8156195c1b2833307da360462f43ed8666433c26a833300da047c00083b30dd63ebc11082ad0326131423e8eeb0a12138442b419394f625bca7189e0815702ac31084610cd502ae867806d0d2a118400083d50dd6032c17a8119004210dc0c9847d04420ab435980ab0f7a1ed44098ea5068605ec88c419380020f54065802507ce0fb4205858d213a1e4c3db87e103251a56170836f08225512347c44106d211841bd41eb8d1607ac22b841508860a9c26583630586008421b84cd1d26044c228814f0b5a11f4247903f10ae3a8c42384ed0a96124c2d541eb8d16000422182a707c20d8c16182ef03d601b48678d81061119ae170836f0cd60c52345c68b082a4b4c220844306d207bc065802520ee4bea345c0010cce4b4c160840b02d2156434580830cf51a2e344802122ba01b42ac86831ffe1eb478d868b122a1a3659883648d17498462f468985de0a9c184866b06c5199e2458433088247fc22183690912032c97d95450f561eb420587b70fc23c6c1f280410b1a079c1358667032601b2160c48b1046433c23393930d2215d416045f7835e01b20b3c1670bb516de08a94928943217421085f687f716dc1fd41db8942076a343c2a705862dbc15d4683889a3eda0b3c1a70d5e059a340cb930e2d02e62f58251045202e233dc1f90a52249a16ec41105b919de9f392608c7b1eb41dbcf1b216d0e7e2998ff884371b8c0918f9d00da1c5c08f821b073e27dc4e989ff12461dc44f543a5966201b2129c5631be2062c1d2888a80cf446475490a50fa24792032c43b00ca392403381350ab205a494f85191255076e395864708b218f40ed8253076e1aec9cd466f8d761342141c031089a3a9475891191d52050c11e82828cdb0dbc5fd831481f7022407d8f2c8cd7022407d8c0e8ccf11041b487c717f602ec20f45598a6e15620fac21503ea01022dcc5a70b711996036838f0dd607e429489cd0b223bbc4e246638876418a04fc09f073e367a330cb3105f1197e37286eb06e1196616183ad0536194e617864583ba01b22ffc5c50bfd0fde1c783f706e118fe22683d9009a20042e9907a8c1b0894306463b8b223d7c75793d48bef1b8c2fb4637861e4ffa319c4eb086118c623e910688db18dc2369180859f18dc39b85b9059e3bd2316c8590dd655a45b3462b850201b2310c363122a0c8a30cc4370276025a307c8ad083242b2306cdf500d90e0e1c192a286fb254c1be894c8203040408b841e8a6f051429b40bb81765362304c61900d9181e858832a8a7708d429d460380da13bc35c45efa8b645522f4c20307c1178e8608ffe8bc314443d591408bbb2f4405545d1854e433c3368308833700842f282310a5207e40cd45cda05e0a6a2e3cc2f00d9079622981e483ff08ac0ff45c3843e1cba071c97901c516861cf85a08b3b19ac2ce40c98aea03222ddc5ef0ba1027612e809c82fb14b40be45b9885e1a922dac66b0c6516ce0db908c850b10f414244f389e6207a24bc119092d16ae92385e88b4710d42d945a1823e54fa2cec663285501be219806e8b0f114c2e14583813201b2290c3510e661b54290442382060d8c184842302aa235a2bed255085e49022b2c779152a1dea0c8c29b03220f822b0c3af174e0f822afc6590615156e5d382c28ab3) (ReplayFast.packedGroup 6 0x1e7420c8ea51d46037c038408d806e020402b803f005a0be40a280fd08bd020602b80370002181c02b803f006e020410e81bd25ce0c22040d0b105f1015e01b8051007e0204016808d00ae0cf432b813d054d015e046803700a200fc0408001005a015c1d783db017a44d424f83790032517c8aa8117076a159c3d18563074e247c7c4898d12fa06240cf81430689015e046802d09e200fc01b800108b202ac08b814b043a4a443ce8ea5033a517c3958f79093e050c17788a700e208f42f586410b120a1c02b419d806e13e4028803f010204e4343414b822e0b6c8aa8415226a127c3d287a30026517c7958ec9192637c4a6f84a08157023401b802d029a02ac7d6821d0f4a3cdc0f1849f172a517c0f8938706e1023601b803f000202341d980d3867a4b9c153408d806e00fc000808d01a60ebc90a83e081a700dc046811709f200b42788051007e0204000814b043a4a44069879d02863a947bc8ea9047a18dc036851907a61c5c7f0414b806e023408b84f9089a00b42788051007e0204000829b22aa229c3ce81431d4a3de47548c93047a1b8c31b851913010236000808d017a0de2046c0ab089a00b42788037043a17ac5a782c31f5a232c3d2879d047a204c752808d223102f6206802c815700fc016840d071d02360a18637033900de046803f005a000401b83b308022f0c220833d07ba195c01882a708220a0431d806c806f000401680bd015600dc0808415204213345f28e9282030bbc48a8304806f02ac05e808d09f200b4173841f020244d40a28037049502ae05e803f0106000404684f9005a1164226814b01560f1c20581f90a520a04036850f12921bac19583e1028a09620a5c0bd007e09ac221841f0492440a05ec02d2ada02f401f8083005a09ac22182e7027b127ca2f81398ace0ad205ec02d2ada110c01f826b0062113401684f1011a044c06581e700821e443cb8ea51f123ffc05e81431ef2104a055c031089a04e405594e9064d04e6a7484be81570004226803102721334247848708fa00b421b95131d2600fc22c90431f2216042c284310d6a134c11e80aa827353a419540ab8062113403a87ab10b213e4055822d00da142c8d540ab87b21134026803100ea1eac41688590a9a083407c83030a1219cc2fa8b1105f1023601f802d08b202342008bc308820ccc19e83dd0ad2139432b82dd054d023604681d106e602aa046c02d0bd6428c5a7843706f500fe046813918be00b40e88333007e042c00083b304a6014403e800107662e4c113833924ba1b8c1118911069e257209cc03f011a00b4028840d066600041d98df500da04843758292811b00fc028802d0002097415281db027201b427b814b09f204f4119807d04a612ec19583db0596105489a88bb011a006c0d3425380a213e409e84f700fa01b400086eb055508ce01f802d03b604e4036805109ee052c00090b104660caa0a5c00108ee089402c879d1d4a3a8c0a583a9028a053445380710832037e11e80df0606078c7cf913483c71164ab282e0829b0b0c5ca82ee82973a9422c8b69062a0c242b484e5256904e60ed803f005a000409c832b216209f41ed4139805a00fc0ed834d005a00fc0ed805100fa08cc08b84f90a5a3cc409c87a10f463c6c7c48ec90906050c0a2814d029613a42718309060a0094065849f0082176c48d81e304a60c32241c05109f204e403e81172792243418488bb019602dc4804233822e42c4119814322aa1e743d18ea51d923aa411e91e1061a1b8ca06842104463d2a1a6c001069a11de1958379172a42c41ed434d869a0abc11983a908bf22b420c81a287530c545ca8304869b097415284590286051425f8315086615a4272848b261e151c386849b20910abe07c80fd062a10cc5f442338446034a0edc03f005a000427881db1bea01b411982af07b6455489a849f0f4a1e8c00c801b28be204c7c483b52646125a157c03f03b600b46fa806d0dd6045c27c80510527050403e8001055508ce01f8051005a01f46fa806d03b6045c27c84f10002113411983e1114e050c7bc8717076a1b9c2864233807e0144016807d1bea01b40ed811709f213c400082250dd6034c0a18f790e2e14320d1c8a7215a068c177419d80da00041bc822509e201445df8f790339076e01f802d1bea01b4000840d06f2089402882c300aa1e8478d879d1d4a00940a090a1019601040ed82e1226a0a4c2e2841b1d3d076e20882c2833b0dc418185b681d713c42b480b9825a3e2a01fc02d04ba0a9422c803f080211041ee865707b2113401880eb18be067419980b9046654c20cec4372a260084000825d054a122c9878e5922ba238c8948ffc807f00fc27c819d03b60abc30c43259dd61312157c00104ba0a9401682330a5e153407c83a908fa116422f840b082a12d4253834d064a009448a9261060a1e4c3c883d9089a19dc42c91c509a60aba22fc4591d26163422f924707b9117e1928915060a10441a643a98a9a03e4000852f099a47f420584150b1a0d361929261220a1e4c3c8830510b222f47528eb1089a128488c85170c020c32192c30929ce0bba0edc19d007e00b40ed841e85571a04491427d8a3e44d2125c07d088604e40658901121a22ec06b41db828a000424488731d46215c5c994bb08250676016819d01d710dc22c80ea833b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e743d087a320a6050c7528f1b1d92102c2088bfd00820f6c11e80c71c2a17aca7d806d1e9e1d9418980f3076900ee0168051005200dc03f92e10002010c01f80550e7a15ec068803b0136106c3418f43082a0234036409b8bd6014481187a11e361e7475287a51026009403f80010f2a3ffc11e814329f601b411185011e9e1bac181833f072206b406385290081023622b92471c2a15ec09283c305290156028807f0ace03443718997034a1c5a01fc02d008600940288029006e01fc970836f071e088c01f8fad1fd607c42bd879d0f420e447528f1b166a21bc0204043805a0144014803700fe4b8414d82c3023a14a40fc81dd0086243a01fc051007e00041b7838f044611447d688cb0f4a1e7411e88131d4a17ac7ff814329f601b42808f4f06060fda01bc02d00524b84000803708b215c46b984f100aa0de41f083db023a10445fc4055806e00a401692e1113e183402a87a51e564a0c036865f0f4d00de016802925c2000401b840b011a0de41f0811d2351023601b840b005a00a4970808d004a183415f408d8586088c46d8df50f4a01b47958ee0806f0974152802d00524b840008171006e0f54264846306f2114408e83e12046229c3d2879d0f42050c0ab87e710263a9478d8bfd013600940f78041018e033c046873d0af60f2c32393fd0eee01b436e821f055a07141a181b31dd102361bc90230f463b24046409b800200dc016802907c24b841bc90230f423c6c80083da811b0ed442685f6806f00a4046857b0796191ca12825d054a4b84000803708ae38543bb8df5065900de016860d0052023439e8171006e026c02a87a50fce37d4040806c81371a0c12e82ef099e0a3c1b182230062047481185911bea42b43d2879d0f4201b40ab87e710263a943dc86eb055a4afc2a28ea9068607340e782e91dd100de04680290af6191c01692e105c2088c01b408d805a00a49708051007e37d40368501044a53bc3d287e701030ab40554057a96a0b8201fc36305860aec26a811d0dc651aa01bc36f058601547f98080805b00b4ab68029006e00b422c857109e235cc13582e705ba110a01bc029005a35cc1d682e7089a35cc1d682e708b215c42218001091246bc249928300da088415685170b2207bc5cb8824805b00a49708001006e00b425d8c1b09120f6c1bc8021086e0eb40918457082a16b42668e93091e3ef482e81f90b56169c25485bd050213d2016c037007e015c046840b082a0b6c17781f1005a4792046c001011a1cf4068803b005215ec21b812308d2084497084cd1d26121c24781f90136115c70a92470b56128c25484ab077206a420b8301185e420a04dc2f505c2135414082e300d9023601492e10002023420a809a811b10dc01492e1000213347498487091e026c22b9247011a19c481d409b85ea0b1417082db0aaa086a046cfbd20ba159c2dc4057805200fc01b92e106d209a4259837b04d60b9c03f844308a2105470a80250bd6085c02b81f1205608f40ee806d024a53ec1e4841680af00fc135802925c20dec1b48217000201fc20986e30aaa015a01fc03700524b8400083ad040e09a41738457082a385401f857b0796191c3bb8df510ea1cb4393898f059100fe01483ad25c20dec1b48001082606bc03685010442023201bc02925c2000401b848906f20eb409183e1075e0a040368faf023e0ab40f389bc806f00c401492e1000200dc01f809b0e7a15ec06880a102460a0403681f90a521bac058840b017a030c31d836281871bac091844d0cb2047c12c89cd1386050c3ad8920817b01b408f8664816300841f784cd1d26121c81d8eef0b0216145248a6101860fc452840a1889a0da4135844309aa07c4208889b04b20a743c987910bd6050c11e88591d6253ec28b806d0a020e7a04dc029007e00dc97080010136159c06886e305021c5c0fc852914cd026e01f826b042e00dc20986e306d21554000803f005201fc97080578ace26344ac89970e2e04941ad891f12da026c050890b09722622021c12500d900fe01b8029075a0da4256825d02e2110c01f873d0af60f2c32380570816010c3f08df500da0ab411080ab83de1692021c031089a1e4c3d5882523ca010c59a85170a5602c40ac853303a62b0a02bc0ab1bea015a055c03700520eb41b4803f0c8e15ec2218df500da0ab404081ef0b222e5a040c7ab166a209422684110a2e14cc567403f80520eb422192e1010200fa046c59121a1020600081af00af0884036403f875a104c37184ad09220364000804d035e094403685010eca0ab442f88570fce204c75292e506860d0459a85d907360e54181830b02ae3ddc40581b10ffe07840e2403780524b841bd83ad05860e3c44d802d8f261e6445e87e11e6e0a04a8e806c805300dc01f802d0002015c04083b3088a111c19e8c5f054e08540128fad0f4a1e743d087a31e563a947518f1b1d92023432b8415226a2e54009833303e2042c76c8feb07d605e4020823f04820b94371802911a1023601b800101020ecc01f80d28103015c01b8001005a0204046832b07b605145ca93c906f102360408057006e00b4046821d01564a443ce8ea51d46067405e9135093e004c00d8166817b17ac395845905de0c140a2924500e20c0c11e95371eed02ae01b808d0102015c01683a9055e05340a291b90346) (q (ReplayFast.packedGroup 6 0x1be418886f32032185492b829b0c921b6ca3887388027121c247822f0bca10d4265800106ae004c00b83e301de0834382830f05760c242aa82bc806b10d41f383f507c9004602a8005014e0bbc2618001099608bc07882c3023a02ac243847d0bca00c41ec843506ae013480c829b077e16cc2d8803507d238fc37c83110de602641b081b106120aa40448010806b005c1f186f3006902ae26180a9047a08bc2f2843509960f9c1f28015002e0834379830f1c7e0c24859808923de0d8a054c22f0bca10d487a86cb0521029e02a800500020d5c26584c3081610541779267104a20ac7f987b31e260a6c11580f10147408c161400580da046c02a843500020d5c156821f01460a6c35f87a50f3a1e843f38ea50f723c4c75d82ef000a000c20a81cb20fa02a2051c055086a132c261800101424b84245857701461a741f385970b2a02d400a87c528ee42cc22d94c0814700041ab83090112122c21a804d0816105417783d90062499c41287c70efe08ac2f2907f036253b41b140a180da087c156800106ae0b0c7c787a50f3a1f9c75880a10816105493382ee81431794115843501420f941f4861700be005c80a40a18b1a013c84181cd14ee16fc53840638c4e188c3a2873f11b9015604683e10baa186c02a80a105864b8424585770866040c05182bb09ba01b41df8133270a1c34060842306a20d8c793871f1e16018a051c08d07c2028416192e1061210cc24585d515a201b411280e521221e941b18f2b1e764c3a050c08d07c2026e08e949c811b00a41ab406393ea27b202ec4210bae1764284847f03ad015e26d84d5061235cc1b1405583220d5a021c475275a0eca01dd3ad073a4672016c265038a08f414f4029800200ec60d80290086056c1ed83e1005a015424481030b910156000803b0052010c1f08c1b02b60f6c0108437273a0de420888f503de0ebc8f287930cf218aa021c00100760f54016832b0086122475083e0808700b4000803b065602241ea802907c2010c771805c808716741bc403b8076018c0368225005a014402180f5005201542b8813f29fe1e943ce87a110263a8c3dc805701361bac156808910e60d0c051814304c1018e01d822300aa00a401d808d02b6010c02b8571005a53fc031809a811b2d24152406389b6042c3d08f1b00a205c4046802500c601fc29481f9008224c4487835906ba0d2c1a98935129224dc49c82df0dc60c1a031c0630101023626d879d118e0c6c02682ef011a0f64226872b106e174c1de405786e6056c02b409b864e0c240ad867f060902363d18ec90f3a3a8c463804d0586133c14782ef0576042c26d902910e60f6422686e3106e14240a985d70bb2120423f902480c70c0c070405780ae0b0a02ac03b005a0234036806300760234036802d00a902360468043007600b404d836306de405c0f78513044616443d280e11d3a3cdc18181b10bd6083c040823d04ce0d1a04dc2232121023601d8043005a00a4191831508a2040c111859129fe43443d0830d1e3615ec1e18309004a07bc45388cb00823a740a1823d018e06c42f5953303510206113925c808745bc01d802d008601b402a806389820894a7f87a50fce02041b14055844a53fc3d287e701020c22021c02d00760144014938502661c34383901d008601fc2b385290565010e14b84c3097e3a84201403b8052010c046939d007610dca8984590002015429481f900c601b47ee84f50dd6026c19285ae813715342878a2e80c7018c0464055805215c422c8373071e0b0c0ad82e108220b7444d842f0f22015483d408d8052010c2b8803b005a12cc20f826b0886056c17381f1082217ac5a7837b09b602343c891e4811b116431f8055877a1cac2b340438076010c014802d00ba018c0368fdd00aa144c27a809b0dd614a405093e1081610540468363004a18ea050c089068e029c3f6409b83ba0be2046c107011236047aa82ee80c730bc014405580aa0c5202ec437004215dc245813121fa3964802915b0a4a01742b3846c80ab0dbc59882c2808700a401d802d083e0da401fc26b08861fe43d587c702aa01fc598887300da0dec9c28707027100ee01488f5005a107c014803b040e056c173803122de0dec26d83d9000213fc044803f00da04fc37585eb1726094438b844303de27fc467827f139900fe016841f011200a401d820702b60b9c018916f09fe0dec26d83d90bd609445f3403b840e00b4000803f00760bfc2218369005a107c01f84ff1a8500ee01f802d005223d401d837a807f00a47718369005a107c0aa8443091615dc2198207000200fc22b84151c2a43f48e58013080a02fc0f785a70b9601b484190e309a20ab4292818d05f6281a01fc02d00523b8c20f836905ce1e14221403b883e0da46c082e6806f0dec18a836f0586008403183a4805b00040148037007611642b88d7309e200b41d783e105ba0f6a016c029007615c422c91af092613c444f8d73005a00dc970803f0086408c3d2879d1e6e159c2f59283050601b411182db1efa0b12021c02925c200b401b803b08b215c46b9889f09e246bc249803f071e088c82b82e0807f0a6c16182ef057608747d6844d00621e943ce8f2b1d6246c41fd85f2807700b40288029006e01fc970800100760f5425d8c1b06f20ebc1f08451023a408c0f88025114e) (ReplayFast.packedGroup 6 0x10dc3608087023e182a05ec4cb02b60bbc0148357000a110c47a81c1053502c6229824d00f102ae012824324b1016e22a805a814735dc32b409981320c3c38084f303da3f1c82640a189aa4c9204dc55d054102362ea82251d6d018624294cc80271bbc843400f8e7a3ff2002c013000a0a9c04680310026003c03084f90916132c26182ef029a10548e583630b2a165c3e28f59057600d403680cd0c0501860468061002600c4011845305860bbc8aa91350f3a0d8c75288470aae13540a7867d0c3a448a046c013000a0a9c03084530026003c21a810f215e023424583092abe13ac03686031eb2087c15687a505763d9440983a106c643cc1a1408d80c2004c007809b011a102c20a80a10309026e0308453215e004c184800f045e17940308453002648b411e80750f563fcc051408d801e17940878453086a0014028806d0282180c10f82ad0aa61e943ce88131d4a3a8c78b8ebb00e601d40a18177047a0cec181865d26a60be2030c08d002700a4002802500c2026c08780cb00260e8c0f381f48027001400780610136032c012843500522e9c055838f0d92428417c840b04b6004a055c385054a122c294804101da1e4c16d8ff3082a00d4301409b805211d45d3833c80c301843d58ff320461eb478d8025000a026c85c8332813701843d68f1b0f563fcc12e82a5004a003c01480050916026c200847529723b143018657081600d204dcce700c30094007843500520014030847525f60d7c04d835509164c3c387806d0156180a04dc0cb20460edc3d04061800a014403e800f08a61e547ff823d028601842298fff04ba0a942f2822b20ce16cc00e801703724cfc767809b25f628940a18029016202f425b80b5062902f621a848b261e18144db40b1828600a420180b50ab1026e19990fd010b52e432b406184ba0a94002805100fa003c014811d20461e743d087a31d463c6c7c485e50456419c32e85b3003a005c0dc8303267e3b3c814864900c2100405a8c5e80c3419c0dc8017045613e412e82a5004a032c93080410816077c9fc828b0722062c2a885630c6a4f5c18680572085003e030800507663cc43ce8ea500e2003c1d740718052131c47283e0801f018400783e10052131c00283b31e621e843dc879d1d4a1b241958453023a13e402884610196229c3ca83d5028608f4278857d00da050484785de80c3003c08e84f900520014028806108ea01f41ab80cb00e201b40a0890124de459a038c223010a00a4113800508ea3cc43d08f1b06ae032c012804103be11841af805100fa1e8c764879d1d4a01c41a4940d08424fea038c3c10ade0a2c4a98955047a05ec03840858052001423a8f310f423c6c1ab80cb004a01040f883a280c3026c00740138aa601b2007c00f002613bc036806108660394014949d01620d5a030c00f002613bc014949d06a9004e00780290026080c1aa4015890e5332009c029000a004c1e68474802700a400985e906ad004e0028f310f3a3a8c752810f0052009406590a125f63c5c205801301d607aa009d49d0651003e0148005098e0ecc1bc843307c2032c4d983db082a2e5487e83d5002a3a842a9860906550016014800500c208f400781ef010a131c80b82230b221e943ce867f0fce3a9405381cd1d422cd415683290286004c03640858052003c002840900c208f40128435010a1e840558f1b00da3b1420580a8816b10d402b905d208619d4a6085ad2166116a007c061048e091412182a5016a02f40368453000a00940268203297207bc35f821f055a132423183db0f4a1e743d080ab02b61f9c7528f1b0f7210cc1ea85c3038a07347ff804106f21a1423f800f0afe055c067844f1d6502f605a806104860a9411e8005040652e42b083db044e056c1ea8ea10e8e0caa05ac06104860a9411e8029000a00942f280b500da08bc10483d7017a1e743d08eb11e361b1c76285e5045e08240dc801700364724188843508160fa41f38731080e0b4c05440bd80920e1a05ac11b00a610d400280b1804a02ae3d087b91e361e943f381ef043e0ab476285c3039a102c83e4061800a02ac22987950f563fcc81187ad104e018480b837918364b84363832b07b63a840ad83d4815701840148005098e02ac7508bfd06521eac9708ff320460d52055c029000a029c22682231195029e17b835f08e2056a030c0050002018415280a7010a1e747528ea917fa0bdc0ad835e810b0004811808506a9029e03082a5000a114c3ca87ab0f5a3fcc41390230d8e029c170846f06de3a8435f831500da08bc12f40a7800a114c3ca87ab1fe60216053860280c30014030840b258a01842058001000a07c48f2829d0f260d7c7f9902307760d5499e806c80c300040028061010a0bdc1248ea8810b001447287ab1fe6408c0554061800a018404288e50f563fcc055c3bb00da156c053c57728160e1a042c061000a00041aa8439010a0d7c75092e10651021681088791a4605fa030c001000a0094811879d1d4a3aec5fe847108de0d7a02bc65b0cd20c5c0304055811240a47dc878080270c3c9f294fa8023259c11785e5090e02a400890431c7e424c0dc8382802308bc2f2848f0df21bcc04281b71c320ada002c05500020d5c26184cb086a00140539189058604742f2822f0022056c02b8363006a121c00983e91c7e))) (q (ReplayFast.packedGroup 6 0x3e6422d84150b5a13347498e3f009e0c5c32e820d04f609cc2e0801b063101c61f0846107a900c6205803111da209402bc8bd0b2250da003c0730052015c376800680af3e7403680730066015c1d98365054e1bac26a811f00e601348898657082a0fb202bc021086e100412e82a5005208dc8f582a70bca3b3c2d980851e7a10542d68e931c7e013c05683171cae0834994801b2686101a003c085054d000e001800708a603ac00140438486239484583088007136c2ea84530bc218bc00187cf28e500ce02b8033067a010c2f88041068e118414d405780e6090c0218033050201b401482130106015c1ce823106f9015e10980731c3a0a9a021c033050201b405f80431e5e21fc4428ea51f0e3b2403888631d4a01cc12185d50dd618a45628447088a047c15685a100ae0d0c1a0839707260dd41e888c0817f0a0403683af1f5e3f7437580730baa0ab408f803309f2064c262847d0b2202fa033d2230cfa215a02bcea508a60134077404380e600a49d680430c2201041ea4033850201cc019805700ce12941f040f18ae6420c30b406780ae0a04036805b84260ab40cd405780660a04036829b075e019c1a383810cc100ce140806d00e6114c2f885d50dd6016c14d8067023e00941a38033024603c4752932100ad03c6375887f279a11a202bc385054a01cc22984f9009a3a94861807511c208f402b832480b701cc9d6887f1d4a218c2c381e511ca3c4c7e68ac509a60d8c17781430e3a016a077c4d52186141c003853500f100ce26a82f90066411445783d910ae0b6c273850880ef04bc03b40eb801a432203bc2390a9901ce0148005092a01dc1948f9d005203bc2638005092a01b4039847500ee0ca4091909707460d5c0f3811f0462084c2824073805201cc075835e81df00a4039835f01de03ac23a40ef805201dc1948005092a3e7403688f503ba0e8a039c02900ee01cc19440eb88c20d5a03bc0290112041c03b835f1eaa0d5a03bc02901b2001424a806701a501ce014806708ea010400c84f91f3a01b4375811900e601dc25e83df091e0d5c15c80cb0b220ab44d7407780da08842f882ad1f5e13140c940738052019c23a80191f3a01b402086eb0be213e411082ad1d2613347d7858d08fa01cc1148eef14f501ce03682ad0442046437583a3017e0e742108343234a142200ac04100ee01b431482a50baa006474984cd0b1a11f405f84cd091e005474985f104520374776808b047a01ca06ec9b30985022e7e387350ce901de7ce80188083010400c806980521bb2020c02307b6008c1f08029004652e42634023803200a421e80410462179403b8069177a0e042d98023037216c42ca858a8047006421e8067004601a42f28bbd01ba0bc475f869109e208c44bc8085002a03ac37886750196022c16940eb804a01b422984f905a20c5c106820b003a08f407b807502861ebc7c4938313660b1206ec5e5046201b427c8649010a03ac06e86050ae603bc38a8317041609ec0df40ef8d2647f206ec06d050a420c06e40eb851209e478640dd93660b1415681c280d3019c00c802309f201a203bc0670032010401184f900ee01a609d8231087a3cd4034801701b901de03382a700ee0102051c243239d01de0338019004601b4118802900ee0a6c041824304260e741be4077804601b41568019087a17945de82ef098608c44bc80290b66008444b8ecf1f5e00542d8859f00ee0c5c32a867480ef29dc1058a9704ee0c7c54e40238032114c7ce80a301d600a4077802300620c2426d814520621f2c3d78077047a36c40dc81b71aee0bba077cf9d08a653a418440eb80ce0a9a051c0190462114c01280eb112e019c00c8f9d18be022408384db080217941188979087a00a404185b328e247ec051823d04f603bc03a8ebf05e214ec2a887ab14621f1c43981431c7e126c2a440a38bca08c46d888cf003606e41ec80a281df3e7462f810709b610f411e827b00ea0bc43d586dd253903ae00c8f9d00ce4b7404185e5003208c42d9802508a600a406594e90c7a01d411e8db1003606e46bb80df93660c1206ec1ff0105010600c8067005201047ce80d2808300a4033847500da04641ab80250032032c03682ad081211c410281ef05ee0104208869f0f25034e23a8357122a0ca2066c1010cad01ce018845303923e0a00cc00500ce11040148495088600644d982e680330014014849508a6019c2208443004a53a420f84f10196044c2598455093e44d420a90210032166c23784890baa01cc0a19453236e016a039c02508a601cc2f187b10aa222d2061c029000a125413588e50885029e17394b90885021e46780dd047a1e2a033c087014e0014259815b05ce00a424a916900cd029e47a8067014e3f6c152815b22d20b6a05fc06d1fba1bac08f82ad0bfa220c3dc87e32449029e01486530745019e014852d000a019c24a84c7014e008481794eb00da0e8c0f88005092a008421b90010cf21e4a05ec00504d6090c0f38935237a2582033c00500ce12cc0ad94b905cd019e229802502e214b405e82a502b602fc81782db07120e341ec86c7082220ac3cd87b30186036403340c39b860be205fc8f5075d02f670e82110a9a04bc109806c810f00a4002844306ae10dc01080bd07c21734a75824300da021c184810d0305021e01094eb00da) (q (ReplayFast.packedGroup 6 0xdec009844108a61794115899300be3c9c8c4806d0562022408282ad11e2021c034c0250885017e2f2822b0b6615dc21c82690966017c09983bf28e24faa02fc06d055a03c450b40138052001424a817100260b9c02f841f028a0184209822b0bca16cc034836902d2264c38f85b10b3e286a034c00500c2104c02f841f028a05c4001837b09ca01a403683a109ee01b4001800506f604dc34d82ad13ae51144dc4069800600141bd843900cf1c3c0334061800a000c059837a80bf004c001800506f610e413484b30052017c387940b025a0bac2b49345091a116c843863280bf01b4001800506f613ac00982e704d200a424a84b30bca08ac0598f330b66104c22d83a10dde01842d8805f21524d1a02fc4b304d201842b486ef0166104c115843900be019e245930e80bf167c37b816b01162b1c56f838b12862bbc3a286d8802705c4001800506f610e413480290966017c036806700260da40a785e50c6608ac059899308260e84002836900521254209871f00da0ab403490830ae64d1a034caa3015e285a009c0910872004c5de4067800a000c1bd841f083a0014001837b00ce02cc2094067800a0da4014849508a6026a02fc003000a0dec21c826909661c3c151841300ce017c20f4067800a000caaf837a80bf00a4002849508a6000c1bd809b06d24c3c318844280af015c02f800300d21eb478d806706660b0c01290b880d3000c02f806706660b0c014835508a6440497d831506de13c47cc845513660b82033c23116fa08c4014800300be0d541c782430586079c2a6812f00da01a4156821314d646f450f405f82a204d403489790462019c036812b0262017c01482ad00e20ca425f82f904260e7403780a30ab2024c1824071826a01b415680690462019c095813100be05140378071010624a2038c38512f200a478781691b62024c0d8883105b501be109839d14160dfc5374069a10615cc1424067826a01b4095813101f2017c01484751786100419e8c5f055a090c1098089239a0d9427280930cae3c4c3d587b717de028c23e8f590a31017e8a8805f00d204ac62f813500da0a9c200802908ea097415280670d1901a611b854c80cf024c042405f846e0974152802900be0d5c07480cb0692153401480f9026a04ac0368329055a0e8406a405f846e153411b9151087a00a409a812b0bca008421f90fd0916033403781ff01ba165400e80e300be4c3c22d405f84ba0a948a887090dee145428d851d1f32017c33a82d7058e035c900405f8b6a11ec24e845a80af015c11483af042200a42638e1d07c1015e001837900ae0cac095854c80af00840018379011200a42638453251a01ac03680f902620ab41d983e122022f4498a404984f609e4a1d40418f5e219c3d8889308a61c7c2ae814f0fca1e7a019c0cb014900be0f3814680331c7c055401199c62392003c0110069000e002800300320da4003815510e61f2c3d787f90885008e002804304d5001e0018005000e13e400c868f088500560928098800f000c002841f00e6001c11e824304d6000c002801906d201cc0268015091217542c8802310fe430c22181ef012a0844110874700d90056001800500320da413484b300e600a427c85e5009208ac017865d20ce01b44c98413003a005c0dc871f1d9e140405a82b9055a039c4f140078006001420f801906d209a425980730052001c2e985d509120054115802f1326104c38f8033045616cc25984f9088607bc027825f008201b484186050dce0ab4559404f85ce16c42cf8a9104ea298a020c4350456105412f83e507d2017c00b88e8806708ac21a82f10c26165c2d1804f08b6105417e4015800a00a401940078006001400c80730052001c00a802f006709ac12d8443133e01b2018c2ad017900be2f280050af609a4259802904560f2c32485b3005e093c2b2914d0d760b640ae808f018a029a017c5e5045616cc32483cb0af61974146831303f6413a00ac07300060014244801500320da4229804d004621fc75292a72185008e2c885f9286e088436e8582802b00141358fdb0885001e002800300320da4039845308261c7c00384890dc6189402b888c800f0014001801906d2104c2aa80730e3e13542298029009a1894446888f1126219c43d80a10286390c03686e725261d54135822b1326001c4778802800f0014001801906d2216419a947c800700cc47a8029002a000c00383d90dda195a003c0030066001c153802500e6005402085d518be022426d8453009a1444317882f0f021eac3e781b100ea40a411482f280070054039802300060102011c015000e0c24039806901bd0056003855900e6114c00a8c5f10e61f2c3d78fff054d0056003855900e6005419188730f961ebc5128362802b11842ab800702261564289803304ba01cc22984f909da0c2414784cf04521f2c75182bd10ca15343d787d50e4204ec8a0926503120c6c2e8802f05ca0eaa003c0070046019a003c067000e3e7403680730052010437686eb00e20bbc018801480e33e74036806700821bac0398007023213e4038840b24c2015c3c94071817e01b2033cf9d00da001c08c807309f202b403885d50dd6019c1b189b305ea105405fce931f5e3bbc27040ad806600a400d840308c2130a00dc02104521794767854d11d610dc12e82a51e7a) (ReplayFast.packedGroup 6 0x9740f38217007618aa004d03f10ae216c75180090f72435c0198308801b00ac1ce8fcf0089002600680092789019626e806c80c3155c1cc405f873a079c1368a810fe9015e2f58b9a8007000c232404f80060ff2026c0030661012600182628087000c12b4041800608ea01fc00303e500e600181e8806f000c0da403180060682017c003033100a60018196804b000c0ca4019800637d40408b930662144c18193590475004e2c68e928023000c0d5400583ee000e0018013003200141b48013005e00a40028b95092a110c00882e68027004c01884e50ad25394036401380624e7401b8025006200bc00980290be21bb416080cd12f60a9a01bc02f133e00960128031806200641b14031803200a41af802f1fb6004a017c02f007200641a3402f8006122c01c8003006210ec0178453003200dc2bb836506c600fc7ff814302ea14da01fc039006200bc00180190f5a209c36387fd05e900de01c8031005e000c00c8467007e134c1b18323006e01ec1b28559144a1eac3e39030806f00e40188003003246cc64d8ee3006d00fe018800308ce00e421d80190a46463409a8c9b006f00e4017801906ca0d8c01b8322807300c400180130be200e49ce833d058214f201cc039000600c421d80130be200842458e5922ba0b549874039807e000c2728031167610ec06482b9007100fe2c88012807301b41568013044200c400185f11dc608a453a8eed0bda16642c282c1207100de08280890196289401b87ab0f6e1f1c98a831d01f500de0a2845d144900c6002803105ce00bc0099169088500c6002800300322e541b4402f8052001424a801900520d7c0018025802600a42f8939d0582034a001c02900060d54001800506f6004c00c802900060dbc01291690dda0b82012c0030585008e11094408033008c0018019004a0ccc0178f9d01fd00be03680231f5e0ab400982210006009400c8333029e00a41aa802308a214b4017838f04520b0c50580cb265202dc4d6402f873a00ba012c019004614b40128083002600a42f8802103b20192012c019004614b401280130be2008487e82c10d11009601180190a5a00944ad9544804b004c2f8802122ba01b4160868d18bd00660118019004a00dc771852d002600a41d180310042175438f90fd06ce0b6a01bcee3053500960018019071e00fc2968005006d00662968013005217c412e802500320952012c25d002617c42968029007e009401c8013158a22543d98042804b00a401f802306ae0ca401287f90f5a3c6c4ad8f5e807f008c01f80408033004c0148003003101062968013005217c400183ad0c9e034402092e1071d0106001801300524b8400cc3550586175400c403f804614b400980290be21cf41d682548063004c01485f104a9008e0118003000a0dec9708003000a0dec2bb80130052125429685f1083e05542458433006201b40998299270a104c290870d0e3e192c01f8a1d077e3c9c78587508063001420f8b310885008e00284410046107c5fd87cb0f5e4bec2214023802600a400284950062104c38f802304d611040a7800306f614b42f8848b0866199c20a83e50886163401280b1102a08f4a6c806c8063000c002837b004609ac2758441002609a4259852d0be202ec03681110062032415c82ad044201040248fc70122199a024c003000a0dec27580c90aea008c1358441029e09a42598029092a14b4319845b012219d40248ec706260134100804f1426039c4ed404f809e285c50785310c3e28441ff8a14809f14b4073816d13c6128c29889d8809b282c07389d0809306e4506820d04de09c44b64041800a000c1bd848b07e500c6002800308660dea011c003000a0dec2758441002600a424a824300464ab420987b10aea3cdc1fc80b900d900be121929680474ab412180408027000c002805706f6122421c802300ce00140148495002609ac01780c30f623cdc2208243009100be002800306f6008c377801300fe00a424a933d088601b415c8030804700a40028495002609ac121807f08a6000c1bd8369005e107c011844323a6009429f817300da031c98991a30acd008e0148005092a0da4009802f00461eac3e3841f17f61102024d28b00d900be002836900521254009826b0486000c1bd804908824ab43d88f372abe01b401784428093000c002837b09d6004c03f8029092a15dc093940b08861a6c018806c8027000c002837b00261104024804d06d20554970841e809b000c002837b002611042598161000a01240a1800306f622cc17383d90026110499e806d055a017c377843904d212cc026841f0112013c00e81b103721df42da86750f6a1bdc29c8bee809f179411585b30aee10e42a0820903fe093c9094049800a0184209800306f6004c2208577087209a4014849509660124377933d057201b4156805f0bca08ac20e85b321c20b9c1ec806902c2107c03781b103761504104820d0252521451d823d1d2a28d43a0804e80df00a4002849508a6013404481050f021eb43e4807902de036a034ca0b14e6058c0b2854305b229f41e2874914dd017e0028068809300141b4800306f6004c2208577087209a401484950966104c38f817d0bca08ac2d9899300de017c093933122be16ec0af8709090a0124045406f800a0da420f84df00521254209871f0006)))) (q (q (ReplayFast.packedGroup 6 0xbc01c8025042e00440f3801f003a010c00180410aaa0a0404f806c8073007c00e803591ea010a00fc035009a00740218003008215540038001005e1b8c00f4035803a010c00180410aaa13540038001005e1b8c01a948f006100d600e8043075a009400e8043000601040c385c6803b00440658035003a158c0b88007000200bc867804d29761b4c42d847d1e3601cc2664035803a158c0038001005e1b8c018811716de400c01284db1bea013200ec06d0232001c000802f002e00741569454803b04640038001005e204c7c3885f110a007200bc001044200ba007c00700920044002800300862e540074007807200c400382030091001e00b84d5007200c401d80290aaa001c358806c800f004401c8031005e005c01d80290aaa00fc02784d5000e102c208803725b200d2003c02f0022012400b803b000e08d40f780290e3e013c2968993007a10540768036807b2b5c5258275015100ee017803b0092004421a9541000f00fc02794b9000e00da01dc02f007200c4024801100da10d40f78f8f043e1e943ce87a10fce3ac43dc86c7006e10540334017805e00ec00b80408077004401c80310092010400180430bde1b1a01cc01b00910076371954b10b9005e01f846f006d000e01e8031002e000c0369283009a042c008803f02b600dc00e8fe500490076008802b07b2013408584db0096089c044801d005e21148898048803b089c01583d909b600ec2f28435089647ec4678029047a10440f786c70b3e2094414885911261e1c03185ce8007005c01e8031002200fc0908003005e00ec0ad8069006d000e01e8031002e048400894ef0f3a3a8c3d288131e561e8411286eb009600fc01c8003008a00940ad803707b200ac156834306820c0c1b58053009217ac1288055041e013400e89e480a7012c87d808d09b2136c26b858f0b26157a022c03d0062004401f815b25ce00da01ec017006701140178c2f00e201b200fc4db06ee00c200bc017006600c200bc01f002e009401e8b93009100f6029802f000a005c008833700da03943ce8eb10d8e00f2029c01f004a00140598016803f007c0178011000a4b9c01ecb95006d007e00284e5002e30a499e81270022013403684790f42107478d889b006d005e01e80050066005c8b78048802f00c40148017005e10cc2458052802f186c008841d267a1bbc01b806d043e0ae415693f7004a419c32e822b003a005c0dc86d714d6007c53e861f14ed014e0608064807b00f411e8005005213942b680330062014c02d806d02663e2a02dc2510092016c26e802e80b709440248011083a08ac01b93f30b3e07bc10f8a8904ea28aa029c0310052009403f8053079e01b402684790f4a3cdc16640538ada1394099933d0a4e00bc36e821d1e96174c2ea9063009100ce00280332752012201ec425084e10a47a98004804f4a4476592f8802b3a6c011400980be0024020855700850026029805f00b6109401780090062047402e8011044601643d08f1b005205c40398027002a11ca013c42500620474017822300b21e8478d80730f4a3cdc02084d5000600e401e802503ce4a1476d836d004e095422b8411006d00f611180590f463b243d087b90f4a204c3f38f2b04ba00f202ec0310022088c02c87a31d921e843dc8f1b0f4a204c3f38f2b008213540148003007205c403f825d00e6005401ec22700da1bac156854f007a0d041a180cf00ba0dac1d84015844601643d18ec90f4a3cac02084d5002a01b4375850908fa0f9c01e80170baa3fec0244073882a400401b4015844600fc0278015009a03841818081293a0122004c42500122ea4036802f00e323d4037c1dd00490026008802f0012012422b8037005601ec01284110c76171a01ec50920fa17f2013d0610f421ee43d287e7042a4bf47b082e5007a009c15692fe80a7000402f805b084a116c01480530c9200fc02794b105e21bc420a85950c7238fa029c011008a00c401f804f004a047402987a50f421f9c3dc8415042a079c003806d00cf0ab419785c2800f1054003405f80b6115422c8029009200dc008806700be1164024801b0062115401b842d084a47ec0368121003600c40088069a9861ae2033c02f08b2012422a803700d2175400d80310096019c03785fa80cf006c018804b002213ec889405b80ce016a037cf3f10fe13f487d406988b2012400d82230061019e22c8049003600c40088455006e40f4363405fa7ee009202dc5550081011600d803b8002012200dc009005e006c0ea8009005e00ec03b806c80770024017801b004a0c6c02d401b801200bc8178043001200bc30d8033002200fc02789b3006e11bc020806100360132019c011000a0084a5c90fd006d003e4d98036801300240028021002243f401d4009802207bc008861b001e00942c89169006e1bb420a8041099a11f401987e3110643b4108822116fa1534004806c8067186c0089169006e1054266847d0dda01042c884370042003c012802300da23d487c80099f3a010c07c8008801f00440f3800f006601b49d688830f721f8c0c0403ba2d200da019c25d0501003e12e862b0066010c00285f10c360c6c2bb813108760974010939d091643f48ea864d013a116c41193ed001d00ce10b825d002205c40418033000a2ed4036802100be392402640338022) (q (ReplayFast.packedGroup 5 0x2c0368219244204543d18f89001a13ac939848b0aba3d64014400d8002010c024801b0082097403e804d02d2052433d400b800e00bc00180052abe002600080490036010c0188041101a0132003c0010092006c10180308003000c002800b0062000477180188003002c0188021000e0844008802503e200242b38001005e000c00281f905da3bb496990fd0816004c01b93570086005c006806c802710ac21782ce80170004017801100a2002411181ef0b220054036800b0f4a1f9c0e381b1287a009403f8138801700040178fad29fe37d40124009800600140098031086600240054015802a0392004c001005e00441118003000a19fc004400b800200bc009803100060014008800b004a191c21982230cfe07bc2c880371d3a115c0d885eb04a221d43198056801700440f88043000200bc00980310d7a01b40208003000a07f4257800b27de0132009c0130033000400b806d008600440f78003000a032c01090fd058200dc4ad804d0056011a00bc003000a04d42b5840e8027000c002843b109200040178591002207bc03680130fce008a009c0110006001421d87991dc6009444d8009831e00da003c003000a3d9c0354003803a00a40038009002600c40018043022e00448aa879d1d46006401281e70bd6009c00b807d000200bc0fc81fd12623b640d8834b0d41009e00980310006010c8aa879d1d46045c004801d0052001c000802f043a00640124017802600c40088003008645543ce8ea3022e01f4004801d0052001c00c802503ce3b4a001c003004a004c0188011000e0004017821d003a00a476c823d03e201fc00485eb03f207f42c889310362300410780c70696468a001c0030082135400980310012001c000802f1bea0204281804c802700cc02180090022433c02680610082002400e8029000e2e4c1404009800e01b401e8017007203e4000802f0dd600740148013006200240138042802700f401a8011000e01b400b803901f20004017803b0082155c911862d10be216c3c987e70f7201cc00984cd08fa493201dc03b007b001c000802f0c8a009201dc01d00522e4c003403980da00e40218119000e000401786eb003a00a401d8017007a00c4013c0271726010201ec007007610dc04b403b80da00e40218119000e000401786eb003a00a40128083073a248c48b876b123d00e60038001005e01b40378007001211ac0184009800e007401486470022000c02084d5000200bc375803f009e0c847c781210aa200243ce87a31d623b2496d847d1da221d42cd872d007200dc2248411243900e620a85a90c864534337401f882a00da00ec0070002) (ReplayFast.packedGroup 3 0xc0028211043201b40998ad10ca2271a004c001009200bc00d8031001201b4005800d09ba00a2006c0010092006c01882250006001421985d5000e01042bc915f009a0424a7787a50f3a3cac728803725d2472a005c00309160012004c003000a001c09982990002012402080290e3e000c0028007026610cc00d80310aee122c97085210c96040c5004007800600140038025001601b400480bb0099002606c80088017010c0008049003600c408a800b005e0004024801b293a00c2005c0430002012400880cb0006001421c801b006200442a994b9003d001e00080490036010c0188041000600140088007005e))) (q (ReplayFast.packedGroup 2 0xc00280590f3a3a8c7848303045602cc32e899300521c7c0be827b12bd002e0018005001210e400380110002012400d80310082009403f800b0aee26448af810300da0134808808900b2137c0a187a50f3a1e8479b87e71d461ee4784830303ce0ab42ef90350059002e0128009000e0004024801b0062) (q (ReplayFast.packedGroup 1 0x122c00180050012001c0008049003600c42bb899100da087c0058007000600142bb8009132201b421c915f009a010426f80010092006c01881090012) (ReplayFast.packedGroup 0 0x4007800322de0012000c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39049 : (runProg 6 (evenMask 217) (s39049,get4 s39049 0) p39049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h68 h71 h74 h82 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39049 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1070 85),(R Z5189 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1812 u97 97),Z6522,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2784,(R Z7466 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3811,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1241,Z5452,Z1241,Z1241⟩,⟨(R u10 Z2136 10),(R Z6791 u68 68),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 Z2952 57),(R Z7815 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z675,(R Z4733 u8 8),Z675,Z675⟩,⟨Z1446,(R (R Z5958 u68 68) u71 71),Z1446,Z1446⟩,⟨(R Z2350 u38 38),Z6944,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3197⟩,⟨⟨Z793,(R Z4857 u8 8),Z793,Z793⟩,⟨(R u91 Z1586 91),(R Z6126 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),(R Z7127 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3321⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3620,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u18 Z1113 18),Z5316,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z1885 37),(R Z6622 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2827 u56 56),Z7654,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 Z478 10),Z3841,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5606,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2203 108),(R Z6838 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z691,(R Z4765 u8 8),Z691,Z691⟩,⟨Z1503,(R (R Z5997 u68 68) u104 104),Z1503,Z1503⟩,⟨Z2376,Z7004,Z2376,Z2376⟩,Z3231⟩,⟨⟨Z820,Z4904,Z820,Z820⟩,⟨Z1622,Z6236,Z1622,Z1622⟩,⟨(R u52 Z2604 52),(R Z7164 u71 71),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3694,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1156,Z5363,Z1156,Z1156⟩,⟨(R u37 Z1959 37),(R Z6726 u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,Z7699,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),(R Z5713 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2266 108),(R Z6875 u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z723 u74 74),(R Z4793 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1525,Z6038,Z1525,Z1525⟩,⟨Z2418,Z7035,Z2418,Z2418⟩,Z3267⟩,⟨⟨(R u18 Z894 18),Z5078,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1647,(R Z6317 u104 104),Z1647,Z1647⟩,⟨(R u52 Z2661 52),Z7347,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3434⟩⟩,⟨⟨⟨Z289,Z3749,Z289,Z289⟩,⟨Z1206,Z5410,Z1206,Z1206⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6767 u68 68),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),(R Z7774 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z643,Z4183,Z643,Z643⟩,⟨(R u27 Z1398 27),(R Z5847 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),(R Z6900 u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3166⟩,⟨⟨Z754,(R Z4813 u8 8),Z754,Z754⟩,⟨Z1548,Z6080,Z1548,Z1548⟩,⟨Z2450,(R Z7079 u71 71),Z2450,Z2450⟩,Z3297⟩,⟨⟨(R u18 Z992 18),Z5125,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u98 Z1754 98),(R Z6463 u104 104),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u101 Z2732 101),Z7389,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5204 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1817 u97 97),(R Z6570 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2794,Z7477,Z2794,Z2794⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3817,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1247,(R Z5499 u56 56),Z1247,Z1247⟩,⟨(R u98 Z2148 98),(R (R Z6821 u68 68) u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2973 121),Z7835,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z679,(R Z4739 u8 8),Z679,Z679⟩,⟨Z1470,(R Z5967 u68 68),Z1470,Z1470⟩,⟨(R Z2354 u38 38),(R Z6974 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3201⟩,⟨⟨(R Z801 u8 8),(R (R Z4872 u8 8) u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1596 91),(R (R Z6137 u71 71) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),(R Z7142 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1124 85),Z5321,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1892 101),Z6666,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2834,(R Z7661 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3860,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1307,(R Z5634 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2252 108),(R Z6853 u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z705,(R Z4771 u8 8),Z705,Z705⟩,⟨Z1507,(R Z6005 u68 68),Z1507,Z1507⟩,⟨Z2380,(R Z7010 u104 104),Z2380,Z2380⟩,Z3240⟩,⟨⟨Z826,Z4942,Z826,Z826⟩,⟨Z1627,Z6258,Z1627,Z1627⟩,⟨Z2639,(R Z7171 u71 71),Z2639,Z2639⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3707,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R Z1169 u21 21),Z5380,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1969 37),(R (R Z6732 u68 68) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2900,(R Z7707 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u10 Z567 10),Z3890,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1383 91),(R Z5747 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2270 108),(R Z6882 u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z728,(R Z4797 u8 8),Z728,Z728⟩,⟨Z1533,Z6054,Z1533,Z1533⟩,⟨Z2431,(R (R Z7060 u71 71) u104 104),Z2431,Z2431⟩,Z3274⟩,⟨⟨(R u18 (R Z907 u2 2) 18),(R Z5084 u56 56),(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨Z1651,Z6338,Z1651,Z1651⟩,⟨(R (R u52 Z2668 52) u56 56),Z7364,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3445⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3756,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5414 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6773 u68 68),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),Z7786,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z648,Z4271,Z648,Z648⟩,⟨(R u27 Z1402 27),(R Z5858 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),Z6923,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3175⟩,⟨⟨(R Z772 u71 71),(R Z4828 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1553,Z6094,Z1553,Z1553⟩,⟨(R u108 Z2462 108),(R (R Z7110 u71 71) u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3304⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),(R Z5144 u56 56),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6474,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u101 Z2740 101),Z7428,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3602,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1095,Z5239,Z1095,Z1095⟩,⟨(R u52 Z1828 52),(R Z6606 u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2801,Z7482,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1251,Z5580,Z1251,Z1251⟩,⟨(R u98 Z2160 98),(R Z6827 u68 68),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z683 10),(R Z4753 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u85 Z1482 85),(R Z5982 u68 68),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2361,Z6980,Z2361,Z2361⟩,Z3205⟩,⟨⟨Z811,(R Z4887 u8 8),Z811,Z811⟩,⟨Z1606,(R Z6146 u71 71),Z1606,Z1606⟩,⟨(R u52 (R u18 Z2554 18) 52),(R (R Z7147 u71 71) u104 104),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1131 85),Z5341,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z6713 u68 68) u71 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2841,(R Z7666 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z5649 u56 56),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u108 Z2258 108),(R (R Z6858 u68 68) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u52 Z3063 52)⟩,⟨⟨Z712,(R Z4784 u8 8),Z712,Z712⟩,⟨Z1512,(R Z6010 u68 68),Z1512,Z1512⟩,⟨Z2388,(R Z7015 u104 104),Z2388,Z2388⟩,Z3257⟩,⟨⟨Z830,(R Z5038 u56 56),Z830,Z830⟩,⟨Z1631,(R Z6263 u104 104),Z1631,Z1631⟩,⟨(R Z2645 u116 116),Z7304,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3388⟩⟩,⟨⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u85 Z1178 85),Z5395,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1973 37),(R (R Z6739 u68 68) u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7720,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4007 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1388 91),(R Z5775 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),(R Z6889 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z735,(R Z4801 u8 8),Z735,Z735⟩,⟨Z1539,Z6068,Z1539,Z1539⟩,⟨Z2435,(R Z7066 u71 71),Z2435,Z2435⟩,Z3283⟩,⟨⟨(R u27 Z941 27),Z5089,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,Z6450,Z1655,Z1655⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7371 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3463⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3786,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1231,Z5433,Z1231,Z1231⟩,⟨Z2086,(R Z6778 u68 68),Z2086,Z2086⟩,⟨(R u121 Z2943 121),Z7795,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4467,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1423 91),(R Z5869 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6930,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3186⟩,⟨⟨Z777,(R Z4837 u8 8),Z777,Z777⟩,⟨(R u27 Z1560 27),Z6099,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2468 108),(R Z7116 u71 71),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3310⟩,⟨⟨(R u52 Z1008 52),Z5154,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1773,Z6486,Z1773,Z1773⟩,⟨Z2753,(R Z7436 u104 104),Z2753,Z2753⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1109,(R Z5294 u56 56),Z1109,Z1109⟩,⟨(R u37 Z1879 37),(R Z6617 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2805,Z7637,Z2805,Z2805⟩⟩,⟨⟨(R u10 Z465 10),Z3833,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5594 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2194 u44 44),(R Z6833 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z687,(R Z4758 u8 8),Z687,Z687⟩,⟨Z1496,(R Z5993 u68 68),Z1496,Z1496⟩,⟨Z2369,Z6989,Z2369,Z2369⟩,Z3209⟩,⟨⟨Z815,(R (R Z4900 u8 8) u56 56),Z815,Z815⟩,⟨Z1618,(R Z6160 u71 71),Z1618,Z1618⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7158 u71 71),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R Z5348 u56 56),Z1141,Z1141⟩,⟨(R u101 Z1939 101),(R Z6720 u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2854,Z7679,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z546 91),Z3879,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z5689 u56 56),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2262 108),(R Z6869 u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z719 u74 74),(R Z4788 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1518,(R Z6022 u68 68),Z1518,Z1518⟩,⟨Z2398,Z7026,Z2398,Z2398⟩,Z3262⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5060,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1642,Z6282,Z1642,Z1642⟩,⟨(R u52 Z2651 52),Z7337,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3743,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u85 Z1189 85),Z5401,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1998 101),(R (R Z6745 u68 68) u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),Z7731,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,⟨(R u91 Z1393 91),(R Z5798 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2284 37),(R Z6895 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z744,(R (R Z4809 u8 8) u56 56),Z744,Z744⟩,⟨Z1543,(R Z6072 u104 104),Z1543,Z1543⟩,⟨Z2443,(R Z7073 u71 71),Z2443,Z2443⟩,Z3291⟩,⟨⟨(R u91 Z977 91),Z5119,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6459,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2708 37),(R Z7376 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3471⟩⟩,⟨⟨⟨Z326,Z3799,Z326,Z326⟩,⟨Z1236,(R Z5439 u56 56),Z1236,Z1236⟩,⟨(R u121 Z2106 121),(R (R Z6785 u68 68) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),(R Z7807 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4563,Z671,Z671⟩,⟨(R u91 Z1427 91),(R Z5953 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,(R Z6938 u104 104),Z2329,Z2329⟩,Z3193⟩,⟨⟨Z784,(R Z4847 u8 8),Z784,Z784⟩,⟨(R u27 Z1571 27),(R Z6110 u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2477,(R Z7122 u71 71),Z2477,Z2477⟩,Z3315⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5177,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z1789,(R Z6501 u104 104),Z1789,Z1789⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7453 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1072 85),Z5191,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1813 u97 97),Z6524,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2786,(R Z7467 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z404 u68 68) u71 71) u104 104),Z3813,(R (R (R Z404 u68 68) u71 71) u104 104),(R (R (R Z404 u68 68) u71 71) u104 104)⟩,⟨Z1243,Z5462,Z1243,Z1243⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z6792 u68 68),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u57 Z2953 57),(R Z7816 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4734 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1447,(R (R Z5960 u68 68) u71 71),Z1447,Z1447⟩,⟨(R Z2351 u38 38),Z6945,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3198⟩,⟨⟨Z796,(R Z4858 u8 8),Z796,Z796⟩,⟨(R u91 Z1590 91),(R Z6128 u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),(R (R Z7137 u71 71) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3323⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R u18 Z1114 18),Z5317,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6624 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2829 u56 56),Z7655,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3854,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5607,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2205 108),(R (R Z6848 u68 68) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z699,(R Z4766 u8 8),Z699,Z699⟩,⟨Z1504,(R (R Z5998 u68 68) u104 104),Z1504,Z1504⟩,⟨Z2377,Z7006,Z2377,Z2377⟩,Z3233⟩,⟨⟨Z821,Z4908,Z821,Z821⟩,⟨Z1623,Z6246,Z1623,Z1623⟩,⟨Z2606,(R Z7165 u71 71),Z2606,Z2606⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3696,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1158,Z5366,Z1158,Z1158⟩,⟨(R u37 Z1960 37),(R Z6728 u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2887,Z7702,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z558 91),Z3884,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R Z5734 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2267 108),(R Z6876 u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z724,(R Z4794 u8 8),Z724,Z724⟩,⟨Z1526,Z6040,Z1526,Z1526⟩,⟨Z2428,(R Z7053 u71 71),Z2428,Z2428⟩,Z3268⟩,⟨⟨(R u18 Z901 18),Z5081,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1648,(R Z6318 u104 104),Z1648,Z1648⟩,⟨(R u52 Z2662 52),Z7350,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3437⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3750,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1212,Z5411,Z1212,Z1212⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6768 u68 68),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2935 121),(R Z7775 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z644,Z4187,Z644,Z644⟩,⟨(R u27 Z1399 27),(R Z5848 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),Z6917,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3172⟩,⟨⟨Z757,(R Z4815 u8 8),Z757,Z757⟩,⟨Z1549,Z6082,Z1549,Z1549⟩,⟨Z2451,(R Z7080 u71 71),Z2451,Z2451⟩,Z3299⟩,⟨⟨(R u52 Z999 52),Z5126,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u98 Z1758 98),(R Z6464 u104 104),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u101 Z2734 101),Z7395,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5209,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1818,(R Z6571 u104 104),Z1818,Z1818⟩,⟨Z2796,Z7478,Z2796,Z2796⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3818,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1248,(R Z5503 u56 56),Z1248,Z1248⟩,⟨(R u108 (R u98 Z2154 98) 108),(R Z6823 u68 68),(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,⟨(R u121 Z2974 121),Z7836,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z680,(R (R Z4747 u8 8) u56 56),Z680,Z680⟩,⟨(R Z1473 u21 21),(R Z5968 u68 68),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2355 u38 38),Z6976,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3202⟩,⟨⟨(R Z803 u8 8),(R Z4883 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),(R (R Z6138 u71 71) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2537 u97 97),(R Z7143 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1125 85),Z5322,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1895 101),Z6678,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2837,(R Z7662 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3861,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u18 (R u10 Z1321 10) 18),(R Z5639 u56 56),(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R u108 Z2253 108),(R Z6854 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z706,(R Z4773 u8 8),Z706,Z706⟩,⟨Z1509,(R Z6006 u68 68),Z1509,Z1509⟩,⟨Z2381,(R Z7011 u104 104),Z2381,Z2381⟩,Z3245⟩,⟨⟨Z827,Z4945,Z827,Z827⟩,⟨Z1628,Z6260,Z1628,Z1628⟩,⟨(R Z2641 u116 116),Z7298,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3710,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1170 u21 21),Z5381,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1970 37),(R (R Z6733 u68 68) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7709 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z576 10),Z3891,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1384 91),(R Z5748 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2271 108),(R Z6883 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z729,(R Z4798 u8 8),Z729,Z729⟩,⟨Z1534,Z6055,Z1534,Z1534⟩,⟨Z2432,(R Z7062 u71 71),Z2432,Z2432⟩,Z3276⟩,⟨⟨(R u18 (R Z908 u2 2) 18),Z5085,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨Z1652,Z6340,Z1652,Z1652⟩,⟨(R (R u52 Z2669 52) u56 56),Z7367,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3446⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3757,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5418,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2064,(R Z6774 u68 68),Z2064,Z2064⟩,⟨(R u121 Z2940 121),Z7788,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z654,Z4319,Z654,Z654⟩,⟨(R u27 Z1404 27),(R Z5859 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),(R Z6924 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3178⟩,⟨⟨(R Z774 u71 71),(R Z4831 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1554 27),Z6096,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,(R Z7112 u71 71),Z2464,Z2464⟩,Z3305⟩,⟨⟨(R u18 Z1003 18),Z5146,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6476,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7429,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1106 18),Z5240,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u52 Z1837 52),(R Z6608 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2802,Z7486,Z2802,Z2802⟩⟩,⟨⟨(R Z455 u74 74),Z3824,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1252,(R Z5583 u56 56),Z1252,Z1252⟩,⟨Z2170,(R Z6828 u68 68),Z2170,Z2170⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z684 10),(R Z4755 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u85 Z1487 85),(R Z5984 u68 68),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2362,Z6983,Z2362,Z2362⟩,Z3206⟩,⟨⟨Z812,(R Z4888 u8 8),Z812,Z812⟩,⟨Z1608,(R Z6150 u71 71),Z1608,Z1608⟩,⟨(R u18 Z2559 18),(R (R Z7149 u71 71) u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1135,Z5342,Z1135,Z1135⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z6715 u68 68),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2842,Z7673,Z2842,Z2842⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1355 u82 82),Z5652,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2259 108),(R (R Z6860 u68 68) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u52 Z3067 52)⟩,⟨⟨Z713,(R Z4785 u8 8),Z713,Z713⟩,⟨Z1513,(R Z6012 u68 68),Z1513,Z1513⟩,⟨Z2389,Z7022,Z2389,Z2389⟩,Z3258⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z5052 u56 56),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1635,(R Z6264 u104 104),Z1635,Z1635⟩,⟨Z2646,Z7332,Z2646,Z2646⟩,Z3390⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3721,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1181,Z5397,Z1181,Z1181⟩,⟨(R u37 Z1974 37),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7721,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4033 u8 8) u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1389 91),(R Z5779 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R Z6890 u71 71),Z2276,Z2276⟩,(R u121 Z3142 121)⟩,⟨⟨Z738,(R Z4802 u8 8),Z738,Z738⟩,⟨Z1540,(R Z6069 u104 104),Z1540,Z1540⟩,⟨Z2437,(R Z7067 u71 71),Z2437,Z2437⟩,(R Z3285 u56 56)⟩,⟨⟨(R u27 Z945 27),Z5100,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1656,Z6452,Z1656,Z1656⟩,⟨Z2700,(R Z7372 u104 104),Z2700,Z2700⟩,Z3465⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3792,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1233,Z5436,Z1233,Z1233⟩,⟨(R u121 Z2093 121),(R Z6781 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),(R Z7803 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4515,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1424 91),(R Z5870 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6931,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3187⟩,⟨⟨Z778,(R Z4838 u8 8),Z778,Z778⟩,⟨(R u27 Z1565 27),Z6100,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2471,(R Z7117 u71 71),Z2471,Z2471⟩,Z3311⟩,⟨⟨(R u52 Z1009 52),(R Z5174 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1786,Z6490,Z1786,Z1786⟩,⟨Z2758,Z7438,Z2758,Z2758⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,Z5306,Z1110,Z1110⟩,⟨(R u37 Z1880 37),(R Z6618 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,Z7640,Z2806,Z2806⟩⟩,⟨⟨(R u10 Z471 10),Z3835,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5596,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2197 108),(R Z6834 u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z688 10),(R Z4760 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1500,(R Z5994 u68 68),Z1500,Z1500⟩,⟨Z2371,Z6990,Z2371,Z2371⟩,Z3210⟩,⟨⟨Z817,(R Z4901 u8 8),Z817,Z817⟩,⟨Z1619,(R Z6162 u71 71),Z1619,Z1619⟩,⟨Z2594,(R Z7160 u71 71),Z2594,Z2594⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3690,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1147 u82 82),Z5350,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1940 101),(R Z6722 u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2855,Z7680,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z550 91),Z3880,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1363 27),(R Z5703 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2263 108),(R Z6871 u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z720 u74 74),(R Z4789 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1521,(R Z6026 u68 68),Z1521,Z1521⟩,⟨Z2401,Z7028,Z2401,Z2401⟩,Z3263⟩,⟨⟨(R u18 Z884 18),Z5073,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1643,Z6284,Z1643,Z1643⟩,⟨(R u52 Z2655 52),Z7340,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3417⟩⟩,⟨⟨⟨Z284,Z3745,Z284,Z284⟩,⟨(R Z1199 u71 71),Z5402,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z6746 u68 68) u71 71),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2931 121),(R Z7770 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z639,Z4147,Z639,Z639⟩,⟨Z1394,(R Z5813 u56 56),Z1394,Z1394⟩,⟨(R u37 Z2285 37),(R Z6896 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3155⟩,⟨⟨Z747,(R Z4810 u8 8),Z747,Z747⟩,⟨Z1544,Z6077,Z1544,Z1544⟩,⟨Z2444,(R (R Z7074 u71 71) u104 104),Z2444,Z2444⟩,Z3292⟩,⟨⟨(R u91 Z980 91),Z5120,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6460,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2714 37),Z7383,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3472⟩⟩,⟨⟨⟨Z393,Z3803,Z393,Z393⟩,⟨Z1237,Z5441,Z1237,Z1237⟩,⟨(R Z2112 u97 97),(R Z6787 u68 68),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2949 57),(R Z7809 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4659 u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1428 91),(R Z5954 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,Z6940,Z2332,Z2332⟩,Z3194⟩,⟨⟨Z787,(R Z4852 u8 8),Z787,Z787⟩,⟨(R u91 Z1580 91),(R Z6112 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2480 108),(R Z7123 u71 71),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3316⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5184,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z1791,(R Z6502 u104 104),Z1791,Z1791⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7462 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1077 85),Z5193,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1814 u97 97),Z6526,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2790,Z7474,Z2790,Z2790⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z3814,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1244,(R Z5469 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2144 108),(R Z6818 u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2954 57),(R Z7817 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4735 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1468 u21 21),(R Z5965 u68 68),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2352,Z6971,Z2352,Z2352⟩,Z3199⟩,⟨⟨(R Z798 u8 8),(R Z4861 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1591 91),(R Z6134 u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2523 121),(R Z7139 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1115,Z5318,Z1115,Z1115⟩,⟨(R u101 Z1889 101),Z6654,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2830 u56 56),Z7657,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3858,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5612,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,(R Z6850 u68 68),Z2222,Z2222⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z700,(R Z4767 u8 8),Z700,Z700⟩,⟨Z1505,(R (R Z5999 u68 68) u104 104),Z1505,Z1505⟩,⟨Z2378,Z7007,Z2378,Z2378⟩,Z3234⟩,⟨⟨Z823,(R Z4933 u56 56),Z823,Z823⟩,⟨Z1625,Z6250,Z1625,Z1625⟩,⟨Z2620,(R Z7166 u71 71),Z2620,Z2620⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3699,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1167,(R Z5369 u56 56),Z1167,Z1167⟩,⟨(R u37 Z1961 37),(R Z6729 u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2889,Z7703,Z2889,Z2889⟩⟩,⟨⟨Z560,Z3886,Z560,Z560⟩,⟨(R u91 Z1381 91),Z5736,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2268 108),(R Z6877 u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z726,(R (R Z4795 u8 8) u56 56),Z726,Z726⟩,⟨Z1529,Z6042,Z1529,Z1529⟩,⟨Z2429,(R Z7056 u71 71),Z2429,Z2429⟩,Z3270⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z5082,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨Z1649,(R Z6319 u104 104),Z1649,Z1649⟩,⟨(R u52 Z2663 52),Z7351,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3441⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3752,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1222 u8 8),(R Z5412 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6770 u68 68),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2936 121),Z7782,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z645,(R Z4239 u56 56),Z645,Z645⟩,⟨(R u27 Z1400 27),(R Z5849 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z6920,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3173⟩,⟨⟨Z760,(R Z4826 u8 8),Z760,Z760⟩,⟨Z1550,Z6084,Z1550,Z1550⟩,⟨Z2455,(R Z7107 u71 71),Z2455,Z2455⟩,Z3301⟩,⟨⟨(R u18 Z1000 18),Z5127,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6470,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7423,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5220,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u52 Z1824 52),(R Z6572 u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2797,Z7480,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z417 1),Z3820,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1249,(R Z5505 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2155 108),(R Z6824 u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2975 121),Z7840,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z681,(R Z4751 u8 8),Z681,Z681⟩,⟨(R u85 Z1475 85),(R Z5970 u68 68),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2358,Z6977,Z2358,Z2358⟩,Z3203⟩,⟨⟨Z804,(R (R Z4885 u8 8) u56 56),Z804,Z804⟩,⟨(R u91 Z1598 91),(R (R Z6139 u71 71) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,(R Z7144 u71 71),Z2541,Z2541⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3661,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1129 85),(R Z5323 u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1896 101),Z6702,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2839,(R Z7664 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u18 (R u10 Z1324 10) 18),(R Z5643 u56 56),(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R u108 Z2255 108),(R Z6855 u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z707,(R Z4774 u8 8),Z707,Z707⟩,⟨Z1510,(R Z6008 u68 68),Z1510,Z1510⟩,⟨Z2382,(R Z7013 u104 104),Z2382,Z2382⟩,Z3246⟩,⟨⟨Z828,Z4953,Z828,Z828⟩,⟨Z1629,(R Z6261 u104 104),Z1629,Z1629⟩,⟨(R Z2642 u116 116),(R Z7299 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3385⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3716,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1175 85),(R Z5386 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1971 37),(R (R Z6736 u68 68) u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7710 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z577 10),(R Z3983 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1385 91),(R Z5749 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2272 108),(R Z6885 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z732,(R Z4799 u8 8),Z732,Z732⟩,⟨Z1535,Z6057,Z1535,Z1535⟩,⟨Z2433,(R Z7063 u71 71),Z2433,Z2433⟩,Z3277⟩,⟨⟨(R u18 (R Z909 u2 2) 18),Z5086,(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨Z1653,Z6342,Z1653,Z1653⟩,⟨(R (R u52 Z2670 52) u56 56),Z7368,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3447⟩⟩,⟨⟨⟨Z318,Z3760,Z318,Z318⟩,⟨(R (R Z1227 u8 8) u56 56),Z5431,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),(R Z6776 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2941 121),Z7789,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z660,Z4327,Z660,Z660⟩,⟨(R u91 Z1421 91),(R Z5863 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z6926,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3180⟩,⟨⟨(R Z775 u71 71),(R (R Z4834 u8 8) u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1558 27),Z6097,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2465,(R Z7113 u71 71),Z2465,Z2465⟩,Z3307⟩,⟨⟨(R u52 (R u18 Z1004 18) 52),Z5147,(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6482,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7431,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3604,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1107 18),Z5242,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R Z6610 u104 104),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨Z2803,Z7634,Z2803,Z2803⟩⟩,⟨⟨(R u10 Z460 10),Z3825,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1253,Z5587,Z1253,Z1253⟩,⟨Z2181,(R Z6830 u68 68),Z2181,Z2181⟩,(R u121 Z2979 121)⟩,⟨⟨Z685,(R Z4756 u8 8),Z685,Z685⟩,⟨(R u85 Z1488 85),(R Z5986 u68 68),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2365,(R Z6984 u104 104),Z2365,Z2365⟩,Z3207⟩,⟨⟨Z813,(R (R Z4898 u8 8) u56 56),Z813,Z813⟩,⟨Z1610,(R Z6158 u71 71),Z1610,Z1610⟩,⟨(R u98 Z2573 98),(R (R Z7150 u71 71) u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1136,Z5345,Z1136,Z1136⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z6716 u68 68),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2850,Z7675,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1356 u74 74),(R Z5659 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2260 108),(R (R Z6861 u68 68) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u52 Z3070 52)⟩,⟨⟨Z717,(R Z4786 u8 8),Z717,Z717⟩,⟨Z1514,(R Z6018 u68 68),Z1514,Z1514⟩,⟨Z2392,Z7024,Z2392,Z2392⟩,Z3259⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z5053 u56 56),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1640,Z6270,Z1640,Z1640⟩,⟨(R u52 Z2649 52),Z7334,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3412⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3724,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1183,(R Z5399 u56 56),Z1183,Z1183⟩,⟨(R u101 Z1995 101),(R (R Z6742 u68 68) u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2924 57),Z7724,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4035 u8 8) u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1390 91),(R Z5783 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R Z6892 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z739,(R Z4806 u8 8),Z739,Z739⟩,⟨Z1541,(R Z6070 u104 104),Z1541,Z1541⟩,⟨Z2438,(R Z7070 u71 71),Z2438,Z2438⟩,(R Z3288 u56 56)⟩,⟨⟨(R u27 Z954 27),Z5115,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1657,Z6457,Z1657,Z1657⟩,⟨(R u37 Z2703 37),(R Z7374 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3469⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3794,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1234,Z5437,Z1234,Z1234⟩,⟨(R u121 Z2100 121),(R Z6782 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),(R Z7805 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4539 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5871 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z6934,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3188⟩,⟨⟨Z781,(R Z4842 u8 8),Z781,Z781⟩,⟨(R u27 Z1566 27),(R Z6105 u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2473 108),(R Z7119 u71 71),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3313⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5175,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1787,Z6498,Z1787,Z1787⟩,⟨Z2762,Z7441,Z2762,Z2762⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,(R Z5309 u56 56),Z1111,Z1111⟩,⟨(R u37 Z1881 37),(R Z6619 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2821,Z7641,Z2821,Z2821⟩⟩,⟨⟨(R u10 Z472 10),Z3837,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5603,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2198 108),(R Z6836 u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z2998⟩,⟨⟨(R u10 Z689 10),(R Z4761 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1501,(R Z5995 u68 68),Z1501,Z1501⟩,⟨Z2374,(R Z7001 u104 104),Z2374,Z2374⟩,Z3211⟩,⟨⟨Z818,(R Z4902 u8 8),Z818,Z818⟩,⟨Z1620,(R Z6164 u71 71),Z1620,Z1620⟩,⟨(R u52 Z2597 52),(R Z7161 u71 71),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3372⟩⟩,⟨⟨⟨Z149,Z3691,Z149,Z149⟩,⟨Z1148,Z5352,Z1148,Z1148⟩,⟨(R u101 Z1941 101),(R (R Z6723 u68 68) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2856,Z7685,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z554 91),Z3881,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),(R Z5704 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2264 108),(R Z6872 u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z721,(R Z4790 u8 8),Z721,Z721⟩,⟨Z1523,(R Z6030 u71 71),Z1523,Z1523⟩,⟨Z2404,Z7029,Z2404,Z2404⟩,Z3264⟩,⟨⟨(R u18 Z885 18),Z5075,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨Z1645,Z6302,Z1645,Z1645⟩,⟨(R u52 Z2656 52),Z7344,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3418⟩⟩,⟨⟨⟨Z285,Z3746,Z285,Z285⟩,⟨Z1201,(R Z5404 u56 56),Z1201,Z1201⟩,⟨Z2016,(R (R Z6747 u68 68) u71 71),Z2016,Z2016⟩,⟨(R u121 Z2932 121),(R Z7771 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z640,Z4171,Z640,Z640⟩,⟨(R u27 Z1395 27),(R Z5819 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),(R Z6898 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3158⟩,⟨⟨Z751,(R Z4811 u8 8),Z751,Z751⟩,⟨Z1546,Z6078,Z1546,Z1546⟩,⟨Z2445,(R Z7076 u71 71),Z2445,Z2445⟩,Z3294⟩,⟨⟨(R u91 Z982 91),(R Z5123 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6461 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2722 u21 21),Z7385,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3475⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u71 71) u104 104),Z3805,(R (R (R Z401 u68 68) u71 71) u104 104),(R (R (R Z401 u68 68) u71 71) u104 104)⟩,⟨Z1239,Z5442,Z1239,Z1239⟩,⟨Z2117,(R Z6788 u68 68),Z2117,Z2117⟩,⟨(R u57 Z2950 57),(R Z7810 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z673,(R Z4715 u56 56),Z673,Z673⟩,⟨(R u91 Z1429 91),(R Z5955 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2333,Z6941,Z2333,Z2333⟩,Z3195⟩,⟨⟨Z789,(R (R Z4855 u8 8) u56 56),Z789,Z789⟩,⟨(R u91 Z1584 91),(R Z6122 u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2485 u104 104),(R Z7125 u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3317⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z5187 u56 56),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1799,(R Z6503 u104 104),Z1799,Z1799⟩,⟨(R Z2778 u38 38),(R Z7463 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5195,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1815 u97 97),(R Z6569 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2792,Z7476,Z2792,Z2792⟩⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,⟨Z1246,(R Z5490 u56 56),Z1246,Z1246⟩,⟨(R u108 (R u98 Z2145 98) 108),(R Z6820 u68 68),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨(R u57 Z2956 57),Z7834,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4738 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1469 u21 21),(R Z5966 u68 68),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2353 u38 38),Z6973,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3200⟩,⟨⟨(R Z799 u8 8),(R (R Z4864 u8 8) u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),(R Z6136 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),(R Z7140 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1123 85),Z5320,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1891 101),Z6662,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2831 u56 56),Z7658,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z3859,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5613 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2251 108),(R Z6851 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z701,(R Z4768 u8 8),Z701,Z701⟩,⟨Z1506,(R (R Z6000 u68 68) u104 104),Z1506,Z1506⟩,⟨Z2379,Z7008,Z2379,Z2379⟩,Z3239⟩,⟨⟨Z825,Z4937,Z825,Z825⟩,⟨Z1626,Z6252,Z1626,Z1626⟩,⟨Z2632,(R Z7170 u71 71),Z2632,Z2632⟩,Z3380⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3706,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1168,(R Z5378 u56 56),Z1168,Z1168⟩,⟨(R u37 Z1962 37),(R Z6730 u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2894,(R Z7706 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z565,Z3888,Z565,Z565⟩,⟨(R u91 Z1382 91),(R Z5743 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2269 108),(R Z6881 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z727,(R Z4796 u8 8),Z727,Z727⟩,⟨Z1530,Z6053,Z1530,Z1530⟩,⟨Z2430,(R Z7059 u71 71),Z2430,Z2430⟩,Z3271⟩,⟨⟨(R u18 (R Z906 u2 2) 18),Z5083,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨Z1650,(R Z6320 u104 104),Z1650,Z1650⟩,⟨(R u52 Z2667 52),(R Z7362 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3443⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3754,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5413 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2036 u8 8) u56 56),(R (R Z6771 u68 68) u104 104),(R (R Z2036 u8 8) u56 56),(R (R Z2036 u8 8) u56 56)⟩,⟨(R u121 Z2937 121),Z7784,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z647,Z4255,Z647,Z647⟩,⟨(R u27 Z1401 27),(R Z5857 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z6921,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3174⟩,⟨⟨(R Z771 u71 71),(R Z4827 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1552,Z6090,Z1552,Z1552⟩,⟨(R Z2461 u44 44),(R Z7109 u71 71),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3303⟩,⟨⟨(R u18 Z1001 18),Z5136,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6473,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u101 Z2738 101),(R Z7426 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3599,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5222,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1825,Z6582,Z1825,Z1825⟩,⟨Z2800,Z7481,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z443 65),Z3822,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1250,(R Z5538 u56 56),Z1250,Z1250⟩,⟨(R u108 (R u98 Z2157 98) 108),(R Z6826 u68 68),(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u121 Z2976 121),Z7842,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4752 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u85 Z1481 85),(R Z5972 u68 68),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2359,Z6979,Z2359,Z2359⟩,Z3204⟩,⟨⟨Z805,(R Z4886 u8 8),Z805,Z805⟩,⟨Z1603,(R (R Z6140 u71 71) u104 104),Z1603,Z1603⟩,⟨(R u18 Z2548 18),(R (R Z7146 u71 71) u104 104),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3663,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1130 85),Z5325,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1901 101),Z6706,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2840,(R Z7665 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u27 Z520 27),Z3868,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u18 (R u10 Z1327 10) 18),(R Z5648 u56 56),(R u18 (R u10 Z1327 10) 18),(R u18 (R u10 Z1327 10) 18)⟩,⟨(R u108 Z2257 108),(R (R Z6857 u68 68) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3052⟩,⟨⟨Z711,(R (R Z4780 u8 8) u56 56),Z711,Z711⟩,⟨Z1511,(R Z6009 u68 68),Z1511,Z1511⟩,⟨Z2386,(R Z7014 u104 104),Z2386,Z2386⟩,Z3251⟩,⟨⟨Z829,Z4985,Z829,Z829⟩,⟨Z1630,(R Z6262 u104 104),Z1630,Z1630⟩,⟨(R Z2644 u116 116),Z7301,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3386⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3718,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1176 85),(R Z5393 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1972 37),(R (R Z6737 u68 68) u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2909 u104 104),(R Z7711 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u10 Z579 10),(R Z3987 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1387 91),(R Z5770 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R Z6886 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z733,(R Z4800 u8 8),Z733,Z733⟩,⟨Z1536,Z6058,Z1536,Z1536⟩,⟨Z2434,(R Z7065 u71 71),Z2434,Z2434⟩,Z3280⟩,⟨⟨(R u27 Z938 27),Z5087,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1654,Z6344,Z1654,Z1654⟩,⟨(R (R u52 Z2672 52) u56 56),Z7369,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3449⟩⟩,⟨⟨⟨Z320,Z3763,Z320,Z320⟩,⟨Z1230,Z5432,Z1230,Z1230⟩,⟨(R u57 Z2076 57),(R Z6777 u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2942 121),Z7790,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4367,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1422 91),(R Z5865 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z6929,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3181⟩,⟨⟨(R Z776 u71 71),(R Z4836 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1559 27),Z6098,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2467 108),(R Z7115 u71 71),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3308⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z5152,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1765,Z6484,Z1765,Z1765⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7435,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1108 18),Z5246,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1878 37),(R Z6612 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2804,(R Z7635 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u10 Z462 10),Z3830,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1254,Z5593,Z1254,Z1254⟩,⟨(R Z2193 u44 44),(R (R Z6831 u68 68) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z686,(R Z4757 u8 8),Z686,Z686⟩,⟨(R u85 Z1493 85),(R Z5988 u68 68),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2367,Z6986,Z2367,Z2367⟩,Z3208⟩,⟨⟨Z814,(R (R Z4899 u8 8) u56 56),Z814,Z814⟩,⟨Z1617,(R Z6159 u71 71),Z1617,Z1617⟩,⟨(R u98 Z2584 98),(R (R Z7151 u71 71) u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1137,Z5347,Z1137,Z1137⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z6719 u68 68),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2853,Z7676,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5661,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2261 108),(R (R Z6862 u68 68) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z718 u74 74),(R Z4787 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1515,(R Z6020 u68 68),Z1515,Z1515⟩,⟨Z2394,Z7025,Z2394,Z2394⟩,Z3260⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5057,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1641,Z6274,Z1641,Z1641⟩,⟨(R u52 Z2650 52),(R Z7335 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3413⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3742,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1187 85),Z5400,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1996 101),(R (R Z6743 u68 68) u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2928 57),Z7730,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4123,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u91 Z1392 91),(R Z5785 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2281 37),(R (R Z6893 u71 71) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z742,(R Z4808 u8 8),Z742,Z742⟩,⟨Z1542,(R Z6071 u104 104),Z1542,Z1542⟩,⟨Z2439,(R Z7071 u71 71),Z2439,Z2439⟩,(R Z3290 u56 56)⟩,⟨⟨(R u91 Z967 91),Z5116,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,Z6458,Z1658,Z1658⟩,⟨(R u37 Z2706 37),(R Z7375 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3470⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3795,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1235,Z5438,Z1235,Z1235⟩,⟨(R u121 Z2102 121),(R Z6784 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,(R Z7806 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z670 u69 69),Z4561,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1426 91),Z5907,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z6935,Z2325,Z2325⟩,Z3192⟩,⟨⟨Z783,(R Z4844 u8 8),Z783,Z783⟩,⟨(R u27 Z1570 27),(R Z6106 u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2474 108),(R (R Z7120 u71 71) u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3314⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5176,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1788,Z6500,Z1788,Z1788⟩,⟨(R (R Z2774 u38 38) u56 56),Z7442,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3619,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u18 Z1112 18),Z5314,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1883 37),(R Z6620 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2824,(R Z7652 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z475 10),Z3839,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5604 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2201 108),(R Z6837 u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z690 10),(R (R Z4764 u8 8) u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1502,(R Z5996 u68 68),Z1502,Z1502⟩,⟨Z2375,Z7003,Z2375,Z2375⟩,Z3219⟩,⟨⟨Z819,(R Z4903 u8 8),Z819,Z819⟩,⟨Z1621,(R Z6166 u71 71),Z1621,Z1621⟩,⟨(R u52 Z2600 52),(R Z7162 u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3373⟩⟩,⟨⟨⟨Z161,Z3692,Z161,Z161⟩,⟨Z1154,(R Z5359 u56 56),Z1154,Z1154⟩,⟨Z1958,(R Z6725 u68 68),Z1958,Z1958⟩,⟨Z2857,(R Z7697 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z555 91),Z3882,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z5710,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2265 108),(R Z6873 u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z722 u74 74),(R Z4792 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1524,(R Z6032 u71 71),Z1524,Z1524⟩,⟨Z2406,Z7030,Z2406,Z2406⟩,Z3265⟩,⟨⟨(R u18 Z892 18),Z5077,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1646,Z6306,Z1646,Z1646⟩,⟨(R u52 Z2657 52),(R Z7345 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3420⟩⟩,⟨⟨⟨Z287,Z3747,Z287,Z287⟩,⟨Z1203,(R Z5408 u56 56),Z1203,Z1203⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6764 u68 68),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2933 121),(R Z7773 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z642,(R Z4175 u56 56),Z642,Z642⟩,⟨(R u27 Z1397 27),(R Z5843 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),(R Z6899 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3161⟩,⟨⟨Z753,(R Z4812 u8 8),Z753,Z753⟩,⟨Z1547,Z6079,Z1547,Z1547⟩,⟨Z2449,(R Z7077 u71 71),Z2449,Z2449⟩,Z3295⟩,⟨⟨Z989,Z5124,Z989,Z989⟩,⟨(R u98 Z1752 98),(R Z6462 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2729 101),Z7386,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3488⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u71 71) u104 104),Z3810,(R (R (R Z402 u68 68) u71 71) u104 104),(R (R (R Z402 u68 68) u71 71) u104 104)⟩,⟨Z1240,Z5443,Z1240,Z1240⟩,⟨(R u10 Z2124 10),(R Z6790 u68 68),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2951 57),(R Z7811 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z674,(R Z4719 u56 56),Z674,Z674⟩,⟨(R u91 Z1430 91),(R Z5956 u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,Z6943,Z2341,Z2341⟩,Z3196⟩,⟨⟨Z790,(R Z4856 u8 8),Z790,Z790⟩,⟨(R u91 Z1585 91),(R Z6124 u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2497 57),(R Z7126 u71 71),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3319⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R Z5188 u56 56),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z1808,(R Z6504 u104 104),Z1808,Z1808⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7465 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39049 ok39049)
