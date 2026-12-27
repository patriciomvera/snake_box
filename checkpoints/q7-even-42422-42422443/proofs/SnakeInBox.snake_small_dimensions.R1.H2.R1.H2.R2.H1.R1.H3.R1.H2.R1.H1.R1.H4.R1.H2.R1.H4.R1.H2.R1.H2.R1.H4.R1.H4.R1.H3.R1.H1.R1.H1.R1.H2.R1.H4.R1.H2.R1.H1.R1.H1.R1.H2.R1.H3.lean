import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 774702708455473176) (lf 2751766537) (lf 2751766537)) (node (lf 1486246157188972610) (lf 1144046258828066868) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639370194860933164) (lf 8707745985290935238668) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 6198790635083801870468) (lf 3539315) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362461225) (lf 900818891184865332) (lf 4362461225) (lf 4362461225)) (node (lf 14967038163) (lf 9395658764) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 131951865454620) (lf 1253401) (lf 1253401)) (node (lf 4228341787) (lf 7084387479601361141788) (lf 4228341787) (lf 4228341787)) (node (lf 12839492374438441811996) (lf 1062957276212330564) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768189) (lf 9445615761434799013924) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8191210140077751713934) (lf 1135006071473012788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 8265096200508301541416) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 7231970428395444469768) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171700928))) (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 1342104577880981538) (lf 954848892573876252) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14832738445) (lf 1144046259633373248) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 84671925010446) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716799950966136882) (lf 131954818285640) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430052505) (lf 846775145766289422) (lf 14430052505) (lf 14430052505)) (node (lf 16443547861) (lf 120959433146436) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194837147) (lf 1134993976845107230) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504365) (lf 9371954881531346681884) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1153057309192093790) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 8781532987974186729532) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 1035933476740448320) (lf 1335331) (lf 1335331)) (node (lf 532541) (lf 9372062974519473537064) (lf 532541) (lf 532541)) (node (lf 134706081079461) (lf 8707863076682223829000) (lf 134706081079461) (lf 134706081079461)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 4094009381) (lf 1026907586123563038) (lf 4094009381) (lf 4094009381)) (node (lf 1513262256791076936) (lf 1080990369439334496) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192058031) (lf 8117306060842591354894) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600770206283894702214) (lf 16107307147) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564851) (lf 1144052853481914492) (lf 1564851) (lf 1564851)) (node (lf 1117015867253129368) (lf 16577495108) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018041) (lf 140752387571806) (lf 17249018041) (lf 17249018041))) (node (node (lf 6241361933) (lf 1116985075893731368) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187765) (lf 7379562407478526738462) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862863) (lf 6936615357632695353352) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099733975230) (lf 999920069864292432) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413499043) (lf 1035944471856726100) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 9150449846254446313516) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 84671790792716) (lf 16040911015) (lf 16040911015)) (lf 3162395))) (node (node (node (lf 1171591) (lf 3178861) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 131952939237420) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 806222407751811080) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 8191345238716696985614) (lf 1007699) (lf 1007699))) (node (node (lf 14161240211) (lf 1035911486507892760) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 9150341751067296202780) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 98416626106394) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 8781532969282489057306) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080563215) (lf 864786795295408174) (lf 2080563215) (lf 2080563215)) (node (lf 139100905971885) (lf 7084360464600666636328) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338129) (lf 130851011411976) (lf 6510338129) (lf 6510338129)) (node (lf 14167680481138641207360) (lf 9445804944504986124382) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 8412526040113757855876) (lf 1144037459983581280) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 126457663258758) (lf 9372080991117006307372) (lf 126457663258758) (lf 126457663258758)) (node (lf 1925227) (lf 8707556834106585333772) (lf 1925227) (lf 1925227)) (lf 3309867)))) (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 335881) (lf 1035911486843437080) (lf 335881) (lf 335881)) (node (lf 1679499) (lf 9371810782835944980538) (lf 1679499) (lf 1679499)) (node (lf 139104396091627) (lf 999876089399083020) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7379454317793767399558) (lf 3449251) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 167130062766124) (lf 1135006071808557108) (lf 167130062766124) (lf 167130062766124)) (node (lf 1761431) (lf 846775145632071692) (lf 1761431) (lf 1761431)) (node (lf 8389566565) (lf 122056797306916) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893321) (lf 756691608145297438) (lf 10268893321) (lf 10268893321)) (node (lf 138001528627387) (lf 8412580074508629049372) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053766813) (lf 122057803939920) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 1071946878650286116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362330137) (lf 963872584167505978) (lf 4362330137) (lf 4362330137)) (node (lf 17114341567) (lf 9150593959243499175976) (lf 17114341567) (lf 17114341567)) (node (lf 7315693667) (lf 8191237149027105013768) (lf 7315693667) (lf 7315693667)) (lf 9482761497348356702400))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 1342130966965370914) (lf 131951865495580) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449747535) (lf 1080987069293789256) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368015970476) (lf 9530114062) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7527046280383705464964) (lf 85771571781660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 1144031962760986710) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239449) (lf 999897533097164814) (lf 15101239449) (lf 15101239449)) (node (lf 991351) (lf 140750642741316) (lf 991351) (lf 991351))) (node (node (lf 8043492070650799079562) (lf 810740301231980584) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860077) (lf 1117024659453181980) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 6051162634893771505672) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 990899676335702084) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15235080355) (lf 1144019867797536832) (lf 15235080355) (lf 15235080355)) (node (lf 8657575993) (lf 6862999537914772619308) (lf 8657575993) (lf 8657575993)) (node (lf 1099008066820260004) (lf 9445795890026731372552) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260685))) (node (node (node (lf 1105927) (lf 3293533) (lf 1105927) (lf 1105927)) (node (lf 7315365933) (lf 783718703803252776) (lf 7315365933) (lf 7315365933)) (node (lf 184724396580936) (lf 9298276029010826690656) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773452463) (lf 9445471634152094990350) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724190736521) (lf 138548129915004) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564823) (lf 1080987066072563736) (lf 1564823) (lf 1564823)) (node (lf 6241869907) (lf 2023504) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 6936714446720102334490) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 864785695783780396) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665309) (lf 1080973872335487006) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 8190993954647226564616) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 1062971565098647632) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 95119098552453) (lf 1008923973604081750) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940559313576148996) (lf 1080980470344876076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040425) (lf 9395896332) (lf 6913040425) (lf 6913040425)) (lf 3326235))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (node (lf 909359) (lf 837765197866680366) (lf 909359) (lf 909359)) (node (lf 1531287650685304900) (lf 806229004821676040) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007267) (lf 8781650056275731136526) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 711654512359882780) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 7084324429206577840156) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 990890335318802468) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 1071941381092147226) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87421577519247) (lf 131953073414190) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 8412553059507934543912) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838173) (lf 7231817306008113594376) (lf 8657838173) (lf 8657838173)) (lf 141304358969537)) (node (node (lf 3154436131) (lf 1135032459752079460) (lf 3154436131) (lf 3154436131)) (node (lf 5436416069) (lf 9150449847353957941294) (lf 5436416069) (lf 5436416069)) (node (lf 909419) (lf 738667310071709708) (lf 909419) (lf 909419)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 828755251310133384) (lf 711654512695427100) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925339) (lf 1080987068756918336) (lf 1925339) (lf 1925339)) (node (lf 139104127639725) (lf 8191345237617185357836) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269899) (lf 3375485) (lf 1269899) (lf 1269899)) (node (lf 434227) (lf 1135009370343440442) (lf 434227) (lf 434227)) (node (lf 15101255893) (lf 135799081926668) (lf 15101255893) (lf 15101255893)) (node (lf 7852433461) (lf 107764756545596) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673631771) (lf 864777999202385950) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 8412616103305648078876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 999920069864292403) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653501) (lf 8781641061171104284708) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509797401) (lf 1116994971498381370) (lf 6509797401) (lf 6509797401)) (node (lf 12819226783) (lf 1080989266169593896) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 990866690986868744) (lf 7315693605) (lf 7315693605)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 368653) (lf 756691608480841758) (lf 368653) (lf 368653)) (node (lf 7449731087) (lf 1080990367828721736) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324271) (lf 130851414065166) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1215997190170861574) (lf 94567664803884) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1098979476296319140) (lf 1144037460319125600) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950537) (lf 1153057303823384590) (lf 16711950537) (lf 16711950537)) (node (lf 2040055) (lf 15972810832) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 954855489308098600) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 7895981169550786134046) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 8117197971152999383048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985967) (lf 1153029265336959044) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 55528357437477) (lf 1026930675532202056) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115624304824) (lf 9297969755648862617644) (lf 106115624304824) (lf 106115624304824)) (node (lf 1099008066820014244) (lf 6936615359831718608908) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211535))) (node (node (node (lf 1543626759) (lf 3277151) (lf 1543626759) (lf 1543626759)) (node (lf 103915460010125) (lf 900812294115098664) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933395) (lf 1117024664285020260) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762365821102) (lf 882783597659455502) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9731948684) (lf 774702708119928856) (lf 9731948684) (lf 9731948684)) (node (lf 2023575) (lf 6420223628153316507676) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 15838666860) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 8191093043734633545754) (lf 16980599019) (lf 16980599019))) (node (node (lf 120956816408716) (lf 1008900880973979692) (lf 120956816408716) (lf 120956816408716)) (node (lf 139100906021021) (lf 1117024659587399710) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 84671522357256) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 1153051255569743952) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517413499013) (lf 1135024763170685014) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284611965060) (lf 1080987067414741036) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8121000009) (lf 130851279847436) (lf 8121000009) (lf 8121000009)) (lf 3326241))) (node (node (node (lf 9740205152083657170950) (lf 3260783) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458745999) (lf 1026916382216585262) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804037) (lf 882803942382665736) (lf 14832804037) (lf 14832804037)) (node (lf 2023603) (lf 103364428267546) (lf 2023603) (lf 2023603))) (node (node (lf 10268893319) (lf 810733704162213916) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 9297933718055750565916) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 882808893070671932) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 8781650062872800903194) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122608365592731) (lf 864790093830291508) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808193998979228) (lf 1080969474959999016) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821471) (lf 6936714436824497684488) (lf 17248821471) (lf 17248821471)) (lf 141304224686305)) (node (node (lf 11745419427) (lf 136355549110392) (lf 11745419427) (lf 11745419427)) (node (lf 1646789) (lf 1080987067548958766) (lf 1646789) (lf 1646789)) (node (lf 15906726115) (lf 8781388846397831544844) (lf 15906726115) (lf 15906726115)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 101166412497032) (lf 810733704497758236) (lf 101166412497032) (lf 101166412497032)) (node (lf 14832738501) (lf 1080989267780206656) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091597) (lf 8707863078881247084556) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 147337511141389) (lf 3539325) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466531) (lf 1116998270368809024) (lf 1466531) (lf 1466531)) (node (lf 15101255881) (lf 12013649934) (lf 15101255881) (lf 15101255881)) (node (lf 16712114357) (lf 129754989428796) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404369013426366930962) (lf 1008893187278503966) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 8412724189696705167388) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 1153042462899437660) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104127525053) (lf 9445732855025110859812) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1297089471254331416) (lf 954868683447631936) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1581121) (lf 1117024660258488360) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 8191345235418162102280) (lf 130307497681093) (lf 130307497681093)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 7315234853) (lf 864777999537930270) (lf 7315234853) (lf 7315234853)) (node (lf 16040845519) (lf 1080987070099095636) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538181550126) (lf 8781343811501069385742) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 87420906365063) (lf 102264246198330) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564857) (lf 138554572406908) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227720) (lf 12617932860) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2039929) (lf 130856648556636) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 1026913083346157608) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 9371720695450234617886) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862875) (lf 9445363544462503018504) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824383) (lf 9445723865418042146884) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274378863047984037892) (lf 1144024265844047944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922744) (lf 9150422824656682041388) (lf 140750441922744) (lf 140750441922744)) (node (lf 13208400242012121219110) (lf 8190993956846249820172) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326223))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 103365704188044) (lf 783720902826508332) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698602707) (lf 1144052859924365436) (lf 14698602707) (lf 14698602707)) (node (lf 16175186156) (lf 8781532962685419290638) (lf 16175186156) (lf 16175186156))) (node (node (lf 1812127763) (lf 954846693215076376) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 7822176177757792567324) (lf 3825639465) (lf 3825639465)) (node (lf 14967087323) (lf 17181335680) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 8191201130125690634266) (lf 17114816731) (lf 17114816731))) (node (node (lf 120958896808076) (lf 1116987274916986924) (lf 120958896808076) (lf 120958896808076)) (node (lf 106115557073053) (lf 8264916056523206393896) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051153) (lf 9127460872) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889394241) (lf 9445732885811436437596) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526040113757855906) (lf 131956428857440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503909065) (lf 1135039059036438572) (lf 15503909065) (lf 15503909065)) (node (lf 1621361843396968488) (lf 7231817308207136849932) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3326245))) (node (node (node (lf 110510650499205) (lf 3359091) (lf 110510650499205) (lf 110510650499205)) (node (lf 130854635823246) (lf 1135002773273673774) (lf 130854635823246) (lf 130854635823246)) (node (lf 1098999269653364932) (lf 1071955126732570632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859795) (lf 122056126218266) (lf 1859795) (lf 1859795))) (node (node (lf 10671546503) (lf 954848892238331932) (lf 10671546503) (lf 10671546503)) (node (lf 16711622809) (lf 6862999529118679597084) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861204) (lf 1062952874139287612) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852565098911132447113276) (lf 882795692287361060) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999886538786652302) (lf 1026919680415924276) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 8412616109902717845544) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 8191093033839028895752) (lf 15504023779) (lf 15504023779)) (lf 141303956250817)) (node (node (lf 8486285992611741450374) (lf 1144050654123114616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647235) (lf 1080969475765305396) (lf 647235) (lf 647235)) (node (lf 1126030764565946594) (lf 8781496932788888633356) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 335909) (lf 837753103238774808) (lf 335909) (lf 335909)) (node (lf 1695949) (lf 1080969476167958586) (lf 1695949) (lf 1695949)) (node (lf 1639378441399517228) (lf 8781532961585907662860) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362444841) (lf 1008905282241953844) (lf 4362444841) (lf 4362444841)) (node (lf 1761491) (lf 12013633548) (lf 1761491) (lf 1761491)) (node (lf 8121131109) (lf 107763145932836) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910025) (lf 1116978478823964700) (lf 1677910025) (lf 1677910025)) (node (lf 8254873627) (lf 9297996768450533867548) (lf 8254873627) (lf 8254873627)) (node (lf 139103322218715) (lf 1071964475467087940) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 990882084149657636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2080612377) (lf 1144013270727770164) (lf 2080612377) (lf 2080612377)) (node (lf 12953575611) (lf 1080980470076440616) (lf 12953575611) (lf 12953575611)) (node (lf 15772442787) (lf 8117414143935113560072) (lf 15772442787) (lf 15772442787)) (lf 9482770506747171569856))) (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 1342130966160048162) (lf 1008892088102420508) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15906480269) (lf 9298276011418640646208) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167116) (lf 90169483231246) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95118293049477) (lf 3277185) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716797751741530148) (lf 1117002668415320136) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711868569) (lf 882803942785318926) (lf 16711868569) (lf 16711868569)) (node (lf 16443547829) (lf 122058944790596) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 1144001176099864606) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504349) (lf 1080989265364287516) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701915) (lf 1153051258992459884) (lf 69825498701915) (lf 69825498701915)) (node (lf 9335178535360133824700) (lf 8707854098070271393852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 131954281373760) (lf 303139) (lf 303139)) (node (lf 8657575997) (lf 9372080988917983051816) (lf 8657575997) (lf 8657575997)) (node (lf 130307497435301) (lf 8781650052977196253192) (lf 130307497435301) (lf 130307497435301)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 131951999713310) (lf 3020201997) (lf 3020201997)) (node (lf 1513262256791076936) (lf 1117024664016584800) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735727) (lf 8191093037137563779086) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842263877932630150) (lf 16107307075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466535) (lf 6346436649659320827928) (lf 1466535) (lf 1466535)) (node (lf 1117015867118911640) (lf 655411) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1153058410315284664) (lf 130857722298476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241624093) (lf 1134999474403246120) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187757) (lf 7822284265248361283614) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862815) (lf 7231763262812585050120) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881518900173848766) (lf 1062970465587003472) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125905692565667) (lf 131955623551060) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 9298023798844391161900) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 90169349013516) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195163))) (node (node (node (lf 1237127) (lf 3195245) (lf 1237127) (lf 1237127)) (node (lf 385063) (lf 1116987275252531244) (lf 385063) (lf 385063)) (node (lf 51132995625029) (lf 1112467182413004808) (lf 51132995625029) (lf 51132995625029)) (node (lf 111830139851395718072385586) (lf 8707854072781503954958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 945853788618670227) (lf 131951597019160) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120639529) (lf 9297915703657241051164) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 846775147242684452) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 9445615755937240875034) (lf 2072701) (lf 2072701))) (node (node (lf 4228112399) (lf 963865987097739310) (lf 4228112399) (lf 4228112399)) (node (lf 139100905971869) (lf 1080962877890134056) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838175) (lf 140746616209416) (lf 8657838175) (lf 8657838175)) (lf 141304359002361)) (node (node (lf 2751782947) (lf 131956697292900) (lf 2751782947) (lf 2751782947)) (node (lf 126458200129670) (lf 7379508373079091216430) (lf 126458200129670) (lf 126458200129670)) (node (lf 7449976939) (lf 8781343810401557757964) (lf 7449976939) (lf 7449976939)) (lf 3326251)))) (node (node (node (node (lf 286727) (lf 3178813) (lf 286727) (lf 286727)) (node (lf 3825541129) (lf 131951597060120) (lf 3825541129) (lf 3825541129)) (node (lf 1794255) (lf 1080987068354265146) (lf 1794255) (lf 1794255)) (node (lf 132507057873069) (lf 1062926485121794060) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7379454317793767399556) (lf 3506553) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 167130062766120) (lf 864793392700719162) (lf 167130062766120) (lf 167130062766120)) (node (lf 14967038163) (lf 882803942651101196) (lf 14967038163) (lf 14967038163)) (node (lf 8389566549) (lf 129753378816036) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393353) (lf 774706006654812190) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 9150449837458353291292) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 135804584968272) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 1153011673150914596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509813785) (lf 1008908580441292858) (lf 6509813785) (lf 6509813785)) (node (lf 12819325103) (lf 9298167911833444024360) (lf 12819325103) (lf 12819325103)) (node (lf 6778806341) (lf 8707745983091911983112) (lf 6778806341) (lf 6778806341)) (lf 3162371))) (node (node (node (lf 729663413244969092) (lf 3244369) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1417261) (lf 1116978479159509020) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 8486529204579442917448) (lf 5436465167) (lf 5436465167)) (node (lf 9298226494919463764140) (lf 120955809267726) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046286980976582794) (lf 85771571191836) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846777897163571364) (lf 1026943870007279712) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711852233) (lf 1062947927880466446) (lf 16711852233) (lf 16711852233)) (node (lf 1040503) (lf 14764703824) (lf 1040503) (lf 1040503))) (node (node (lf 8043618172539944263818) (lf 837761898996252712) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860061) (lf 9372062967922403770396) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451359) (lf 6936606350433440595976) (lf 69825364451359) (lf 69825364451359)) (node (lf 69826438225983) (lf 999906875724660804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1017911383462019235) (lf 954873081494143048) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1056833) (lf 7084360466799689891884) (lf 1056833) (lf 1056833)) (node (lf 1062975421309026468) (lf 9445804897225986129928) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3342685) (lf 1006706695) (lf 1006706695)) (node (lf 7315234829) (lf 810740301567524904) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 7231970431693979353102) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 79724123619464) (lf 139647641542782) (lf 79724123619464) (lf 79724123619464)) (node (lf 2023615) (lf 1080989265095852056) (lf 2023615) (lf 2023615)) (node (lf 8255152219) (lf 14765416540) (lf 8255152219) (lf 8255152219)) (node (lf 8523833435) (lf 7231862351899992031258) (lf 8523833435) (lf 8523833435))) (node (node (lf 121508719730843) (lf 900814488306475052) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 1080987066475216926) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 8707502788712033533960) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841377) (lf 1071978764487606352) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125905692598437) (lf 1026938372113596502) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 8265105209906579554348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121016393) (lf 120955675049996) (lf 8121016393) (lf 8121016393)) (lf 3178785))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449468943) (lf 864786795630952494) (lf 7449468943) (lf 7449468943)) (node (lf 14832804051) (lf 806234502379896840) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 8781713106670514438158) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 756690508633669660) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 7379472334386467536924) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 1071955128611618852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 1153006175592775706) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606218076311) (lf 1116988374428614702) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697948) (lf 1080966176425066536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838161) (lf 693629114774667272) (lf 8657838161) (lf 8657838161)) (lf 141304358904033)) (node (node (lf 6912598055) (lf 1144039659006836836) (lf 6912598055) (lf 6912598055)) (node (lf 44535120437257) (lf 8265042160611307880494) (lf 44535120437257) (lf 44535120437257)) (node (lf 876643) (lf 8117306059743079727116) (lf 876643) (lf 876643)) (lf 3260721)))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 101166412513444) (lf 756690508969213980) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794187) (lf 9150593972437638709312) (lf 1794187) (lf 1794187)) (node (lf 139104396091621) (lf 8707854071681992327180) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 1008911879311720512) (lf 483379) (lf 483379)) (node (lf 14430150857) (lf 1062947927746248716) (lf 14430150857) (lf 14430150857)) (node (lf 16980582645) (lf 12617121852) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404224882845128286226) (lf 900806796221415454) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 1080973872201269276) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 999920075568562268) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224522429) (lf 9445723847825856102436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6510092317) (lf 1135009370007896122) (lf 6510092317) (lf 6510092317)) (node (lf 17114325167) (lf 9150611973642008690728) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 999873890375827464) (lf 7852564549) (lf 7852564549)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 892973) (lf 774706006990356510) (lf 892973) (lf 892973)) (node (lf 1827023) (lf 9150620998433449492552) (lf 1827023) (lf 1827023)) (node (lf 13503584176538450182222) (lf 6051225688587089690638) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1216014782356905990) (lf 95667176431662) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1098981675319574692) (lf 131956697333860) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101141145) (lf 12013748250) (lf 15101141145) (lf 15101141145)) (node (lf 2089207) (lf 17180917840) (lf 2089207) (lf 2089207))) (node (node (lf 1946378253) (lf 963862688562855976) (lf 1946378253) (lf 1946378253)) (node (lf 35738221912093) (lf 8264916051025648255006) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664121374) (lf 8190984947447971807240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887647) (lf 8191345268403510935620) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894308389) (lf 1035937874786959432) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231151800) (lf 7084387488397454164012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 7231763265011608305676) (lf 1892455) (lf 1892455)) (lf 3244303))) (node (node (node (lf 2617368583) (lf 3293535) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 1008898685172187176) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 1117024664419237990) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762097385646) (lf 8117450176030667472910) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731948680) (lf 810731505138958360) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361316282518) (lf 6862945485923151052828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6107586587) (lf 16577822828) (lf 6107586587) (lf 6107586587)) (node (lf 16980599003) (lf 8781388854094412939290) (lf 16980599003) (lf 16980599003))) (node (node (lf 120958896808090) (lf 1035922481624170540) (lf 120958896808090) (lf 120958896808090)) (node (lf 106115557138605) (lf 6641602578033813061672) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918370892693662) (lf 90169080578056) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023611969) (lf 1153052355081388112) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229502117) (lf 1144031962425442390) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 9371954890327439704108) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8120999977) (lf 140746884644876) (lf 8120999977) (lf 8120999977)) (lf 3195173))) (node (node (node (lf 9740205152083657170948) (lf 3285391) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 104465350049934) (lf 1035923581471342638) (lf 104465350049934) (lf 104465350049934)) (node (lf 16443482325) (lf 882780301741817864) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 107762474844186) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 837755301926486044) (lf 14429659287) (lf 14429659287)) (node (lf 16711688377) (lf 7084333436405832597532) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 882808889044140092) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 7231970443788607258660) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218043535) (lf 900818890849321012) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 9150449844055423057960) (lf 4362592315) (lf 4362592315)) (node (lf 17248821469) (lf 7231862342004387381256) (lf 17248821469) (lf 17248821469)) (lf 141304224686273)) (node (node (lf 15503515811) (lf 138554572365948) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 1144046258425413678) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 9445471633052583362572) (lf 16846266603) (lf 16846266603)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 3959808045) (lf 837755302262030364) (lf 3959808045) (lf 3959808045)) (node (lf 15906480325) (lf 9150611986836148224064) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091565) (lf 8781650055176219508748) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1206988891270258692) (lf 3359103) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466515) (lf 1135012668878323776) (lf 1466515) (lf 1466515)) (node (lf 16711950551) (lf 806229005224329230) (lf 16711950551) (lf 16711950551)) (node (lf 16980549861) (lf 130854501072956) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404369013426501148690) (lf 1035914785042776094) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026797) (lf 1080987066340999196) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811278492) (lf 1153057309057876060) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131228) (lf 8781713118765142343716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1297089473536049180) (lf 963875882702389312) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 532543) (lf 1135039058768003112) (lf 532543) (lf 532543)) (node (lf 130307497681061) (lf 8707854069482969071624) (lf 130307497681061) (lf 130307497681061)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 4094009357) (lf 900806796556959774) (lf 4094009357) (lf 4094009357)) (node (lf 14966972559) (lf 1144046260975550548) (lf 14966972559) (lf 14966972559)) (node (lf 110621361574202983892762670) (lf 6936714440123032567822) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 96217938927759) (lf 105562781081664) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515687) (lf 139654084034686) (lf 1515687) (lf 1515687)) (node (lf 1008923978503880856) (lf 13153894451) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 13872528070710259515448) (lf 140752253354076) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237069837) (lf 1035920282600914984) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 8264925058224903012382) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025195679) (lf 78074452492296) (lf 123710025195679) (lf 123710025195679)) (node (lf 140203773386943) (lf 8781650085962545086532) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414894044227608580) (lf 963886877818667092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140750441906360) (lf 9297996777246626889772) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911075) (lf 8707502790911056789516) (lf 16040911075) (lf 16040911075)) (lf 3375385))) (node (node (node (lf 1122439) (lf 3539303) (lf 1122439) (lf 1122439)) (node (lf 129754989961380) (lf 810742500590780460) (lf 129754989961380) (lf 129754989961380)) (node (lf 14430134419) (lf 630578718045208584) (lf 14430134419) (lf 14430134419)) (node (lf 17181843694) (lf 9445615749340171108366) (lf 17181843694) (lf 17181843694))) (node (node (lf 5570256915) (lf 963853892469833752) (lf 5570256915) (lf 5570256915)) (node (lf 3825639449) (lf 8264898035527627112476) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 806234503587856410) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 882790194729222170) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 1116987273641484332) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 1080958479843557416) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329693) (lf 120955406614536) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926620958785) (lf 8781713149551467921500) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412490009117514285188) (lf 131956428505155) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503909071) (lf 1144046258291195948) (lf 15503909071) (lf 15503909071)) (node (lf 1621351947657871400) (lf 693631313797922828) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3162411))) (node (node (node (lf 92919001391241) (lf 3391859) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176664227982) (lf 1144009972528431150) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 639588116323221516) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 129752707727386) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 1008892087766876188) (lf 14429708439) (lf 14429708439)) (node (lf 9150449853405299277976) (lf 7084360458003596869660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839366271999406669852) (lf 107764152664132) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792886373586534460) (lf 8117450188125295378468) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581552459926) (lf 1035926879670681652) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341807) (lf 8486403086197690269736) (lf 4228341807) (lf 4228341807)) (node (lf 15772459235) (lf 8707601867903835865096) (lf 15772459235) (lf 15772459235)) (lf 141303956119745)) (node (node (lf 1384489) (lf 1144052853146370172) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 9150449850652492824628) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 882782498147827724) (lf 1941613) (lf 1941613)) (lf 3359031))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 864774701003046936) (lf 2751766537) (lf 2751766537)) (node (lf 1794253) (lf 9150449853951027707962) (lf 1794253) (lf 1794253)) (node (lf 13429788191944845590572) (lf 9445615748240659480588) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7379454313395251101828) (lf 3375481) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369129474180087848) (lf 131953476108340) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1827031) (lf 9396215820) (lf 1827031) (lf 1827031)) (node (lf 8121131093) (lf 11006509092) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410057) (lf 1134992877333479452) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 7379562406379015110684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 1153057307447263300) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180221) (lf 999889283538616356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362330141) (lf 864793392365174842) (lf 4362330141) (lf 4362330141)) (node (lf 12953575599) (lf 9298113868637915480104) (lf 12953575599) (lf 12953575599)) (node (lf 1053968771944571042) (lf 882780299124572168) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9482770506746634698944))) (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370924) (lf 1026906486611935260) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695823) (lf 9372062987713613070400) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 103363622961166) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6346382602072256233604) (lf 3309953) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103916265447589) (lf 1008923973939626070) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101239497) (lf 98415820800014) (lf 15101239497) (lf 15101239497)) (node (lf 16443416757) (lf 129755526299716) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073901723) (lf 774711504212951080) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860085) (lf 9150611967044938924060) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 5239505895649074839560) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 8707863105269526151228) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11208532131) (lf 1116998270033264704) (lf 11208532131) (lf 11208532131)) (node (lf 8657575997) (lf 7084333445201925619756) (lf 8657575997) (lf 8657575997)) (node (lf 134705543946405) (lf 9445732839631948070920) (lf 134705543946405) (lf 134705543946405)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3195229) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 1144001176435408926) (lf 7315234853) (lf 7315234853)) (node (lf 184723389923400) (lf 1135039062526099552) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203773485287) (lf 8707601871202370748430) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7600842271574581174410) (lf 136349106659448) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1466519) (lf 6641584554839210524696) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 1466448) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 140753327095916) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 1144006673658003496) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 8412580075608140677150) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612375) (lf 639585919246123016) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 1071977664975962192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229436579) (lf 1135023663659057236) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910847266882) (lf 9371810775139363586092) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121016421) (lf 103363488743436) (lf 8121016421) (lf 8121016421)) (lf 3277083))) (node (node (node (lf 1368199) (lf 3244397) (lf 1368199) (lf 1368199)) (node (lf 516143) (lf 1135001673762045996) (lf 516143) (lf 516143)) (node (lf 64327672045637) (lf 12013600776) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023669) (lf 8781641049076476379150) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1134990678310223896) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 6641602571436743295004) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 882803944261713956) (lf 14967070875) (lf 14967070875)) (node (lf 70926889607261) (lf 990876586591518746) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 6375596047) (lf 1008901983371526190) (lf 6375596047) (lf 6375596047)) (node (lf 139100905906333) (lf 7084387486198430908456) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313297) (lf 6051225685288554807304) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002305)) (node (node (lf 3154452519) (lf 131956696973379) (lf 3154452519) (lf 3154452519)) (node (lf 126458200178822) (lf 7379562416274619760686) (lf 126458200178822) (lf 126458200178822)) (node (lf 8255283307) (lf 6936714439023520940044) (lf 8255283307) (lf 8255283307)) (lf 3178801)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 92919941079177) (lf 1116976280136253464) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925327) (lf 1080973874617188416) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 1071933684510752780) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1155211) (lf 3187075) (lf 1155211) (lf 1155211)) (node (lf 167130062749736) (lf 1008908580776837178) (lf 167130062749736) (lf 167130062749736)) (node (lf 14430134423) (lf 1112496869495832588) (lf 14430134423) (lf 14430134423)) (node (lf 8389566517) (lf 130852890460196) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165338640520) (lf 810734803673841694) (lf 101165338640520) (lf 101165338640520)) (node (lf 855787295844221082) (lf 9298023790048298139676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928797) (lf 135805658841168) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719037) (lf 8191345250811324891172) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6510092319) (lf 1035930178205564986) (lf 6510092319) (lf 6510092319)) (node (lf 12819325087) (lf 9371954888128416448552) (lf 12819325087) (lf 12819325087)) (node (lf 7852630117) (lf 8781532959386884407304) (lf 7852630117) (lf 7852630117)) (lf 3252619))) (node (node (node (lf 1089541) (lf 3260753) (lf 1089541) (lf 1089541)) (node (lf 368677) (lf 1134992877669023772) (lf 368677) (lf 368677)) (node (lf 7449862223) (lf 1080989268317077576) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007367613317292) (lf 122055320911886) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7527046286980775231620) (lf 86871083409438) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 131956428898400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295834777) (lf 1071955127135223822) (lf 14295834777) (lf 14295834777)) (node (lf 974951) (lf 14898937936) (lf 974951) (lf 974951))) (node (node (lf 8043618171440365453450) (lf 864783496760524840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 6862945487022662680606) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 7231754255613330292744) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634747966) (lf 1062957271447371844) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 963880280748900424) (lf 1351717) (lf 1351717)) (node (lf 141300197744829) (lf 8264952087519248678956) (lf 141300197744829) (lf 141300197744829)) (node (lf 1099004218327990436) (lf 78074720927756) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3326221))) (node (node (node (lf 1543577607) (lf 3162463) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 837761899331797032) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 8117414147233648443406) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 79724123619464) (lf 702645114081869848) (lf 79724123619464) (lf 79724123619464)) (node (lf 1368215) (lf 1144046256949018648) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 15838576691) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 738675006653104154) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730829) (lf 954857688331354156) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 1080989265498505246) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265145767599913156766) (lf 8781289765007005958152) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841345) (lf 1153043558988234832) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125906229469349) (lf 1035945571368353878) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 9371909854331165917228) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121016361) (lf 122055186694156) (lf 8121016361) (lf 8121016361)) (lf 3211553))) (node (node (node (lf 9740205143286557491204) (lf 3162479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468943) (lf 900815592649981998) (lf 7449468943) (lf 7449468943)) (node (lf 14295916741) (lf 846775145363636232) (lf 14295916741) (lf 14295916741)) (node (lf 2007219) (lf 9445804900524521013262) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 774704907143184412) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 8412490002516081475612) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1153019921904435236) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 8191345245313766752282) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 105014032031887) (lf 1135002772938129454) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 8265006128515753967656) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321437) (lf 8191047997842755108872) (lf 15101321437) (lf 15101321437)) (lf 141304358904001)) (node (node (lf 11745435815) (lf 1135033559263707238) (lf 11745435815) (lf 11745435815)) (node (lf 4899512329) (lf 1080973873409228846) (lf 4899512329) (lf 4899512329)) (node (lf 1007723) (lf 8191093036038052151308) (lf 1007723) (lf 1007723)) (lf 3309873)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92919873962120) (lf 774704907478728732) (lf 92919873962120) (lf 92919873962120)) (node (lf 1925259) (lf 9298167925027583557696) (lf 1925259) (lf 1925259)) (node (lf 132507057823949) (lf 8781641047976964751372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 147336437276676) (lf 3416479) (lf 147336437276676) (lf 147336437276676)) (node (lf 1482931) (lf 1026926277821235264) (lf 1482931) (lf 1482931)) (node (lf 16711868629) (lf 1153019920293822476) (lf 16711868629) (lf 16711868629)) (node (lf 16712114405) (lf 120958896275516) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404368998033204142098) (lf 954849991749959710) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 9150485866255372320796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344076) (lf 1112511168515915868) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664527069) (lf 8707863092075386617892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6510092313) (lf 1144016569262653498) (lf 6510092313) (lf 6510092313)) (node (lf 17114325151) (lf 1080990365681238056) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 1062924286098538504) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 4094009381) (lf 783713206245113886) (lf 4094009381) (lf 4094009381)) (node (lf 1958095) (lf 1117024662405972040) (lf 1958095) (lf 1958095)) (node (lf 13503516619794991923246) (lf 7231817309306648477710) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1216014783430647814) (lf 95667175841838) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 93696104730989123072213014) (lf 131956831551590) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950489) (lf 16577151002) (lf 16711950489) (lf 16711950489)) (node (lf 2023655) (lf 122060555403356) (lf 2023655) (lf 2023655))) (node (node (lf 4093878299) (lf 1008898684836642856) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311917) (lf 8412490003615593103390) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424395685918) (lf 8707493781512778776584) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358887615) (lf 8707854102468317904964) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894341157) (lf 131954818244680) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151800) (lf 8264979109117012951084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927779) (lf 639588118269378572) (lf 7449927779) (lf 7449927779)) (lf 3260687))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 1026913083681701928) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1135043461646352504) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 8191237152325639897102) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9731932296) (lf 864774700667502616) (lf 9731932296) (lf 9731932296)) (node (lf 1515577) (lf 7084306414808068325404) (lf 1515577) (lf 1515577)) (node (lf 8255135771) (lf 15972810803) (lf 8255135771) (lf 8255135771)) (node (lf 16980598971) (lf 7231970438291049119770) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282651873420) (lf 131952939196460) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138589) (lf 6862963506918730334248) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 103363220307976) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 8707863122861712195676) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229436549) (lf 1026943869671735392) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276696404100) (lf 1080989266438029356) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6778593321) (lf 6051225687487578062860) (lf 6778593321) (lf 6778593321)) (lf 3227941))) (node (node (node (lf 92918464454791) (lf 3309935) (lf 92918464454791) (lf 92918464454791)) (node (lf 130854635823270) (lf 131953073455150) (lf 130854635823270) (lf 130854635823270)) (node (lf 16443416773) (lf 1112496869227397128) (lf 16443416773) (lf 16443416773)) (node (lf 2056403) (lf 10335420442) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 864776899690758172) (lf 10671546515) (lf 10671546515)) (node (lf 12416524441) (lf 9150368772665060474908) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 1062952873400696883) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 8117414159328276348964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592719) (lf 963869285632622644) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 9371810772940340330536) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 738665111048454152) (lf 140752589668572) (lf 140752589668572)) (lf 141304224555201)) (node (node (lf 11745419399) (lf 139654083993726) (lf 11745419399) (lf 11745419399)) (node (lf 1646729) (lf 7084387492795500675124) (lf 1646729) (lf 1646729)) (node (lf 16040943843) (lf 7231970430594467725324) (lf 16040943843) (lf 16040943843)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 7181033517) (lf 864776900026302492) (lf 7181033517) (lf 7181033517)) (node (lf 13758931085) (lf 1117024661869101120) (lf 13758931085) (lf 13758931085)) (node (lf 132507057627309) (lf 9445732841830971326476) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 1144019868133081152) (lf 1482805) (lf 1482805)) (node (lf 15101255833) (lf 806234502782550030) (lf 15101255833) (lf 15101255833)) (node (lf 16980549845) (lf 140750105870396) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421711769747) (lf 131951999672350) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026781) (lf 9150593952646429409308) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 1112519964743286878) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345131196) (lf 8117450201319434911804) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1297089473536049176) (lf 1008911878976176192) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8657575999) (lf 1144046258022760488) (lf 8657575999) (lf 8657575999)) (node (lf 125909316706469) (lf 8781641045777941495816) (lf 125909316706469) (lf 125909316706469)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 7315365933) (lf 963857191340261406) (lf 7315365933) (lf 7315365933)) (node (lf 16040714383) (lf 1080987070233313366) (lf 16040714383) (lf 16040714383)) (node (lf 132507192090799) (lf 7231862345302922264590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113810124972175) (lf 109960827592776) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515671) (lf 1135043455203901560) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227672) (lf 13154803780) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018101) (lf 129757271130206) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384569883) (lf 131952670761000) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 1080959578684112926) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862871) (lf 5682236760618164142088) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106334) (lf 9445732872617296904260) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 95119098552483) (lf 1008922874092453972) (lf 95119098552483) (lf 95119098552483)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 131407143526567) (lf 8781289767206029213708) (lf 131407143526567) (lf 131407143526567)) (lf 3408153))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 129753983254668) (lf 864785696119324716) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698569875) (lf 806221308240166920) (lf 14698569875) (lf 14698569875)) (node (lf 17181843692) (lf 990869989521752078) (lf 17181843692) (lf 17181843692))) (node (node (lf 10403111059) (lf 1008889888743620632) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 8412471988117571960860) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 846775146571595802) (lf 16846135515) (lf 16846135515)) (node (lf 16846250171) (lf 8117450182627737239578) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080595983) (lf 1135001673426501676) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472861) (lf 6862972514117985091624) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338141) (lf 122054918258696) (lf 6510338141) (lf 6510338141)) (node (lf 14167680482238421270592) (lf 9445795936206219739228) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 8412526037914533249156) (lf 1117015862219309152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200178888) (lf 9298276000423524368428) (lf 126458200178888) (lf 126458200178888)) (node (lf 1621361843396739112) (lf 8117261023746805940236) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3195179))) (node (node (node (lf 110511187435657) (lf 3424627) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485289) (lf 837768496401563700) (lf 3154485289) (lf 3154485289)) (node (lf 12618104422856248672278) (lf 806222408020246540) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056518695862450) (lf 130852219371546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642887) (lf 1026906486276390940) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 1080962877084827676) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 1112510067393658948) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768237) (lf 8191237164420267802660) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999903581552459918) (lf 131953476067380) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341791) (lf 1080973873006575656) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 8781388844198808289288) (lf 15369789603) (lf 15369789603)) (lf 141303419248833)) (node (node (lf 2751782921) (lf 702645114417414168) (lf 2751782921) (lf 2751782921)) (node (lf 876623) (lf 9371810779537410097204) (lf 876623) (lf 876623)) (node (lf 59930565189677) (lf 8117450174931155845132) (lf 59930565189677) (lf 59930565189677)) (lf 3408183))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (node (lf 466985) (lf 1008889889079164952) (lf 466985) (lf 466985)) (node (lf 1925325) (lf 9298023806540972556346) (lf 1925325) (lf 1925325)) (node (lf 1639378441399468076) (lf 990868890010124300) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 167128854790184) (lf 1116991673299042356) (lf 167128854790184) (lf 167128854790184)) (node (lf 14967038103) (lf 1112479277309526028) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 120957285662756) (lf 8121131061) (lf 8121131061))) (node (node (lf 1261038683667218440) (lf 1144000076588236828) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 105016045559963) (lf 8265006121918684200988) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733455517) (lf 120958292295760) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067049149) (lf 1062939679261327396) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509813789) (lf 900822189384204346) (lf 6509813789) (lf 6509813789)) (node (lf 12953575583) (lf 1080987067146305576) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 8117450172732132589576) (lf 1876069) (lf 1876069)) (lf 9482770504547611443392))) (node (node (node (lf 1335435) (lf 3178833) (lf 1335435) (lf 1335435)) (node (lf 1342130966965354530) (lf 1035913685866692636) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376005711) (lf 9372081002112122585152) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 107761669537806) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7526974222789667537028) (lf 83572548526104) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025317) (lf 131955757809750) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950549) (lf 990890333842407438) (lf 16711950549) (lf 16711950549)) (node (lf 9298276040562678857908) (lf 130855037943876) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6862900449933387776138) (lf 783718703467708456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064438813) (lf 1080990364875931676) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 76974940848136) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8781713131959281877052) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 1135012668542779456) (lf 15235063971) (lf 15235063971)) (node (lf 532537) (lf 1080959579623637036) (lf 532537) (lf 532537)) (node (lf 1099008066820260036) (lf 8781713103371979554824) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244301))) (node (node (node (lf 882795696314450053) (lf 3277149) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 4094009357) (lf 774711504548495400) (lf 4094009357) (lf 4094009357)) (node (lf 184724396580942) (lf 1144046261780856928) (lf 184724396580942) (lf 184724396580942)) (node (lf 131407411994799) (lf 8781388847497343172622) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574514024582) (lf 136349106503747) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564839) (lf 1080956279746527256) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 974928) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 140753461313646) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386186381) (lf 837764098019508268) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 1080969474288910366) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610245099679) (lf 8117206978352254140424) (lf 122610245099679) (lf 122610245099679)) (node (lf 2105473) (lf 1153042459476590672) (lf 2105473) (lf 2105473))) (node (node (lf 99517413531813) (lf 1144030862913814612) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953868501719538221060) (lf 1080973873275011116) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913040457) (lf 107761535320076) (lf 6913040457) (lf 6913040457)) (lf 3293467))) (node (node (node (lf 1122313) (lf 3260781) (lf 1122313) (lf 1122313)) (node (lf 385039) (lf 810743600102408238) (lf 385039) (lf 385039)) (node (lf 1531287651155091538) (lf 9127780360) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056437) (lf 9445723835731228196878) (lf 2056437) (lf 2056437))) (node (node (lf 2080579607) (lf 1143997877564981272) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 6862963500321660567580) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 98417297195044) (lf 14698569883) (lf 14698569883)) (node (lf 68727732019293) (lf 999883785980477466) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52228882915343) (lf 1035923581135798318) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 8264979106917989695528) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510321745) (lf 6936669400828223897608) (lf 6510321745) (lf 6510321745)) (lf 141304358969569)) (node (node (lf 6912548903) (lf 1117018061242564708) (lf 6912548903) (lf 6912548903)) (node (lf 1646665) (lf 1080969475362652206) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 7231862344203410636812) (lf 893035) (lf 893035)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 101716168319113) (lf 1134990678645768216) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695883) (lf 1080980471687053376) (lf 1695883) (lf 1695883)) (node (lf 130307900350637) (lf 1152998479011381260) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1171595) (lf 3219847) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 131953878761530) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 98415686582284) (lf 14967038103) (lf 14967038103)) (node (lf 7852564565) (lf 140748495257636) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 837756401438113822) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 9371810766343270563868) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218701) (lf 140754065293392) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224653533) (lf 8707854084876131860516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362313753) (lf 131953878720570) (lf 4362313753) (lf 4362313753)) (node (lf 17114325179) (lf 8486529186987256873000) (lf 17114325179) (lf 17114325179)) (node (lf 7315693637) (lf 9445615746041636225032) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 499757) (lf 1144000076923781148) (lf 499757) (lf 499757)) (node (lf 6375989263) (lf 9150611991234194735176) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 129751902421006) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 92368641548328) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925874) (lf 1117015862554853472) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852185) (lf 1153019920428040206) (lf 16711852185) (lf 16711852185)) (node (lf 974935) (lf 15838576720) (lf 974935) (lf 974935))) (node (node (lf 8043618172539877081226) (lf 900812293779554344) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 6420241643651337650206) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 630578719991365640) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634616894) (lf 1071964470836330564) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 1008916277022687304) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728441) (lf 9150395803058917769260) (lf 141300197728441) (lf 141300197728441)) (node (lf 9003074083391570215076) (lf 6051171644292049518604) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162383))) (node (node (node (lf 2617319431) (lf 3211615) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 864783497096069160) (lf 59927477723149) (lf 59927477723149)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 8855513644349823500462) (lf 8781496933888400261134) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724123619464) (lf 756688309610414104) (lf 79724123619464) (lf 79724123619464)) (node (lf 2023591) (lf 6346436651858344083484) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 15839158380) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 8117306067439661121562) (lf 17114833147) (lf 17114833147))) (node (node (lf 103364630364300) (lf 1008900883859898412) (lf 103364630364300) (lf 103364630364300)) (node (lf 139100906021037) (lf 1080990365010149406) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 9445372551661757775880) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 1071986461069115472) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125905424130181) (lf 131955757768790) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276964864197) (lf 8412724198492798189612) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6912811049) (lf 129751768203276) (lf 6912811049) (lf 6912811049)) (lf 3277089))) (node (node (node (lf 9740205152082650513412) (lf 3211631) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384938639) (lf 1008901983707070510) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785989) (lf 882780298319126536) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 90170288537626) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 783712106397941788) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 9150359765465805717532) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 882808885621522483) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 8707854079378573721626) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218076303) (lf 1144009972192886830) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 8412580081105698816040) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490653) (lf 9445426594857286320136) (lf 141302345490653) (lf 141302345490653)) (lf 141304358772929)) (node (node (lf 15503532199) (lf 1144040758518464614) (lf 15503532199) (lf 15503532199)) (node (lf 5436416009) (lf 9298059828740921819182) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235)) (lf 3326257)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 101166412513416) (lf 783712106733486108) (lf 101166412513416) (lf 101166412513416)) (node (lf 1053962173398220938) (lf 9371954901322555981888) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 132507057823917) (lf 9445723834631716569100) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 147337511018500) (lf 3441021) (lf 147337511018500) (lf 147337511018500)) (node (lf 1532083) (lf 131954281414720) (lf 1532083) (lf 1532083)) (node (lf 14430150809) (lf 1153057303689166860) (lf 14430150809) (lf 14430150809)) (node (lf 16712114389) (lf 122058407919676) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426501156891) (lf 963857191004717086) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 9298059818845317169180) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 1062970470351863900) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527037) (lf 8781650068370359042084) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1297071879068287000) (lf 900825487919087680) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9371810785588751483038) (lf 9150620980841263448104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930162274341) (lf 1152996279988125704) (lf 59930162274341) (lf 59930162274341)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 3020201997) (lf 837756401773658142) (lf 3020201997) (lf 3020201997)) (node (lf 1695887) (lf 1144046260170244168) (lf 1695887) (lf 1695887)) (node (lf 13503584176538449985582) (lf 693632413309550606) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1216014783430770703) (lf 98965711314996) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515699) (lf 136355549151352) (lf 1515699) (lf 1515699)) (node (lf 16711753881) (lf 12013830180) (lf 16711753881) (lf 16711753881)) (node (lf 2023639) (lf 129757136912476) (lf 2023639) (lf 2023639))) (node (node (lf 6241361947) (lf 1008898681950724136) (lf 6241361947) (lf 6241361947)) (node (lf 33538661785629) (lf 1080958479172468766) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195735) (lf 8781280757807751200776) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204578824415) (lf 8781641078763290329156) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88255274414894044227608610) (lf 1135017066589290568) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922748) (lf 1080966176693501996) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 8117206980551277395980) (lf 7449927719) (lf 7449927719)) (lf 3293455))) (node (node (node (lf 10134560903) (lf 3342687) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 131952670801960) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 1144050660901109880) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 8707745986390446866446) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 900803497686532120) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 7379454319987958022172) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608357357961242) (lf 15972884590) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816747) (lf 8117414153830718210074) (lf 17114816747) (lf 17114816747))) (node (node (lf 990895282651873420) (lf 131952938606636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472885) (lf 7084324435803647606824) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 107761266884616) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 8781650099156684619868) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6641602578041397330052) (lf 1035951068926492768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964839556) (lf 1117024660526923820) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8120770601) (lf 6936669403027247153164) (lf 8120770601) (lf 8120770601)) (lf 3309861))) (node (node (node (lf 110510650499207) (lf 3342703) (lf 110510650499207) (lf 110510650499207)) (node (lf 130853629116558) (lf 1116988374764159022) (lf 130853629116558) (lf 130853629116558)) (node (lf 134705007206597) (lf 1062947927477813256) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 120956614574106) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 900805696709787676) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 9297942725255005323292) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 1062952878165819452) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 8781496945983028166692) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 855771350710796430) (lf 1008905281906409524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 8265042157312772997160) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 8117306057544056471560) (lf 6913040483) (lf 6913040483)) (lf 141303956250849)) (node (node (lf 15503581351) (lf 1135043454868357240) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 9297996781644673400884) (lf 13490495625) (lf 13490495625)) (node (lf 16846282987) (lf 8117414146134136815628) (lf 16846282987) (lf 16846282987)) (lf 3506485)))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 1138823) (lf 1138823)) (node (lf 7181131823) (lf 900805697045331996) (lf 7181131823) (lf 7181131823)) (node (lf 15906611405) (lf 1135039060378615872) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 8781713105571002810380) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743109) (lf 3408255) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 1008916277358231624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868617) (lf 1112479277443743758) (lf 16711868617) (lf 16711868617)) (node (lf 16980549813) (lf 13153992772) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 1116979578335592478) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 9298167905236374257692) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976408625308) (lf 1153043562411065438) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345000124) (lf 8707746011679214305340) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1297089473536032792) (lf 1026926277485690944) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362575929) (lf 9298275998224501112872) (lf 4362575929) (lf 4362575929)) (node (lf 134706081079493) (lf 9445723832432693313544) (lf 134706081079493) (lf 134706081079493)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 7315234829) (lf 1008893187614048286) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412361) (lf 1144046261109768278) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 738668409583337486) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938911367) (lf 123154967126112) (lf 96217938911367) (lf 96217938911367)) (node (lf 2023609) (lf 1144050654458658936) (lf 2023609) (lf 2023609)) (node (lf 1117010369560772760) (lf 13154312260) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114361) (lf 130856782774366) (lf 16712114361) (lf 16712114361))) (node (node (lf 4093878285) (lf 131952670171176) (lf 4093878285) (lf 4093878285)) (node (lf 95509714830349899919622172) (lf 8264979101420431556638) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025162911) (lf 6051171642093026263048) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106302) (lf 9445804930211334963268) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905424130211) (lf 1026937272601968724) (lf 125905424130211) (lf 125905424130211)) (node (lf 680003) (lf 1080969475228434476) (lf 680003) (lf 680003)) (node (lf 15504007335) (lf 9445372553860781031436) (lf 15504007335) (lf 15504007335)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961356) (lf 1008900884195442732) (lf 129754989961356) (lf 129754989961356)) (node (lf 981902380739747986) (lf 630578722608611336) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1007733) (lf 999877188910710798) (lf 1007733) (lf 1007733))) (node (node (lf 14161207443) (lf 1026904287253135384) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 1080956280014962716) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 882803943590625306) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 8191237158922709663770) (lf 16846119099) (lf 16846119099))) (node (node (lf 6375596059) (lf 1144008872681259052) (lf 6375596059) (lf 6375596059)) (node (lf 103915996946589) (lf 6862999535715749363752) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 129751499767816) (lf 70925010329681) (lf 70925010329681)) (node (lf 14167680482238152835136) (lf 8781713150650979549278) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 8412526040113556504708) (lf 1135030260728823904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117661570236550) (lf 9372062976718496792620) (lf 117661570236550) (lf 117661570236550)) (node (lf 1621361843262521384) (lf 8191048000041778364428) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3244331))) (node (node (node (lf 110512261177481) (lf 3506547) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362461229) (lf 864790094165835828) (lf 4362461229) (lf 4362461229)) (node (lf 1540295949585891350) (lf 639588120886624268) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2007157) (lf 140747824168986) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 1035913685531148316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124059) (lf 9297969746852769595420) (lf 4094124059) (lf 4094124059)) (node (lf 12839492372788973043740) (lf 999906881429028932) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 8781532974780047196196) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999903581552427150) (lf 1116991672963498036) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341883) (lf 9150485872852442087464) (lf 8523341883) (lf 8523341883)) (node (lf 15772475619) (lf 9445471630853560107016) (lf 15772475619) (lf 15772475619)) (lf 9482770506747171700960)) (node (node (lf 2751782921) (lf 756688309945958424) (lf 2751782921) (lf 2751782921)) (node (lf 876635) (lf 1080987067951611956) (lf 876635) (lf 876635)) (node (lf 1639378441399517284) (lf 8191237151226128269324) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p34841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c233497584f211ec207801f07bd25ce44a87f292c70af415c8091011e05da48ac6db0e81244e15e82b90122023c0c481771229236616c8291040a07fc7c082a291af1e5c3fd82b484f3103c00f82790936234e25883de84f31ac413c86c305f20bcc469849f11b1234e35882790d86234c17c82f3057224a400f8019010e235c24a899b139226b43ac875313a2273c4e986cf0e7e18fc2e789cc91af1ac436182f9057a0ae4048808f0976235c46e80e712e6246246bc6b10d860be425d82f3057a0ae44b186b10d860be417982bd0572024404788d711aa039c4b9891091af1ac436182bd05721d4c48982f91f0e173c46b49138122023c0738913124625ce242818092271b3c39f87410a92244c48e85cf0c7e246a4b1c413081202440478fe70a2a039c4b18973134e24843a981810a9227ea4b9c75909e2261c4cb4963938a1d644cc48db93021d644b8427992521a5434c827912ea25e424f85d512e509e6013869900321a540ee86970d2624a42098409003e236c24f849b0946021c28a827912c626fc2ea89aa92c7258c0d988df13d226c4278898780d2356a4b1c96311be175446b49639d0e354c2788069136d2506473874b11c9121e013801f0e7e1d04321863f090e3fd246dc6950d26199c35889291396274446d89c90eb21d2c4cd89cf13a60e242e4873f0c7e273246dc695139606cc01386990032077400f84b50962236c04389ad00d2354a469c2f305f2234c24a84a711b3266c46d81951391234e46982f905e6250446c89bb1332126c0ca89bc91a70bb417c82f311a625c44ba849b032a25da4a0c01905f20bcc494801f12821ab47c38963093e021c1048c6692c70af415c8091011e266c0c48177122d250617982bb057224a404789b3130e266c4c4894103ca258c13d8641139d261e49489b300320bb435f82f30812009c24f83d1130e265c2ea89a3133e15e47f4c5ad0b4e185c0eb49878032007c17c849f010e126c49489871f0e0af415c840f0122023c7e88181032a26bc7fc89189367261c17c82bd057202440478fe9030226ca7c3c2f905e60ae435888d511c2236c24d88dd1fce1d4c47188e70d9e18fc39f498783ce3e1c4a0898713130ae415b809113120c5436d86d513a61d344e849b3803e006447089cd1236127c04389b31ff301a47fc4fe99fd212144e64fe983ce3e1c4a08987057a0ae415b8413081e02440478989062a1b6c0bb8554930f0ae415b8091093e126c2e789af130e1d4c18a86db13713e1e179899b093e173c4cb49418d220a4416a8373063224e615a87fb0f2e1fc4150492992821ac48048935125224b47f486930d860be40ca88ce9253402449a893d0d620244013801f05e61b0c333866d0cfe1a5434986970d3224e44a1893112521d2c148894507121d0439f83150a42190c31f892b127607e436486ad0aee0b4c0728487126611347c3847ca013007c00c84b5096222bc0438ffea00f1a4c361500587121b3c7e1cfc30e8125be4b7895f04362652801c35d02a94006367867c9fff023c04680cc9f87104c2078091011e009c00f80190a9a3f0c0bb4ffd8d460ac27fdc091011a05427fcc091011e34ec6ae81671aa109e6204801907a623744de89d512ee26bc1e181b304f13fde0bb854c81ff03fc1694ff583f20b4a7f9c1411b813fc609981371b953fbe048808d1aa204cc69347bf8f261efa7f6c54903013fae14b86b30db619f2156c29505590ac614a82b09fd3250c496875912693f9e46e88e50eb223524fbc75913ed3f96047808d01a13f8e11f85e70c053f8644e88389fbf1b3c39f4fdd811a34a411f8d7a84f301a46b9427784ee0b1c13c4fdb834a07e27ecc4df02510aae14a82aa8e4b1c94333872096c32b545b0832316c92dd614b86d5062519a614b830c8b631a7439145ab8d6a07cc2c085c2877716ac33485b0876f0eec15c83b696e72dd45b6874f16e5315660e8c550e9a315a7ebc6a10b4d3f563b783890e813f4e17a82169fa312141ef4fcf9f56163c42fc8190bb61e3e3c7885e9f9b023412a8423008202a27e5c865102b220c40a4fc985de085c7e3c2c707653d9e0218f669f8b0234021841d015108664fc89dd0ea6269210ac215057608627e1c0ef01da15347e0c41300553efe04780c29f7b172c2eb893a9f7707dc2bc85c29f7324bc2e689b292a7254c2e689249f6f00d41218fb5812e3ece1438fb18f4a223c3f34faf811e03040618085010603ec1c882f51ed93eb644687da9f570ef42c7803307911e3604b87a70f1a20541e44fa98b1e18027d3c2e707693e963d48fa390e6211a7d0c3bd0b2e00e41e44f9f8062081403747e18f1e1f827cec5ef082d3e6e42a88189f3320643ebc8550fad3e5e270867c8fbb223c3ee4f9584d602d27bacf750fb93e4e27284169ee300d47b880969f2317a413482229f1f00e4101859503713e3604280831f170bd41094f8985e20ee27c3c66310763e1644a887a9f07179c3004f81856a1fc444e87fa9eff1f6c44687a29efb02d41fe82229ef71e8c3d7c88d0f5d3de644687c09eef1f0c7bac88f0f613dce43488550f553dc60dc87a70fab220c3ea4f6f8b22180223ec44d08f93db635a81ef05a50c461c786db06213dae21e80c69ed306fc0e7802a9ecf10741e94f6583de170a7b1c06307c907260de81c90055) (ReplayFast.packedGroup 6 0x24b435985cd0ba626844cf89618c7e15e42e182c70e7d23fe383827911fe3e044bc87551f0e272c7c089d112da0edc4b08905068a086c4c9497984f223fc4dd86b91f86175c2e989c9135e275425e86a1079a25e27e1cf811f0f0b9c41c49c98bae17344d783d913ad246607480e713921a5c48c4f8198ce27843a489de98cf1d543a789fa93a3023c4e841f9804e007c31f864303f1272e4ec875513e525864dd822b004e00640eb89cb136523fe13c8707076e08ac013801906ba0d5c0eb896111fe27a4633874f139625da633c9cb130527a647d874f120d23fe35983890d9e1cfc4f489cb0b9a240431f88fe93d325f431f897b8b9a25ea4e5c1af137b02440468e871cde04ec6e1496184f20edc1a389350e9e25141c486cf139523f6048808d1dea3b2409d8de491b71a6c38f488b84362592383c2790e0e102420985150a2e0244046888b029e23661ae836512c1222e13c86b90e0e12f420484130a2a145c048808d029e236c1ae83510e32274c445875b11aa26a434b818b1221222e11580270032075c35c84bd09861aa449a89bd11ba27844c58977133a23f43428697035e0dcc1fb89191fba039c46c47bf8f7e222a159c29505651c1e13c846b08e211cc38349d38e9e1d444ce49d18c8609da4e5c92b127a2514359873f0c86271e10d89268dcb024414b86e491bf02344fa88df12bd26ae4e589aa91bf186c12f470788261024048808d0e0e053c28d8b7511be271c4e883b713952746048808d029e25dc47d898b064637140998e70938f0244046814f052a0abc17389c713971d3c3ad89a91292268c367861b0e39237e0488409082602340a7851b004e006411588df052a0acc15781db05ce271c3a7875b1352268c36786130e39271e46e89c711f5237e11580910812104c046814f0a362dd4013801903ae237c49a8977035e234474048df812202340a7875b076e2712468c337064223ca383c9bf0a261c1c38c88d1119e24d40c888ea91a3237c46888dd129e23ec1ad89c7831e2672468c75b138a0d6c476819111a1271646a819111e9270e1ab836112c325243ad894e91bf1054013822b11be0a541ab834b12c226743a889d913c21acc33e89c305620ae439f863f077616124e1c0270032076c2bc85cd13ad258614a822b004e00643a7875b135226144d186b30cfa258415881db0af217344d049618d660ae439f86430436258246fc22b004e00640eb88df11fb174c1dd89d491bf174c1dd88fd0322237a4dfc4130812146c4d689bb06aa25e24ddc9350eaa250a4d9c9770eaa26024d8c973110d26b64d589df0eae26724d5c7550eb6269a4bcc5cd0ba626ac3aa89d513b225e44eb49ab93e627a44bc89ec93370e540bb4999812202340a7417d870e05da0bcc179059205f24bcc57912f126263599004930f086c4b54979804e00647f44975911e1f324a0c69b0c26169c339871a8d2f0e5434b49298d3e1c7a13cc279011e023406888c4922724a4048808d122524a6048808d1fe23fca489cff11ced236e2098409012202340a8814f06c61452469c019003e3f9404246e587060c3234bc091011e03ec7f6467f85ce1a9414ec295055d09e6207801f04f211ec14e84ab07bd0a7616c829d04f211ec35889290826103c048808f0cfe25dc34b86950d860ae415e82f312e2236c3a9898913051a5e16c897708f60094209845f0d62105401389790d2e1b0c15b82b905e625c446d875312fa260c367867d0e7e18fc2c246978d62199c34988db13021d2c4be898307121cfc31f85c912f519fe23d840f003e234a16cc6b10d320bb4361429d84f211ec207801f11a6009c14e80190d62244c361869503ba1a5c349867f0cce24a413c89750dca0b644e289bf0e96270c4e383890e7e18fc2e489c085b324a413c86b112261b0c33f86950d261a5c013829d0032077437289750cce0b644f4874b13d620e61c483b885b31024209851508f61ac42ea82d9096e26dc3a589b907123f0a16cc1b305b220e44a083890e7e238c2e4863f11c120e614886af01d20a8c74387f10ab61e5c41c46e58812104c28a801907ae0b6414886af137a27544ef844d03660a8c7438e830fe21b942c5887892eb0b6414886af12ea261c4ea89df03660cc414f87f30f221ef42ea89af096e3f9c0748107073a23624c3c9750eb227a40ca8fe7096e17544db49758812104c28a8999133a267c4d381b309e23a1a489c92904f21abc23d86b10826103c048808f056e0ae415e82f30d7e0be44ba84b10956244c4c38999133a235434880e9133626144d589a913122664348899d082610240488515134e13c473b830111b126ae357837f11b1266e04883150daa1b6c4d3874b1351261e23d80250826117c15e82b9056e1abc4c380e9032a26f434889ab0ce6266c4c586d51fd6277c3a689e093371a44357899a9357024418a898b13370dcc46c48798f2e21e43314839907211f24cbcfe10f75261e209840f0122023c4cb491384f211ec2098975095612c417c82f3057a0ae449482d90d62103c048808f130e244c4cbcfe711ba1d4c47389898d9e3fdc3a0491385720b6448980e905221abc048844d0d22041c3dd87bd0f2e1e4441c87f3106a11f41508467062e0c642ad86691315261e3578999133a2354226869101d2041c3dd87bd0f2e1e4441c883508fa)) (q (ReplayFast.packedGroup 6 0x174c4dc89ef13d615e434d86130b4e0fdc06684868f2324f44fa88cd09422622390c2f110711c1e38386968e3711f40f28279004e006449a872113b21e442e685d313ae27542bc869b0c2616a40eb835b0e351e4623e837d0e4309e40f2893508fa1a5c36789d90d6617342e989d712c22752383c9a30d9e25b234bc9d312f1121e45f874f119511f623e827903ca121c48988fb0eaa2412243cffb08fb09e40f289ad1f020e2407282f10826102428a847108e626fc1da41e581ca09e425988d303c90d4e1c7835285431e543fc41f985220a820f5c6b30d9e1cf20f2cfff03ca22ba0f3c185117507962eb88bc81ff024404680ff1b9a04cc73c40ff8122023c0b2815f1c41039e44a883481cb09e438380ff01ca079c3a88749134e250c07381e5120a104c204851d122507964a18091011e0234013801902a2053c0f2856d06b226040bc895d03ae24840d78e6f02ba388a0f3c94513f61d5c4d481f9128a0244047808d004e00640f38151029e07942b68359130605e40eb895f124606bc71181651d11079e20984090a3a244c48341e5812202341aa814e82fb1efc08340e7894a175c4db40e581ca023c04680d1114d03960f580e500ce1c1c1718091011e0234073817d0ada03340bc8183115905f638381eb05c6039448980e780ce023c04680cd1151039638381eb04f20b940f282e30122023c08380e501ce079c0be88e883cf0244047801f0032244c7f7856d010e05e424c869683cb09e40f587070f7a1e443f981e70d0a0b94171837d0122023c0f2856d02f211f446e41e583ca11f614882a1062e0eda0f3c1eb0e0e079c23e82e38a220b8a23ec08f011a007c00c88f91fde0344040437d852a0d5c173828f8d3e0aba0f3c1e704f207ac383850b051e0b8e048808d20050a3e252828f0bae23da147c50b1225079e0f5870701220234498850b03ce055439041f9894a07e20f5c0ff0e0e07ac13c41f98bae26e20f5c1eb012202340a881f9122623d20fcc08d012205443a888e7031e241a0f5c091011e15b4288817903d61d444738189124507ae048808f02f223d446a81831221079e1ae872081ff09e438380ff03cd079648988f081ff23b407f81f90d9e1acc0f2856d0a221cf431f828f06fa07ac0c4818311e90a3e14788ce83cb079432d873b0ae9079607f81f90d9e1acc1a9873f0e8218fc32185210a7a1fec1728697051e079414989850312243a147c92d0312242207fc1f90d9e1b8c35983891faa27441a9856d01fe242c4e3892a81ff1acc7ea853d13a20e241a985210e7e18fc3fd869705ca0794147829101fe0b9c4bd41e58d5217344b3898d139a07941bd82b510021e4c41f847d0bae27042528fb883cf1acc383827911ca0e24171835309da15b40fc874311da274431f84870d02079c3fdc8cf06fb173447041e783ce24240f5c5cd1235079e0f3892b0b9a26320f3c0e705ca1aa4149837d03ce249c49d81eb056a20043c9883f1f7a24bc2528499126224cc3cbc44d08fd079e17286a910661e5c3fd82b503ce07944b348339066175c2e68fb9094a12644e089cd089a119a476cfe51181239613c88e513e61d5c4d148e58e0e23b447289a7031207e449048ed84f21d5c49685cd134218fc32d48eb91921d5c45d4487928617344f642e3811e0234171848701a222c2243cfe51182121c7f289d11165238e1dc82bb04e5121e7f2848691b3054446c48cd8bae26d2243c38906a6086c45c41f98122023c2a1817881ff1acc012801f0e7e1d0424381f90a8603fa1a9c091052e1b6c18a42e385c60d641a9891311990d4e171835904f20d4c46cc91312010d4e1a9835906860c5c1c489d10e420ee44b188d911bb24340c188f091b30b9435482910d0e244c47788f311d207941bd80e712711c8648988ea85c70e2446c82e30e4224f246cc8e30e433e9c38d42e384f20e243908fa705c51a5e07480e7122d0b8e38d896903ca0b8c07480e7139e1a5c48e4721811e09cc15d83b28e37023438d825e85c70b8c37286a9131e0a4c1bd82b50ff61e5c3f889f312fa1a0419282a08e37023401380190c2e077412c470784f2023401380190e0e23fc476893511ba253c17188fd12321c6c4d689cb071227444b281e50e42097c12c83b30c2e0b9c0ee472193be1a044d686a9062e0d4c1a189b313160a441bd89388e37253c47e8935004e006436789d90c361c8438d89c311b21a6c4bb88fb03ba27540d989bc91fb3e044f089d311fa2762476c8ff0e0e09e43aa874f1282242c4768c6712be0d6c46f490b9286249449e88fd86b6186c39248ed84f21d5438388ed11ca0244046819102a22412476c94111fe1c1c048808d004e006436788ed12aa0d6c37287250e3e055c4c786210d3e24040ee89e312fa0c8c0d988fc91db25041c486b30d9e1cfc47f870704f21ae431f88ed097a1a7438f835b12a523b64a083890d661b3c39f863f11fe1c1c13c808f011a007c00c869711da1a74249871f010e0d6c06788b091db23b4392861b12a523b604888d9068e0d6c4a688ed128e242c27981111ced250613c875b0e9e23fc38389ad1292268c4d4861b0d9e1c841b289c491ff09e447f89d3128225e64d4875b13c1250613c88ff135a1c1c35c8979126a27642eb85d3139226bc4ea84bd079a25024bcc279135a1b3c3ad89a312db) (q (ReplayFast.packedGroup 6 0x25de09a8e748f1b00dc2c7878c92d724e4414486390c6223c4144073883225aa038c073000201c24b8c2c907611e5e7d4858f0f2d25ae4b5851492df11dc237896092db1a9c33e496b88ee11bc4b148699f52163c4348f9b078920f6444883c92d307b413a430f852e0c3a3f6c8550fda24824b3c05501923efa498c733126125962b9851a8fa320343e84963882e25862fb85f50cf924d61f78934925b023c496495f8742066a4aec03f07ee0f4a4acc2330c05255639d855092a7099c52c494f8e6619424a6c6d5061d25261338288928f0bc41d849458ab613f24a1cfad10c1250612f8a608f5b20343d6493d88e2145a3dfc3fb02661efa3e7c8730f9d24ee3f382888fb71f6c44687e49273223c4224935841201ba499c8671f4613f2498c5710aa124be26c8550925b0314063892b80aa0352493c08d00aa03240604925828613f2491c3ef08912486104828c923f098448ec3ab0511246e01780969233112448bc28d122b2384417491387fa23d2488c6b70d661552487c4050806242e35b86b30a952426161867b0b8523a60198595040a217e42f83c88f8310ac3e0856712161064474856b1cce01842018908921b15ac7ac490b8ad61f04754490987e23f42483c02f00dd241611f80988f8b21cc3e24903890a152a3e0c8e9085210ac2ab85670f811c3601f80868e031c04386867c9203016c1f983e091ff09cc32a48f784063eda3e0c405080612142a587330f8201847e883f11d4d1f0672c84191cc91efe4308869111a21543e087ab0f7d23d647b809691d323d447448fd8c06212646c884891f7102447cc29b053200aa47bcf730c0523d6213856708323ad2479c3990f0523c67df8641154123be01782091f6923b60808195010e07ec14648e9884e3a8a473c6bd0cf92396360878891c71e24321878291c321543f64793806e1e4a46fc0250036108c05648dd8ace112246cc85510d1235620e80ac8aa701141ea454f8aa6102c2a748d3881a10442a648d18d660e3c48a47418d661d02467c03f07ee0f52466c2f7042d0abe14a82eb055d0c3614b830c914f068c7b847fb8ff626b44fb89dc904b2094200489d8f7a20a244dc7ad101a20c2186c38d0619222e037879d91061e7241fc7b11073223c43140e58e8e03923b6c3890eda0ee241ac49d0aa920ce047838511c50c1614983049027034445d4805857a0ae40bb435386e60de448783531245200644e889a8ff726b44d247f989a2059c08a47f585920ee23f9c791012d1efe04a800302291ef644788128f2f3f2c1e447959ef21e8a3c9c095078e1e463d6880d10351c86426888d104d032e046808f01951c1e44487f48767227440241e783da09cc15c821281ff0e4413940e581fe0394048808f011a0ecc2b6851102f2034438381e711511c1e1db87190cb9079e0f388ac882b04ec73943b39fca3fec1d9440f84fe22ca171c2e9042d061645d88c50ea2232a07fc0e501fe268c048808f05c615b42888179030a2402171c091011a23620c2c185123903fe17189010122023c489856d02f203fc48e43b3922622a213dcdc7026639ca088c0eb0f2d0396066827b01ca1a5c1d940e584f6039406682ef06ba1c1c34d827913e22404088869b082a103c047801f0d661b3c1c487411fbe1c8432785791fa20fc42d3871912251c860f682728e0f039413d80cd06b600641ab802703be0bbc38382128e371ac48034707882a103c16382cf03da07bc3278fdf0222401c4f8427b81ca09ec1ab835b019a0bbc01380190cba184c0ef828f84260b1c1dc427b84f60b1c15c828e868f12142a6427b819a1a5c0f286cf0d661cfc066869703ca18fc13d83470c2619721a3c3470eb6267c2e289a0868f27542e289d6851f0334383827b01ca009c00c82130cba1c6430981df06c6244c47d875b11e909ee0668697011e0d1c0f2827b12d60d4c147821b12b21c1e30d865c8d8711ac33e4347819a1a5c07282ef068e0d6c4c8895907720e144c3427b8726190c0f6827a819701fc065428f932226143ad898a81cb0334072829505d20a3a072c0cd01ca1a5e35882f7200d121e1c9864e876727644f8875b1345086616382b9042d03960668219090e039420984091332145c48988fb11ea1d6c4814219876e079634b821881cb024404680e50a260552088c9d90e9e27d2072c69d01222dd406680270032039408886cf0e3a0ecc4c8897f12060c8c4f886130c36279c0f2895887671acc1d94111819a044410c847d8d620ece17b86c282230334177811104f31ac4361411185de104c207809113ba26444bf890313f20c8c1d98387123e154429481111db1039634e82790e3e1c9436780e484f3033434e827905de02445ba808d08fa1b3c381870713160ecc12f83851116253a383c2ef011a1d3c1d9825f070a25ba23ec69d04f21c7438380e593d203944bb874f130503960488b75004e006423e874f13ea2654309861b0646237c0ef80e513d511f60488b75004e00644c5832308f91c1e066848785de0e241d9427984f225dc3ad897084f31a5c367871d01222dd4013801904f2262c4ce831908fb2764309861b03be2754072894e84f302445ba802700321d6c4d589a304562344309899f03cb077c072c1b51d01033613c871b0eb61d3c23e81e501ca023c04687070f221c844a285d70b9a) (ReplayFast.packedGroup 6 0x5743e28114a0cf008c0ee50659eea02da831c7cf0f6941863d7905aa0bf00f40688082a0bb0194169505b885e059405950598902117a82bc0b31ef6025282ac5e30c01414e2f78f9381223e4a828c51d025a413e1c6881ea09b012c036504ba076025227cc55b09f10c0613381a31ef90786180830303c141262118255008202b2823c5ef139941161218096a08710bc0b380b6a083090c453c203114d40fe01b82430b2a40f604b903b8f220f2281cc5f30be219f2817c41f205d27ee2f481a313f540de11885e912361eb4412503592f219f42f9841695c31744570484f903a213a819c41b082d40c62f4881ca05f189c315870f0cb540b6241845ea05707ec03749ab883626aa814c02903b526ae2d189aaa04f246c4d78906a04b1ec4811c7a5204308c404b501f80163dc280ec41b0b32167c1e689790a3a183420b501b89ce19f280cc71512f2105a4e5c0450b46272a80bc43d124d40561e983d1082e16642cf845509c619f27e7c03f1f9d404e0d18f8ea0231c3c31141e98f561e8c3f087af03d1403e00580b4a01b106c1f985a313c5402e01a81a301363dfe7bf8f90a01316541e450078f46026a802c0450b460f5a801c38f0db61d127ffc5790b853fee3b1871e9ff3100c20686269fef3dfc1114ff58faa1e9c04d4955886225527f8c5f30be23fb623684750cf93fae26681189fd3131c27d4fe790363f7e3d680949fbb16541f683c8836306c41e44fd98836167c315869d07ad3f561f383e09fa3115c0714fcf87e6016c0414fc387e23d9a7dec7330a953eee16980f981ea03e40154fb98f5e02ca3e2c7c50f6a02ca7dac6a108f13ebe37486069f57068c1114f9388723e4a7d3c3d11f371a842d44f8780b600aa7c2c6e90c053e0624b83de9db308cc76c4f6b890a0f727b2c58703713b661338ed90f6202d276cc7dd0bce099c40e801304453b5e2f3881c93a7274c1e44e678ffa21825d1cba30445388642184fa9baf015c0404c678ffa21847d44ba38fc620925cfc41d0086029a4fdc26d044527e60d2802a93ef133408b49f58b3a169433e49f38d2a15e42d449f1807e016c1f9808493db3de426689ed022927be15a88a093db00443fe49eb805e02524f4c04b016526a6125891a933310d41ef495580963e524a6c43700c2031a478c097000202d2474c267016d2296133822491471b6c1c7830e912b059c3fc8893801202ca447c5e304d618da446c25f1429222621b8061018107a605a800b0445078e0f481e3050d220e025888184ce02d242fc3bd10bd21fe21e88f090fb01547d7487b87da23a23c6c3bd0f1921661f68fce8e5f10f44cc46af88722552088c6af02211aee2198fd08b731ab42dc43c7877a0f1a1e5c3bd07950f161de83c487930ef41e446a98d521aea23fc6af08fd1cb6355872e853f1aac396429185220a7a151c2910545207e14b894c901f10ec4d44809901e2022406c889103d0ad644482b48fc720343f147d9901a1f623e4c80d0f911ee640687b8903b223c40e47d3911e1f4a41bc859106d21ce44a887a90db2254449485590aa229242ec87311452136441885c8ffb22343fe4015911a0052420c88d10d9208e446884c8cc72204331482190fe198a40fc87d0cc5135e42084d688032084200481d903e10023ffc82308011ff640e8400856b1ffc15a478b8ffa0ad200ac78b0029279e048808f02f1270e1de83ed0b1e00cc4e149e3807e0f4a46ac08d11a927863598fde93bf02447ec49dd8d6a3eea095c0910255049e0488126825b0244096412f812204ba4ecc3ed1f55275e0478f6a818f023c063473d8d661cf218ac29706290c4e14b83128e8b1acc3a2473f8d661cfa094c091025102ae04680aa815b023405640a5811a02923a1c6b30e85038e14d80e292131ad47b245c38d6a170a0d5c2990355031604780c48183023c06040a9811a02a2053c08d014d030e21e80c28ce319c4484435386ee0d4a066c74701992146439885093ab0fd404149d38f7a1e6a4e8c045083211dc4e7c5a507ad273621a841692f313744bc493d883224f21a3c433068d21d642a88749397106423883d693931ca431b49c7807e1064238805987ee0f4202bc05700b1271611f809680b3016416949c3879227067e586008f4320343d0408b90521e9404a40898112005c04549bf8d361c724dec41908e201141e849bb8de213f20f0c2b50cc63e143fe41d983c200740ec40c3811e017c13780c2937305a4169497989b619f24bac13f12f11f1e3f087c690070ad440788028f87223c3e14845833e25d442249b787562a6a4d4c08f09ca05bc4d449b5936a375c09b8df6936b04cc0a08ed69367082403849af8f361e9644787a4935b072c10a49ab808a0f4a188c2970621211e4238873102d26a609480210181269e36c8740934b1bc430149a3805e082404b8fb1051926865cf8b8b0e9e2e8a4cfcfb105112676002822293331cd41388650931f0e1c4c7817e92e30bc44b8810c932b04fc09a81431bb924ce1fe83fb0de224ca4c9ca9d15261d3c54c49918ad213f24c7c2bd0761263615d827490d30ff41fc886893170e8414447ef901a1fba4c4c4530cf924ce4998602930f0284521487b90f6198a4c2c119001e089a4c1c13502863b924c0c2ff1ad525fe17f8eea92fb008c0ed497b8046075a4bcc1351bb5)))) (q (q (ReplayFast.packedGroup 6 0x44da8f6c2cd042d47ae2b58448a3d31364219854aa3cf04e444a51e580860f5a8f1c04f11ad47863e7882d0885477e41483e9088547760999162a3b7018421b83dea3b323844a451d7945628942e98a12a3ab00ec05351d387e20f3a8e8c3eb0885473e00b9066854726c415151cd88320f5a8e5c42b238d3f7601c8fdca39300a40ee51c787d211128e2c42b0885470e0b389e8a3831a143544e45a38238f42c78e44a38316542c88e56a37f10840a680ac9f7327d45fac04507ad0cce1998337064e2fd25d4cba917562b9418c8ae897572ea418e832317552eee0258fb900dd2ea65738ba9065e2eca5d8d1bf17862ec418c8bbaa37f46fc5d98325175546fe18f8331175146f61e491bb913a110a8dcc037012d46de21580b4a36b0fa41f78c70a35732740258c6aa2ab1c4c28c4ca584062e42651ccab194a318465191ab22a922567bc87af085e22528d9c7a5105211128d8c58f07d20f228d7c65722a13e667cc81baa09700dc82551ad81ee00aa8d5cca507d2328a8d4c5bb07c9469e1de887aa34b1ad43598654a347012c05851a18d8e2dfc37a886d90da227a8cfc7af233b10ac05b4f638b763d8a8cdc42b0889314644e8444985b314461651998412080c6bd51978822101432b8622a32b0a8444c4b278b9a2c9a8c9c3b31121464601b87f3078d463e35a86b30c954636018918b809601ba8c4c3ef0096454a7bbc3eb22a91fe68218f770ff131468c48b990baa31428c4c5d70ba22e4202bc057010d30b65be8c2d0ba630d21ecc3d90985461e2309182a30b178c21487fca307112430083e70b0e0f5229ac15b08f614d28c0c24b0c0545fe44981149f4b3e9427d517d89123db28bdc4c7084e207228fc49507bd146628c84050a3d45e60fb9177872209d28bac4851f7924160998904a2d31e943d79169012945ce01b912ca2e3020c04281ed213945be01f83f310f945b617f88250fc60892423c3c7108e13ea8b5c89b088d45a600080b2a2cf179c1135165913a0f1a8b1c03701290d3e00b802109be052409689df015a146c1c6834f103d45861fa808709460f7a316c2d903ad189631284070c59457e32081f70b8545760f68212a2b7139409541f1805623e40f882d28da31b443698416a2b30e0414f5157802e008c0ef510d84d20892619c419082d30be01a8591221930ae03084371f7d2dfe363829e96f7016c1ef849d01052de66158b7f16f617145bc4c2b985e174c2e68c2a985f30cc2e48c2ea2ab27644e1881507fa20ac22251538856111489080b4a2a317bc314514f8d9e1d024a2c4c71289453626c914b8872105a8a4c9790e0614528a3c035049a025a8a2c0010129450e21484449ee316447b851418ab2110289fc1410116447289ec3950e8944ee2b9911091a71034469854b072a1cfa828d051025144e62088626a26f137c28b51358822145a899c46b226311cc81c512f805e44b60a08094a257137c0964fbd88723ef27dccfb90f3144a609d84cd09f5449e2088622a24b17cc2f8847708de19f2891cfb9104d44863dc883093db27b4413511b8472446a88fc15d016544762b38442a237179c2c8860121e21f663ec886aa2331e8441851178e6610e426c854aa22b1ccc2a75113840a08dc7b851118e1e1452887c43b0a9944363008f73012d442e44d8096a213133440e5107850e02dc882c7af0fc9440e2b7851aa20310bc0b280b6a1ff002c86750fd8fba3e4287dc1a3007216547c78f99079143e63ef87d51f1d1e5e1de8796a1ef008404350f589ca05fa879c5ef0ca1435e35190d6a1e3068c0dc50ef8792206440d87d70f4243b60dc800b00dd43ae2f389c2a0f7098483d484f909e14c2874c6e30c55439e7cc81b8a12b08cc84a50e58f4201ba633c23318cd438e0b980c0a1c3138c27090ae9ccf179c1198e670c01437e01c8597079543763de89d8a1b712241ef50d9859a05fa86bc1d305594356493839112cd434e298847b07bd258e21a8962a1a309ac05b50cf8bce08cc11150cd84ce432e2f38222a09f04b48278128a1930fd443e50c1a1820f1a43ec43700b60f8443e83dea18f016c1fa86ba9f2b10c47ca50c58cae0eda861c4210292029a860c8471fd142fe37485690a0142f61668274a177136424290b7082e42e62bf83e4a16f12142e183e4a16b3de408a46db8a36145c34e86d10cf9191626c84850ada0f94322854a871f1b6c1c7873ea16721b437950b189d2139c857c5990b3e19f2856cfe920b61ee442550ab819221f2854c635214f21d43db50a582ba27a22c0c47107e20f420f9c1f30b0206aa851c59720a942862b68514a13f1c54239851ca10f04040434ff1807e106c4f183d10b323fc48438feca13b042c08482d29c431334839855d1ef2388284dc69b0b5142662d09038a12f10b43fe50958bce3ea2849c45f0cf940ee81d809aa1230e2c187508f84de09c4169508d80163e42845c4d90ada145a844c17302ea0b4a7f4c55d1fd1421e2748416a10b131420b508384c23efa840c417025a1b74187507f8f361e944f5507d847e1eb404b507b82b6031a83cc101033141de0e2802aa0eb0814038507382be41c62688114a0df15cc28a506d89120b4a496c271125941ae2f48222937310f4060482180ba017c16944d582da26e2269c4d309aa119c41b8820a0d315c439f47c5899a) (ReplayFast.packedGroup 6 0x41624e0c9c107914bde21d81750726031a934c42124d147be02191eea3cb10748f252f5881a18a2560c5e9044d2a7655f8a9d0eae2b02979c3e925e34bb4222527d883e49f2977c4df13994bb644e83c8a45f1eac2f4922ea5d708ac2c3862aa5d31c6496952e787d20f2444e9142a5cb0fa48a152e3898e14c28efc5e90ab20ef48bd91de8c63131c2ac8631243e4b863908532a5bf0fa40a091630f4a20a488e4487890e192a96ec57912114b6e1f492a8a5b31e8c8b952d78aca111a3c9c3bd0f25235602188d4a5ab137485750a3848a428a850c4d921414b4e26f814b0a394b4612b80a8a59f09ac7db52cda13a021a965c24b2593495c44d926ea58f00dc81049d580b62752846d08d1f294b162198416a1ff209c3d788290fba099c87f8880a58710ac41492568fbf1f543ef52c18b2a295295fced710514af62818416a283109c8a052bb8096416a95cc4c709f9444e0d1859522254ade11888eea56b21e444886f48f1b092c3c650e587da082487289d8a56742f40bd50e989fa178487452b184aa18aa957c00d00dd4ab61f78aa0a23700c488d5061812e41843d152ab80c23b1a88dc20522354aa62b08448a54f1ebc44052a5a0c2209a951c42f21a5401620d900480b300fc02c52a1840a0fbc01891188b0310642c05137884244da873d0e707910c06100822d009600c4180806ea53f099c215844522a620a4005929d8fba433a91ac165085e15742639234a23b10ac88e40b3885e02ca180c7990f5e1e6c3ee83009efb099c7be50e5a1ca206a94dc4c7212d194e13391068c9b194c206864ca533108c05649f980ca27e24dac6c90de926564ca89b4a52f0b948e052958d021aa20c0c0fb03014a4e1c58272a5231a1c148528f8d3e0ab28f8c68723e14a363648304a5170e4c3a1528987160c523f8c38b0ca1089636383790fe20a8440088990e5a157437a41199f5a3de4112822107fe003c08c5065886241944fd523d886248f2911c7010f051e5626692230f2a0262943c51d0b0e11841e552858e26146a941c6cd0e5941fe017804b20fe01ba940c2e90d46073415842b5a5020452028c05100a60ad21dac38707690bb6176829ca5030fec059527f90c6180a93ec7190c5149ee00680b4a4f322fc0154fb1851a3ec404c52778d2a11f291ad2350a6148b626682ff245a1f1c886527586b20eda939c26724e302dc88282888ebb0e8c376875ca4df050404c526d807a0a9410781d685bf0a1c16f82889e3f3c7c1238e00a4d709044c55269829a494a933c149015949960d18f90a08b00d48225023a04620a2483c42b00960824483469183f21a4434684fea3c701348f1526380c200aa930c4890b820b4a92fc2412415496e4aa826b24b5470e21791c2a4bb220492dd105050d494e0209252a4b30fbc22252578ace111a92ac04104a202a23f6c4490fda20ba929c2510159494617783b8867f0e8c19f510d8bd24432927c43700c222241ef815b08f614c2926c0d51855492e1338286a493109c22388290f4a1f0c04a800320e5491e11681a3050e1f9c47087dd105e088c1fe84448c730184417863910ea0ffc3194f6b88663daa91ed23d0169491624291e8a48711ec1f25241899a48b24b5c96b09f948fe11b809a82c301440b080b292fb005c4be523d8f6e21d431b4023804616ac1f0523b8c6a48e63f18876a46f016c1f0523590ae1ee4059523387de4466215804b088a4464037490787de111488c8906a4633ecc04c433f8dda0cfa917c7e1044d48b617f813d023148ae210814923a948a60ae819b0f9a1f2c3e187af016e02c41fd800902290aae17482aaa44f050c4af5225841a06940eb522382760452910c5a10b3619f231cc437105e209c43a88230a6614bc0ad847b018e0f9413085b30c71487e2ac921d884e111a3e0c4450f82112290dc429084e3cea89cc4052271486601f83d4a42f05945dd5215887a01842dd83e0a42710a4223521191421cb2628c3e918a246c2907c1db03b2069c154867ca41b108c12b80aaa4170e841465209899a04dc08a52078076107402c49bb8286157426389baa40b08cc2f3844723ef218c30051f580660fac1e3517192ce43548b850d3898e208c3d7855d20b6059402490d2a3e7107c20886090a3945e638c814e9227092c489487b90f63ac27efc4fd1fbe212a4e1c4e50916038422f487b938621ec1188dd090f710ac7188061084e47cc8bc91f7138608ac2158e3100c2109c8f98425090a21ea4e1c42b1c62018421391f3138645e67538ec787e21aea4e1c42723e612144e1842b1c623b1c6e8917901920184212887b87ca16cc8fa83eb00660fe42d5820910f6217c746858700820b8e0ed81df03de0b8a4e1cec71ba210ac7189179019247d4030842507f2028490283e50b66270c761904910f63a324e1c427138647ca902c427090a47ca8bcc42b1c62018421391f3084a22247df848522f20f92901c7950129480603086baa3ff1c4431251fd845602a2763cec723ee35828fdc1411f4b3e9404c4ec7885638c4030842723e600bc04b87a510521aec1f383f11d4e270c8c88ec308c2112446e856b1d723b1c8fcc4d92277107c89d5111883e44428fbc427218e47ca4e1c3fd1386431c8facd59085235828f9cead08523afa8f8c2dd0d514176031905ca3df10741e851378292)) (q (ReplayFast.packedGroup 6 0x4f1e9e38da71af621a48a153c7887a4f1c9548da11af600e48cc859510be16cc9e5c061279312141f253c790d235ea269c4d3103921a641487bd2749180e2f186028f2f357c9e38445089223742ab8d5b04660ff493490950f2e21a4430800508c23eb48b391371aaa0bfc6a853c7a716357a9e2c061011e4ef29e1c7370dc14f061d093bf84d208bc14453bd88421916322914ca77700a40ef50879b9e21f484393baa1bb437441453bb821649329dbc209148d042e9a9887d276e042c84380c9185507761af81dc8217042c6e453b9893e1e0a9dbc10b1d5d43ee11690faa17b0b2485e53b59f5a433a9d9c59721cd4ec61d5856b03394ebe14a829903b94eb62f3917aa757032401d842123aa02a40a6825aa75311149d3c915050d4e9601c9008a747158475e53a18ba62ada9cfc22f24154e76107820d05a54e6e1cd828aa72f098c132878a931709244c5508784c224ca4e0c15f2721250e0fd908682170154047810b019200ec47c90c89267163c2f38233128600144e0410b821621f449993971bdd4e6643a90aaa72f00e42ca92ed218e38629cac58f0072091462883fd138126c64d891f09267042c21b805510fa0fd41f085b30b1e370c01c820310bd042e21b935b02160fd44994943a12a250c867538b90c642529b7c38b04e93786117936e82174e2c21b805510fa0fd486383df07c2386423d85b3084e1584954882f104e21d441193751bc2042c70f90ab8bd242aa085c43700aa0fd41f085c107be12249ad803d0216021c1078f6d09aa4e329c9c02903ad4e4609a895ea71f05d49c6c27112994e2e43e90c7270a20bc22284271b9921f643e9353886e4d4a9c3c8d91f05269612489a4a64710ec0b79323025d21f69c383e910fa206446c909507da36527c1c2331f054e262e48286a70f01541f3808f086e4e1c499803b11f14e1e1f48e0b10fa20649c2c8d921294dfe266937ea7070984615487d90fa0fa4662537387564dcc7d7538184d218da9bfc13709f54da601084210292277c05c80a68e174da42b986ff0e161b0c89b52678842499a9bcc2450bce4de28aac14b0ae645529bec56d084213640a6851693db27b492b5379a6f24d7a9bdc421125b052426f851c8217042c84e84d51259428e134823321454de64a18faaa6ef08bc09a82ff221a1f1c99a537582be13442985373a6e20a3247ec9bb0de223f29b8c8390fcd4dbe1d0813505fe0a2408c87e4a6db137c095536b89221472427c4c70aba213a9b4c42102924d9e2b99362a14741ac4a190a2a6bf165c99cc2450c0145de4449177185545c6417921ca15709a431a487d886e21f27c7c387076124ce02a80c9007645c243ec3e700c20f7c1f0887d07d23e3c85583ed12664d7a7c7ce0b126708e40d185e71f521f647c7487d87ce01841f083df26724d9c4448c2b01f607dc1c882750c8e0fa41f6887d26be4cec9b58d75046605ec0208933028e029243ec06107c20f7c43e90ab007a37a29b3d36907d20fb46ac4bc997a212445e4536187560a3299cd33926c200cc9b483e91ab147de8fb921ca67308ac1f3806107c20f7c4448c2b01f607dc1c882750c8e4d9c9b6825f07d224ce0478e9326764ce40bd92ef077a0fb49af8d910b1e050c263855d1266399a977c42125dd4db61f4936b04a23c1c8758d74a6d70fb4697536780c20f841ef887d215600f412e5361a6c24d9c9b4c3e9019237229b3c3ed01aa09441f48d74a6c3097c06483ed26c14d969b1870b12f14d8e28d851908e625e29b0d35f236235629afc3e91b294d761d2819aa6b7023c02a803d11f139de09981411ced41de0ea9076a053006c8145359852a0a640ef502b809240ac4be53578a8e0f92871c05d21c54d5620284110c514d4e35a86b700c20f928f9c41f0c4a47cc3155351827e3a529a7c1391aa11e4604d8791078d48be01b813905fe48bc04d534d8852109c7ab534b8ab215946d2510ba21611129a4c5430a9212f29a3c595268b068c87353438d6a0f92835c1a320d540d620f9034a68305047f4533f883e188c2088514a24f107c7b0870f224e44ea97ac40325e94bb697692a8a67b13443fe533b87ce480299cc3ed1b25425e26385e9212d4cde26684c71dcd4cd6268815f022d4cce14a829706dd4cc614d829702594cbe214887a921b1584486532d8abe110a995c56b1d394ca628c932789be053a992c6510e4e14ca991c02101814c8610780809feb00dc1218ff51f1d406e274901aa63f00dc1e4879120414c761f48448a43b158490e489d913a112298dc405082218aa98cc3e70d754c5e414921ea62b1584213916aa6271a7c14e5311a2d60252987c4830cf94c3621d80c6a6170a940ec53098806103431553078cce19cc2d65305a6020f92841c04921054c0e235851ca6031adc07d82d2a5ff0da408f8370a5fb1c448a752fb8b2a4b9a4e4c42d13914be61e4922d913a450290bc89b24ad18c61fe8630a1cf00e487342258e9608923e2c1370f8942ae01d90aa91e310ac478506584da41928b0c22f24591e5609d8794975710bc90b434f88420d3a199c333175530be02d916096f70fd45bd424d849a30ba710c1371c41402e118900aa16f10cc85b464588661912875c23321d54b4621192d0a5230b749485225807a4892941c37f250546a621a91a89ec710d47b1505989c2) (q (ReplayFast.packedGroup 6 0x367aa0fc3fb07fa2612a0ec6ed1289506e208851ca83310a473449af806e26ba44ec89d0791505e2b58d9ea82b08dc6b854138e32107c3155411a282390aa07c71923e550361c48650a8174bfc18a8368a8130a5414c81d6a80f10ec0b780c0a80b050474349e98ae23ef24d7c0970f4a20a43d187af085626bc4f4818b2389500e17f9167001e044aa00c72713261d443a98aaea7ff13ac20b53fd9b5221d44179142a7f709b44e453f9885e1ff2301c6e90c054fde1f68d96855f1a8c15753f580b60f8a326c6b30c994fce215919b224202da9f8c1451d7541363ee8222935f246c4d7904ca07b161c81e53ef8d621acc3c353ed8856442a9f5c4350f121e14360873524c341741ef926107c14fa601b842b18a1296e1988a5aa0fb00dc9f4907d10354fa601b91b08c771c9c31d41e983d2025a865d01b025d403e04b87ab0f461f843d7900f219545968b28444a00f0bfc08cc1390232401a31dc5b30c754f9e28a86c388e61b0a4c8c1410d5b1ba44c846ab806e145428d846102621e42319c6ab0d5a18ca9f2c4df0296146a9f1c13301154f86214910aa573157495c53df85fe04629eec20f1ed93ea62f18fa8a7b713544a653d9a7321eaa901c13324064d229ebc243114f16544534a09834e00aa085c10b270a282288ac57122294f4615282d2a70b00dc4e293850f554ec626f812ea69304cc8394a099d5e0fa45045117854a0bea7d9cfb3138936a621493489413042c3c68a089b4f408c2224a09821600dc9e88a090126035461582610462025c3d28829228623bc6d34a09a7a2042c04980d5111230ac0ad8261141204041188037012e1ea43d287cf1052111421388ef0892155c6d093b111ba12146d491171b3528261188c2b04c200dc04b87ab0f4e1e94470881510520a2414383c9089217240ca8a0b0c8228229e8c10b0f1a4f429eac4271ebd4f460858231006e025c3d28829088a109c9e3d0c71d794efe01b90211136471a9dec061086e0f849d1cc2b03ee45da9cdc00b21954cf6216933ca693178c31a534588f6056c97150878412421a99ac3bb15654afe35b86b30a9d43ae12486f10c0d437613485e903462e8a843c595045a4d12815c81d10dd3d7695f84449e370ef476b4173870a09d2085c10b02e63c6a793c20521e13c962f1929a8f2f04d43cb48458aba26ec0a188449e473e443ed93be8f2f27043e687c30f2d3c6e6ac90eb1d5d319e1de85e718cd3c563e787ea90fb0e243a14173821621f40b990869ddf20a446e4e7b9052112267ac03318a133462e083e490b304d43cbc2ff266917ae2138c5082e74d4c3cb81730bd633449ca8061086e437495488dd10b23c32668ccd1255233d446e8f5499eb3344030843719ea345e24283e519f316cc8d34cf591ba3c3a2f5c1730f2e33d49ca85eb255211147448061084a216610488590b664f222f5c5eb19eb05cc67a879699ef1e6c3de8fdc99eb10840478cd122864aa403090fb1e36191478a4cd190521ef47ee8e8a92b309249054897834e16122f5d0dd0f2d05ce0b990eb0f2d134e1f285b310bd0b8e2f3895882e71e5c0b984d305c6450c46e8f5a85c70b8c41788e10bd64f0474c45eb9e4e0e849e342e3806620a43de83c90b0e20ac3ce804104a240ac21b82e3105220bc47088970bd50b8e24283e50b560b8a666d0ab0b660f82269d26908421e5c269914325523c9c7af83a10876023c03090bb090a196415d82c707ca08241d881ef16e1134e2698796924308bc7c8483b84d23782269c03310521ef41e491f50d1e118441887d1105e215493483bd0b16134c9d18ec3265e3a6475e883b07421ca43af85c50c71239e0c78ade90773a6475e8ec5138215cc89b8e7a89a7118421084ed011e10ec26c856d082e44dc9978ccd19a217842698e7a82e71e5c9de81728e4b12047de4173887a1c9446e92a9088a112468b8f5507f6155c2b58061090a4e3c7ae8fbd07ca46a4399820909ca138427185c10a9e3bbc18a867d02b605cc16982a710763c8c9cf82ff026a1f9c3e181169077094438083af06d11c96414882f11c21c9441d889787560ef475e8eb722f60824490821d843a0a2a41dc5eb10521ef48fa803307921a3c415879d105e2384104858b00e201bc0828103009e4e7c1de8cf51e4633e4792846322f617b4439878b272e4e6a2f5c8290f7a47d401983c90d1e20ac3ce8827104624e41de8317199a334475e8eb7084e1584263846322f617ac2f68873101a20ec44b86f309fa08240388103030611fc298472590521ef48fa803307921184415879d105e23843e188e70e8e0eac2b58cf7076e1c943a382090cba01c4037828b1822303460f81010092098425889d7269230743a48c2099ef161c128902b1d6e0824037828b001209844eb815b02de482473d48e7a7a220a43de91f508c220ac3ce882f11c200cc104807100de040402493d5273e15c467b88e6a7ab4e7c74e53d190521ef401983c90b0e20ac3ce804104a240ac9ac8ec50ae220a43de91f508c220ac3ce820900e20404473c4851f7a46a425e84e109c6239a9dec79727a24ef29e9c2ff026a2c029ded2a9011e01849de8ebca7a349a474c93cf874220bc47093c7845e2482881c4d922051e5e3cb93c7272a4e2c9549143089223746bc8d7d0aae15ac6bb84d922ea35fa9e6c57317a1) (ReplayFast.packedGroup 6 0x2e46358c7118ee042c630826726f102e603b85a7036a274c12b80b919ca0fac08585ae817301dc2d381b513a6095c11580b9056e0b0c1088a8b22363402545c1a304020b0c16083eb02164ecc13994971955274e63280b9056e0b0c2d38211151632da2d7cc9d2356099c8a941b581720adc16185a7042201dc0da89d30b5e338c545c201045a291a4ffc3eb2729274e11580770b4e02e40da85af19e2338c3bac3eb04024d1a2d7c3a100ee169c05c81b505820adc1d882c304221dd452741b585820adc1d882c3042219ec336829518d631b412083a114ba524c6758a950c4216ba05cc077011a0b0415b829701a606d404f80a10172274c6348c710216095c1d88a8b18d9274e03b85a701a606d4050808d013e02e44e9822b056e0b0c10882c1040227fc12b83b1158a33741d08b6e93ff01dc4ff80d2958b01dc2d380d3036a0284046809f0172274c100822b056e0b0c10882c1076232e414b829505fe2dbc569832f16bd274e16082b7052e339466d810b04ae0ec45458ce281730a5c14d8127017223e20dac0d3011a0a6414d926301a6328c2d3802d013a2b0c0da8c6b045a274a561c2c1056e0a5c14a836706de1c441dc49d385820adc14b829507622ea463641b58b4e06d43bac201196d06d603b85a7197a0fac16282b7021a0b0c1088cb705820adc14b8295036a068c11690e716aa2d4c5678587064606440c78cb9179e2d5c1b78775077106d65618ac500e206d44e94ca380ee27fe0858cbc8b4f01dc04682c3056e0a6414a8041196623e42d380d3017227fc16082b707620a5c14d82550142042c0938cf119be2a2e1d093d28b4f0b0415b8cb3076201dc33b866d052e3f342d38cf107422a2c675872329060bfc66f45a79f9a0b0c160810b04e63f3402080770cf619b414c82950b4e023402088f91f9a042c02482c1056e32cc1d880770456328c1f58c6d18c20e84a4a4ca382160b0415b83b119460a5c14a8a6714d229ac18c91531941328e1338ca299970a6416182b7052a27fa659c04105860adc14c829504a227fe10b81d680ef0b0c15b8299052a524420e804300ee27fc92a825103ae01d410b49ffa91a27fa64cc2c305820adc1628cd293ff32dc4ff8077292201840698b9f029a332a4ffd49113fe522c5cf49ff858a0adc08685670586084403b8c99028e02841ac8c6505820b141008a4f14a627fc1d5818919b228c42b8817a9933526ca488fc5291601dc46a814729220b0c16082c500aa05dc1398cb3193205741338b2ea93708b465b549984ce462203bc077197152561338a6a80ef01dc16082b70762010c20e86770cda0e84a4694951f8a2e7c675822b04b61c8c28983d703962dbc1048c64a92b5234a48948b80c2034a675c297052a29fe53f8a8b064a2a6a63ccc79040233aa03bd48b05820adc1d882c300ee338ca468c6d04220804a4a8ca104e6034ca4bc26714915256030949080ef0e841178077291a0e84a4582c3056e0844635820916dd01de117948b05860adc03b821104062dbe14b829516ae2d840508a4e80ef522c04682c3056e0a541098b6f0b0e3d9c03b9493949e06cc53f4b6f845e080c5b88b570c2e2dbaa45c04304aa522a2d3c5a703bd5236046948ca923023402188f8a91f00bc1f7910aa2d320a48b48826a7630a5c14d93b0a91b00ec7c35331904e495a87ac2c1058a0a5c14d812721ea4cc2a45c299052a168c0ef548980861602a43c3e92749521620f90469f0f0a6414d8f86a9070524999532389ca4c8aa40c05528b151fe5868325160151f60a5933280ef01dc03c88f8a8f71a344da547984ae4a62999c4df266149060a6871904ae4cca917c0370476026c91787a3001e3de492049ed826e27b28c2c00d230906663e58198a8b7050ca2d5477a5361e8a90bd217225d51d62b394738ac23842a38c0450b014dae9b5851aa8df15fc2e1546d872a2532a14c48328511476205851ca8530384a14546b9fda0f42a34c55109221552a33c16f018d5126a2487a6a21f13940b7910ea8cb1b8c28054639056110a99fc5730e1e107c99f91330c4550e620f9438a8c31c6485052d589b64b52a2fc4e502de04a2356c4cd026e1ab2a2ec00f0451516e378850093df40e4a09439f873e27baa2cc03f11f1515e414921ca7c74f8c90e54558f8e08a291dc56b088d020e01f83f7010541ae2f4923b20d5020e84e8082a8a708e411f8de6a8a348747514afd96462b7c0d98afca867053ca194bcf975a2d640d98bce9583068c560544f806a3a0a431c86320a9513611c90f0a80721344155339847a500a3e3c7c70225334e6698ccf05a53e862cb8fa1103223642f39338a1c710ec871466f8cde16b297dc03925f5512e1ff8532a89320541e554478852109c70d4f99a74a16547cc544586e24bfc0a854438d6e12f2845c41f211551062b9870f0f0950fe2568080a6a305049a8543d82823ad2a1dc38701de05eaa1cc71927c950de2b3890ca86b05047554b1f960e2c7c3a68b20a86719a45d45431a6563a4aa17d16b012d50b60a08ce8986330d461885cd16f94d3e9a78d54822f044c08b800f07fe089aa15c1411d6d50a6235845ea84f13641a3489382ba224c9045425868a04ba0fac3c9078e161c23091f283e307c40fa82d2a82b08eca0a5423899613f2a10c2ff283d4d2e9a58d990abe))))) (q (q (q (ReplayFast.packedGroup 6 0x4532561cfbf072203022a0c03d20ce021a29cc5410a72105a54ac41f0e1e46ba547c0d31f892a2e09d8094926310e44984a7b88b603dc07149858ae64a12059c04b01651f8e118926e8f931f243f1898494ef1f0c3ee941f103929ce01a93ec94e3018421b83e094d316cc8554a6784ce23da161c2c3056e085c14c49afa28620a488587dd12e700147c8429985320a54020825503ad244e1f5914322422552478c08f05320a6c93148dd8bde107c8a640818426020243fc203050d21b602580b50f661e742d3c3ef1f3d0b1613088f681730a1c470882f24b102267c8826900f31f6c143407780f2333c03c80b9021621b403b881326b6339203bc5a7049601dc41487a51236319203bc07701aa21b42d380790172042c4789143089211143e0842507fa092c04782c1058a0184615888911f20984016809712261eac46c88e10c020b7c14482870d12237443f808907ca25cc31e84170a8e05ec2508195032604844fe49738b922ad2044c297052a19043248a8f150a2aec18c808890ff018443f83e091e301dc06a85a7049601e405c810b011e0f9c0308c2b086e0f8447c82610b6600b404b87ab11c221d41438da911ba190453091b5008a097246ecc79008a340a436c5a70bce0932409c08f290102e603b80b91026099c63e481380f221b4655824b102620a43d28099120a04c487a8c9a9027204c436921d195225cc22488dd11e213646534973a18e0fbc63048f18aae15ac8ba8cae9027204c05c486d84ce02e2383c829104e1e943d788f0817301e403b80b9046608c464940b980ee01e406882c3058209cc52c825d035a097c18b829514ce29d405c87070e8e21b453787770ee229dc53c868105ba4a444b988870d5121b618b807701a2296414b8a69052a299c15b85670ac226bc535835b0eda29e453d947b10da4a0a4d7c7e50f5e1f9c3d280770326063404c919d18f91c1e05c87e70f4a0b0c160827300ee034415b83b914d61c1c03b83ab0326026464a40b980ee034416182c104e629d405c80790cb91c1e1d580791a4632bc2d7c42b21fe111a05cc07900ee034416182c104e60a545338a5904be0c5c12e81ad14ea0a2432c862f052e29a41b98747017229bc3b587770ee229ec53b8a790d8e0a7c94882258e0e228205cc7470c5e01dc068829714d20a241b9831714b20a5453382c1058a064c2b38a8b142e05fc1b2873314f229ec34691a081130894148407980ee16bc4d7808901721eac470807901a2204c1438a7514b2185c3388a710b9229ca409c26910252a2e144818d146901e60478089135e01dc3388061185610dc47c83e100f203523afc08f0cef10ec26c84168173169c05c85af013241145458131026651f4561825319b502262d389af017201dc14b82950bde022438886570cee023c21e892b152a056ca3e816f15161ea43d287cf105248746898567028223740cd839906d6048481983e919fd19de03b85fb01720c5c4d780890e8e1c4432b86770c5e169c2d78297052a03445308a8f150a29d455c82530d921a3464e86f3208a22443d288011052456490e8abb0e6632a233bc0af01a2099c53a40898cee0b0415b83b9052e0a5405c871906d604c466c85af0b4e02643d288290f521f3c3d588e1135e01dc2b583ab0892111c146819b033e0f9c21581fb02b60404034892b01a20224630467785820adc1dc85af0cda2a2c3d587a511c220a490e8ac5085619dc13c875f0ad60eac224828d0bae17545e0861718351d7e68c8d1f195e4cec46e467795161e944148ac5085610942f789af0b5e01dc33b82c10ca21c9c3a0875f1a3232bc46e892b00c20f9c2a483de8ebf1e9441487ab10aa23842b583ab0ebe11242eb828c958b111c92b856b1a312a5616082c5087a24ac328873302f524ae21e892b13ad2a2e2d380b90b5e2a2a4e9c915123924ae49580c4935f01dc64185af04c2274c48e87e70f4a02e44d78719151702648228131285a094c56149d3817226bc38c87110dc616bc03b8c951a32159c0a0926f0f521e947d1882909fa0fec92b49af858602e4160827504c201dc15b8297052a26bc32b83b906d2094c4e98ced11ee32524e9c9af01720a5c14a82c1056e0b0c13a865707720da430b861d06d604c413085af00ee15ac48e87e711c21e94417809908920fa41f78c8b12ba31724d7c5a7017216bc14b8295135e0264822813102660dbc129942d2666336a4d7c2c301720b0413a85ef04e609842d7867b0cda0a5c14a87ab0f4a23844148289050e0e641b4825300c226bc1e085ad0c46107c10183e911ba33a24d7c2c3058209cc0478261040623bc635945919c9254e88282849027099c65640b999720e8403b80b904b20b0415b83b112a64d6c068881292a732e41d0807701720b0415b83b101aa204e675861b152d02e603b80b9191201dc2d780b912a60b0415b83b10586204c06a8a5d07563a748bb865714c1204e2d7808f00aa51646788037012e1eac3eb8813135d254e16182c101a209cc4a98ca0935f023c7c34813807e00f4678901319c502e603b85af05820adc1d88297052a0e845d48bb101722974068943302b24ec426f841f0a26144405d80bd02de2ef45d284170ad61584134860d0bde182489345af8462169e03b8c82836b0fac4d740b9811e204a03bd48d00ee169c0da89d304ae) (ReplayFast.packedGroup 6 0x28f62c88efa89eb042c06844f380ce0432278c4f3147a13d42788ad889e72e145c584f315c5337e66f8e13048a37aa51eca3d15b54b6e02a80c6a58b137c26d80e2a56f00ec8df52a7a50a0ee294ac20d1561470601d92989ddb29ec071845709713aee0a08ea099a3109c434413b9d7604ec6e94c53845a37aa592ce1102663bb21ebc41b07ad2c463aa874b16552b8612d80ac95bb2c4456e85d515c12b7659285d715b92c661178e989423137c28a4529944628442948a2e962b15847944b11962a2c422e9cb1d1632174c56d4c4f8846188a28ec4030a392aa65548143026a3b72554cf1d026e3b52522c5610b5d28fe2ac85ae947b2e0427b8b8a8a4f100c20285508a4b28fc2938a450a4a28f2293c5270a522aa24dcc273137209d2618c23b200d2e661c3817a972f019421a8cd0956306940ed4aa5880e506a4bac9751d2528fe5588aa50a5a28fa5cad3f507be10d42d54b938d621acc3bf45cf8b9e30c42e585d717292e3e4fc85c2964f2ca45938ade8b9f30c462985cf17312de63a48b8c962b2b5c2e98b148b8f2de45c785c70baa17445cb4b8f971e172c2e78b92971f2e3c2eb8c4ea2bb04cc76450b38ae21dfa78fc383061d1b2678f8249049637d21bfc6c906fe2dfc44f82332165434e0649152a0c30f7c9fa843525b906660ae8895033117de2fb84169faf00049294eef8216034a513c6411299288621790d2943f00dc8304a1b9dde45ca341c013219d173601d80c901510d2e0b28ce8855b28ac1568a250d061aa2156ca2b254e28ac35185cd23820ba48ae82ad0d52285c3408a2d06960d8450d821b142915f62be802a8b9b07345098a291456175c2e68a1f144e15e451083cd1fae184c94a8a2c9443288451551c18d46284c51585d70b9a287c51385790b5a0f34510d1c114414a9e8f88a18a54b1b5c39e4793883e136438791f90a3611840988792992b10cc76383f1192a0194a378f6aa3d30ef484b51358852495a7cec6a503bd266e047843d1f390d1e387851880c715b426c84850d760d1c8f48063133506ee2039134836f06ec00281b6a523080c1048d768cf33bcc17f8eca8ce719e433984ea9e4f00c47934583835619e4339858327fd4a1616382b904214a0e0b38bbaa4cb012c872c03321c91f66a2687d91f0540c62158c83223933de2f784392065336e2b3892298b3106c02c4bf788f610bc0a090d2979b04cc5e64bd3a06220a25e6c8950f464772431c86324252b164b08ac48df711cc850427184e2275a37bccf72315197e36486f323260c1219ec6f70cbe1bea19cc29505d20b4a19bc38702fd0ca63b181ea864f0c9c1908339066e2c0a193c32715f20cf45fb432786520c9c57f4bcb881610343704b398ea22e62598cb3117962ccc2968bd296632f34598852516712f3629385291799315666d8c5518b23082931c05b07e600fc7e78085092e496696e93f4a4a74a94954520f81a63f328e5d05b224248728dac41d235703248ea518d807e0fcc02d8086a30708241018d70a303050474a4cdb8e4e336a60ac7511829432647890c8a2ef0244977488f8862223a8bac22d24c92d7e2cd8b5e865b0bcc1964c65884631928b7c4e72851456e01b944ea2a7204c8b75145802e4da2840c0912101078614981e0a17710cc85d4639885a18e2893d3af241d1b6e20886daa2471b5c20b50d3a1a648d43d19144a20b13940b78930a1eb4b6c873c8270f5e437621588e982ca23a2868c42b0096448c8e850ada396012c21592a7104d419e21787af0ffa003482d50159f4a1eac3d2846111b220a48c15013a73220ba7c0c95d2432100c7c0500f831a0a227f8c10b01923f32641c8291906209a7f3c42b10d30fa443491c69fa300e41f4859511392d7e0d385bb16bd3bbe3d28eee9e1f08048c64cf5885633d2691c3f1135506c6019879d102a06c48c54d1f8cf216a20dcc2450371346624382729a27192c24389a69a0712448ed4d0187563a7267fc5e3230133c613588f699db16747f64ceb84c24ada674c43121a126ce1f689b299cb10ac628800122a507760ee81da99c70e4c39f4cdf8486092c7874cdd958609d266dcc5519b631663a88c5899b71d2460f4c598eae316266cc74b182530563a4874f18292f665df8bd90e9a2f6a669c0372892026a667c0371fce0f2a65ec5911bcd254e1338953110132e62c394128c8f191c0fb946e996f4d040a090ad109600043d6912c9967032491549658e1e2592657c559098e13ec7d1882d243d32b62c391e4995742bc7b34ca988e24cfc2cf8599194f25e489d4ca38b763e6a2bdc03f13c60f44350857b0b5132862bc8fec993b09ac1444c9b8496099c8074c95802e007c80a4c9382b2456a645c4e501224b12644c257237d320e3e187af112531f60488ff098f3016c1f092dd0109203e0a3880e98ef501c0b7932300be4dbc0624c6d8bc62692635cec7002e1602545c02f0f4a2a2a634c16f0aa125be4b78ac498cb095c62ec711235d2646125926f0f561ea446c8fa31f0a0ffc4c84c1b8466099c7c2937112392f3e4ae8f9b00b12ea6017809a9603051c929477980aa4c32199c22d21b90cb63bc827886372ea4199832d15f20c6c57d432d865a0c8458040f181de03c40604a9b8e922a6a5b7d40115612d7e2f885848a3f12ac28f40f581ea04747e84ac58832)) (q (ReplayFast.packedGroup 6 0x6c30986210c3e183400c8041007a501c39f870f0e320c440e7832909be105c21b80cf209e14441db85091d3a143c6e08d388653006ca03873f0e1e1c645ba83288e7f1c0c2cd869b0d6212ac9108979093e117a194c3b70651143e1238a6086531c64310860d0b0e184c30f85a30032010401e81d5280e0f9c381870f0622073c016801b06523a7428485030a1e1444285842509323a4c22f80d5244228a49788cb519191426284873f05061d8e60e8c110e9e308239fcbd7177e1d6c5e8450996722dca194c31b0a12273411783290e7e2edc1048b5306322d5a39fcdab1a7235bc134900686530e8c5df4311a80e0ca41f386cf0d6607540e78041005a006400b859b0b46183430f86210d36184c2c392210e7e1d8c4e684c509ce0c444d388e712f223441ca82710e3e0d9c09881cf0c260f9c01e85a313c22c9c6ab8dc18412295a593c03d008200b42c3904b079220443d78d271b5a37348e18dc093c300f402080ce86231b8c388870f0eca055c4ca831106363a5c4f08f1d1bea15747ef49e1932a412c6e247638d9e1acc020801b0ec607ac89e874520061c4438790cb2986055c4ca8b268e7f1acc9864329a80e187c39f86cf0d66073c2cd86130652488239fc6cf0b36183430f869b13c21cec39994070e7d2786306861f039e166c34d8613298a173c3b1c7630e360ae44f054c58d660064338930d88664c3420b43298d9e452c19481eb0e8a530c2e7514b8032005c21a83df08b2411a39fd14f00321acc39f930d22952ce65ce8b390ea612c45c34cf799ee106c1e954c3858e1cd42e14ed9885e131c76c4fb38496461413580011f655306177876ca97f0e144a3518185ca07e634381f89bef094446a46d58daa1c8a634c23f1d5d27168c094b51bed2676272843b18d113de11f899d13890cf61c3838501890a4619e91950521119e27b84668557071c155432d8d2a0cb2a5ec4d90a3552ee2388518a3670fdc38649b1a36602620fcc9b103f152e682e83e49043208406345c78926171a7c7c8051f1d52de32581f70ca152d60a18dc4a153106c1e84c838856320c2234fb192aa09ac21890a89e470e8c1178f229eeb0e8409f8fb09937092c1338c9b0bce001400082231eea2202a4ec03929392f7e1198231045a37ba572c32515c92f0e5e18bdea96717bc20f843d231e25e44cd4063a402018aa58c2530c4952be01b89c4a95b09a44e449ef84a627baa55c035295308dca17c42b285d529e6218c450eae3042a27c3f50b7648da6d3c3e90856369a8b5d16b20894b5631f8782a32345ac4e250e1a046111a7dbc461289d1ff63d785e30ffa00347ca4c4d87da4642625c2671f6d0f7635b86b507b930ce96a931a982f312c6268757182d11be4bc846f12c230ca5f0c2bd057205fa5eec2b9057a047c0bd4bc397ba2f0c3a48bc097bb1d443a68bdc97bf2f845e2875717bd2a9638c8aa499ef438467b54a589ce4882a51c3ff0bfd13e626386e909f152861d08567160d43be1f5803321dd41ae116906aa93f0534a07507587de41d2056c421015940f601b871924fa188c115903ca93b1654878549b89ca04a292dcfa3105a4502919c24b20aa218443587af0f5a3e5400089c497d325543db88750bd209b42188be90c692cae29982610e4e1942590c2450402496a58ec20924651ece3d98b2b0ea62c723d9c7510eb62c823c9c56f0f2506c61f5804b03621ecc8db4ced9ece33b48f754978412496aa4acac302f524ce1338932a9272f1c4d68b7ca7b301942e083e0a0d709a48354507887a141a4d2d0ff0889144e9ec902080f301e48ba405184d6218443588d900a221043f7882f111e0a243a992128a1b179c4d245078a1a141c2898072a57b15942244973846225cc81051bb8e0a19f28d6c53f07c9253e21c8657129d27668dd89d888cf0cec233450f8a1e4af238ec3930d9e453c4f0871f11ba1c724cbc2f304f1239e1c489a6906f239c56347f787223eea34cc68d06620a42330c4e30a950bb634c82ec81fb03f48d6444d81d2113423f8997020d119e34581f90fee0a8441b889908ce198437a548ba54a07ac314548187de450a656c461195951ee0a6920ca89f161c1e55449a5461e8a412c5e308622092a19cad914513dee23088ce81673dec05949038ae2240aa16c4ab094a1e22a14c12f02a12a460258a9097d300cc1f689550f621ecc3de879d17d20f22a0dc3f114e1497613a80c4a4232dcc4d0874d0eae1d64625518b8aba4b8a5f4c5c923152f965f285cb17d14616135843124b90de6025925c85bf0fac88c40518852178c43088410c6621ac3f787af04d6223c7ca80b705120b7c1bc91850a5601443659210907f3e0c41f8880a80f01dc66253ff8eae3a729e9cf75236d4ece03b8c8ea70f4e1c3d553b184ce3e0c9b88286a72b109c885537991de4dbe130924ca53b03545234a918f5e46da544c00525391fce5448319152115162a289a6879700dc3f983ca942f285c509827d142932d60998cb4a6d32e0c27b8b9a954b2a9493e534785960ee2594cb2915be175c5895333870a0ee2629c23118a53aee1c487408ed30e243b483b89cef3aec6e34ad99cee2b646e5530d8db23e5a94ac03d2529029602080a49837179c60d52ef826e39ca5c2c40508060e1c1c4855495c70fac44e4a3d947a3cd256cc1371b81) (q (ReplayFast.packedGroup 6 0x509627294252935529606f9220a93f450c41490fd8f4a1f744b9429b853604ba828c00b21f927ee11a89faa08709643134f998b2a4bc208dc2670235145e210814901c24142110d3671f321bfc361851682370bfc268816720861ec43e187dd0442046a9f7c3e9253d42368099142978f20a441387dd0f5e4232490c829104e1f743d78f9500162482589cbc701422c4a110c00f044148ae2c8820327dd0206915843d21aa015401d9017018602347e688dd02f60af40788080a3ab405c211899b02424752a41c6df062513f6263855909f951fe41494658fba45d2a27c45d2441193635a864c904342244104ca98cae32a2a21c20521dd509e1d1828ca81b4794230842311aa18ac0989464a7a709b49e989faa7df181c0db833105194fae33584eaa72f4af41d18916a51f21cc02693968983130c4c484c0a31309b48c4407984d208041168078a05717a4134902b13913e9e4518786968b1a9417482b086c30d849474b439f4e278a5a0cb41168a0f0c5a153d9812213a44b14b8f88b2116c8238b8e93131a844c453a187d24af29b2c7470ae94d7e6348dc8957b1d343a88abca68f44841a5408b8116330296dc2ff1da1448e06892db01a91d064d391230e814ce69d08ab2a4331a5423a9218a65b080c6be52d5a5aa1e22986c3f323b51b36366829f114220f423f46f386621bca981c2491de526160a68984849f04fc127809880a3178c0288600a563054c0a880a106d1142635b8508a54f472c88f8ed0a47747a4413522f83da193a8cac3a11d01339e03b8ce68de71a3434c91950de5260e4c18e92a44b051ca3c51f1857e4d1a86fc4c706653f2e86f8fcb26bd3fee35894428d9f1b3c3498ffaa0770afc16583b08d0f00dc81d42a38d0e0a8a1b9c3730cbd25b6398896ca3db1ac4359878085bb0af48f642a385ba0a8c8f840ef81de0cda469c41111a50ad609982b4a3a70504a5a4fa187d23e828dec257293d452e21192b0972b016c5ca50bb806e0f22842c435289d41662b69426a00f10d49ec4fc7a7de4faa7ccc40526c9371626d93029b57191485d4d0780723e6263ec3f718f91b6e20386da99fb04e49174cc1885248ea385d4830e151da61798768996b501c3614c83870a503260ec2331d492f5e74982ff1db5142e134850a976f099c7294b7385763f1a34cc2d70d312d4ea6082ef26661952539c23714e52ce62b4856b1e512ca617f8d68964f1f0c3ee9338962b0bfc08b4b0385de4cca4a2c2ef254d23fe35a82cb059e1acc47f46f78ace320a15ac00f00163de43d782b48bef10ec04782e589c617da0e8c20507da1bda0bec1c103a200aa074c0e905ca05f435447f5857a1fd2369c26d233918b6a3f831906622c0a2bdc4070af5173e20c847123a514de04884df2909140e831895e882b49dc31642b582ba0ad214dc29b01c24882194c2bb053a4892188c3110e220ca40208613082a10064e28400882b00f402080d48803056451443118a6e168c2e78ea90b463a7c28185a308020f9ca038329062220a457192bd1e650c46309861f0b4601041948dc7062200f400c860d0f4a24e4751855f188e25143948cfd1b0e3cdc4f589cd082a1b4ca524945865200642d1860d0c3e1b8c4a28729082a05146608ea71d22273438294a48b9f140c20083e70652010401685870792205441585cf1ba6372495e8e1115c7109c99645cf8652140c2e78975a86e21ee7558eb30ab63ab22e7c40107ce161c1949407209625d4a1a840107ce161c01683c9102a20ac9738443257a450443d85cf1d8125d620083e70b0e00b4194889d1d5514de19485030ae9105620a8ea08a07005ca03850308664f22200c019002e183430f840112ea10cc20b853707bd27164e289e1827e050c6e5497593c20ca42d18e9f12ea3aaa4f0c6130b0e168c0168041007a278457183ef01aa2a82571cd5707d22c9a4f0c4010aae0ca401e802d0b46161c4f08d991b0e109c1f491bc93c30ca42d18ea10802155c016858715c51006200807713c22c52593c3c9102a20ac8a08d5c8b9f0c4430686130a06173a58ac401162a00b400b85a30c26161c59383ef16523a9c1e4881510560fbc8a086bb1d7d2ca61f792e71852156435d8ea2964f100401e802d0b46161c6b092e71aad2c562008329007a00b400b85a30c26161c59386bb162a361c9738d9c962b0fbc61483ef269a4bc458a8f32964f100403b89e1862218343098b290d6a2c9a200c3110c1a184c20089e1165310d432549e18802278419486b51a0e2c9e00c860d0c3e452c4e686d3244110064f08329007a00b400c80170b46183430f85870d763ca46c88f451e820ef41f683c9085a204440a87af12aa17a472e8401086e42124f0c5a31d3e25d601e8041005a161c6ac8dc907da0f2440d87ad225d173e21c864a8a1f005c00d848308be102c1ef45038d6a0064306861f0866105c36884b989c248821edc4e324410ca6309861f0652140c0e7850f0b9e1ad438180190b36183434d940712f2105c36183db09711cfe36190588a1f140c19487030e1e166c358871b056e0be491086c3090612ea285c2671cb1140e381870f0036140c285850f0d621c6c24d82b708be4882287c613039e0ca428885570e320104016801b0b46161c594850f12ea09ec1f4889c8a1f14442818719209d142635884b88653) (ReplayFast.packedGroup 6 0x288273bca21138e371a510d0c71cee2884a02803722e6390496f8e60a2e700dc8b987a70f4a205441483e920125042a02ca211cee4e966d78cd11b7148b601c922c9cef431c510957b1b6638f47298e55028200d42b38427262128868638a211cee4e9421583e92afa3c340b292a9280a45a2abec3e9006e16549768eb4a74b37ac6688e10a5bf16541f492ec9cef288496f843507ea0fa488e8829104e1ef495193a51bd92886abd90c714423ccc6fe8efb1cee00d42b0842b26212886215843500b6159c1fa899908f655f40a08a211dfa00d4988557d886a55f2abfc1f307c955f66ff92a3104e4872916c3e9245a4022abdc05b07ea266420d8059092e03447e75579883655144ae55779fae4bb296bc5672a9d274e4e992d6aaeb340450e52c3806a025c3d292c2a33f099c8cf88268e0f08c41338706aae700ec912557184ce0594938556987d243ea37ec6570bde273421a8c250c461bf4aa4d54909d611645cb52eb806e10ac1f4956925d64bc2ab7c2471d0155b662994c2aad72e5c1695569806e0fa49f64f9987d210ac01b8f989f173e2c96b55678f4e20548045565a5aa10d42f78caf1c3a1feca9d89cca7bf487c7c5c82f11c208b4925480b87e63f3c4f890071f151a1e0ab8995115119be01f83f708da42a209ec26705fe04f219fd011152a161c1158686827b08bc09e833f27be202a332c6650cdd4c2e129930aaac71b4449455618e0a13aaaafc45909d54d7620f84df133523e63d887c31d5a216473a42c38ac64d7214cc0351d0901d60208fcd011a0a64161807511f155761179426aab704d4569555981a602aaaabc22f02363b32aaac25724f9554e0af81651c6d52ce80886570b361684a594fb7883e1c649748fb70c454b460998e749f2f0b947cb51d58ab6383a8d5d1ab29e9249e2f78e291b92023c21e84230076032420b92d1124d46ae06491d49fb3106c2f78fd90c4e18ac32b91aaaaa3034c968554f82ca489aaa6c0d314a154c60a0926f0f561ea483dc8e10f9e0a261d5828920f6066a8ecc2dd043254c266cc16902da4a5426a939d2615309698391d898472f0c1418c2319b23092aa5c2cd01c55526275858308ba00aa5d8c22f1761476633984eb0cd616b2072c0e5019a26b48a84881a3b2220268ccd190c9d551e62793eb8da24fac38f428f85de0a3aaa2c0912162105aaa1c20314ad55061d58569182154fe03f81d8aa7b08241018d74a3571b4438f4927887a249c8d5812102a554ee2c19539805654de22e80e2aa6b54d469f44b9933617dc25c553584823502a99c22d1bcd54c619c81deaa5f108c2f790490cae46bc37e8c65231e189c91084e702a536c61178db0aa5b108c2e6552b8b4652c2a94c41f0bde2a5421e8d131335549e18486e0aa4b092c4d8550388da0f424d7c231135d53e60d3950299bb33747df4ff9a9f23fe23d9c7b3160d548e123813f136153e6a7c9308a947489c1d0815b29460a12a90c7e31e6d1cfe39f867caa3f1bfc83754b18e3252c2974c41f25d15476910951b84a6504a7fdc5ef0cae192a377c5711ff612f436090888bff1bbc2c685fe840f081c1d3828ca9cb528c14445ed899e17b28ffc25323fd0f162c984650789404620f86572021472600d91c8a95b17cca7248978be2225a9c0c5e92701470e2f494aca2432b8c89091c2aa33035452b421d843a0a32a8bc65714ad132e26585eca64b4c9432b94c91c094c9621e822d050e098499289d6aa2b371c4e38dcaaa0b106c4ae541d9c2a50747014e6faa0a39ba8ffc65723fd0d1e2b98346aa270e541385511846e00d4885550f8036413aa86c1591445153e0ad854ea08717bc8215317a2f64c5aa85c56702824c42a0ec9c71a6d05160a2941c929f17bc4a755098496442a996c209265947668ec87b6a9a30524a684f359e6a398a981c245260525ae263855912d6487aa83d2a91e6554167468e8b20a63a22a81c5f50b0954062f394ff84723dbaa7bc20929ed53f61048958a9f7042c69d533f9daa21a4764448189024cfaa7cc7110cb5245e1d58916843f08b410f8286a9ef080c6a954f58076032421192d129e7054c05354f191c215844178448a9df23849054feb83c23faaa76c8e124bd53ae101925ea9d34e2c8e354e7a1f635da172c43905c953962718416a9c7538c41754678876519aa51c261125527a627289e89e6b042c79a545ba94632b4a2d40a5828e094405254e391c24f02a51c6f129462492a70d3c11acd244616882cb02ee2442448c25d17a121e604788dc8df321e444886f8822f1f0c3ee8116a02317bc80854df84b6499a99fc42109b215b49be90a11f7a26fa040c0c9010126162108984a5671c3c5c9933e8f2f15843cb4967924e259c86a92b28cef10840468676a9bb1d3455d52bf85a20b2c0bb92bea9b720a43de81f49ec315ac2b08f608df71c5437d41f58e32095c644814d005a07d2a6cc56b0ac23c6293fc6e924fe495a7bdc5871ef54c960ad9324a9af159c90254d58ace16baa69c14729a3034c5cf49258de22492a67c269219d17b62f6881ca1ef006c87b4d0187423402a66c7d1244d3e5e21c918f1f2e105aa65d3c11de553261169360a98f15844e08ecea0130fa480454c59f66175491954c3806e0fa488554c1a02a02625e5c30b179552d6183812ea93741143d587e122e9)))) (q (q (ReplayFast.packedGroup 6 0x3cf401f802a93db5254060485787ce450210fc21f10ae079a10fd0c703ce0dcca8a84ed00aa10f404785ef043e106c01f805907e62404819930d08c2401c22a84eb092e147c24884890da2463456c821305de559210fcdd91bfe080c116821e924f00fc8b44857807216541f4820310be16cc1fa8a708fd7559c822421f82be109c09b89ed24ae20a4417811711c2087a1b9d569218e079c02a843d0bde24549ae810f0bf6080c3f58035208a090c3d587a90f4a3dd447087e11f4620a41469361243a3ccc2b3814125920fec1fe8fdf09f6068c3458373044d1fae9ae82030bde37f46ff8567084e131c90f882f104e238441193248f9738fcaab8f0483cf1f2c29b81e7011a521401d843500b60fd491b899914f607cc7e041e78f961fac0f3853725a237220f3d0c703ce1f2c29b87eb10ae3b346f48e3f179a3c1242bc1e70f9614dc3f5803910ae36d471b8e5f2406003c7fa48578f9614dc0f387eb1b92215c5e68eac90af3b9c7fa82430016287a3e6c15d02ca39e20f3c1e70f9614dc3f580d110163b6c0998dfa83cf1fac3e681e72af63be23e6c7eb2af639420f3c7cb0f9a23740688203115e099c0f388b28f9b1f2c3f587cd138e3be23e6c7cb0a6e1fac4e38e511db637ec7958035112a1e8c91f47cb8f961fac75547cba18e1f2c2f78857011a108c4e684c5007628ec1e087eb086a016c76a8c251d26260c3e6859507ea266480384591f1a13ac368862b232e028468083b716111f367668e3f0f9a3c123e5c7eb10ae55cc749842320a6024c21a83f51d5a249c0b2855d25461f2c913485794761fac42b8e5d1e06381ca1a90c7166a05947a04b359e8210bc01c905700163fd242bd0c714761fac21a8b351bd238fc782803710ae44b259ac7eb1c521fac59a81411b912cd651d859500721fac21a8b35225a412c3d183e725463ab259ac7eb1b9128ee3f58a3b291a3e6474f47cd826e0574217855d0f9a270251dc7eb2af637ec7288ef91e5210d401a912d10ae28868638f2a90af215c3d149158122016c20d9459147640ca40cc0a116691fae510808d00761fac48a8f150a6e322446e83e91032390c7198e3b1683109c2b08b4090330fa401c85952012080c976881929da3a5a78aca210fd6245401d805b1e2a431c1f483c11daa447471d8e411c8638cc2b384271683057c5a0511d87d200e42ca8fd125da159c7304f158846414c78a8e431cc2159c7e84f15884e21a471147cd8f9a1f2c3e187af22fd2d068f09390922b245429b8a21011a23740bc803b191210ac3f583e910d2471c41387af254e000497891650b0e11848088d01076e2d040ae81651da12d061fa8b409dab108c0468f14922b1fac510803b00b6245486383e908560f04211808d10d2471c41887d11daa3c5612b911c9dab3b5478694c71de93b56215856720624cfcaa78ed0922b10ac3f585ef1442108c04689cd098a016c8298869238e209c41189151e1a4bac23d8e6f87ea266248ac7eb0856288421191c7104e21a408785fb0c5e39bc21a885787ea4a8a429c3f5246d1fae510808d0076214c3f58537191223744e38e351c96395471e82410ac2057c101920b1e2a4e423f5c03b0846023403b805b1f3238f4729820310ae38d43f58e4b04ae45ca3f5c56724be1fac3e789c1218e395242bc4232ae6414c7258e5524be245490f485394420234429853711ba05e42f78423011a27344e388dd0076322429b842b098a016c8cf83e7133211ec76a815d10ae3a5c77e83a1048249ca42bc15d25d6215c3dc94049dab3b7c76a92eb10461f928cfc08d138e237401d8c890a6e4e940ae919f27c55016133919ca7c747ac22485611e7a0fd432b8b48a74b3b7ca788ed490a7288403b8f990846023401d805b10a6095cab99173a18e44762f789cd086a309431586d12a91214e51080771f3217bc211808d139a131402d91731552431c4294ed59d9653ac76a4853a23a0f9c4cc847b10a63b7c37b8f32a23b447496b8edf20623cca96bc8310fa2209c0b28561112a066c1d08ed4a2e7288403b8f99085617bc211808d139a131402d905322e60f9c4cc847b10a63a5c7998efd0406497c48a925690a710ac975885310a2238441692571e3a53ac77d51739442108c82980771f32447441887d122e63bec77e92d71de545ce51080771f32108c829911d104e208c41788e10bde02344e684c500b60fd44cc847b22e64bae21581650ac214c288ed11d2a0d45cea758e969f3317bc211808d139a00ec21a8a3b1f3245a621a83f307ba33da7ccc5ef084602344e6803b086a016c1f98e779332401c244953a947725741f983dd216128865108537147639dc7cc90b587d242d481f8e32a16b0fa409991dd20960cfc3d28595105247ac7244f999cee28ec86393a49cef431c73b8a3b144214dc8b98e3d1c6a395401a93e29477431c51d4ec9883e17bc9754a3b947642d451085371d9132e601b910b25e208ac65c4ec9883e17bc97583e908563e64764815d026645a419f94d923893b262158ec91da204fc0b2916925514bae38c92ea9477431c51d52df8ae63f1a51dca210a6e42d40bc83e901a23f9c6f6816507ea28ea85ad0c7144214dc0bc8e77083e17bc8b980d11d0610ac01a92df02ba04cc4569057012a273400487a3098a42d296fc0351dbe1584a545173938e) (q (ReplayFast.packedGroup 6 0x1eac21388e104123a5ca138f188a0b023c46e9353086a107c2f7903d18a6161c85d881b0f5a46e411586292a5216ec80c448f8102123c2828d268bbb0e8c2af8918891f00d40f38505010217742478a73019e0fa4434871914ce08dc2138077012e1e944148b070cae111c2af8d62960f10d41f383dd083e17bc311859f0b322b8e4bc88c1290921a621a83e707ba14dc4344a73886a17740f3848f0a4214dc04083e723b60184244892781aa27b2247c081042a10d42ee83e707ba00d40f385370a0a107c03b85ef07d222540678b070856249c46e84d9003e00645718a6707c226641e983d10e3216ec24789890e6e1b841848177125e155c7f79310924f36241218203148e295c48bc6170b9d225621a83dd083e023c4cd921511ba137426d89791b1242bc23b83ce90d30fa4a0a803500ee025c3d189171a764d3c44a89270abe52aa2eec505010221a42ee8a73160d2b8e11b82591161299e5338d42924f32a46b749179a8635a48f38d8090d3079c2828081011e23742ee8d5c8a0b0fbc493842703ce14dc434803101022eec2828215019e082452883f11b664a0c6ec4505977621a448b81e7083e266c26d84dd00ee4d4c04784350bde08aca9990af1866406428285bb239a00742c2491783ce4d4c03b841f1336137426d8a8b010221a44938bbb041208546478e05122e2b8a647c6572a312eee668892787de249c43481e7010208540678209115e23741808db8924f21a40f3841f00ee023c9a9899b11ba137426d8927151637fa493c3ef21f521a643483ef03ce02045dd80cf042a40fc10288af11ba08dc1028c8f124e10ac2c385cf1ca92eee4348bba991f00c48854c53883e410a5ddc23707de079c04788dd0412444c48d89270f56161c47090110b9e4d8479e4a8ba15e173a493d01f204d079e04081e71aa6079c4938a8b1c82241c6f54a8b83ce249c6f58081249a098462988ee924f079c54589271b5e2eec02583ef24a52eee6d78c8700ee37b458e8033067e379a493cbbb0ab2082404082150a42249c04095189777079c5458ded010249340308435042a082424283e501aa190452b4a8b83ce02042d38bbb019e2a2c2139216951708546168209120e295c32b8a8a985b241c7214bcd8412176a5ddc081168b33ac9264a8b87de17bc71e8e4908364af47c98829151638ca59ac33f1c792cae4838e3a8b4f0fac50d41e78102079c2d38d5a96134c54822486987de177621395108887109c97084428b4f21a401a85dd0856012c1f782050b4e41fc5dd879d1056061c8e245dd90d2079c04083ef040a08542ee80cf207e29441f88e528bbb21a4162c081058a49322dcc5b90bb92c1e01a807718c6352482287a7102a402419f8d4283cf21a40f382372585079e0f38b07010234ea29ec53d0ae928ee51d8c2a8a9315241f24b0790d202042b3924d1477098411b8035012e1eac3d287e110523eac1fe844683cf079c434c8691b95288623d852e924f195c48ac0d50aea294a434c915010221a41f78205124d25b61f88a50924f4934130924690d32454030808110d234cc9268261040608b414387e70fa652747638d2c90d3245404084270ab2131c434921f1a5a209c41183f101aa493a48ac081019e249c48a454f8e6612142b8854e924f0fbc102821514a24a8452b86571b7e15947e883f11b6524560408d250856033c101821514ae195c7c58d38867f3b1c1f88017003e33da174c42b0f5e208c595919c83cf159c822809b9136248a040c1e706e60204742833f27ae0cfc17481e7011e271c46e935d01023b6c7958ef90266057c01a82430406026c3d587a311c21f5c7bc936120e23cc40078f6520210ba619f82e901024f5c742433f81023722174c0811d0a0cfc121803505d2020456c809b0f561ea44708fa3122a431c493820326c1245648a8eaa924f079c9a9808100aa10f404785ef1a123cac7a6841b12ba40cc9868c590cae16644c4851f09221b4436c877e922b4d042308c591d3d0ba619f808103ce10f42f789151e523be42f7843d122a28842f7843d122a080c12180350282026c3d588e126c23cc432b872f0f523e8c3e787d719f64d4c02a855d26824ae4a5184610dc63a4c1fa908521e2266480385870906122416986c1075e30b43c082e912d90cfe0f393530102015421e808f0bde323c7038dfb083601644ae83f32af240cc9868927092e147c2368491215e401c3868ddb1c121b4436f86d904262d1417781370aba05441b587831a022c1a10fc1a31fe902060f3821f010246aa10fc21f03ce023c2f78a3b07d22c249ae88dd1b862cd4768813323ba0cfc3d294d91cf52cd601b84270ac24c44a918cb922b92c2610f81e71476370c86383e914363c34213956c9477023c51d935d11ba271c6f38ecb1dfa109c099921d0ac22f3251dce87011e28ec8638b090282159c59a8ecb24923bf25e6d3111052000c3e19348966b106c02c8461195e3a22584c0771bce375420d8059124e04dc2308caf1bd928ee21e85ef122a3bec51d87a51052487c8638efc94771f8c6f34a1f884e4efa10fc1e706e6087a3f5c0390b2a217a1b9c0c90076432210fc21f006a1fac10f81e706e641143d288290f562384121805507ea26642448483200e4214863843d011e23dc1018261243a4d844a6817b072a43cc0d5865701c6) (ReplayFast.packedGroup 6 0x108c823801d26960edc2ba8d0116da4a448c1824102862ef440b94a0803b02040da8077024e08540d88203003906c632b85ef0e5e06d40468423208e4d4c0308435235e189c384901b0af248548d4864b0c9e127c3b2826e803b195c2f7872f0e8e0234211904709ce085403b8817003a313c0d98fb5036213c41f394e71b0d00760468423208e205c32b85ef0c421c2400e41b3811a108c82388170cae17bc397874709ce08549a9806100ee313c7da81b1093212cc8d4901b0d462d8c56f8b9b17062b1c16d84668363139c7da8817042a4d4c803921523b6406c24486a305a60b545b18adf1736119c5c14127836206cc21a80770bde23fc19f8081036a108c09381b111b6195c10281d101a6054c05548db8362020410a820501a6295a436c4350bde463c0468423208e1384172894f0e66192ca5b85bb04e619f41c287090f021a546274821929e03fc88a4775a08e1c7e1f886cf886a39da0d9c081036a108c09381b10366010c2c1c0d329e506ce0d88127036a02342119047086a06cc32b93eb184a4c6c10281d184561dd40e841b38362049c0da808d0846411c21a80810bde034c0a98215184a313c9f58709056606cc10292c1155106c60d892ab0b051a7e9c79353086a170432088208b0706d40d881270b063f0c30b815311a9160e0da808d0846411c093806100860b1421a86d90bde52dc2c1953b01fa0fc48ed42c5886a55220d8c081036a02342119047024e018410a9353086a01dc16281b1271e13841bc93cb02a619a42d985c10c8207cc41082bd01c63f0404f82050b0a469c554458595a22b4c10d8ace89430edc6808ad486f3018421a8c2b111219049ab41b1858a195c040821503610b1604081b5011a108c8238127042a01dc2f78379011a108c82384350bde30941628c4f2272028c3688b75013e13ac33584590566476c1f381b3040a2934525832321f63a420d9ca19144a06cc50943798bee0cbc243822b06f21dd455444878c4e236c9aa4379842a1612197c1b5011a108c21a85ef0e663fec2dd8f970e12313c34a90b2858b01840468423208e10d42f78c250dfa551a0f3d5451f85074611581d11ca62edc215837883a30fbc9508e5b272e392a093c081024e085432b81b5011a108c82384e5036315d41db8205286e06a66808b6c824f06d403b81e70bde108c04081270352161c10a81b103a21a6c35086290456510c10283ef26d20c0472941d1836206d40468423208e10d42f7918f00ee06a42c381e7024e04c4040901b0af20744310955883a3108c046904709ca10d42f784870c961d0410a86290456510c68c8205172e401c24c849f09261e2427883991ca610ac0258952836302040da84230bde01dc0d482150b0e079c09381b10d361a84314822b288608149b48ea0836306d40308081011a108c82384350bde463c03b81a9042a161c0f381270262139480d8579242a46a4243864f0c96124c250849909121d0424f908f05660bec3b286290456510c10284f11d4106a60da807703ce049c21a85ef231e02342119047189e44e411581b10352406c3848775040a0fbc7488ea1272e3aa20d8c5ef036a313c098808d0846411c272807701020074384869f0aea0edc10a820516e22e1c5b1832f2861049e21a85ef231e06d40468423208e13a427280770102049c31393550b0e1a6c37188db042a406c2bc84870c9e192c13086cf0eca09bc16281d1288606c41208e4c84df018490a826f2352128424482d305660bea093c1b50102049c4d68585840a16140508a568b0b081456f4127824e06d421a85ef231e0234211904709ca01dc0408c4f0352406c384869f042a2bf40508575286e2a0c52981b3155506a621a85bb0b0a06a468c4127836a0234211904700ee02042f7881710da188400e869f042a2bf200ec435231e13a438f901b0e5e16ec2c2881f0c9e00a400e81270176029a436c1b5011a108c82388170bde020462789ad04062b7a40bc0a102422222162c5ef231e01dcaa2901b0af2193c13082c5085621b2162ce531caa0fbc92d84fc83a300c41f583c9102e3e8c37184fd03a238b215ac2b51ef906d60da82c51d0921e680d9046858b0b140da8dc8858b06d4040953d058a312c71448698c82506a0f3c3f103cd123e4e28a2883cf106c21a85ef231e0244aa290330c460f4c1e780170d3a0f842dd901a836b079c29b848f036a37540408d2907de085410488691bce21e46d780cf1b8222bc32b88dd1be644846f64879990e107c03b899b09ba136c545486987de17bc0198b1d1b5e023c46e8ded084e471c978882f0b0e23848088df310d23794a09822b26c121a6808955d1be506d62478081036a354a282c427085635e443c8d3e836b123c0f38435010217bc10a81b50a0a033c43489eb185a237410488ae93d708ac1f78077084e111441487a513d604c41238b2b2826082448388af14a238f464f901c90d30fbc017807727da442c64f8427166a390a282c41f011e4d4c4cd88dd09ba136c11883ef005e01dc54593951df906d604081e7091e085429b8505019e06d44348ec9216921a611d8b2a836b0fbc01781b52216109c1048e43115e2372282c3ef00ee17bc04788dd0a0a195c4348a670456504c2c3931e94cf0fbc017891b22161e94213882923d63c62434c8dd2ade0fbc017891b2216))) (q (ReplayFast.packedGroup 6 0x4bc4414882f0b0e2384808881d273e3a741d5821c83673a5c96d8ed1045e29345aa80a12ab504f604081b5003a17bc09e81b304ae46fca3d94130086199406985ef2aaa095c8df804328261c640a68077011a108c82384db22ee10d446e820507ce48548ed8a71206a122432086a3129a2e641b84205a1f6355a0d9c1b5011a108c82385ef003a45dc040813d040a520c10a88dd08ce090410181b3063a195c2ee83e91a86362408d8d688bbb080c12090fb1b1217746c74205842a023421190470bde45dc9a9807709b6137410283e707d222546558d810f2e35a2102c08d11ba17bc8bb82030846411ca418d5504820c7432b86fd1ada369417f83a3076e2d9209ec081036a007410a82050279161624983e4840b17bc12b94130b0e05341f78205006208b48788acf0fae1e7c4179075032211220d9c1b52912007209ec3ef036a0074a4481b5011a108c82385ef003a45dca418081042a237409e8205036608b4195c32b0dfa0edc76f8f3d07560bfc5b2432b9d3a4cac1d5812683670814018859521de4bc421382351d2d04f60da808d0846411c2f7801d22ee520c040821511ba195c54a822b040a0c7474b85730ac22e1a00ec01d0102354c0d9801d036a04f40409551005a0caa0d9c01d0102354c00e8e87036a01dc09e83ef26a602342119047086a095c2f78567089206cc41782e509c21e3c9e585b30b7608242ed867d0b0e0b1638b862a836706d409e8c650aea00742b383ef01020854030844910561e7410486cf00e216142b3825716b22e1c224882f0f1e23844148939011a108c82383170bde18bc0d98043281a0b142c38613079a1b6436f85df17162e045c68b670d0a193e3a4837e8367159c52989371daa02740d94585889220ac3ce8071126e20bc4708829028e06ce56d8e8922f6063c10e41a98dbe0c3a09ec1b5036601dc00e80810b0a193c6bb8d711a7e108c8298d65035204f46bf464f803a3a1c00e8585036a06cc3978209011a108c823807709c20b9421a85ef11fe06a43278709045e1c7a397c43500ee17bc11588ff0352082419f871f87de1c249cb8e49215a3c02384ce3b215a3bca2c2c01d036a01dc0d9842320a60234823808129060cbc1db85851afe35dc6b88d650dda0e8c17f822f180e2ecc30d8c028b0b01dc0d9832f036a0234211904720a6520c9a98081042a13841728435003a1c2432785851dea3b3c94882ff045e2d52327c08d008642bc7ec4585803a06cc0da8077065e159c2f78423011a0b94823905301020854a418709090e0fbc21a93cb0c82054c94c8209005a161432792ee8e130edc38482091dea3b3c17f83a116c91c2611582090ace340409341e782ca0ba20d9c1b3010200746a941b3836606d40f38fc50102034c0da81b303ce2354046843500863f6421180770bde4d4caa2815283cf00741f780810456079c77a92911e1a1bf61d0856112311a561338e428a8f42c47e141b3803a0fbc0da8423010217bc2a381b31df63bd49488f0d0066109c8e392f1105e161c4708627045e195ca138f128367151c00e82090d2a3bcc11781b28d2b06d41f784230066193c2ac8e888c9f17bc44e85870c4e3a0432b822f272e3a3a2a3c081003a08ac0f38efb1dea4a447868427238e53bc417432b963a388a0f3c22b003a06ce1f78567232a1fb200ec1e7003a06cc29d81b518ca02042a38d9f0656361a2a3c081036a00740d9853b03ce108c8298c650a8e554400b802d2632193c6b490311a85193e2ca92f1113a10ac2b28d4e8a8f06d400e81b300ee095c21185ef011a10e420b84e105ca01849a993cb2632159c2d985bb0cfa1c5c98d8587089220bc3c782030bb5079e00e81b303ce14ee0da808100864aacaa841e7806206d40d98439003a02040f39551002e4c6410291191a2e389a0f3c1b5003a06cc21185ef011a10e420b84e105ca095c03b806126a64f2c2d985bb0cfa1c5c314931b0c82161c7da8695129a151c29d899907ce081425e810100e21e7c3c78bcc836702040d98d5b010206d400e81b30c9e31949a581e70dfa487c41788e10406532237ecfd11b111b3e2ba856716ed06ce0da801d010206cc327c0432aa213c61f880610086489404684230d9e411a0d9c1b5003a31940d98ea119a23d64195c56b1fa106ce0da801d18ca02042ba856704ae0854102822d16b1049e1f78918803b0cac00e8127086a01dc2f788ff067d06a632b886c824f00742428b970102049c19581b50846414c10a808d208e520c0d988210352034c1db84f104060fa45948a4c89e309041018a4d272e293c6c783191a0d0cae00e92ab0102049c00e832b036601dc1978081086a4f2c2d9920107ce090410193970fd6363a197c657065d0d862b3889c8657360c2b38fd12556360218eca5716b62dac0508adf06460c741958b6316e22e6c173836088cf350474b8d67230610ac0b3826f845a194a00ec2030039079e6c7922d1b49074645187f1061d06ce6c383e929cd06a66a08fe71b0100760408215024e00740699517035106c603081b2803b06d4030808d0846411c00e81b100861c7a0d8c203003a06d40408215024e06c40d441b394e212641f241a9a6960edc2ba81a8836302342119047184a085403086570dfa44e404f8a56803b4d4c21a8077036a108c2f781e7036a020410a8127011a) (q (ReplayFast.packedGroup 6 0x77c01389cd00fe10d491b8657280e1fac9f5869f01a11fae3eb8435003a150406a820f00b601fc91b86410cca0834a0393db01a11f5e2a080d501a2016c03f8999086a48dc00e820f0bde4d6c3e5917c8f670c74749431f8032009c0ed42ab88923a4a0e8c45908aa12f2092c1590249070653d802a836b00740e080d12246023c07c87b2824b074432b83b7063e0bb40e88657086a03542a082ab00fe48dc320863f024a2f0c4e281b5161e2c343a48b0a836b09fc57a875715ed049674e8709036a2bb457785d102490c7e00e80d503a2195ca038435076e271406887eb0fae083c03f92370c8218fc34f91230aea0c3418f8e931d3a15ac58f47eb81a2501c21a805b0cca00743eb820f00fe083426a8a27246d1f5e02d801d007a0c9a2a0c01d01aa00f402d832683a3189406a805b003a00f40ac80d10a8217bc0e887cb886a12849c64541838e0c9e1fa808683a30074312803d00b6188c47d8405081210d43328b5f03a20fd402d854123b629ec0e441d18f96228c0e886510c96199c05d8327239203749ee47cb825604b40b4939d23911ece047861d02fa54dc4cd416782ce4fdc798462d87de358a18fc62d15f22bfc18f8afa8f3f3f2445881850e111e4654e8abd15362a623bac3e509320f823b2c9a116f22e22397c4350c7e214a38fc435091613841f2863f0aa91c261178e9c8d9f00dc3c844e389c64f0a2a2c4350c7e15141f24549886a18fc2a446a3945a2c44511467b82da09c233ccc17182a31243a68c128ccb1adc9a141f383e63a4a2efc43526a623fa2eec57501aa2454549828314bd1656a0384351856030c32093048b0b500454e4583952629bc13f8a5e8a8f2fec1908c048a77033c10c933914ad141e030858514e11416a5b82730ca113c621a8649065e114c1f2433194fe1fcc18f833114f90de616e8379042d12861ca83910ca1119e25283de86f33db4917432f8d3a4002195ce0723aa3822193d01b02510c761f783e91b010c0682e83e7200e41b44cc42b3804e075a10ec32715e22b945734205988e310c3a88c1083e73a5c74e855f0f6506d69f88dd2836712142aa41ab8146529c09e418195221e8a09ec13d20963aa20b3c3ef07d2363a09ece1d1c0a385c69c803325f1049658b8aeb066a2c12051c0a30abe156479c904b1c2d028e0518e1120963cca051c5651d810276980905d133100760da809d011a108c82384dd0bde45dc00e8257029a1c64a09808181020c5404082b907063ff41b8408186de0db41738ffc803b007404081b5013a54f410a85ef22ee023446e8423208e3a4c0928d6b1b26028c6a2816729062604596826716ba03fc1c88181172d028e00e8e93010204946ba81b5013a09042f791771ad654f410a808d11ba108c82394831302028a092c01d1d2606d404e85ef22ee023446e812503561f2c04e85ef086a06d409281ab011a108c82388ff003a136c26e813d07ce331465541ab836a010c00e8e9301020274a9e8215011a108c82384db09ba17bc8bb935311e242bca41901123ca34041db850708ee0acc5b04125803a02040da809d011a237409281ab2a7a3be471f8f0500660fb45d541ab836604f61808e28824b00747498081036a0274a9e82150bde45dc04688dd0846411ca4181251d9a08bc17f80a396aa028caad4125813a007474980812a7a08540928a95046a34041db8b56824b06d40468423208e17bc04e91772906007474980812a7a085474f81250cda19ec67085ad0b2a0bfc5b4412587da007474981b50bde02748bb8977036a023404e88dd0bde45dc051801d010254f410a813d0249028e0308435011a028405180c3018227b407c80fb1ec606aa09ec01d010206d404e953d042a108c250935300c21c3c9b38347092646a2092c061011a401c90a91db15ae06ac53d80a300550276040801d1ab2007474281b5027a0074040809d2aa2010c10e81b5027a020404e95510086005c0928257011a108c823843507ce266422c86bb184a13ac368931a813b06d409e809d0a7613c204ec1b5003a501c09e812518ca095c040953d042a02342119047086a0274612820526360f9c368955f23b502769a98061036a095c0468423208e10d42f782e5271e13849e583150b7607cc33e87170c564d5435183790d3e0dbc15e809d01c600aa092c1b5027a02040a3920d01a604f40da8147003a48940219407011a108c82384e518ca095c040953d042a17bc9a9820507ce4854538901b0e2e18ac9aa86a30c820dbc092894c840b15d41168b5921f62ce4798413d803a3a140da8423040a020409e80430b06081409e8061036a524400e80812a7a085418e832f02a6260c250431d80c206d4021808d08461dd2102c205027a501c2f78435036a23fc04684230a8e411a10ed0fb0602394209ec01d027908160da808d0846411c27384e9003a01849a9813d29220fc4655413d827a06ce1f68e9e827b43ec74f401d836a00742f7808d11ba020409e81b304ae31948df9413005a010c2c382050a0a4bcc6b9420587de081421392f11d05081677e94d9113906ce09e81b5003a17bc8bb808d11ba02040d98d791aca1e5c6b841b3827a06d40468423208e17bc00e91772906020410a88dd041206cc102948907de3bcc33c8b6b045e195c1954205884e0234211904707de13141de8033238e) (ReplayFast.packedGroup 6 0x17bc05187050c3e1864388832b06ae3aec0ec94b705de085a195c01d00fa094c05187170c3e1c4414d8619084617bc195914f0f9614ea195c4350bde028c30c918f00fa187c3828717080a00741298b5f296e501c33e832b09060de416e82190672455c1ef84a50a82117a1bcc405205225f4233845e8657007403e825301461c5c30f87110536186421180d50fe6151a14dc2d908fa076209ec87b0276159448640a3803a01f4051813d054a0a6c3b685ef0146007403e813d05360d041aa865705b20a9430a940708461014129843501be40a409680d505f72b648eb429b8146195c09e82d900fa007415282a90c2a501c211825316be10d414d86b30c8618fc46882fb043252e406a83790a7a0caa1bcc3190ad6100440b8a62865729bc192ca5f04362a3217dc6b3086a25f47ed83e50912120c16987390cf90a6e05186570aea028c00e807d04a617bc21a9407027a0a9406f865705b2108c0d582fa83db0e349c641ab978619e49088c23050630543aa8c26827b028c30a8657003a01f412981d90432494405186570aea17bc21a80a3280e007430a807d04a6076432b836911a2037c15d83710fda08648ab842301aa05442c292ff13720c642c140df84320b7410b8f6d03da1952051c4050812007403e8253086a17bc8c7862501460a5415281c503aa04f41a08c8320ba00ac0d580df077106ae2f7918f296e1b84a5282d2827b007403e82530c4a028c0ea81c5039a0a9414a8587086a17bc8c7841b08461014204832501be234416c836d0262054409e830109421ce414d413d8aea06ac09e832b294d037e39887352442417401580df08b655aa19aca570bae2982192c295086a463ca5b86510fee0c943c287810962126c19083df07160084a14836c864b0b6462a82fb9d6650dc2ee427f827a04ee09d8e7e8147007403e8253086a17bc2119407014621e410c837906e20da415d8bdd01aa2224139842301aa055e5308a9704fe29d2051c01d0846501c03e82530c4a168421a85ef231e106c202831716be225417d8c83066a1da40518747075e1cc491081570906117c25683248baf09f453a432581aa2adc54291811415055e21a9260814703542c38575077223441b78131064a2f8461581570c9229c41f3813d01460cae59c904b06550cd62f7843505f6320c21180d5003a01f41298895280e18948c78405296e0cd41d782d30d260c8424484a50bad1a4ea0383af05a6417406a8253112a18943bf851f0912175e22f92210dc20c2c1a29432866b03542ba83348a8f0c6455642fb8846035400e807d04a62254a038625086a17bc8c7840506e20da40a88307023e0c2c44492210a0a234417d905d0a8e120c436845e8a8f23fc81642fb91ca1d9c17d84830952117a2a2cab715761d2455c4487988e31143a68c10880308c41954335955a0c6455d874b15710c960a8834521950c8682e90db05a50abe2eb8a5682af0354556407d803a01f4211904902ae414c0a9415780fa00747e68157291a4124211808d208e010412a8b5f086a17bca9781530aea123c27485a1090e452c3f8869d0d2601ec3f54157803a055c2d0807d084641247e68b5f00ea034c9a982ae8637190ca3689a6855f20840a9415780fa108c0469047003a095482484350bde452c31386e30da2195c3f8892904321fb48ab881f0a8a17bc3138657076e04c40a98f930aea055c157822f0fad0abe15783190eb61d3c5e28bfd0642302218cd4371d650abe1578d010a8d0abe5e08bb906322eba0abce931d2e25ac74a407d803a10d403e8335007a055c4c08401003a184c30b8657076e0c94157831a9303016c4ea84a30e5f0fd41ef44018802055e0ab90c50e5d0c9e21a805b0cca00f47c3802b289e411a0abc33500b6007401e807d02ae0734157832683e741dca9b904682af0cd400e803d00fa16845af84350e5e195c30a848f02ae07cc4a9d277185d1cbe21a833500b6199400e807d0bde0344047935b0f961cbc80380fda13a03f2397c3f5066903f621a805b0cca00f40438999037e03f49ce4709807a0ec44a393208637195c397870883e700745af85a1086a016c3328615280e208430b865701a226544cd84b90e5e520c2ba831b03e51a1e18d8e92891f10d402d866501223e1c4104335803a01f42d08b5f0bde123ca0386150bbe20840ab90c500fa123c30986150c2e195c00e85a10d0e0bb414e81c503aa0af44a780cf0669253e04780612a72266a343c99500fa123c30986150c2e195c06a8687208e520c5d88e9d0756287249bc8b1115e09f44594915a4ee231219ac995066a28b450e93ff1455123e0ac848e827b04f475948ffa85a3f1a46dca9729ba2ae244ac01b2725123e06a848e90f30864177837890db12944cc48538e92311a410c09110f1165621a80c115861652384c7910e111fce54b8ab70ea22aea384ce9d0e12297452d8a648fdb23345cb849f200d0cd650e8a2d066a28523abcab9156e1d5c54b407d80fa1fb43f9481794ba1d5c532468781221a1a3f9c3b7138a0564aba47f18c361864ab181d88fdb195c03e8400864b00f44ea412598062fe41928c1e813b401c04e407d824a035402d807d1332128c03d8159138a2b723f5c07f09851f5e5da8bad06322ef22a0c01b277504962f781250fae186430d801d0a82035401e820f2626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c1298c5d0b42168c09e8b5f0bde05c413c81570c26059c1f38485172e085c0e890470a7207543c88c971a1e341450d8d1a83a322c445d8283115d059e2f7801d16be01f412980a30b42037c62e8075280e0794067817104f2055c30985a3086a0f740ea89cd118a22f4475816682e3079412985ef057e0aec15c81d081bf04f405184350bde1014211861502e2320c06f83b90ede240a06fc5ef086a007403e940710f2320c09e80a304a60a9444a80d501be50942a1816f0a0905c630a8423080a028c0b88485003a01f4a0384350bde028c13f8b9701aa085c12981d7066909fe250873b0aa9075e5cb8435231e0b4ca5c90e30c9214120b8c435014605c43998405120505c6211807d0c3e007412982a506e20da421a85ef0c2a463ca0385a3027a028c0b89221061605420b8c0d502a2270c25384a50eae059c550413d8146007403e825316be17bc09e81710c4e18aca0387170e0a075c0f9c5df0cf9075e21a848b09c215344e6854b003e15220b8c01d00fa094c09e8c5d014601d4a03817103ca033c0e281d707720b2c1c381d50d5d075e0f2905304a610d42f782bf05de20140ea8551139a190c49b41c58b42094c5af84350bde21e43148f9706ae0c441594075803a010403a81e52aa105c6051813d20a6007403e8253280e03540eb817103ca4afc00e81e50bde07544e681c5116222ec16386af01fe103a0f2d353097105c600e8b5f086a17bc8c784b9019e05c20ebc01d0bde0afc15d82b90972033c0e8c1d103ab13841ed41d1939a22c445d8273081d05c62d085ef02af23047cb413d814601f400e8405027a47fc0ab816b07720e1c357416b85de4c2a0abc13d003a01f421194070146243c202825302ae18640b581c50d5e05c41c681cf82a20db20b5c435057a0ae415291572792190431f924d0a4e4bfc0bb41578846035400e807d04a604f4a0380a3121e10145af84350bde189438b87050cfa122c5cb854d0942055c169816b01bd055e0518405086a243c00e807d0846501c09e82530c4a1c5c5af87050cfa122c2a58b9701aa47fc0d5930b054a3f4c8ab84bd09e2055a0e2c43520ba12142a685490a9506ae16c87ed03b104f600e807d0846501c0518253086a17bc30a813d190621e40d58b9701aa037c8878273066906ae24280a2827b187c30a801d00fa501c051890f080a102412984350bde12145cb854d0a96128439b940b054a07140ea8fba81bf2b640a88a288147007403e8253014631742ba80de827700cc01b8d2681d710d480383dd0641039621a83e707ba0c0206fc0a30356039400e807d04a6317418b85ef0c5e037c0469049008255448238131068a0d743fa88e7229645444a785870b46168419681bf027a0f9c07583190ad6356410489a10e961d545d040eb82763acc0758b8d16ce2d645c48b8b0d020dfa09dc13b0ec904f653891db0c8211644a6847928760f6209dc0eb04123562075c44910521f0c075889d000600cc6a890731ab903ae1048d5681bf039400e807d04a6028c62e84350bde501c075862b0e0a0d5c75d80df03b103ae00e807d280e039412980a318ba2d7c21a85ef0b42265c07587050622184c1ab8ebb231e320c43c81d70c9619f42828027171e266c22a8f89097903ae00e807d014606ac072825318ba10d407580610fea249a075c01d00fa094c0518c5d01ca16844cb81ab019e05e409d80eb208e239c09e8ad9039d037e17780de839f1a8c29494371e9904f656c8a228277028c0d5815081d7033c45f813d1151039600e807d04a6028c62e857501c9033606688eb1229039605181ab003a01f41298c5d086a17bc07280eb0c4e18ac38b8705053603b42758459172e07447e981d912fa0d8c1f290490c8204ec06a8a1681db17bc00e82530c5631744e6899b0032009c04680cf03be04ec1b188a881d7007403e8253014631740d580e5086a17bc31785870b46073c07687050622184c275844b08b2116c7e690492aa20d4418c87cb25fa194405d8b4b187a30446238c0b01d60ddc36640ed814606ac07281cf0826007403e825304fe0104aa8806101da19d422e907703ca0da2076c07d003a094c0518c5d0356168407281cf04fe0104aa8846700c2104c2d184eb08f21b7c1b4907703e629ec07684bc84ff007403e8253014606ac0728c5d0b46059c2c3827e83cb07b418a41cf803a01f412980a318ba168c0b38587035617bc4e6808d04fd06ae00e807d04a62d7c2f78091208e177c27384e9280e406c91082c481cb007403e82530146317421a85ef01ca189c31587170e0a0a6c0d5904709d611645cb81d11fa64c2c0ec897d06c60f94824863f039e03542ca41cf819e264ca008b6f0eb62afa0d5c019004e07940ed8219229d039600e807d04a6028c62e84350bde06ac38283110c26332c8c780e52442411c22e84591a26073c03087cb23b641dc97e83150ca20d9c0a88fcd0176100410284b70655073e309801d0622094c2f79551039e1c6c15c92fd0a09073e06787f3229e192410c83348357028c00e807d04a631748a88415208e168422f831b08ce06ac0e781bf05ba253a233c2d904f20da415c86df0629117e00e80d31f9a054456c8a2d14461d6450e44158032009c20a87fa88b7059c13f44018ad6158c756432b98222d2c0c48ac88147007403e8253086a) (ReplayFast.packedGroup 6 0x103c32188ca8033501c04e807500322374046808f019e10d400f8665004a00745af85ef00f601f437284e30e7e168480883b680fb10d446e801f0cca107c2f782532a3631740e2807f00f9027603a8019083e1bec04e80750032237400e940700f610d400f8665004a14dc5af85ef0e7e138c1869058813b007403a801911ba501c03d808d011e033c20f84ed0bde17ec18b82532a36317404e407b886a01d400c88dd003e1994012801d16be1c54381873e8033501c00e807516be10d42f780190cae52cc808918f00f5006600e8075003210d42f783b704a649a493e80d500fe01f415f9333234901f62f783b72a3616841298b5f12f201f4a429333126d01fe3fa821905de3db45a94019a80e01d400e8b5f0032195ca5990110e1e47b403dc0d30b422b8a00cc075083e00745af84350bde032c03d80192032023c0764019803a01d4065807b16be17bc07e914b01aa03344bc84dd083e188c361807f003201842ca4019803a01d406580fd0a6e01ec5af85ef22960354066897909ba1b0c03f801902f2055c17681c7029e059c4d382c9021a340451c8a1d030628120b3c14f0f22475c74e81351cfd055e00e8075019603f429b807b16be17bc8a580d5019a25e426e86c300fe274400c9483098a104c115841f0c4610d435383310fda3a4c74b94310f66473c21382ab105e209c470882302ae059c393863f248614ba0b3c3311d3a247c1cb4157886a1d0407584b1093e1492066c0cd290903f600e807b083e2d7c2d08979290a266c076c08d01cb0344066cd011175032e03a84ed003a2d7c2f785fb062e094ca8d871924d2168406a80cb12f20274a4240cb886a0afc16586b10d664d4c33280e50f2201246908d0f24a632c204ec1ad03a2232445d80cd039a22dc34682d7052101fe35f82a70d4d006600e80750bde546c03d841f20222d7c21a862b0356501c80c808f0032009c04680cf03b608648a7879e80f70b2c03d407d96be0adc1738979290a0064159407b886a17bc167935304e6469203ac075218e007403e80cb23fe094c2ba897500f605ac04e807f16060ee45378383064902762f7801d00fa032c03d80ed02d647fc4ba857500ea10d4999807f013a0e1c89140eda0920d748a5407fa3fe094c2f781d920520b641be834106aa452c98d812d15b2174a03dc07507ea007403e80cb23fe25d42ba807501da055c03d843500b600f412993590cca2d7c91b899901fa075203dc01d00b6094c21a807f00f648dc4cc816708b205c40e78619208e266c046905e839f016c00e85ef0c4e1f2c211905e82e3007412986250c82073a0b3c01d007a094c9ac843500b619945af81710c82059c0e7c01d007a094c9ac843500b619942f7914b01a2448c66c81ed039d055e21a807d01da032c03a805b0e5e0074129803d086a4d6402d866516be17bc1fa9237090605c4893863f0e0a0c2498d86e081db007403e80cb00ea00f41299359252a10d40ab820f01d9075631286410b05027600e803d04a64d6421a805b0cca4e741078b5f0bde01fc91b8999013a12340b88641224602342118b012296558482341bf85521c5c35340fd8e2e1c1498740cb80ea431c00e8b5f00ea168401e80cb091e01f41298c5d086a17bc2ba80fd132e075410781bf0fea0ee416083830712320c309843500b6199401e85ef07ea266424192210dc23bb47e041d5886a03f40ab8387271a0e141c1807d003a094c0658c5d12ea16841cc857516be01d401e848f00b640341fa8085010e448c08090490262075459d8b3f04362cca0eac18503aa554c72f815d1dcd07560cf87cf105a4c720c2c1851caa057476f418582ca057c71a4157803a01f41298075007a502409ec43500b619941fa9007259903f600e807d04a6032c62e857500ea016c01e80fd039a06fc09e8157064e023c012808d13ce034493c88ad031a22ea0abc70506120da209ec01d280e0834107843501d903f600e807d01962d7c03a85a1007a123c00e8253007a502421a805b0cca0fd48038999010a021c2418a7b213a488438283091fca41dc1b440ed80b619941fa832081bf310c4298c448197007403a807d019600f402d88fb0c3e101421a86650bde0fd480383211332120c91087392a4d032e03a801d01470ae415d803d00b623ec20484350cca0fd407e4075803a01f41298b5f0bde028c09e807523fe06ac06f862b280e1c5c38280ed02d6032a076c1f3091613845cb89cd042e0c7a065c5ef003a094c31587050e2e189ca03905316be10d415f930b054a19f48ab848b09c21c7c1ef89cd01da150c065818481bf007403e807523fe028c06f816b077212145c240df803a01f4211940704a601d48ff81ab027a028c5af84350bde037c0ab81710c3203542428b97042e07644be82a90cca19f4271830b06920bea0b8c5ef231e18940b3c7172375055e129843509162e5c10b837881bf108c202801d00fa01d409e80a304a610d4152915701be186424287750c7e51142aa40df80ea007403e8253054a455c15f8423280e04f40518b5f086a189438b87050cfa122c1ef84a513862b640a880d5145101d6051801d00fa094c21a80df18ba01d4a0381e5019e055c0e281670eda0ee41658387090a07542aa416784a631742f782bf05de07544e68833126d055e03e80a301be01d400e940703ca)) (q (ReplayFast.packedGroup 6 0x3cec70d8ef1006e04cc8ee93110f561ea4212842b11c21f3c734806104620a2211dc0271d4505ce11d8b14822300cc1f592f08117009c6e68027003204447518037287a022a088cf3b1c363d5c01b912d0f4a20a49d040278e8e044418d817305360edc01343198292137c20f91c10156237c06989df02da02f484040278e8e3404749841f00320c647588729004d0c6620f87470032522c758872918410a6e38c924106321ac4192417386460c6c20f81110e8e006414d8729085a05cc1958e93076e340419680278e8e009c610432d883e1d1c00c948b18410cae38c92e92872129c155822b04a60c94196947d064d0c963a382bf05961acc1dc8c54855750e49748747094e51f438c841f0032522c19291f118a905ce088831b06460a6c19582ab0e8e3404394801902e50aae2168729083e094c155832d861637a2195c29b0e52107c3a3801929160cac1db8d0118410cae20f8dc905570ef415540278e86400c9528026864f4ba48998fb6864b107c38c92e9029649f43128dc50d4240e2191c1111d3d0b0e0b292bb20c60b0a18dc1110e8e15d400c829b0e52158c184429b80323ac213ed1e925b104463a3801900ee0a6c1d5827d0e5204442ba81732aaa0c6495282bf05960ee4610427d853601dc00c831b04fa4d4c18c921d10621f449a98423011a10dc19184df029245bc20b909f20710c8e2af8e9b138239f213ec31b07560a6c211855f0e8e00642ba8305155a304412b80c90fea2f441918b01128a0c7c13e432397322d2c0af8e7c863f4ccc1c2898c86370eac14d855f0e8e006418d857506220edc54b80d30076487441788e1063e2d1c0bc9267045624741338e30863f0594718431b80320c145568c1101a61fd4ab983371696057c0b28e3885e74a9439e86d9082d0a6e213831b06464874417887505361ca49c042b3883e00dc8dc9163045604c43129355250d0a6e90e88310fa2209c41188290f4a0eac18f808f083e109c2af874700324b1c21b82b305e60edc6fc8a97138203546f183f509be476c60684170936124414d92a50c1a3152179c1b1083e006438c93a301aa0fd48ed847b09224dd49698de285671d1c159830518221c9c38c943901be378c179815f07720e1c5a54323863600641d5831f061a3a9a18fc55f0e8e006404e80d1152e1fd41db887d066e1c642a28abb1486126c2968aa686371d1c00c8575243a044441487290f4a0c6c9638dd08637548470141118abe1d1c0884319aaaa053412b913315490c46a3d814d04ae4704069430d884e157c1864305876e34046084111988e0acc3a1900310fa1cf40f583a5073a0e5460586c5294e2d2c0af8189060a2b2440384a3095e20f461e811118710c3622382fb886e018439484270abe209c17d8639104609842d9894d0a6a0f92184cc4710fa07ac16dc217294d0b4e90d8f3b135e43f4030843707ce21bc666402783d60ae401390d70c4505ce13482d3251605ca155c42d0e521d1c00c826904620c2415582db09a2094c766430b84d20aaa0b9cc2116e609a40b98bf2861310b48154301a1fa21ba17dc43700c2157c2168729105e209c31c8875104616cc4e483e507fe288216fc26917e10b6ea458bda85af00dc87042d397e621f45f342ab8bd20aac8ba42cf84ee29d2162ce3b21be3932159cc4710fa3042059c0b312350aae91c8636855306f44cb42a7842a54f452b429b98320f0c60742919636302c1918bfe850708143b1875b0ea6315a140cc430b96310213ecbf104fa2e1a13fcc0d186a1d4461b42738b86199498783e48437295c54b828114e906a60d486690122105a10bc7430e7a0ae43338278803b00744d5420f8ae21c920f9d4070d3d07962b992b283af136c28b41bf8b4206fa0eac6b3065d07462198902839f1374a8f41cd8d6e26220e3c41f12c906c621b81b0838b107c37d41bd87ee48620dac59b112d06ae11993b083070cfc64a4171848e3dd20b5c3ed13b1059e1f48ce482af006481741258bce13da07ec2db089903b616782cb04e61932012cf890049039615f82cf042d033601982de819714442ba409d81a22ab203fc9fd1446065450e407ba3921a9c504909280eb01540608ac3011e00f415e82d101e203e40de8dd6804f0e8c0924025807a015c04382e712f5007e35986d90cfa116422a84be803b12ac8024019803a431c00c401da80e01d400f801d0e1e1c641db401d803e006402d8075086a00742f780250cae52cc54a8c8304aa094c0688708804b10d400c805b0cca007401e8075083e2d7c2f7862f076e0c5c129951b24d249f42d0895312f252144cd802701a249b446488c511620ee43b686810706232c32788b8803f01d400f8025011e023403d870f01c901ee03a801900f6195c03ec3f525bd01ee0128413011a023c00f807501a20332012c5ef003a10d45af80750a6e006400f841f00b6199480c89cd09ba136c91080250c5625e401e83f50d8643244cc848900f606f44a7407b8bde01d420f8623086a00641fa92370c8218ac00e914b00b600f429b8c2f036a1a9a012c41f09ba016c33284db2442452c01e80d100b619945bd814f26c5007e21a801900b6199400e803d00ea14dc20f84ed16be17bc317831704a6546c38c926918ba49f42d0895312f252144cd817901a222ec45888c511920d4c47586812342) (q (ReplayFast.packedGroup 6 0x99c440898b001641343f340519d5a020c028841d064a034c14792551d2e0e8454b83b7131e290c157818b12e2282a157c41d051e495474b83a1152e3f1455683f10ef63d9c5508ab7135a0aba147c215051e295a192cead01060144021807705b60c942b385811d690c9620e808d07e210dc03093531ece47bc8ed851f0b3a169424884971fda30a414d83ef1b490b6e1f882a99ece47bc53885791f350a3e10482031af101461fb8f670b0e481c236841d138e023403b90d3051e159c68a8d111cc2014419182db05510c8e4fa805b0d42266417cd3d9064101464e390d31cc234441fb8f670b0e10745e78f0d210a091402882a8851f016c903846d07ee3d9c20e8043011a0a3c17c82491d2e2c041908b9527ea2664015954b1ffd0c8602d849714f60c267b4918c85f3434c02d83f71ece161c9038461138e218c1548999092e2f240e5918c851f434c1fb8f670b0e271c20e8bcf210a0aa4214920481073af47568083051e03541848dff05f233d46994309849641f46c4890711de4e0c72a428f81063ab41478dff05ab0fa427a83f515410a3e756808320fa3a8a03ec3f50e2601f410bc3af075a03aa0eac58f2669020e756808301aa0754147821707e22a841f78d49298a368a10bc24b07e210dc6158a71042e27746d185cf08524b246cc41d59d5a020c06a828f0496075453083f115420fbc6a4842b259236642e789bd135a550c6bc428f9a6609e61f892ac83ab10f4756808301aa092c53081d5042e0fc412e8567137a366210bc24b04120fbc4779083204d07567568077010603541258a61018610f4556809b1b4a28ec1f88061111235e48ed8ac309220114980849b093a097c1ea83af0396445a04dc09b1351020e75689c70106075406889f103f6085c6dc8e11288e386c87f9134842f092c13c8fb3051e3d5a0eac9c707ee29c42d981d51c22511c70d9013226907564e38eb504964cbc96440839d5a00fc4e3805b07ee01dc803843513320f7424181d501a2202c7e7808316f6128c24b809d00b2233c4ba840713ea1cc4641878683ab3ab41fb803f138e10d491b85b3210a01dc051821703aa0c22051c05b07ee26642448483086a0f740518475092e25848c687cb2739028e1fb843507ba401c02c88cf080e028c3e58320842f37b410b8f0c83ab3ab41fb803f138e10d491b85b300b6266424183dd210a401c03b81ad0af61f2c09e80eb213a07ec17b82d505de164419181d529ae38420eac07711ee45ac130855712ea19441ec81d525a90c8e2c8824507fa10fc7b7824d10ca219c4358e110faa21343e787ef036e1764a5181f88637092c1018f70861300fc1e081ad040616445a185db28061f02182cfb51f3a11e217ccdff021636e216fc22b04924adc74b42db8466014216cc26b1b510aa673494d51ead0a6e36884910efe1b5c00f8416851f092c13c842b259109e67308e691b7210a496442178ace092c0a0926f25921eac3d283fb07fa236441491871f490816068825d14c101d621e90170b9a032486a8cb300ea05ea0f5c7b9104906be39185b1139d032e1d082490a1a21ac3f789488117106c4ae926318b1007604580270e8e00740d781eb0c42032c46a41eb80860f5c2528f66835f00743a3808b004e15d438c89c7076e03546808a96803b00643a3808b03d6157c01382790e5206bc18280430abe1c6412b947917a20d7400e41af8032157c13c8729155a1d1c04581eb004e035404e8055060a1d1c38c820505060d741ab835b16362ffc5e88217053606bc1478b8685373c440a08df0842f168ca9f89aa840b1a5c38d82f9236503f633790af2a09022e00c855f01161ca413c802708361d1c07e8205011a0edc2ba821708e20a6c62a948b05e6028428e4205804e1d1c00c83b70aea085c4e380d481fb00642af808b0e5209e4013874701fa010c644857481fb00642af808b0e5209e4013841b0e8e15d44e380fd01aa151443e82168117157c01387470032022c10283b70aea271c10b948901a9085e3a38757042e236a14dc4a7096247ba102c747076e0812045c55f004e106c3a380190536010c12b8c89291618942ba84870116037a14dc02700320a6ca9589c701aa08549968a568537157c0138747003215d46228279040a2ab43a480d50552310a13cc747061103f610b82d9096a129c2588279093630045668c3b186e49dc61f8b9d00d203f213cc4a709620f3a102c74705b6121a00ec55f188e1d1c6088487040a1d3438b801d0d2e0b6413c8b8717fe0be40d78ac91e22063c4b5408b8b3e265a013c0271d5a022c16f856b06360a6c0138e9729c6484a18dc02700323afa16fc0270e8e00642ba8ebf0ad61d1c1d58c11063e0b7a045c0270032022c7a58e0905670eac144c269046243f449d408b8e8e15ac144842901160edc6808305152e034466081b1055720bc11dc5b32731022e14484290476009c045841f0ad601dc38c82ab25d250e40a5822b04a611846e28473094e0c9481c86230b0e0acc1e58cc128fe37b2159cdff22d63bf2144c23b004e022c2b580770e8e006479d8e1b1a3a0eac01b82891d2e0edc09f8247152e458c98880d101aa1eac3d4842500aa41ea144c2ab04560c9a11dc02700320a2411d8e9729c6330211dc019004e0a2404587190476330441487a50f7a0acc6e642898ad6) (ReplayFast.packedGroup 6 0x2952034c09d1932014404180a300d2010c2c083f30ac2107402c89e301da2f3c2bc828127e903b61f98561011a010c20e805906ce11844f190d300b603b413b81d3026232bc731816504ce2fc459e84a901ea0c220e9c41d07e6278c02c86a111aa37dc0e981cb1d3246342548b1b17fe0a4419d86d5188901a605180430b020144041809d01460fc48f78f670d42010c20e808d00d20a6c76240698ac247bc2308f6701a62e7c7e28aa1155a04c44d684a9195e295c50580691b35028e1be89c7013a0df406a947101450df604e8dcf013a3adc041805106470c8c90f43798f5623841a4432390521e943f140a3842a466452b409d81460274041832300a10d76124922a8647109c1fb835d1ecd03b602c895d07e603b41914281892212541408c2886ef0804905435d8b0e1584902435b800e4c5a051c09d0086160405141e7911e14ac67440a3813a028c0f342798b2234fa051c09d05b602740218581013a028c0f3c08300a2109c1f88f670b0e48141f88f670b0e109c2ac82331f06218446c8fad105e11141bc883f04ce4e6a051c09d2912020c04e841d01460ddc1f885750c5a30a2051c37712e902760f3808300a202740f3803f0b02079c1ae80a304f2020c0288427261a11ec2b09153088e209c411882f11c220a441c8cdf1bd610dc1ad912302b614c41ff8f6e86bb079c041805106ba0276068809d1f9d0d7602880830ab2028c0f383f3084e487c417882711c2208c1bf823306b74c34130828703f6463424e88908147079c1f9805b04f2020c028835b0146417c04ec0d1007e158404e40a3884e1584223882f10ea0fcc53885b300ee019c1e080a3215650721adc3f300b600fc2ac837d06b902761ad809c86fb15641f98077084e29c490f882f104e2384411837f04c207dc11983f314e24c3414381fb231a125c2a980a31ffd09e60f3803f0b0201440418279073a515c3d2837c86a3464441480071dad09e612581e700b60fcc1eb80d120be27c41a88a610396125c13c895c87af079c0418051073a109c2b0844710521e943ee8077138e028c4b98eb8873b092c195c427259106e61018591037109e620183de83cf020c028839d01aa079c13c8d3883cf0354461842707e209e42b0921d155a20a44138573104634c4263832b22f6493c69b85e11a4a10d40f343c5805e46421cec051010603541ce824b084e0fc455083ef0ac24b248c88d9f074b00b42c0439d8496230c1f88aa1073a09e41d283c38ae6158455643a5884e15848b592c91aed0e761f88427137a0fbc2b0844710524eb46ad43978b2243b21c4c21514ad0dfe8ed934512990df68228e8686f30fbc6a34377811e0fc402283d307a2169414d436780b6115c2298b9500550d8e10a8a468107020c757435d81a2417c556835b89522dec2018058869308c4925432f898e179c76c800d27f10a6e9a988f105350cb61968d2e854f476c90a84830e0108363358d1e830f061c6e4408381060d241068050853710dc03091db14e2147c24884970af20a6c260420d87e247bc7b3841d00861604046832f01a63f14153822b135a0944106432f88ea0fc49a9843700c223c48ed8a710a3e125c2bc8fed05363aca106ce931b8236442f388fc81df08cc07740838692107402c846d07e62574350805b00860234028832f11aa020c8c68109092e2e549fa8999005615e47ff80e31686051c1944083869210744ae83f300b641841a4841d12ba0fcc46a805908da271c35090d3291a023402886b7092212541ad859d041a0c84191901b0106051c20b8e93084a0924157855d17a10d6e1f9841d00b22574869805b008602345e78e290af215f40b280f516922d442e58b4e865f107402c846d07e6271c4ae90d300b6010c046822b06b646340808109092e2e549fa83df005615e421280e316862c04749832f055d0d6e115841d12ba434c0fd81cb179e42142bc8901084a38a40b2910704d63ac21aac59119490abe1578e5c86a7499caa98179166d0d2602883491b920354153835508c20114125858106a50d5606a82a7008a16041aa43578c8e0f921aac0d5054e01141258a6107e2154c1e889ad0806295c1aa82091b223514a24926e86ab092c0308fbf04c223bc6ac43499b92271c1a48461049601441a9c33f1d550d4602c8403007e0fcc1ea89f114c231e40e5880a86930fcc01f83d50b0e092c7558345a70e49ba1a0c5e328ed0cfe26381410aba3e9219ac3670d0d0cbe1d08844865b059c6a2432b8bc6230c94d42df92ea2ab2147c42f098e3b64005800d0bce08cc1338ba2832308ac12492b71d25061e7148167885e326a077d4931ecd03a6383919a81071034a37890080a33af40418ead00a203bc0b380d3051e01040c383e901d21084054822b1eee24cc6a440e9830e0fa4550858f032222742248aad006620a425984b1093236643de8a0b156e2a9c1e280e8830f39546c4842b07de26920b3c10b1d4503be04180511d5a0dcc077816703220b7c9348e9707420cac1f483f515423034589898f030e2d22195d2691d2e3954193c42b055d06462b38f3327de39820b3c32707d24e2c22440ef87760c9455981670ace0cac16f8bd501422c8c0c3819103262d3456580ef18310cae7998fa11e19059e1938fd11c861a540b343278b5e3952192c5910b1e3bf2157c3a10bce)))) (q (q (ReplayFast.packedGroup 6 0x1ebc41190670fa2416c0b080b70a6617940cd805322b20e041cf40758ce6258a034d2131136451a028c6b507c5001e03480831d4a020c04e806900a2001c03a80dd00fa49a40568d8f22363c02056c4270ac2487441489850ae613144ed8ed680fb001c034808301ba014404e807500fa02b477187971d3902b62b0921d10621f4407f811b015a08cc2b98122815b4874020882b0f3a1584056822b0ae62c6c1f78209024e063c038412397a2028455640ff9b0227046b4407d80ea001c041809d00d23aa403e935301fd046e981825b279903fe26f8421011a10dc20b85730e1644dc2bf85068157137c210808d086e105c2fa870a80fb034c05580fe80eb001c041809d00d2014406e80d500ea0f0c702407580a201a4041800701ba01f406a8427086e0184444807513da03ec8ed83e704f6549203ac05100d2020c00380dd0236035404e807d18562224030824b14c24d4c03a8077084e097409193bd07ce54240178d56824705a4091908e8237109c08d8d8e82470a9454281ad0296298418b88c3118213b438983af15720dac54b86990d1a048c15081c91132295c37a86c70bca133c55d87ff0c92236455a85c90c01046e2b083c480fb15840bf40758d922502003c0dd013a001c03b811b084201f46598075086e259a03ec11b013a001c93480dd00a2020c034807d030a158490e82050b5e0642102c8310fa2158496b895f1c9501f606e809d000e01dc2108051010601a40a4856100fa0812110c5af1c9508162d78e5a80fb15cc11082770a162fc2003c0dd00a2020c04e8069040a15840bf80071b8e109c22388290f4a092c13d8098800f109c2b08447105e21d403b80071c0a0fd403e8a7114d2380a003c10f084e111c41487dd10721e9418b84ed049646440028007240a3f8c2f6812522ce1a2437a826523264a320bfc17f04210abe2d98512842316bc6d9420581ba01440418069084e158422388290f4a371c1278e90830f4e7409e417f884e111c41387af2322000482d8e268237027408d93ab01ba020c0348051084e15840bf8cbd240905fe8ad91908237046c04e80dd010601a40288187256e08ac0bf8179030a0814285827716790816102840b082213142b08427088e209c17482ae82ff4adc11584df040a05fc26f8984840b108404684270ac2111c41489cd1072178430085af1c89061e04180692606061c0bc818504b62cda0c8ce4b026a38d20c3c11b0076537c04e417f9cb603b479f411b810601a4a29820481ff05e40c28a4281bb01a474f808382160374717805121ea020a076c5610501037604180510167109ca7440839d5e042c0418e288157430c02080aa81070374777809d00d2014404180b324d2010474990c304920c7447c92ba816708cc02880dd0216059407f80b3065902ae21090c30292006c055912b13be2f8407682cd0422096c1a19293043503b60bf8337250a03b206ec09d00d2014475980dd021638a207ac5e31f9503b61c8821a81bb03b40c38191007a042c19d83f500b652349348e930322108401e8573044209dc06e81792aa6046c1358b3c81bb0644210842f09be44dc28d86ff209e037407a815b066e44f43c384af010e07ec32940f5a6da0cbc25780f5010d0cee0a481792aa6261c1a9432f9e3e3e9a0c3c10b030d03b608583bb0b1e03b40c8833b06b60cba110c05b0ae6421421a866504410d6e0a481792aa62064520433b8842163c1dd85730e264f940bc955316990cbe01d842115c1046e08d8ee8863b046c6b543098b1e42541338291907e218400593b481ff4994697409d80d20274752809d00d2014407f8f3521ea3d0a07fc10b013a014407f82911c5e15640b290d11abd0a4604e829105ab042c717429180a203fc04e83f5084e471c41392a3086a15647618281a68e484a0e9c0011f2903fe757809d80d20a04750828101fe01a404e80510522074c213921f105220e428684c705aa094411989571dad0b5690f882b0f3a20a42638427063a36042f38ed704120d6c95741d3a43e20a42638427147e074c41c82331dae14344ab82511c950a4602880ff050201a404e82d5243e20bc47088290ab208541dd82910412295c49f8b91170e034c8bd85fd16b60a340508837096612748ed42d5898e109c90f8829147e0abc0e9c0c903a50a4610a83bb05210abe1dd8e4513ca399a148c3551ae50a0607f810b05024fbc715428181fe014490f8829084e131c78d41e78dee3b4a041ceef2a7a08541dd808281ff01a474f810b013a01440f38e5d085e059414082911d2609441198267166e2e9c07f839121b10a4612482ae8503042c72e8f030b2e3c0c0d5c2030355079e085805103ce38a20f5c3bd03d60d2a0f3c42f098e319a0eac7b1016d05ae492884921d503d60fd858f0355027607a816b05aa02720b5c0f5013a0144034816b1bfa487c41381d5065e36ca0eacdfd243e209c41188290ab2109c3ee84c71dae004c867826107ea0dfa0b5c09d00a201a41ce8ea081eb027402880f5021641f40b58d3119ea36da0b5c559243e20a43de842702d60fa48d88fd71a4903d604e8051084e01a407a8dfd098e487c41480d503a7230c76b40f580a20274034824b084e0e74a478d8681db13d40ea40a383ce1ff204ec06900a23a7c08593850b1e0ef470384c71b6a10bc73340838b1e) (ReplayFast.packedGroup 6 0xfac00c8479210e3bda23cc019265e0fac9e7844488db006422543618d4216b2088c4b104e600760df84ed096200cc1f580190bf60ef42149143122604448b28829105e161c230868f10ea00741b083170e3246f413b80cf18f631fc13485e9270242ac40e8a790aee113c36586f886c300741b0920f003a244c2678079045e38ea1b0c01d07d6450c417887511c210a40888913096236c425b401d87d6450c4178875006610a48b284610222161c0df841f003210dc030801d0e324ba48de836104a64c6c28a90ab01aa16cc615888907ca42f429f89ec86c310a40888587037e0fac019916508c200748de92e90e32018421b808f083e00641e084cf04564c6c023851501aa22249d191ad08f10076030843707d6450c4178875105200cc214916508c206fc00c83bd099e08bc2f490ab103a16cc26283e52276121432d801c837f12c427181bf06c211b42739551008200641168e8c88db244c1b081bf08da554402080791c4511b648981bf096236b21b0c1bf09c60d8400c80cd096213ac9078e8c819b080412080cd1c9d0d86489822f1c4906fe00c81bf1d7206fc26084e3045600cc1f580190996108c1168e8d20922c04098846d0b0e0d82236c019265e006473e856708d9132e0df84b104e700646e841bf8982018421b808f00660fac03b8019077a10a48a19165105220bc2308875099613c421184f500822c042f490ab103a16cc2628a7107ca06d420b8a7b0be627e4139849f037d13d603c8e8689e3132c2588dca89970fac8a1882f10ea10a44138829098210dc27183bd0996108c2788b010bd242ac84b91090b664f2c73c44f187d610a48a1882f10ea209c21b83bd045a42ac84b85b327963a22265c3eb006610a48b28463228620ac3ce882f11c220a4088868f09620ef46428c8101aa30ac13082090b1626cc49a828b02060414027839b0f16132c43944c18982138c00c822f1d3513ae00c822f1bf1130627184c1045e3a52260c4e307d6450c413822f098247a474b43778032393c1bb8e4689d3006471844e78066006458e8dbc89c700642678eb900324cbc01984cf07d600641de844502224594414882f1056119423188e10f3a335466b84cb0412162c1038935251e4ea2267c3eb0852450c088882f11c221d425b44c187d6450c4178875085212f60308437090a29a41f244b784d212d69c490aa896312dc25a8231096200cc1f5801912361e9441493ed255239a43c991eb1cd912e62258e96896f12d4258823100660fac00c93ed0b4e399225ac093168912c61f5949e8277006409d8d27265e44fa257c16f111112b621584271a91089e20f8c8b0be210cc048841322de07143599034822f0bfc0ae81170f62447c00580090f8e089a255d1df1a65044ea2e8112894f108c046843b295a05bc4079323212203121abc43b00c212141ab894c8937108426f81492186543c28d448f80324d4c225448d877a2f4c972448b89a245b2243cf5700323d521a1c06111120d0c4f683e50b5603e223cc061086e22244f680fb2afe03e2221c15b088511b61de91d1105224e426690e92211046e01983eb023508de11b81a31fee46e2233c43700c210840468677090a104c6d583e50dae16fc2fc438f871e037222fc5fb05b50c0e186800682ef0d3c0bb4235846a419208ac23f0bce056c0308c6f18e64c640b78d69026602644d887ab0f461e941fd87bf0fc23de441481151fc61804a0f817323d6036c2c4858d06064ad222ec56123960004a17445b82ba4192034cd4d1a92158403444598bd24fea22acc6b1b451136a388d28873b010c20e843507e20e047b383dd07390d3e0a484df22de108421984850ada322c1a7890b21721b6a0bbc421011a10cc24284d9122241642098417100a0e54a5c8177059a51ba225c41f086e023c26c94ad082e17c42b684850d8647e4469443f82b6059482c8f3a882b1c9c209c56d2489103e21493d480a31adc02844098b32167c238841b0a1245248574401886e05bc272894d0c9215521f1c1c10c7e1b0491143db93ea449a1ecd3a307c90c3e1878f6687af03541f893bc878b1964003874705bd0f0e1f880dc866f1ebc19b439d93ea16949ec433782ca0e7419b40699a9601a469f439fa43e209c3d7826d24f6425a1cec63123390e3e1ee830e86fb1c84106430f8836167c1be41a9861e1b740d4438187e2540a0c1c41b07e2060a1bed0392a890836213855925c5060e21983dd0305007674e801d1d2d01d621a841d011a0fc47b391ef07ba08343508f9b06b601d2032c3f11d8e3d9c7b580651ffd0d6e1f891ef1ece10740468f6b05ca32821a9c829127220e4a2d4343886e0184244848513d90cee72b90491c790cde2639066865f0e3c097432d80323a9218ed5011ae50ba68c48db285bf07042ba82de859f2e9457980a114d50a960a1855d02ca140c1a542a1927220e427c8f7b1f5d09ee2c3885e815b109c0564205a1f245d20f4c4ab0d7a329a0e9c23316310726394830a8383197400c865a8323161c6674185848e267c04c417f8856109c6dc41278dd20b8a091c50b059d046e2c7889c81ff01247ca40dd87be008c0e040ad8856506204ec26b086217a411890fd03d21ec40e94083a5464cc203ec05b1cdd014e217855d098e26ec02988430bc6419a029c165098e26ec0a188431096)) (q (ReplayFast.packedGroup 6 0x4ec6c480191b1a10a46c382db209204c490f8caf12d60c3413485e9105220bc34593170f861f744708875002600449e09381045241cc395865e85b700746c3813b1b1200646c684291ae645d483587e10b6620bc42b8a70858b36046f08d688277007409d848f1b0d04ee00e80191b1a10a421b813b24ad07c607f801d03e2362c69a82c5008a08c416d82e90b02366a174c32b1b410b6e00e80ff03e24aac6c542c581fe07c469a8d7b0486097410a9199253907c600c83d703e10a06118822d1a5107c600c801d1a5a3634096c301050103fe09680ff293238ba07fc0ff1a4604b407f83f107de0854104954c83033a5c1628e4e825b03fc1c780430b0203fc1c78043083a0ba4030843726a6023c03b818105b60fac1f8839d07023d9c53891db23de48542d289f5091229ec28f84970922258c368802b20ee007c36f81c31f8a23540a992b11732275c9c681f10c820ebc096800687d710740218061086e4d4c04780770cb2001c3a382f307e20e047b38a7123de03744fa8fff0a3e2c043688b7318a90b6e17480ff05b60e3e17480ff01aa0d8c022858101fe0ba406a8c2b071e060416f874710d2001a1b1cbdf04ba08241b1438f80c210dc56189690cb237021c4d3a724250ba607f807700320ba417dc04305a90ba607f801907ad0b561f891db0906106c0308437011e0e3c1e94181a55603fe00e83eb030203fc9078ea481ff03fc00e8ea481ff007400c80ff1d4d06c69348149071103fe03b83eb03020074824813104aa108c030843726a6023421480ff290220bc43a90ab0b6629c40da83e50362141c241849f05d20bec81a85a10e2a0b5217dc429105e21d49c0872711c209a4799820905f64f041458f391e3a0e64388878285d3018421b8429105e21d485585b307ca11ec9c08269104e208c47088290fba24e42f4856727823a8c8bd8fe909fa0bec395937500261a2c32f822883d33ccc2b089228303007422581e91c02307472b82670302246a0f4c01d0896033c1f58077003209dc28588b508b617a4174846d1b6632346ff804b236e3ec491e93170f6e1ebc2d987270e5237f44708827036a381438783ef0412248c536828b0aae07a4479446d885243f404e9037105221bc72a84470a464e02174c01d0896006422d80cf0246142c13b843305d210a445a88b3046240dc52c84c50c16187420b445b8a163964701804b236e00bc812444b803a112c7008c1d26f10a062148281135d112e00e801908962d14701444b88960fbc00e82690852018421b89af1bfe08248a1882f05f6238443a8e0505160a1c8559381073208bc2d987271bea29c41f2871109324ee2225c019086e4f2c06a93a287d70074752801d1d06007400c80791d4d0e2679087971dc10b66143826106fd0b5698d851482ff499c53d412d92ea037a08dc2090711007608d83e90039046e08d812c803b4a7c00e94fb023700cc58e801d1dde0b5408d82d913fe042c01983eb02fe10842f58e43008247f47bb42d985b20b5208dc2d5003a042c16c811b06ef159c2b08e6085b30fac21982d885ab007416a417f98a21e340bf42d980661214872858f0412012426942d78d763dac02485b31f2a429c16c41bf8ac2159c6cc412d803a357a088d3c11d2d03362b98a9e803b033400c801d1ac1033606681bf02220fa4a6d92e4822306fc066801d0222034c7e682d709be052418c849b218608ac2ab801b242604b441480fb05fa1f7456042d7819a04440698fcd003a0b5c6b88d671a8208b422d42d7907634f4a708d65055f1f6c4fd4111886e4d4c0df80cd0846023403b811109be0c6420b86110be217cc361892c822310a400e83bd055e09a416b81111aa90b5ea7088e122e10abe0df935300ee006413482af1bc212e2157d353037e007403b8019089635b20dfc01d1ab606fc00e85672426209c8f48d5c85030f9c5348a70837f033400e81bf01fe034c7e68280837f03340df8429003a03fc0699551241a005c0a386bb07ce111441488270f861ebc69d88931aa106fe066801d01fe034c7e681bf05034bec6bb41bf819a034c7e6801d0852495c414946501f504ee030848505560f9207fd2010866018424283e50b660f9c214908c81f735c44908d3e819b007400c8d6101aa007400c842901fe107c066813b104e538c4118d2b0e3206fc69985610502349421b806111124e8c1f2815b08f603ec29889ed098a089e0a5936a837f03fc09d882f10ea10a420a93808277007406680ff00ee450c90e83e71a66089c03140ff81fe00740df8429095634c207fc01d037e10a46989257104e1ebc09d83e726761aec07f8d24827700740df813b1a6106fe214801d006e0abc0df856105ad0abea4f83e7006e10a41578f6a83eb159ca0b41bfaa163662088c22f0bd2122a066c3e9006e08c49f0401d837e07d4088801d01a651ea00ec11103ea00741f5801908da02b40698fcd088a20bc413882b11c21ebc3ce8479019a3c3c1bb44799106391a236c11103ea06fc03b801902ed07d60df83eb003211b423c81f5102a20ac997844488f312dc2368061086e00740df84b107d6006470d80d518564aa441487bd23ea42f423092e913d911b600e80191d3606fc00e811108f211b412a804124ce0fac00c8ebf168239f2236d35308d912de9a981bf08db01dc2364479803a) (q (ReplayFast.packedGroup 6 0x26e01880e90b5e351a00fc031003e026c698844d01d2164410183a50fb1026e955801f013618bc0188d33084e316c62f80e90ab2487c414882f104e20e4470882304663e0c05c85d507ce0b6205cc0e9243e20a43ee8839098e156421382330bce3e0c1718f5d1f0a17fc2c486e700260efc867887304c2099444f894d16fe110a04dc0311a6603a42fd8659060634da00fc0430b02049c0309491083a010c04780e90bf60fc41c091db05523d9c244839d01c600ac7b481c311aa007c0a9403181d2026c05c8031003a033ca4c8db2819f00c405c801d07de082407485fb01ca033c0918437006249349e586490825033e01880b9003a0fbc07485fb0cb2380c06783031bfd033e21b8031019e03a2091cdff084e30749b793a881cb02e4018801d1bfa082407485fb249a098460e828711c220bc66d40cfa49a4f2c13085b327f9026e12589a90f4e1e7410483ef1346026c0ca8070817300c407485fb04120fbc05c80cf07e24ab452886590382085410c82dd01ca401c3a381ad0672233454082a3154502e601880e907e217ec10483ef255629c48ed84890172485406a8a711856457c95640b98cb219c40038b7d0e8e08647b6874305de0bdc13f407589c2083a018d499006201d400e8e2680eb010c2c080b9006201d409180d300ee2e7c1ce8152824708541f782090062034c4b640758062037c05c80e90bf601dc03a40ef81d210ac41f40df883a034c92a4075a9a601d2018c01d01d2037c01880ef105e2384a7e8e9081df007407480df006202e411980ef07de4d4c95491eb088a0fe41fd83fd278a3a5c79e94fd01561f9c76f813505fe29da018c01d01de49a421080df07de018405c808d01d2191409180312439048e074801d22363bf2077c0b901be03bc00e80e904660fbc104862f027620a4417882b107223843c7879d29fa4d84103828700e233cc78e8cef04ca098c08185e71f06235c40185ff0b12048a09dc01d01d208cc1f78cdb23d6111478e81e91e7253f488287e715523b743e187dd284103be06f83ef003a082405c862f01d203bc414882f105620e4470878f0f3a01c408181051d4232fc65d85670466179c7c1891926c20a1c2ff85890736098c46b88030247221442d86a90b7103be05c80df024601dc1f7801d26a610d466d892303d21f048f585572796121492a8f390b8216ec7de91150e66422420884e1017603bc328412387de00740748123006300c4741412381d2007410483ef042a17ec1dd807726a610d466d892303d247ac51e85572796121479c8b910b763ef40f984e101df0ebc1f1403190561e7441487d304120914018839681bf010c2c080ef00c2524402180b9011a037c1f8839d1ece476c0a98a7b11aa070c01540df81de107403080b9011a2c041f8801f1ece476c53d8f68803f1074580825100c252440219353086a023407485fb25560fc41c08f6723de48548ed8a7107b6169428f84890922125c53d86d112c6007c83b86df06d22e644a6915f01be001a077c45f01d102e6074801d024603bc09d84290a1608cc10480b8827703bc0c18123824603a42fd8659024e04ec9348467000e07c41f79143061a20bc74b88e129f907c600e80e91e423cec10483ef04921bf209dc12701d217ec00e8659042a0eec1aa8e82824f03a42fd813a824703a42fd801d0cb2049c07780d30245060e00e94991cb103be07485fb0cb20fc410483ef01dd049e07485fb003a196409d81831d4210a407485fb290220a4417883910ea12f4093800683070074753413b886e018432c808d0086107495583f107a20f4c00382a923b629c428f847509220a6c4ee8fff01ba0bcc4a682bb16020ed414140df8ad6037a07fc0e906a6111a07dcf37243e3cea074c0e901fe357a074c13b01fe03ec074920f29120b6a074c0fb027603fc1f5947100ee03fc09d80fb01d200640c18d371afa2c246d1418380ee03fc09d80fb07d6033c00c818304d609dc1408a75122e29620c1c01901d202b469f8d491a4a15848b540e9819e006421984d904ee0e3c0c1900513560f9c07481f104d622cc53a90330cb644942b7890a83e310a44d78d2483070064195828100320e3c13b84d90866033c0c1826b116629d452c860b2065060e69f949b1a4903ee09d81f1241e07c400c813b01fe01dc0c1839f05d2006407d8d4d1afa4cb49ef8da281f7010caa88389089603ec90f8d78889708b45e3921f1ab90e2669f8d492a6a09a42ac820307110e7e09d801900ee03fc0c180ad003a350c6c68d87073e36220c1c18308950ba61748d9c889710cc00c801d1a8636346b9842b045a41ac9e98bc70b6601247ea914283e304ec07f81f11a460faa074cd4d01d234da1c7c01d071d0fae00e8019071f350c696809d1b1907c603b80ff027607c400c838f00320fac2ac8da31a9234cc6788d7887d700641f58d4d1a6e52ac6be43eb80320c0441487dd05020faa0f8c019030607c21f5cbc722ea34fa1c7cd471a6235dc94892cf1b390cae6a68d371afa4cb46254301888e484c17dc42b1a9907c600e8d431a5a36346788d72827703fc6af81f100ee006417d813a85d335dc94882c5834608b4044413b803207c407f801d1b1a04ec13482db00820954934926705890b6e00e80191b1a09a46b99175045a3eb43f2887e8277007407f807703e2) (ReplayFast.packedGroup 6 0xc400c89c71c25033e2158c9b015e00c400e83f300b6266405680e5019e0394018801d086a24042dd80af015a016c1f98051133201dc01f80d120be27c4079939d01de13b4863848316f6128c16f8701075a4b52077c01d138e431ca3985ae81cb00c400e8435120216ec05780ad00b60fcc028899900ee00fc07280e9811a10747b391ef0b4a0d9c17c81cc81cb00c421a80af003a00fc06880e509da159c5bd91d32a1903960188435003a00fc4e390c716f651cc0ac89c51445033e046841d16023d9c19091ee815b00c400e8435120216ec1f98019007e202c5a1841d01a102ae034858723ed020e86380831c3102869518826811706f423e4031803a271c018401f8496007a031c0fd18fa1c145e54031803a00fc03b803105aa00c400e900d005a018c9a6808b1eae39947888165040609ba045c031003a40340168063011603b404d8e408117026c786403180c600b40188f5b1eaa033c016806300623d6c7aa8e63069619643d78007104e3302031c077003a00fc031808b005a00c420782312591026e10182c4811701dc00e803f0136018e16a801d18b21184806808b005a034403180ad003a159c01f8447105220bc49c88e126fe02846578f171de2080c912925f1d2d0286098814328f23a6a031c567003a3164230802d015a111c414893926fe0fcc20d89e3007e022c068806301564034050861711aa04c4657882f11c220a43ee80e5244a0442072d1751da1028613b89db17e20284098814328f209ac0c040a18a022c6c37180a125e902ae00e83f30836278c62c805b0952124492c870c813700b4018801d0136387c7af90d3243a439c735409b805a00c400e809b21a619641818e18813709dc01680310ace196400387470aea2fc41358e2e80c70fcc8f78f6700b624041ef92dd00c501a602d83f31f01007e93787a51052159c22383fb07fa007a018c031005a17ec03480d1078901a60168031015a17ec00e83f31ece161c32c80070ad64812031c4970e1900c600e90d3005a00c41fd83fd288e4d341258567003d00c600e83f321a600b4018824b003a0fcc01690d3006204b4016801d07e6434c01892c91d7100c653885b300623854a399013242500c653885b30ace111c41788752156111c413882310521f7470d85e7262e026c1bf402da18e007200fc01d007e49bc0a09014803b0074018801f01d201a46a1842b005a326c696402d803a00c400f80691a8603a40168a451b1100b600e801f006200b40348d4318e203a494f83e7069e018a034c01d003e00c40348d2d01d203546158261015636242138561243a464454488288157007c00e803100d203544448d2d01d200b4276811480d3007400f803101d203946c4921d105220e418e801d003e00c40728d8900d200b463a80e924d2360417187970dd635a40558d8e81cb00b42108061011e1914034c01d0062007c07485fb1b1a10a40348d8901ca350c09380ef0601039600e801f006201a46c48d8d01d217ec067c30d027501a600e801f006236340348d4304d600b4074905905ae056c1f393f280d3007400f80311b1a01a401680e90bf6119a016c01d0062007c6c38567003e0074018802d1b0d02e6394813a80d304b4696402d803e00c4074801d005a16bc6a1402d803e00740188c6f18e601a46c4921f1052209c0168823019e11ec8ed83e70171033e3ee80e9084e131c106815b129a3b5c04dc2610d0501a621b801f003a00c463880e9005a3634900848507ce4f2c5cb8449080220a44188d6912721f4409b937f0d5a11846c7911502b641e4377402d8852033a00fc069005a109c1fe801f006203a404d824d28e235e204dcc6b00d303941f8802d084e1094034801f01d2092c04980310bf6035404d84ad1b3201845388c2b2a621904003409b805a10ac00f803125563b1c6a38017028200b41fe83fb003e03a412594c0805b01a400f80e9012617ec1f8843507ba026c20c858108e2173c63589bd002e00b4287899907c2464424485bb13e6155c84d85a9098652ec508866d01aa04340a782f107c61d5c003409b813603962ab8069086a0fc41ee803100ee07d40df87331d8e12147b581d1002e19842dd840528d5026e072801f01364b2c07440e581d2007c22388290f4a1f74049924d04c20492034c03101fe01a421482fa80d3048c1f880ff01ca007c01880e90bf6060c2e78c6b137a161c9198068830703a41258031037e0b5c9648d4682470394074801f049600c4964856108aa367207fc01f01260f5a077c55f0275039601880ff01ca10a421392ab1b45039607f801f01d2092c018844701ca20a441783ff1072238443a86011ac203bc130801f0126493207fc01f01d2092c01883011052209c3d287af012e00046b08f951a7503be074824b050e17246d440e581d2007c1a88446819f111c41788e110ea03fa00fc03101d2007c06784ad01ca34940918d3101de173a09dc659000d049e417882710ea028a091c0cf0062007c0728d331a4a28fc07440e58086160407240a38f5e028a07fc0e9046609a425a920481cb00c425680e901ca0fc47b380ef8b0e038a072c031095a03a46a48d470ab203fc6a080df04f24812071c26705223e0a067cc6b003e00c40678d2501d2535469840cf819e0fc435d8f670092161c07740cf80ca00c46308c6306b5))))) (q (q (q (ReplayFast.packedGroup 6 0x44d490e90c71e6500b621580cf01fa00b4086808322d602ca041c0cf01fa00b407d8fe7010504463d7842b00d200644748f56821b01a400c85670ac23d5a041c02d01fa033c2158069003200746f88f1101063c5c01d856724ae48940b28831299a3bda07dc0690032007c79b856700d2006400f801d1e6e380c79d80fb0dee00ec0b288311dc21f4491292271e4103f606780fd1fce02ca07ec0cf005a04340348019003e3bfc07e8f3a821b04347f380cf0165043627680cf085602bc0348019003e0074033941d1dfe00ec644843f1e420e84120850b24e1033e215801f003a048c08690c722b6542c06780ed1e19043608892fb024610ac034801d021a00ec13580ed00b6431c1fa8f0d0ace1bdc92b8ed1105e20c491288e10fa23a5c1d081430516250c0cf41118246007c00e8111218e03b479985670229048e04e812325f603b42158069003a043401d8c89005a3a5c1d093c1045e220482887e6821b0074863810c824701a400e812304d603fc01d8c89005a03b474b82af24d503fe00e90c701fd048e057806900ee006400f8de702ee03b477e41158856111c1168bc6822310ac034801f003a379c77d803b0dee495c765882f244a2384a6540cfa956411412187ab0f4623843d780ce821b03b46f6410192423a5a07fc01f01da37fa059c06900323a32050c2ed066101a603480b30216028471740fd8ac252aa050c0b3014203be01b8da6814302cc08580691c5e03f408080ef24d210ac034801d01660fd49e38eb701fe471c21a80a081df01a474c83a1085601a400e80ef278d040621580690166471c41387af005a437470c40ff80d200749e380ed1d8503f6059810b00d238bc0598069003a10ac07e93c7102a15841f4946281fb02cc03494871d1503be1179570816701a400f8ea480d301a483e801f00d202cc0749353003a015403b80ef007a10dc86383f507be122407f81870cf603f400f89051ce503fe055801d218e007c03480b301d218bc32c8007061a0b4a077c01d003e431c07780fd8f4a20a4a2840ef80d2007c8228e8281d3007c71340cf84d6403c67440b380d24fa4034802d003e08fc22e8ea28157007c753402588420092041c1e71e21009626f802480d300b403480b302164fbc7164069805a007c00e80ab0076033c1b983f5010603bc03480e90ac248744148a451ca6392c26382510bce08cc9028ed724fe25444a589571cb61ddc2e8895a80d3033c00e837301de00ec93480e90ac201a2077c01f1caa03bca6a8f3281df007c72a92691d2e092419340cf803a0dcc00f80cf010615845228e45240903a690e88310fa220bc4708561003a0fd402d801f074225640fd8087020206740b28e26819f007c77e832503563952055c01d00ee00b400f8c8d1bfe109c2b0921d104e208c02d83f5019e00f407480ab23b611ec2449375030e19ec6ec40e9803e158410840cf803a007c1fa921d104e208c41788e110521f4c41c8561084e379ca298cbd040653fc1ae828726c2218c0db8607051a0ffc1308e030d1a0dd403e847b25d614bc6d9837f234102b63e981b88157007c0168dff0cb20c0c7014083803e109c2158e5480d3007c11040318072370a012c1490a35007e0128069064600c400c802d003e3af2034c0310032007400f89c71d6d0096016801f003a01dc018801900d213b40748055087a0fcc4cc80511202434c23d8e1901fa109c90e815b105e25349c688e104c2190404180070e8e0eac4e98575051608acaa081fb0049020e6f7820317be0a1a034c01f003a00c400c80ab00d2007c041801d00ee00c400c80e51b7502ae00f8031003200740568069938e434c709401f819e007c00e80cf049602ac2138561243a4644414882f000a1e9441c87dd11c2093c482920522ce433c17185870d120dec94680691012463444c81fb26c226d2055c031003a02ac01690d301de033c1258077138e10d448085bb00b60fcc0288999007e12240c3951303da19ec59280990f5623647c182e30b0e1b8c4ae88cf080a101c3708fec81df033c00f80ee81fb0df490f40ef803a271c74380cf049600c4016801d138e10d448085b3208a1eac46c88e10f1e080c2c880ef051a17643038557286e0e6435c86e325a903be12683fd22d5033e00e80ab21a6016c1f98031133211ec0288077007e033c0778567005a03f44148827127220e44118489030e09c433d815b041a377c7c18f7b26fd03f600e80ab21a600b490e8dcc81df033c00e803100ee02ac4e390d300b60fcc4cc847b00a2431c24494731c22109c90e9205104e161c411806926ea46346ee867b2739033e07788291072540441388231052007405590d3019e00b42b383f3006210d448080191bda109c1bf864117be0a8400340ef803a02ac86980cf005a159c0188435120216cc90e92571bda0fec1fe8245040616440b594ff26e6219443587d5109a1fbc0db85d9040e07e2067c01d0156271c8698deb0b22431ca3980cf1c2102ae00e805b07e600c40418077015a039482f89c701d2092c00f85e7218e02ac73040e9803a01dc056803101ca020c6d640cf884e4812041c0af003a02b4018807701ca03444f881fb0106271c067801904ce08c4a15923081cb10d448085bb00b60fcc0288999007e03a2041c031086a00741f980cf0856006404180cf003a) (ReplayFast.packedGroup 6 0x4df48f282e50bea26fc34d80750cf9014e0c1805300b600640b5802f25761ec43d28271012d016e029805b030600e401f83f7196e11841e8840317ee01f202dc039138e05fa029c05b01c6058c01c83f123de1184029818325761ec449c817f0aba4dfc080405380ce006401c80af29a609340bf818302860b0c0f9819d024e014a071c16b003200e484280e3083a03945e740e380fa11ec02d801903a208ec0f89235001a038a054c1370201016e01c84710832271c057816300860a440bc87cd01a602a402d9269039e09341898a3705fe0402148c9c729a1059e2308c4c819b033c4c880cc81530854a7b8a308073006401c40a784120d2201cc19f03e6499401c405b815e034c21080af014e430c054814d0f9a05e493a8d01147100e602d819f03e6163c03b820300720b4a071c42f03e2179c0b2884e80b7038c0b5805b0372431c0b381b080b707cc01e8093015e034402d83f5010a07ec1bc94ae81c705ac07190c703e60a3c0c140e3807a431c07181b9007606dc0d885e724d208cc217824d05320a42071d0c703e6060c2c7842f01c50b560468421229908fe2f3823f0dd223d2169c245034651343ef90cc858b024426f841683a70e840e942bba4ca033a0e9c25f03a6297200fc22f003d0a66217816524ce08ac1339571220e0e84101824d24d202ca0ebc42109be105c2fa829903ae258211cc59104723c9a157c849217d0aae0d18076855304cc07e40a39082028a153c1371fe50a8e8ba80ac85430924a4b407ba75e01ea14dc4370685028e21880a2835f4d4c153411b80ce046a0b9c045035d04e609c817281cb5234072429988ee11ba149c27714690a4600f810c826b09244c593711f51045e51a898f14d5007e09a81168003080c122801f0002461200fc20304d6091400f401d803a0cd2140c01d053109fe00e933684f300749af4273803a25da138c01d18d109be00e8bd684cb0074a1a4263803a25fa127c01d1e9d093600e8e9284870074706423b803a382a114c01d1a5d089e00e8dda844300747074219803a343a108c01d1a19083e00e8d0a841b00746ca4207803a3c1a0fcc01d1e9107d600e8f5083e7007475741f1803a381a0f6c01d1e8507a600e8f4683cf00747a041d1803a38220e6c01d1e9906fe00e8d92837b00746c241b9803a3cb20dbc01d1e5106c600e8f2a83570074798419f803a3a7a0cec01d198d060e00e8eac83030074758417f803a3aaa0b5c01d1ab1058e00e8dc882c30074759412d803a3322093c01d1985049600e8f2e824700747a54115803a3d12088c01d1ea5043600e8eda8203007473a40ff803a3ba207ec01d1d9903ee00e8ee681df007477240ed803a3baa074c01d1ad5033e00e8d90819b00746cb40b3803a3be2056c01d1e0902ae00e8f0a813700746ba4083803a3c0a03bc01d1d0901a600e8de880a30074784403b803a37ea016c01d1921008e00e8e28803f4614143800b015a1f9a00ec03b00d217ec00e801f00a20fa40118a1b218e287c2434023807601a400c802d003e007402883e9006e01540478437218e0fd48ed8023091201dc01e802b0106408c224408380d2107c00c85571ec21c3c11892c50d5501de1f4803700d2006481f8f17084e158497695232986459498885871dee08ac2308131281d014601d8076803f00ec0348019003a007c016956901663fc46e8402d807600b42748068803f00ec01680690032007c00e8e5906e6380a01dc03b025a00ec21493bf015500ee04d801d06e6020c04d8051019a01a400c8277003a431c01683e925ca0ddc417887504aa06b41fa805b007610a42fd826921564e042468beb17da16cc36585750eea1ddc3b8877d27ea1d1c9848be517de1274379808725022f8a066c01d218e0144041802d25f64b94720923b1c85026e00e809b00a2020c21483e9218e0fd4a3a8a7105561102028c051010610a400e80cf25c9014604180cd00a201a400e803b191200b497d92e529c638ea066c01d005a03441f490c707ea36e455085610199026e0168dac810702ac04d801d0852020c067c3f5105e08ec53840ab805a03a204dc01d01360dcc04d8069083e10a400f801d218e0fd46ff91db14e2158423d85b3215621c443b88510fde4dd40558dd90e32137c113409b805a01a42fd801f003a36cc01d8c891c9620ec04d8e3502920cea055c01f278237d2016c02d01de033c03bc069003202aa016c0ed005a007407d90c707ea0144067810d00d200b412a842b00320fa48e3882710621f4475f811102ca55dc95192270b0e3fe474d4051803a016c1fa805100d20954046803d00ee006495b926701ba102c20681570b42166c19485c327ea120c0bf867d1ed21c0c04392f5092e44ec0e040fb80d200b40769049019e006400f801d218e3cec0d880fa819b03340e040ed819e09cc03440cf819e10ac97288270f5e0584417885510ea20a43ee83e90bd209b424686d30c6618dc31a91b702ba05940b186cb0b6e16d4005800104524b9c8b282930b261714227880d0cc6228426b88030e5a159c27783a90ec1033e04e801d005a00f4034801f01fe033c07691350dee209c19b90c71dbe489408040ed803e007486380ed1e65033e034802d04aa033c00e803d003e4adc93390c701da3b7c6f08e96819f02bc0348019003e142a041c01f003a)) (q (ReplayFast.packedGroup 6 0x4b743a382c7236630bc2ba87431f120a0a041c9c7007e481c46783f70b0e42a405c81f12082020a05ccbdf0b0e02e4103834500d102e60b18587208102be1328162810b01541c880bb12d20212045c405080620d4293405780ae0b3415e800100aa042410991b280af00044098055011e4014057865907ee04248d98057097612fc04587470ae2001a02bc0f301ee0b4416482bd007e0f547b48056815f000440982c9057a0fdc07540a982c60296099810081470eac11040358302060c8f4817e806300dc0184003a25a000c01a80fd20e602b204ec9091561019621192250351008e0308437078500060008022809702a40bf403984a2077a00fc24b0445003610181708003012c12d800d003e00e400080af022a033c5908083057606dc15080df0499012e00680a30002431c0f3400d80ca007c0068039013a090c02585e304d6105491e4065803e0294032800d014600e404e8e1b08620c22052c00d0146027463581d080cb027401d800d801a02e40fa80a509b215b400f824d029a49a449e80b31642032a006c00d0172029401c80650197431c0de400d801a07d205cc1f5014a007c01c80af01720934934937d08c203d46738176814b028c01c80a5024502e61358135003d029613580a50146007c0df89c7036202e409a8e968173028c05281bf138e06c400f9269214602b2052c0a3003e029474b82a1014600e409140a5814600e409192690146007c59080ac814702740b18521003e00e42fd80a30302178c05c824e814700e40c080cb0146007c0b589c7033e07ac05283a1098a05844c2824c8147096c06580a32912067a051c0d304b600e4000818102fe036402092690146007c01c822b0492499c74d8e7109a207aa069c25b003e00e4000818102fe034c13581350499036600f8039030201dc590816a81a74adc11580d28147007c64e80a30fc9034e01c842f02ca0604135927081a310442f885f30c124f9a052c34b04d6029200fc01f04b5012e04e804b0451007e00f81f3000205fc0698039035a034426f8181015e0c4412681c705563c8c0b040d1815e0c44068824c81a70534126814901a3040401c815d046a060200fc07703e6007c04e800103e2272c01d8039015e034413b80d9049a034c04e8039048609b400081f1015e07440b2834b146a1edc0bc887509be052c22c81c704410366057803904ee007c04e80d1048609b406c809d03a20c5c05783a102ca045a06cc01f013a00040f889cb0076034e04e803904862fa411440d1803e02bc068401f803e032e000817e803f41240988255008249a4933824d003e040401c81810862057485287b10f861f7417f826d0bd2044a00fc0af0072010412a926904ee093493390490262007c07f8269074208bc1678f8f165e0594074401fa4d200e41268181086217a400f40b7836a069c2cd85bf23b2076a052c7b510a21edc43a84310e52158c0b2944b139101261c283930f09000604e8163014a17ec0fa8001049a0a940248182814b000412680a510c21ebc0658172814b07d463682a5009207e2006c22f292d000600080af001a07cc0a3957301a64832006c001009207d41358431007202bc05487cd02f233a43da88510202060c3fc855d2316036c06c819924520b8400687bb020e019c0698292801b3f8423f4001801a00040fa400d801a02dc03b80a5020102de05780d3051e02d68638182801b07d42f1826b0862075400680110f8901260f990c70091026e9e0824c809302d40fa826d086202bc01c827704b6034c7e688b5013645d419987dd098a012205ac1f504da02bc01c827700ce099c12d40498bd209b421887b110de02d405b804902b610cc24283e50c7606ca0eac15d22120752133c0d31f9a53dc10a8a4884b702740b14229a18e08a2127c04b04d648f204ec09d03e906ce21981b2844702647b98cfe841b44b404c8281049640340f941f5807206020cdc1c5207103ee26f913a81d303a486380fa82e700e4127895504d6083488093c6826f0a8c09140e5a406004499e40e384ae54b2058c34d26460542053c43b18ed022680580fc800b082405380050111029e1348209050e02243f4800b111501f61349161000630c202dc231005e10b426390372042004c7bf405394520d9455c4039803207cc01c805b049649bc3d588e1014e1e8c3d787e100a6099c2f382230016153c058403980b6092c03e813700a600e407180e5120a012c3d587a30fc21ebc15a407d826e016c04980af01a20064029803902e6083403e8ec7090a00bc0f6802113d244b40a081f503821ea42b483ab0f9e2a5c0cd83b702b650920b9c05300b605cc125926f0f56238405380cd890a27a2053c05b09da04dc05380cc82e704dc02d8053007203944d4824b0f561e8c47087e10f5e139401c82670bce22948d1891d05fa056c0978931003616040f4407d80fa014a02dc01900b6014c01c813702e6058c12d83f11ed647bc6518f6684b700e405780d3173e13b406f815282e702bc09b80d30032016c276805300720244138841d29a62a3c172824d04b605cc1ce8295052e0adc16083b1066109c600c805b00a608ec24289e91836088209bd0c700a503be124828c81cb31ac06740e398d603ba03ecc6b0071016ea03817f0032014c21c8039083215b426c84712142242c0b1808d05aa) (q (ReplayFast.packedGroup 6 0xf9c20f80190002023c02a801d086e0d9c06e9131058900de03b83a1051200740008019006604fc239846b07ce26ac0cf91630f463de43d587e1006e107c9ad8211011640e402b80fe806708bc00e8033006a00742308051005a00049ad9133006a007423080510032090c20f80010ebe07449bb822700af10dc1624051827e1b3a027c10b006500d6000801d1fe200ce238819e8027003403b8013045e00f40008055003a0c5c01989e102b200d40cf810b003205fc005840301822b0c7df8969287e021201ac317201a2232019c0011fe20132009c22f000203240b18317000203240ac89e1001a01dc00e83a100ae1eac4708033006a2ba433f801300020c5c1d089e115d20edc3a3803d26b64034003813b0ee60a3410e81fb070604f201ac001019200d4806831704bd00d600080c9001a004a019c0010192278402b87ab11c20e8418b8159001a01dc027803d003a1184000805515d219fc019803503b20f9c1e686cf033d013e00080c9001a01dc18b80130192403412f4035887601540198087297e01444a34033887607ec177828500660ec2009c19f0216006403e400d82d6501c00083730026003418b81ad04b2000412089c7033e042c00e847308d6118409681632072334c2c38156801b00340bf403384c20142006c16b000200cc064800d02c500ce0b58033000200d4026d0d3033d00d600083c10216108c0054033848227840d6831702b2096450a4013827e058a005c001033e00240058013012200cc0c1843b09ca05bc1ab841680670dcc0b591e90fca20447ee80771602026a009c00b0012067c31784ed015e058c8b187a91f461e8c009801d218e11849a08182802713b406a84af0069002e005819e8013067c004800b8002060400c810a80130404276862f0096067c004816b0002004c085846129ea002c05a816a80173fa442587ad22c6058a004c4ed0096002c0cf8033099a18bc000808f086e01841f683c7108e4304408881b03063de43d687a1279644bc2d58163009a062c90480d7001200ac7cf804100ed0136000804f00de01da005c19f006618bc276804b08ca118c000819d07da002c027807700de058c897904b0f461e9c2c58f790f3a01c4036820b03fe00240268fea80df0fb40308437025a00cc03384ed0082042c12a80b713661e6c3cc87bd006a0f249e590b70b0e0272027c3ed21f5002e0cf800b009e01da005c19f000213b423184650096002c126815319fa058c824810a809f000421b862f09da3f74408803519f24f2a005c103020a002c0b1827d030648041f382310009002e2f48061086e04b40ce803300ce13b4317804104a2042c13480b707da08240058035216e4f2c0d281ef0b6609ec0ed400b84120fb401987e50f3220441e4806f0516162c0058009009e06240f09454813300ac22b830480a305d4063403b862e08c4086826f0231007e19682690249007600080130032042c00e819e8027060400f803b0462004c00e80010bd202640d583bd021646e487e87a30fce01440e6933d01da4ba404d4051800201540478051007a00ec118801f013200740d591b90f561f847c881a100564434009810b083e08649ad843b09b2105c051824d04c603840cd40a3800200740d5810b083e518204cc2b30075014600f803b046200740448125114e0142044c5e904d20acc05582370355007e01d8013003a000400f80890216049414483a122aa0932044c01301f6007a041c23123721eac3f0808922ea0aa200fc03b0462004c00e80010ae6020c08581b9024a04344828269026620ec3d59231003e028c12688d90fc207ec371803d20aa533c28c858703420772041c0130ae600ec00e841f23f244ec1a381cf0262020c04c80a38166402c09240998112087c0284089a2c61eac3f087a3006e17a404480e50545020e00984db082200ec118800126b6020c129951b24421adc16882cb0d66083c0bd8b308107020c0a7403b8026020c00e8001276600ec01682430216107c04c8069014644ec8fc81cf0822137c26d81d1044e48849bb951b0499028e04180130002007401d810b083e088405181c1004e422c8bc90a08147020c12182210002028c134801d0076042c00981c100024ba41db841f003a023c0138be7087615b485081c502de1c744974099810608b40d1801d013102ee11080b9885a072204cc03b040a090a009c0130106058a009c1810bd205fc11890c70fc61eac3d187e11f22004c94d818280fb01f40c0408b800204e4618885902b609843bc812280fb05fc045807d02fe00f4000822f00aa023c04c802b03423e443f087ab24de058a04cc0d722c2040203ec06900fa03f2045c31702fe000402a8099017210ec0b7946709ca324c1c588a3035225a44ce8555011612640ac90f728bd02e6134831703a24d441d08184813309a41d081430132061401d4099a3d21e8c3f1816281070dcc000401d80020154047803f138e020c05c801d019246d48f2841d1f8a405c92a81c3005604740a94059a73a4a549e881d880af099404c401d8172020c8028057138e00fc02c83f3080a101c1ea85a500024d4c1f9930d087a204c01f8055030e120c15c938d0cf60e1c1ca838d094227d437081c1035e097c0aa829d003902e60419005138e000401f80550cb2233c1fb83d108064aac1f0813b1ffe) (ReplayFast.packedGroup 6 0x28c10b802d016a4b5201cc0030412501c09689d124d2093405383a101de09cc08087e702be2c9a018d407025a107402180cd013601d4018804b020233b47dc89f502fe124c7f68063222a069ca7c824d00de025c01c85bd27a1025600287470112067c04a813a800b019c0b08005000601dc10093610fce1f4c11c400582c2019c044819f000a000c09694070bce08249b087e710721f0c7c2817f13a249a40538031049a040442c8182800b05840338089033e000c0c08209000a4d841f387e7137a47bc04a893902fe118427c8182817b070408d4067846607ca023c067008d02ee03380d4816f019c10a407ba39e01ea053c081014d004620d80108157101c06840418156056201cc041007102d6035851e813b01b44854031813a47940218419013600642b68481006102ce02d81cc816302240cf4063847a018a01bc06d006d02b600c8278801b4444387932880030034000401d803a0002018c031000101363af8000805301340148000806f00dc00040ab81620002053c04d03ad0296000804d0535028e0d7800080f7013403d409f93da000204ec04d12dd026e2fb800081330cf40004097809a03e204ad2ab000102460788000811f29c4000408d92560002045d08f000102260858000810f1354000408598560002041c0c30001017e02f8000810310f4000407d809a105a03cc0bf000100ae026802a80e70314000407181820002037c175000101b621d800080d710dc000406180c20002031c4cd00c5008e011800080cb0b44165817a80c71bc42f382ff0f9221ac4258605195a13fa02ec23f03e500b6016800080b327f450381931409015e238841920dd015637686e91d310146000805d02d20302027c0a7000101360478000807f024c0338362802b13241df802f00d600540ca845123f500f65df831f174d009ea958026806f006463b400f8002431c242843b00160354007403589da02ba019c00b02c500c621d808f09b211c456280730d364732012c74703822d6a011c2cd00ba3372008c47108120f3a005c00b0032004c0c0883b0201002e011800b00260c5c01183190062009430d870f00210096000937b005a0092018c001228a137c0a4843b094e05bca33809f02560e2c032402d894a340a011c0430002108c0468019070210dc9a983f111e20c3c0114013800202340098043049a489400c80228027004c0054029887652b2009c0130be6093412b9269260e504a00dc07700f20602009c00108460234005824d04ae46fca3d9269029a1c6400d8029081610349848013010100a6005824d04ae46fc00b801b0002108c38c814d24d2490401482c526f650e489585f1060e0d842f8824d0e32189401883710d4a00b415840318efa0ee4016c2bf0d8500a61268719005247cc016836f06da1a9417382b0805b4a2418a838d018d00a612687190101007689e874507260312009c417017a04a2008c02702c1002e211800b02fd003e03083d8801b337402e817b24b900261f6800480070034126816b0002000c071810b0099000e007816b0002015400e800d049a000c004843b02de1394a3380110026067c085802904ea25a40fb802d28d200c4a1c910f1f6a12542e3403189ca12942b890f7065d00b6272816f087619d4229910f20d21552014c4e502de10ec02a92f728d1004e21d8055236651a497b8968802312a424b910e80130044004816b000200a40858013033d00a600880030012003c0b5801d08c200341268029033e00c411880970f561ea43f08fa3026e4d040bf84df0296071c044818080530044004816b0027271c0bf80af0502003c0b5801d08c208c404a833f0f561f8409b401180060024007816b001a0934121802d276601a40e8842d0022067c00980630e4e0c2a009c00900d205ac00e81d10022067c00789c702fe02bc121846104760914009813a8023003c121842d001201a40008003001a09341de810b0022437c0bf401189be052c0e380ba80070024001817f0022058c014800f030100a60b589c70106067a008c00302fe05ac00089c7033e042c20f801d011e10ec2b6875f09b252b42f8890b1969000e0b580030022431c0e840118006089c153800f048605ac00e84611fd238844218011212d000e153800902d60074230803304fe000c01484fa8007210c4258f790f5a000a014c00f0aba048c80580ac8013058c004803302d60004085819f001e271c0bf802903e500ce863816a8053264409d400982c605ac01e8001001e0074230808f00aa0034126900d04a6067c019817f028204b4004800b0132100c2028029034a333c2c3803502da52d201ad35b00aa016413a8169018d00260b5900d006600240bf403382c600049a9816b001a093401980a5003a11cc235900d033e00049ad8461032227ba019c01d08d6094c806800126b6137c0a59439038e15b40e08027296249f410c909880270abc301400f82d6000400c810b033e003c8698162801f05ac00080190216067c1fb803f012600744e3826508c2023c02a800d049a05fc0f9820d1322092c3d587a30f52058419f88e11ef21f3c7d18183220a05440809129099a13fc37188ed002627dc3ca819705fa035c007839906da0c6c1b5817d00ed004e000815b031a5392006c16b001a000400e8013009e01dc01a803d00024d6c0198037005a)))) (q (q (ReplayFast.packedGroup 5 0x4a014c0010032470c08a4023804a007c3a38023003200a40e88243001a156c216872904a64e04126887110ba1d72014c025003e060c115800302622ea43d48fa300461d1c0a2824d04a602f2011c02504be0d941ac89b70e8e0154009c1c106b204c40118012804b002c0024023800a008c00f8a28804700049b2401f80020102009ca9700a61d6455640018006000400280bb00ce02240cf84710832004c3a381c1003e29845fa81cb1b81007e00080670026000c10480b704ba0092009c0130006000400280ba8027000c00f819f08e210640098001004605840148573000e501c01f89d117ea16740188a1100ae25e435b86b3041e0194292403180021c4c3b981d3049900a6026856d214206ec389814f004f033402740238026058a00fc0010111007612589a28037019c500401380020012004ca5f1402065452e4001800200242b981c0801304b400440118412284a004c01309be002c0b185fb000600bc0048011049a006c00e801f00750076008800b02c609341238009000600040e08167068d006e0008471068e0702008c0030026136c26e8001280e02ac00c951d0035002600580030026137c26d84dd0002501c05580090032004400e951d0176011c052401d80164c9c00940118026136ca0383f10021004e20f8001280e02ac035807c80130004a03841f009a13642b6809d01550006000816100120c5c009801902c608c40c0800304d2006c000801900121c6420f8253004e00f45d380290732338c5ec400d8442074412180b900d1000601180010032002418b80130e32107c00180bb28820034018860f00ae013420584dd003900c60018009062e004c05d80230002006438c841f288215cc00682530c1e013405b93070e8a012410d402380120c5c0098719083e188c20880030176079402b93b3033e002438c841f0c461784a58802319ce0792011c23704c20212000c009075a006418b80130e32107c00180bb0ae650e40068359297a071c20580230002017c04f400d80120c5c0098573287202a438c8b93083e4d54314862520de015c2f985f10b0e11840cf86c3199e4eca004c0432076012c001800b003200c420f8573001a1184238846b08e6067ca0381e52072161c314822b079600241214043809600c412683a10016000c05d8043003251042b9900301421e22025c24d0742002c00180bb076e2a5a021c00b0032107c02780a9029e440c01cc3b7143900c63878161000609341d1800b006202ec54b40318e1e0eda016c09924a100160f98095000a019c044819f000600b488d8076805b179ca038031030600e40bf88fd049a01841f891ef011e) (q (ReplayFast.packedGroup 4 0x4a34501834d003500c60068003225e1ea47d187a307420934002803901120e6c1d3810303e6060c1258031067e131c95c868b002a1aa453188c7157e0d7c7928a87053e08943484015833a049c001912f0f4e1e743d588e10f460e6c1d38885110e235c8f180e703fa078c00a8468802300340028027000e00e400880350eee1dac3b8803680730004057403780020034002800307360e9c45582ad145e28b444281f302c605fc0c1880113520d045bf40118022000a013c00100060e642b8802715b2054403f8011803e004201ac39900b2063c03f40318dce508a017c019000900b604980ac8053009405d400d804a000c05d800c803f024417a84f2801b0004009800d0032002c3a38003075600d416f800100da013c0a88a1d005a0042009c00102fd0036000801303da00140f8824b001a1d1c0e08a60802707cc002899102c50036012816300260034001802f00b90036000801300061d1c00c801f138a2b641298037001a008e0c1805b0301004e000801300061d1c011800b005209344e283a3007100a60008019022a094c27a40238002004c04481b7173e07c4132801f80261d1c0e08a2880270004001822b0262009400f802303e2079c5d487ab10ea00a412f80010046000c01281f1003e079c115813117521eac43a80290e8e) (ReplayFast.packedGroup 3 0x18f403c88e30dc21274254802b038601ea00dd3b70005005e1d0824d0006004400a8009003e0e6403980710042005c033801b11c60d94519818d14bd006e00083a1049a02c40028151000612a425983d1080a04bc1a693b6802b00040068005002205440288027280e1ac4360813b0106022c043808c8013003400883a1049a00140138007073200541b2877100ce002200ac001001a00440028027000e0224001801b020607cc0b1817f0306092c0188195067e1dac55792970d0a0052018c00102fe00140b18011004e0e643c185570061006e000800d074209340028151021e0e6c1d38a0d141e1a0435488850766))) (q (ReplayFast.packedGroup 2 0x58c000817f000a00640118002800f000400680050016006400181e90442044405980050032003a002c00d02c20034002806d010204ea002c00d000a009c09d800d0002005400480030742093405880050022054402884f305d60afc00f8027000e005c090811f023a019c00d836504ba011404283990c86) (q (ReplayFast.packedGroup 1 0x1c00c8023002500260198007801a04ec0178163001a0004001813b005a268a002c02502c500060018029000a002c003800100da009a000c0050016) (ReplayFast.packedGroup 0 0x280030002001c00e81f2800f006400780030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34841 : (runProg 6 (evenMask 217) (s34841,get4 s34841 0) p34841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h24 h38 h52 h56 h74 h80 h85 h88 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s34841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),(R Z4736 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5649 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6998,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z188,Z3841,Z188,Z188⟩,⟨(R u24 Z1206 24),(R Z4828 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2197 108),(R (R Z6033 u10 10) u74 74),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2947 57),(R (R Z7204 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,(R Z4174 u56 56),Z565,Z565⟩,⟨(R u21 Z1461 21),Z5127,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2355 u38 38),Z6558,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3188,Z7530,Z3188,Z3188⟩⟩,⟨⟨Z776,Z4462,Z776,Z776⟩,⟨(R u27 Z1571 27),Z5383,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),Z6829,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4759 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1940 101),(R Z5749 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2797,(R (R Z7037 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨(R Z1330 u10 10),(R (R Z4864 u8 8) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2258 108),Z6126,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2980 121),(R (R Z7251 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z648,Z4246,Z648,Z648⟩,⟨Z1505,Z5177,Z1505,Z1505⟩,⟨Z2382,Z6688,Z2382,Z2382⟩,⟨Z3208,Z7695,Z3208,Z3208⟩⟩,⟨⟨Z830,Z4534,Z830,Z830⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5416,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2585,Z6875,Z2585,Z2585⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1106 24),(R Z4778 u8 8),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5843 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2839,Z7089,Z2839,Z2839⟩⟩,⟨⟨Z348,(R (R Z4034 u8 8) u56 56),Z348,Z348⟩,⟨(R u91 Z1383 91),(R Z4903 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2274 108),(R (R Z6196 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3097 108),(R (R Z7286 u10 10) u74 74),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z686 16),Z4302,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1527,Z5258,Z1527,Z1527⟩,⟨Z2416,Z6737,Z2416,Z2416⟩,⟨Z3260,(R Z7803 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z914,Z4602,Z914,Z914⟩,⟨Z1712,Z5461,Z1712,Z1712⟩,⟨(R u99 Z2639 99),(R (R Z6901 u10 10) u74 74),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3441⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3810,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1148,(R (R Z4809 u8 8) u56 56),Z1148,Z1148⟩,⟨Z2117,Z5958,Z2117,Z2117⟩,⟨(R u57 Z2924 57),Z7158,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4102,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),Z5085,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R Z6262 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,Z7360,Z3155,Z3155⟩⟩,⟨⟨(R u16 Z729 16),Z4378,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1544,Z5341,Z1544,Z1544⟩,⟨(R u16 Z2444 16),(R (R Z6762 u10 10) u74 74),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R Z3290 u56 56),Z7848,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z935,Z4670,Z935,Z935⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5508,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2700,Z6929,Z2700,Z2700⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R Z4746 u8 8),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u101 Z1893 101),Z5662,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2781,(R Z7011 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z192,Z3861,Z192,Z192⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4836 u8 8),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6058,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 Z2951 57),(R (R Z7210 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4190,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1477,Z5142,Z1477,Z1477⟩,⟨Z2365,(R Z6610 u104 104),Z2365,Z2365⟩,⟨Z3195,(R Z7544 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z783 16),Z4482,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1586 91),Z5400,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2542 52),Z6843,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4764 u8 8) u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1961 37),(R Z5770 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2803,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2803,Z2803⟩⟩,⟨⟨Z296,(R Z3978 u8 8),Z296,Z296⟩,⟨Z1351,(R Z4882 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2262 108),Z6150,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7256 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z666,Z4262,Z666,Z666⟩,⟨Z1509,(R Z5187 u56 56),Z1509,Z1509⟩,⟨Z2392,Z6717,Z2392,Z2392⟩,⟨Z3219,(R Z7742 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z872 65),Z4550,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u16 Z1625 16),Z5431,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2589 u116 116),Z6882,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3376⟩⟩,⟨⟨⟨Z88,Z3747,Z88,Z88⟩,⟨(R u24 Z1110 24),(R Z4785 u8 8),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5850,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2850,Z7094,Z2850,Z2850⟩⟩,⟨⟨Z380,(R Z4042 u8 8),Z380,Z380⟩,⟨(R u91 Z1388 91),(R Z5038 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2281 37),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),Z7309,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z706,Z4326,Z706,Z706⟩,⟨Z1532,(R Z5273 u56 56),Z1532,Z1532⟩,⟨Z2427,Z6743,Z2427,Z2427⟩,⟨Z3265,(R Z7809 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z921,Z4622,Z921,Z921⟩,⟨(R Z1735 u38 38),(R Z5477 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2651 52),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3449⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4814 u8 8),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5966,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2932 121),Z7165,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4122,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),Z5091,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),Z6378,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R Z7375 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z761,(R Z4406 u56 56),Z761,Z761⟩,⟨Z1548,Z5357,Z1548,Z1548⟩,⟨(R u16 Z2451 16),Z6769,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3297⟩,⟨⟨(R u27 Z947 27),Z4686,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u52 Z1830 52),Z5539,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6951 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1036 u88 88),(R Z4751 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1901 101),(R Z5734 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2788,Z7022,Z2788,Z2788⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3873,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4847 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2250 108),(R Z6072 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2956 57),(R (R Z7238 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z621,Z4210,Z621,Z621⟩,⟨Z1496,Z5151,Z1496,Z1496⟩,⟨Z2371,Z6653,Z2371,Z2371⟩,⟨Z3199,Z7555,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z790 16),Z4502,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1596 91),(R Z5404 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2554 52),(R Z6857 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R Z4768 u8 8),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u37 Z1974 37),(R Z5779 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2821,(R (R Z7051 u10 10) u74 74),Z2821,Z2821⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z3990 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1357 u74 74),(R Z4888 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2266 108),Z6168,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,Z4278,Z671,Z671⟩,⟨Z1513,Z5214,Z1513,Z1513⟩,⟨Z2404,Z6725,Z2404,Z2404⟩,⟨Z3239,(R Z7747 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z896,Z4566,Z896,Z896⟩,⟨(R (R Z1653 u80 80) u88 88),Z5441,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2593 u116 116),Z6890,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3754,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1138,(R Z4789 u8 8),Z1138,Z1138⟩,⟨(R u57 Z2074 57),(R Z5857 u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2856,(R Z7129 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4062,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1392 91),Z5074,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R (R Z6223 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z7315,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4343,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1536,(R Z5307 u56 56),Z1536,Z1536⟩,⟨Z2432,(R (R Z6748 u10 10) u74 74),Z2432,Z2432⟩,⟨Z3271,(R Z7816 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z926,Z4642,Z926,Z926⟩,⟨(R Z1760 u97 97),(R Z5490 u56 56),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u52 Z2661 52),(R (R Z6915 u10 10) u74 74),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3475⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3822,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1194,(R Z4820 u8 8),Z1194,Z1194⟩,⟨(R u108 Z2154 108),Z5990,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2938 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4138,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1426 91),Z5100,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,Z6494,Z2341,Z2341⟩,⟨Z3178,Z7390,Z3178,Z3178⟩⟩,⟨⟨Z766,Z4426,Z766,Z766⟩,⟨Z1552,(R Z5369 u56 56),Z1552,Z1552⟩,⟨(R u108 Z2467 108),Z6795,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3304⟩,⟨⟨(R u91 Z973 91),(R Z4710 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z5568 u56 56),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u101 Z2732 101),Z6957,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4755 u8 8),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z1936 101),(R Z5739 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2793,Z7028,Z2793,Z2793⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3879,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4856 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2254 108),(R (R Z6102 u10 10) u74 74),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2976 121),(R (R Z7245 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4226,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,Z5172,Z1501,Z1501⟩,⟨Z2378,Z6670,Z2378,Z2378⟩,⟨Z3204,Z7560,Z3204,Z3204⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4518,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1606,(R Z5412 u56 56),Z1606,Z1606⟩,⟨Z2573,Z6869,Z2573,Z2573⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1102 21),(R Z4773 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1998 101),(R Z5798 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2831 u56 56),Z7066,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z331,(R Z4002 u8 8),Z331,Z331⟩,⟨(R u91 Z1379 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2270 108),(R (R Z6190 u10 10) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3052,(R (R Z7281 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z679,Z4290,Z679,Z679⟩,⟨Z1518,Z5221,Z1518,Z1518⟩,⟨Z2411,Z6730,Z2411,Z2411⟩,⟨Z3252,Z7758,Z3252,Z3252⟩⟩,⟨⟨Z906,Z4586,Z906,Z906⟩,⟨(R (R Z1657 u80 80) u88 88),Z5451,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2620 u35 35),Z6896,(R Z2620 u35 35),(R Z2620 u35 35)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4799 u8 8),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),(R Z5871 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7135,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z4086,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1396 27),Z5079,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2304 101),(R (R Z6230 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),Z7348,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4358,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1540,Z5320,Z1540,Z1540⟩,⟨Z2437,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2437,Z2437⟩,⟨Z3280,Z7836,Z3280,Z3280⟩⟩,⟨⟨Z931,(R Z4658 u56 56),Z931,Z931⟩,⟨(R u99 Z1799 99),(R Z5504 u56 56),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6922,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3496⟩⟩,⟨⟨⟨Z180,Z3833,Z180,Z180⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4824 u8 8),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2168 u74 74),Z6022,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2942 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4154,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1430 91),Z5115,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2350 u38 38),Z6523,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3183,(R Z7523 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z772 u80 80),Z4446,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1560 27),Z5376,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),Z6801,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3308⟩,⟨⟨Z985,Z4726,Z985,Z985⟩,⟨(R u37 Z1878 37),(R Z5604 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2748 u85 85),Z6990,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 (R u24 Z1002 24) 52),(R Z4739 u8 8),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u101 Z1889 101),(R Z5659 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6999,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z189,Z3854,Z189,Z189⟩,⟨(R u24 Z1212 24),(R Z4831 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R (R Z6034 u10 10) u74 74),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u57 Z2948 57),(R (R Z7205 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4178,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u21 Z1467 21),Z5136,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2358,Z6562,Z2358,Z2358⟩,⟨Z3192,(R Z7540 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u16 Z778 16),Z4466,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1580 91),(R Z5386 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2532 121),Z6833,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4761 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1941 101),Z5750,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2800,(R (R Z7039 u10 10) u74 74),Z2800,Z2800⟩⟩,⟨⟨Z290,Z3890,Z290,Z290⟩,⟨(R Z1331 u10 10),(R Z4865 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2259 108),Z6130,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2981 121),(R (R Z7252 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z656,Z4250,Z656,Z656⟩,⟨Z1506,(R Z5179 u56 56),Z1506,Z1506⟩,⟨Z2385,Z6706,Z2385,Z2385⟩,⟨Z3209,Z7720,Z3209,Z3209⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4538 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u24 Z1621 24),Z5417,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2586,Z6876,Z2586,Z2586⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1107 24),(R (R Z4780 u8 8) u56 56),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5847 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2841,Z7090,Z2841,Z2841⟩⟩,⟨⟨Z349,(R (R Z4035 u8 8) u56 56),Z349,Z349⟩,⟨(R u91 Z1384 91),Z4937,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2275 108),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3100 u116 116),(R (R Z7290 u10 10) u74 74),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z687 16),Z4306,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1528,Z5259,Z1528,Z1528⟩,⟨Z2418,Z6738,Z2418,Z2418⟩,⟨Z3262,(R Z7805 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z916,(R Z4606 u56 56),Z916,Z916⟩,⟨Z1726,Z5462,Z1726,Z1726⟩,⟨(R Z2642 u116 116),(R (R Z6903 u10 10) u74 74),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3811,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z4810 u8 8),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2122,Z5960,Z2122,Z2122⟩,⟨(R u57 Z2929 57),Z7160,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4106 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1403 27),Z5086,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z6358,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,Z7361,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z732 16),Z4390,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1545,(R Z5348 u56 56),Z1545,Z1545⟩,⟨(R u16 Z2445 16),(R (R Z6763 u10 10) u74 74),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3291⟩,⟨⟨(R u27 Z938 27),(R Z4678 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5511,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u37 Z2703 37),Z6930,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3598,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 Z1009 52),(R (R Z4747 u8 8) u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1895 101),(R Z5689 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2783,(R Z7013 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z193,Z3863,Z193,Z193⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z4838 u8 8),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u99 Z2207 99),Z6062,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z2952 57),(R (R Z7212 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4194,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1483,Z5145,Z1483,Z1483⟩,⟨Z2367,(R Z6612 u104 104),Z2367,Z2367⟩,⟨Z3196,(R Z7545 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z784 16),Z4486,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1590 91),Z5401,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2544 52),Z6845,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3317⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3691,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1095,(R Z4765 u8 8),Z1095,Z1095⟩,⟨(R u37 Z1962 37),Z5774,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2804,(R (R Z7047 u10 10) u74 74),Z2804,Z2804⟩⟩,⟨⟨Z297,(R Z3979 u8 8),Z297,Z297⟩,⟨(R Z1354 u74 74),(R Z4883 u8 8),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2263 108),Z6158,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z668,Z4266,Z668,Z668⟩,⟨Z1510,Z5191,Z1510,Z1510⟩,⟨Z2398,Z6720,Z2398,Z2398⟩,⟨Z3231,(R Z7743 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R Z878 u85 85),Z4554,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5432,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R Z2590 u116 116),Z6883,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3749,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1111 24),(R Z4786 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2064,Z5851,Z2064,Z2064⟩,⟨Z2853,Z7118,Z2853,Z2853⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4046 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1389 91),(R Z5043 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2284 37),(R (R Z6210 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3117 57),Z7310,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z707,Z4331,Z707,Z707⟩,⟨Z1533,(R Z5294 u56 56),Z1533,Z1533⟩,⟨Z2429,Z6745,Z2429,Z2429⟩,⟨Z3267,(R Z7810 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z922,Z4626,Z922,Z922⟩,⟨(R Z1737 u38 38),Z5481,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2655 52),(R (R Z6911 u10 10) u74 74),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3469⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3817,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1158 24),(R Z4815 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2144 108),Z5974,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2933 121),Z7170,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4126,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),Z5092,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,Z6394,Z2325,Z2325⟩,⟨Z3173,(R Z7376 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z763,Z4410,Z763,Z763⟩,⟨Z1549,(R Z5359 u56 56),Z1549,Z1549⟩,⟨(R u16 Z2455 16),(R Z6771 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3298⟩,⟨⟨(R u27 Z954 27),Z4690,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1831,Z5544,Z1831,Z1831⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6953,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4752 u8 8),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1902 101),Z5735,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2790,Z7024,Z2790,Z2790⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4852 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2251 108),Z6090,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2973 121),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4214,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),(R Z5153 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2374,Z6654,Z2374,Z2374⟩,⟨Z3200,Z7556,Z3200,Z3200⟩⟩,⟨⟨(R u16 Z793 16),Z4506,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1597 91),Z5405,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2555 52),(R Z6858 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R Z4769 u8 8),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z5780,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨(R Z2827 u56 56),Z7054,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z3994 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1358 u74 74),(R (R Z4890 u8 8) u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2267 108),(R (R Z6170 u10 10) u74 74),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4282,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1514,Z5215,Z1514,Z1514⟩,⟨Z2406,Z6726,Z2406,Z2406⟩,⟨Z3245,Z7754,Z3245,Z3245⟩⟩,⟨⟨Z898,Z4570,Z898,Z898⟩,⟨(R Z1654 u88 88),Z5443,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2594,Z6891,Z2594,Z2594⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3755,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,(R Z4792 u8 8),Z1139,Z1139⟩,⟨(R u121 Z2093 121),(R Z5863 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2857,Z7131,Z2857,Z2857⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4070,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1393 91),Z5076,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2294 37),(R (R Z6224 u10 10) u74 74),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3137 121),Z7318,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4350,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1537,Z5314,Z1537,Z1537⟩,⟨Z2433,(R (R Z6750 u10 10) u74 74),Z2433,Z2433⟩,⟨Z3274,(R Z7817 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z927,Z4646,Z927,Z927⟩,⟨(R Z1761 u97 97),Z5493,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u52 Z2662 52),(R (R Z6916 u10 10) u74 74),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3489⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3823,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4821 u8 8),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2155 108),Z5991,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2939 121),(R (R Z7178 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4142,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1427 91),Z5104,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,Z6495,Z2342,Z2342⟩,⟨Z3180,Z7512,Z3180,Z3180⟩⟩,⟨⟨Z768,Z4430,Z768,Z768⟩,⟨(R u27 Z1554 27),Z5370,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2473 108),Z6796,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3305⟩,⟨⟨(R u91 Z977 91),(R Z4714 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u99 Z1848 99),(R Z5583 u56 56),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u101 Z2734 101),Z6958,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1044 21),(R Z4756 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1937 101),Z5740,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2794,Z7029,Z2794,Z2794⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3880,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4857 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2255 108),Z6106,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2977 121),(R (R Z7246 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4234,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1502,(R Z5174 u56 56),Z1502,Z1502⟩,⟨Z2379,Z6672,Z2379,Z2379⟩,⟨Z3205,Z7564,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4522,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5413 u56 56),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2574,Z6871,Z2574,Z2574⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1103 21),(R Z4774 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1999 101),(R Z5813 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2832,Z7084,Z2832,Z2832⟩⟩,⟨⟨Z334,(R Z4006 u8 8),Z334,Z334⟩,⟨(R u91 Z1380 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2271 108),(R (R Z6193 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3075 u44 44),(R (R Z7282 u10 10) u74 74),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z680,Z4294,Z680,Z680⟩,⟨Z1519,Z5228,Z1519,Z1519⟩,⟨Z2412,(R (R Z6731 u10 10) u74 74),Z2412,Z2412⟩,⟨Z3257,Z7761,Z3257,Z3257⟩⟩,⟨⟨Z909,Z4590,Z909,Z909⟩,⟨(R (R Z1658 u80 80) u88 88),Z5452,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u99 Z2632 99),Z6898,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3432⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3792,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4800 u8 8),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z5953,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7136,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4090,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1397 27),Z5081,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),Z6238,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),(R Z7354 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,Z4359,Z724,Z724⟩,⟨Z1541,(R Z5323 u56 56),Z1541,Z1541⟩,⟨Z2438,(R (R Z6758 u10 10) u74 74),Z2438,Z2438⟩,⟨Z3283,Z7840,Z3283,Z3283⟩⟩,⟨⟨Z932,(R Z4659 u56 56),Z932,Z932⟩,⟨(R u99 Z1808 99),(R Z5505 u56 56),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6924 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3517⟩⟩,⟨⟨⟨Z184,Z3835,Z184,Z184⟩,⟨(R Z1200 u85 85),(R Z4825 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2170,Z6029,Z2170,Z2170⟩,⟨(R u121 Z2943 121),(R (R Z7185 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4162,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1446,Z5116,Z1446,Z1446⟩,⟨(R Z2351 u38 38),(R Z6538 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3184,Z7525,Z3184,Z3184⟩⟩,⟨⟨(R Z773 u80 80),Z4450,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1564 27),Z5377,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2519 121),Z6803,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3309⟩,⟨⟨Z989,Z4730,Z989,Z989⟩,⟨(R u37 Z1879 37),Z5605,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,(R Z6993 u104 104),Z2753,Z2753⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z1005 52),(R Z4740 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1891 101),Z5660,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2778 u38 38),Z7000,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z190,Z3858,Z190,Z190⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4834 u8 8) u56 56),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R (R Z6035 u10 10) u74 74),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u57 Z2949 57),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4182,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1470,Z5138,Z1470,Z1470⟩,⟨Z2361,Z6568,Z2361,Z2361⟩,⟨Z3193,(R Z7541 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z780 16),Z4470,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1584 91),Z5388,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2537 u97 97),(R Z6840 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4762 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1958,Z5751,Z1958,Z1958⟩,⟨Z2801,(R (R Z7042 u10 10) u74 74),Z2801,Z2801⟩⟩,⟨⟨Z294,Z3891,Z294,Z294⟩,⟨Z1344,(R Z4876 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2260 108),(R Z6138 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2982 121),(R (R Z7254 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z660,Z4254,Z660,Z660⟩,⟨Z1507,Z5180,Z1507,Z1507⟩,⟨Z2388,Z6713,Z2388,Z2388⟩,⟨Z3210,Z7724,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z859 65),Z4542,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1622 16),Z5420,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2587,Z6877,Z2587,Z2587⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3743,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1108 24),(R Z4783 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5848 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2843,Z7092,Z2843,Z2843⟩⟩,⟨⟨Z350,(R Z4038 u8 8),Z350,Z350⟩,⟨(R u91 Z1385 91),Z4939,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2276,Z2276⟩,⟨Z3105,(R (R Z7291 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z691,Z4310,Z691,Z691⟩,⟨Z1529,Z5262,Z1529,Z1529⟩,⟨Z2420,(R Z6740 u104 104),Z2420,Z2420⟩,⟨Z3263,(R Z7806 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z918,Z4614,Z918,Z918⟩,⟨(R Z1733 u38 38),Z5463,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2649 52),(R (R Z6906 u10 10) u74 74),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3446⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3813,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z4811 u8 8),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z2134,(R (R Z5962 u10 10) u74 74),Z2134,Z2134⟩,⟨(R u121 Z2930 121),Z7161,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,⟨(R u27 Z1404 27),Z5089,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),Z6362,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3161,(R Z7371 u104 104),Z3161,Z3161⟩⟩,⟨⟨(R u16 Z733 16),Z4394,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1546,Z5352,Z1546,Z1546⟩,⟨Z2449,Z6765,Z2449,Z2449⟩,Z3294⟩,⟨⟨(R u27 Z941 27),(R Z4679 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5532,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u37 Z2708 37),Z6948,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1018,(R Z4748 u8 8),Z1018,Z1018⟩,⟨(R u101 Z1896 101),(R Z5713 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,(R Z7014 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3866,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z4842 u8 8),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u99 Z2211 99),Z6064,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 Z2953 57),(R (R Z7213 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4202,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R Z1494 u85 85),Z5146,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2368,(R Z6624 u104 104),Z2368,Z2368⟩,⟨Z3197,Z7552,Z3197,Z3197⟩⟩,⟨⟨(R u16 Z787 16),Z4494,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1591 91),Z5402,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2552 52),Z6846,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3322⟩⟩,⟨⟨⟨Z35,Z3692,Z35,Z35⟩,⟨(R u24 (R u21 Z1096 21) 24),(R Z4766 u8 8),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u37 Z1972 37),(R Z5775 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2805,(R (R Z7048 u10 10) u74 74),Z2805,Z2805⟩⟩,⟨⟨Z298,(R Z3982 u8 8),Z298,Z298⟩,⟨Z1355,(R (R Z4885 u8 8) u56 56),Z1355,Z1355⟩,⟨(R u108 Z2264 108),Z6162,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z669,Z4270,Z669,Z669⟩,⟨Z1511,Z5196,Z1511,Z1511⟩,⟨Z2401,Z6721,Z2401,Z2401⟩,⟨Z3233,(R Z7745 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z883,Z4558,Z883,Z883⟩,⟨Z1636,Z5436,Z1636,Z1636⟩,⟨(R Z2591 u116 116),(R (R Z6884 u10 10) u74 74),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3750,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,(R Z4787 u8 8),Z1114,Z1114⟩,⟨(R u57 Z2067 57),Z5852,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2854,Z7122,Z2854,Z2854⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4050,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1390 91),(R Z5053 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),(R (R Z6221 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),(R Z7312 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z717,Z4334,Z717,Z717⟩,⟨Z1534,(R Z5299 u56 56),Z1534,Z1534⟩,⟨Z2430,Z6746,Z2430,Z2430⟩,⟨Z3268,(R Z7811 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z924,Z4630,Z924,Z924⟩,⟨Z1752,Z5487,Z1752,Z1752⟩,⟨(R u52 Z2656 52),(R (R Z6912 u10 10) u74 74),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3470⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3818,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1164 21),(R Z4816 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2145 108),Z5986,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2934 121),Z7172,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4130,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1424 91),Z5096,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,Z6398,Z2329,Z2329⟩,⟨Z3174,Z7383,Z3174,Z3174⟩⟩,⟨⟨Z764,Z4414,Z764,Z764⟩,⟨Z1550,Z5366,Z1550,Z1550⟩,⟨(R u108 Z2462 108),Z6774,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3299⟩,⟨⟨(R u91 Z967 91),Z4702,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u52 Z1834 52),(R Z5547 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6954,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4753 u8 8),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1903 101),Z5736,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2791,Z7025,Z2791,Z2791⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3875,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4853 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2252 108),Z6098,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2974 121),(R (R Z7242 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4218,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z5154,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2376,Z6656,Z2376,Z2376⟩,⟨Z3201,Z7558,Z3201,Z3201⟩⟩,⟨⟨(R u16 Z796 16),Z4510,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1598 91),(R Z5408 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2557 52),(R Z6860 u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1100 21),(R Z4770 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z5783 u56 56),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R Z2829 u56 56),Z7058,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z3995 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2268 108),(R (R Z6172 u10 10) u74 74),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7278 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4286,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1515,Z5216,Z1515,Z1515⟩,⟨Z2407,Z6728,Z2407,Z2407⟩,⟨Z3246,Z7756,Z3246,Z3246⟩⟩,⟨⟨Z901,(R Z4574 u56 56),Z901,Z901⟩,⟨(R Z1655 u80 80),Z5447,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2595 52),(R Z6893 u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R Z4793 u8 8),Z1140,Z1140⟩,⟨(R u121 Z2096 121),(R Z5869 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,Z7132,Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4078,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z5077,Z1394,Z1394⟩,⟨(R u37 Z2296 37),(R (R Z6225 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3138 121),Z7343,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4354 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1538,Z5315,Z1538,Z1538⟩,⟨Z2434,(R (R Z6753 u10 10) u74 74),Z2434,Z2434⟩,⟨Z3276,Z7834,Z3276,Z3276⟩⟩,⟨⟨Z929,Z4650,Z929,Z929⟩,⟨(R Z1762 u97 97),(R Z5495 u56 56),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u52 Z2663 52),Z6918,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3491⟩⟩,⟨⟨⟨Z173,Z3824,Z173,Z173⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z4822 u8 8) u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2157 108),Z5992,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2940 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4146,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1428 91),Z5112,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,Z6521,Z2345,Z2345⟩,⟨Z3181,Z7516,Z3181,Z3181⟩⟩,⟨⟨Z770,Z4438,Z770,Z770⟩,⟨(R u27 Z1558 27),Z5372,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6798 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3306⟩,⟨⟨(R u91 Z979 91),(R Z4718 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z5587,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u101 Z2738 101),Z6982,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1046 21),(R Z4757 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1938 101),(R Z5747 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2795,Z7030,Z2795,Z2795⟩⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,⟨Z1307,(R Z4858 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2256 108),Z6114,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2978 121),(R (R Z7247 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z645,(R Z4238 u56 56),Z645,Z645⟩,⟨Z1503,Z5175,Z1503,Z1503⟩,⟨Z2380,Z6684,Z2380,Z2380⟩,⟨Z3206,Z7691,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4526,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u16 Z1616 16),(R Z5414 u56 56),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2577,Z6872,Z2577,Z2577⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1104 21),(R Z4776 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z2000 101),(R Z5819 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2836,Z7085,Z2836,Z2836⟩⟩,⟨⟨Z335,(R Z4010 u8 8),Z335,Z335⟩,⟨(R u91 Z1381 91),(R Z4901 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2272 108),(R (R Z6194 u10 10) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3090 108),(R (R Z7284 u10 10) u74 74),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z681,(R Z4298 u56 56),Z681,Z681⟩,⟨Z1520,(R Z5231 u56 56),Z1520,Z1520⟩,⟨Z2414,Z6732,Z2414,Z2414⟩,⟨Z3258,Z7762,Z3258,Z3258⟩⟩,⟨⟨Z910,Z4594,Z910,Z910⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5457,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2633,Z6899,Z2633,Z2633⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z4802 u8 8),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),Z5954,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7146 u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4094,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1398 27),Z5082,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),Z6250,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3149 121),Z7356,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4362,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1542,Z5328,Z1542,Z1542⟩,⟨(R u16 Z2439 16),(R (R Z6759 u10 10) u74 74),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R Z3288 u56 56),Z7841,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z933,Z4662,Z933,Z933⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5506,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R (R u52 Z2672 52) u56 56),Z6926,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3519⟩⟩,⟨⟨⟨Z185,Z3837,Z185,Z185⟩,⟨(R u24 Z1202 24),(R Z4826 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2193 u44 44),Z6030,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4166,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,(R Z5123 u56 56),Z1447,Z1447⟩,⟨(R Z2353 u38 38),Z6548,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3186,Z7526,Z3186,Z3186⟩⟩,⟨⟨(R Z774 u80 80),(R Z4454 u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1565 27),(R Z5378 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2523 121),Z6804,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3310⟩,⟨⟨(R u24 Z995 24),(R Z4733 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1880 37),Z5607,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2760,Z6995,Z2760,Z2760⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 (R u24 Z1007 24) 52),(R Z4744 u8 8),(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u101 Z1892 101),Z5661,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7010 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z191,Z3859,Z191,Z191⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z4835 u8 8),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u108 Z2203 108),Z6048,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),(R (R Z7209 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4186,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1476,Z5141,Z1476,Z1476⟩,⟨Z2362,(R Z6606 u104 104),Z2362,Z2362⟩,⟨Z3194,(R Z7543 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u16 Z781 16),Z4474,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1585 91),(R Z5399 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,Z6842,Z2541,Z2541⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4763 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z5752,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2802,(R (R Z7043 u10 10) u74 74),Z2802,Z2802⟩⟩,⟨⟨Z295,(R Z3974 u8 8),Z295,Z295⟩,⟨Z1348,(R (R Z4879 u8 8) u56 56),Z1348,Z1348⟩,⟨(R u108 Z2261 108),Z6146,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2998,(R (R Z7255 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z665,Z4258,Z665,Z665⟩,⟨Z1508,(R Z5183 u56 56),Z1508,Z1508⟩,⟨Z2389,(R (R Z6714 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3211,Z7730,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z866 65),Z4546,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5427 u56 56),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R Z2588 u116 116),Z6881,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3375⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3746,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u24 Z1109 24),(R Z4784 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5849 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2845,Z7093,Z2845,Z2845⟩⟩,⟨⟨Z352,(R Z4039 u8 8),Z352,Z352⟩,⟨(R u91 Z1387 91),(R Z4948 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),(R (R Z7292 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z705,Z4322,Z705,Z705⟩,⟨Z1530,(R Z5264 u56 56),Z1530,Z1530⟩,⟨Z2421,Z6742,Z2421,Z2421⟩,⟨Z3264,(R Z7807 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z920,Z4618,Z920,Z920⟩,⟨(R Z1734 u38 38),(R Z5469 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2650 52),(R (R Z6907 u10 10) u74 74),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3447⟩⟩,⟨⟨⟨Z141,Z3814,Z141,Z141⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4813 u8 8),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z5963 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2931 121),Z7162,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4118,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),Z5090,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),(R Z6370 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3166,(R Z7372 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z739,Z4402,Z739,Z739⟩,⟨Z1547,Z5356,Z1547,Z1547⟩,⟨(R u16 Z2450 16),Z6768,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3296⟩,⟨⟨(R u27 Z945 27),Z4682,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1818,(R Z5538 u56 56),Z1818,Z1818⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6949,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1029,(R Z4749 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1897 101),(R Z5721 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2786,(R Z7015 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3868,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1254,(R (R Z4845 u8 8) u56 56),Z1254,Z1254⟩,⟨(R u99 Z2214 99),(R Z6070 u104 104),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u57 Z2954 57),(R (R Z7214 u10 10) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,Z4206,Z618,Z618⟩,⟨(R Z1495 u85 85),Z5147,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2369,(R Z6628 u104 104),Z2369,Z2369⟩,⟨Z3198,Z7554,Z3198,Z3198⟩⟩,⟨⟨(R u16 Z789 16),(R Z4498 u56 56),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1592 91),Z5403,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2553 52),Z6847,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R Z4767 u8 8),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u37 Z1973 37),Z5776,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2806,(R (R Z7050 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨Z300,(R Z3986 u8 8),Z300,Z300⟩,⟨(R Z1356 u74 74),(R Z4886 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2265 108),Z6166,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z670,Z4274,Z670,Z670⟩,⟨Z1512,Z5208,Z1512,Z1512⟩,⟨Z2403,(R Z6723 u104 104),Z2403,Z2403⟩,⟨Z3234,(R Z7746 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z894,Z4562,Z894,Z894⟩,⟨Z1645,Z5440,Z1645,Z1645⟩,⟨Z2592,Z6887,Z2592,Z2592⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3752,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1115,(R Z4788 u8 8),Z1115,Z1115⟩,⟨(R u57 Z2070 57),Z5854,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2855,Z7126,Z2855,Z2855⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4058,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1391 91),Z5073,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),(R (R Z6222 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),Z7314,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4342,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1535,(R Z5303 u56 56),Z1535,Z1535⟩,⟨Z2431,Z6747,Z2431,Z2431⟩,⟨Z3270,(R Z7815 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z925,(R Z4634 u56 56),Z925,Z925⟩,⟨(R Z1759 u97 97),Z5488,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u52 Z2657 52),(R (R Z6914 u10 10) u74 74),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3472⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3820,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1193,(R Z4819 u8 8),Z1193,Z1193⟩,⟨Z2148,Z5989,Z2148,Z2148⟩,⟨(R u121 Z2936 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4134,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),Z5099,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2335,Z6493,Z2335,Z2335⟩,⟨Z3175,Z7385,Z3175,Z3175⟩⟩,⟨⟨Z765,Z4418,Z765,Z765⟩,⟨Z1551,Z5367,Z1551,Z1551⟩,⟨Z2464,Z6778,Z2464,Z2464⟩,Z3300⟩,⟨⟨(R u91 Z971 91),Z4706,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1837 52),Z5549,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 Z2729 101),Z6956,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4754 u8 8),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z5737,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2792,Z7026,Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3876,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4855 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2253 108),Z6100,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2975 121),(R (R Z7243 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4222,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,Z5155,Z1500,Z1500⟩,⟨Z2377,Z6662,Z2377,Z2377⟩,⟨Z3202,Z7559,Z3202,Z3202⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4514,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1603,Z5409,Z1603,Z1603⟩,⟨Z2560,(R Z6862 u104 104),Z2560,Z2560⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1101 21),(R Z4772 u8 8),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 (R u99 Z1997 99) 101),(R Z5785 u56 56),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R Z2830 u56 56),(R Z7060 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z3998 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2269 108),(R (R Z6178 u10 10) u74 74),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7280 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4287,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1517,(R Z5218 u56 56),Z1517,Z1517⟩,⟨Z2409,Z6729,Z2409,Z2409⟩,⟨Z3251,Z7757,Z3251,Z3251⟩⟩,⟨⟨Z905,Z4582,Z905,Z905⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5450 u56 56),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u52 Z2601 52),Z6895,(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3757,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,(R (R Z4795 u8 8) u56 56),Z1141,Z1141⟩,⟨(R u121 Z2100 121),(R Z5870 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2887,Z7134,Z2887,Z2887⟩⟩,⟨⟨Z406,Z4082,Z406,Z406⟩,⟨(R u27 Z1395 27),Z5078,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2299,(R (R Z6227 u10 10) u74 74),Z2299,Z2299⟩,⟨(R u121 Z3142 121),Z7347,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4355 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1539,Z5316,Z1539,Z1539⟩,⟨Z2435,(R (R Z6754 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3277,Z7835,Z3277,Z3277⟩⟩,⟨⟨Z930,Z4654,Z930,Z930⟩,⟨(R Z1763 u97 97),(R Z5503 u56 56),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u52 Z2667 52),Z6921,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3495⟩⟩,⟨⟨⟨Z174,Z3825,Z174,Z174⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4823 u8 8),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2160,Z6018,Z2160,Z2160⟩,⟨(R u121 Z2941 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4150,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1429 91),Z5113,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,Z6522,Z2348,Z2348⟩,⟨Z3182,Z7520,Z3182,Z3182⟩⟩,⟨⟨(R Z771 u80 80),Z4442,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1559 27),Z5375,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2490 57),Z6800,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3307⟩,⟨⟨(R u91 Z980 91),Z4722,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1859 108),Z5596,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2740 101),Z6986,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1057 21),(R Z4758 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1939 101),(R Z5748 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2796,Z7034,Z2796,Z2796⟩⟩,⟨⟨Z285,Z3882,Z285,Z285⟩,⟨Z1329,(R Z4861 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2257 108),Z6116,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2979 121),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,Z4242,Z647,Z647⟩,⟨Z1504,Z5176,Z1504,Z1504⟩,⟨Z2381,Z6686,Z2381,Z2381⟩,⟨Z3207,Z7694,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4530,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1618 16),Z5415,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2584,Z6873,Z2584,Z2584⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1105 21),(R Z4777 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2016,(R Z5834 u56 56),Z2016,Z2016⟩,⟨Z2837,(R Z7087 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z343,(R Z4022 u8 8),Z343,Z343⟩,⟨(R u91 Z1382 91),(R Z4902 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2273 108),(R (R Z6195 u10 10) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3094 108),(R (R Z7285 u10 10) u74 74),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4299 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1524,Z5251,Z1524,Z1524⟩,⟨Z2415,Z6734,Z2415,Z2415⟩,⟨Z3259,Z7768,Z3259,Z3259⟩⟩,⟨⟨Z913,Z4598,Z913,Z913⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5460 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u99 Z2636 99),Z6900,(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z4806 u8 8),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2112 u97 97),Z5955,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2915 57),(R Z7147 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4098,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1399 27),(R Z5084 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),Z6254,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),Z7357,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4366,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1543,Z5340,Z1543,Z1543⟩,⟨Z2443,(R (R Z6761 u10 10) u74 74),Z2443,Z2443⟩,⟨(R Z3289 u56 56),Z7846,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z934,Z4666,Z934,Z934⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5507,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R (R u52 Z2673 52) u56 56),Z6927,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3521⟩⟩,⟨⟨⟨Z186,Z3840,Z186,Z186⟩,⟨(R u24 Z1203 24),(R Z4827 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2194 u35 35) u44 44),Z6031,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨Z2946,(R (R Z7187 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z560,Z4170,Z560,Z560⟩,⟨(R u21 Z1455 21),Z5125,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2354 u38 38),Z6550,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,Z7529,Z3187,Z3187⟩⟩,⟨⟨(R Z775 u80 80),Z4458,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1566 27),Z5379,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2525 121),Z6805,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3311⟩,⟨⟨(R u52 Z999 52),(R Z4735 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1885 37),(R Z5634 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6996,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34841 ok34841)
