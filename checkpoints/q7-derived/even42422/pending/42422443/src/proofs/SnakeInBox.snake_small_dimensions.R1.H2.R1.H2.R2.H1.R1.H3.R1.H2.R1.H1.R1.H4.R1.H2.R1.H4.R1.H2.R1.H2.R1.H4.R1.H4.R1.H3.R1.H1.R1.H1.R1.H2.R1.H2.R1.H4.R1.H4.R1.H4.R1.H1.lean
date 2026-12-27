import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s31533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 9297969746852769595420) (lf 11745419399) (lf 11745419399)) (node (lf 1441187619047669808) (lf 103363220307976) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 140203773452463)) (node (node (lf 1122313) (lf 878300893987373086) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 7379535391378320605224) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490495625) (lf 8781442890692871716878) (lf 13490495625) (lf 13490495625)) (lf 1040503)) (node (node (lf 29139004497941) (lf 1035935128759353396) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 9298113878533520130106) (lf 134702859460757) (lf 134702859460757)) (node (lf 7852433477) (lf 7305757420083579682852) (lf 7852433477) (lf 7852433477)) (lf 3326217)) (node (node (lf 103914386186389) (lf 1144039662764933220) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860061) (lf 10335182874) (lf 68723570860061) (lf 68723570860061)) (lf 7852564549) (lf 3547567))) (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 8412670146501176623132) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 7674728314962298044424) (lf 1728707) (lf 1728707)) (lf 16175194321)) (node (node (lf 7379454317793297612932) (lf 878304193193394216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8781505959783715618958) (lf 9297942734051098345516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925315) (lf 108861583835156) (lf 1925315) (lf 1925315)) (lf 16980598971)) (node (node (lf 7822230220957683957892) (lf 1144021520219095098) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023609) (lf 9298185950421209350228) (lf 2023609) (lf 2023609)) (node (lf 14430036119) (lf 8781541999571487998020) (lf 14430036119) (lf 14430036119)) (lf 3375385)) (node (node (lf 104464276209814) (lf 7379562404179991855128) (lf 104464276209814) (lf 104464276209814)) (node (lf 139101174472891) (lf 13960110160) (lf 139101174472891) (lf 139101174472891)) (lf 13208400238163494748198) (lf 3260747))) (node (node (node (lf 2483134469) (lf 1144021517937393688) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 9371972895929856196636) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 114358605185036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007267)) (node (node (lf 9961593105864873598982) (lf 900827139401121836) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11216124835161333661736) (lf 9298113870836938735660) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 647183) (lf 107762474844186) (lf 647183) (lf 647183)) (lf 14093884496544902529086)) (node (node (lf 1261038683667218440) (lf 1026930679290298440) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362543145) (lf 882803942382665736) (lf 4362543145) (lf 4362543145)) (lf 123159665246360) (lf 3424553)) (node (node (lf 88253503491431971867082756) (lf 7084306414808068325404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905906333) (lf 1112497972765573188) (lf 139100905906333) (lf 139100905906333)) (lf 16175112393) (lf 3293533))) (node (node (node (lf 1006706695) (lf 963877533110681628) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 7379562407478526738462) (lf 33538124849165) (lf 33538124849165)) (node (lf 1477220814650114056) (lf 8781541968785162420236) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8121131093)) (node (node (lf 114358739894408) (lf 954870335063883822) (lf 114358739894408) (lf 114358739894408)) (node (lf 483379) (lf 9298194936729743179822) (lf 483379) (lf 483379)) (node (lf 15101206729) (lf 114361021104176) (lf 15101206729) (lf 15101206729)) (lf 139654890127552)) (node (node (lf 6862900449933387776138) (lf 1026938375871692886) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 12013649934) (lf 138001394393243) (lf 138001394393243)) (lf 8523538463) (lf 3424565)) (node (node (lf 8412526040113757855906) (lf 8486276978811053899804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 8781280757807751200776) (lf 12953575611) (lf 12953575611)) (lf 200118633267244) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 8412553052910864777244) (lf 1384489) (lf 1384489)) (node (lf 12953575601) (lf 130851011411976) (lf 12953575601) (lf 12953575601)) (lf 9372026984762365821102)) (node (node (lf 9740205152082650513412) (lf 954870333990141982) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122137102) (lf 8855337967672552390696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646729) (lf 7674728318260832927758) (lf 1646729) (lf 1646729)) (lf 2023655)) (node (node (lf 83418980840616371454885892) (lf 1144021519816441908) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424759956) (lf 9372080998813587701818) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 7674737337554715590692) (lf 14295916741) (lf 14295916741)) (lf 3260685)) (node (node (lf 86321998758028) (lf 1144040762276560998) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738221912093) (lf 12013830180) (lf 35738221912093) (lf 35738221912093)) (lf 15369789605) (lf 3260741))) (node (node (node (lf 1204363) (lf 878300893584719896) (lf 1204363) (lf 1204363)) (node (lf 97318121808009) (lf 8265105201110486532124) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734143692805) (lf 7231763265011608305676) (lf 46734143692805) (lf 46734143692805)) (lf 1974449)) (node (node (lf 1155085) (lf 963877533915988008) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 7084387488397454164012) (lf 35737416622125) (lf 35737416622125)) (node (lf 8634058124478226382986) (lf 7231862348601457147924) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16846250171)) (node (node (lf 5838675991) (lf 1008913531800387648) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 1135023662652391508) (lf 1564839) (lf 1564839)) (lf 14430150809) (lf 3490073)) (node (node (lf 303139) (lf 6420178592157042720796) (lf 303139) (lf 303139)) (node (lf 103916399599773) (lf 15973376110) (lf 103916399599773) (lf 103916399599773)) (lf 16040911047) (lf 3211601))) (node (node (node (lf 4630814725) (lf 774704907143184412) (lf 4630814725) (lf 4630814725)) (node (lf 401453) (lf 9372026939125384740892) (lf 401453) (lf 401453)) (node (lf 8486466157489772093634) (lf 7231862344203410636812) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2023651)) (node (node (lf 7600842271574514024582) (lf 1008913530458210348) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953460911) (lf 8855446056262632734764) (lf 12953460911) (lf 12953460911)) (node (lf 14027448463) (lf 7231916395095520575514) (lf 14027448463) (lf 14027448463)) (lf 1148555360443678910)) (node (node (lf 101715094446217) (lf 109964249989192) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639529) (lf 936847137911209992) (lf 8120639529) (lf 8120639529)) (lf 8389402709) (lf 3195179)) (node (node (lf 88255274414894044227608580) (lf 8264898035527627112476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808193998979228) (lf 1071964475467087940) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 131956832239816) (lf 3318163))) (node (node (node (lf 4764852231) (lf 1035935127148740636) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 9298194927933650157598) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 84671925010446) (lf 13490512069) (lf 13490512069)) (lf 8389566517)) (node (node (lf 114361021595784) (lf 1035935128356700206) (lf 114361021595784) (lf 114361021595784)) (node (lf 1466531) (lf 8855274923874838855732) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 114361826410556) (lf 5839167571) (lf 5839167571)) (lf 138554573062336)) (node (node (lf 8043618172539877081226) (lf 1144031966183538774) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 882783596854009870) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1843297) (lf 3522871)) (node (node (lf 8412526040113757855876) (lf 9371720694350722990108) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 7231763262812585050120) (lf 12819325103) (lf 12819325103)) (lf 1957999) (lf 3162479)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 7379562406379015110684) (lf 31338833158153) (lf 31338833158153)) (node (lf 869299194305118384) (lf 7674584199774221926408) (lf 869299194305118384) (lf 869299194305118384)) (lf 7584211025)) (node (node (lf 10268778631) (lf 1035935127282958366) (lf 10268778631) (lf 10268778631)) (node (lf 131404458762415) (lf 9298167911833444024360) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794253) (lf 84672327663636) (lf 1794253) (lf 1794253)) (lf 206716307161144)) (node (node (lf 99516339658901) (lf 963877535123947578) (lf 99516339658901) (lf 99516339658901)) (node (lf 466967) (lf 8486403099391829803072) (lf 466967) (lf 466967)) (node (lf 14295802005) (lf 7674728336952530599984) (lf 14295802005) (lf 14295802005)) (lf 3211535)) (node (node (lf 103364630315148) (lf 1144046259834699888) (lf 103364630315148) (lf 103364630315148)) (node (lf 68723570810925) (lf 16577429564) (lf 68723570810925) (lf 68723570810925)) (lf 15369543845) (lf 3211591))) (node (node (node (lf 1597587) (lf 954870333587488792) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 8486511165991677591580) (lf 12416589993) (lf 12416589993)) (node (lf 11953940565910645915652) (lf 6936642381429482881036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 958547)) (node (node (lf 1206988891270258692) (lf 1080971124227833896) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 62126769446959) (lf 8855301941074556616748) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 7305757411287486660628) (lf 5436465223) (lf 5436465223)) (lf 8389615677)) (node (node (lf 14429642899) (lf 107215269593152) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 9372081023002843512934) (lf 2023591) (lf 2023591)) (lf 15101239497) (lf 3293467)) (node (node (lf 15235063971) (lf 8412426952121298173980) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138589) (lf 1112496871106445348) (lf 106115557138589) (lf 106115557138589)) (lf 131407143297191) (lf 3342673))) (node (node (node (lf 13221568645) (lf 878297595318222876) (lf 13221568645) (lf 13221568645)) (node (lf 4094009357) (lf 7379454321087469649950) (lf 4094009357) (lf 4094009357)) (node (lf 8486466157489704943750) (lf 7305703363693911605260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056371)) (node (node (lf 11879440521) (lf 1080971124496269356) (lf 11879440521) (lf 11879440521)) (node (lf 11879686313) (lf 1144008871808794668) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 103365099356196) (lf 1712209) (lf 1712209)) (lf 17114734817)) (node (node (lf 828746454143238280) (lf 1026937276360065108) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 9396215820) (lf 12416622745) (lf 12416622745)) (lf 191323345518676) (lf 3457327)) (node (node (lf 125906229436579) (lf 6420241642551826022428) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592287) (lf 1112519963803762768) (lf 4362592287) (lf 4362592287)) (lf 131956832010408) (lf 3391845))) (node (node (node (lf 11208302727) (lf 107212853674012) (lf 11208302727) (lf 11208302727)) (node (lf 103365905588388) (lf 7084324435803647606824) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912455614601) (lf 107761669537806) (lf 114912455614601) (lf 114912455614601)) (lf 16980549861)) (node (node (lf 1812127763) (lf 1144021519413788718) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 9298023803242437673012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 130855037943876) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 33537051025421) (lf 1080987068958376032) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 1071955127135223822) (lf 35738222026797) (lf 35738222026797)) (lf 6913040483) (lf 3522875)) (node (node (lf 6912548903) (lf 7895990175650529263644) (lf 6912548903) (lf 6912548903)) (node (lf 17114325167) (lf 6051198663690790535176) (lf 17114325167) (lf 17114325167)) (lf 69826438291503) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 10920724715757726105608) (lf 8855337961075482624028) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 680003) (lf 7231970428395444469768) (lf 680003) (lf 680003)) (lf 1657386792661942320)) (node (node (lf 110511187370117) (lf 1144021518340046878) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780697969049742) (lf 7379481350381815316524) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794255) (lf 90169885884436) (lf 1794255) (lf 1794255)) (lf 8523833403)) (node (node (lf 117110136348821) (lf 1080971125435793466) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515699) (lf 8855446071655795523656) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 7305793462074738245692) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 87421577519247) (lf 1144052856904466556) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899516968988) (lf 13289021510) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 61029808365639) (lf 3490121))) (node (node (node (lf 1409359877) (lf 1035935126880305176) (lf 1409359877) (lf 1409359877)) (node (lf 3959808045) (lf 9371954881531346681884) (lf 3959808045) (lf 3959808045)) (node (lf 8412670170696942895236) (lf 96766418878476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 811091)) (node (node (lf 1171471) (lf 878297596391964716) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 8265096202707324796972) (lf 62126769446953) (lf 62126769446953)) (node (lf 647239) (lf 7674737328758622568468) (lf 647239) (lf 647239)) (lf 16980598973)) (node (node (lf 1253401) (lf 954873085252239432) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 9127223304) (lf 4362543157) (lf 4362543157)) (lf 123159665344712) (lf 3227941)) (node (node (lf 29140078370853) (lf 9371657643955939688476) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472861) (lf 882803945067020336) (lf 139101174472861) (lf 139101174472861)) (lf 15504023721) (lf 3178845))) (node (node (node (lf 11074183301) (lf 900805696709787676) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 8486285987109820284958) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 7305793435686459179020) (lf 44535120453641) (lf 44535120453641)) (lf 9224480056518695862450)) (node (node (lf 14026907785) (lf 878300895061114926) (lf 14026907785) (lf 14026907785)) (node (lf 16174686377) (lf 7379562416274619760686) (lf 16174686377) (lf 16174686377)) (node (lf 1513271053890756686) (lf 130852890460196) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980517057)) (node (node (lf 1270046982634954770) (lf 1135023663659057236) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 864792845361676440) (lf 1112496869495832588) (lf 864792845361676440) (lf 864792845361676440)) (lf 1567320846488993820) (lf 3309873)) (node (node (lf 125906229502117) (lf 7379472334386467536924) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341883) (lf 6493884492663606050824) (lf 8523341883) (lf 8523341883)) (lf 8389533797) (lf 3457383))) (node (node (node (lf 13355835527) (lf 878294296917508126) (lf 13355835527) (lf 13355835527)) (node (lf 846773498580074636) (lf 8855211866882985787432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399365) (lf 7674584203072756809742) (lf 14027399365) (lf 14027399365)) (lf 16443547829)) (node (node (lf 14161240211) (lf 954870335466537012) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 9298023806540972556346) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 7231916400593078714404) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 1946329101) (lf 1035953271707844708) (lf 1946329101) (lf 1946329101)) (node (lf 33539064504349) (lf 1112497969544347668) (lf 33539064504349) (lf 33539064504349)) (lf 15504007331) (lf 3375425)) (node (node (lf 11342766215) (lf 9297942725255005323292) (lf 11342766215) (lf 11342766215)) (node (lf 35738222010417) (lf 84671522357256) (lf 35738222010417) (lf 35738222010417)) (lf 13503584177088541343790) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 7084387479601361141788) (lf 15503581351) (lf 15503581351)) (node (lf 1441187618913452080) (lf 107761266884616) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 9372026984762366017742)) (node (node (lf 40134926082057) (lf 878304192522305566) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154436111) (lf 9297996775047603634216) (lf 3154436111) (lf 3154436111)) (node (lf 13490495625) (lf 7231970431693979353102) (lf 13490495625) (lf 13490495625)) (lf 974951)) (node (node (lf 46731190542357) (lf 1080971125033140276) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 9298194943326812946490) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 7305793448880598712356) (lf 5704818709) (lf 5704818709)) (lf 3178765)) (node (node (lf 103914386186381) (lf 1080990367493259366) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 12013748250) (lf 35738221977645) (lf 35738221977645)) (lf 6778560549) (lf 3178821))) (node (node (node (lf 1204359) (lf 878287699444989976) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 954848890963263516) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 8781532959386884407304) (lf 1859779) (lf 1859779)) (lf 16175194289)) (node (node (lf 1155211) (lf 878307491728326696) (lf 1155211) (lf 1155211)) (node (lf 1071961176664227982) (lf 6862999537914772619308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925339) (lf 114359142055956) (lf 1925339) (lf 1925339)) (lf 17114816747)) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1080980466855444564) (lf 1564851) (lf 1564851)) (node (lf 1108003719927611542) (lf 8781587035567761784900) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408153)) (node (node (lf 104464276209806) (lf 864774699392434200) (lf 104464276209806) (lf 104464276209806)) (node (lf 103916399665325) (lf 13959618640) (lf 103916399665325) (lf 103916399665325)) (lf 13208400242012120989734) (lf 3293515))) (node (node (node (lf 4630618117) (lf 878288799225069596) (lf 4630618117) (lf 4630618117)) (node (lf 3288703013) (lf 9298194926834138529820) (lf 3288703013) (lf 3288703013)) (node (lf 98531217785703672605851654) (lf 130851279847436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007251)) (node (node (lf 10671480967) (lf 954857688331354156) (lf 10671480967) (lf 10671480967)) (node (lf 11879702701) (lf 9371900847131911159852) (lf 11879702701) (lf 11879702701)) (node (lf 7449731087) (lf 108861986488346) (lf 7449731087) (lf 7449731087)) (lf 17114816751)) (node (node (lf 1261038683667202056) (lf 1035937878545055816) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4362543129) (lf 1112496869227397128) (lf 4362543129) (lf 4362543129)) (lf 123159531028632) (lf 3457321)) (node (node (lf 88255274414894044227608610) (lf 7379454319987958022172) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7084401006900703232156) (lf 936856486645727300) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16175112361) (lf 3342685))) (node (node (node (lf 1543577607) (lf 1008892087766876188) (lf 1543577607) (lf 1543577607)) (node (lf 4094009381) (lf 8855337962174994251806) (lf 4094009381) (lf 4094009381)) (node (lf 1477224663142137864) (lf 8781587004781436207116) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8121131061)) (node (node (lf 936845489046913160) (lf 963877534318641198) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 417827) (lf 1135002771931463726) (lf 417827) (lf 417827)) (node (lf 16174948553) (lf 130853695766576) (lf 16174948553) (lf 16174948553)) (lf 139654889996480)) (node (node (lf 8043492070650799079562) (lf 1080981571400237142) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 9530433550) (lf 855787295844221082) (lf 855787295844221082)) (lf 1576329145255379022) (lf 3473717)) (node (node (lf 8412490009117514285188) (lf 8855211860285916020764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 78074452492296) (lf 12953575599) (lf 12953575599)) (lf 200119438671916) (lf 3260781)))) (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 8855274910680699322396) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559225) (lf 6493992579054663139336) (lf 12953559225) (lf 12953559225)) (lf 9372026984762097385646)) (node (node (lf 79791760605869319544422404) (lf 963877533244899358) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318524477583) (lf 9298059825442386935848) (lf 97318524477583) (lf 97318524477583)) (node (lf 22146564162) (lf 8781532962685419290638) (lf 22146564162) (lf 22146564162)) (lf 2023639)) (node (node (lf 83418980840616371656237060) (lf 878307492936286266) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 7822320312737077985344) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 8781587017975575740452) (lf 14295916693) (lf 14295916693)) (lf 3293453)) (node (node (lf 103364630364308) (lf 131950724448368) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723839311917) (lf 12013928496) (lf 68723839311917) (lf 68723839311917)) (lf 125909316706469) (lf 3293509))) (node (node (node (lf 1335435) (lf 878304192119652376) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 963856090218020892) (lf 11879653541) (lf 11879653541)) (node (lf 11953940565910847266882) (lf 7674485122781442850828) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16174948529)) (node (node (lf 147336437276676) (lf 1008913530189774888) (lf 147336437276676) (lf 147336437276676)) (node (lf 62125695688749) (lf 7822257251347178405932) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432133) (lf 7674584206371291693076) (lf 14027432133) (lf 14027432133)) (lf 9372081034554964132026)) (node (node (lf 10671562903) (lf 1026927930309902400) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 9372081013107238862932) (lf 1564823) (lf 1564823)) (lf 15101255881) (lf 3162395)) (node (node (lf 6644080675) (lf 7822131141761518780444) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021037) (lf 15972884590) (lf 139100906021037) (lf 139100906021037)) (lf 16040911015) (lf 3244369))) (node (node (node (lf 9463472261) (lf 774704902311346204) (lf 9463472261) (lf 9463472261)) (node (lf 4094009381) (lf 1134992876326813724) (lf 4094009381) (lf 4094009381)) (node (lf 7896134315035445444742) (lf 7674584201973245181964) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023635)) (node (node (lf 9597722761) (lf 1026927928967725100) (lf 9597722761) (lf 9597722761)) (node (lf 132504104607919) (lf 1008900882584829996) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714439) (lf 7674638252865355120666) (lf 16040714439) (lf 16040714439)) (lf 17114833137)) (node (node (lf 10268876937) (lf 1135017070347386952) (lf 10268876937) (lf 10268876937)) (node (lf 8120639513) (lf 1112503466297262088) (lf 8120639513) (lf 8120639513)) (lf 6510256157) (lf 3244331)) (node (node (lf 99517145063587) (lf 8855193845887406506012) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 1112519962998456388) (lf 1564735) (lf 1564735)) (lf 131956832239784) (lf 3514795))) (node (node (node (lf 4764917767) (lf 1080949681804935196) (lf 4764917767) (lf 4764917767)) (node (lf 97318390243469) (lf 9298239963929923944478) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 90169483231246) (lf 110514274869385) (lf 110514274869385)) (lf 7852564565)) (node (node (lf 1204243) (lf 1080971124630487086) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 9297996781644673400884) (lf 1466515) (lf 1466515)) (node (lf 5704933395) (lf 130854501072956) (lf 5704933395) (lf 5704933395)) (lf 3162371)) (node (node (lf 1286173) (lf 1026943873429831776) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 882803942785318926) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 794705) (lf 3359035)) (node (node (lf 1368103) (lf 6862972507520915324956) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 7674485120582419595272) (lf 12819325087) (lf 12819325087)) (lf 69826572574823) (lf 3211631)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 31339370061833) (lf 8855301932278463594524) (lf 31339370061833) (lf 31339370061833)) (node (lf 1597507) (lf 7231916385199915925512) (lf 1597507) (lf 1597507)) (lf 7584210993)) (node (node (lf 92919001325703) (lf 1080971123556745246) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221903) (lf 9298194933431208296488) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925325) (lf 6493947549655459119124) (lf 1925325) (lf 1925325)) (lf 2056315)) (node (node (lf 117108525703317) (lf 1008913531397734458) (lf 117108525703317) (lf 117108525703317)) (node (lf 516135) (lf 8855337980866691924032) (lf 516135) (lf 516135)) (node (lf 16443416725) (lf 8781532981377116962864) (lf 16443416725) (lf 16443416725)) (lf 3244303)) (node (node (lf 1302559) (lf 138551552344184) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 13154803780) (lf 68723570810909) (lf 68723570810909)) (lf 134705543946405) (lf 3227975))) (node (node (node (lf 1597603) (lf 963877532842246168) (lf 1597603) (lf 1597603)) (node (lf 11879653513) (lf 8855446047466539712540) (lf 11879653513) (lf 11879653513)) (node (lf 125908377182341) (lf 84671790792716) (lf 125908377182341) (lf 125908377182341)) (lf 1007715)) (node (node (lf 11611119757) (lf 107213658980392) (lf 11611119757) (lf 11611119757)) (node (lf 35737416605737) (lf 9298023798844391161900) (lf 35737416605737) (lf 35737416605737)) (node (lf 663631) (lf 8781496937186935144468) (lf 663631) (lf 663631)) (lf 1024117)) (node (node (lf 14429708439) (lf 1135014321366990912) (lf 14429708439) (lf 14429708439)) (node (lf 2023575) (lf 1135039055815180400) (lf 2023575) (lf 2023575)) (lf 15101239449) (lf 3326235)) (node (node (lf 15235080355) (lf 8855148809891132719132) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472885) (lf 1112497970618089508) (lf 139101174472885) (lf 139101174472885)) (lf 9076870067985174806694) (lf 3391829))) (node (node (node (lf 10000375941) (lf 878300893853155356) (lf 10000375941) (lf 10000375941)) (node (lf 499757) (lf 7895981169550786134046) (lf 499757) (lf 499757)) (node (lf 1646665) (lf 7674638245168773726220) (lf 1646665) (lf 1646665)) (lf 1859795)) (node (node (lf 14026924169) (lf 107213927415852) (lf 14026924169) (lf 14026924169)) (node (lf 12953460909) (lf 9372080991117006307372) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 107763145932836) (lf 62128917192777) (lf 62128917192777)) (lf 17114734785)) (node (node (lf 1269787) (lf 1035944475614822484) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 16577036300) (lf 12953526441) (lf 12953526441)) (lf 191321466372124) (lf 3178801)) (node (node (lf 99517413531813) (lf 6641602571436743295004) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 5239505895649074839560) (lf 8523358271) (lf 8523358271)) (lf 131956697792680) (lf 3457381))) (node (node (node (lf 13355786375) (lf 1134992877333479452) (lf 13355786375) (lf 13355786375)) (node (lf 96768634421388) (lf 7379472340983537303592) (lf 96768634421388) (lf 96768634421388)) (node (lf 1646791) (lf 108861181181966) (lf 1646791) (lf 1646791)) (lf 16980549845)) (node (node (lf 82814444134824463330082835) (lf 878304193998700596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 8855337974269622157364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 114362497499206) (lf 14698602707) (lf 14698602707)) (lf 3326211)) (node (node (lf 1946378253) (lf 123158389522528) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026781) (lf 12013699092) (lf 35738222026781) (lf 35738222026781)) (lf 13060754226330580041762) (lf 3244349)) (node (node (lf 6912598055) (lf 8264925057125391384604) (lf 6912598055) (lf 6912598055)) (node (lf 17114325151) (lf 6493920521460625080328) (lf 17114325151) (lf 17114325151)) (lf 69826438094895) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 9298059818845317169180) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 811075) (lf 7305757404690416893960) (lf 811075) (lf 811075)) (lf 1974511)) (node (node (lf 11342651529) (lf 878296496611885096) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176731410598) (lf 7822203208151649861676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925327) (lf 96766955749396) (lf 1925327) (lf 1925327)) (lf 17114833147)) (node (node (lf 6641530511650192507012) (lf 107214866939962) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564857) (lf 1080973869785677896) (lf 1564857) (lf 1564857)) (node (lf 5839052823) (lf 8781532987974186729532) (lf 5839052823) (lf 5839052823)) (lf 3391763)) (node (node (lf 105014032031887) (lf 7379481339386699038744) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 13288529990) (lf 106115557187765) (lf 106115557187765)) (lf 56631493189671) (lf 3162443))) (node (node (node (lf 2483101701) (lf 1080971123154092056) (lf 2483101701) (lf 2483101701)) (node (lf 163830319906850) (lf 8855464061865049227292) (lf 163830319906850) (lf 163830319906850)) (node (lf 8412670172895966150788) (lf 103363488743436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 111830139851395718072385586)) (node (node (lf 1216014782356905990) (lf 878300894926897196) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11215908654132681343016) (lf 8486457131592242069548) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731143) (lf 90170288537626) (lf 7449731143) (lf 7449731143)) (lf 16980549821)) (node (node (lf 1261021641035644936) (lf 963880284506996808) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3825639465) (lf 12013600776) (lf 3825639465) (lf 3825639465)) (lf 1008923978503880856) (lf 3309861)) (node (node (lf 55528357437477) (lf 6346436651858344083484) (lf 55528357437477) (lf 55528357437477)) (node (lf 103915996946589) (lf 1112496871911751728) (lf 103915996946589) (lf 103915996946589)) (lf 16175128777) (lf 3195229))) (node (node (node (lf 13221666949) (lf 900827138327379996) (lf 13221666949) (lf 13221666949)) (node (lf 3288703013) (lf 8855220868584682405918) (lf 3288703013) (lf 3288703013)) (node (lf 44535120437257) (lf 7674728317161321299980) (lf 44535120437257) (lf 44535120437257)) (lf 2007157)) (node (node (lf 14027202701) (lf 878304193596047406) (lf 14027202701) (lf 14027202701)) (node (lf 16174817457) (lf 8412616113201252728878) (lf 16174817457) (lf 16174817457)) (node (lf 14027432137) (lf 103365904662576) (lf 14027432137) (lf 14027432137)) (lf 16980385985)) (node (node (lf 102815008792731) (lf 1135023667417153620) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1112497969007476748) (lf 1531963) (lf 1531963)) (lf 8523620439) (lf 3326257)) (node (node (lf 125905692565637) (lf 7822194192156302082076) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228243487) (lf 7231754255613330292744) (lf 4228243487) (lf 4228243487)) (lf 7584129069) (lf 3539303))) (node (node (node (lf 13355901063) (lf 878296495940796446) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 7379481348182792060968) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 7231916388498450808846) (lf 14027399365) (lf 14027399365)) (lf 16443416757)) (node (node (lf 7748434236364146507923) (lf 963877534721294388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 8855337977568157040698) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933445) (lf 7305703376888051138596) (lf 5704933445) (lf 5704933445)) (lf 3178761)) (node (node (lf 4093878293) (lf 1080989267981631588) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860085) (lf 936847138716516372) (lf 68723570860085) (lf 68723570860085)) (lf 8634112179769926238370) (lf 3408193)) (node (node (lf 15503532199) (lf 9371729701549977747484) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779568176) (lf 7305604282303086018568) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 140203907735783) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 15503515783) (lf 7822257242551085383708) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 108860778528776) (lf 106115691421873) (lf 106115691421873)) (lf 9372026984762366017710)) (node (node (lf 9740061028098481635332) (lf 878307491057238046) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4228243471) (lf 7379562412976084877352) (lf 4228243471) (lf 4228243471)) (node (lf 1712329) (lf 8781496933888400261134) (lf 1712329) (lf 1712329)) (lf 974935)) (node (node (lf 46732801155093) (lf 107214464286772) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 9298239979323086733370) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 7674728330355460833316) (lf 64327135043605) (lf 64327135043605)) (lf 3195149)) (node (node (lf 103914386137229) (lf 126456924405862) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 10335739930) (lf 35738221977629) (lf 35738221977629)) (lf 13134604253569890156580) (lf 3195205))) (node (node (node (lf 1335431) (lf 878296495538143256) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 9298113862040845713436) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 8781541966586139164680) (lf 1613893) (lf 1613893)) (lf 132507191877809)) (node (node (lf 1171595) (lf 900827139132686376) (lf 1171595) (lf 1171595)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 1794187) (lf 130851816718356) (lf 1794187) (lf 1794187)) (lf 17114816731)) (node (node (lf 1677910035) (lf 954870336271843392) (lf 1677910035) (lf 1677910035)) (node (lf 1466535) (lf 9298239993616737894484) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 8781587036667273412678) (lf 15101255893) (lf 15101255893)) (lf 3424537)) (node (node (lf 104464276177038) (lf 6198817663272125448220) (lf 104464276177038) (lf 104464276177038)) (node (lf 103916399665309) (lf 16577593424) (lf 103916399665309) (lf 103916399665309)) (lf 16040911075) (lf 3342667))) (node (node (node (lf 2483200005) (lf 756690508633669660) (lf 2483200005) (lf 2483200005)) (node (lf 4094042157) (lf 1080949680529866780) (lf 4094042157) (lf 4094042157)) (node (lf 98531217821735768159698950) (lf 6493992581253686394892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007219)) (node (node (lf 11745222791) (lf 954870334929666092) (lf 11745222791) (lf 11745222791)) (node (lf 106114751783081) (lf 963864886311043116) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027448519) (lf 114359544709146) (lf 14027448519) (lf 14027448519)) (lf 17114816703)) (node (node (lf 10268893333) (lf 1080973874818842696) (lf 10268893333) (lf 10268893333)) (node (lf 8120705081) (lf 891811141637423112) (lf 8120705081) (lf 8120705081)) (lf 14698569883) (lf 3522857)) (node (node (lf 88255274378863047984037892) (lf 7822176177757792567324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697964) (lf 1112503470323793988) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15369576617) (lf 3162463))) (node (node (node (lf 2617319431) (lf 1008913529384468508) (lf 2617319431) (lf 2617319431)) (node (lf 3020201997) (lf 8855392005370522796062) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614661) (lf 81373390077966) (lf 114912455614661) (lf 114912455614661)) (lf 8389566565)) (node (node (lf 114361021612172) (lf 1008913530592428078) (lf 114361021612172) (lf 114361021612172)) (node (lf 1482931) (lf 9372080992216517935150) (lf 1482931) (lf 1482931)) (node (lf 16175079633) (lf 107764756545596) (lf 16175079633) (lf 16175079633)) (lf 1144052859925168320)) (node (node (lf 8043618172539944263818) (lf 117660831383638) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 16577052686) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1576312651909808158) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 774704905868115996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 6051171642093026263048) (lf 12953575583) (lf 12953575583)) (lf 200119438573612) (lf 3309933)))) (node (node (node (node (lf 548871) (lf 3473785) (lf 548871) (lf 548871)) (node (lf 31339370061861) (lf 837755300651417628) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953559217) (lf 6936714436824497684488) (lf 12953559217) (lf 12953559217)) (lf 9372022478413690945710)) (node (node (lf 9740205152083657170950) (lf 1008913529518686238) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403519221927) (lf 8265096200508301541416) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695949) (lf 7674737325460087685134) (lf 1695949) (lf 1695949)) (lf 206716307161204)) (node (node (lf 99516071190675) (lf 900827140340645946) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 8265042170506912530496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 7231970450385677025328) (lf 117112149942421) (lf 117112149942421)) (lf 3326221)) (node (node (lf 103364630364300) (lf 131954482544752) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723839311901) (lf 16577331248) (lf 68723839311901) (lf 68723839311901)) (lf 16443547845) (lf 3342661))) (node (node (node (lf 1597579) (lf 878307490654584856) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 9371909845535072895004) (lf 12416524453) (lf 12416524453)) (node (lf 11953868501719538221060) (lf 5682263784414951669772) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1007733)) (node (node (lf 147337511018500) (lf 1026927928699289640) (lf 147337511018500) (lf 147337511018500)) (node (lf 35737416622121) (lf 9297996777246626889772) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432077) (lf 7231916391796985692180) (lf 14027432077) (lf 14027432077)) (lf 2072701)) (node (node (lf 14429659287) (lf 1035935129564659776) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 9298185957018279116896) (lf 2023615) (lf 2023615)) (lf 15101255833) (lf 3195163)) (node (node (lf 811043) (lf 7895918118056491204636) (lf 811043) (lf 811043)) (node (lf 139100906021021) (lf 882795691481915428) (lf 139100906021021) (lf 139100906021021)) (lf 15503777959) (lf 3260753))) (node (node (node (lf 10000343173) (lf 878296495806578716) (lf 10000343173) (lf 10000343173)) (node (lf 3020201997) (lf 1144000075715772444) (lf 3020201997) (lf 3020201997)) (node (lf 8486430125394151096454) (lf 8781388846397831544844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056419)) (node (node (lf 11879440525) (lf 1035935128222482476) (lf 11879440525) (lf 11879440525)) (node (lf 16174686383) (lf 9298167914032467279916) (lf 16174686383) (lf 16174686383)) (node (lf 13893165199) (lf 7674728324857902694426) (lf 13893165199) (lf 13893165199)) (lf 17114833121)) (node (node (lf 12416393365) (lf 1144024269602144328) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 9395658764) (lf 12953526453) (lf 12953526453)) (lf 8389402653) (lf 3309867)) (node (node (lf 99517413499043) (lf 9297915703657241051164) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592315) (lf 936857586157355078) (lf 4362592315) (lf 4362592315)) (lf 1080990369708572840) (lf 3342691))) (node (node (node (lf 9597689991) (lf 1080971123422527516) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 9372080983420424912926) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399367) (lf 96766553096206) (lf 14027399367) (lf 14027399367)) (lf 7852564533)) (node (node (lf 1543675923) (lf 107214061633582) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 7379562419573154644020) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 108864805060676) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 15944730714125) (lf 1035951072684589152) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 936826793187762190) (lf 1548349) (lf 1548349)) (lf 1843409) (lf 3391803)) (node (node (lf 2751782947) (lf 7084333436405832597532) (lf 2751782947) (lf 2751782947)) (node (lf 17114325179) (lf 8781289765007005958152) (lf 17114325179) (lf 17114325179)) (lf 62129856897071) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89462576903014139050622984) (lf 7822320292945868685340) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 565315) (lf 7674638242969750470664) (lf 565315) (lf 565315)) (lf 62129856716849)) (node (node (lf 110511187370119) (lf 107212987891742) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 9372080988917983051816) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679499) (lf 6936669407425293664276) (lf 1679499) (lf 1679499)) (lf 8523849851)) (node (node (lf 99516071190661) (lf 1026927929907249210) (lf 99516071190661) (lf 99516071190661)) (node (lf 516119) (lf 900825486644019264) (lf 516119) (lf 516119)) (node (lf 134704470204565) (lf 8781541988576371720240) (lf 134704470204565) (lf 134704470204565)) (lf 3260687)) (node (node (lf 2080595991) (lf 139651063988344) (lf 2080595991) (lf 2080595991)) (node (lf 68723570745373) (lf 16577495108) (lf 68723570745373) (lf 68723570745373)) (lf 1099004218327990436) (lf 3375433))) (node (node (node (lf 7158066364012550996100) (lf 1008913529116033048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524425) (lf 1008892086491807772) (lf 12416524425) (lf 12416524425)) (node (lf 7822338331541218279556) (lf 6936669403027247153164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007699)) (node (node (lf 13758734477) (lf 1135014319756378152) (lf 13758734477) (lf 13758734477)) (node (lf 62125695672361) (lf 8855337969871575646252) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449747535) (lf 7305793440084505690132) (lf 7449747535) (lf 7449747535)) (lf 8389566525)) (node (node (lf 14429642887) (lf 1144021520621748288) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 9372081028500401651824) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 14295834777) (lf 3178789)) (node (node (lf 1017911383462019235) (lf 711654511084814364) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557073053) (lf 936847139790258212) (lf 106115557073053) (lf 106115557073053)) (lf 16175128805) (lf 3359063))) (node (node (node (lf 11074117765) (lf 878304192388087836) (lf 11074117765) (lf 11074117765)) (node (lf 368653) (lf 774706005379743774) (lf 368653) (lf 368653)) (node (lf 44535120453701) (lf 7231970430594467725324) (lf 44535120453701) (lf 44535120453701)) (lf 1859763)) (node (node (lf 14027202703) (lf 1135014320024813612) (lf 14027202703) (lf 14027202703)) (node (lf 16174686381) (lf 7379508373079091216430) (lf 16174686381) (lf 16174686381)) (node (lf 1513262256791076936) (lf 108862657576996) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17114603713)) (node (node (lf 32437673631771) (lf 1080980471888609364) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 1112479277309526028) (lf 12953526425) (lf 12953526425)) (lf 191323345518620) (lf 3211569)) (node (node (lf 125905692598437) (lf 6862963500321660567580) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341807) (lf 76974940848136) (lf 4228341807) (lf 4228341807)) (lf 16040943843) (lf 3359079))) (node (node (node (lf 10134610055) (lf 1135014318951071772) (lf 10134610055) (lf 10134610055)) (node (lf 103365905588364) (lf 7822194198753371848744) (lf 103365905588364) (lf 103365905588364)) (node (lf 13490512009) (lf 114358739402766) (lf 13490512009) (lf 13490512009)) (lf 16980549813)) (node (node (lf 10403094675) (lf 878307492533633076) (lf 10403094675) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 9298059832039456702516) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 130855172161606) (lf 14430134419) (lf 14430134419)) (lf 3514795)) (node (node (lf 4093878299) (lf 1135030264486920288) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311931) (lf 16577101844) (lf 68723839311931) (lf 68723839311931)) (lf 15504023779) (lf 3309885)) (node (node (lf 11342766243) (lf 8412499009715336232988) (lf 11342766243) (lf 11342766243)) (node (lf 9371810785588751483038) (lf 7231790284410349322248) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 13503584177088541540430) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218129416) (lf 9371846795140289593372) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1614019) (lf 8781496930589865377800) (lf 1614019) (lf 1614019)) (lf 16175194321)) (node (node (lf 13490135177) (lf 878297596123529256) (lf 13490135177) (lf 13490135177)) (node (lf 1071953480082833550) (lf 8264925065921484406828) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695883) (lf 103364025614356) (lf 1695883) (lf 1695883)) (lf 16980599019)) (node (node (lf 7822122132367603810436) (lf 1135009370007896122) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515687) (lf 9298239987019668127816) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 7674737350748855124028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227925)) (node (node (lf 855771350710796430) (lf 810731503863889944) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187757) (lf 16577511494) (lf 106115557187757) (lf 106115557187757)) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 4630585349) (lf 107212585238552) (lf 4630585349) (lf 4630585349)) (node (lf 163831125229612) (lf 1026906485001322524) (lf 163831125229612) (lf 163831125229612)) (node (lf 1630279) (lf 107761535320076) (lf 1630279) (lf 1630279)) (lf 2023669)) (node (node (lf 1216014783430647814) (lf 878304193461829676) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11216124826914795126824) (lf 8855392013067104190508) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5302181903) (lf 96767358402586) (lf 5302181903) (lf 5302181903)) (lf 139105000128700)) (node (node (lf 1261038683667218452) (lf 1008916274136809539) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3825639449) (lf 9127780360) (lf 3825639449) (lf 3825639449)) (lf 123159665344664) (lf 3326245)) (node (node (lf 55528894308389) (lf 6420223628153316507676) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 1112519961656279088) (lf 139100905971885) (lf 139100905971885)) (lf 16175128745) (lf 3244381))) (node (node (node (lf 13221798021) (lf 954848892238331932) (lf 13221798021) (lf 13221798021)) (node (lf 4094042157) (lf 9297942726354516951070) (lf 4094042157) (lf 4094042157)) (node (lf 1477224663142154308) (lf 8781532961585907662860) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 8389599349)) (node (node (lf 14027202697) (lf 878307492130979886) (lf 14027202697) (lf 14027202697)) (node (lf 8855301943827497320616) (lf 8855337970971087274030) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101206733) (lf 107763951239216) (lf 15101206733) (lf 15101206733)) (lf 16175079617)) (node (node (lf 102814874558611) (lf 1144030866671910996) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124059) (lf 1112503466565697548) (lf 4094124059) (lf 4094124059)) (lf 6510272543) (lf 3375413)) (node (node (lf 125906229436549) (lf 8264916049926136627228) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341871) (lf 7305541231908302716936) (lf 8523341871) (lf 8523341871)) (lf 8389533741) (lf 3178861))) (node (node (node (lf 13356032135) (lf 783713201077731358) (lf 13356032135) (lf 13356032135)) (node (lf 3288719375) (lf 9297942731852075089960) (lf 3288719375) (lf 3288719375)) (node (lf 114912455598217) (lf 7305703364793423233038) (lf 114912455598217) (lf 114912455598217)) (lf 1135041811574325428)) (node (node (lf 1220629) (lf 1008913530995081268) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 9298059835337991585850) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933397) (lf 7674638258362913259556) (lf 5704933397) (lf 5704933397)) (lf 3211529)) (node (node (lf 4093878285) (lf 125357412778084) (lf 4093878285) (lf 4093878285)) (node (lf 33539064438813) (lf 1112503467102568468) (lf 33539064438813) (lf 33539064438813)) (lf 1876069) (lf 3440961)) (node (node (lf 11745419427) (lf 6862999529118679597084) (lf 11745419427) (lf 11745419427)) (node (lf 1441187619047702584) (lf 90169080578056) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132507192058031) (lf 3473779))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 8264979100320919928860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575613) (lf 114358336749576) (lf 12953575613) (lf 12953575613)) (lf 8855513644349823500462)) (node (node (lf 9740205143286557491204) (lf 900827138461597726) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468943) (lf 8265042157312772997160) (lf 7449468943) (lf 7449468943)) (node (lf 14027399305) (lf 7305793436785970806798) (lf 14027399305) (lf 14027399305)) (lf 2089207)) (node (node (lf 46732801187861) (lf 1135014320561684532) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 1135009369001230394) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 8781532974780047196196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244301)) (node (node (lf 846763051944411276) (lf 1135033563021803622) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311925) (lf 16577151002) (lf 68723839311925) (lf 68723839311925)) (lf 15369789637) (lf 3227973))) (node (node (node (lf 1597575) (lf 878297595049787416) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 9371900838335818137628) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042054213) (lf 78074720927756) (lf 55531042054213) (lf 55531042054213)) (lf 1974481)) (node (node (lf 1269899) (lf 954870334661230632) (lf 1269899) (lf 1269899)) (node (lf 26941189365801) (lf 9297969755648862617644) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925259) (lf 6936714443421567451156) (lf 1925259) (lf 1925259)) (lf 17114816699)) (node (node (lf 2080579607) (lf 963877535526600768) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 9372026969911710318676) (lf 1466519) (lf 1466519)) (lf 14430150857) (lf 3473689)) (node (node (lf 1335331) (lf 6346391615862070296604) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 15972810803) (lf 139100906021045) (lf 139100906021045)) (lf 15504007367) (lf 3178833))) (node (node (node (lf 4630683653) (lf 878294296783290396) (lf 4630683653) (lf 4630683653)) (node (lf 3288702989) (lf 9298239962830412316700) (lf 3288702989) (lf 3288702989)) (node (lf 127008023044231) (lf 6936714439023520940044) (lf 127008023044231) (lf 127008023044231)) (lf 2056439)) (node (node (lf 11745353871) (lf 963877534184423468) (lf 11745353871) (lf 11745353871)) (node (lf 11879702697) (lf 9371909854331165917228) (lf 11879702697) (lf 11879702697)) (node (lf 16040730831) (lf 130852219371546) (lf 16040730831) (lf 16040730831)) (lf 17114718399)) (node (node (lf 10268893321) (lf 109959216431171) (lf 10268893321) (lf 10268893321)) (node (lf 3825541145) (lf 1112497968739041288) (lf 3825541145) (lf 3825541145)) (lf 16846119067) (lf 3162411)) (node (node (lf 88255274414894044026257412) (lf 7895963154052764991516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697948) (lf 1071964470836232243) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16174882985) (lf 3211615))) (node (node (node (lf 4764803079) (lf 1026927927893983260) (lf 4764803079) (lf 4764803079)) (node (lf 4094009357) (lf 9298113863140357341214) (lf 4094009357) (lf 4094009357)) (node (lf 13490512069) (lf 6493920524759159963662) (lf 13490512069) (lf 13490512069)) (lf 8389566549)) (node (node (lf 114361021612168) (lf 1026927929101942830) (lf 114361021612168) (lf 114361021612168)) (node (lf 1532083) (lf 7084387492795500675124) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906966728) (lf 108864268189756) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 139654084690112)) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 738668407637180430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1576329145255313438) (lf 3408183)) (node (node (lf 8412526040113556504708) (lf 9297933718055750565916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 6936615357632695353352) (lf 17114341567) (lf 17114341567)) (lf 1639378441600794668) (lf 3342701)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 9297996768450533867548) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526449) (lf 7231862342004387381256) (lf 12953526449) (lf 12953526449)) (lf 1974385)) (node (node (lf 9740205152083657170948) (lf 1026927928028200990) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015240155279) (lf 9298113868637915480104) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679555) (lf 8781587005880947834894) (lf 1679555) (lf 1679555)) (lf 1693419988264583224)) (node (node (lf 117108525670547) (lf 954870335869190202) (lf 117108525670547) (lf 117108525670547)) (node (lf 516153) (lf 8412616123096857378880) (lf 516153) (lf 516153)) (node (lf 16443416773) (lf 7305793455477668479024) (lf 16443416773) (lf 16443416773)) (lf 3162383)) (node (node (lf 846763051944411276) (lf 1135039060579942512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 33538661785629) (lf 12617932860) (lf 33538661785629) (lf 33538661785629)) (lf 16443547813) (lf 3162439))) (node (node (node (lf 1335443) (lf 900827138058944536) (lf 1335443) (lf 1335443)) (node (lf 11342749833) (lf 8412724189696705167388) (lf 11342749833) (lf 11342749833)) (node (lf 11953940559313576148996) (lf 81373255860236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 958563)) (node (node (lf 147337511141389) (lf 1035935127954047016) (lf 147337511141389) (lf 147337511141389)) (node (lf 62125695688745) (lf 7379562415175108132908) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758931085) (lf 8781442893991406600212) (lf 13758931085) (lf 13758931085)) (lf 1024123)) (node (node (lf 10671546515) (lf 1080971125838446656) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 1135033558257041510) (lf 1368215) (lf 1368215)) (lf 14430052505) (lf 3277083)) (node (node (lf 11208532131) (lf 8264852999531353325596) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 882803944261713956) (lf 106115557138605) (lf 106115557138605)) (lf 131407143526599) (lf 3293521))) (node (node (node (lf 11074084997) (lf 783712106397941788) (lf 11074084997) (lf 11074084997)) (node (lf 368677) (lf 9372080982320913285148) (lf 368677) (lf 368677)) (node (lf 8486466154191170060422) (lf 7231916387398939181068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056403)) (node (node (lf 14026924173) (lf 1080958476085649452) (lf 14026924173) (lf 14026924173)) (node (lf 106114751766697) (lf 1080958476622889004) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040714383) (lf 96768029491236) (lf 16040714383) (lf 16040714383)) (lf 17114833089)) (node (node (lf 12416393353) (lf 1008922877850550356) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 12013633548) (lf 12416622761) (lf 12416622761)) (lf 8389304349) (lf 3326251)) (node (node (lf 125905692565667) (lf 9371702679952213475356) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362592303) (lf 1112503470458011718) (lf 4362592303) (lf 4362592303)) (lf 126459139653800) (lf 3375461))) (node (node (node (lf 10134560903) (lf 85771236081692) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 6420241649148895789096) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 103363622961166) (lf 14027399367) (lf 14027399367)) (lf 7852433461)) (node (node (lf 1812111379) (lf 1135014320159031342) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 8412580087702768582708) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698586323) (lf 114362363281476) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 1946378261) (lf 1080987063388209219) (lf 1946378261) (lf 1946378261)) (node (lf 35738222026805) (lf 936847138313863182) (lf 35738222026805) (lf 35738222026805)) (lf 1859683) (lf 3440955)) (node (node (lf 3154452519) (lf 7379481341585722294300) (lf 3154452519) (lf 3154452519)) (node (lf 12819226783) (lf 81372987424776) (lf 12819226783) (lf 12819226783)) (lf 69826572574767) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145828) (lf 8265042150715703230492) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 581699) (lf 8781442887394336833544) (lf 581699) (lf 581699)) (lf 7583965233)) (node (node (lf 10268778629) (lf 1135014319085289502) (lf 10268778629) (lf 10268778629)) (node (lf 131404458745999) (lf 7084333445201925619756) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695939) (lf 7674539170375017906196) (lf 1695939) (lf 1695939)) (lf 8389615675)) (node (node (lf 117110136316053) (lf 1035935129162006586) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123072213014) (lf 9298059838636526469184) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098995421161226388) (lf 8781587024572645507120) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293455)) (node (node (lf 2080595983) (lf 1144052853146370172) (lf 2080595983) (lf 2080595983)) (node (lf 95509714816837451367415836) (lf 13288128563) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1892455) (lf 3408201))) (node (node (node (lf 872488965) (lf 1026927927625547800) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 9298167905236374257692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412634141899923931268) (lf 90169349013516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1007667)) (node (node (lf 7527046286980775231620) (lf 1144021519011135528) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 9298059827641410191404) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465167) (lf 7674728321559367811092) (lf 5436465167) (lf 5436465167)) (lf 1024061)) (node (node (lf 7895918115861830975622) (lf 954873081494143048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 1144052852273938552) (lf 1515577) (lf 1515577)) (lf 15101141145) (lf 3195173)) (node (node (lf 1351717) (lf 9297870667660967264284) (lf 1351717) (lf 1351717)) (node (lf 139101174472877) (lf 1112503468176310308) (lf 139101174472877) (lf 139101174472877)) (lf 15504023753) (lf 3424599))) (node (node (node (lf 13221601413) (lf 878307490923020316) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350181) (lf 9371720695450234617886) (lf 33538393350181) (lf 33538393350181)) (node (lf 40136939708425) (lf 7305757406889440149516) (lf 40136939708425) (lf 40136939708425)) (lf 1728691)) (node (node (lf 11879424137) (lf 1144021519279570988) (lf 11879424137) (lf 11879424137)) (node (lf 12953460905) (lf 9297996778346138517550) (lf 12953460905) (lf 12953460905)) (node (lf 1513271052884099144) (lf 114360215797796) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980517089)) (node (node (lf 1270031589472165906) (lf 116561319755860) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12416524441) (lf 1112485874379390988) (lf 12416524441) (lf 12416524441)) (lf 191323345420316) (lf 3244337)) (node (node (lf 125906229469349) (lf 7084324429206577840156) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341791) (lf 6051162634893771505672) (lf 4228341791) (lf 4228341791)) (lf 16846282987) (lf 3424615))) (node (node (node (lf 11208351879) (lf 1144021518205829148) (lf 11208351879) (lf 11208351879)) (node (lf 103365704188044) (lf 8264916056523206393896) (lf 103365704188044) (lf 103365704188044)) (node (lf 13490512009) (lf 130851414065166) (lf 13490512009) (lf 13490512009)) (lf 16443547861)) (node (node (lf 10403111059) (lf 900827139937992756) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 7379562422871689527354) (lf 103916265447589) (lf 103916265447589)) (node (lf 8043744303020015894674) (lf 130855843250256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3547567)) (node (node (lf 33537050976269) (lf 1144037463741677664) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 846775146168942612) (lf 33539064504365) (lf 33539064504365)) (lf 15369789603) (lf 3350935)) (node (node (lf 11745435815) (lf 8855220867485170778140) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 7674512142180183867400) (lf 1581121) (lf 1581121)) (lf 13503521126143398363182) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 8265096193911231774748) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 7305793433487435923464) (lf 1630403) (lf 1630403)) (lf 16175194289)) (node (node (lf 13490266249) (lf 878300894658461736) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176731410574) (lf 8855220876281263800364) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794243) (lf 107762072190996) (lf 1794243) (lf 1794243)) (lf 16980599003)) (node (node (lf 7822230218758660702340) (lf 1135014320964337722) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 8412724220483030745172) (lf 1515671) (lf 1515671)) (node (lf 14430134471) (lf 7674737355146901635140) (lf 14430134471) (lf 14430134471)) (lf 3277077)) (node (node (lf 87421510402190) (lf 9297969744653746339864) (lf 87421510402190) (lf 87421510402190)) (node (lf 106115557187741) (lf 13959299123) (lf 106115557187741) (lf 106115557187741)) (lf 13208400242012121219110) (lf 3244363))) (node (node (node (lf 1409392645) (lf 1135014318682636312) (lf 1409392645) (lf 1409392645)) (node (lf 163831125213218) (lf 9298185919634883772444) (lf 163831125213218) (lf 163831125213218)) (node (lf 56630687899719) (lf 108861046964236) (lf 56630687899719) (lf 56630687899719)) (lf 2056437)) (node (node (lf 1216014783430770703) (lf 878307491996762156) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11216124835161333678124) (lf 954857687056285740) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 909391) (lf 103364428267546) (lf 909391) (lf 909391)) (lf 2089087)) (node (node (lf 10330428896601853558792) (lf 1008916280780783688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639541) (lf 16577003528) (lf 8120639541) (lf 8120639541)) (lf 117661972889752) (lf 3375401)) (node (node (lf 55528894341157) (lf 6862945485923151052828) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 891820490371940420) (lf 139100905971869) (lf 139100905971869)) (lf 15503794345) (lf 3277149))) (node (node (node (lf 1105927) (lf 954870333855924252) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 9371729702649489375262) (lf 3288702989) (lf 3288702989)) (node (lf 12101424440460528091144) (lf 7674737324360576057356) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 8121131109)) (node (node (lf 96766553849992) (lf 900827139535339566) (lf 96766553849992) (lf 96766553849992)) (node (lf 434227) (lf 900815591039369262) (lf 434227) (lf 434227)) (node (lf 16174948557) (lf 108863462883376) (lf 16174948557) (lf 16174948557)) (lf 139654890127584)) (node (node (lf 102815008776339) (lf 1008923977362178134) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 9529876494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8523620383) (lf 3391797)) (node (node (lf 6641602578041397330052) (lf 8412490002516081475612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341855) (lf 7674476113383164837896) (lf 8523341855) (lf 8523341855)) (lf 8389435437) (lf 3195245))) (node (node (node (lf 7305658333200028598407) (lf 878297595452440606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449485359) (lf 7084360464600666636328) (lf 7449485359) (lf 7449485359)) (node (lf 1646789) (lf 7674638246268285353998) (lf 1646789) (lf 1646789)) (lf 991351)) (node (node (lf 46730922074131) (lf 1026927929504596020) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702859460773) (lf 8855392020763685584954) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 7231970443788607258660) (lf 46734814781461) (lf 46734814781461)) (lf 3227913)) (node (node (lf 86322065875085) (lf 1135032463510175844) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 1112519959777230868) (lf 68723570860077) (lf 68723570860077)) (lf 6778806341) (lf 3522881)) (node (node (lf 15503515811) (lf 7084360458003596869660) (lf 15503515811) (lf 15503515811)) (node (lf 1441187619047702576) (lf 96766150443016) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 140203907735727) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p31533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c404868c9cff174c2e885750b6539f620e84ab086939ee61d8e7982e632fa73bc6fd0e0b205438247ed883a017421b47bf8f7e1fb43c44e5d8d6e178a3a3ce5d0e8d39d636382970c110d9e17383eb06cd39ce0be8175186539c644d88bf055a22e2737c2e706cd39b6176811e9a3b12e468e480b8b2207923ebc80b0fad1d6e3bb875a9cd713b432c47fb8ff618ea734c159001e08fa733c05302fe03d40904e65804a078a731c6dd13c5347668e8ce68fbf154c71c87a8811f1f7c40a87a8811b023c000808c9cbf189c2558e5e9cc30cac2084e5f88f2139a6e5c6271b951c76401871c9cbb204c3c147b790161eda72dc1f705350d9617383649cb3186c36f4e57895239562eb85d50cb1347635b8d1c9c6f029471b4e53883a014424084369ca312cc25f8d249c9f09242f14e478966391a726c0310951392e09c811c9c93190432686bc9c8f13046464e458d420d92721c4230cb1347668e84c118e539061aa84109c670bec08f4e2f9ae21f72712c8151c651eee40a87bb0aa934762598d1d019e33ca68ec4b31c4a315c68e825f1c5e034c60d4e3f89f2155a386c7770e1938f630d86c30c1138ee3a388130ea538e640a87ba9c6f032471ac06d01d138ce3ef85e29c63107425780570b2210da717c0371c3938b601b80ac9c57124c24685a91c53187c3034e27806e0222712ce17187d1cbe3f6872e9c4701440504e218d721aec32c4e1f80e611ac2264e1d9c2202b270dc5110239385e35b8e169c33186c3744e1784ce05f42f18d45015d38563f287c09c270bac17480349c2335142f141c1841e0702707c5a908d21132706c6e90bfe1b8a3acc7c90eb137660218dd8829308d40a480a09c1707c469347e58f921f92704c4af016d381e02e84389c0b014424084389c071a5434085ef0d813806172811106a20c226ffc1a91a851c3e043870f10261bea6fec173187137ee1268df9815a37de38687770f4b1e942454df5815a37ce26a8df18e1a1ddc3d84dbd815a1c1c04486ff90061bfa40ccdbd103137be40a87de9bdb368c1794de9822606226c5c0a3014a027406f449d9bd2362c31384950146127405284e7090e037a1afc2e102aa0d7a6f5c2e106bd37a62b68d8a9bcf026c06f4de58ef2206e40d88189bc7065c0ab4de19bae02b23c2c8150f09377e30e84e69bbb055c6edc72b0e053766055842d1baf1c343bb878c9bab1e4c40187129ba7353405d476190161d826e8c10505e51dae40d876a8d2319fc3484dcf87de0a626cac17317f1364e1f18dce8347068c17947f98ff20bca5ebcbd71b26365422b824f1a11373e0fb82c50531373624e84951b9712142734da585be198c33f833f1b4937261f885ff03ee0a8a6e3c3f10c0d35560a5811e8057085c18b8d550e7d006601580191b520c2c1d781e29b8b07bc6dd42f385be0bca3d9c8170f65370e61f8c3d08aa31026e0c16f198136fe6d8813e8e530b941d9834d0cea0c2237ac67f0e521bd4407868e9b7b206c4024db78cfe36da6ddc3491b5b19fc6d64db99b56086a3a1c7f70e8536de402868e9b6b1df4404c80b101136ce0a08db19b32203a186c2e5061936be2ff829c86c7029c17383629b5b086c3478dab8e861fdc4064da985ca0d341844da7869219fc16f86630372369634782f103471d7c403419f833e0cac0d14c9582de30ca3bfc17319291bde37b877e8e4b1c940a0436387c20d8a3ecc7f70fb11fe6391813c8df31be43fc863a8e471d7c3914da38ef61d7e40b875e8ecb1be43b283169b431df43a0c80b0e811f5640d87d48e4b1c94405877c8feb1fdc3fa4d9f8ca20cd26cec347043605043a187f70e4d363634d86588043008400c8d8c9b3719e41854b4588aa2d126ccc6f50e51365e17386870d4e19626cac0a304aa316a6c9c0a308b6116412a8c58853f1a0c2b8829e860f0b94183430b85ca0c2a6c8c14b0141363e12a8c449b1b12240504d8b814a028c0724d898376085a6c3c7d510361cfa3dac81b0f692f5e0518d87049a2f5a6c3cbdf17b611545ee4bd7814609545eb429f887e168214ec29d06520a7a6c2c1af040d1c7e3f6871e9b070b9c1b2864706690c1617283049b030b9c350836894ff0d1419f8a7e9aff0b9c1b14d7d8ce61af26bdc3cf08020c5c6aa87789af3103c20483349aef12fc2598c8e9aeb1f843c3c8030f0d34ee02b8d3a889b107c22647518fee1d426b9c04104b202b415e8705102a1d526b8c8130e8d1bbe05687070dde1e1c2174d6f815e35b62aa8d6b8e1235a63f687be9acf10542c1842e8e9b10542c18049085d1bc6378874c9acb012420a842f038e358e3c5873b8f921cea6b0c3ef06691d2640a87489abf0a0405e4d5d817a351e6a387489a8701046a180ac9ab7019c0444d5984fe08ea3c7c8130f1d355e30985e09aab206c3b24d53806600942d4844c9aa31d1c40987029a9f01a405e4d4d8e06352e409870e8e57204c3954d498e5a351e40a87109a8b1f943e4870a9a870714383873990061ce26a0c311062a0ff269fc68903f60cd269ec4cf019134ee25784369a730f442004d378d0e180469ac2030b652bbe19f834515dd34ce291812d0a8534c605981909a5f0b44696c0b304f134ae19c82df037e0e0c17842318462088c19a4d2986720dbc1fd4d278ae2167a346c67f0d19267619c83431339) (ReplayFast.packedGroup 6 0x1a127c9c2871a9d3e46197829a9f1f11cc7054de387d6059a396c7110e5a378a78dc0471e353e366b4848a9f173b3c6a38d4e9f13119c21a4f8783fe15e40da4f858b06355a7c1c4771c153e060c98ec09d1308947444f7f829e051c19a4f7d897e1bca7bdc35106113de6213892a9eef0a5414b83348d5312a40b386a906c93dd621a84370b0e3c027b9c2ed038d3dc60e880348ee308242e9463b8ee218ea7b7c5690a8538ce0a68e329c6f0a5c71b4f6b882a1c347b54f6d80ea01dc19a4f6b89721e922c9c05d0922151c2a2859308753a2e0cd8e8a9ed3059c0cd87809b0f07c46c387d09ecb3d940504f678a2210d27b2c23301c93d8e76180ba8c1b18242da860c9ec305340a283349aa3095411f8d51015d36460268d909ebf01f419a4f5d817635340554f5b8bda17827acc3eb0f013d5e03080869eab3d1c0554f539d863b42705c4cb1c153d4613e8eec9e9f375c7644f4d8b5a113a12cc25901593cee0218f3a9e4f10547934f4b8982065c05f4f49815a3d1e6eb842e9e8b1c140564f43823604747a0c67b060d3cfe077816d1bc53cf6221827b0b2e181a79dcf2101593ce61268ecf83523b3a79bc2471e6b37dc7164e1b80b6386a799c02f03c53ace2618eb29bab110c6ea8d4e9e6309641078e2d1cee389a797c24701593cb62a286589e5737dc0554f2987d21e02792cf2501553c9e0bc85031bb13c9638386ff010d3c8e1268e2d0e06352c75a4f219a4e1c0a694c70b0e061bc46a58d289e3f01040d480b11e3b35446ac4f1b8a0610b278cc8170e221c140574f1788fe34ea779cef301793c560588f098e1a3c22789c70301613c4625c84429e1f114c21b4f0d8dd21b9c34d86c89e170fb435386c89e13105425f87a49e0f13047584eb589863ad2782c6ad0aad3b462618ed09e0710543b34f018a12143c32c4eff8f1a3bf638680aa9df701442888ee29df3015c25784690b2210da77bc05302413bd6077816f02ad3aee20a87670e223aea779cd4704753bc633b85169ddf19dc2ca4eed835208ea775c0611db93ba632985949dcf16a42244ee58de61e0a771c48108693b8603980349dbf14a42254edd849209f476d871101793b6e3a4827d0ece004c11d4015835200543d24eab9d5610ba76cc11d0cf207641a883069d4709f46ae8ea29daf08ec3a787a49dab1bcc3ee4ed3882a1e92768c0611abd15ee0d8857a9d9f0a1c11d4ecd899a01e413d80c88a1b143432c4ecb82f200fc05845938b16164c32c4ec98a0610c2763c5970b913b163f785f69d871d9c3884ec181ea058a75fc03701553af626585a90c0d3aee03080ba9d73097c7164eb78996112a2bdc5890b4a15ea753c0611d4d3ad60308eb3850e02f2758c06101793abe266807901913a8e13e823c9d3b08bc0504e999a960a0405e800d0de53a5e35383ed06c939d61408d4e9c8b065c6f18009017538f614085f89c1f11cc2264e0b8b5211326eec0790eed372e00580c09a67105c3794d29817a002c11d4d279a96205e13e8d4e902b09f405e4813806e3a72377c0430ddd200e3458d32900300fc6ee47ff89623a623fec4b11d2d00661a680188ff7105475147f7899e39d23f4c56d1b951f4e2eb8e3c829301340a447d18d06382a347c6831a4d168634185a08b471a0c2d1459f8d06167a216c415085910c620a843088571054215442f882a10ba342c67f0d1d1476342851c8d831a043604445882e1112221c41708850bc616f82f085eb0b7c17a4441882e11023e5c3cd1a511e061738e448eef132c70747718f021dc23a2c7810e8900563bb80148e9f1ddc3a7473d8eee1cf2399c7770e651c663bb87188ecf20543b34737902a1cda3ccc7cb0f311f363fb87d28f93205c3fd40f3902e03ca3e2c8170fa11db640b876c8eeb1f243ba46ed90061bb23c9c8030f251bce40986f28dd7204c37547a390261fa23d0c8130f8918ee400863a8f3f1ffc31d479d8ffa18ea2b9c7cd0ae5122e3d0848a8f371e7c24547678f3a122a38dc7a309151bce3cd848a862f1d9c18b40f38e3603ca00ac6f300291bb637680148dd71bac00a4d4f897a353a756c051086d381620e8e049c13028c7044e0387ba380a703c41d1c0d29fe1a48a7e82cb029c0b24161814e05820b3c0a702cd05a6053816888a3107c2284449883e112269ec0a51a79032605280c8933b0d144ce436b85ce0daa1b4c2e706d11b2634386c882c7029c0b144f7884213da05bc0a3016d10d620e843481f70bac07d430985ca0c2269ac6891a6916ce34485b29a5719b4695444f883e113a225c41f089515ee211857a8877107421d4439883a10e221bc41d086d06d617481b49aa7132c6a945238d16148a69dc41d1a7537760b680ef1bba02c2755c7850df93aa611581e29d4f065c05d47ef8f921fba752c5870b1a1962751c04304ca160c3774e9f80de3a7a750c25501593a7e03883349d3b389c043802b868e00aa6c3cd87042d3a6e6ba85e09d3300dc74c47018eee1c0274cce970f521c140554e9788b2135a74ac6b70aa93a4e0338e2683d312142a041e1845a0cd200ec1e9003a0782746c4b91d193a4633886bc9d1f0d341aa811a9d1b12cc6794e8b83320cd2728c4b91ca13a2611a833482e331040b88cc49d0f20143464769862e1e043b4472d902a1cb2742c17519893a0e1a984109d03)) (q (ReplayFast.packedGroup 6 0x206c80f50df8d2e37aa86ec3e906d5374e6e98ebea0831de4803c81b0d813f560228fd49baf010c8038dd71f4d403632e900c9bb741046ed80aea1b70d3c33c81d7061543668288df1015d435e2378e0aa1ab08bc06f4f3d897a3cf26d4c67b023236a2869cd790dc1021637f8084831f029c051818ea1a3003405e4f19848e3c6212cc2bd06820afa0abc1a91ab103c6020825880cb03c4093815680c7018c03250cf80f200d217bc2f7045a077a7e3ced105023f1a82fc8151a96417a396c0ef0e593a9e2608ea6a19b09f4865c8151f8f3f1c15e50c980aa09bc05b50c786ae08da398c06708b21cc2862c1930a321592861c32f046d1cc639887fca1830d4418250bf894200d2732c0171cc942f625d9090a17717dc3f8c74f0fe142e62628471216f01cc22650b5896e018426b87319fa202220acc01102b20d7439890b38de208fa0acc35d02ea0562858c34f060942be17e81dea15b01e470550ab8e0a42a63d490a4a14f40d47ee50a58ad612cc26c50a38966135a850c0510871427e19f82f49c231adc708476985c20f5c3b4509d83e216862b885a09c53133c1498e288b5f133c03c85af0899426e25a861109b13936053854706c239323f6c4ab0fd9426625a84d69e7b01a46a5878f1e7a02f2734c25306ba122c38d872f0de239a2771c04b095e3b8a84bc2490c2e136484ac08f0bc1424e01e845b085942460338442a11f190428b50118ada189c3744efd8ada150a6b5c4ab08ca10d23e1c5551dfa1f0a188cd6b015d050e19e90108277050c188813a9e9b01f47a64f5f80f63d7a846c4af0869422e01f80ab1be24142844c09b06ae054221dc0570875121e24390878296150a842c8030a71420e0338457010d01960328764a10308ac00e507f842e41f66d58684a0f702cc13a502385ea1d7c40390228f5b1eb426a4df39be602aa83cc079099a112a773c4cb1dcd41de16b85d2a0eb13942e9507385b6174a838c7c5100d39367268166a0df12d430a84d6a07312f481c506d896e1352835c6610d0941a61c4838f06fa2b9a551caa31c1e274c1b789d69c1f2a8c1b9837915492aa603c8e0e9547275455183851551419e8338ab3154e0dbc5565067a0ce2aa41bd8aa4a0cf0dd41c38aa2a0b3045c82c5065808602b2831c4b701791c3e030870f0179418630d85d29def0b941758ef6a0bf1e9c26b4e458e56352c2608e4497bb01840348bdc9eab010c7aa505d826200d282dc5a50c0d416633d830a8c6f206c34083dd205218dc3b24da1879e0ab40f78da09af70ab40f78d7a9f2b198c7ca505790121fca82ac4890a81414e0218de10859414625884d6a09f1a243438602a09b0184044504b80f61132824c05902351bbe20a86ee9e971cb47a54ddf898e377a823c4b50de5411630b84d89ba701846e9504384be184c2f1504182e6055a81fc1791fba35ae6b58552a07b12cc3b3503b80d2110a708ce11016140e60348440a06f1adc2ab47338e661f0a81acdf109b1204e01b80611d6202ec713808707b6049c15381ef10253f7601f8fdca067019c2205031808602aa817c415008605e47954da186823682816c65f0d1907f601a8e1303fa0cd26d0c21b1b4210020a0c1270281358632886470406358234fc69d0d3e12a2815c0c7034940a61ee86c0a04f005c01281e6847b09fc11e502588aa1352811c6630d09408634c8deaa03f1a54360501d8cce0d0c1c38dd08deb198437a813ca0370f4c1fe501987a20ff280bc4ab1d5940561df8e00a02719847f45011820a04f21b3c15b06cd403e1e8900d868a1a146da83fca017185c3fe4f63896e135c3d880bc9b0f065c7b14d678e0e1c143c38d671b0e10ba804c041200f09940564fed9f9a1ff27efcce91fbe3fb4600500584d602da801c3f30d9135366a68f92a00309547fe4fff80d202ea7fec043082a37e27f6c4b31fda339a7fdc7a71ff310543794ff59dca3c6a7f6c4531fda3fd27fbc6f30fba178a7fac03d085e10546b387671b0e1ea430887fc9b0f019c37e8791010e022422183471b0d3fce28c85690a791d8e3a187629fe3378c7604fef9e363fb63c387ab1fb53fae2be85970412172a7f4c6850a2b36d41fd450d8a2a14327f3c17f1d813f7e7ef8ce909663f9469987a69fcb114c7ed4fe3891635a42a84fe182e602aa7efc47f1a313f760bc80aa9fb715ac26a4fd98aba11023d8c7190f613f5e37987a69fab03bc00a4fd39f9e1cf639e87e69fa31c043d840f381e60c5a6ffc24d1bfd3f3e0d481c49f9b1e4c3d54fcb8bc235140564fc99be202b27e3cd4b0ea53f1613e8d4b1ae2357c7e1c00b1f31395e20f8e568e8f01243a38d669f83008c0504fbf863e0c6c0d24ea3849212f47514fbd8b2e12fc3098fb89f771e0c7254ed980ae3b627cec6791f393ee613f8ec59d8a1c6a7dbc00b01113ed625c86f29cdf1a847374ed584b63b527d9c57d1a753b5676a8f849ac7358c0e24fb189761d9a7d7c70101113eb62ba86589f57014c2578f9a9f53092476a85e09f4f01242c184309f4b01a425e80ba9f4714842254e4b807a10b404384f91c953e8678187109f3f0cbc0d24ed981ea399c76c8e089f3b07641834f9b88fe3d9a7c4c5111f11395e2658e56817f0a0405f4f99849208ea7cbc27d04753d660b38f5902c53e0e0398f829abf130c6af4f95867e) (ReplayFast.packedGroup 6 0x9bc8f051e384fe091415f51e1830a0bf4090802f03cd1bae07f86eaa3bf12d48eecfd709ad476e2c78e54a3b344043ecc7d91019475e30b91b6955313345544db789621d9a5aec7d51b6d2d5620a900b09623f5a0afc15f16ba032c5aa51d59ff6135a8cec26f03c52d6e37c880496af1af43704b5582be3ee45ab916b16b612c430b915b0f521e143a68b551bde1a248ce857d045e474e24485ce82bf032c0af51d18c2646da8e7d1a90f151d1e3a390a2a39b46ac3c5415f82be310274ec04f09123a720afc0cb02bd3e461958f90a3970f941da8410a3930e1c6d251c7834e08ea07bc0f7006947166d58218a38736ac34851c18b9e46fe2cb9174a37b05ac2a951bb84f6428a8dcc4891b21057e0af8c38a31b06040b3512b8962185c895415f8c2e057c8bcc4b122573fec8ad4c45891244aa0afcc45187d04be097815e988b032c62250a3849e3bb2622d0a31f7245e4622874d1f0646328dbc0490b06096c74d5179899a01b423b844d0b2e3e0c8518fb9231a1d348bc8c4ca147032c85151b582ea39a2215c4f90855428e8518c38a3670fa414d4ecd83263b328d8c02f03bd428e30b8fb923621ebc85151b18c2e1f9420f916f009e11d4266806d089a112c12485e30d5a08bc2d680a10a5a3dfc8d7d1af1d5e0f941f986e2a35f0fc41f186e2968f2d1c5a58457179d2d1e22d8455168d45ae266916a96bb032c5ae51ada3561e2c7644fd384b63f4c8ce51ab8b0646a612d87e5231e46728d3c25d1cb9467612485e0a31f1bc439d8fcf055e3bb28c6cc390f161f946218f85186d3ee67dc918f231a46728d2cfcf0e7b1cf42f24ff78c263fda8d1c4b92327464c7d451a183521bcc39a81c6a33f003c084519d99e6115c603519b852e0a547bf4e2f84b638ba8cccf7f0a85464e12d81a90de6464a76ac4151da9465e026814b01ea060408e5195844a16ac2e851938e6a3b5c1578fce9c6f133c71b41e1844207828c8c0f702d138be717917c9c6f032c1178e36a31f3ee48b1918d81963ee42128dc29c6f01b402780a1045e01b471b8295231316ac6c24e37829e3dfc7458e369f733ee48c4517f84fe09248bf4e2f9c5e3bb28c4d18919c1462e7be87dca31346242299181899a46028c4c453215a33da8c3c0f502fe04728c2c1850241460e07a81812091460603c844d0b2e45e28bfceed1c5e3e128bcc27f0c26105425f8ec49f7345e47dc517d8b06096c2f04fb988b62ffc22d8453215a133403c844d0b2e105460484b50c2e3ee28bdc27f217635628bcc0cb1872114c2668079089a165c85686170196105462184b51f7145de81e87a8a2eb09fc2fb415f87d6057c0d0517382fe443255ecac90a4a2af28b8c7a30ea545be052806d009e384a8b6c17902e632427b8c1dd1ee13cce00d8f329cf30b9417481e69ce702a47398e78a29306448a4818ca2d71a24345807908a132760be8179193945a60be8ceaa2cf3f2426b51659e3632828b1c45b08aa30128b0c68908a1457e25d90329ed303d47b48ec0811b04e4104808ca2bb0bac1738166a2b7115426b515988aa41428abc56d09cd455607a818100b20bf40904f2d8a8e3cb28a9c043085e1e348a8c70d1e5d453e85580f0a29b40d4055514b803e00cc0ef514981ea05a28a3c679060d451634581330669450e1e2815b0791450634485ca8e731ce40e350f385fa00726b1c0491ac538461338e109af70d046bd4d878982361a809c34520253dd623f8f749db7092476d46fd84861bf2834c2b921e5376e0b98dda9c1f41a470746f586961bd2807c65d201d3b6676c843a9d4701a4751513f89661c6a78fc2471e3d38f63098e3c838300ec0e0415980260562874c65f0d0940ae1f7902a8ae7106c2b94ec9808e3b22873c33f21d140ee25e903aa13f198c84f4f9b80b63e6a810c3d920413e2602d8f889d373a6c2174da9876236a2846c3b321cd416602b908c887712bc21d501586a241622eac675202915ee2ea857aa27b12242e9513b825606927ffc3e305413f667ff8fd920d944e630985f6a26f1f742f24fbb8df63eea89ac7870f563f6a899c7a91fb5371e6e38602a15f01648574f4f80863d3c7ee51318ad613626ecc4151bb13d9e02d8f66a25f140c7d34e0980ae3822756c46b1d59405e23e901685c712bc72941c185c60b7c0e0512d896211648484f8584b63e12895cf7f014144a60218f2ea24f1314225476f90121dba892c4550e993f0e3d38d4b0f521d2413e8fc31029448e7d887a8a2431ce43a5511f821a00d27edc4b31fb5447603c8f8e9c871084721511b88fe38c288cc57d212d445e84a87fca22b1e743e68584a22711e469d5111896a184426b447b88f616443f6510f8a4a11227d7c4171f691eb62a984b31ad21eb26b1cd63085d3d4626080ba8dfb1bf43a48f508c173ebc3c6460587563ca224dc60b0936181274ac56b208e1ee474a510d81ea0582885c197197d442633682f2a20f029c0518e7b9ce639ea882c67b022e3dea0c7c111031d440e0f985ed0d1d006633d81170031440632f90ff86921a1287ec34b20d543ee1a48690a1f31df44048690a1ef0d143484725824e0d0c3929018a1eb04a409e50f3868243c63318fe8a1df197434250ed83de085a875c66905e543a633182f0a1cf0d34872c675060d061e0888186a1c731bc1ae8c68a1c3))) (q (q (ReplayFast.packedGroup 6 0x11543d487a70f561e143c786ff085e44b47f580889fdf30bc22a84bb1fdd3d6e7ad8cd701a22ff461b925d88b2095490ac03724293d6e7ad92a124f649726fcc4bb082e37e294bc47f0b9949ee01d824f08b2184488891170e621e9c2be82090f1e44b42cb847f24f54976620925d18824a5c65152a5901240b2950c0d117aa034495052a39c421ba2950c41704ca2fbc8e08eca9f6f1ab43d4909b0ad2103431486e89eb73d6c2b98c3d08b2327c8998fdc9eb7034460147718afa1dc22b9d2a10ae603540688c1108ae495c0668c4a8ae703542b94bdf81ea46322b9d2a1019a12ec0688f5b0092105c5ef82651f6d06ae0d58572a5434a8406a8d04a543035406680d1184200ec62d8265253f46ac056529d8b2e08242e84f5b88ae1d343c1878f2122093c3a6878b0fca160c7ad8746a53709948c0529984ca4a5e8d58ecaa3f318a48fc52958692085a949c41d00a2384a85dd0bb1dd94a46127825518914a3e45d81bd11954a36133826519fd4a2e17781c69953010401f8ca8a513023c91a5287849e3f3a8f5c04923d54a16027924ca50712242e852818f0e10c23bfc17d0efd49fe6cd83c4a4fb04ac0d0400f801e071a93dc6290b9948fe344863d0c9248fa93cc1bd1b49367e3238d9ea4ef0e1c4f35035a06a02b293ad2191cfd49ce7938ca2a24f3c9c5fb42278776047a10fc227043e0cd2238c07308e2449a938cf8319ed40962589024a4df07f41008334a4db0b443fd526b820610b2934c1731c89492e262924aa4cf13143f4526589f23bf62428efca4c705f4637525b808602b438287a90e061e3c6a5925b20d904961198d6681e7049407952618296460a92fc477089549761268cd6a4b740e42ae8fa4a4b30f9c3044d6780e646e2146c28d1acd484e1759212a4af023412a86ef0afa08cc314913ca4ab06047605253881a1ba2919c043246549466a7827b2001493617282e903bd486634485d09acf0a4419a408d84aa1bbc2be808d04561fec6b350538afa1fee2429218811b1fec6b38255008602b438386ff090a414c27c86ef0afa02328ffc2e523fd492e23784e6a3573ebc3814d679ace494460350018c5249326b3d251054a010c8008cf304aa46ac2f48d66a35749448008cf304aa46ac67b51f58c52172a800d251249647d425f90008ff71fec5fe525180860954900518980ee4622927c6290ba5493620682dca49702a40704f3584aa3cd25abc63d0c8e1a1c5ab52498b2a1722789cf7d02fa3c4a923c46d089949165e68457169141fe1a4907ea39b160c8e65243865216ca8c0d1811d95490611592228e3f09a416e410b8f121c7c085523f8b2a173a7bdc6791ef5122e2458d690aad48f6039844ea4771a1c24d504985fa412485752399c5a39dc7ab50f384d243ca7a4c57d1e9148be34386e6a44318a426585a9245e412c9108230a46f18442f152358c221782913c255244d48ce2619231850e34a2917c629244548b637386e924571a6c1f886c89e5b3cb40b4522989821bca694cd290159489e0218415096e37e2708c17d1c21489690f86710ba5488e2d485d0a4430a44363849aa43f174c2e885750b2948760a685130a85486e34086830be9486631385d2a3070bf48c1408d8c4e15b40464fcb8c223f2a90ac611096a459a8e0cf7d0e05359e05684b91acd46ae02184151f6f3edc0564ffd82963a720afcffd02be338281bc503206d0e861f083a10f013ede7db87029ed7010c7b58f2e9a17115c74946eb8dd6021a0afc15f1a1602a40744e3380b238ca8cdc57d1e9d460638387871d91342e7fe8d0b223a33dc23a9180a2a3355c71bd1510fcd342e7fe815f008633cc6858f2f19ee12ec309848904be1c2c3f287ef1aae3e142be8cd7045e4702685cffd02be01b45d28ba11a16466c69e80431e5e1c2c0a58ca309122e945d0825f032620046628e372356335a8f9d1a90e1506c621181b10069342e0af806d1ffa3a748f9825f00863cbc38587e5242a355c8d48d0aa42b010c79792150e0547ce0368e9d00863cbc3858703082a485437984b9235247ca90bc5230a7d48562c18faf1a11484e172811ea4232ed45db8e88a41f0954056920da08e1c0a905c6710b294826348920790321b02902d0ab1e5d480e25a85f69ffb3ff40af408d8a8602342e94ffd84aa12cc7fe4fc99f924142900c0ad22671c1489951ff869a0cd28fec22f0ba547ee117906093b306244ec51f98afa174a8fbc35d047947be3098f1b1aea469a181c5130606047a399d1ef0e663bd270ace150bcd47be281816f0aa5475630b91d4a3db152421651e98b063ea28f0c7670fd5475625991d49dcb3b943a651359fae3f6a7dcd1351e353a361f1829a82bf3ee40af91ed23de3a3467051cd885e35d42f24e8d980e47348fd8ca323c233a435b825d007a10548fb87dd0df6469c2f286130afa33dc88e8cf31d1a019c3b387910886165c8f451e1807a47e48f051fb9e3647e63c191f7882a3df47d78cf7223a33ca8fad11d19ed47ce88e8d08a39b00f466b91cd0e99412601790489f6f12ec3794d63807a1d342c1825b041e1e346b187011f6d4786217842d0afa13e48f051f184ba1adc7fb51ef82be03a28f4d1e9011147b67dc8ffaa3d718442c1824f1d353fee2598ffb1fb547a6104861b0b95479e20a8f7ca3cb1f4c32c51e180aa) (ReplayFast.packedGroup 6 0x280e1788763043127fe19e810505e927f65518e0f140627f41b889fe94070e0c1bb8a02986b016417e81e6986330c40b78c34a597095491952c985660fea098c4f5026203ea802c05520093d460308f50a58f095c5e14fed9fda44b2962c705096e3a840038766a40301041329200a58701e4266844ca52f11cc91152938f5e4262945c2472465417e25b806120bd433e05282e905d6107c867528581a2057a909c0630ef140e681c855d09a938ee71d82bc9fd70c9c29144338ad640fa12bc25708660a9426880e908660a942688feb02be45bc5c951bb8de246ea8b7c0a52525445e15292bea117201c3424feb89a210cc152825701c93ee636486de9c6b38d469e4e13807a3faa171c90306de246212bc2e3156e095c21980cb17262e647098b609e73352c3d3861722b5384e22a80691c2538be13e8e2e9c27185c13e8f629b6f00f439842e384ae10cc15284d101ce057c5c9425785d20b9402b825705c609bc2c881e685c7095c02b8e131b6e3ce41718b889e730b9417581850122046a77bcd4721450b8e7098db700da2adc21982e316e62e645b08045102e46a438b4db7971210cc15284d11c262cec107803b0c2e1cc479c4b8f8c2e1cc2500c7a9082e36da12bcb8f08660a9470984d104ae2e2430b8a0116763bdc79ccb9900f2039a77bc25d0c2e015c17482e705ca445c805857d0f521ebc69d81e51bde1d6410485c70bc60b041c3837515d12806219841d22de2d8455b8b99096e205c6a587a709ae114c71842e38afa0b8a12bc433171e095c15283230632104435b86510c8a0b9c17286bd20ce0b940598a0116e6144477b4a0185de05ec5004f258afa394a55bc0a3156d384e051841d00ae384a770c51120b1389e0d48af5808a4a2a55bc04b1dc1267e3d3909a90170c8c19382e705d614ee0d28160886710cc5c5853b10162e4c06b8b3b08b6267c7dc8b72933f014c4058b9301ae2cec22d82e705ca267c1368185081a0f0a4cfc0a30ca21914192832705ce0b945c786bd0d6e267c709807f08e62bf457a837706f22adc0598a1a933f0b9c1728907123e0de41bb887501662352405c41d0146015c7098325064e035c03f84671a7615f482c84f9095e3e245b980d7064e0c640a88b3b101638240b5899f1c4e17941278e311711389e3f18d690ad615624cfc2e705ca1ab435b8b8f081a0f12405c0390ca21914172824104da09ac5c786bd17121adc17791a5133e020c57a453b88662e2c5a7853b1726389c028823310162e2480487030e161f941328f250afa48d45d48f831f5e2e62792c23324f5202e17482e51015389e2198df389a203826b3c24d1c5914ee5a7853b255a2cea29dc53b17122d3c5b0925708aa2e647c182331ace2ea45b9817920621c2c3788f388a772d3c5b087ff08b6115459d8b990a763e0c1209233175114ee114928488672e2c0688b3b08662e4c22d853b0fff495c5a7453b819a2e2a219c0cd01a22cec17282eb169e00dc219801700be01e45cc84590a762dcc2888f25242514ee22c84b102f2422c75f860f0e061c1c3c786ff08fe110c94e8e2688672d3c20e80d11676029418c82e9064e0bac01a805b02a22dcc0bc8ebf0e061c1c3c786ff25862e6425884590ffe44b48198e931be6183c2cb8519041215a423f9297086614ea961cb4f01a22cec20e80a505d20bac01a805b16e605e475f87050f5244745d492c18ad6426a792c121027205ac7924bbf968a2d0422c8bbe968b116c5a247b7903e1edc28e5135882e12cc22c91349be700fc6f94ee185d20bac20f8ee0a57f1344074529380da4a4a95ec6690d2e1df43bc87610ed60bcc6f580fd2577054c0c44d459a8a48d295cc00d208d4ab622d9256a5431f743dc85e10aa615f427c8438a31b03d41b0918ca3830b34757519b881a1b828b1c6790cb1448e12785e09e9f160c7a74fef88a647e2147ce8b066a0a3c0644f139af23c32046c0cd01a23c4c5ea8c07011a448c068843d1fde300c9548bfd04ca105c95092b09fdf03447f7512381a23c4c60080d11e262f54603808d087a18447f78c03256216445fe80411c213fbe8b192569e2747046208f13011a12ec20b8fef255230dc01d8767208e1e4439a8629225a165c9564fef9876105c7f786b723353c4e8918f129bf300dc6fc4f1399de115c92b8c40885715f4215425184a23c4a95bc45524ad4ad62c892b0a567184488b52b180b6144423f8438a55f18441299116a5570164134822b05fa4aaa956c05b0a2211fc21c85d10afa082494351c1806e105c8e08ea0a557048401790aea55308ac2c890f2a54f201c34652a18afa462c91a52819f621ea2939c57d1e2d3ec620b8fb0a4bb1164601519ba31648da5fbc47f20b10236066808c8ae71ab436f408d811a3104046857324ba49cc5fb5127a5021c1a5fbc0d117ee449c229919b254149ce92e808d08ae49ca92ec573011a034492e91eb18414a86115924ea4bb15cc115808d19de1644950808d0ae61644651822b04aa12ec76587030f1e42442cb91f49fdf094c61d408d811a3fbc92e408da4ba1154068808ca543114c927527b88fe493a92ed25d01a22f54891c459082e448c888525d8ae6034492e8c0323d708ac7adc6291e4f164423f85d28ae73d6c2b98cd7186e11547938c988ae73d6c21285731eb611548f54feb80ce)) (q (ReplayFast.packedGroup 6 0x4abc66345798b964504169910702d6063c0978351266e02740a8848508e604543bf80b7019a1234247849306c64cec03f860903f215e42d9477f821a05ac1a882e51cf6038488681671d16127c1b1417782ee05e43bf417782ee30c2424c48902a10a2e29b818f8516441c16d82c905a60b5c145818f054a44141a8885d108a213c42490e5036e4ce4437484990d621242ee8872a68f07bc83f533983de4ce29a1c08d180948c6621808d187d39fe2619230943716cc2e7428b8c520a2a502c9db140a0dfc512417182e233a2145c28b0cf218f417285d3081208c2506ce7f06fe28344f58a1b137d39fe4dd89d113ca286e0f78d82888f18242234a15942a286c2a48a16888f0c1c17285d30ba239fc88f8589088e13da145c351060e08ac90c840906a20c240868e01060e04bc1728d79035e4d0c145807703f2125c24f80c902ce06829a1c3510612052c17293431af14d1687d8dab25294d0e700835106120c1c2e88363092e123c3f4900501c14d061b185d0a67f038473d807702ce127c88f45939c12164c73d533d81b6035499a853b1cf528a61f2819c8b2728a42c9816689ef13dc3558658a6771a1c1f391fe842b0d2483e8214a66f0f8c344820323fd262e4c5898d1ee1067629d819ca66b0f948868e7aa65f04440a8532d9c0a054291cc111032130b61298c5482ef05dc0bd8175185905de0bb877e9d830c2432180fa9b3f28fc504837f13bd0d8e0ff8362825f0d441f0812f265a0c1a354c54f0a9a253a1b1c20503f1087e01b9238825f0f841b183511d821aa41b28d9f043e009c0974d83a52a197499b421fa65e0d8c1a883e106ca367c2088ec10c7e0c240f586471d2e1e046c181f90c520d4420882e5043e0a940db9105266a256c45a89932673198483f53379b561a3299ad33526674ccc43853358cba1a34402880d10361d0c94a889d1162380c45b53338a9e255a998c5370ba54cbe1a883e106ca367c2088ec10d520a2c0d24ec1a65a38025c8c267145b1adc6b74a2996a605f45c846a9a65e0f843548ec11afd1aa624c849f0d5126e61f08364935b26b44dc8a290ac228e24dcc55f0aba28b24d6c9af135a156c4dc532f86a20f84184932d8c7e0d92995d32b1a261844688532b8c2e184c691532993ba279c2a489daa64f14bc2268522825f0f846c181a5025e104403b80d1006a01640a84d83835e360a88fcf71228d07e608a911e83eb07e40fa52db83ee031c96d50c386ae422404d90c2a64b1a6440d827f205104262b58108a647075413845ff8bfe0a6a990d1ab20114c7e25587e8a37b057c0734a0194023f6a71cd289213609043d48e091c7246f298ec16b04e2382298dc4c90fd11aa624886a8a63312643f45317895a1fa27a3c03d1e8e38b26eac069097a37527e1c4b71f86411298ac7490ece09fc0098f98a07312dc3c187871a961e3c3d590391f494c4e0e983fe83eb07d401a531182024422843c511210d4ba62c192e88213140c81f400f85de01140078108a39b001411f4d458cf6079a536c469258507266a280ae8387072400281c294bf15dc0da435d86ba330252ec0492399193631f864d0b29296e5358a5d0bde29b252cc28714be29642f58a5aa0af415c342530f836a3e1c2bb85c8a61b1a64360510ba21631ba410c5ef0d8218643fa88208fe717b430c87f30fae20242cf862f0d091aa66bf836501ea151c354530b86520c6c11b4eeb89823baa984cfa50f62409279fc16b1c11267e823899e9a933cfc6a48ea6a60f3ebc3dc5289a512426a982c24f1d9d4c0e260902ea5d309948934ab3870e43c2553c0691fa92a9624992e88a8b0a5c69e438f8a8e1514752438987122a941ca838f15e12a961c48ab307262a921c4c389071a0e145535057a0ae1862980c1bd239136260f782a71b11100e326864f0a460cbc2d943ff869e4392187c403061e0ffa6c7c3391bda406a573c39106fe2b9a562c20f0c2a2a2252aca5515a215845624ac78cc6068e0d18f9494af093c6c74a53958e294c2ad8a56958f15742af8ac6a5ff0dc41c5838315d5311e12a824f188d356e01d820f1ab54bf6028846b00e602828c4c343203108861109188860701641814ed982fe3b6271ec4c31c79055e1218156a5df033c9774ff181ea3fc24ffc66f13fd32a60218ca8a1df0d24877502b825640aa5d0c25717411aa605386a89e9715b46ef4d438ada33a2077c0ef02de3d2a042c20f006e03c46a187070016021297dc4af1f114be63618602a31f090c8c752f78b22381297ac28720c53756304860304f6165c6ea52038c22480a89cc4bf2271496e22a925a9f93010c22a8fc8a5e711ac039822f0b22388c76fcead2142123476f52f1890638c2977c0cd02bd4bb61438f629fa3135c7e88f56a5d711a49104ebd8eee187c71580171d7a4ba62eb8f74a5cf12dc30b8fc309ad4b962399220a5c7131c3f452d580b64b526b5c05b1ad54b862378dde817f130c05f523184aa48c296fc5230a8135b60bc8d6d1d95158e35f8562999333240cb8c7aa5bb0cec50152db87de0a82809c3d320254b663cc880ea24f010c89380b09dff010c77f8430a5ab11e496a52d7832e3bd46a48fa4a5ab144473e518d8a8e463281bc17b206d4b4e12f827d1a514b460af80e2a59f1d4c15f52cd8c26469a707c615096a1362551c1832191) (ReplayFast.packedGroup 6 0x111c24c868086bb28541ae869d99d2306422c8d188d030d448828a59087626b429784a30d02289c2a48a388d031a0434e8a35140e287c4d78a2f13e6285c4e4902d06920b8421381ef100a1d940ca8cc08d3b157c320c5491355128e51b89b70abe293a24cc6dd2661111e1a891050876028c33c8f9d016e12342478491092612b407392ef09321b7429b8446893312b46728849039b281c4228a36816b112c52c8593031e04bc860886b039a0d440a88081061219e432d81b701690b2e8308a1a816b02d484482cb137e26f411c89ba85970b2c51e8a4b0bbe2792165c68d069220343a1821903de27d44fc85df13a107361a8815101020c2432d90c100aa06dc0519089016e073404882cb10a221c442381ef0d1a0d248e2444b83960f94097844b094605940b48e01022219e486090891a623cca225c1cb07ca063c99d807f025e44141fb844b0baa380408888730c8619e486086410dbe48e484484890c1e06dc0278539019634c404880d91e66078c0b484990a464c9c2cb8d530d3a336c67484b3214a213c3d4931519091a76307885d1aee31b434e8c7690bb21744da89cf8ad633824dac253153a29dc55c933915952176122827d15362a842a48a9c8c83112c0888e010cf21b7429b90890ba5112e22586dd0c820d4409781cb07ca44341848679220a058407c87290b264cec4d68523087a42240a88081136a273c51a8a1f145e285c42e89c8939f157c4d58549136d26d65268a27143a29044e7885d884e440496c8460909315ac6774641825e072c1f28351221a2122225c18f025e072c1f28165093205840118351221a0c2433c86410e524cec30486df0a6e14b4225459383960f940c7933b025e0d440b585930dba2174886816102ca0c2429680230932128c32086790a6e1824225c44b0b66172242ec07f031e164c36e8e7b10d6072c1f2885d06a244140b5843b0146271c546805525de02dc24784ad01ce026c048911f091a26d2546c0a306a2430418381150c8202dc0da848f095a4bbc0fc809101cd217603f827106a23e742c986dd03a64cc22c9c16b03960f94097885d221a164c73d4a2b8c2609fc54f4a239446152c2a68b2094472c7c2a78b2c887710ec7ce8e088b2721740a5859290df026c2e745938b2605ac882812f03960f9442e910d022a01fc1a8886f095e28aa437c16b016e039c7ce843b1445164e2c9933b0c4e1b7a34ed17522e2478a2c9c16b06a2439403f812f03960f9442e910d021a045488282e50d3a026c0e98593016e12b4515469d831e072c1f2885d025e05ac886807f0db20d4487286750d7a1a7472480a3021a045488282e510de164c05b848d091e12b44da8f71012228ae0738a2382be271e6728175198126d62e98e65013a269606480e690df01fc36c835103963e742e9809d090a11cc2e580e70fee16ca42ec07f03960f940c783510612054433c8643220a0274844853910063abc42e87fb01c921761a8815101b22174674884f18dd21760bd8c9b18ca1dfc651484f99b61dfe2b58fc28acf33a40bd8175192d0a2e546854f1521072e1a8807f0821063e03f835101870f8c208407f83961dfc435848f092a0d4403f911f0186063c860811506c607d48fa418f8186072c3bf886b00fe123c24a81af0595030e0c7852f051604bc618877f10d6030c514856714450b2e1a881f9006a430402781508187072c3bf807f091a030c04a80c88187072c247849506a21dfc435807f223e0b2c16293370b9502561f281a080ff063c297828b025e30c43bf886b018628a404a9105054a159c16b886f036e0d440a8847300fe07ac42e89ad0d9e213c330907f1392271c2ae89a48187159c618818f0a5e0a2c03b80c3144521be16b835105ca451c183863d1af208148fa420187c608048ff486b86a2043476041cb8c52072a422c37f13b9191e42881ef108d072e0e5908d031e14dc36f8351060e18f41728d79081218fc8a3823123ea16ac36441cb836e30c42b382a5220a21bc0e5822b1369072e4228647025e04346188a29014a21ac1a882e503f2447c0e581af1af218a48a0484590d6191c0c7852f0a6e21bc0db8c310ace0a94882822b136a0b2442281f9035e288a435c567186204bc323814b031e14bc29b810d10d628ac0618a2894571214070807714474cec4d649b5908e217c4da8661266e41fc0f88868936b2144423933910bd21be3238c310ace063c29b852f146a28ac42e933b0ab6293242ec567025e30c40c7887110de14bc5158537146a04340d781f900ee28a42ae89b4909f288c4e28d831449211642e886f108a4ce44274c318efe2966088818a90e70d44997486ba00a0b4c8608115016d1dfe053818f025e0d441728647021a0444886816707ca28a424f85470a6e1dfc6bc823100ee0d8c88f91f48eff18a431e86870efd191e0c783511091159e31485668af306bc0f1456785ae15e433c85670c8e1a1c145877f8d7a1b7a2b3c35105ae15e433c8309021a451c0ee82d3220e05ac0c7812f013a11cc2b38329266a02dc066848f00fe3dc22b3c18f05ae0d442bc91470cf20c2404e8473025e0b4c164810d02d64cf42db81dd0afa441c22991ff267e02dc066848d092628a429d86071ca21dfc67485670d7e442c6378a5919d5159e2b58fdb0f4e1e8488585668eff3a140ba8bf91986)))) (q (q (q (ReplayFast.packedGroup 6 0x275450585dd141d15e615a834906ba201440687d50e861fd42bc8ad7266e2c0c0f885eb0b46086c30c84590a6e2bf22bcc2b503de093c94a452f84722b9227bc07f07660db41ec8699016a40843608153012a296c53593370bd629a21b1cb2b16520d8c40290fa86c71a643b580b52042299c0a9809486bf198434642cb8a6e1742100ce090b2907f61f1820103f90a2e20e84230b290586073864f01bd042e0238ec90a06042a04cc66b1879025e8b6885880330a2c03f83af0132045c844901506a2054404b85791cca006479981b1013a14cc29483b10736058451490790595058699d83b1073605841af916d13590d7e99d83b110b226b2145c07f075e026408b9089202a0d440a880970af219ec1d88e090a2e192c20391fe8367370464f409980fe0ecc1d883af06a2199c08a810d05fa13dc05b83630a5e0d7c1728099095a06cc14585930872052c12480e725de33e21b1c07f075e0ec4333811509ee02dc24780a3013210e417e82d7247e0d8a297c09b039608da1afc07f076202641d9835105ca0d7c0d9c407036513de04c8667022a01fc17e810d07620ecc1a8852f09ee26a41af44f786a2199c086811500fe0bf42978099087213dc1d783b1076621ac624828b135341d40a585d305b603a2435c07f0cce0bf404c811506a2043429789a920ea21aa4d4c3af07620ecc2c9840d10910a2e2c981bb051521ae839868090bb034c94243638cce026403f840505ae0b6c8ff83630b99216664a8c2e9093092452b484587ca0692333c35102a2024404b9089013201fc2e986dd0a72173c34483af05ca101c62285790b5a0c2c321880289ef026403f83af07620e6c1d9835104aa13dc8448151265a174c16d86668cd705e464f46678102173c2e993370da619ac4f289df13762744333865f1b8919ae054859302f213943408c9e89ef02a403f8351022a043417e84f70a5f026c16b8de7046e03a426481cb0fd113de04c807f06a20b9427b8099022a10e403f8255075e0ec41cd83b306a20b94297859302e602a433590750d0303a494280e48cd733040d983e5221914be05789e513be279c4ea884b13761c0c32f85d90692278c34286d3100a27a440d83d91efa407a27bc40505b6128a180c45724ad06ce36e84a2813301fc206853700fe0ebc1d8839b07660d4404e809902a20bf4180859306be06cc11b828b03764cec03f8351013a054417e83af07620ecc20386df23fe04bc2718e0901ce4bbc5d841b38a6e027429781b30da613dc24280e889ef04346c580b7091e072c1b185ca83670cc40868d8b013a0b9436f812f09c602dc073848f0922124c03b84f7036607e204cc351022a02640a8464f895a02da320c4b71fa10d7e511835e8b274ca43208593159919062a7854d15710a2e320828b0a9a15244e24641951e2a442a589cc85170a2c4e445938a962b020ffc07f0602043408a839b07660b9434491ff03fe129425386ab1c8612741b144a7894e42fa252c4a5093e00d2251c4a30ba513c61278c36894734fc2e441b585fa06d40fc449581ca024406440fb826203ec2788538889713c428b435f947e28842a48a2e8397125424781f4816b0f5c1af407f86a201fc05a818f865210420c3c85910b600d2097c09d09c603a205ac07f025e1b6c3948675089602d40c3859303960f940c7933b135a052c06f8eaf0a46193c35e41cd8bde40a2097c44b016a061c2c981cb07ca4cec1a881cd1f3a1a0409789b11482157c517412fa20a04bc03f933b03960f2c1f28593089602d40c38681031e21143359105094619042af8549144d190688286408cd7287c51a8a07146e28e4335868d100a206c701901f146617c451885bd135e28d44e48849147121164d489fb0abe27ca340c1cd089602d40c3859303960f940c7933b00fe04bc36e8681135227ec2b0852d13e11a061a8910507963e7434088451482288451d8a3d1c061264740484586a20f2c7ce86810cca21145228a0b1366292442489cb03a6026c985484985c219fc0f7834921fe201440d8765203e065413f8cbc908b0d441e58f9d0bb21a065078a4f13f228fc5238a4b0d3217bc42e86c0839b112c05a81870b26063c03f812f108a212434081cd0dba21ac2ef85d913c507368828a050d0207342a4886b941e08e44f3485da54a207a427c55f13d12126882884f13ce276c2a485d91091213e1248cda908b112c05a81870b26063c99d807f025e211466d910506a2213c50489f50472277a427d14703ae0924333c9e713b627a44ea89d113ca26ec3339325100a43fa422c44b016a061c2c9812f1b3e0d448a381d7036e44140978593089602d40c38a0503960f940c7933b09321a044228a4b139a10ec4f34845941a21144d389e91376157c15788499cc62772422c37f054e26fa340c9eb13f20dfc4e844998cc2199c5254447869207bc10c443b854e4d1a1aec34920d502d605a86750baa1af432786d90db6072c394859307ca063c99d807f135a148c0a58eaf01ce12b492540b5816a052c05a811506a2441422581cb14b210ec2c983e5031e4cec03f812f088e08dc0eb81d3016e123424984ad01ce3abc977835d141e27542ef8a0886bb0d7436e85370c124cac50c8a470d6e1a721aec6df0b8e0d72223c1cb065a02d408a844b14b221ac2c983e50796063c99d807f025e) (ReplayFast.packedGroup 6 0x56c30cc0c7033d04d609a905c8baf0eb47374579823a047c17e818c85d32e845c580db17161ffc2bc82e91676115c5cc42e9969e0ba43c38453082a18643cd42e99742010c2eb857905d62e2c32a864506320ba419382e50c9215f42ca8431045613e40ef805902a23bf2324c4530bae2e2c1729081008610545c4858304ca3e9c30c87a50de61c343ee80b10a9e179230cc4c1097e2d848568ba88baf2e2c17586550c8a175c2ca82690ca2191435e8ba1171612942b682d30dd1175e5d0926d1715168e26187a48b2706a42c1874d14ba35943c5837b21651626020824d1a5115e629d8b8a85d72e2c175853b81ba2e82175cb3b17422e2c06a853b09560c8c19382e705d606945b092d516e635245c1931902d115de2b587c28a8f14c4374453b969e036c5d0452f8152037a27bc2090ff510de23c8436894f48dc3f29292893300dc24c80ac894b189c5d0449d8502130c86544999cee342a225c7dd1a964ae46af43b38fba35c40ab435da34e08563f287af2149080687c83fc83ff06dc13841f986460c6420841dd9a8e418a0e8c755036b1d2477641619ae2428a098d28522de2f0a097c417097a2a9a08acfaf0fb903e613e8ef7102d024e13e8b6e80ff1ddc00b84691dce124c2eb8435086e13b4752407788b600f403084b70bb6135c7b18641216a1e9c0f783471a96362405d873f07b6049c3b2401986a201fc1d983b1075e006433c809301f2054408b82fd026204bc08a8161014a101c14591ff00ee07e42bb820101d24b542ca412f8d1619243438539040204bc36f4131881a01fa07cc093003201fc1d8839b0766103409881ff036a074424e80f883a30bf433c8031093e0b2c0b38097042a217c2a4887481f306d41a8807f03fe0bf400c81dd03a204c4203840d01260ebc1d8839b076603e401a41fd849228aa07cc1d103ae19e417285910b12122422581fd0dbe48642e8933b0b560d7407d80f901a64a14252932b13c503e607c86590a8e12621aec35d094e034c0d244a78d0202620fec5b50c4e07f43408b9488974cdc2e886d30c4e039434080c7094a026422544a584920954627444b93ba213c4d341b586a201fc0ff82fd0262101c04983b107360b94011807100da3a7c99d8a290a761a2c04b89ac8263006433c807f075e0ec41a880a3009602dc048848f0262366c0da8200826301fc1d783b1009602dc24780911c12028c00c867905fa3dc4225807f05fa0ebc1d8804b016e0e6c04880190146123c7b88491013a032c20380930a7204c424cc1a502c90d8e0218de108610d7604b80f902ca151c90c867905ca3eb40fe42cb8842107428b421590ca218c7b8420583ba074433c82e51ee2129c25281ca83ff00641a8814b1b3507f617291ff1d3e081a0e5c6ab1c8506d62bb81f8832b10742ca410d8932197451240938a6601fc1d7839b0daa06542c980930a9e04340da86890bba29d45618abf15562aec87783d90bd6438440241b5821a0654049854f0b261b5403f84070a660ebc1cd91ff03d606d404085dd039507d687783491b71072e53a8ac3157e2aac87783490d2a0f64402880d10361d0c3608613043506d603f840723fe1b74206810d093a006433c835102a214dc17e828b268104360ca80930a9e01fc2068533003219e41d7835103ae436c29b8115021a06d411b852d0ada072c7a6828b086a07d44618bd7126d06d600c814b21b5024e03f8407081a14cc00c83b306a207f44ac895b03fe2a3c0eb90db022a04340fa91ff046e192404981b483ff01fc1b683b30a6606540fe839b16021b541b141fd8b261b5403f83af07360ecc0fe8aad160e2c240ff8579150507fe03f83b3073607f448f891d081a00641a881d721b6045408681f5059507f62c986d50dba01fc203840d07660d440ff8b370cc207f48ff86891662081417e82150597052c11b42158a6e4862102c07f07662cdc1d78ad300320d446cd90db02a206dc54a8081056a07c410a41fd80fe0ecc59b83af15a600641a881eb03fa436c0a88a9501020ad46dd41fd866201fc1d9899713320ebc5698351022a04340fe852e83ff164c0ca86d50dba01fc203840d00320ebc1d8836d07b21a6427b880506ba1b0440e876d204205cc0b781ff059647fc10290db03ee0454086849b039602dc62142cb8cf219245ba8b5305fa0802102c6dd059507fe0ca816f0daa1b7403f8407081a0d4434491ff040a07fc0a88ca50a6e46521aec07f076617bc2f585a306ba2b8c99b8b2e8b47006403f83b306a2168c5708a9303ae07dc04d82368b470b9499b8d3f14f913de3b5881b09ed164e0ca86d50dba14cc03f839b07660db42d18593100a1dac40d86190a9e2cd427b8b048c332c9c57f8699204202d40a9809514c9168e599854f1645164e03f853307661b7434686610cba2c920cac07f06da0ec420684070dba0ecc1cd83af0daa164c30c8a4513c629245238697032a20142d1419587b219fc170876b103608e481086c113ee054c2f48095053626cc0f581f7032a272c1a487648c3301fc1d9839b07620ebc36e86d50b2618644f289e713d2197434b83d90c96201440d86c11c0617ac4e8933713c1192e34689e48c3301fc1d9839b07620ebc29986dd0daa164c2ee8a4b144a293c24c8e870d320f6440d82390d8227e42f593371485168e32e868c8b27)) (q (ReplayFast.packedGroup 6 0x32f475c87050f520e64662434788aa40e2079ce3b02ad023e9198c32810b01dc65e80851866023c22980f317f200ec1078347198234ec2be84eb198a190630b8fd289d7114c82c84af00ee32f42758cc3098a033c6348437198e15de6ef85a9221d13ae22984af00ee32f40338f4b019e331c6348613093910de3098fc6868f03cc5fc808f010a30cc22d8457198a330c256926681e7023c2298085186601dc65e80f3198a185c1a38cc71f06330c20b84550962330469d83b38afa3ea21a3c0f3198a023c2298085186601dc65e80cb18d2112c7c292351f6633020e1c3b31aad03ce04280d91865023e0428c3300ee32f40478cc101e62fe48eb81c281e701dc6b18cbc811f01dc65e808f198603cc5fc803b041e0d1c5c78cc4868f023c66180f317f20214619806700ee32f4107803b019e022437e8c6881e7021461980f30387036466240f3810a30cc2578e530afa023c6618077197a185c258909509ad023e0428c3300ee32f42348d3b0afa03cc5fc80d91f0633146639235011e41ba079c085186611a469d9059095e028c03b8cbd041e03cc663861303863f1c63441c3998e01dc65e80cf258633142dc85b5158903ce234841d170e2e0c03f85a91dce132c25484ed1d4a1a7c352910f1cb1021603b8cbd008203cc5fc8e2d041e1c1c37f8347198e02146b180891d26330402f8777198502161a38cc700ee32f40798bf91c5a1c143d487070dfe1c2c39d820f08a610dc6608d0b0b060d8c6618085038613e4705813905da04140118017023e324221bc399198a0f6e25592e2873301dc3cd8cbc868f01dc65e80f317f238b418bc70b0de2055a079c0f3198e3e0c6618077197a0c5c66280d301f231a218bc0f3198e3e0c6618077197a03c430b84b10e0a1ea489840f3808201dc65e80f319820c5c66280f10e0a1ea42b58e0e862f014403b8cbd086e15f48a840f3808201dc65e8e371f0901de03b8bf901ae03ca092cf73023d03ce61980f31976099402080ad0e0a1ea4092884f214a3312092c07717f2213c66280f31976099402080ad0e0618446638f831f5e330a079c125198203cc95a8c9081e703cc619803f01fa213c662916d03123f7438187050f520c5c65f86b70aed0c5e03b8bf901a231a44278cc501e630cc25b82690aee42942ee884b0de5049603b8bf901a231a40798c33024a330c0398f8f2596331a092c84f198a03cc95b8c3281e701dc06b8bf880ef049461980771982446c07940ff84a63972079c84f198a2e1c5c180f308a6116466180ff2442331a07fc0771982213c66280f3024a30cc2578f9b1922114c69d857d197600ec07f824104da48d465f87e105de06a439c40ff80ee33044278cc5024a30cc2578f9b1c12062c5c38b8308a634ec2c390591e0213e42be840d0c521ae437485691c7103ce07980ff109e33140928c33019a31a484c821180c21e9c6a592f481ff213c3088cc481e732ec4278cc501e631a425b806100762e045c280ff216a3d8c26b8641041608443d487a71bde1d246a580bb07b6049c18b876d049e06a411f85e30d6e437a07fccc7024a30cc03b8cc100ae12bc5c38b830c1e03fc7048f9b1eea062c36186b9233503fe4278cc5198e01dc6608b83170e4bac661841701e631a425b803b024a30cc257824104da0b4465f8f9b24f632442be82ef234103ce09280cd186501de0928c3300ee03346344077909e331422d803d024a30cc5c08b8500c203cc83187110e261d243c286ff0e9a10bc8268cbb0afa01dc104805504d6471c0f140f3909e3314030845b024a30cc13d87fd0afa160c65d805504d608ac84081e31e66069c14282870506331c30f82dd01e6401424684931c56330c79e86fb0f06392c78d8c9081e70fdc1768b81007a12dc5c2807700c2116c20a816b076232fc409909307321bfc376904d1eae13ac07f834701e50e663b9839890271e2c3c3877507331eac1cc85d909ad1ff622d803d082a10bc9148782824b213c662812518d212dc9568cc1170e2e0c3fe8cc310261c0c3828d4b0f523ac413d8ebd10c5204e01b80a9103a02b23fec84f198a049463484b7006e2e045c284590ffa1ea43d387ab0e0a352c37f80ad2012204a3fec84f1fb63312092c84f198a4ab466080a9024a3afc38187070e0a11fc3c786ff0f5221ac66184590ffa44b4749860f253921ae23f90ad10c74b04663484f9186213c661886b1976036c61991ab1acd213e06d8c3301aa31a406e8bf9109e331c4358862909f2474660846f01b642b44278c32923b2e1c5c18465244121ae06d8c3310d6331c312891d198624dc23d8cc0926f495c2299240923b036c619847b1982495c22b88c381ba2fe2435c0db186611ec66080d5259631a2431cf231975213e6348043082a13046fb8ea0903b095461941259866095404b8125198230cc0688d950a2200dc02d80ad0e061e3c40e8cc308ce4b0c21c856b0afa4a242d48cc6903b30cc0688d95012e0494660805b170e2e0c6fc912d198e165c5528e28824b1ffc65e812524ae30ca092c7ff197a025c619845b08aa36540928cc28fff30cc3fac25f0f361ea438280ad000e40f23cdc617214910de25584368e47040409e8db11f29199e081900d062a1bd224ac49501d11956334838705e1050e4ff87230285193e86181b71b49192e1dd8d308c93) (ReplayFast.packedGroup 6 0x3c442cd85e50492085a0f6c41d18e200f420f8c7300ce15f4217878d0e02021c09c87870f561e0c3c781ed090a31d425890251fe640ca0f6c41d18e2107c639806718ca00f40448413118224e412486eb0a0a07b483f894882db16040b68c2707f213fc636857f04de31bc4ac89a717c626a415c8c6f083a31c420f8c730166036463a8d1d047a456c63b87a90c3637bc436838d1c9d26a624f80310166211c1c68373116a22847ac8d80934f16040b68c2709fe31b44ac89a70ff631d24d3c41d18e2107c5aa8c7292b31074638816d184e13fc636841f18e608243588c750c2e08bc6db8be28d63123c24b87e88aff107463884ff083e31cc019801f03c608bc5f180e708ae121446044ff8066007c1358ea887f300cc00f824103c609241158c6c82db05b412382ff90d631b20b6c41d18e200cc00f8b5f16c605b432d886b18da269c4cb8c6503ca0bfc33a867b18de0fe44ac88ad116a229c459857f0d6213fc5ad868482db108c2108b6516c219640b68c65134e21ae20e8c7110d6495a4d3c959083a31c420f8c73004e12647fe8be292b331b420e8c71083e31cc247849705723f244ac416d923a02a40b68c6f076609d24cbc41d18e2107c4d48c72923b1074638841f18e600cc00f89a903c505b61348c6d135609a4250849f091e125c1dd83a3077a074c72686ab00ee05b443a8867108e1764156886d1b5e21422c0c4a1091e108c210849716ca2d842c0891d184e265c63289af134e26ac17f865904aa22fc1dd88571c9a05b403b49a7932e319420e8c710a06269a4d7c99718ca2474613841d18e23d3c6354997923a309c2c0836d01fa265c4d78c6b04ca22fc1dd88f5126226c619f8ac6935f16041b681b705fa26b647a8da5126126ae20e8c71083e31cc019801f1355265e48e8c270b021074638841f18e600cc00f8031132e0bf409084f9134e26ae0f381e5048226a6104822f09322f8a4d3c41d18e2247461380430afa10c43c6870d1d41265e20e8c710846007c0188c6b0b0624ac2ca86770cf2048248ec581083a31c4211801f0062247463585831256165433b8679132e46146324997883a31c448e8c6b0b0624ac21185950cee140c492491d8b021074638848f0066007c21090c904de06146328503124a145c2c78d448b031074638841f18e6123c24b8581118711544ac458198de24741d98c6d1246265c2c085c11255160648e83b318da248c4cb841d18e216042e385bb118624c4451892d0bd20d240f88b5d0d1d265e2478497125e185c4acc7e918e924de25084230842125c2c785b725f219621d9c41d18e221ac1d9491d84a622fa461cc6d18ee0a7413f88dc90d71074638841f18e6115422b8c7501ba2f8a1d9d257184e0904135859318d508f615284d102be08f41d98c72847b0a94268815f22fe31ac13f84b50492185c8ad8fc90f521ebc6138def0e921d6402a85e11c9e08f46ac82bd057e15f41ba81a70412467463743b388e621ac2cb82a509a2057c8bf8c6b096a105430b88c317c608bc1d985ce9187134404080e690d709fc25a84150c2e3b12431c1d10579213e33a8308811f090c047484b830609b4704481d84823d22409c1ef055e4a523ffc1f30be21a3a3fec11121811ede09693268c6b07bc15682168c631e0474b86e28c5b18d440286850c5a18c43db86c08c6b206c3da86c10c6a14723f8c3cf20191eb62b587ac8fc30a1c1278f8a8f3712dc12a82871a52001400081dd04751e4e2b590a688ef01cc23b80a08ee7096c66d476d84b6083c21b47398ad24a22396c341259102d634b80b48e2f0d4c0fb82368e27031c6d744f184aa13c237ec59108fe381a376c7df208916c63968ea689ef2d948b58b9c80ef01dc65e82490109112e01e8eab209903ee03e85b10899023e13f90ba810b021465d844b1982023c88d8c32811f023c66180851976112c660847b198a12c407d8bf908b2019c01b8dbd22ce08243078f268897112c6198077197a03ec5fc803d015a1c143d4808f1986402c66284570e0e1e1c217857d09ee1262225c44b25de31a2225c08f1986112c38887131a961e1437f87930f4e03ec5fc808f198612f422b90910b2e01dc65e803d00ce0224104900b198a10bc2be84850dda173430e8cc681f7021465d80fb011e330c06c92f1198201dc65e8cc5250a12c46348f39089701dc40b8cbc81f7021465d8c3300ee32f407d8cc108f61ffc6624399a35602ba07dc08f198601dc65e8043015a1c0c6a580fb198a185c7e440fb811e330c03b8cbd01a6205c634408f810a32ec1cc8f83198e03ec23d80d301b233040478c6881f70e640428cbb01f631a442e92f3198103ee6628077017203941cc80851976028c7c18cc700ee32f414084b50c2a013c117847700e6028420f844b246e1ab47e28fc30ea615a415f83f72372051c07d86e3006a1afc0d385f90fe235621ccc3990dfa11cc5fc8077197a331430b8085197638c4660815f08b6417c63446fd87321bf40678c688dfb021465d84c508de2fe45c38b830dda331c30e85a91dce412c911851f03c217248ed8dc68ddb01dc65e86131da210dc26182810e221c5c1048def0fde355c2fb857d0b2e189c2e64399810a32ec619839908f6330420a8bf900ee32f475c87030dda44747be8cc68ddb01dc06f44eb83aa17221cccbf900ee))) (q (q (ReplayFast.packedGroup 6 0x28e428b4a4f9102041c4444a4d855a4d1a525c43f13052926127841d19a5291e211841d037206ec483897f0cf2165250ac033003e19c450a4a45883a33ba521c22b2295290674b89fa947f128424b83e324b128f62ec88ca9477123c00f82d3016d28e600f8031023614cc0904a3784aa30b251ac97b0bbe263a519c41d036528c620e841f1a06341422c8c0e8bfb108c20f85fd1a6928be94781b9037623fa515ce97123528a66868c19041e33fa4eec9dd050e09fc63d4a278d0e1a6c721465586721952512c54910c9288e45881bd120528861238f3a943f12f42c94a1d84b6232a50dc01f004e3d924f1c49f13c51c3e01b870e942f07ec2d94a158cea0792507c48901d128361ad8ea294170adc15989450b8a22c2504c90b10ae27c41bc931311e9281e47a837b121528167bc89249407280c1b8837511a9280e45f837f12651ff63fe88bf06ee23d23fec37106de22ea380c37f1172226c45d887b03de1ff44698701104927fe4fd88bb120e0dfc47949fb93f622f41c8891e93f70ddc1bd88d48e0319fc1a490ef0e0220424fcd1d90fa127d630892ec843b0d2410e49f39266241c1b7891e93e3215c4858381126527ae12791a493d304a41a58dbf0d09275e039925e93a7274c93b89d693cb1e1c3d5902493c700c40b183a902d1278636186aa93bf05e45ba49dd9a2609f464549db89823b724ead0591a7613e42be8e150aad27461f284108e8f04143a349cd9b6a20724e4c3e3059239020d1c34b034527161c6838515d526fe1378e08936732744d9817b185d26ee35086bc936f0dcc1c28ae8936b092461c43158cba403434283151b6526ce64e8c3a843b41f410e40f7814e01bc07b49af869636fc83549ab9bda0c3a3b1c66903720bc43b1878a8ff3054c6f54717867a040433483930ff10b16162871685eb03f417a49a985720fea4d3c15b06d5265e33d854292b302cc13945d782b60fac2eb491d877a4c4a461c34b1b6521ae0e990b0859f0d4c1678410903b0f3c1fd4815869a0ebc208478d83e2086a3c5c2a721d91e262408e228ed33db40644747867a43aa395c107020620a20aacc891a3e344407c8d04810b05540424727908e214c0de88668e43025c97781b28cdb19b40de8a028e03049c3b446eb9b661a120d1c6630202068a2cdc68904060cd204ac12b0129164e12f827d25a60014000823b1a8e20522c0c0511cf915fe34585408a0b3f347ed4501896e40d227fc617229d0ece0998522862f3cbc6f8904485ff0c5c07842278d161a24224408f8b2e023a0f6c10705e505b609583f31a7d04f6113811c810f06148644065883a31c4043813d0afa0194636816d22a6309a0b6c06518da05b409e857d010e107463881ed04de31ac02491cf0e9907b60328c6d02da04f420e8c71091e007c21080b7030a319428182491de22312032c16d081a01920b6c13d0afa021c032841f18e6128424b8c6f02da21ac1d98c2701ae0b2416d80db17c631d412988c1256616dc3038c7682db31bc09e808716ca2d84636825d03da309c0b688c105fe234430b861318ea31dc06c85c5126e2f8c44d820f18d50bfe2e0813c83db097409e857d010e10743778c7082db31b4032813d093e108c210849700622d945b081ff18d607b420883e107ca0f8c0b4816d21c631dc13f88da83db31b409e80870846108424b8b6516c20c7418d829902da31dc309827f11d6170446f416d8b1e479209ec065003e00c40f6813d18d605b463782ff04c6232c1d984111c8209e41a688ff05de319427dc0b3023505b609e8c6b03da05b4636886b184e09b412788ca82db10746388087027a31ac3a6878b009207b48d4413d80ca04f463684fb02da0ebc13789ab184d13ee09e801f006601941fc82ff082104f60328033003e04f416b81e287f30d341a981e485ff07b4032849f00620f841f2891502d2438a0f6c065083a31c424f8033003e00c42c18c6b03da078c0f2813d075e0d34636841107c20f941f1816921c6228446d82af04fe246430d8c7683db1074638858318d6021c03284a1093e125c0188353045631b40f6841107c20f941f383e302d2438c46d890d04fe171c3048c7683db1074638858318d608ac636816d048209bc4cb8c2682db01942478033003e079c1d880b7184e092448e406582da021c0328c6b083a31c43a6878b0fca448c307841d18e2021c0328c6b0e9a1e2c39d816d009246a4943824f0e8e31b4104859304f621ac63782dd04da309a0b6c41d18e201942c18c6a80cb16040b6806503da309c043841d18e2010c40e41ed827a31b40ea82410afa1074638826f18de0bfc04381ed1d350bfe15c89a883db07540f6423d8b1e390a0f6c41d18e2011c632803d17c6009c8dc413d84d621ac613406582da15f420e8c710b0201946138043010e10bc3c6870d1e5e0bfa043c41d18e2107c639848f092e230a032c41d18e2107c639806508aa115c63a80d917c501960328be301b2035c63a8c6d0492185c46085c111a10196210842316c22d942c786590d261074638857d036e107c639803d00ce10bc3c6870101120d04032851703d9019620e8c71007a107c6398067003e123c217878d0e02021c04487891ad21e0c3c7872b0f161f9405b816b16be2d8c07e818502fe31bc03b86b70aae019428084fb027a1c8439386f90e86) (ReplayFast.packedGroup 6 0x250450b87ff1285282e1b7837111ee2474460473390d6252436686d51296248c32e83450d0a204437b8733054a0b4416388c111be0e2c40e47338e660b344a2886b12921b344a586d5124619741a28685100e1d7c50585dd1182075461990c311ee03f41c382f2941736244a24733859a251443586d50d9a252c4178b5f127236244a482cd0d9a252c32e86d512460d1434288110dee20143b585690846108433b8d97121a1a5c1ba8ad7079a37ac8c48a0b0e6623046198b0496bf20bc491894b1292251487e88070ebe407447b8b5f1b1317644a0486b92920b342e982cd128a229443589230db61b544a5894d21de201440d8e0311be15b41f182c9059a057c53ec5d1053216ac14e486b914a0d24166894505721bd44a586cd129a0f4c34888110dee0fec1b6867110d623dc61989bb11820dc4486486b86da19c41b789bb12191bd61fb8349128a108c019801f0842009c01886ad21de2d94370880710221d7c37b8ae1121a1a9c6cb8b750cee23dc49c838720d2369c0f683d11182061c44383a906cd0b3627286f5114a25241a486dd0dae1b44491894b129a0f4c32e8685100a2034408881b0e861bdc80f82cd1282367c6c542cd929222941a4857d059a173c25f860f083a104c2fe88df0c6a0ab48ee8b28859b0b3416a88df1b12230237ac949041229f4210841f0dba1b5c3688923129625341a2865d0d2a0f4c3428805100e204440d875f0dee1b0459785e911be2ae44438561127614b42928523105e24e40919189203a0db41c586f511ee230407e886a9b3f183c36b894b0dba248c15988c1186623dc8db91c89b170fec1c58387118230cc47b4d659aca255a6bbc871070a24126b2c949084e25f26acc2e50cea1962662c69907b2108c20f81cd0d82331446e4d53870622f247dc9090ab623ea6a4c33906de1f2c17882a503fd248648c8921039a236a694cd291205351e4c0930d1229351633a8a270dcd34a64848423083e073436088d90bd217ac69a89008ef30dbc3e58ce90ef218448034d0d8c0a2462685c9050706234a67ec92106e2235a463c3d3079a248243dc8d710f615844634cfb876614f2665c1190595331e4c0888f911e15844b04cc58bd217ac69a892c9977108c2108e2119761962661c01f0062217c08e8176998320443484cbf803e00c47474ac7867e03f45634cbd86420cb42084cbb893e00c435081671cf532760898c978ce60b2a64ac673144d296e52d8864992324140de897c95ff324457f8990992317bc2f8898299130f94095819c990b25ac4b988fd0cbe2cda634c34903e236b2624c55f0ab6225c1d9896697f3115c5fc4c3383b22d72618c973268e239258fd0570bd22c7a616c1f125292fe622a8c1497d7198c59b4bd7931e240c1c3892e95a72b4c45a4bb98dc229dc4f9ca0713e52e3e4bf88ff070e24aa5c4c8b50bb222c25c2cb850bb225f46d288fe970f23441c88902970b240c6d2898c970722ec6d288d29703108c51e81d70cf206525bac42308420b948b14b739d2e281a5b7c8bf070e22ea503cae3140d2d9634386e096c7067c09b4b5f83ae2d7633c828a96ab332c68b8c7f032e2d5443f4b5b883a107c6468c8908ae160c5f5822f18f1024e0498aac96ab09fc1438c7e967707542ca4a178846107c50b4b37867e408a59ac9fb1175274624f803113a205a2599c9950ab625ca1a1c34b068624c2598c6690cba2412597c5f120512cb60fb8ffe9657264c874897e9653160c6884b27868a10043be88090d0a197432f897e8767108420f83b2964b107420f8cfd19f6115467c4b23925e23ac4c68919079e0d141ba8fe8947b28d446a8a3d11a128d651a85dd0bb625fa559c3cf068a2aca590c0811b752c7e32686c89613108c20e865b0cca19742ca897c960f05440c5812b23212c164a4890d11ee0dec4d84b0382562112580c55d12d12bfe2f6898895fb17ac474489392c626442b0889295d706dc2ca4ae990221bdc5704ae3870e0dd447949a986822b8c3be8ae11352246c10d8dab21dd2b861a08ae093530d0418981f113520dd448b4ae7926224b4572c34921de07c46dc4ae390121d04877821b03e22612570c3cd06ea26a256bc3cd06ea0fea569c89f070e228a523c6b7187520861ee88208bff06dc52343f187e217fa0e5c3e703952b3601e908282db0d5c0b64245848a47da0f6c66f03d918d61a086348e270b34389433d867a3742333c38d0ccd2b2e2409086958b0d2c87a4ac387162b9a560c043085d2afe2629246816b0e0405a4abb80a6461a55cc2c725b5088614a82208b030ba4963447d88fa160207dc4cb01f52ab61748bb895570dec95e4aa7845e4842550c91b11a608e44764a2f89c203a20dfca2f115a227c0df889a953b229c47088c5153a23e2534ca69129d2a7619d8762952b07bc0f888e894bb065c03b4395883a108408c8a5c86ff0dfc426838111790dfe1ca837f10a90e6e1cd82048397128424f832d07c2072a549c95b084e25fa548c94d1302109c4ae4a8f9196109c4624a8d91ce109c4704a83911e109c4444a7d928616f44524a7787523a5a53ac3f324f929ae5328525120a14cc4b2883d02521c5a534c42712d5299e4bd842712a9299620e842114bb19ec28b4a5b91fa041c4a7472b8e5623e4080883094b300c40b5849f02ce247c042889694af)) (q (ReplayFast.packedGroup 6 0x18c6365836d0fae247c1f686308faf0dbc5018c33120d1c4e06186cb13260d1434888110dee201c3af88050846108420f897f084e256c38989070cf6365c48f873306da0dcc882887502321e36184831f25bd1cce1e683fc8e270d143658d2b11aa1c4c1fe83cf079a23bc166891e8e271f54013849706da0e141b78875123e1a9c166836711de032415688b50b7a261c0f9868f0502019231ac4a5018618d44998c950b42281231ac929018624c43c6892b205a201c3af86350fae1c4a31ac92b084e249421184210d4e365c1f6867b11ea1ccc31a478d92521974356842308421e32399c36d06c907e62528423084207e449489310e661684499865d0f1b1a34403875f0f1a365c33b854912491e36499878d0faf1524492854d14ca046442b478d91ea108c20e8a070a92439c49281b71ddd1cce0fc80c3126224ac21389250c361e342528427124a325481688070ebe1cca3c6c4a5192a24cc4948423084219ec6cb85df117e0b543c68cdb0a9a0eec42b478d86da27c408c8d308e6724cc785871391ea281c31ac58321cd0b363538e9721ba1c4c4f1429f803e009c31486270b86057c07381a502560282100cdb1150507e625280c303f225cc1a28201053e253c330868510221bdc16645a18ce2289a166c30f08020db41e68e9712250a7e4b983450846108464a867712ea365c32e89130d0a36d456b420192e60d14252896b084e197c4a78c95164e1a1418983d1079e201444688e50faa0ecc2fe895f053e25b20fcc6cb03f20d041a28343067222cc4c9883d120a15244ab901503a6075c46985df12f907e636581f9061e34e4200836d079e0f3410088ef10fe236c1c686a706ce2142100c6cb03f210041e68d391c1a3c2c44183b3205615020fcc0c30efa1f5c40487410d2207e4061897d0846107420f8201130a16f469b88b30c52189c47686351b42116c5944201859a115c84e8200859b1e34100c8b305b21074313815f1b9223b40f985a108aa2fe4594822f164907e63be88090d221d0420f85b5130a07e43c685c3116507e622d84570c4e33ca0c3c54d10e1030e16680c3124607e41008949068a1ccc365894b21f200cc00f802700622b5c1878d39121a0db41c688870d4e0d9c0c3473392461b8c4a683d3127e25241a284a508461084200877d101241ac49c8a0b0e661a2c710862919b5282e5de8a0a84030b3406181f90402248c4a483450d96252c64e8d8b0d22204437b8c17110e40641b68387220a23da60bc2cd127e030c49181f904021b2c4a58c9d1b1600cc00f80270062305c2a68186982f044c0959089114a0ab460b4db1876614e26c5c421083e421264ec54312461b2c4a58423084232741c3837511ee243433d8d96993b252449186cb1296403c3f88887182f1c4c46f4201924625341e989490dc60d14100894d094a108420f8a0b177a305c2ea88f706de24342eb88871006158449d4c1786da00cc00f80270062061c1c2837311ee243433a89ba977b0db4019801f004e00c464e9105030e0e1447b4a0b884600cc00f8421004e00c42a186730afe1964350890d06de0dcc47b8ccb030d07e606182cd0dce07e406182cd0dd107e60fc80c312460b344a4922f092e123c27384230842289c710867511ee362c435cf9510221bdc1b787cb19d2475c6d241f98186248c4a289490846107420f82e505ce191417488f7121a0ac41b788df1a6e36940db9248818721ac367886b0db2282c43582cd091e125c2738daf03f221ac4a689451292128424b8bbd0186237c30485ef055e0aac45288c1142e24744a188f703e63e5440287d51036167c31981cc818721ac5058497059a123c2738daf182e0d4c0614daf891e007c1dc83b71b3f02dc3404c1790d60b3424b848f09ce282c211801f0842009c6cf4bbd90d625341668945092e123c2738a0b0846007c2108027182e32045de8d9fa43238840af89c90142039a640c423083e17a42f58d3512852ef61a984a10846108424b80c31c42413c5de4c1790d625341668945092e123c2738a0b0942108c20e842111be18242f78bbd1c42057c6408d9f0412285c2e4857d0ce2112c2ca822f182d367e20f9275031f0c740c74a0b90d60b2416988df11820e8411c890c90d721ac50582c91b3d2d7e0fb85d09417282c43583e716be10446d5c421083e0c7c2914b5f929621ac4a486d3128a0f9c6d5882f16be36b62ee88c09b57282c4a582cd127e14a42a489389417252c43589490da6251424b82cd091e139c211841f1416250c69b88df0a822c1445282af03de07d404091bd1b3f237c169840d118208e46c5ce971219282e43582cd0da6125c24784e714162c142a04b5f86da00cc00f8027006220541da88f70346061a582c2d7013646f2505c59710d61b4c2e8486b859a24fc4a68733129a24fc2af83b3110d1cce2ad893a859b0b3443589490e6625341f1834506960cfc491882f11ee0064096812b1276158444343e3929225144a68033003e009c0188a0b12460b5c36d83531296197434a8685100a1dac40d8e0311be0f8c208836d0bba230440a839d076a2434582818707b205bc6f54a0b92922534211842107ee1b84348880510221f5437b901b06da282c48682e70d422d7c47b86750cb20cb43c04b5f94162434350836d129a128424b838311821814748860911be) (ReplayFast.packedGroup 6 0x198c7ca88070ebe0cfc1b682f10dd2125c24784e711aa369c45a8b05040118d61f38ce914820bb400f803105a639042ae811b134e150a2aec2d31c82007c013855c869b046437483e7092e123c27381f90186007c013834d12e625c419f8f95100e1d7c3bd871305a6390441a8635072615744324635848219a4176857d083e33a4179874708aa18d41b180b318ad1c4e38989708ef73e54403875f067e19a4176836d05e618d41da87138bba232231ac0fd134e296a1a6c1f90cd2046431a898d067e1a44403875f069a0db417881b70846065433b854912a90d3608c8635131a030c0fc86e905da107c1a6845508b61c4c4688b871b4e369460d88b104b608cc66d471387ce0b4c72084111b56150231ac119092e123c27381f90186134c31a871319d20dec51547138dd21a5c1da81868d2f1774469463583f219a408c80c31f2a201c3af833f09a60d341b682f301fa0bc40db86e9092e123c2738201160a18d41da89a70a92153442f463586da0bb4211841f032a19dc2e88d370a922a72100c1b7084608040ca437d81fa0bb44d3872b10be0cf4411434d82321ba41f38497091e139c0fc801f004e33a41c9837b14820b4c720834d0aba21521a6c4230842365c100c6770a8507e608c848f092e08041be83e70daa139c0fc890311fa0d3431a801f004e0b4c720854d10a6157605982cf014203a21a6c697076a1dea0fcc4970232123c1be86d509ce1a1c00f8b750d8607e41a68679083e0c1c0eb836724ea100c19780190a810df610081190d0e030c2ae871311ea2dd435386c312161edc1b38a0306f91ede20f88028e2708042ae871302321a1c20f8b750d861edc401c78d1f391ede3438b750d4e0464061836706fa0e2c1ba88bc8f1b0c741a792748e2708042ae81190d2e2dcc31881d505a209c234bc9030c6b177445d455d8402157447a811912060db43188423083a177445d81d505a2165433b88f90a9e25644294631920a240c211841f113e174415c8d37059a23622aec36d0232030c1b3837d8d0e2dd43618423083e34dc50b837d125e263447588b1055a0b321bec68716ea1b0c50b841f084634dc353837d11ba23b446d889d15d243ba1bec68716ea1b0c50b837d05620abc451437d883e108c3438b750d8616cc0f58a170d8a1a9c20e837d1262228c32e834903ea360c22d81b7163d0df6166891b047230cc46942cd8cba0d144e68684840304643438423083e263c4c9890716ea080449986c3068a0b341b683671a6e285c47788b5056220746da90fa859b0b341b3c679084606540eb85d0859b1a1c5ba86c312661a9c48f898f0846107c69b85b3142e23bc18e82b11f3a0b745018cda84031a1c5ba86a7123e19e408c898f1326108c20f834d04020db41838f9d036e075c46a88b50ba20df415a8d3710ea23bc6d4933912b5080608c898f0186123c00f84970daa25d427384d319d207e620683af0762367a08cc6d30da2030c318863504020e1c1ba838d0d2e0e2c0fc836d0d96046457188bb132e1a9c1f682cd100a23643ea82ad15a616f448081f306ce1a3c2e18b8e86cf17a436441198842107c2ae83670cf60464882878c8abb1a1c20e8b750d4e19340ec88bc86cf030c210841f14d21f5c353836715061c4c213855d10062582389c8c5059a238415688a703a634ba34bc6870846108442988550d4e365c5ba867b129d0806318863504022cc434b87b7068a1c4c43288fd0d52422c3af865505e6160c07e896b134f19dc16547138c62080434b87130ef7153442947138c6a18c410086970f6e0d1434888070ebe2cc432a82f301fa15342a4885f059619dc2c188668d2f18c410086350d0e108c2108713140e241419c86971236365c33b897d134e1dec1fe877d0ec234ac46983a91a61269e1f686a70c6a0f444d388948d2f0f3434b8a0b12fa1dec2ef858311a61954059875d0ed64aec6f5477b867203f40899109107a1d7c3bd834294170f342528423083a108433b86590c9a06dc32a875f0ef60d0c41e81130a2d281e3188201166218d41a286850e2618c410084a50c6a1a1c211841d0842201c408875f0dee281c33b8d970cb219340db86550a2e23cc08983cd068620a2503c6350e2618c41008b3103f2281c47f88110dee20143b586af0b06177c5c180b3141623cc1e68deb0686054c6f4882894170b343f888d8940f201c3af83450caa0bcc02491ad100e1d7c2c1865493e33e9c6ba917c932f43dc48247138c6a18c410081f90e2615242818973136223f2389cb31054a255c47c83450d0a201c3af86550e26170c31388a70566231405986808e27160c4a84201818607e43898201072a0a941248a8f122b0eec83d47d7921e109c48a434386860ff2100c6310f6e18d43898631068a197434288110dee08044cb84230842365c3eb4201868a030c08b90190401253e42f842710cd1c4e31886350d0e2dd435387130fae1eda08bc11714c91f5e4a787d71225253e2a688550faf0f3480647b7830e25ca389c1f9054a19e4211841d003e009c389859503ae189c05091bc8e2716d42108027092e04443db8a650a7118c631a86cb03f2264c1a28691100e20443af86f70e2618c43eb8733123d1f5e36582a50d0e108c21086a71b2e2dd432d8677120e256c4d8833d01fa20fc32788b505660ab446a82cd11dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4c6b2821b0c4e1a041ef8a050dba29a421385df0a9a2314059894e87bf030c213865d068a0f4c34288110dee177c46280b3129e0e341fe421b83f2108420f821b09ca421210dcd650186046454881f907be0c543148a930cba1a540af868d100a206c22385cf0bfa2a348148119062a35940618a930cba07e454883df0c521a340af80e7100a206c10d84478d2a16f44bc8b2f053a2a3210dc119062a35940618a930cba1a34406874301022a441ef81f90846107c45685cf069217f42d98a8d03d617cc2238ed504350f7e18a8d650d3225443308e8103f204640618a9115261a5434c85e90d8240a41e983df11ce24ac54186dd2056150a34cc5e903f204645488d650186109c18a8a930d2a40b440287d510361b04814831311c21a3c2fe8952862b07e4210841f0dae42120fcc1191522359406184a1092e299c0fc8315140a0d141e982010bd2413c3048831084e43a4402880710361d7c36086930d32193c3eb88f90c0a34ac462483187a60d144a8835f100a206c3608d470d26181432788cb11fe0adc1c190f0862b07e408c86db092e123c27384a1040218241648daf1392150a100c5d3142e17220fcc5c91aca030c54981191522299c37085d306a60b5c50b85e903f217644a841f995260d7c402881b203e153c1ef8a3d129e472c5414119906207e418a8d650186046453382010846107c2e48d3710ce2a0c36a8a0507a22a341588b2690cf20c42b683b303f204642e485d3062a030c20f853f013605b45a2924490630c5408c8201091e125c27388310dd22c142a14141869605023b0c97d106e0d2c3754315862a080408c81f90dd20f9c24b848f09ce28f4501876112d6153443383b50ab91d8650181f90232080451e8687062a1d8421184211062172450b86c30cb219ec37483e7092e123c27385830bb22e14481836d072615744364a0383f204641008a3d0d0e0c543b08423084220c42e48a170d86196433d865b0dd20f9c24b848f09ce2c144c9897f107e241c2c18b371b4a04041b6855d10e920c60fc81190ba50c5618a81f9023208042e9877b85a228f218ac6d5023207e410088310d0e108c00f8421004e107c3bd856d0a6614940af80e7010202844d58a030b92089469b85b30d86196433d8513062a1fc65358870862b199434688110dee0c5442b886d10a621444ce83870f6d0c56332868d100e1d7c18a88f5105a0cfc1c99310862b0e344ce87f1062a209a501c9931266259c41f902d068a04a46d949ab92fe24ac4be883710ce0d141c6831490cb1adc5c2477b823207e4100856d0ef520c6172864505d20a942b686190ef71a040598a3c8c3310742108a5684031b3410081f902321a1c061848f0846108424b84e70c321d8464a8e2114ce29a42698ce906de3a5c3eb4761892e046424784e703f2108420f83270ba6148c12b80c3083e2f3422b8b490136150230cc2010d0e1a6c32781f90232030c211841f11fe240c21388f9192a0ba415885c91a6e2362100c6870d36193c30c82010d9e23d2327c4230842356230cc6cf126108060fc80c3040232543678a048403030c0fc86450d9e3e54502892b100e0b2c3af80fd0b06427a0fcc11903f2186410086cf125d08060fc85a105ce046430c89190d0e1a6c5ba890304020dbc3274619840207e42d082e90d0e1a6c5ba86710846107430c82b9056e1d8445d8b3b113d1d86327836d1d21193e3388423083a219230cc619018604640fc85a10ce2123c2108497083e1b34273892909a62f3422b8b490c9e0b2c842464f8ce2108c20e80271ffa165230cc6cf03f108060fc85a105d204644c6867108461074367893105720adc4598b3b11a507e608c849f0846107421081f905da080436a877b06da1d84327898d1262264c4ab83390cee365c48d83c5078e0f340598533107a2aac28b91890f6e2f7c44a861911d9193e08c81f904021b543bd836d0ec226ac19f8423083a3e546d28811036e1bdc32785950f6e19dc4aa464f9f2a204437b89b101fa36940db8423083a107c2ca867711c234dc2e882c703ee193c4189189111227360638dce9357108c20e89250cee21965758da48ec31dec1b681f904021b543b0881d12611d8608c81f90ef619bc1b683390ec226347ca88070ebe280a3b0c1f90ef60db4432881d067219bc1b689ab107a27343be87611407140c17949cd8f6e0fec47683d1205622524d5c3390cde04144d54865823207e410086d50ef6200c15282b105720adc41a88d311da22cc0fb81d5132e20f44328da32039265e04d90c690cb13e41b6883d231222541d9853e906b0db440ec5031361200e1b6898f132624cc1af89b1102203f408281070dee20fc43a8803054a0ae432788b490070cfc499836d05da43c43e583d1123e225c1d4914314e91ede158881c8ef7030c0fc82010daa1edc499877b06de3a5c48f47b78daa1eda27dc41f048215f420e801f084200c4674845508b6306c401895706c614cc33b8c5709f6145a401c01f0062107c27c85031aaa32c23dbc2ed16e61dee20f8d430e27115467346978d2e263231ac2ed07222dba1bec2dd19b60d361248e70840307e408c80c3093e123c20e84970062139c374834d131e264c4ba84d30cc60cfc7ca88070ebe18d41b682f301fa080412083b5073a21d41be816714b21c8464442019326) (ReplayFast.packedGroup 6 0x163c1384429893e00c44e6816285970b4c2088319031e32f4250849f091e108c2108497006219dc32c86ab1afe0a6406381630fd215720ebc4a10846125c20f89c91c82182492140b5822e046406182cb0dc202d40eb81d5081a101c40a82d9876a108c20e866d0b29075e104836d0afa075c33c86770d2e0b644aa881d12050b661b682d912b6241c21489eb1b490b662ee88c5106a22ea0ebc423032a06dc0eb8b8305b2369434bc69713250b6648385dd120502d608c82cb0dbe1b8408b8423003e486416c8645016a49340ca40b585ca0ed405a864505ca186216cc11905961b842068407022e128424f842308420b641da8815073a1aac32c866d8cee02d605a862da666264a05ac3b5016a166e47c89070a9e214a05ac3b5003e00c4090849f073a059c1b6841d13623e5419f8805100e1dac3af859b03da1cac390890f12b6322405a8a4e8b37140c42f42d982320b2c370840d0816101c1b681170186123c211801f0ba20b645ae81950cb619dc2cd839f016e21242fec8c511a622ec42681071361166e24784a10846125c20f859b065e16cc30482990fd2057a2cdc6df083e0cd42cd81eb15420e6c1a490ff101a1d0c21b85fd0432090c46882af117117f622d8457041e15b4684443796420bda1cdc8b51136177445842f78ada46f216cc02d004e00c41cd914a8597045c211841d0066007c20f86710b2a050416582a5045609a480082e90ba2486417b828d1a690b2e08b8671084610742ca848f092e1fa409d41418846108419383331c4104ee0af848f0d02039c864826f045e0efc8a54117822e189c24b8117091e455a08bc1190276050408b85fc83f301a476e41178276045c08c84a1092e1b5c2e982010c120b1c8de41418596045a09dc11702761a242e486d7068504ee21b8081027607e408b86730232108c20e801f0842009c01886590d261a8431682d90dce388430d862910ba145c07e81491b22052c7fe8f430b7a15041838d2f053a1974463899d15420ecc210841f0282048c2914141a05a2014407881b1b32050409f86c1104e17c441c465d9262242c47a87fd13610b660fc81170ce6108420e82d90a2d18b608b86d7004e045c0fc841d0ce6108428b8d91046608947fe814901fa14cc2928423086e19643508693010204ec08c84a1003e125c01882010bd2182436d8e2110ba1a047a18d2f060e05fc0cf8299079613962728931124e20b432f89e889cb2674272883d112a342c39244e58cbe40b4402880710361d7c3608d2919fa0bca21bc13b064e0c8c25285d304ae160c553413b83f2045c339841d084204ec28b43438d1221bc2bf413b822e04ec165c6d90ba6080416b8353059504ee06184e501fa04640fc811712fa260449583d3068a1a4440788111b321bdc32e883702761b5c292820112c217a4094862d08ae04fa09dc97d12560d144c083d3083e1b9c09d83430c3618a422d8457010610040af8d25191a097421b465d8a6617f637385f38c5246f2272c0fd12fa020416c892b068a1a444078d990276052c41b444792fa24ac1a280810ba61b9c04d88370a4a1a444b0833b901e04a46cc813e85b3009c0a481170db2174c10082d7059728fc6d78410822f045c08c81f90846107c16c86df0dc60b6c30d815f237a020416585290136173c58185b3065e07ac00c83df088e0cec447444791fa157c440433b867622ac2af887886770cec33643df932a26044849279116d0e561ca8977160222621cac395111a156c44543958abe15844af42cb888e046416c86e30dbe0b6c08b91bd0842107c165822f06560f942038cdb049209c42918a5311910b2e08c82d90dc61b7c16d861b02be2cb41a985bd094a045c0fc848f003e00c48de8681082202041ef80b7102a046c165863d0cb61504744813302461d842728395132620f4438871712090e563468805101e1f546cc839502811396476882711b2068c42843df81021b7c2de86e3094a107421080b3030a0e7c28b863d0cb61504744813302461d84550868d100a203c3ea8d9902820e54472855f10fd0506420814111310e563ff896d0abe224216cc1190942125c16c86dd07be174c100815f1b26182218ac39f016d0b660fc8533018604640fc8117088e1b8431491bd010208bc11a8681094a128424f848f0846007c210841f05b202dc4d58583062a19ec7a083a30d5619645db845517650c564d68031003e046c18a87f113250c566d28909120e0f4c80642d98dc2183c30d8629237a08bc340815f0ad20e5416c8b250b0626044be892b11fe2bbc1e990f085b302cc0b5841f1ca208bc27c82d90dda2d6c50e8c7885b302cc16c845519d228341e242d9883e08bc27c89f119a9045e08c81f901860c543708117088e0b648de822f237a020420f84e50b06335c22a8cd489cb2e3c1ca89aa888f007c01380a1249e46f208bc1170a6607e218ac11706da07e436e83df0a660c521efc6dd20ed0c5600f802702be039c0508353082228fc100411786da04640fc801f0842009c20f86df0dc60b6c8de811707be0d54720811307c227440c5411782321b7c37182db237a0db40fc8033003e0c542238117013639040f283e104e20dfa223c6df0dc60b6c00f8421004e107c1efc0a106a6104419592de862b04644ba821b989226620fcc0c302322a440fc83150c52)) (q (ReplayFast.packedGroup 6 0x7c0138117016a18a401685c30c4e030c619810b014217546cf410b822e02d4314802d018630cc33886270dae123c00f92d1016e17546658542818702d408b8629005a19c42e1828b0066007c0ef862702be186c2da86d90232127c01380310d0204ec0598f59053a36046c280c3031e0fd2061c0b5022e18a401685c3003e009c31391bd0142057c36b84a5023200c47bf81470d1606741ca402d891e125c3f4802d043a123c00f802702be1a048de80a10186042c1f08e4103170e7418a410b843a007c01380a102321b8c299810b0166062c49989250a9e215a0c5c62d043a04342cd83410d22201c3af81190dc608740c5895b10ea0e140f6418b8cc60d0434888070ebe02d408b849f083a00c432a8387036e0bcc32685b5031e058c86e8a95086e19b4156810710a1043645a88a70a9e211a085c21d003e009c05081190dc614b408b80b5094a123c211841d0066077c05b8595247e16d432d810b021a1c941f5829e821b0204086898511a6241468581f103724b72086c01f004e04341f48649188a21ec0f582b3086d042e4998931114623d445f81b90c6a3692061c119022e00b48de821d003e009c050814f1b221a040af80b5091e108c20e80330216030c05b81df0b2a16d430d865b053a2a840c589d10dc629fc1028933114623d445f88dd15861d8a102c10d1136228411c889c821b2a5421b82b31ce1030e08c8117016a030c24f80310166059c10286e30a6614b40cf87250fae13ec1a08691100e20443af86f7045a214c42a810d1a9108b61168373138908b620f871319d10816210841f0dba269c842410b805a045c0858681016609bc16c83c68217057c016821d016a129408b8423083a00cc00f802703be0f142da861b0b2a48fc14e86dd080e19dc1039199237900b610e81170afa0464061848f003e00b40138031083e0bb46198b5d045a08145a380a11b2204e434080b702d6042c5be845516f108b608b8c330cf20874247801f004e1a048de80b701420e94700421d816a170c08b418f816a045c24f8031053e378c0cf40b58232007c01380b5043a08b42e8818f0dc21b7c0eb80a105ed0a5e4238857057221b20c7c18f094208b408b8671052e452c2e8821d016a04642478027092e107c3f4872d0c121e3430c472d891e125c3f4815f004e080c14c831b0c330c248dc91bc852f08b420e9224845b186411a809b043a02d408b81190842107c1168297059619dc1959216845b08b408b865d884610749054619845a045c10e80b50232108c20e930b24160b2e74186e0845b087405a81170232163c117822d052e0b2c17b86e688532494281865c8597123c24b86db09ce46f214bc6e10822072e19181ca843b0a94174818f022e04642118421083e0b2c14b821d0cf22d7490c85d1036e196434984290dc20b743508d350bd218641a48cc10dee1d1494a8741062624d446b8cfd0e591d061a492950626482230cc9951262234c48d88c706e21b046f2872c8853045c14b821d0cf20a9417484230842046416592190cb21a4c5ae81b70ba2030c250801f004e125c018841f059218242d9832f03d60064050934513162654476883d0bde2084041845518490e6e8e19294852f046408b82cb054a0ba40c780c30846108414b889b116622dc45886792432174432c839b07bb177445a439b8d2622c415286a111420e6c36d82c911562274269882087370f6444d82a50846107c16e88a31a6a0d141b885e920820fea165c423083a0b5c37086710456165214bc41d0066007c0ef92250735087620f84230412045c20e818f0066007c0ef85d10232125c25092250dc20b2430485b303d6102405a864d06ca1b7c2ca865b054a030c10e856d0d2e36ec22d8ce904962cd210ec2a5031e41fc34b418f822e15f408c80c30846107420f8241059619c42ca818f0dce0874135829709f20d8c2b68dc2852f045c16586710846107408c818f043a107c2ca81d50ba2125c25082c30c1216cc0f5921908420a9417486590d421a4c0db8c33016a085e373856d042e22dc44e88a11146227c45883dd0ef1085e10b8931124a4ce446e4217918e0d0410b873f0e82206c3be89210f9634a210ec119031e1b9c08b82cb0ce230cc05a82750166186408b82cb016a10a408c8497094219c4211841d0b2a075420f832924ea182413a80b307de0a5c2f4921908420c8c32c869307960cac0c786e7036e30cc06185230fae1ac407380810e4a0d0427d8691043a2014803895c89f735dc27d421d86be1984402821d10360ae436089908faf249c49a8561110910a608c818f022e0b2c3388423083a16540ea85d1243202d42be80c30942125c214885d0fae29f430447d78dce21742b48241093e108c2108031083e34d42d9832f064a19643508275016603640b3819d0a461f5c5aa8455251234523ebc7250e2e224a392c8a9116e158443c4717855e0ae446e466d914e249415688e0885302d413a92ef0d62039a0c7c11708460b2c338841d0b2a075405a81190942123c24b841f0db60b4c273815f031e49d43048a3f14f9063e169818e859702d408b81190dc20b4c99180b502321b84169818f197a045c250801f092e00c420f85d103ae49d43048a3f0822205418c82cb023e34c4214866c8d332224421854f112d19b6250849f084610846bf86ab0cb2) (ReplayFast.packedGroup 6 0x452c394817f082639a403b42a38942125c16486090846108420f91f50b660cbc291884507290876250849701260b24304840f05a6042c04b8027043a034406483b3054614f4153812b0baa054452180fd0cba06fc6428beb11f50a9e59989648547107c016810b02d6114c27c8dd92461087610e802c8217025c049849f006205dc373827714760b24169840d1eb20e8473d810a84ef0674016422d90da211c1578850833b12248de4177833a17ca09dc9bb04721f5a082c06913b5040e3f28e4e812f00c40818105005a025c1de86750a6214dc00f811d061a123c013813b25de401474e80e68277127c0188103020a00b404b83bd0cea14c429b801f023a0c24190864f0d42059c48e86d7061a0b940db86db19761a046618871108e0a5c16186610c8e41fa081c105012e0b9432580b302060c8417d813a8207041404b80b3077a05ac36b891d0cea15a404986ad0942127c2118497083e3e744dd868122920b0c30485cb0b660cbc19481a50d02107c91880430f85025e0168093020a08b408186d7006214dc00f8531023a1ca424780b70cea127c04b830906420d3c32786a102ce330c0bb8877109a0a5c438885506e2404a04bc105006208b40168537003e14c408e8277091e02dc1728453093e108c21083a71c42059c151857d012e3d545a942a38066007c0f1822b0d0109de33a82e508461084186830b06423882081c105045a00b400f848f016e00c429b801f0a620474394867505ca1b5c49881030a56249a081c82d0252215c250801f092e00c408e89250cc2040c87e84e913d2201404087b5197603a4070851d209e02345bf422d820a19d401685370126332c36b86db045a24d44928931105a24bc87e88051036331448585d70d42221432785610d16249a116c105077e19d436b86bd0d2626ec36d8b5719960b9401685370126107c295819d237a0a947ef827705ba08b45ae8937054e0fbc0638f9f05450a9e67e887b06e2220c2b0891084ef08ac1ff422d99fa231c2118033003e107c8fa82dd03c634d414990e50bd23efc360887b103e0dc4404891b121e43f4415420585660a9c46e411792620acc4594105805a14dc00f8031020a14c408f8117025f0f046984117805a107c0ce86db0dae14dc00f85310a5604140b585690126114c35684a1084600cc2108497022e16fc2e2860303ce39448de82a5058e0ba40978e211fbe0a7c2eb8cc70b061eec3d484d519ad04be8de82a501262d5c1b683ad154210a44ce88c70a2a1a4208bc41d0846045c8a5920b229606fc8de8cd105ba3ca414f4117884610841e0914b0cba45040df8e2104ae2ed2082c02d0a6e1b6c08281170d4214c442f885310ae208c337822d067a1d7c4038f9510e1045e08282770ad200b4229848f003e00c408d85310e56045c36b86b9040a05dc05b92ef05b209ac06b812e85b3324c0ba8cda822f00c400f811b020a09dc08b82058d72159a08bc02d0a62041435086db01261b5c30b872b1322240c497820512aa19bc6c74105805a007c018811705d214dc08d8531020a1cac12b8b7a820b00c400f811b094a217c429886d1046185c0828b7a822f09dc36d8093005a128424b86d7022e413c30486030b7e122401380310a6e14ac8de8359051a0a4c5b1411785b209dc36d8093005a108c210841f022e0cbc19883291c42067429591bd03420a943eb82391fbd045e211841f0b661b5c16c86db005a123c019801f022e14c417985c505ee02dc14f81e70bfa0f0c62342f785a246f2179c5cb1d2219c4211841d078646f42ca82c30e3d045e211841f0b660b6436d802d083a027c17986711d220f0c08b859485e71b5c2e542d984ee0b9c211842106d60da41968e2084ef127c018816704ee0eac7ac4277893e45740188423084209dc7108f5884ef09dc247801f016e00b4229925716a509de247801f1b3d087624480e0825f107c03b806520da1ea43c291651c262ff40978bee812700b410e809f01260a948de409384ee024c343869b0c9e00b410e809f237a027c20f82d71d2e3f7c14fc7fd1216354c4794277805a087404f8687084610848de82a505d2388210ec21d06da024c343869b0c9e452c32e81bf084610847108b8304920ba210ec2770ce6196c049841f08461b2c343869b0c9e452c32e85cb1a6e3a5c0df802d08a61b3c16e821d069a2a8466d850304a62cdc45d42778126107c21186cb0d0e1a6c327914b0cba172c69b8a2705d21b3c1a640938d96024a071c3c120f5024e343869b0126038c059819d25a20a9416882e91c86285413b40e381261b3c343869b0c9e00b4071865b0ce619c400f80310242122414591bd019a0a9416882c313661c9c4238851268e21c2145c41f01ce0a9474b8fdf047223d4485837910ad08e6116885306e623ca116c38506de215210ec8f912ae243c435892481c71a6c35e40938d9e1a1c34d864f005a108c2108e210d760f0417482a502be0a94192832306320db42478423083a122407190c90b2a08dc14c821d0c2e1c5c049889c843b263448181b91b4908164db892e8373288c4bd419d891200b20c7c98f12660ae445a413b88461084710827682330464499863511e9046608c89070706235208cc38b16dd045e134813a82172134428823910a9030e49988f50726215a05ac875109a1774436402d891e))) (q (q (ReplayFast.packedGroup 6 0x76444f436b836e20f44128beb03b220a21a9c02d083a0d4c16b89d1199a05d4983855686d30cf4016841d24b9072e102848f092e139c1bc8e43083e1ba41b481cb08060dac2e84379805a107420f8bbf17850dae16b8027092e0ecc72d89a4867b04fc211841d003e009c05090551d3a08d4119833d0b2a0daa1b9c2a30dd10dae1028421083e08041b48523064e0cac0a08c9508221b9a1b4c421083e0d347f58e42867b007c01380a1027e0cf411a80810c8a196c33986770cf61ba436f85c907ce34fc09187610dd2027451e821b06d2134c2ec897486d3263448182fb10d90d363618e58867b123c24b813f0677139c196413f805a10742b4856d027e0cec677801f004e028420e84210a2e19cc33b8a6509f200b42588c9f0466027466e86170dda0404481433b805a107492e832d805a291214cd2d908c504fe016856d083a33bc016841d08b2300c22c802d083a15b496382050a26390c34980fd0a4a108c2108027092e364409f81fb142e3ff40a485b904661f4c2f486c30532128c6b083cb147e0fa43708e21088e439413884e48533009c018832b026e031c14c413f88b2128424b832d06762594419834b0d222014407881b1b3204fc091812711164be43498ab911c607344b486c51d110cee22c843f130a20e41a5833b0d21081601684a1083a10840138497083e1a2c344863d1782413c0498bcb0a2e08142bf856d178a11645a18d9104662eec30a832d9496258a102c41d084218f428b8093083e00b45e0848f092e14cc0a584e7033b2d0c22c8bc4832b07940dc8d02813b081441f4093928a00b4250841d092e1a24343904f128625342f58bca808f00b420e92c6805b00b404e8047012606543bd819c862b15ac984409d832a011c049809d0846107c37085cb1a6e0c54495897d115a239c1e782ad164d0c5620f8423032a024c04e86e1008e172c69b83150cca2e242c185d9125e23ac526898c862b107c21181950126027437080470b9634dc45a8993031e23bc32f81ef0b0641fa186c2ad11d50c2649a899512ba21dc3338840832b00b4314819c808f011c2e0802c808f011c049809d0a8e00b2094c2b91351011e24784970fd2011c6198093013a00b437080470846108433c8d970b6e17140ca81b7033a0a9434b812906be203440887430dee0bcc18488b5185a261a184c5dd117e22f4570889a85e722c461689828253256c4aa85dd1189011e049802d013a1ba437085370b6e17141ac804702523a5a173c4a1092e181c785412987da1a9c049802d0a5602745b284a1092e1b2430381290c92031c0d283c9065e0b0c14c412985ce024c0168537013a009c018813702520a341e4836b03061a02094c9e321b9011e0188093005a02743748537003e047c2db84530afa128424b841f0252011c67483c5078e05ac0598f550d02317c13482c31896181c63192310fc230aa023c1290126027401686e90ad216dc229857d0942125c02383c5078e09040b580b31eaa1a0413482c30c0e107c9448c4d18c227943a640478126027437485690b8a114c5b2857d06121ea43c2842f05e6011c8a58b77048224dc9448cb2861312cc26a42f3885e1d340238ca68253027404989f2813b027401682db033902760498129013a086c51e409d813a00b40948da905e60b4c05982f7891e125c3f48a0e85e719dc2118033003e06542e281de8253027417b802d0a6a024c09486df091e108c00f8421092e00c420f82f30cee269c6cb811b197e0c247ce837f016e1fa42448fdf054a4b42184c42305fa0652182ce9702cd0bce0498a3d05a60bca10dc2d3076a41ea094c0931326024c17b897502521b4c10d4129805a02740498535107e0d2c3488093013a00b429a883f0a4e259c406880f1b3204a44838a6501fa2b12094c743012600b404e852712ce14d441f812906960bdc36f83e7131e25d420e866305f621d418288b506120a8c07e8beb13d206f40db820f12fe15ac58f4309812622d446a85ff0f16067416488ee860b00b416b819c85f70d2c39142f7813a14c401641bd837a2faa04ec09d05e7067401642a3876a34c2102c83b0bb220da0cec48f092e1fa40ce409d840a123c24b82d705920b4c04e86d5081a1fa4152802d083e0a8c2448fde85473a5c04982a3054a27fc1798b5d036e1ad417b8549186222aa17bc957118a229c21d88e085e7024c1518e9706fe33ec17942a38546264a179c01f0066078c4fd870112261524487409d85a600cc16b82a5005a0814049801f083e0d5404e840d1d2e1ac47ef89ff003205141828f7b03c50b6616c895b10ea152c4ba42d98d52289442f4205840a00b4270819d040a024c01685370dba0b5c16482d3054f28f434b85b705460a9c47585dd11710a9e16c85dd11ae23144128695054e073216cc99112aa20ec4c18695165e0a9e40c90fc854722d44ad88ef11aa17fc330843a840b00b404982050dbe0b6c0ce4277863e398210ecf910a45062e247801f0315081604984e30dbd05de438885710a608e46d2409381261214016410b925a0dcc48b40979ce2081445882b71145024e04b8093021605dc373410b843a1b64085421d805a027c16b91bc8217042c1528276821700b40ce84a105a60b2424b80930c12042c1dc816b012e00b4211841d083e087497780d71fbe394415186710b2a) (ReplayFast.packedGroup 6 0x181c7858166825f043400c813f0a7e108c20f8d37039a0b0c2e885c903aa265a086c09305f6041c016809500321b54366813f0a7e108c20e8421083e043469b81cd0ba217241b38357058e046411b869d0b1e365c1e2410d8daa1b34247801f004e125c08682a5012e03a40738357016e03240958a7502fe0542086c02d016a0b741158a31049e2e0434b88bf1172235408c82cc816b00b420e841f1826344422c8d0e812b041c00c86d5027e14fc211841f0136174469b8095016a400404b8204816b025420f8423003204fc29f809b0ba234dc0a58081020e00b436a86cd05f6107409789e3021a04ec06b8099031202d4423413b892e009c064802d083a125466480b30d31043624b82a502221254059810c825f107c2118019027e14fc04d85d11a6e051c083802d0daa1a1c17d8047083a0fcc7bf81a5232a03441028111265622c2088c717061a24ba04ac41f0846006409f853f0136174469b802d227a052c0a38081020e1b54366849f083a00c47bd80951a62043405a8099138e032c0b3816307da069205ac22d10ea21c432381f4812b04641be4019827e14fc04a809b243204fc29f80950296053c04d801905f6011c0838423084238842e9884f005a1b6c24f841d006219c432e89bb036e452c0978167138e05da04ac019027e14fc17d8047020e024c2118421012a05340a280b50282388433881411c861a4c016865d029a107c20e86db093e123c00f80310d3a26ec0888a3902ce3e744e380b7146e2132088c1b7028a0534013849702220a7c09d81d5016640ac07080e9031a0a9414781eb042d0506016841d083e06745e040b58942125c100904f016904ee24f829f0166452205ac2fb008e128424b8201094618247bb829101cd025617d8019027e14fc023849f012a02d418f832b025604ec3c08b06827700b424f841d0062058c4e381d6816b024c20f841d05f600b40838047027e14fc00c80950d3a1b6c2508033003e125c0a89089063a0d442e992750cba19c430481df205604bc09d40958846108471081410642054200cc13f0a7e0bec02384a1093e123c019801f0dc202d40c582d701d2039c00c908921860ccc13b826f21920e7c1d886ab047a079a00cc01f004e125c01881450032048473381b3012a2724064418b883e107417d8093016a04fc29f802d0dc20d54023801f006248642e885d3031649d4197832902a2006409081b30d3a15744ff914b0c9a0d920d9c40d030a03a20c5c02d083a0d54250849f092e00c42d58609147e0b244e4902b066a03a40a2818b0d5605a472181b30b1e292443d82a303af210c430856110ed02d6370813f0a7e0bec023801f004e026c90c85d1227a15f405a85ab147e311205ac14b005a107405a81d719e102d601686e1083a035c169840d0322026405a41d7805a1b840a380190136041c17d8569083a075c1b6820519de18544c688b11206369c9444205805a107466e41cd8846107c69b8b5e837b2bfc4758aff15fa23c2083c13f1b15024e09f8939129219844a2810701260bec3468047100a390c40d8693037a289c350894d121a07341ec88df19021b020dec945129636244a58107128a108c20e85951b5a06dc09f8939129219840ea81d9114a23dc37a854f166e248c42d80fd0545041e4a4865b0d1a201c3d9880d0f9a251432d8093027e24e4016801f0062041c07e85070c7213a449d81bd1296152449f852d0676047a0dec0fd129218fc32d8645005a108c00f8421006219c4710864f1282048447b8585037a176c0db88a51a5e2302083c2fb128a024c09f8939005a10741028671020e250465b85db0c2e174c46082d11959081617d88070f66252432d813f127200b420e8421083e252c1028cb5196e141c2a484b109d224fc26a893b0f4e14b4291878f105e048c81989ae820f18fc3228423084219c4710864f128223dc083885b1a62176c4604205827e24e44a5820506da0cf447b81070722216c69888c0867b252c4a2833b8cf23622102c94b027e24e42a7885b100a1dac4a286af0bba230469882a301660ea44918189121a0f343fc413f827e251410286730cee36244a54205827e0bec02382051c860cec4a4833d0846108434d86d51b2e252c491890d079a0dd4806433d827e0cec299882f12920d2c292893b040a251417d80471c861a4c00f8027129a0f8c2b080a1114a221c87d88051036073446f8c81018e1b0407383d30592248a19dc13f127e15ac19682fb891e125c8ab41cb883a072a09fc41d027e072e016841f19d904fe2478497027e14cc273802d083a0bec96385d30cee174424784970a66139c20f8205084610742108e43039649d469a832f063a0ca4786833b0296145a19dce43093e108c2108027092e00c40a881130676032404a918d02ce3da46cb86de8677039c51d80e085f704fc04d802d083a497417d41cb8846108424b86c303960d3217dc48f092e04fc299833a83971f4c71089c90dcd04fe2478033003e125c09f84e7067a15041bc81cb0ce619dc33d86e90dbe08042e485d307ce16ac6d582d71a7e08dc09181b703ce086c04e88651326241c17d88748397123c24b813f09ce0cf41bc802d083e10742a0820509f2108c2108e4303961ab47108c95192e1a8434e86e701fa0da461083530ba6487c12981b706d6020c459889b17d6)) (q (ReplayFast.packedGroup 6 0x22cc49888d30fa2083464887db07461bdc399891a8127058c04988b282c7058c0c3c92b13f2228a0b1c1f3055a0d1445690e90fb21a3a0aac16d0032165c03581b7021a171c1b6810702aa09ec2f8816311a622fc46a8e710599058e2f480190b8e183c0db82d50316058c3d48def0bc6067405981870da214dc2988308830f02cc00c86e305b214d47858186833b0b54139418b84fe063a0c3c1b706da25640c58187116a211c2a688aa831724cc42b854d1251061e0c58973030e264a0c5c341036e05dc40886f707fa0c3c6a083cd041e247c4158b090dd505de5958b090d0905562cb806b036e0434307810702ee062c0ce841f005a107400c84e31a3e0a940db845302aa3bb4065874b18421bfc6ad419d805a107400c84e30c1e316c6b9820f091230820c5c5e9020e062a0bbc177031f0064271802d083a18a468841778bd2183c0c5416d8032165c03581b7021a171c271860f020e00b420e82db0da6186c0bb816d00ca34442f8818b82c606d43d4416d87ee00b420e818b1a46058c3d487af0e0a1d6480482bf0582083c0b6418b87ee17c40e882be82ef0db446b83af07bd05b6016841d18ba308c06589dc82c70064229802d083a107c88884d709623482086ca3d0032108c210810d02c60e7437486e11b2e14c433e4163947a04342e582d10032027c250849f091e125c018816304360b140b386070fd20db4016841d01ce4cac4c6886d12062b1c390416380321ba41e384e1016603a2086c5cb05a2006404f930b093e009c24b8031075e0d3c1dd83a30dd208dc0b384e1065e07dc07381a1019101ae1b68597003200b4250841d092e01ac51e81630b960b4404f8cf9021a0ebc1a786e9046e13840fb8d050c0e185c683827f11d5058e0358a3d06da165c2e581d3021b2e144c98da5120d01ae3148107005a10740868cf900d6186c13f8d06821b00cc00c85c7003e078c13782f7003101ae00c84e30c1e1a0c229802d083a107c6818bad1a0a33e430d84b11a0e135c2cc859d0f521ebc3d38def0eb21fbc3c79235246e0afc12c85f90cca0f4c2c287cf0eca01ac28d8440820f0064019801f0482041c0868a350b8e056e0f181168283098c3b94117805a2922086c1070b2e04342e5814104a6093c08b414184920904019801f1cf2079c115813f04a6336a08bc02d084610742108baf19fe2ec4710410d820e090400c8033003e12942e386cb0db218a40f1810d02b6045c15981411255056e0168423083a10845dd8cf91c42098c66d4141805a197c0dd8119a20215c48388584821b041c01688ad116622dc451865f0ae20d141e98685101a20443e686f70b0a098c12d83fa820f041c0f8810d023206dc1a48249073504fe120802d091e108c20e801f084238841df80b704aa2d6208cc2530482041c104813b012a165c01684a1084610742108497131a1a5c2d08603132a17ac5e58e211a3504361208095020e107432e864d16ba04341b68119137227fa086c141021a04fa0a0c2410d2d04366d3810c827f26346d389028277108c20e801f0c8a49342ca4107812a00642e2810707ba22c2083c2410b2e006401684a10846107400f8421092e170432e85c5249a22c42d08603116e17ac5e58e21016b094c68d40958b820062049c2ad1261020e38c85a280cb00b420e861b1a25006600c802d083a18a430d862719ba33c467780650766024c041856b12bd024e016841d19de104c2b491771c1d020e20e802d083e33b46778cf10976020c21f80190c1e104c94084d90ab647842fa40838032183c20991dc80cb104c00c802d083a186c678841f19da12ec3b380190c1e1074016861b19e2189c677841f19da12ec3d484d90ad210740168497004e0064307862919ba186c678808300ca032413d8421083e024c10e839481271074016841f19da33c425d84130d7e47842fc4083883a00b420f8ced0976104c0348ec31abd0066016841d0842009c24b841f027e024c08382fb003214b429183b30246020c04a80c9065a04ec6018a1b01ae02d209dc02d083a107c22c8cec812b04fc0498107003214b40418421083e148c09182fb012a0b1c05a410d8bba241a05ac02d083a107c6768cef021a11644aa883b118643f204ac41f005a041c04980190a5a0bec20e801f004e028404a408385f602d4041898d025f0b1c086c02d083a33bc30b8cdc816b024c17d802d020e00641d988950a5a125c01380c9010602d4476898d027e127c20e803118e2286c119819719ba01dc1558abb02c6060c69888d2816b00b420e841f012b33b492e8cee8107041c04980190a5a20f4016841d003e009c05088b30106300a00cc107005a006436a86cd027e14fc17d8047012610740138497083e0254086812f0276174c05a82a5028202cc07080c9025629d4439815302b62ee434e818104d2054490f83370cb605dc0b688f51262242c7ca88dd07aa1dbc86f41778daa1b344ad8803120d05b608386d5164618c40b688ed113a236c1e6906882db0f3c3db82cd1556246a0a0c2a5005a1b54366849f084610742108027092e00c40a080e1019229d40b38d970cf228e404c885310ea215c4388ab310a10506016841d083e09b4619869d1d2e030e11c80c2816b03a405a80b3031e19b42a782968277128424f8027092e00c416880e901ce02cc064816d14ea) (ReplayFast.packedGroup 6 0x303a032c32d09623f9400c4047865a09040138019005a107420f806500d60b4c04985690912027462c84b3008d027600c8453005a107425884d50f4e1e3c896844317b600046fa406b8032122407480658396009c00c8453005a1074258810d00ca01ac16980cd012615a426a87a70f1e44b481d8be881270b946a286e880d7107400c8453005a304c282912c80cb009c016841d0c2e3fb460140478ad20064229802d083a107c6fa84d5008200fc3d48d03196a1c1417e80af02fa3462018c1210a6a046a013c01900ca170403281070032108c20e8027131a23446198903067e3e54403875f006219742ca898f0cee25540238747136207b441d80fd10da14dc1b94047931e240c1b68bd707260b4c696886c8063165c0328027131a041c4688c33006222c40f889031f2a20343a1880510361f5419f857d036e163c6d282f304320a9404080470d5a179c3f3875b00d624bc088836f1a1901ae2cb83f70d9e0afc4c88aff165e18cc2cf4047920600642118421131e0dec1c9891910da365c0598a2f0dbd00c62e28018804f019400c85c500ca165c01684a1091e107424b8031004e011c247849702c61682023c60302a9009e03280310cba06dc0838019054a009c16482c311a6226c09d81f10b424a5437387450a6214dc40888c521fa2092013c2a500ca00c432e81b70ce2165c01684a1083a125c303802718660b4c134826b00d6011c44f88a3113a3e546d285ed03e620141b7838518ba1f546a881ad0b3d01ae2508597092e181c016841d1262241447685ed02c2346c5e48e4306de1a8448d404783e24a5439f87450faa20447ca90ff11b218bc2f6859e804f00cc0138597040e0194018865d036e041c469889b027622e416e834903e216842f688130812103c46b81610e7e0cd409186368063041c00c806b054a00c426884e10dd20b2416988d3113622e41a481f10fe500c603581070d06165c01684a1083a00cc0138497008e00c436f86e90d0e103416482d30c0e081c46988d5113622e46bc90ef069207c42f68e97024620145e388bd07aa1d92018c06b054a01940838597003214dc04980810a6200c416482c3117e234c46a889b104a231487781f1100e360c3af81b7203a2d7445d4031803214c429b84a1092e181c01882a70daa0b72018c019083e14c429b82a5003e00c461982d3023e1b84785809d1fbe34c4061409d883a009c24b826904da193407090030191024e03582a500ca165c0498c3305860b4c37082e7013a22cc45a8ad311460b3444e409d8b2e02744c989070cc631a204ec12915cd024e08388d311aa2b9444d406b80ca041c2cb8019005a1284211841d092e01ac2ca8b5d0c7a191433b86b12656180c30380930a6e1b542958359013a1224073409d804e00c47bb80c7026d024e358801908a600b420e8489012633e46098d11096600ec16c856b1bea23240598c4e812700b420e86171842341410788b511561524453406b80ca006401684a1083a125c35880472656413c49b40658b2e01ac04980650c1e172c3078a3d05a209c43078a3d05a2006401684a1083a125c0e9809d008e4cac82786031b8e1b0c721867d059e151a04eca3d0032138436f86e907ce0b3a032c02d00ca26344bd865f0ae202742c287c5254d027603285970b9601940498a3d00d606dc08c82a504f202cc436898f0032027c98582cb013a15344b8409d931e263400c85370daa027449785470cce255208cc09300ca263c035812f0d6e336a032c01909c6107c086812f0b8e024c035810708a6104c0328d1d02ce06dc08c86b723ba33a208cc02d132625fc45a865f0231059e016841d19a600b420e841f02ce33a460c8a2900761cc468c4167805a107435b88b5041e300a032ccdb031e019435b816c821b122400c4093821a024c097c1070b2e18a409788d0812704340358597005a128420e849702ce024c68d861b0c061b3435889710ad633a2049c6b102ce0434356806b020e165c00c8453083e05dc04980651a3a135c71287a88127041c00c802d131a25ec46885710cbe1a34402880d0faa1f343e8868f0b0a22c40f981b7013e24744758d2f058a18140494177805a128420e8497178a348c30d86030d861b3c74b864f05c624ba0b3c10d0d5a041c00c802d083a059c2718cef02db006422984a682cf043403581070b2e26344bd88d10ae2172c32f802d123a240c7ca880d0f9a07fc2c241558fd24caa097c2d10b9504362cb860f020e00b420e85cb0d62043499582d1058e234c46588b9205a1f64881410d8c1e165c2e586b10942125c0978606812708e4504406b891e108c210849700d6024c086815502c238840b1c7e9008d058601684a1083a125c8278bca82ab024c2478423083a108424b86130c22055420681611c421fa42c04161803200b420e8bc509c248ba0aac02d084610742108bbb155a3882086c02d06da041c24f8031131a23441de83c10756240c4368167136203f45194093805a00642298423083a104c210860f094a138c7108bc50c36477c5e5406b8b2e006403581b7021a171c0b681550c5201940498163030e18a400c85c7036e041c1a28177100a1f5440d8161115a22d444e868f03d60c4c1f8901f116d058630787d10bc205843ee41638b2e01ac0db810d02aa18a4032816d0032171c1b6810712fa)))) (q (q (q (ReplayFast.packedGroup 6 0x3e466f8c6d082e01a407e8d87028233742578b8d0096095c03b8e53071e04320a0c4d108aa056403b91790c1e045c6678aa3091a124c79e87a7139e409208bc455022d03f609f8c6d19be338c0ab92f10fc2333a07cc13f09a2039c07c877f01f904365528f7506c21ae44f040fd895e04fc63984170962185c7928fa881f31dfc09f8c73225631c2032c0fd1ce9003e09f84d101ce03e466d86b7021a12bc24192f11ca6019482c8ccf0afa13e40a0931d0ab21f043de873b0e3a3bec0078c9a821b03e466d813f09a2055466f84b118da337422a815702b6183c08687a90f4e1e146a5878f1e363e946a7903b1936064c13d859722e63a5c24d415b821645620abccdf19ba115409f8c6d00d227d4671410d939e135207cc10d0c2e055c07c8ce704ba1adc97384531a7615f410a85e681f34b9c2298d3b0afa03e412e86b70bce349c3ee40f9a23603e46684157827e31bc30b835c821b1dfc09f8c7318de31c425884550c2e04320aac13f09a2039c03b815502ae337c20b8cdb096246d20abc077027e056c0ab8ce682b701dc25881f918de055e0ba861702ad055603b813f02aa337c636815919b9055609f815b00ee04fc63984b702aa339a0adc077096207e42588417236a31ba0acc1970629055e12e86b70902275209fc0cd0056032c602813f17fe12c420b8057095e185c3b38fa90f5215f478784d682ab092409d413f80561344065815f180504ee0ac91b4826f055c3788417227d04be122807682531cf47134127822e30f2091c6892475045e81c9124805744d401541078496389a07ecfb10e21019626889ce808f00dc01e8c3c8057011c61f802b19aa402438287a90e161bc439d87e50e1a09940328ced01fa048c2f482a500762e6c5cb808109a206a411f90a307aa12cc852856b0f4a106c20c81070afa3f3c0e385e5041619a4357879d0ea2038405c8288820f0994958927b194208246b685d9250d02de61f920119a901960238c3f08b600ac66a824d00c9011e07e81230056335401d8b9d04ae041c6768057095e049c2298d3b20b215f427c8511194215ac08b8c73016e154c3e087b90f7a1cec722871d00ee212c0238ce6822f006402b8aa5095e028c14984cf022e12a2093c10719da048c257805708fe3b8482c8ca109f21eb405bc16b02f602dc1368ce6820f048c0158cd5082a116c0668c73096e3b9207ec12319ea041c63980610056335407e828703ba3b3a091c02b19aa337c09184ff187d048e091845b19da114c0158cd519be083c01d8d3b0afa1902091c02b19aa337c107803b010213446b18ced01d2337c30b8cd524e63f4a08bc4af00ae11fc7ba8d3b0d4a1832088c5111db100ae08b811119da116c0159257187d04662a180950a8100ae0888ced007a116c08b82a5036e2e6c5cb80cd18e600ac7ed40bb9b0e01da015c061096e1e9c3d58d4b0dfe02f405d904d1eae0a1414181270055045e0888ced08b6134466f815f25ce31ca088d1eb19be185c88d8c3f048e42ac716410d89ae042e3d48def01fd041e2f484d1019a48c405481070bd2134412a9230820f17a42689231006e0234716870b0e0a1f943d48611213648dc3148e110ad21ab49298ce681fb093c66a40f381a24d0c60440e384fe083c12180f28187006407a805b006902d6300922a816719ec1a7830a812f30f44008c9e812b19dc735409388e242e480b847d0b7214a497e404784c60bbc8cf8af480670edc13a402d9bfa01da013c46b20f1007e23690788033006402385bb004e02544c38047005a1b744b6801f0a9a21a200fc6d313121b744b68093119a0b5400c8033003e02cc1da82790abe22448e585c107f100b60138985012a261c0238093119a0b5400c85c7115e24b401686d112da17044bc93011202153448a8868805b009c4968987130a26241e9802d071a4032016c019119a138c3078453005a107420f8869016633bc67690d91879025602380270126233416a89850032171c45783490b821b2c36c89791312440440886f7012a038c4344095925a0f4c80d840102160ab430288e8812700642e38033003e090404a815a808f009c00c8047012617142df8983119a176c4bc4093808e009c00c802d0942123c20e8033003e125c04b85b70276260c46685dd130e168432e860303be04fc05a809305920552049c047012e04ec01380190b6e23344c188af0bba261c019801f0cba077c09f85a1131219c415a8985125a024c298895320260dc44dd8916816b128424b8603005a10740de80b4812f011c51e80472282172c04b801f0066078c00c84230842107c06182e50c9e19d48468e210d261a841838093063a0d4429881170b66209446288d311ae22fc2f490fd118e481a061c047003e00cc0f1802d083a06fc6694097803e00cc0f1802d0846107420f869b0d9e34dc327809705ba06fc67c409d8d8e1822035c3b70821011e358810d065a011c0548241004e01ac2b5809c80d7090400c8453005a107420f8c1f00cb44cc7164047883a107c00c810d065a011c013802d0942125c0328c59016601ac30b86111a1e348416182d304da0334145860880d70064016841d0066007c20f89830b7e16dc0ca4065883a0064086832d008e009c229802d0066007c03287a70f1e44b481d8bdb17d203346098617130616fc2db81e50372) (ReplayFast.packedGroup 6 0x185c081410d8c22040a084c57d1d8d040e81e90a881f314642b140f78e063f72079c43d001d03c613681851c1103b60c2822b021903ae1398ac8811f023c8e940b7829603d40c08e1a815f212c07340978526048a048c01b1f8100ae1578a96802b4c3c01a400f802a00ac60280970466003c61f8b9b172e02bc30f8255012233b4075927b250615f42c8859719aa02dc020900908c2134c385870d0f321cec0768ca102f235bc35786b303561e7c27e843281db46e401181a901d903ae00a802b180a003c61f809704aa034463984b701d61e4c65040eb805600546028489012e003c61f80d118e64ac4288814b0b2233540208f6f0a01024600a800f187e025c12a861f00563014244823301a231cc25b8b9d04ae109483287031a96493c048857d009a052c8dc919506c6008c02f806f09f202f46bc811f04f619e416e81d9243d02be00a800f187e00ac602809701a231cc3cd8cf4812f025c07b4091802a003c0488c3e812f00ac00a8c0519be185c036800f187e4814020803f19aa3ff465040918212328200ac0af01e6187c04b80eb090608cc04880af012e03ac00a825501f203c494f40f984aa120c119814b1b22008c70d816b073103b602892b10a22052c2be812481d7025c05780f301d608ac2c8847f20c103ae00a802b17fa010425884171bf5005605780f30c3e025c007802b17aa08cc00a8483012316442e94015801e025c01580f3015e2f5461b80d1184e01a4241823300a22d345a88b530c3e0a94258841704ae13c40d480f9185e01147ea8077014e040c2be9283232a3e1c00c8d791f5e005476b87dd0e6a03ac07682830bca3f3c01a8d9d1af607d404889a28207120c119861f0ba503e6119805116a612c412b92b10a22052c8dc857d004601bc08f8d330fba1794523813d05f20a3480040f3815e03e411980971eb6040c057802b09a203cc0aa84b1082e045c3cd8cd882ab4c846354103801e02bc07c8233012e040c7ad8c368207003c057802b09a203cc61387e1188503e6057802b09a203cc0078bd517c61e6c60440af815e03da078c041007e3262057c02b015e2ffc036809701f203c437e8ffd02b503c605780f92642333a057c097005603e40788159090201b40288617048e095c0aa86fd045e16442bd82211d3a3ff472985330922124c79383430b9e3c0462285fb0a8a066c1f5916d0d5602bc35681030e15055604b802b01f203c40ac84b104ae05840aa86170f2632620b0c48100da014426780a51df6052c28892b10292364424982250b8616e48278dc70a7e0cd452f813482b312c40b086fd09f214440ac416182aa2ff20adc4f90866326a0acc43317dd03c607880f789a2003c0724019803203da0abc01924dd04d600c8134826f006434f4129803212a201ac019006903c609b802b012e03e4078806d2642333c7fe8129193504de015809701f203c42408617048e01b425881370b2208bc37e8ffd09f2173c2cb815902ae00148bd41598866329209bc4b1026e0bfc1238157007e32649588acb0afa1ce20abd1ab1e5d04de0aa8cd881e32ffc604841701e22ff42c892b117de04a68d58fdc81e34834078412782e601da07cc00f09a20394007809700562f5407c8127090616448fd4127890630e461b825b0c2e014425881270412089411a813704f604a42b59119256104de12d8862825330e430b8b5304ae134471a8e8b0ad621647d792a0824f049c2be856b212d049e241906081f300ac0078bd501f2310c61c8617012e12c420b8591045e09fc8e985971d8903e60078c39186e04dc6214097805603e40938097256e300c0688c71025209a411492c50e224942094d2b70962105c66981179bee402204bc02b001e03e412b8129180633741238117012e03e40948cdd0962334c0aac0410ad60c5a08bc4d1096205546698157007e045c64f4157845e33c466e8617048e3cbc38587e50fde48d42be91bf23a5055666e813fa35603c2094c25509a2057c7e4925b0c2e31b2093c4b1082e049c094845308aa3394133813f0466493c2be86f30f4a1f74381874f0bca02b40578381239905063088e16827f04a422a8ce5027e337204bc097143e31c204bc22f009e2e5403682211ffa31142a2819b0326025c03b413f8c2e385a094c129256e034463892c500d212c438887910f523f62094c4b1082e04a466e86171fae4142094c4d102be04a430b8cdb18da099c92d412984aa3f22093c4b11806300422a92b70086099c5ff861722cd03e6007802b09a22f546e18c3d025203e4093822904d213449428c270962105c800827b1d86353a07cc00f09a2370c61e802b17aa04a461d80f9024e187c1298229250a309c941913d0b2e15f481d87911bde291c2f2412789a230f49428c27024e30da07ccc3d1886134494280f9184d04a62688c3d250a309c9738c38822f03940368ffc822b092c76740fd849604a205dc617234d003e015800f01ae301409f8be301fa105c03481151806212c05d4115822e2ff422a822b068e3c6c5f78185021b43cc21592aa81fb003c06b802b180a04fc5f18c0101fa300c35b82531402114c69d857d022a179207ecc01082e12dc22a80fd1812045c5fe91b522f201dc30783471e362fbc0bf80f5200a12342488493060a375207ec45501f33e4c3d89110801f04fc26880e7001e)) (q (ReplayFast.packedGroup 6 0x170c70f848d1d5904de29489d68177097c1b140498c36002a004d22f2545000e0b98ddb00060022022c049008900660df8fb88017002c00c81c7034a0254007400b801600640e381a5001e039c23390591a76273c02b8f83026e02ea0b0d28902c2062a0e3c00b038e002c0e88ce118da15ac66e8415133e338c7c181d917fd074600781a482c3090479f40e9882a3e3481b401981d2002c0b08019034902ee6718611017500660bb80e5001e071c028847520f21484961916b00da00620e3c15f19b906ce84d8df1201106960058ce0833b37dc7ee41618016338461c8cdb0233095408bc56b021102ee4b7899e809f013c05d40ff9fe244ec8c140bb845e11da022c583239e3e9a005c19d0366002c08c81610c2e12cc85287a90f4e37bc3bf80ff0176011413781170492233a022c00f008a447468d40ff9bde09243b380ff119e09bc64141618366067430b800b0232071c85287a701ce003c022911d03a101162b5861702c211cc0d2804520f1074630b90a50f4e1e843d787590ad612cc6118d0704b6083c15e827b08e604f20e3c617096603cc85287a90efe032c643931501963e0c645419d833a06ca081c415020506ce00581b319dd061e2a181870a8106ce0d991bc838b40dc3df8f1a8367002c67781c702be04640d981c519d209bc7c1829d03fa33da0e2cc75082a13048f89270836707147c18c8f0c2612fc0d941c58982071466b41c783ba057c0828c74838b160c0248415232506fe37483e70dbd06ce20a91e918f1061e27681348233061c08c800e833b105408b41198d0203a40c386170016067485287a70366046461441b38c2e42943d387a10f5215ac25987490ece004c7cc827b08ea04f20cec7f5030f002c3408cee808b165c28c804481d70674958400b801603ac2b584b322323c5a075c00b01d6003a0b0c96f208d03ae072800b0ad60584074846b0c2e12cc85287af0f4e1d643d0813d1092009c13d82bd04124bf429680ea82c34bcc074413f8afa3f4a09ed079218a3aba098c17b031504a637480b50dcd04664ed800d245104260be8a2c81c72a7c1568ab08143133483c92c30a4a14a42ba8129023100561e181be8017002c00a80a101ce025602b90cf0129028600a911b002a002c603847f1a7615f466b803b03ba105c8d14045897e1e843d185651d9a44e200ac0e9001700540228f8301962adc24190591a764bc4028813718ea002c3098cf6801713040398f830b0e0144241800b1e9a48f434485b91e02311466b8cf703a2096c1408e9907ee4b3a005c4c11f0614a466b8cf704b6002a022c0150142120c69d857d25e23b840658c75098204146848cb913b601148c7800d0e35028600a8483019602842608d3b0afa02ce4ed800d1f51028669d857d191a105c25c8fa8802b04f409f80150c2649c200cc0e30b5a059a00acc41027e0054072814b030e051c0a7861300a2120c052813100da026c90c8f2f00323ddc71a80a1099e2a9430481c71ee9028624684930c0e06cc2d5816680331c0c7d78d24802b0394241805100da02841128209026207c409f86130102109400a853f0a8213e428485110ad2061c0598f2f0e161d6467b84cf02122a943fb8167038a17242d28f010d861f4c13d80c704e63e1c15d8a5500322674348829902c107162dc81ea8213277c1884015844a01b405280510906006c00a400b85020144241847704120af424e87550ea6002c00087370f46071408485f683f313042c9413f890604fc2c891fc83a31b14373413f83e2120c0408425027e118c1398ab4827f07c43cc880f027e039409884cd03f215a40e88c411c2e33a20fcc131155216b4039916b00a2009c29081670906038c13c8acf06be2af209fccd7188204fc0ee401b805e006a0f8c25b04be312a0e6c40b080e07320f3c5292141076623985a9252e1724104857d03cd04de03985250a66113c2dc8476812b028c25784cd08d2416469d8079089a169c83c80950a521634094c1370a4a1b7c35181d902510746239822713ae42dc28f85ad0b4e38843748407081607420f6c47f0eee3b9c2d484cb002e1a2c28f85c903d72a9497c8ea481c7147c96185a722d638848d784070a4a1b8421c86c51d4902fe30980e28107020c05f41c78d4a04a20dcc4730372071a0ebc51f089100b6054802c8037006c0eb41b18d0e06c204ac68b0129079e22d844a834b13340d240c3814e030a0f2c0590af107760078cf2835b3a5c0d641d98d0e1a9432c84f309de14fa0ebc4f5026b04d429141d394ba31c20e8c073037211d40e341cd899603ec0e5c227038f3d7c7d18334837f27f467441bd803646c20d5c0fb035506ee0dd8a1313960ab44fb41bb83760ac415789c0837726f415c89ec83731a2c8b041b59ec2047a0d9c3f307de18220d8c6731b1906b60d6906715862bc41bb8af8835b0fdc97f9066835745147af8eb6834b01e4961852b08a106762be8dfe832f3e3c03d8231252d06562298fda801300247ae418f8082449c0e384f91cd9062e2b587df2149061e020803f195505de175858082db3c8479741679d1231120b1cfe100ed0586054916d13b1049601e860b085d017605380f5054a0bac02e826905fa04940d8858b204d056e115871e82b308ac7f7415782ae1da20aac509086904f61178f26824b46342869154822f) (ReplayFast.packedGroup 6 0x762618613041a04c420a8e2f01da084403b81231f5207642be801c842347c493081d8841b12bc30984c31e4a02ca002c2e91681000626182871cfe095400280011de5046612681188417048c03b40ff81fe067a0dfc181037d0616261818483db0e244e940298c3607b200dc0290035065e30f8196840f1244273420589860a1c6ae930484032b7453d82b915b100be2be802e83ff083c07641f18c2627c200ac76d19a9001e003801482e3001c0b841eb800e2d220f3c007169507660038ce883a3001c63141c9800e33da0e3c007173d06ce0038ba2832b001c620418b800e2f420b9c0071749056e003845e82ab001c22e4141800e345a09ec007184104c60038cee822b001c651410d800e2f3a083c007180d040e0038c1481e7001c60840ed800e335a04dc007189502560038c5a80ff001c6294073800e31d202ec00716d9009e0038c7e801f3384003c00700ba009c007807300861344942841500fe3e3c9078c76804f009c3fa805c804f009c003809501a2337204ac02718e201fe02e9227000e003c02e8f83004e056a02ec00700fe025402e809b0196009c0818c7081371dfc04a805d004e040c66e4095800e035c03fc00700fe10540078f83021a310a03fcc3d004f134403f8049004d01fe003853b004e01fc007402f822a44840834027801e009c268802f012a0392017c007004e026c9798ba70966001c235807301e631dc5d58cd90ad6402407e870324d208cc71180ed0afa402438586f10fca1c0c13281a90b1208fc37985e5050a00ba079c00701ae310a04dc00725e6001c079856b013503ce06b84f081db01cc2358ede8137001c119846b23f24a22013c00709a20344013800a812b002c003846b20b234ec03981730b6a388c294923c804f001c23592c3004e01cc2de85b503ce388a003c131012a03b400382a50135025600784731552447404a856b0b2e03b42598007208a1ebc3d387ef0f4233c40799138812b0254007413181da445c003409588d234ec96185b5012903ce13d813c81db15ac0988fc302aa03cc0a080ed08a6095c0078b3f244103ce0a0819481db04c49738131096e05042b584d50f521e143a68f1b01e605540768131096e05040c5856b208a1ea4382912917a904c60a084d103160a940af813100922fb20c5c18b001d050622d91d5028103b65fe80ed17dd04be0978c6e831713440bb80070282055420a8b3f0ad64b940c540f382aa050400384d102ee06cc2b580f3038e12cc35b841504a61bcc7f187dd0f4e17942138fda838f056460d41b38282001c0cac56b082a062e4cf8c0882eb098c2c186b7082a1bcc89b416180861054128415580ba040c003402d805a40c20a0c00708b63fea098c415021904661338c0c818709941338d00814329747a84007801e02840038cdc8143001c061916b014a13440bb846925864afc2578d3b20b216342da80a0821305d403b40c3800e026e26880e680bb1344025c60f0015001e003800e805f1acc04d4007809600bc08480cd005e012c0038ddd0211001e025800718122f546ca8154800f00bc0258007021230242b5805d096a18445ea90a717dd017603c916b00ba030c7c38a6c800f001c08c8c1c800f18446008bd502fa38440038e94821313440bb810900fe302208cc11917c10426084816102124bec234905909f218445f78131180104260c581090ad606542b58bef02f205020cad2a90f3606cc5f2418b97a6184425a90a50f4e06166a5828721a23df2084c10917a905562b581418c2212d44cf8007229904260a0879b17cd012e017804b02aa003c23390790a324b0c0c281930ad6042484d41858b2e4704757827b0592480c3f787af213615a4094410982121e9a0b0c26d1c1205ac308846720b213e40c541559be6003c234905909f234ec2be86110ad60582085c46702a9012e017804b030a003c08580cd1885042e2b580fd19d6042c66c86fd255213e481f8ca48217402438591bb02150616017804b1bba003a085c56b09661c0c38287a10f52065409e41098f4212cc2b585648097012c01740fd84ce0422025c4d10096038203fc4cb08ce089c30f85a900fe371c0cb404b809612bc26881770216003c08b80fd1f12329207ec0fd001d042e63b800f09a205dc07ec4cb00ae11a430f85a9044e065c5528dc6809701dc26881770096042c00780fd095e3e240ac8ca481fb003c35b84671a7615f40ac80fd19b1042e77c800e809713440bb800f10960564675402f9806012c066802f021631c20b7c4911f01056626584730277089c910412384a604ea08bc16f0b61042e10892c081f311cc37080f920f1012e61e810b0096048c6728261022d048e67f928d022d042e601804b0216003c02584d102ee4a440ac8e2d0e161bc4851827b19e2187c09192e482b32ec49728d06821700dc6698265201218443828fb71c39026e35790df0836106431d404b8096056404d8c5d18aa184408590a482b328dc08b8ce48097012c61e81591be5056e3cd8cf082b3300c17e8269006e0564840857d04aa3f2a0acccf105261034311815a8097012c61e409b81e6316404cc22b0c3e4a5a025c02f1806026412a921502b20722017c4d102ee003c6788b9525c90076137804b030a0bf461a801d005e026c08d41bf81fe49520d2c5e70afa38fc21c41738b7a))) (q (q (ReplayFast.packedGroup 6 0x5cc5d0805b0a220094083803701ea13046e980ab03261c2c38187090fca1dd46a58d691e0e09ec01481d90d6e099c01681dd09963e2423380fb0922124c0d281690c1e0d6c30483970d8e0bb40da402d804200140118025020e130401b81028053495469984911f120772012c0f50296386c0b580b703b22e442b48aca8047008408a81790042045401f80ab0e0613045d080051a6600a40ee4021800a00847d5819480430014079819500420454011811700ed008e05184af00ae042c23390590a1e132c1138ba11cae0e3c69d4021814e04540ee802125ae01da010c005010202e4057811503b205ec35b8417000a2fdc27c848a802f15f405d4005808a0014012802c800b00840118131000a2e4c00b4023804a0114011802d817214ba011c02d0042001415282e9002f1894265846d044e435c2d48ee7032e008c00b81d70522371c7158e5525c2048c29685c90cf2047a016c02108e6008402484cb044e0a9417492e4804b3e0c0104009839a0022010c61b0062011405480b901be01140548021005a01640c680b9006200140a5804d090a15b40298efd1b9a061c00d802502363ff40a48f4080b300c402280a90172037c0028045004200c401684c7015202e40a5856d0fd2014c77e84910a16144c2918277026646444dd86e8805b00c401080450152001405c802d064e195c29180538ada037c0a581e8805b00c40108045000a084405480b901be1214263804d029615b43f490551dfa3734248818709f2142c01285231ffa04cc92a8dd7005a1c0c0348cd4805b010c797802c8063008402280a9000a014c06e8ced172600c40348703146e38b460140318042131c00280b900b200c402f40598042014c02280dd19da02e40e98fa50e221c14601803702c5014e0108045000a0374029807100de03d402c4071854a0ba492b807108ae030c8328703082a48a2038c11920ca1c0c60280698f1e352c26387e90926413c2b684bd00d2353c13d86070c12165c2d586c7088a3d8428c81e880df0a941748485045641842be806f09f209541b1406f890a08ac2e885ab098e1fa4249904f1dfa38cc0a28f61051a027202cce7320621c0c6a580a11ce640c43818043082a0162029c045000a008415282e901ba014c02fc485098e15b420687e90dce1ba491784930d8e48941118f611dfa142c0d882c720b501666ca8099097a3caa029c2a505d2010c24284c7015202e4115803121e648642be805309f210c477f87831b2a352c050405384d20bf402c81df035e06f471981e5028a3d8414684050e3d00860058131008a495c02f804524ae114c0298005046646e4012814b004201349279283043a15d42ca81350a2614fa029c045000a04c492b805300bf041c22b81dc80a702e4115925708a6486402981d90086029c2bd82a502ee052c7fe809100be01c40378303027a05f47ae81931e5a3a5c4dd90d2827b02a452e81711eb9029e05c84bd1c8d014e11580a904d242bc0128ffd01c10116029813b008a30f2018c0f500b2060417e918322aa06fc0188533040d014e0988045808a029c0f18005027a02e40bf880b01ea014c030841501b605640ee84c10de6069a0f1c07700c210546c341a788ae3eea0cec4911eb104f609d8048814f011404080b901be2d3c0ac8c3f08ae065401e819c808b03cc09d80f303c62f5420a8c390982011452e813c808b001461c80451876097405384c10296013420a827d0ada3b5c7c190551dfa069c2858134808b03d40a5804d2306060461b811d09f201120f1c0f301ba2f52079c19501e6012209ec24904fa3b6c76b87111b9503ce06b8106813339145fd40058132327c00280f30152020405c80df000a026407980390cd62e545c984c125ca33b4081c4171e5503ce04c8131098e4c5c61e4099800a03cc04c813d054a495c174845702b2328204cc09901e6040c002419d844a1bec3c18acd085a04e49324103820604f603089db193504163b8842e8207036c61740f3a606001404c80f301b6130415282e9082a056461f84571fe903ce0408485045a02e406f4099822a001404c82e901e6115c0ee8159001d03ce26084151fe902661528048800b001404c80f3183e2fd408181051825040e25e8417020606745ed410381b604f2079c0f3013200146028bef097a40ba079c0f3020604ee25692e28207040c04c800517ba276c5ec410381e6026406d8bd481e7041c04cc103000a03cc1088098820703cc06e813081e7001404c80f3020603746508a211935040e981809881e7045404c804924ae114c0bc850325d2187c0768255230215f48fe4099800a026406c80dd187e01a410b409981320122059c069097a092440b822101661c44104857d0e92078c0d38f968133035c0ca40059f06300c0818f8301e6026465480050276079c5f88bf323e644a20f3c13b2536079c605413b8afa086a002cf83054a001426580f308da04ea0f3c5030175040e11c80f381323e0c09e80f303ce040c0258e2e83cf07ac0f392e4813302641148f8303f22ffa114c22904733e0c236822d17a908de236822d895a3d2a114c0990091089625e8d3284430924866421d8c863ba210dc46f0b5218742e4421984b606a494391211f2d085e4ed8c38842b3e0c06f400384aa000a108ccdd143e33b2106c4f91ad5048e263846f0aed) (ReplayFast.packedGroup 6 0x20e00084f680ff0004931407d8002309a03dc00116d501ce0008c6480e30004633406f80022f8a036c00118d901a60008c7080cb000463b4061800231ba02fc00118f501760008c7c80b300046394057800231aa020c00116d100b6000805c804f00045b3402380022dc200dc00116c1002e0008026800f013c011801b000e00b4020800b012a45fc0e8400b805a01040058f1f0391002e093817d0016465c0ec4041809e0344007402d809e0344007801b000e01040ec81c900ae016409880431e12091c058802d0015016600d819480af006c0ca81c9000e091c093813100863c52020c1c9026205840ca402381a2012200dc0cb009d002e0bc8114800f4bdc028800700163b8c7028481086a1234249804f01a22124139857d0036008c076804f01a2020402080ad0e161f9437891a9028237fc8918eed0bca07bc2f781f515a1008e424807f0136070c0e8401b818e1832005c00707e61a1c02c804f22de3a24027800701a2120477182731c0a0fcc02c806d0f1236440a78d9b0342002c36586d3228606b40ec4007809e01b40288481086a12340648e0500b245bc05280070046297c01a801b00c216d422640238d160c74194820300464b0c00d4007809e01b402880d1090210d424680c91dc6381402c916f000e0cc418e832903ee008c6c8800b1b36013c068884904e614e436e86d700ae07b41e481d880af06440c4815d00ad001e027806d00a2034402f8481086a12340648ee304e63814746829b23660c6c030858d0b8646e429c830b0dae001c1e2819080c3013c068800a80bf1204027806d00a2017c69e82950a8a01648b7861b2432059a02fc04f00da34f414a84cf0a8a01648b78051013e10d421c8493046a0cd42e1904e80b3013c068806d1c0a051c04c878880af09cc93f404f800201ca012cf7d039100560008faf0de610546434003890a000a002c6270dcd000e31385d08003000c02b8025000a0004256856d0c4e492c0278065002a3012027c005000212b4313856d2496015c0278003199e1f8466f4003800a11ec02f8001000a036c02b84c3004a016405c80030002001406d829d00ae0a0405c8a5d033e21f4041405f800a11ec0008057004a12b4551805f00c23bac6014061898610547a991f11801017e002847b0002036c02b84c3004a016666e806f17fd015e0018001000a036c67180251dd63022027c00501b60002017c415082e33b2012c00101b20012000c02f0002009461e402f89821054002802f0006000462187670fd6037461c82811daa44e461b8597045e189c941402f805e130c02b8061000200940278c3c80af00045ea4055863e0cac03d81b880a701f42d68abe809f3b4c38c8eb2809b414c01f4025804a00be00080031885009600280b9003a0014000847b187e1f8461b401d895615b4925862b00a500160008195004a045402b8287000a297426180771dea1cbc38a801d01820184083401d81ae0072002c04d0262009408a800503b2015c23f911b1a7600bc076404d800a0764012811500ae130c0744005803a035c4258004804b00940ec801d01ae03c4002c0570986041c0308287017a0014388402580ae130c1b68025021201340768175022204c2026c057004a04240b5801d098609ac80280d71c12124408381311fce064c75d4025803a015c26186b7041605fc07a836d04a6035c0838061040a03b41359005033a279a00ec00f004a015c05c801d01cd009602681d9001e00943ee87e31ad21e8c02b82810d6e38f408a817b1a96130c027402580060092027cf7d0aaa00342af80c0809b013c007804d04b6015c309828109863f143ee87531aae0af42be8209011d013e05c80e6809b013402b800f0c260a0400180b9022a03b403b805504de060c551829d137e1234124813101ce140c059822f1536077409b8476809b003c02b828101de045201fc457085d00167818130800301a402c80dd04aa00049198070800309540008071084a001401f8ce319b2052c021804f009900fe0388583007e01c4212800500860864671403f841200fa026c16d00bd00fe000814b009a01c483283630e161c1c27c873b0f0e2b042298091023a05ac0d4818e800301c42128005007e00049458425000a00fc6524001800232ba038c0a9017201c407240998b86002a038c4c10b2600fc64d92d519b901a6000806880df3e8475a406980de01c4034841509823cd2038c003007e329496a81c880df000c604403f800600fa029c09301bd00fe02c803f098a4c7c000930319e100fe029803f00bf000c67a403f8006014c01f8069097a105c02f805300b211ec66c8df71acd01a60028cf0807f12f4029805f084a00141808457007e09f4671405f80be30140018c091a9a3f7202fc05f00d23f743818d4b1f2605e40018f1919c501a606e805880a7017c20b805280bf3f743818003030a33d202dd0d50ff5016600080578006072201fc03f1d621c3c38887050f0a49ac81840539efa03da022c4790fd900c63869128805b45540764029839202340ee4025a59a0722011c0a502ad00861238037097e3cdc79780131e39000e00283db0046297401080770982000a011c021000a008c288805b01ea0094083802902d605f470d812103b204e417e80ed20120994381821f1a96114c7a8816f1ecd00a601080050046)) (q (ReplayFast.packedGroup 6 0x181a02ac05d209d001e0038114809b150c2e983570b9214e40968d3e8087003c00e8035806a008a00ec00f0062010c02d803d1d421c0c0078045003a435c02c91e700b5004609486df011a0ee40089048807f15f401f4045801e00c4022805500b6115c026800d0ddd013602d804d0412003424c404d8afa1fec0074045801e00c4022806700b6115c01e8087011208240488783009902467d78044810f003c01880450df612e47fc805b80b6006c007406d88de01b2025c0770261001e03b8131010e06540038023012203b402580ea812301dc95a8130810f01dc7d581308017043c0054033804e1fa2008c0110065012e008808680930044025401f80220122000c01f0001023e0088996811b004413b400d8022003203fc769000101f6961800080f741e400040799eee000203bc0010022057a03ad16b000101ce554800080e34474000406f9d5e0002036d0ad000101ae2d7800080d31fdc00040659a7a0002030c0c50001017e03a800080bb133c000405b8022337202cc01119c5003e008800e80af004413a40558022337a01ac0d30001002e0058034809f031c000404580223142021c0111871010606580008063033c0004029899a0002013c4c90001007603c8000803700c4000401384e600460008027003a01dc00d80d100460954716870b0e061bc47d781dd223a07247be8013002208ec13d8eaf0326376a013c00101aa00040668194803b000400d8629004e0a940bb802925ca077425c841701a2008c00e8f35032900b6000831f065606643b44029800200b40cd81990326006c00e8195018e07240008629004e0a940bb823101a2008c01b84bf00522aa423985ad20f235e4789851905ba15a42b282411e8a1f1a016c01b003a065400080d1004600dc00d8629004e0a940bb802d097e00a42668aa908e616b402a8eaf0b4e41e46bc922d0a3e15a475080fd0e0607643d08e2101f100b600d81c8804f0004047808d012e062a00ec0cd0001006e06a8000801b09544da400b814a0006000800b009e006c03e856d090e13e40068dd704aa013c2b68001090e13e406e801b00fa016c1b1400d809e000496a80688017006c02784850032002c263861d003a124c827800d01be488402c400d809e1214005856d001a008c00d807d0602037a00ec00b25c6013a00dc04f095a12147a580d90015003602784c70c420032000c01b009e024497180008037013c00d8023004e037400e80728037009c00d808100fa037c1808058804f000409d804e8037009c027846d0002131c113801b2441009e0008215000208dc0274001800201cc034800b009e009c06c807c804f140c0bc804300c9007603e81792062025402740018002013c00e800b01260162000c04f07b6009c000807c804f013c23d8057253201ca00ec3db009d00561568a88801b0244273400b80ca000403e8023006e12fc0058eb904be184c70e870b0e061c3435986af0fca1fbc7d78f7d1da6178490d841b001a10642be8015222a00b40208045004d005675c870b0e76097c0e0801d1e61002e0118065000201f4035800b013a013a005c07d00d6002c00a8060803b1be402e40158e063ebc00e8703097e00542b6862b0122492a02ec79502a9007600e80588017002c02f806d0e063ebc02e84c5263d01b600592d500e101ae03684bf1da61c34180806d009e0164314856d249601fc818400180020192021c4bf082a010c7698f7d09161c343c180b10bbe10c2030c0e500c20382018c4ab2635008e0188023181100c60358c03020e01bc067803117a901ae1ed81068063041c0378023181200c4602807921ad00c6083806f01aa3dac5ff4023820e01bc26480cf17aa00c460180230ad2397a018c10700de03545ff80cf17aa091c20a84bf00463b4c7fb870d013d008e0118bff097e01ac60180311da501ae03586b30d5e008c5ff8247020e01ec7be87031d964b545f7407b884a2ce459e8107082e106c20c8c050f9211943cb815b0ada24f2035c02317fe091c25f810720863fdc6b687e3082a105c5f78d691806301410685508047041c06a806e8033006c00c83db1726006488e80cf07b612142b68657064e148c29c8f4b0922191428b8541022645745a7841500862e6409384b91e55006600c82eb17160ba406a807a803315b419186510d92129400c84c9019e121427384ab17522d3c5c9825f0c26129402185731c3900661528323064a0a84011856d0ca21b242528319000a006403581fc80e33f74038409f8a9a40c204ec06908f6402402b409b88fe2752043c1ff001d0186068804e8077115c04d4001809e000401d847b00ad00ee04e806f01b602fc036400180d2036c036809f000201cc06d806d00d21054256808700c2462c966400180d202740378001095a00ec02b80db154601b403091ef08ae499c02c403b80d2140c0f8803a8003000401dc0db00d9000600080a10c260274037806900ae444c107803b027d0286000809fa2fe015a000c2a50bd20004137829d0c4e07f2000c061259a1f746b88000813b0364027409b80ce049204cc653211d02563838787225e3b2402dc0570afa016a03fc091008612440b5817900e6049c03f925517be0d6c12a8ea10e161bc411f81a901fe015a048c4ab00d1023e8b5810c800f013c0038511250a04c2000c001025d) (q (ReplayFast.packedGroup 6 0x4a40064007805600140168033092601a400a804300aa00040228eb90e1235a43858759004e017c18f812b025a007c0058539041213e402780031a6e3c1472c4005804e000402280070056004c75c870b0eb20024002805f025604b40058539041213e400b9060800b001c01b80270066124c0348001008a004c75c870b0eb2002400a802b00ba0d540028040802b01540a2814d009200ec2d580588027003c0094007801e004c0008045004a008467a4001803a000428f8073005201d4038804b001e00b40118027002a3ae43848d69004200bc67591690d6e40dc2ab8ca509f2001c01f804913920f940374009804e00e401f84f909da02ec291857d00be04cc01e82090015001e00c8008800b00140034041809a001a005c00b0081005600a80068027004c003401b80363bba01ac035000d013e00d80988007000c003404b80a6001a024c0191ec1011e00d8ef080030004003401f8032007c03f4043803619aa01fcefd000d00f63fd80068077006403c403983d2001a019c033000d00de31080068063006c61e402f803633c2016c627000d00ae2428006805311b400340278ada001a012c007087a011401b803b2252082438387fb0f0e00fa011c0070032014c236802d080e102c01440198032001a00dc01b000d007e013800680131b9c37481290d3601bc1f9900300b6002490e86bc8017002c003c043008e01dc09881b3000e071c1238ecb0e161c0c3f2801f08fe07240128faf2086106c20c86b30d5e1be43ca880502aa1a344a3400b806a002c0078014801700d4021802307ee002c242801b172a00ac016c07b0a3e15b400c8627007a4a8a015c01b048e38b4381802f1f6a33b2005c4850086008c1fb80058056091c83287031f5e189c04187091ad21c2c3f280270ada0014019800b0dd21ab435c85e50afa160c21387fb0b92155c05a8127005a00c467a900300dd00c600c806d0d8e078466a402b848e419438587e520861ab4808402380860fdc01580230062001c01c817b04ba012c02486b71c22026c0ca40318ada0fdc011862700620054123801b005638b438587e5009e4b340268cf0809f00ac3138031002a091c716870b0fca01349668033000a48b4786800b07e6115c0378cf4809b006470c8005090a1b1c36186bd1afa19c40264023806a0fdc015825d0096008c023c00f0329008e02886b7000e05ec765870b0e121f946b4802300920692015c02b006a0762015c1d90036339420a8031187644a43818f7d19d600cc036800b08ae339a006c1bb0782003402380e3057200aa023ca7914de0ac4538404180ca09ec00682ba807b169c03e403b848e126200ac01b187a004e00a8c43002630fc25c806708ae00f420a801d0c26474461b84850c4e3df47d891f10df61e0c3c88c3b085a10bc78d915f217a15f4617851b0b2e0bf42e68af30412050c0454015802630fc0338457007a18742428faf0df61e0c08280888027105400e806d08de310c7de807c801f00c403b81310062003c88d80ed008202fc00f81c8801b0034124800e801b00c4006400b89ba136c26f8491006a00c401d801d002a013c02b8013001601845428a61056a2abc023860514222bdc0b2808480c30ae415b8a7314a2011c30289c302ca02145404013950e0ae4586400b89b6015c01a801d00c6137c26e803b002a01840278491006201ac10982b9041e2abc58b86e500161534508400b94c229dc57b914907ae0db41dd8aed0cd20bc43ae876b21be17642a48153161e2c2c0098189039e076c005406b89b60204545405789b6137c01d8035003a005402784dd092200c45898a8905661ba455a8a63008e181450c8165010a2bea023c6050782452201dc01b006200d426f84db09ba015c02780470412007401d8c3d1d72184c035403b803600c401a84df09b6082402b84dd009e011c00e8613010e00ec1238f46810f15f409485c8810300d400e801b0bb2184c01d8e2d0dde01ae3838cf10dfe01b47498cec807700d4018801b187a310c01d806d187d018e15b85dd162d011e13d820916322c4c53183d100c62c740068047003a0af43aa87050f0a38b48f68c3c80c7011c00e827b0412003455a82bd0c0a24743aa875715f62bcc38286ff05c20dbc19c8e2d01120ff45a8921280af137426d84df006a00c400d805716262b74374806305520072031cab5002606dc55a891d15e60ce416f8add079e08240238b1b0cfe01ac71687070dfe022403188051f2901ae61e8da5038a2faa02bc4dd09be1ba426d806b003600d458a8ad901022c442dc8b0f00ae176c557405780d6136c00d8031006a2c5456c8081162207ec48e8aed00ae0db41e08da5136228440db8101011e2682040c5970bda07cc03e804505562abc48e8aed1f2a20143ea91030b3e2c3c2b781d5241501ae26d84df006a00c4035808100fa011415b8a9909d6004c54c408180d6136c01a8adf068a07ec26e84df00621ba400e82b71532247456a86630b722b6c87488070ebe02044f783c11a5e06440db82f481030e146d281a3036e023c4cd406b89ba137c01a82b1008a01bc37486e70d3601b48014015840201ac00a8b1280d70abc1588a8480bb02040a840238902008a028c051004501060208022801301ac004405b80ea06aa014c029039500162b68004805b0c9c016405980ba) (ReplayFast.packedGroup 2 0xd40008005001e00c2000c001008a0014010802f0066124c015802d0002011475c870b0eb202a4013805500d2001c01c803f09da148c02f831f0266007c0058209000641842d28601008e004400d4007805a00cc2498069000a009c0008045002a010c003908900ba000c1aa8e190082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31533 : (runProg 6 (evenMask 217) (s31533,get4 s31533 0) p31533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h46 h47 h52 h54 h72 h80 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),Z5125,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6782 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2850⟩,⟨⟨Z141,Z4204,Z141,Z141⟩,⟨Z1158,Z5353,Z1158,Z1158⟩,⟨(R u108 Z1859 108),Z7116,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z471,Z4452,Z471,Z471⟩,⟨Z1352,Z5678,Z1352,Z1352⟩,⟨(R u46 Z2134 46),Z7513,(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3359⟩,⟨⟨Z703,Z4692,Z703,Z703⟩,⟨Z1510,(R (R Z6233 u16 16) u80 80),Z1510,Z1510⟩,(R u54 Z2558 54),Z3620⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1019 116),Z5159,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6840,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u128 Z2893 128)⟩,⟨⟨Z191,Z4268,Z191,Z191⟩,⟨Z1199,Z5429,Z1199,Z1199⟩,⟨(R u101 Z1899 101),(R (R Z7193 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z510,Z4512,Z510,Z510⟩,⟨(R u91 Z1382 91),Z5805,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2205 108),Z7739,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3432⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5002,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1530,(R (R Z6318 u16 16) u80 80),Z1530,Z1530⟩,(R Z2618 u52 52),Z3666⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4120,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5182,Z1095,Z1095⟩,⟨Z1787,(R (R Z6938 u16 16) u80 80),Z1787,Z1787⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z326 u5 5),Z4332,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1227 u8 8),Z5479,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z7297 u16 16) u80 80),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4568,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1399 27),Z5990,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R u108 Z2274 108) u124 124),Z3510⟩,⟨⟨Z904,Z5077,Z904,Z904⟩,⟨Z1546,Z6536,Z1546,Z1546⟩,(R u116 Z2685 116),Z3747⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4160,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,Z5258,Z1112,Z1112⟩,⟨(R (R Z1842 u44 44) u52 52),Z7007,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4388,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5579,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u72 Z2055 72),(R (R Z7426 u16 16) u80 80),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z665,Z4628,Z665,Z665⟩,⟨Z1483,(R (R Z6110 u16 16) u80 80),Z1483,Z1483⟩,(R u47 Z2401 47),Z3566⟩,⟨⟨Z931,Z5097,Z931,Z931⟩,⟨(R u91 Z1580 91),Z6729,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u54 (R (R Z2776 u38 38) u53 53) 54),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z5132,Z989,Z989⟩,⟨(R u128 Z1641 128),(R (R Z6791 u16 16) u80 80),(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2856⟩,⟨⟨(R Z164 u8 8),Z4220,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1173,Z5378,Z1173,Z1173⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7129,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z484,Z4468,Z484,Z484⟩,⟨Z1356,Z5707,Z1356,Z1356⟩,⟨(R u108 Z2145 108),Z7531,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3376⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4708,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1514,(R (R Z6294 u16 16) u80 80),Z1514,Z1514⟩,(R u116 Z2571 116),Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,Z5165,Z1027,Z1027⟩,⟨Z1727,Z6891,Z1727,Z1727⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z247,Z4284,Z247,Z247⟩,⟨Z1203,Z5443,Z1203,Z1203⟩,⟨(R u101 Z1904 101),Z7205,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z522 27),Z4528,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),(R Z5814 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2253 108),Z3437⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5059,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1534,(R (R Z6342 u16 16) u80 80),Z1534,Z1534⟩,(R u116 Z2626 116),Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5189,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1812,Z6949,Z1812,Z1812⟩,(R u121 Z2936 121)⟩,⟨⟨Z352,Z4344,Z352,Z352⟩,⟨(R u72 Z1235 72),Z5490,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z1988 101),Z7333,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R Z3263 u111 111)⟩,⟨⟨Z605,(R Z4580 u124 124),Z605,Z605⟩,⟨(R u27 Z1403 27),Z5998,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u46 Z2341 46),Z3519⟩,⟨⟨Z909,Z5081,Z909,Z909⟩,⟨Z1552,Z6562,Z1552,Z1552⟩,(R (R u116 Z2694 116) u124 124),Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4172,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,Z5305,Z1132,Z1132⟩,⟨(R u116 Z1847 116),(R (R Z7053 u16 16) u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4404,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5594,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),(R (R Z7436 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z670,Z4648,Z670,Z670⟩,⟨(R Z1498 u85 85),Z6129,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2435,Z3579⟩,⟨⟨Z935,Z5101,Z935,Z935⟩,⟨(R u91 Z1590 91),Z6738,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2806,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,Z5138,Z1003,Z1003⟩,⟨(R Z1653 u80 80),Z6798,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u54 Z2862 54)⟩,⟨⟨(R u72 Z172 72),Z4236,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1183,Z5401,Z1183,Z1183⟩,⟨(R u101 Z1891 101),(R (R Z7173 u16 16) u80 80),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z497,Z4484,Z497,Z497⟩,⟨(R u27 Z1365 27),Z5712,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2158 108),Z7644,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3384⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4720,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1518,(R (R Z6308 u16 16) u80 80),Z1518,Z1518⟩,(R u116 Z2583 116),Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1033 116),Z5173,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1737 u38 38),Z6906,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4300,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1210,Z5460,Z1210,Z1210⟩,⟨(R u37 Z1959 37),Z7239,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u54 Z3167 54)⟩,⟨⟨(R u91 Z554 91),(R Z4544 u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),Z5868,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u108 Z2260 108),Z3447⟩,⟨⟨(R u65 Z866 65),Z5067,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1538,Z6364,Z1538,Z1538⟩,Z2639,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1103 21),Z5198,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1817,Z6973,Z1817,Z1817⟩,(R u121 Z2941 121)⟩,⟨⟨(R u72 Z385 72),Z4356,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u72 Z1239 72),(R Z5507 u124 124),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2011,(R (R Z7400 u16 16) u80 80),Z2011,Z2011⟩,(R u128 Z3298 128)⟩,⟨⟨(R Z612 u80 80),Z4600,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1423 91),(R (R Z6043 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3540⟩,⟨⟨Z918,Z5088,Z918,Z918⟩,⟨(R u27 Z1559 27),Z6624,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R u116 Z2698 116) u124 124),Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4180 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5316,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1851,(R (R Z7072 u16 16) u80 80),Z1851,Z1851⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z417 1),Z4420,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1329,Z5606,Z1329,Z1329⟩,⟨(R u121 Z2100 121),(R (R Z7451 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3326⟩,⟨⟨Z679,Z4660,Z679,Z679⟩,⟨Z1502,Z6162,Z1502,Z1502⟩,(R u57 Z2490 57),Z3596⟩,⟨⟨(R u27 Z945 27),Z5107,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1597 91),Z6750,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2824,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1013 u52 52),Z5153,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6829,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z182,Z4252,Z182,Z182⟩,⟨(R Z1195 u85 85),Z5421,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1895 101),(R (R Z7188 u16 16) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z504,Z4500,Z504,Z504⟩,⟨(R u91 Z1378 91),Z5770,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z7688,Z2170,Z2170⟩,Z3390⟩,⟨⟨Z761,Z4732,Z761,Z761⟩,⟨Z1526,(R (R Z6314 u16 16) u80 80),Z1526,Z1526⟩,Z2606,Z3658⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1044 21),Z5177,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1762,(R (R Z6934 u16 16) u80 80),Z1762,Z1762⟩,(R u57 Z2926 57)⟩,⟨⟨Z300,Z4316,Z300,Z300⟩,⟨Z1219,Z5474,Z1219,Z1219⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7257,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u128 Z3188 128)⟩,⟨⟨Z565,Z4556,Z565,Z565⟩,⟨(R u27 Z1395 27),(R (R Z5969 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R u108 Z2270 108) u124 124),Z3491⟩,⟨⟨Z894,Z5072,Z894,Z894⟩,⟨Z1542,Z6454,Z1542,Z1542⟩,(R u116 Z2677 116),Z3742⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4150,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z5230,Z1107,Z1107⟩,⟨Z1825,Z6992,Z1825,Z1825⟩,(R u121 Z2945 121)⟩,⟨⟨(R u72 Z392 72),Z4372,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u72 Z1246 72),Z5532,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7409 u16 16) u80 80),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 Z3305 128)⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4614,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1446 u124 124),Z6064,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u46 (R Z2355 u38 38) 46),Z3550⟩,⟨⟨Z927,Z5092,Z927,Z927⟩,⟨(R u27 Z1566 27),Z6719,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u54 Z2764 54),Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u118 118),Z5323,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u108 Z1855 108),Z7087,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z450 65),Z4436,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,Z5661,Z1345,Z1345⟩,⟨Z2117,Z7502,Z2117,Z2117⟩,Z3341⟩,⟨⟨(R u46 Z689 46),Z4676,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1506,Z6200,Z1506,Z1506⟩,(R u121 Z2529 121),Z3614⟩,⟨⟨(R u91 Z970 91),Z5113,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1617,(R (R Z6764 u16 16) u80 80),Z1617,Z1617⟩,(R Z2830 u53 53),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),Z5127,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6783 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2853⟩,⟨⟨Z161,Z4208,Z161,Z161⟩,⟨(R u21 Z1160 21),Z5361,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u116 Z1860 116),Z7118,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z472,Z4456,Z472,Z472⟩,⟨Z1353,Z5700,Z1353,Z1353⟩,⟨(R u46 Z2135 46),Z7522,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3372⟩,⟨⟨Z705,Z4696,Z705,Z705⟩,⟨Z1511,(R (R Z6234 u16 16) u80 80),Z1511,Z1511⟩,(R u54 Z2560 54),Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1022 116),(R Z5162 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6846,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4272,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1200 u85 85),Z5431,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z7194 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨(R u91 Z1383 91),(R Z5811 u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2222 u111 111),Z7746,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3433⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5009 u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1531,(R (R Z6319 u16 16) u80 80),Z1531,Z1531⟩,(R Z2619 u52 52),Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4124,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1096 21),Z5185,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1788,(R (R Z6944 u16 16) u80 80),Z1788,Z1788⟩,(R u121 Z2933 121)⟩,⟨⟨(R u72 Z331 72),Z4334,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1230 72),Z5480,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u37 Z1974 37),(R (R Z7298 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u128 Z3239 128)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4572,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1400 27),Z5992,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R u108 Z2275 108) u124 124),Z3512⟩,⟨⟨Z905,Z5078,Z905,Z905⟩,⟨Z1547,Z6538,Z1547,Z1547⟩,(R u116 Z2686 116),Z3749⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4162,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u54 Z1113 54),Z5273,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7014,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u72 Z402 72),Z4392,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5584 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u72 Z2056 72),(R (R Z7432 u16 16) u80 80),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z666,Z4636,Z666,Z666⟩,⟨(R Z1494 u85 85),(R (R Z6111 u16 16) u80 80),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u47 (R Z2403 u45 45) 47),Z3568⟩,⟨⟨Z932,Z5098,Z932,Z932⟩,⟨(R u91 Z1584 91),(R (R Z6733 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u54 (R (R Z2777 u38 38) u53 53) 54),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z992,Z5134,Z992,Z992⟩,⟨(R u128 Z1645 128),Z6794,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2857⟩,⟨⟨Z165,Z4224,Z165,Z165⟩,⟨Z1180,Z5380,Z1180,Z1180⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),Z7135,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z485,Z4472,Z485,Z485⟩,⟨Z1357,Z5708,Z1357,Z1357⟩,⟨(R u108 Z2147 108),Z7544,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3378⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z4710 u124 124),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1515,(R (R Z6302 u16 16) u80 80),Z1515,Z1515⟩,Z2577,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4076,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1028 116),(R Z5169 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1733 u38 38),Z6893,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u128 Z2905 128)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4288,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1205,Z5445,Z1205,Z1205⟩,⟨(R u101 Z1932 101),Z7207,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z3155⟩,⟨⟨(R u91 Z544 91),Z4532,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z5816,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2254 108),Z3441⟩,⟨⟨(R u1 Z840 1),Z5064,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1535,(R (R Z6343 u16 16) u80 80),Z1535,Z1535⟩,(R u116 Z2627 116),Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1100 21),(R Z5190 u124 124),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1813,Z6951,Z1813,Z1813⟩,(R u121 Z2937 121)⟩,⟨⟨(R u72 Z380 72),Z4348,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1236,(R Z5491 u124 124),Z1236,Z1236⟩,⟨(R u101 Z1996 101),Z7335,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u108 Z606 108),Z4584,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1404 27),Z6000,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u46 Z2342 46),Z3521⟩,⟨⟨Z911,Z5084,Z911,Z911⟩,⟨Z1553,Z6564,Z1553,Z1553⟩,(R (R u116 Z2695 116) u124 124),Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4174,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1133,Z5308,Z1133,Z1133⟩,⟨Z1848,(R (R Z7068 u16 16) u80 80),Z1848,Z1848⟩,(R u57 Z2954 57)⟩,⟨⟨Z406,Z4408,Z406,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5596,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2074 57),(R (R Z7442 u16 16) u80 80),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3317⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨(R Z1499 u85 85),Z6130,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u47 (R u46 Z2437 46) 47),Z3589⟩,⟨⟨Z936,Z5103,Z936,Z936⟩,⟨(R u91 Z1591 91),Z6740,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2811,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1006,Z5144,Z1006,Z1006⟩,⟨Z1659,Z6819,Z1659,Z1659⟩,(R u54 Z2863 54)⟩,⟨⟨Z175,Z4240,Z175,Z175⟩,⟨Z1184,Z5410,Z1184,Z1184⟩,⟨(R u101 Z1892 101),Z7176,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z3105⟩,⟨⟨Z498,Z4488,Z498,Z498⟩,⟨(R u27 Z1371 27),Z5713,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2159 108),Z7650,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3385⟩,⟨⟨Z724,(R Z4724 u124 124),Z724,Z724⟩,⟨Z1519,(R (R Z6310 u16 16) u80 80),Z1519,Z1519⟩,Z2587,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4092,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1034 116),Z5174,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1758,(R (R Z6917 u16 16) u80 80),Z1758,Z1758⟩,(R u57 Z2923 57)⟩,⟨⟨(R u72 Z287 72),(R Z4304 u124 124),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1212,Z5462,Z1212,Z1212⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7246,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨(R u91 Z557 91),Z4548,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),(R Z5869 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u108 Z2262 108),Z3449⟩,⟨⟨(R u65 Z872 65),Z5069,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1539,Z6368,Z1539,Z1539⟩,Z2646,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5214,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1818,Z6974,Z1818,Z1818⟩,(R u121 Z2942 121)⟩,⟨⟨(R u72 Z386 72),(R Z4360 u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1241 72),Z5508,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2028,(R (R Z7401 u16 16) u80 80),Z2028,Z2028⟩,(R u128 Z3299 128)⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R u91 Z1425 91),(R (R Z6044 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3545⟩,⟨⟨Z920,Z5089,Z920,Z920⟩,⟨(R u27 Z1560 27),Z6713,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R u116 Z2699 116) u124 124),Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4182,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5317,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z7073 u16 16) u80 80),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2978 121)⟩,⟨⟨Z429,Z4424,Z429,Z429⟩,⟨Z1330,Z5613,Z1330,Z1330⟩,⟨(R u121 Z2102 121),(R (R Z7453 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3327⟩,⟨⟨(R u46 Z680 46),(R Z4664 u124 124),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1503,(R (R Z6174 u16 16) u80 80),Z1503,Z1503⟩,(R Z2511 u53 53),Z3601⟩,⟨⟨(R u27 Z954 27),Z5108,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1598 91),Z6752,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2826,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u52 52),Z5155,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6830,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R u72 Z184 72),Z4256,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1196 u85 85),Z5422,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1896 101),(R (R Z7190 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z506,(R Z4504 u124 124),Z506,Z506⟩,⟨(R u91 Z1379 91),(R Z5783 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2188 47),Z7695,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3403⟩,⟨⟨Z764,Z4969,Z764,Z764⟩,⟨Z1527,(R (R Z6315 u16 16) u80 80),Z1527,Z1527⟩,Z2610,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4108,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z5179,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨Z1763,(R (R Z6935 u16 16) u80 80),Z1763,Z1763⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4320,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1222 u8 8),Z5476,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1970 37),(R (R Z7293 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3197 128)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4560,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1396 27),(R (R Z5970 u16 16) u80 80),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u108 Z2271 108),Z3495⟩,⟨⟨Z896,Z5073,Z896,Z896⟩,⟨Z1543,Z6456,Z1543,Z1543⟩,(R u116 Z2679 116),Z3743⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4152,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1108 54),Z5231,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1831,Z6993,Z1831,Z1831⟩,Z2946⟩,⟨⟨(R u72 Z395 72),Z4376,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u72 Z1247 72),Z5545,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u72 Z2050 72),(R (R Z7423 u16 16) u80 80),(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u128 Z3306 128)⟩,⟨⟨Z647,Z4616,Z647,Z647⟩,⟨Z1447,Z6068,Z1447,Z1447⟩,(R u47 Z2388 47),Z3551⟩,⟨⟨Z928,Z5093,Z928,Z928⟩,⟨(R u27 Z1570 27),Z6721,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u54 Z2766 54),Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4196,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5330,Z1148,Z1148⟩,⟨(R u116 Z1856 116),Z7108,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2982 121)⟩,⟨⟨Z455,Z4440,Z455,Z455⟩,⟨Z1347,Z5668,Z1347,Z1347⟩,⟨(R u46 Z2122 46),Z7503,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3351⟩,⟨⟨(R u46 Z690 46),Z4680,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1507,Z6202,Z1507,Z1507⟩,Z2537,Z3615⟩,⟨⟨(R u91 Z971 91),Z5114,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1628 u64 64),Z6770,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2837,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z982 91),Z5129,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,(R (R Z6784 u16 16) u80 80),Z1634,Z1634⟩,Z2854⟩,⟨⟨(R Z162 u8 8),Z4212,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1162 21),Z5363,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7126,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z475,(R Z4460 u124 124),Z475,Z475⟩,⟨Z1354,Z5703,Z1354,Z1354⟩,⟨Z2137,Z7523,Z2137,Z2137⟩,Z3373⟩,⟨⟨Z714,(R Z4700 u124 124),Z714,Z714⟩,⟨Z1512,(R (R Z6235 u16 16) u80 80),Z1512,Z1512⟩,(R Z2565 u52 52),Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1025 116),Z5163,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1712,Z6854,Z1712,Z1712⟩,Z2895⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4276,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨(R u101 Z1902 101),(R (R Z7200 u16 16) u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z515 27),Z4520,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1384 91),Z5812,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),Z7774,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3434⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5057,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1532,(R (R Z6320 u16 16) u80 80),Z1532,Z1532⟩,(R u116 Z2621 116),Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4126,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1097 21),(R Z5187 u124 124),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1791,Z6947,Z1791,Z1791⟩,(R u121 Z2934 121)⟩,⟨⟨(R u72 Z332 72),Z4336,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1232,(R Z5485 u124 124),Z1232,Z1232⟩,⟨(R u101 Z1985 101),(R (R Z7299 u16 16) u80 80),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u108 Z595 108),Z4576,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1401 27),Z5994,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2320 101),Z3515⟩,⟨⟨Z906,Z5079,Z906,Z906⟩,⟨Z1548,Z6540,Z1548,Z1548⟩,(R u116 Z2689 116),Z3750⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4164,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u54 Z1114 54),Z5281,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1845,(R (R Z7038 u16 16) u80 80),Z1845,Z1845⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4396,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5586,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u72 Z2057 72),(R (R Z7434 u16 16) u80 80),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u128 Z3314 128)⟩,⟨⟨Z668,(R Z4640 u124 124),Z668,Z668⟩,⟨(R Z1495 u85 85),(R (R Z6112 u16 16) u80 80),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u47 (R Z2404 u45 45) 47),Z3572⟩,⟨⟨Z933,(R Z5099 u124 124),Z933,Z933⟩,⟨(R u91 Z1585 91),Z6734,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u54 (R (R Z2778 u38 38) u53 53) 54),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1000,(R Z5135 u124 124),Z1000,Z1000⟩,⟨(R u128 Z1647 128),Z6795,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2858⟩,⟨⟨(R Z166 u8 8),Z4228,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1181,Z5383,Z1181,Z1181⟩,⟨(R u101 Z1889 101),Z7137,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z488,Z4476,Z488,Z488⟩,⟨Z1358,Z5710,Z1358,Z1358⟩,⟨Z2152,Z7633,Z2152,Z2152⟩,Z3380⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4712 u124 124),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1516,(R (R Z6304 u16 16) u80 80),Z1516,Z1516⟩,(R u116 Z2581 116),Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4080,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1030 116),Z5171,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1734 u38 38),Z6901,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2915 57)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4292,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z5452,Z1206,Z1206⟩,⟨(R u101 Z1935 101),Z7228,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z3158⟩,⟨⟨(R u91 Z548 91),Z4536,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),Z5841,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u108 Z2256 108),Z3443⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5065,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1536,Z6361,Z1536,Z1536⟩,(R u116 Z2630 116),Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4132,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1101 21),(R Z5191 u124 124),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1814,Z6957,Z1814,Z1814⟩,(R u121 Z2939 121)⟩,⟨⟨(R u72 Z382 72),Z4352,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1237 72),Z5492,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u101 Z1997 101),Z7354,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u108 Z607 108),Z4588,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1421 91),(R (R Z6041 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u46 Z2345 46),Z3524⟩,⟨⟨Z914,Z5086,Z914,Z914⟩,⟨(R u27 Z1554 27),Z6570,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2696 116),Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4176,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,Z5312,Z1135,Z1135⟩,⟨(R u108 Z1849 108),(R (R Z7070 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z408 1),(R Z4412 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z5598,Z1307,Z1307⟩,⟨(R u121 Z2093 121),(R (R Z7444 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3321⟩,⟨⟨Z676,Z4656,Z676,Z676⟩,⟨Z1500,Z6137,Z1500,Z1500⟩,(R u128 (R u108 Z2478 108) 128),Z3591⟩,⟨⟨(R u27 Z938 27),Z5104,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1592 91),Z6746,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2813,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1010,Z5148,Z1010,Z1010⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6821,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2869⟩,⟨⟨Z176,(R Z4244 u124 124),Z176,Z176⟩,⟨Z1193,Z5417,Z1193,Z1193⟩,⟨(R u101 Z1893 101),Z7177,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z499,Z4492,Z499,Z499⟩,⟨(R u27 Z1372 27),(R Z5714 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2163,Z7658,Z2163,Z2163⟩,Z3386⟩,⟨⟨(R u47 Z737 47),(R Z4728 u124 124),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1520,(R (R Z6312 u16 16) u80 80),Z1520,Z1520⟩,(R Z2592 u118 118),Z3652⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4096,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1035 116),(R Z5175 u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1760,Z6921,Z1760,Z1760⟩,(R u57 Z2924 57)⟩,⟨⟨(R u72 Z289 72),Z4308,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1214,Z5469,Z1214,Z1214⟩,⟨(R u37 Z1961 37),Z7248,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u91 Z558 91),Z4552,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),Z5871,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u108 Z2264 108),Z3488⟩,⟨⟨(R Z878 u85 85),(R Z5070 u124 124),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1540,Z6370,Z1540,Z1540⟩,(R u116 Z2674 116),Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4144,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 (R u21 Z1105 21) 54),(R Z5219 u124 124),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1819,Z6982,Z1819,Z1819⟩,(R u121 Z2943 121)⟩,⟨⟨(R u72 Z389 72),Z4364,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u72 Z1243 72),Z5511,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7402 u16 16) u80 80),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 Z3300 128)⟩,⟨⟨Z621,Z4608,Z621,Z621⟩,⟨(R u91 Z1426 91),Z6048,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3546⟩,⟨⟨Z922,Z5090,Z922,Z922⟩,⟨(R u27 Z1564 27),(R (R Z6716 u16 16) u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2738 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4184,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5318,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u108 Z1853 108),(R (R Z7074 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z437 65),Z4428,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1331,Z5615,Z1331,Z1331⟩,⟨(R u121 Z2106 121),(R (R Z7459 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3337⟩,⟨⟨(R u46 Z681 46),Z4668,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1504,(R (R Z6176 u16 16) u80 80),Z1504,Z1504⟩,(R u121 Z2516 121),Z3603⟩,⟨⟨(R u91 Z964 91),Z5109,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1603,Z6754,Z1603,Z1603⟩,(R Z2827 u53 53),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1015 u52 52),Z5156,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6837,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u116 Z2891 116)⟩,⟨⟨(R u72 Z185 72),Z4260,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1197 u85 85),Z5424,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1897 101),(R (R Z7191 u16 16) u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z507,Z4506,Z507,Z507⟩,⟨(R u91 Z1380 91),Z5784,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),Z7697,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3415⟩,⟨⟨(R Z771 u80 80),(R Z4988 u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1528,(R (R Z6316 u16 16) u80 80),Z1528,Z1528⟩,Z2613,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4112 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),(R Z5180 u124 124),(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨Z1765,(R (R Z6936 u16 16) u80 80),Z1765,Z1765⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4324,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1224 u8 8),Z5477,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1971 37),(R (R Z7295 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4563,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1397 27),(R (R Z5971 u16 16) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R u108 Z2272 108) u124 124),Z3496⟩,⟨⟨Z898,Z5074,Z898,Z898⟩,⟨Z1544,Z6488,Z1544,Z1544⟩,(R u116 Z2680 116),Z3745⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4154,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1110 54),Z5233,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6999,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 Z398 72),Z4380,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1249,Z5547,Z1249,Z1249⟩,⟨(R u72 Z2052 72),(R (R Z7424 u16 16) u80 80),(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u128 Z3310 128)⟩,⟨⟨Z650,Z4620,Z650,Z650⟩,⟨(R u21 Z1455 21),Z6072,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u47 Z2389 47),Z3563⟩,⟨⟨Z929,Z5095,Z929,Z929⟩,⟨(R u27 Z1571 27),Z6722,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u54 Z2768 54),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4199,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1151 21),Z5338,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1857,Z7109,Z1857,Z1857⟩,(R Z2998 u124 124)⟩,⟨⟨Z459,Z4444,Z459,Z459⟩,⟨Z1350,Z5670,Z1350,Z1350⟩,⟨(R u46 Z2124 46),Z7504,(R u46 Z2124 46),(R u46 Z2124 46)⟩,Z3352⟩,⟨⟨(R u46 Z691 46),(R Z4684 u124 124),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1508,Z6204,Z1508,Z1508⟩,Z2541,Z3616⟩,⟨⟨(R u91 Z973 91),Z5115,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,Z5131,Z985,Z985⟩,⟨(R u128 Z1636 128),(R (R Z6785 u16 16) u80 80),(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2855⟩,⟨⟨(R Z163 u8 8),Z4216,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1164 21),Z5375,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z1862 108),Z7128,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z478,Z4464,Z478,Z478⟩,⟨Z1355,(R Z5705 u124 124),Z1355,Z1355⟩,⟨(R Z2141 u44 44),Z7529,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3375⟩,⟨⟨(R Z718 u80 80),Z4704,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1513,(R (R Z6236 u16 16) u80 80),Z1513,Z1513⟩,(R u116 Z2570 116),Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4068,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,Z5164,Z1026,Z1026⟩,⟨Z1726,(R (R Z6886 u16 16) u80 80),Z1726,Z1726⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4280,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1202,Z5441,Z1202,Z1202⟩,⟨(R u101 Z1903 101),Z7204,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z518 27),Z4524,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z5813,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u108 Z2251 108),Z3436⟩,⟨⟨Z830,Z5058,Z830,Z830⟩,⟨Z1533,(R (R Z6341 u16 16) u80 80),Z1533,Z1533⟩,(R u116 Z2623 116),Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1098 21),Z5188,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1811,Z6948,Z1811,Z1811⟩,(R u121 Z2935 121)⟩,⟨⟨(R u72 Z334 72),Z4340,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u72 Z1233 72),Z5487,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1987 101),(R (R Z7305 u16 16) u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u108 Z600 108),(R Z4579 u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1402 27),Z5996,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u101 Z2322 101),Z3517⟩,⟨⟨Z908,Z5080,Z908,Z908⟩,⟨Z1549,Z6561,Z1549,Z1549⟩,(R u116 Z2692 116),Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4168,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u54 Z1115 54),Z5283,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u108 Z1846 108),Z7041,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4400,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5587,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2058,(R (R Z7435 u16 16) u80 80),Z2058,Z2058⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨Z1496,Z6113,Z1496,Z1496⟩,(R u47 (R Z2406 u45 45) 47),Z3574⟩,⟨⟨Z934,Z5100,Z934,Z934⟩,⟨(R u91 Z1586 91),Z6737,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u54 (R Z2779 u38 38) 54),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z5136,Z1001,Z1001⟩,⟨(R u128 Z1650 128),Z6796,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2859⟩,⟨⟨(R Z167 u8 8),Z4232,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1182,Z5388,Z1182,Z1182⟩,⟨(R u101 Z1890 101),Z7150,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z492,Z4480,Z492,Z492⟩,⟨(R u27 Z1363 27),Z5711,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2157 108),Z7643,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3382⟩,⟨⟨(R Z722 u110 110),Z4716,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1517,(R (R Z6306 u16 16) u80 80),Z1517,Z1517⟩,(R u116 Z2582 116),Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1031 116),Z5172,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1735 u38 38),(R (R Z6902 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4296,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1208,Z5454,Z1208,Z1208⟩,⟨(R u101 Z1938 101),Z7236,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨(R u91 Z550 91),Z4540,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),(R Z5866 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2258 108),Z3446⟩,⟨⟨(R u65 Z859 65),Z5066,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1537,Z6362,Z1537,Z1537⟩,Z2632,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5192,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1815,Z6972,Z1815,Z1815⟩,(R u121 Z2940 121)⟩,⟨⟨(R u72 Z383 72),Z4355,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1238,(R Z5503 u124 124),Z1238,Z1238⟩,⟨(R u101 Z2000 101),(R (R Z7399 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u108 Z611 108),Z4596,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1422 91),(R (R Z6042 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u46 Z2348 46),Z3525⟩,⟨⟨Z916,Z5087,Z916,Z916⟩,⟨(R u27 Z1558 27),Z6572,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R u116 Z2697 116) u124 124),Z3775⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4178 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,Z5313,Z1138,Z1138⟩,⟨(R u116 Z1850 116),(R (R Z7071 u16 16) u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z411 1),Z4416,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1324,Z5602,Z1324,Z1324⟩,⟨(R u121 Z2096 121),(R (R Z7445 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3322⟩,⟨⟨(R u46 Z678 46),Z4659,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1501,Z6138,Z1501,Z1501⟩,Z2488,Z3593⟩,⟨⟨(R u27 Z941 27),Z5105,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1596 91),(R (R Z6749 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2815,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1011 u52 52),Z5150,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6827,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u54 Z2875 54)⟩,⟨⟨(R u72 Z178 72),Z4248,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1194,Z5420,Z1194,Z1194⟩,⟨(R u101 Z1894 101),Z7180,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z501,Z4496,Z501,Z501⟩,⟨(R u27 Z1377 27),Z5715,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2168 u110 110),Z7665,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3388⟩,⟨⟨(R u47 Z739 47),Z4730,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1525,(R (R Z6313 u16 16) u80 80),Z1525,Z1525⟩,Z2594,Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,Z5176,Z1036,Z1036⟩,⟨Z1761,(R (R Z6932 u16 16) u80 80),Z1761,Z1761⟩,(R u57 Z2925 57)⟩,⟨⟨Z298,Z4312,Z298,Z298⟩,⟨Z1216,Z5471,Z1216,Z1216⟩,⟨(R u37 Z1962 37),Z7249,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨Z560,Z4554,Z560,Z560⟩,⟨Z1394,(R Z5872 u124 124),Z1394,Z1394⟩,(R u108 Z2267 108),Z3489⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨Z1541,Z6372,Z1541,Z1541⟩,(R u116 Z2676 116),Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,Z5221,Z1106,Z1106⟩,⟨Z1822,Z6983,Z1822,Z1822⟩,(R u121 Z2944 121)⟩,⟨⟨(R u72 Z391 72),Z4368,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1244 72),Z5530,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7403 u16 16) u80 80),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 Z3304 128)⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4612 u124 124),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1428 91),Z6056,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3547⟩,⟨⟨Z924,Z5091,Z924,Z924⟩,⟨(R u27 Z1565 27),Z6717,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2740 101),Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5320,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u116 Z1854 116),(R (R Z7080 u16 16) u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z443 65),Z4432,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1344,Z5653,Z1344,Z1344⟩,⟨Z2112,(R (R Z7466 u16 16) u80 80),Z2112,Z2112⟩,Z3339⟩,⟨⟨Z688,Z4672,Z688,Z688⟩,⟨Z1505,Z6190,Z1505,Z1505⟩,(R u121 Z2523 121),Z3613⟩,⟨⟨(R u91 Z967 91),Z5111,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,Z6756,Z1606,Z1606⟩,(R Z2829 u53 53),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,Z5158,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6839,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2892 116)⟩,⟨⟨(R u72 Z186 72),Z4264,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1198 u85 85),Z5427,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1898 101),(R (R Z7192 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z509,Z4508,Z509,Z509⟩,⟨(R u91 Z1381 91),Z5796,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2198 108),Z7733,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3417⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4989,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1529,(R (R Z6317 u16 16) u80 80),Z1529,Z1529⟩,(R Z2616 u52 52),Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z5181,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z1773,(R (R Z6937 u16 16) u80 80),Z1773,Z1773⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4328,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1225 u8 8),(R Z5478 u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z7296 u16 16) u80 80),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,Z3211⟩,⟨⟨(R Z589 u44 44),Z4564,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1398 27),(R (R Z5972 u16 16) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R u108 Z2273 108) u124 124),Z3508⟩,⟨⟨Z901,Z5076,Z901,Z901⟩,⟨Z1545,Z6534,Z1545,Z1545⟩,(R u116 Z2683 116),Z3746⟩⟩,⟨⟨⟨Z88,Z4156,Z88,Z88⟩,⟨(R u54 Z1111 54),Z5234,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z1840 u44 44),Z7001,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4384,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5548 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u72 Z2053 72),(R (R Z7425 u16 16) u80 80),(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z656,Z4624,Z656,Z656⟩,⟨Z1470,(R (R Z6109 u16 16) u80 80),Z1470,Z1470⟩,(R u47 Z2392 47),Z3564⟩,⟨⟨Z930,Z5096,Z930,Z930⟩,⟨(R u27 Z1572 27),Z6723,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u54 Z2771 54),Z3811⟩⟩,⟨⟨⟨Z139,Z4200,Z139,Z139⟩,⟨(R u21 Z1152 21),Z5341,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7110,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z463,Z4448,Z463,Z463⟩,⟨Z1351,Z5676,Z1351,Z1351⟩,⟨Z2126,Z7512,Z2126,Z2126⟩,Z3353⟩,⟨⟨Z702,Z4688,Z702,Z702⟩,⟨Z1509,Z6228,Z1509,Z1509⟩,(R u54 Z2547 54),Z3619⟩,⟨⟨(R u91 Z977 91),Z5116,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6781 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2841,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31533 ok31533)
