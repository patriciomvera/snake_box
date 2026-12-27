import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s21098 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 131953073193006) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 7231916388498450808846) (lf 101716168319113) (lf 101716168319113)) (lf 1646789) (lf 2089207)) (node (node (lf 14161240211) (lf 954865383637680186) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678124) (lf 8117504225823265783834) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 14295916691) (lf 3293455)) (node (node (lf 18143888236565) (lf 882808893070671932) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 120959567364166) (lf 12416622745) (lf 12416622745)) (lf 1135028616763703452) (lf 3490145)) (node (node (lf 7010483411371519295630) (lf 114358336749576) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 17114325179) (lf 1957999) (lf 878297595318222876))) (node (node (node (lf 565261) (lf 13422559304) (lf 565261) (lf 565261)) (node (lf 1417261) (lf 7231817312605183361044) (lf 1417261) (lf 1417261)) (lf 1695939) (lf 9372081034554964132026)) (node (node (lf 954862087519273109) (lf 806225706555179020) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1532083) (lf 8117459193125526880288) (lf 1532083) (lf 1532083)) (lf 14832803989) (lf 3424553)) (node (node (lf 33537050976269) (lf 16577511494) (lf 33537050976269) (lf 33537050976269)) (lf 35738222026797) (lf 7181492323) (lf 3375481)) (node (node (lf 105563922088088) (lf 5903651734897633214476) (lf 105563922088088) (lf 105563922088088)) (lf 12953559225) (lf 62129856716849) (lf 107213927415852))) (node (node (node (lf 1188989886728962057) (lf 9297915703657241051164) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103365905588388) (lf 8117414150532183326740) (lf 103365905588388) (lf 103365905588388)) (lf 990906280989720716) (lf 1720444884832141374)) (node (node (lf 10330320810210796666888) (lf 12013649934) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9002857885867424759956) (lf 120957285662756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14430150809) (lf 3195197)) (node (node (lf 121506840682645) (lf 7231754255613330292744) (lf 121506840682645) (lf 121506840682645)) (lf 106115557187757) (lf 1892455) (lf 3408255)) (node (node (lf 125906229469349) (lf 8117306059743079727116) (lf 125906229469349) (lf 125906229469349)) (lf 1459221260487163973) (lf 1007715) (lf 105563585773596))) (node (node (node (lf 112160656171146) (lf 1026906485001322524) (lf 112160656171146) (lf 112160656171146)) (node (lf 131404458745999) (lf 90170288537626) (lf 131404458745999) (lf 131404458745999)) (lf 16040714383) (lf 17047716032)) (node (node (lf 12416458905) (lf 806234503990509600) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 108864268189756) (lf 1564839) (lf 1564839)) (lf 2056411) (lf 3260753)) (node (node (lf 34636831121435) (lf 87970057289736) (lf 34636831121435) (lf 34636831121435)) (lf 139100905906333) (lf 16175112393) (lf 13423370312)) (node (node (lf 15503581351) (lf 8781541968785162420236) (lf 15503581351) (lf 15503581351)) (lf 8486430125394151096454) (lf 8121131061) (lf 11275075624)))) (node (node (node (node (lf 1335435) (lf 109963242962996) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 7305793436785970806798) (lf 12416589993) (lf 12416589993)) (lf 14027399305) (lf 1693419988264583224)) (node (node (lf 46732801155093) (lf 806221308240166920) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 7674584212968361459744) (lf 132504104607919) (lf 132504104607919)) (lf 51132995625029) (lf 3522841)) (node (node (lf 15944730714125) (lf 891820490371940420) (lf 15944730714125) (lf 15944730714125)) (node (lf 864792845361676440) (lf 130856648556636) (lf 864792845361676440) (lf 864792845361676440)) (lf 17114521759) (lf 3391845)) (node (node (lf 53330676293657) (lf 7305550241306580729868) (lf 53330676293657) (lf 53330676293657)) (lf 1581121) (lf 69826438291503) (lf 1026927927893983260))) (node (node (node (lf 9597689991) (lf 14362083414) (lf 9597689991) (lf 9597689991)) (node (lf 4094009381) (lf 6051252713483388846100) (lf 4094009381) (lf 4094009381)) (lf 1794243) (lf 1711436586065756220)) (node (node (lf 10268893331) (lf 882803942651101196) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 120957017227296) (lf 33538661720085) (lf 33538661720085)) (lf 121510330671253) (lf 3309867)) (node (node (lf 88521223397525) (lf 13960110160) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860061) (lf 8634112179769926238370) (lf 3473785)) (node (node (lf 1017911383462019235) (lf 7305604284502109274124) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 106115288670369) (lf 1974511) (lf 1135014320964337722))) (node (node (node (lf 92369178402950) (lf 774704904257503260) (lf 92369178402950) (lf 92369178402950)) (node (lf 846773498580074636) (lf 7674737328758622568468) (lf 846773498580074636) (lf 846773498580074636)) (lf 5436465167) (lf 2089199)) (node (node (lf 10268893333) (lf 846775146168942612) (lf 10268893333) (lf 10268893333)) (node (lf 466983) (lf 107763951239216) (lf 466983) (lf 466983)) (lf 14363033752) (lf 3522881)) (node (node (lf 121506572181645) (lf 78074452492296) (lf 121506572181645) (lf 121506572181645)) (lf 103916399665309) (lf 13208400238163494748198) (lf 13087473688)) (node (node (lf 1026919682362613922) (lf 7674638245168773726220) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 954875284611965122) (lf 2056437) (lf 125354795368476))) (node (node (node (lf 148439304486927) (lf 1134992876326813724) (lf 148439304486927) (lf 148439304486927)) (node (lf 1071961176731410574) (lf 7231970438291049119770) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1513271052884099144) (lf 3547567)) (node (node (lf 32437673631771) (lf 1112510064977739808) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 7674737355146901635140) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1810525) (lf 3391829)) (node (node (lf 88521357582479) (lf 90169080578056) (lf 88521357582479) (lf 88521357582479)) (lf 8523358271) (lf 131956832239816) (lf 1597536)) (node (node (lf 26940786663433) (lf 120955675049996) (lf 26940786663433) (lf 26940786663433)) (lf 44535120453701) (lf 7852564565) (lf 109962706092076)))) (node (node (node (node (lf 1597603) (lf 105565599039546) (lf 1597603) (lf 1597603)) (node (lf 3959808045) (lf 108861181181966) (lf 3959808045) (lf 3959808045)) (lf 876623) (lf 8389615675)) (node (node (lf 99516339658901) (lf 891811141637423112) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497320616) (lf 7305757417884556427296) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 12544308434414017740820) (lf 3293467)) (node (node (lf 51129237069837) (lf 13154803780) (lf 51129237069837) (lf 51129237069837)) (lf 138001394393243) (lf 139652608147614) (lf 3285391)) (node (node (lf 10625756967207516209176) (lf 5903624713299868942348) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 11806208975238779502624) (lf 140203907735727) (lf 878296495940796446))) (node (node (node (lf 10134610055) (lf 16912449632) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 7674566191972782178324) (lf 26941055082509) (lf 26941055082509)) (lf 1925259) (lf 16980598973)) (node (node (lf 10671546515) (lf 1112503466565697548) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 8117360116132747804708) (lf 103916265447573) (lf 103916265447573)) (lf 1761367) (lf 3309873)) (node (node (lf 86322065875085) (lf 14765416540) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311917) (lf 1603345245796859940) (lf 3219847)) (node (node (lf 55528894308389) (lf 6936696424625011425292) (lf 55528894308389) (lf 55528894308389)) (lf 7121298999747529801888) (lf 16175194289) (lf 85772107743256))) (node (node (node (lf 109962438312073) (lf 783712105122873372) (lf 109962438312073) (lf 109962438312073)) (node (lf 61026184060943) (lf 114359142055956) (lf 61026184060943) (lf 61026184060943)) (lf 1712335) (lf 140204578824383)) (node (node (lf 88520954912905) (lf 806234503587856410) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515699) (lf 114361021104176) (lf 1515699) (lf 1515699)) (lf 1794139) (lf 3211591)) (node (node (lf 8117288054694580748428) (lf 7674539163777948139528) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557138605) (lf 15503777959) (lf 13087522846)) (node (node (lf 6912548903) (lf 7305757406889440149516) (lf 6912548903) (lf 6912548903)) (lf 1630279) (lf 2056439) (lf 92369580261406))) (node (node (node (lf 783713206178758790) (lf 7822257249148155150376) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622121) (lf 7674728324857902694426) (lf 35737416622121) (lf 35737416622121)) (lf 114912791199944) (lf 3178765)) (node (node (lf 1270064576834273307) (lf 936847139790258212) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4362543145) (lf 114362363281476) (lf 4362543145) (lf 4362543145)) (lf 68725987057693) (lf 3490135)) (node (node (lf 12819112095) (lf 8117414143935113560072) (lf 12819112095) (lf 12819112095)) (lf 8523341871) (lf 131956697792680) (lf 1597560)) (node (node (lf 10920724719606218145800) (lf 7305604285601620901902) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13490512069) (lf 16980549813) (lf 131952938975276)))) (node (node (node (node (lf 303113) (lf 12483231802) (lf 303113) (lf 303113)) (node (lf 163834346455084) (lf 8781641049076476379150) (lf 163834346455084) (lf 163834346455084)) (lf 1679555) (lf 17114816747)) (node (node (lf 810733705035423890) (lf 9127223304) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1080969475564863656) (lf 8117450185926272122912) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 121510330785941) (lf 3277089)) (node (node (lf 51129505521685) (lf 1112503470458011718) (lf 51129505521685) (lf 51129505521685)) (lf 1126004373065261210) (lf 193520556802128) (lf 3359091)) (node (node (lf 864779649745649816) (lf 7305577262904345001996) (lf 864779649745649816) (lf 864779649745649816)) (lf 12953575613) (lf 9372026984762365821102) (lf 1026927928699289640))) (node (node (node (lf 13356032135) (lf 711654511084814364) (lf 13356032135) (lf 13356032135)) (node (lf 97318390243469) (lf 90169885884436) (lf 97318390243469) (lf 97318390243469)) (lf 14027432077) (lf 16980353213)) (node (node (lf 7895918115861830975622) (lf 16577036300) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460757) (lf 107763145932836) (lf 134702859460757) (lf 134702859460757)) (lf 1761479) (lf 3522871)) (node (node (lf 121506572230797) (lf 15973376110) (lf 121506572230797) (lf 121506572230797)) (lf 95509714830349899919687724) (lf 16443547845) (lf 3441021)) (node (node (lf 99517413499043) (lf 87970325725196) (lf 99517413499043) (lf 99517413499043)) (lf 1859779) (lf 16174948529) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 954848890963263516) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 7231844337501482516506) (lf 105015240155279) (lf 105015240155279)) (lf 16040714439) (lf 17114734785)) (node (node (lf 10268876937) (lf 1112503467505221658) (lf 10268876937) (lf 10268876937)) (node (lf 2023609) (lf 107764756545596) (lf 2023609) (lf 2023609)) (lf 14832853203) (lf 3342667)) (node (node (lf 8117414157133615890572) (lf 6936696422425988169736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 15504023753) (lf 12080734260)) (node (node (lf 11342766215) (lf 107761535320076) (lf 11342766215) (lf 11342766215)) (lf 1468229559387799623) (lf 2007157) (lf 10604183582))) (node (node (node (lf 7600842271574514024582) (lf 954857685445673004) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62125695672361) (lf 7674737332057157451802) (lf 62125695672361) (lf 62125695672361)) (lf 131955422757064) (lf 3162383)) (node (node (lf 8043618172539944263818) (lf 16577232932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639529) (lf 130855037943876) (lf 8120639529) (lf 8120639529)) (lf 12839492374438441811996) (lf 3293533)) (node (node (lf 10671579279) (lf 7674737322161552801800) (lf 10671579279) (lf 10671579279)) (lf 12953575583) (lf 876643) (lf 756690508633669660)) (node (node (lf 11879653543) (lf 7674566188674247294990) (lf 11879653543) (lf 11879653543)) (lf 13490512009) (lf 991351) (lf 98967723868206))))) (node (node (node (node (node (lf 1204359) (lf 11677925422) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 96766553096206) (lf 12416524453) (lf 12416524453)) (lf 13490495625) (lf 2023655)) (node (node (lf 7748434236364146507923) (lf 1026937269984690260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333661736) (lf 114359544709146) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14430134419) (lf 3326223)) (node (node (lf 18143888236557) (lf 1112510066856788028) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 130855172161606) (lf 12953526441) (lf 12953526441)) (lf 1135028616763637916) (lf 3514795)) (node (node (lf 1318945) (lf 120955406614536) (lf 1318945) (lf 1318945)) (lf 12819226783) (lf 69826572574823) (lf 878300893853155356))) (node (node (node (lf 303125) (lf 131954818023496) (lf 303125) (lf 303125)) (node (lf 3288703013) (lf 7674539170375017906196) (lf 3288703013) (lf 3288703013)) (lf 1794255) (lf 2072701)) (node (node (lf 2080579607) (lf 1112477078286237708) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 108862389141536) (lf 1466531) (lf 1466531)) (lf 16443416773) (lf 3457321)) (node (node (lf 51129237020685) (lf 1071965574978715718) (lf 51129237020685) (lf 51129237020685)) (lf 68723839311931) (lf 15504023779) (lf 3408249)) (node (node (lf 105563922071704) (lf 6493947545257412608012) (lf 105563922071704) (lf 105563922071704)) (lf 106115557105825) (lf 202317723713616) (lf 1144021519279570988))) (node (node (node (lf 92919001325703) (lf 6641602571436743295004) (lf 92919001325703) (lf 92919001325703)) (node (lf 96768634421388) (lf 103364025614356) (lf 96768634421388) (lf 96768634421388)) (lf 1695823) (lf 1720444884563640382)) (node (node (lf 10330428900450345598996) (lf 9530433550) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002839869819446395028) (lf 130852890460196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14430052505) (lf 3309885)) (node (node (lf 103914654638221) (lf 7674476113383164837896) (lf 103914654638221) (lf 103914654638221)) (lf 106115557187741) (lf 61029808365639) (lf 3441023)) (node (node (lf 125906229502117) (lf 90169349013516) (lf 125906229502117) (lf 125906229502117)) (lf 125908377215173) (lf 1007699) (lf 109961632350236))) (node (node (node (lf 112161729912970) (lf 9298185919634883772444) (lf 112161729912970) (lf 112161729912970)) (node (lf 855780697969049742) (lf 7231916395095520575514) (lf 855780697969049742) (lf 855780697969049742)) (lf 1712209) (lf 17047617728)) (node (node (lf 12416393353) (lf 1112492472791433248) (lf 12416393353) (lf 12416393353)) (node (lf 1564823) (lf 114361826410556) (lf 1564823) (lf 1564823)) (lf 1794203) (lf 3293521)) (node (node (lf 34636831121423) (lf 8781370829800298774536) (lf 34636831121423) (lf 34636831121423)) (lf 4362592315) (lf 16175112361) (lf 14228676692)) (node (node (lf 15503515783) (lf 8117504218126684389388) (lf 15503515783) (lf 15503515783)) (lf 8486466154191170060422) (lf 8389566565) (lf 131952670539816)))) (node (node (node (node (lf 1597579) (lf 12080382004) (lf 1597579) (lf 1597579)) (node (lf 11879653513) (lf 107761669537806) (lf 11879653513) (lf 11879653513)) (lf 14027399305) (lf 206716307161144)) (node (node (lf 10182981059645553180693) (lf 806225706286743560) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 106114751766697) (lf 90170691190816) (lf 106114751766697) (lf 106114751766697)) (lf 64327672045637) (lf 3162395)) (node (node (lf 33537051025429) (lf 936856486645727300) (lf 33537051025429) (lf 33537051025429)) (lf 1531963) (lf 139652608213198) (lf 3457381)) (node (node (lf 10625612834976808796184) (lf 78074720927756) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35738221944865) (lf 110620845065368920025317422) (lf 1035935127148740636))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 6936696429023057936404) (lf 3020201997) (lf 3020201997)) (lf 1925315) (lf 14020088513050675216444)) (node (node (lf 10671562903) (lf 1112496869495832588) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 130852622024736) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 134705007206549) (lf 3326251)) (node (node (lf 88521223397517) (lf 16577593424) (lf 88521223397517) (lf 88521223397517)) (lf 35738221977645) (lf 1876069) (lf 3506553)) (node (node (lf 1351717) (lf 7674539165976971395084) (lf 1351717) (lf 1351717)) (lf 12953526449) (lf 16175194321) (lf 125357412778084))) (node (node (node (lf 109961364447366) (lf 774704905868115996) (lf 109961364447366) (lf 109961364447366)) (node (lf 1433647) (lf 108861583835156) (lf 1433647) (lf 1433647)) (lf 7449731143) (lf 17114718399)) (node (node (lf 88520954929289) (lf 990890334245060628) (lf 88520954929289) (lf 88520954929289)) (node (lf 466967) (lf 8781532981377116962864) (lf 466967) (lf 466967)) (lf 117661972889752) (lf 3547567)) (node (node (lf 121508719730837) (lf 6051198663690790535176) (lf 121508719730837) (lf 121508719730837)) (lf 103916399599773) (lf 16040911075) (lf 10470121500)) (node (node (lf 1026919682631049378) (lf 8117360102938608271372) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1026932878649893058) (lf 2007267) (lf 10469965852))) (node (node (node (lf 148439304617999) (lf 1144000075715772444) (lf 148439304617999) (lf 148439304617999)) (node (lf 8781505959783715618958) (lf 7305757414586021543962) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1513271053890756686) (lf 3383707)) (node (node (lf 1270046982769180699) (lf 12013797408) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4362543157) (lf 8117459212916736180292) (lf 4362543157) (lf 4362543157)) (lf 53332555816989) (lf 3359063)) (node (node (lf 10805829783) (lf 7674638242969750470664) (lf 10805829783) (lf 10805829783)) (lf 4228341791) (lf 131956832239784) (lf 15302418532)) (node (node (lf 26940786647049) (lf 130851279847436) (lf 26940786647049) (lf 26940786647049)) (lf 40136939708425) (lf 7852564533) (lf 116559775957036)))) (node (node (node (node (lf 873787397950750854) (lf 116560715481146) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 7181131821) (lf 8781541969884674048014) (lf 7181131821) (lf 7181131821)) (lf 876635) (lf 8523833403)) (node (node (lf 117108525703317) (lf 1112497968739041288) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026328744) (lf 8117414157129253093408) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14832804051) (lf 3326235)) (node (node (lf 51131384569883) (lf 13154312260) (lf 51131384569883) (lf 51131384569883)) (lf 855787295844221082) (lf 139652339712158) (lf 3309935)) (node (node (lf 106113677910173) (lf 6051198665889813790732) (lf 106113677910173) (lf 106113677910173)) (lf 11806208975238511067168) (lf 140203773452463) (lf 900806796221415454))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 8117288049742616723476) (lf 33538393350157) (lf 33538393350157)) (lf 8634058124478226382986) (lf 139105067049149)) (node (node (lf 14429642899) (lf 990890333708189708) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 96768029491236) (lf 101716973625493) (lf 101716973625493)) (lf 1540295949585891350) (lf 3391797)) (node (node (lf 103914386186389) (lf 14764925020) (lf 103914386186389) (lf 103914386186389)) (lf 68723570810925) (lf 15369789637) (lf 3375485)) (node (node (lf 55528894341157) (lf 7305631306099873546252) (lf 55528894341157) (lf 55528894341157)) (lf 1614019) (lf 132507191877809) (lf 92369177608216))) (node (node (node (lf 1155211) (lf 837755300651417628) (lf 1155211) (lf 1155211)) (node (lf 7449468943) (lf 120956211920916) (lf 7449468943) (lf 7449468943)) (lf 16040730831) (lf 17114718399)) (node (node (lf 101715631349909) (lf 882803943590625306) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564857) (lf 120958090969136) (lf 1564857) (lf 1564857)) (lf 8255152219) (lf 3227975)) (node (node (lf 8117414157133615939732) (lf 8117261021547782684680) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 131407143297191) (lf 13087604776)) (node (node (lf 6912598055) (lf 8117414146134136815628) (lf 6912598055) (lf 6912598055)) (lf 56630687899719) (lf 2056419) (lf 95668115193886))) (node (node (node (lf 927828394254614662) (lf 954855486422417448) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62125695688745) (lf 8117450182627737239578) (lf 62125695688745) (lf 62125695688745)) (lf 1080978823360118984) (lf 3195149)) (node (node (lf 102815008792731) (lf 1112503468176310308) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 8781587035567761784900) (lf 4362543129) (lf 4362543129)) (lf 68725718556701) (lf 3539287)) (node (node (lf 87421577519247) (lf 103363220307976) (lf 87421577519247) (lf 87421577519247)) (lf 8523341855) (lf 1925227) (lf 16913031292)) (node (node (lf 92919941079177) (lf 84671925010446) (lf 92919941079177) (lf 92919941079177)) (lf 13490512069) (lf 16443547861) (lf 11543707692)))) (node (node (node (node (lf 565257) (lf 138550948364346) (lf 565257) (lf 565257)) (node (lf 1342130966965370924) (lf 130851414065166) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1794253) (lf 17114816731)) (node (node (lf 954848893111279762) (lf 12013600776) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 434227) (lf 107762877497376) (lf 434227) (lf 434227)) (lf 117112149942421) (lf 3293473)) (node (node (lf 33537319477261) (lf 990900781685899334) (lf 33537319477261) (lf 33537319477261)) (lf 1126003273486450842) (lf 193520556802080) (lf 3391859)) (node (node (lf 88521290514584) (lf 7674512144379207122956) (lf 88521290514584) (lf 88521290514584)) (lf 106115691323553) (lf 9372026984762097385646) (lf 878300894926897196))) (node (node (node (lf 7305658333200028598407) (lf 7822176177757792567324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511117) (lf 7305703368091958116372) (lf 103915728511117) (lf 103915728511117)) (lf 14832738501) (lf 1139548161054572732)) (node (node (lf 1253401) (lf 1071955127001006092) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 108862657576996) (lf 134702322458773) (lf 134702322458773)) (lf 1761431) (lf 3359035)) (node (node (lf 121508719730843) (lf 16577839214) (lf 121508719730843) (lf 121508719730843)) (lf 95509714830349899919622172) (lf 15369543845) (lf 3539325)) (node (node (lf 125906229436579) (lf 7231862344203410636812) (lf 125906229436579) (lf 125906229436579)) (lf 1613893) (lf 1007733) (lf 95667980976156))) (node (node (node (lf 147337511141389) (lf 963856090218020892) (lf 147337511141389) (lf 147337511141389)) (node (lf 131404458762415) (lf 7305631313796454940698) (lf 131404458762415) (lf 131404458762415)) (lf 13893165199) (lf 16980517057)) (node (node (lf 12416393365) (lf 990890334647713818) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 8781532987974186729532) (lf 1564851) (lf 1564851)) (lf 16846135515) (lf 3178833)) (node (node (lf 1302559) (lf 7305631303900850290696) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 15504023721) (lf 13087703092)) (node (node (lf 15503532199) (lf 8781532961585907662860) (lf 15503532199) (lf 15503532199)) (lf 127007083520135) (lf 8389599349) (lf 95668786282536))) (node (node (node (lf 10403094675) (lf 9298113870836938735660) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 8117459189826991996954) (lf 62126769446957) (lf 62126769446957)) (lf 5839167571) (lf 3211535)) (node (node (lf 8043618171440365453450) (lf 1112503468981616688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639513) (lf 8117504250012521594950) (lf 8120639513) (lf 8120639513)) (lf 139103053717661) (lf 3342685)) (node (node (lf 12819095707) (lf 108860778528776) (lf 12819095707) (lf 12819095707)) (lf 17114341567) (lf 1007723) (lf 878294296783290396)) (node (node (lf 11342766217) (lf 87970459942926) (lf 11342766217) (lf 11342766217)) (lf 13490512009) (lf 1040503) (lf 105564793733166))))) (node (node (node (node (node (lf 1335431) (lf 102266661453876) (lf 1335431) (lf 1335431)) (node (lf 11342749833) (lf 7231970431693979353102) (lf 11342749833) (lf 11342749833)) (lf 13490495625) (lf 2023639)) (node (node (lf 1220629) (lf 9298185950421209350228) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 120956614574106) (lf 106114751783085) (lf 106114751783085)) (lf 8043744303020015894674) (lf 3195157)) (node (node (lf 33537319477275) (lf 12617932860) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 120960238452816) (lf 12953526425) (lf 12953526425)) (lf 9298154428528259072156) (lf 3539297)) (node (node (lf 53330676293663) (lf 130851011411976) (lf 53330676293663) (lf 53330676293663)) (lf 17114325167) (lf 62129856897071) (lf 954848892238331932))) (node (node (node (lf 565269) (lf 14227865684) (lf 565269) (lf 565269)) (node (lf 4094042157) (lf 8117261028144852451348) (lf 4094042157) (lf 4094042157)) (lf 1925327) (lf 68727731888189)) (node (node (lf 5838675991) (lf 806234502648332300) (lf 5838675991) (lf 5838675991)) (node (lf 1466515) (lf 8781541979780278698016) (lf 1466515) (lf 1466515)) (lf 14295802005) (lf 3162411)) (node (node (lf 51131384569877) (lf 990906279244038224) (lf 51131384569877) (lf 51131384569877)) (lf 33539064504365) (lf 15369789603) (lf 3424633)) (node (node (lf 11208532131) (lf 6936669403027247153164) (lf 11208532131) (lf 11208532131)) (lf 12953559217) (lf 1657386792661942320) (lf 1026927929504596020))) (node (node (node (lf 110511187370119) (lf 7084324429206577840156) (lf 110511187370119) (lf 110511187370119)) (node (lf 103365905588364) (lf 7674728321559367811092) (lf 103365905588364) (lf 103365905588364)) (lf 5436465223) (lf 17114816751)) (node (node (lf 10330428900450345582600) (lf 16577052686) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9002857884217955877012) (lf 103365904662576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14295834777) (lf 3350935)) (node (node (lf 121506840682637) (lf 76974940848136) (lf 121506840682637) (lf 121506840682637)) (lf 139101174472891) (lf 61029808136231) (lf 3506559)) (node (node (lf 810742502202319010) (lf 7231916387398939181068) (lf 810742502202319010) (lf 810742502202319010)) (lf 125908377247941) (lf 111830139851395718072385586) (lf 116558702215196))) (node (node (node (lf 918828892453707914) (lf 1035913684256079900) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1071961176731410598) (lf 7305703371390492999706) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 62128917192777) (lf 16913400000)) (node (node (lf 6789122479188201341064) (lf 936847139521822752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023615) (lf 120958896275516) (lf 2023615) (lf 2023615)) (lf 14698569883) (lf 3342673)) (node (node (lf 88521357615247) (lf 7674584199774221926408) (lf 88521357615247) (lf 88521357615247)) (lf 4362592303) (lf 15369576617) (lf 14362894422)) (node (node (lf 8486285992611741450374) (lf 114358605185036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486466157489704943750) (lf 8389566549) (lf 95669054717996)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (node (lf 12416524425) (lf 8781532962685419290638) (lf 12416524425) (lf 12416524425)) (lf 1646729) (lf 2056315)) (node (node (lf 99516071190675) (lf 846775145363636232) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 96767761055776) (lf 132504104607917) (lf 132504104607917)) (lf 51132995510293) (lf 3195163)) (node (node (lf 51129237069845) (lf 1112503470323793988) (lf 51129237069845) (lf 51129237069845)) (lf 4094124059) (lf 119861130412190) (lf 3359079)) (node (node (lf 10625756950164884652056) (lf 8781289767206029213708) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 11806208975238779568176) (lf 110621361578709332567638062) (lf 85771236081692))) (node (node (node (lf 11208302727) (lf 15435874400) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 7231844334202947633172) (lf 4094009357) (lf 4094009357)) (lf 1925339) (lf 1711436585662906428)) (node (node (lf 10268893319) (lf 891811141905858572) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 7305703376888051138596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 134704470204565) (lf 3178801)) (node (node (lf 103914654638235) (lf 1071971072536854608) (lf 103914654638235) (lf 103914654638235)) (lf 35738221977629) (lf 1603345245797105700) (lf 3539321)) (node (node (lf 29140078370853) (lf 8117261023746805940236) (lf 29140078370853) (lf 29140078370853)) (lf 12953526433) (lf 16175194289) (lf 1135032463510175844))) (node (node (node (lf 109962438189190) (lf 9297933718055750565916) (lf 109962438189190) (lf 109962438189190)) (node (lf 3288719375) (lf 8781541973183208931348) (lf 3288719375) (lf 3288719375)) (lf 5302181903) (lf 2089151)) (node (node (lf 10805780631) (lf 12013699092) (lf 10805780631) (lf 10805780631)) (node (lf 516135) (lf 108863462883376) (lf 516135) (lf 516135)) (lf 14362935448) (lf 3195205)) (node (node (lf 121508719730829) (lf 81372987424776) (lf 121508719730829) (lf 121508719730829)) (lf 139100906021037) (lf 16040911047) (lf 13087506460)) (node (node (lf 1026919682631073957) (lf 96766418878476) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1026937276696404162) (lf 2007251) (lf 138548935098396))) (node (node (node (lf 1216014783430770703) (lf 7822176178857304195102) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176664227982) (lf 8117414153830718210074) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1513271053890756680) (lf 3178761)) (node (node (lf 1270064574955225115) (lf 16577200160) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 3825639449) (lf 108864805060676) (lf 3825639449) (lf 3825639449)) (lf 68725987057749) (lf 3408215)) (node (node (lf 105014166282383) (lf 8117360100739585015816) (lf 105014166282383) (lf 105014166282383)) (lf 8523341883) (lf 126459139653800) (lf 15436636262)) (node (node (lf 10920724719606218145828) (lf 81373390077966) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 44535120453641) (lf 16980549861) (lf 11543511084)))) (node (node (node (node (lf 106505) (lf 12483035194) (lf 106505) (lf 106505)) (node (lf 7181131823) (lf 114358739402766) (lf 7181131823) (lf 7181131823)) (lf 181426532859982) (lf 17114833147)) (node (node (lf 117110136316053) (lf 1112503466297262088) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564880044) (lf 103364830920736) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 14295916741) (lf 3178785)) (node (node (lf 18143888187405) (lf 16577495108) (lf 18143888187405) (lf 18143888187405)) (lf 1126004373065261234) (lf 1144034166482518174) (lf 3457393)) (node (node (lf 106113677910169) (lf 6936642381429482881036) (lf 106113677910169) (lf 106113677910169)) (lf 11806208974138999439392) (lf 9372026984762366017742) (lf 878296496611885096))) (node (node (node (lf 13355835527) (lf 16912449656) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 87970862596116) (lf 33538124849165) (lf 33538124849165)) (lf 14027432133) (lf 16980549853)) (node (node (lf 14429708439) (lf 1112510063635562508) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 103365099356196) (lf 103915996881045) (lf 103915996881045)) (lf 1761491) (lf 3522869)) (node (node (lf 121506572230805) (lf 16577691740) (lf 121506572230805) (lf 121506572230805)) (lf 68723570810909) (lf 15369789605) (lf 3391869)) (node (node (lf 95119098552483) (lf 7674566187574735667212) (lf 95119098552483) (lf 95119098552483)) (lf 1630403) (lf 1974481) (lf 86871887822876))) (node (node (node (lf 1171595) (lf 7379562406379015110684) (lf 1171595) (lf 1171595)) (node (lf 97318524477583) (lf 130851816718356) (lf 97318524477583) (lf 97318524477583)) (lf 14027448463) (lf 17114833137)) (node (node (lf 10805780629) (lf 891811142845382682) (lf 10805780629) (lf 10805780629)) (node (lf 1515687) (lf 130853695766576) (lf 1515687) (lf 1515687)) (lf 6241869851) (lf 3195211)) (node (node (lf 8117414157133615939724) (lf 84671522357256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 9076870067985174806694) (lf 13087637548)) (node (node (lf 11342766243) (lf 103363488743436) (lf 11342766243) (lf 11342766243)) (lf 1468220762757857351) (lf 2056371) (lf 102265185058846))) (node (node (node (lf 927837190347636870) (lf 9298113868637915480104) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62126769446959) (lf 107762474844186) (lf 62126769446959) (lf 62126769446959)) (lf 131955422773452) (lf 3293453)) (node (node (lf 6862900449933387776138) (lf 990890335318802468) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120705081) (lf 120959433146436) (lf 8120705081) (lf 8120705081)) (lf 12839366271999406669852) (lf 3178845)) (node (node (lf 10671579287) (lf 8117450172732132589576) (lf 10671579287) (lf 10671579287)) (lf 12953575611) (lf 8255299691) (lf 17047249022)) (node (node (lf 11342766245) (lf 7231844330904412749838) (lf 11342766245) (lf 11342766245)) (lf 110514274869385) (lf 16443547829) (lf 138550008840236)))) (node (node (node (node (lf 172045) (lf 131954281152576) (lf 172045) (lf 172045)) (node (lf 163834346553388) (lf 5903651739295679725588) (lf 163834346553388) (lf 163834346553388)) (lf 1925325) (lf 17114816699)) (node (node (lf 954862087250813074) (lf 9127780360) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 483379) (lf 8781532972581023940640) (lf 483379) (lf 483379)) (lf 14832804037) (lf 3326241)) (node (node (lf 51129505521677) (lf 1112510067527876678) (lf 51129505521677) (lf 51129505521677)) (lf 1548349) (lf 193520556703776) (lf 3506547)) (node (node (lf 864779649745649816) (lf 8117234002149041668108) (lf 864779649745649816) (lf 864779649745649816)) (lf 12953575601) (lf 9372022478413690945710) (lf 878304193461829676))) (node (node (node (lf 1122313) (lf 756690505747988508) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 96766955749396) (lf 103915460010125) (lf 103915460010125)) (lf 13758931085) (lf 2089087)) (node (node (lf 18143619751945) (lf 806234502782550030) (lf 18143619751945) (lf 18143619751945)) (node (lf 6936804533563976614036) (lf 8117504231320823922724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14430036119) (lf 3522875)) (node (node (lf 88521223348365) (lf 5239505895649074839560) (lf 88521223348365) (lf 88521223348365)) (lf 95509714830349899516968988) (lf 134705543946405) (lf 3359103)) (node (node (lf 99517413531813) (lf 7305649320498383061004) (lf 99517413531813) (lf 99517413531813)) (lf 55531042054213) (lf 958563) (lf 98966515908636))) (node (node (node (lf 112711552966797) (lf 1026906483659112476) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221903) (lf 8117288053041151606810) (lf 131403519221903) (lf 131403519221903)) (lf 1958095) (lf 17047716080)) (node (node (lf 101715631349897) (lf 12013748250) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466535) (lf 7674737350748855124028) (lf 1466535) (lf 1466535)) (lf 14832853147) (lf 3211601)) (node (node (lf 18144022454295) (lf 7674566185375712411656) (lf 18144022454295) (lf 18144022454295)) (lf 139100905971885) (lf 16175128745) (lf 13087752250)) (node (node (lf 15503515811) (lf 7674737324360576057356) (lf 15503515811) (lf 15503515811)) (lf 8486466157489772093634) (lf 8121131109) (lf 102265856147496))) (node (node (node (lf 14161191059) (lf 1135001672419639340) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 108861986488346) (lf 62126769446953) (lf 62126769446953)) (lf 14430150867) (lf 3244303)) (node (node (lf 8043618172539877081226) (lf 12013928496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 114362497499206) (lf 12953526453) (lf 12953526453)) (lf 1135028616763703500) (lf 3318163)) (node (node (lf 10671546511) (lf 8781541966586139164680) (lf 10671546511) (lf 10671546511)) (lf 12819325103) (lf 16040943843) (lf 878296495806578716)) (node (node (lf 97318121808009) (lf 8781370833098833657870) (lf 97318121808009) (lf 97318121808009)) (lf 14027399365) (lf 974951) (lf 109962840309806))))) (node (node (node (node (node (lf 1597575) (lf 105565196386356) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 103363622961166) (lf 101716705222793) (lf 101716705222793)) (lf 1712329) (lf 206716307161204)) (node (node (lf 29139004497941) (lf 1135032458745249888) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 130852219371546) (lf 106114751783081) (lf 106114751783081)) (lf 1744981) (lf 3375385)) (node (node (lf 51129505521691) (lf 16577429564) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 130855843250256) (lf 12416524441) (lf 12416524441)) (lf 1135028616360984732) (lf 3375461)) (node (node (lf 53330676293661) (lf 7231763265011608305676) (lf 53330676293661) (lf 53330676293661)) (lf 17114325151) (lf 69826572574767) (lf 954870333855924252))) (node (node (node (lf 565285) (lf 138552693194836) (lf 565285) (lf 565285)) (node (lf 3288702989) (lf 84672327663636) (lf 3288702989) (lf 3288702989)) (lf 1695883) (lf 1711436586065756252)) (node (node (lf 5838725143) (lf 1112492471449255948) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 114359947362336) (lf 1482805) (lf 1482805)) (lf 16443416725) (lf 3195179)) (node (node (lf 51131384569869) (lf 1112510068198965328) (lf 51131384569869) (lf 51131384569869)) (lf 68723570860085) (lf 15504007331) (lf 3449251)) (node (node (lf 15235063971) (lf 7231817308207136849932) (lf 15235063971) (lf 15235063971)) (lf 12953559201) (lf 202317723467824) (lf 107214464286772))) (node (node (node (lf 110512261243017) (lf 7822194192156302082076) (lf 110512261243017) (lf 110512261243017)) (node (lf 103365704188044) (lf 107762072190996) (lf 103365704188044) (lf 103365704188044)) (lf 7449747535) (lf 2089211)) (node (node (lf 88520954929301) (lf 1071955127135223822) (lf 88520954929301) (lf 88520954929301)) (node (lf 516153) (lf 7674728336952530599984) (lf 516153) (lf 516153)) (lf 14363033800) (lf 3440961)) (node (node (lf 103914386137229) (lf 5903597689503081414664) (lf 103914386137229) (lf 103914386137229)) (lf 103916399665325) (lf 13208400242012121219110) (lf 3539327)) (node (node (lf 1026915284316102818) (lf 7305703363693911605260) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8412670172896167502018) (lf 2023669) (lf 10469769244))) (node (node (node (lf 1171471) (lf 1080949680529866780) (lf 1171471) (lf 1171471)) (node (lf 1071953480082833550) (lf 96767358402586) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1513262256791076936) (lf 3318163)) (node (node (lf 1269787) (lf 1112503467907874848) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 130854501072956) (lf 1368215) (lf 1368215)) (lf 16846119067) (lf 3375445)) (node (node (lf 10805829787) (lf 8117306057544056471560) (lf 10805829787) (lf 10805829787)) (lf 4362592287) (lf 16174882985) (lf 1138784)) (node (node (lf 1384489) (lf 8781587004781436207116) (lf 1384489) (lf 1384489)) (lf 1646665) (lf 8389566517) (lf 102266124582956)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 7674737325460087685134) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 745551) (lf 8523849851)) (node (node (lf 117108257235091) (lf 882803942382665736) (lf 117108257235091) (lf 117108257235091)) (node (lf 864788446912544936) (lf 7231970441589584003104) (lf 864788446912544936) (lf 864788446912544936)) (lf 12544308438262509879316) (lf 3277083)) (node (node (lf 33537051025421) (lf 13153894451) (lf 33537051025421) (lf 33537051025421)) (lf 94905178124558541550665754) (lf 139652608213150) (lf 3424615)) (node (node (lf 10625756967207516225564) (lf 5682263784414951669772) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 11806208975238779568160) (lf 110621361574202983892762670) (lf 107212853674012))) (node (node (node (lf 13355786375) (lf 983136) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350181) (lf 7305631310497920057364) (lf 33538393350181) (lf 33538393350181)) (lf 1794187) (lf 16980599005)) (node (node (lf 14429659287) (lf 936847138179645452) (lf 14429659287) (lf 14429659287)) (node (lf 93091568007182266614972436) (lf 7674638258362913259556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 9003002017000365523092) (lf 3211569)) (node (node (lf 121506840682651) (lf 1112519963803762768) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311925) (lf 1603336999258325028) (lf 3187075)) (node (node (lf 55528357437477) (lf 84671790792716) (lf 55528357437477) (lf 55528357437477)) (lf 12953460897) (lf 16175194321) (lf 138551552344184))) (node (node (node (lf 900812294652502150) (lf 8855220867485170778140) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449485359) (lf 8117504222524730900500) (lf 7449485359) (lf 7449485359)) (lf 7449731087) (lf 17114816751)) (node (node (lf 10268893321) (lf 16577101844) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 8117504237917893689392) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 14228717720) (lf 3162439)) (node (node (lf 6936696433977169445004) (lf 6936669400828223897608) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 16040911015) (lf 10604339230)) (node (node (lf 3154452519) (lf 7231970430594467725324) (lf 3154452519) (lf 3154452519)) (lf 1026937276964839618) (lf 2007219) (lf 139648446742556))) (node (node (node (lf 96217938911367) (lf 954849990474891294) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 103364428267546) (lf 1450033) (lf 1450033)) (lf 1080978823360118984) (lf 3227913)) (node (node (lf 10404369013426501156891) (lf 882803944261713956) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639541) (lf 8117504248913009967172) (lf 8120639541) (lf 8120639541)) (lf 53332555767837) (lf 3424599)) (node (node (lf 10805829775) (lf 96766150443016) (lf 10805829775) (lf 10805829775)) (lf 4228243487) (lf 131956832010408) (lf 16107724912)) (node (node (lf 10920724715757726105608) (lf 7231817309306648477710) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 44535120437257) (lf 16980549845) (lf 125355869110316)))) (node (node (node (node (lf 172041) (lf 131953878499386) (lf 172041) (lf 172041)) (node (lf 163831125229612) (lf 120955809267726) (lf 163831125229612) (lf 163831125229612)) (lf 1695949) (lf 16980598971)) (node (node (lf 117110136348821) (lf 990890333439754248) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564880040) (lf 7674728328156437577760) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 14295916693) (lf 3211553)) (node (node (lf 33537319477269) (lf 936857586157355078) (lf 33537319477269) (lf 33537319477269)) (lf 9224227824150620029082) (lf 53332555735073) (lf 3482023)) (node (node (lf 106113677893785) (lf 7231790286609372577804) (lf 106113677893785) (lf 106113677893785)) (lf 106115691421857) (lf 8855513644349823500462) (lf 878300894658461736))) (node (node (node (lf 13355901063) (lf 6346382606463792283672) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511141) (lf 7674584206371291693076) (lf 103915728511141) (lf 103915728511141)) (lf 14832771277) (lf 16980549821)) (node (node (lf 14429642887) (lf 12013633548) (lf 14429642887) (lf 14429642887)) (node (lf 134702859460773) (lf 7305793448880598712356) (lf 134702859460773) (lf 134702859460773)) (lf 14430134471) (lf 3359031)) (node (node (lf 103914386186381) (lf 15972810803) (lf 103914386186381) (lf 103914386186381)) (lf 68723570745373) (lf 125909316706469) (lf 3416479)) (node (node (lf 99517145063587) (lf 8117288045344570212364) (lf 99517145063587) (lf 99517145063587)) (lf 1728707) (lf 1974449) (lf 92369446043676))) (node (node (node (lf 1269899) (lf 8412670146501176623132) (lf 1269899) (lf 1269899)) (node (lf 131403519221927) (lf 6936696432321592819738) (lf 131403519221927) (lf 131403519221927)) (lf 1695943) (lf 17114833089)) (node (node (lf 101715094446217) (lf 936847139119169562) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515671) (lf 8117450201319434911804) (lf 1515671) (lf 1515671)) (lf 1810651) (lf 3260747)) (node (node (lf 8117414155484147122316) (lf 6493974564656153624584) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 16175128805) (lf 13087653934)) (node (node (lf 11745435815) (lf 7674728317161321299980) (lf 11745435815) (lf 11745435815)) (lf 1468229558850879559) (lf 9224480056518695862450) (lf 109961766567966))) (node (node (node (lf 927837191354310794) (lf 1134999473396383784) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 35737416605737) (lf 8781532969282489057306) (lf 35737416605737) (lf 35737416605737)) (lf 131955422773448) (lf 3326221)) (node (node (lf 8043492070650799079562) (lf 12013830180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825541145) (lf 8781641078763290329156) (lf 3825541145) (lf 3825541145)) (lf 12839492374438441861148) (lf 3195229)) (node (node (lf 105014032031887) (lf 107761266884616) (lf 105014032031887) (lf 105014032031887)) (lf 12953575599) (lf 909419) (lf 878287699444989976)) (node (node (lf 97318121824393) (lf 7305631307199385174030) (lf 97318121824393) (lf 97318121824393)) (lf 1646791) (lf 16443416757) (lf 139649520484396)))) (node (node (node (node (lf 303117) (lf 138551351017536) (lf 303117) (lf 303117)) (node (lf 163834346553390) (lf 6936669407425293664276) (lf 163834346553390) (lf 163834346553390)) (lf 1679499) (lf 16846250171)) (node (node (lf 954862087519248530) (lf 16577003528) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482931) (lf 7674737335355692335136) (lf 1482931) (lf 1482931)) (lf 16443482325) (lf 3375401)) (node (node (lf 51131384602653) (lf 13289021510) (lf 51131384602653) (lf 51131384602653)) (lf 35738222026805) (lf 6913040483) (lf 3252619)) (node (node (lf 105563922088092) (lf 81373255860236) (lf 105563922088092) (lf 105563922088092)) (lf 12953575585) (lf 1974385) (lf 1026927928967725100))) (node (node (node (lf 40134926082057) (lf 756690507358601244) (lf 40134926082057) (lf 40134926082057)) (node (lf 846773498580074636) (lf 7305757411287486660628) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832738445) (lf 14093884496544902529086)) (node (node (lf 31338296188937) (lf 9529876494) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002857885867424759972) (lf 114360215797796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14430150857) (lf 3178813)) (node (node (lf 103914654638229) (lf 5903588682303826657288) (lf 103914654638229) (lf 103914654638229)) (lf 106115557187765) (lf 1099004218327990436) (lf 3383707)) (node (node (lf 125905692598437) (lf 7674584201973245181964) (lf 125905692598437) (lf 125905692598437)) (lf 6778691653) (lf 958547) (lf 102265050841116))) (node (node (node (lf 94568470126730) (lf 85769960816668) (lf 94568470126730) (lf 94568470126730)) (node (lf 131403384938639) (lf 87971265249306) (lf 131403384938639) (lf 131403384938639)) (lf 1695887) (lf 139654890127552)) (node (node (lf 10805780617) (lf 16577151002) (lf 10805780617) (lf 10805780617)) (node (lf 1466519) (lf 8117459208518689669180) (lf 1466519) (lf 1466519)) (lf 1794259) (lf 3244369)) (node (node (lf 18144022454287) (lf 8117288043145546956808) (lf 18144022454287) (lf 18144022454287)) (lf 139100905971869) (lf 15503794345) (lf 13087801408)) (node (node (lf 11745419399) (lf 108861046964236) (lf 11745419399) (lf 11745419399)) (lf 7896134315035445444742) (lf 8121131093) (lf 105564391079976))) (node (node (node (lf 10403111059) (lf 837768493180338228) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126824) (lf 8781541976481743814682) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14698586323) (lf 3260687)) (node (node (lf 1286173) (lf 16577331248) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 8781587036667273412678) (lf 12416622761) (lf 12416622761)) (lf 995415378645057692) (lf 3440993)) (node (node (lf 12819095695) (lf 8117504215927661133832) (lf 12819095695) (lf 12819095695)) (lf 12819325087) (lf 16846282987) (lf 783712106397941788)) (node (node (lf 11879653541) (lf 90169483231246) (lf 11879653541) (lf 11879653541)) (lf 14027399365) (lf 974935) (lf 125356003328046))))))
set_option maxRecDepth 524288 in
private def p21098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x205c4d98a78902f0e2c5aa830d1022205c32d881a945f1be44d48a5b13a20e2c5174a5b844228fe23c8afc945f015437c8443145e247c57e8a7d0872138c03980770006001c07e843306fa187c18a4a2f80aa110c03b824b05021abc39886c117bd27464d486f908862a7c4d9c43916e526a602a8be501fe266454889d10206045408e8a6b147e2b7c0bc8bca933301544cc81791352296c08789b2933303fc51789b31352045c2718b51133128be07f811b024e043c0908aa114b62f2c5174be595c22ef40ad817913be2f8c207805b0ce21cbc34580ed14f92f8e11989de97bf0c3419d46f988921be45084b8b893a13fa37cc6f902de2f7c570471189ae10fc0a48b8a8d331c4434c4bd984962f6414086a58d4a1cbc35649a9823604144d446f78e621bda5efc6f902f22f440ad8bdf0c9205fc221840f154629f41c5810506321abc5f0c7310d1a03b218cca7d0502092c2d485990afe0c64186881697bf111c58146f988921be45084bdd8b52198a37cc6f915c12ed638787270e851be622386f9176a0154221807300ee00cc0188b030c920984288850f09c2138c3028b5517ba2e9c2e788d50c760c3440d4bdd8c0a0684070866105d2173c31d46f995462f741c58b010a2e1be25edc28104962f6a37ccbd10df22c025eec447176b110c5da8bd297b716a42cc4bd98822092c186821a97af25f45eac4d713f92f4e26b851097a308945704bc580a62f125e7c3b3087a14ec1e54bcd80ae2f2e03d8b56979301545e24bc7802a25ea153c33d054e09140e24bbd80aa110c5de8bc5805201ca5e1c11b00b51be62248a1100aa2b8437c80ff0226049453e8a4b178301ec27180f68df3112450880550886103c27b86f90dfa1ac4140824b00ed2efe21f8055169d2ef64bd8bbb802a277a5dcc6050c0214525dbc5030042231a5d9c41b082e2ec630286010a15231e2228449118e2ec4508843b088a2c0422284470836105c28b8bb2976b19245814bb396061924288816f15452ec6463844515d91a3e388868e975f19c43978bad8d16263618680ee918f231c4c64a9d8b6216624c6c4470836105c4c6843b087e276c3248a198972142a4c6c4b9088e112420d8419082e14342858649143210f44c683f1006a0f7a50cc44708922a724fec6490a21231e2238449118e27f2318c6310c6e175a4fec41b0832105c25c850b0c9227f401a83f7168927f6506843b1431231e02c84470892118c20d8419082e13a428b844109720fc428583dd07be1804324864d03c600d401b89fd118e0ba407084cc9757188c5d4c5a90cc92e9e1cf83ad05d12e9620c841f17470a941518012974319942c88660973f1bf43584a9d95ee283428b816f15392e760b7850c9737083406b804e973310ec25483c882d305a40b682e8972f145c2364513887a0192287c5130846143a212c425085a14325cac40307992e4e14f809106020b02189c2a106252e462d784748db31b6420a46778cee1b14372431386fe0c4a5b9c40708e119be38f866e8e7b2dcc39e44278942053a004c42f084e00241bd850a971f08140e2430f853a03a418742d7853a0c3a169c2d705a6060239fc73f0e791b3639886cc971b12741e44b8b894213fa5c4c6d30e3e19f2592cb2500d12e1e06c804a8d771cfc35d460b8bf2182a5c2c38304c51bae05386ea965f2cbc1564b8381be012a5b5c29b0bc22daa5c0c4b90a19067606f819c96ff124c2eb4b6b8bf20bbc5b54b7d81aa02625bdc3850b2d2de604a84fe8dd717e42ef8b1b0c122dcc37546b5824a26b2334c6690d690ab614d82ac8dd31cdc3744b77821a29625bac29f06aa0bf42f882c096e71cfc3904b7185f217e45b841f18d4607c2363c6c70e4b1c9c39242c5853e0b125b8c1f10c121a8e35187170e512dbe14f82fd05812db617c85f9053617840d68b6b8c120aac597c6b30e45287e1c38180943b04344d04719943e044452046c98cd21b22335c66b0e321712359c7370d651ade33586b7059d1a8639386a08e1b1cfc3864715965e2c6a054c7170e29002e08e8a1c801310bc213805700aa002c00480010a1a02a40ca818096d3153c1744b678bea0b0a5b2c3e911212d8e088810314650afe14f82be85870a7c1614b6181b2013a5afcab316bb08ac4e64b5b881a0132134c73f0dd5099e13382e104d12d660d281e496af137407b42bd853e0af25aac2a106252d4e2f7863a96a301ec07b4b4f828a01825a6c13d16912d2e0498b4980a601825a3c3ab073a0ba25a2c4b907bd0f861da83e09687014c21e8062968308e403140a9815602a4286842f00252cfe02a8074967b0c1c58c447980a611e2354c72f0d49199e33386a89677034404c46a78e621a9a59cc25100d52c7e58f86a6966f138c2194b358aee093c10c4b3384160132598c4b3165f171437687370e351b3e39786ce965b092c2cf8292965702f40c64b29840a0132593c45308e52c9633886798e5e19e2065c0cb05d12c8e397868a96431a3458fc7310cf511e621c806288ef11dc20b8478963b13b42f2862a8e031c0c3804b1b88f612ca2cdc45d0b352c6630181db05d12c5e1c0861d062d2c562308078962710f41e54b1186ce06141c945938c02164c587c1e10aa9082628f852c83f308240fc82e8961b0bac18f838c9617147c2a341b5836a004a303c5f90c0d) (ReplayFast.packedGroup 6 0x2ea25dec3a917552cf62068b3c976f056c0cd4bab80562eaa5d7c39b04b60a5a5d6c19b034601240b8816b07522eae01682e89753026c0018048969f014c21f8b4e971b0fb42344b3d81be082c0284b1789762e9a03ac0550066097c03a4aff8bda18ea54fc2ff013105ce0b982e889b313642eb4a57881a012a35cc20d05d10b3e16786cb0d711a36398868c949b1c9430349a1899e15c459e8568902f15c42b785230aa91cbe1d9843b080a2e3237fc05509c605e437f47278e4e26c44d2810713a51c9e3938103023a29b2393ca930222295a339c7310ce50f2e1d983ca8e37015c5e0470f85422c5a37fc0f7000601ca361c5af0df11ac62058476862f0a841bf83168b23164408d8105023e26b22c8c591024e044c4d04591936e043c52e407780ee1644288444385420c5a208c38b050105160108af880c30514222806115c50cee29d81c880c30514226844500c22852153c13d01aa066a030c33b02de0514222844b160e1afc0a2844500aa0a9c19d844300e6000c0308077044a10441868a8288fb1c9c38742a7867605bc0a2847d00aa1114153881701fe1ac44f18113024a26ac5e0899a8d6303fc0878121024e2932153c443179205142228981028a0cec37f844508fa089402a826f088624a449589e500b619d437e86b10d860a04141824b03ce07ac03c8abf000a00cc01882a7174e2eaa37fc14508fa1afe1c4868b8c922f7223ec44b088a2c1a19dc145088a0cec571440f8e36171219dc47d028a11342228b05142a2a9c08f838b044a0cec0ad817915061a2c186840f0dfd1a2e54f8144867711141128b050676138c222844b160e110c4fe433b888a2a0c1868aa70716047c2078a9f06761afc397868b01e12a7e3118445089628fc58344118822092c14086af0d4e086a53dc13100f6027a535c30d12a129365408bc1149d274600281c69367138c4fe46ff867603bc59186be8ddf04145ef447d828a112c226844504de110c50a8b07154e2f541c5815b02f22a0c08286ef13ca10fc23e862313a21a2c39786bf044a2f7a377c105081e08cc5d78bc288fb11f40bc8bd4828b0514570447d80aa2f540bf847c828b05144d986ee8d0b1cc434246ef828a1bbc576802113bd1be620384768ddf110c2da843507fa11ba34dc7250dfd109e39386ee8633075c132431585420c520a2c14515f9062e345872f0d29051621386f9088611242238a11028a014c311816f00e600cc0188921123e2c0c5d38ba8828b11240a28a11088e2f44221818b02b605fc0bc8aa316022c0c1c58517023e19244c4869b0dfa1ac418c4a3f8c9228be2d4865c942700a459f418b889228442238bd1084e110c5518b03071619245358053088629f45ec8076828b109c37c8623087e062c0a28a0f89ae140a4c6c02900991a76362869c8317109c21f844708921be4311844309ae062c5098bd50c92140c2858139016a06041bc86608317111c5e884270df2188c4c6815b02fe05e421f805304de110c23e818a941325f4219447d89ae192427e850b0c0a11f424f866107620b444be84330772175c5aa862092fb15fc2be85d68317135c21f8aa514fe0e2c0828503029229344e8868b0e5e1ab434a82830316079c05d80bd12fa27c60148048931b1be4311842708862f542218447178a2f5c26b843f0a06052400b8a4c884f110c4ef8afd0892109c508816f17922f1a213c42713be2f8c221840f08922a8c1c5811b178619d433886730dfa1cbc39886b10d161a5c140824b142227840ad81791312145c4c68a7a93c3015403b49898716063a213c6f9084e282431184d70a0603fc0a0812f1312277400e8a489313135c5f184430892111c4f08989142627c402d867113fa1cbc0ad8a2e93c3111c221816f1792135c4f0801517ad282621d8427141227740108ae89413111c224844314222c0c0b78bd493c327f44f049998766100c1e54427947e2f8c37c86230886135c4cc89dd153e2f0c1c586750dfa140c27e86b10502092c5078055084e01da4ccc44909ae28fc37c86231332262427e849d004228224ccc4491332111c26b8be30df2188c221805515462eb41c58bc30cea19cc37e87310d621a5c140824b15fe01da5d6c4d713c22f5428184fd084f05e42134aff82b605e40c78bb7084e13f251fcbe3088610745d68449089e277454f8aff17860e2c51f4bad95fa26645f18443081e111c50889df1606016c5ea867102b605e43978bad14f926664cc89f70236262251fc6490cea1bf43588bda902f110c5ea46f995c21be440b8221147e2f8a40bcbe5177a10e4221847517ca205c508844f0b5e2c0a5f2c6f915f92ef640b86f915fa2ef45084bcb8ca614425dec26f048a1fc42d78b5184de099c12687e495bf16bc56ec6490b312a8632486629523185c18a4a798772175a507c24d141d29ae2718510945f1a2c4e84061825628bc03046c18e621b02182c3050761296e5d381a0945f106c07b49d1881e03b240bc6f9102e26cc57e49a981a2012a40bc81702de2ef240bc0550df226a440b80ff13a2296c56e49d1902e03fc4d486f913a205e45178439169128be54f810514f1274640b80ff1352015437c89d1020a045c08f8a2f14b710e40304a2f94f229245e58afa902f205c4d486f915ba26ce21c844316e5205e4d486f9088628bc0bf81791546)) (q (ReplayFast.packedGroup 6 0x35c158c2b101312d5e00184dd027203ec5ab80650a060dfc1a686fe83df07440f74b718bba181a01fc03f16e11c16344870499eb138c07c42ab86e20aaa679c005039505b6130816d13c133c6127821a99df0fa42334ced8bc21822221c375088533ae01a845b167d33a630782aa99cf0d7c5c9431781e60c5a1c7c2f50c121b1c1c74c0d89ae3032672ccbd1521338e00d897299c308e40324cdf83a60862644cc8917c533760b781a099b7137427f4cd9885a13fa66bc6090d8e0e320a4c14900c933562718cd382622f8a668c3d50962306a066c0e1019a0ba260dc45d1835333e22f816f00e5333629d83ce9997092c4f04cc9875e059c0cf4cc7875e068a662c51702be112460b846699871a0c3724c17982e1b6a660c51708cd32fe324845d09ae142a65ec6d30dbd32ee37184689973135436a4c2182de308265bc6790d5928261da8a08996b000c0274cb389c603ea38dc1790e3532762fa8c9c996310540784caf81b2295a656c617088532ae252809c986b112c61a417d82fa01ca654c43d18ad329e2708432994b11340344ca3897a0f7a650c13102b61c6a64fc0d9099d300e20680508e2b122c38a4a7b80f629ec6018512993b070c15f4c9b8c92165262bc40118ad32662008b9898f7129463d4c9788be32560bf8bc4941311645044c9381f6310c07b4c75805e31d2639c02f076a31ca648c43f02722d22647c6791915323617786089917094c5ec42e785ce09925aec3f716b932261bf80fa990f12e4263482d990e054a414c82110520f4c4164c8788be05e45e24c858e1218a2641c57d01b9318e21e83b300a605e4271807313c210cc001825918c603f237dc6830df532062c586fd0d0131fe0af806898fb127463dc3f1079131e621e8c77893a10041e4452783ba149c0d44c7587f62d72639c3f90e2d1ae60fd86b898e3038c06782e88e2701cc3898b3e98df0c041604c6d844e2cd2635c17d02fe0ba2389c3830e2531a609a8c6780f603ea632c43301f6318e30f831498c3135c27e4c5f87920f2c29980dc837706ec0094c5d8aaa15aa62dc46100e53166018803305d105de22f807282e705dc0b946ed88f612cc24786e90dd9315e25283c898ab126c29b4c5389aa057c60a80ec98a300140e44c4f92fa2cda379c5990aae1672064c0db01920ba205fc0bf059e1bca626c15b00d1312e01c82e8989301ec623c4a101b2026a622c4b509092cde02b8b3698870dfc37f4b5d88b22d72620c55107c530fe0db8012987b02642fb809a9793118403a816917912f7e2308bde9877026404d85f7057d30e61eb824b0a82165a5f7c57717dd30de1da80350e2d30d62bb86d4986700340e34c3187ae2e245ec4c2f81c2068a5f8c16717e130b61be86fe9857100c0254b83805210145c14c29961619ec339805a984f00d4612c3b507ee1c5a5e5c44f1795308e039803105d12ce62278b38882b1a3c20a4c2188be144206ec4950946175a065c0dd0195307e2528c0a983b08e402f4bf78b521cd43248bf6983719242854c19821a03b260bc67900d13056347867f00d1304e0f3827e9823000c0254c0f8a9a0f7259bc45d166d303622e84329817100c1e44c09805e004a603c4b907b9301633d806a9807026c2fa81c306020afa600c0df00a12ffe5fd821897fb2eac0244bfb8d561b625fcc43d16912fde21685948a97069c2a54bf5881a133a5f9c3af03412fc60948be297df094c10c4bed8a8212c41ec40ef89aa03ba5c8c129172114de29b853d0bad2fae271873496472c8c26a80ec97d32c8c26a80f097cf10140284be583fa01225f1c07b01ed2ef61cd8bbc97bf097459f454b8a6a152c2944bdd84ba2f5623089e09797094c0354b9180f6026a5c6c205009d0e0630e838106292d8e1288bd896bb15341f04b4583ee081c1744b4188b600d40394b1b82de117c5e44b0d8cf22c2e1268bd895bf0934035407788c201da548c445171927f622e8b908e6f117456f473588ba27f2398c45d17951c7e1118b5c8e3b04245b1471788ae2d12321c053168117f62fe8b0a8a9317f42a445478bfa151a259c5ff096519062ff8b1a8c1317e430445fb8bf6190231fc5fb0c850aae2fd863e85370a6c15542af85360aba381c36316191bfe1508a908d97117c37f46c588ba2f5235ec6cb0d791a2636586888d571b1435546938d8a1a4a341c6c50d051b5639886d48de31c0c378470b8e2e1c2a207c737081d1c2639b87348daf1cdc38446d38e3e1b4a2e2c71d0b89105636b84148dab1b5420a4bdb82562d2420d80f697b311340354b9587662e52289c0530a252d5e02b8b5681f3015c07c40f580ae03d207dc05701f503f602b80fc87cb0ed41f243dd876a0f72038c05500e12c5602a8b1480f3015403c431b85420c6a07bc05701ed12161db848480cb014c032405f80a6017a1e4c3b30791020e152808285830a7c1604b0f8c062c3a2aac6030aa90f8e1da83e287bf0ed41ef4529877214a21e3c3b3078d0f3e1d983ce879b0ecc1e641a9854606a2039c05500e5018e029806280eb118403a4b9987662e62589c3b316252f5e02a803508b605bc0394bd1805e03441fc804a978f0ba406982b3856602625e1c5b70cc5136626d84d8971710ec5c54b8188ae2e02389c25505d11bf637e8712973b117c5ce4bc18a6614e42eb4ba981a2) (q (ReplayFast.packedGroup 6 0x10ca6c3c08d0025361625c83f7181d360e01a8b5c94f30edc53c4d8188022f3a6bfc1310e3535f601a8716964f16cc5934bf189c62fc263ec43b18f935ee2248c171981336e21f8cda9af3127469a4d7788923302616c45108e911de2dc8476869b0d346164cb1861a15dc65840f580f603d26bac6110c551c9e084810d13d116462c887269ae717dc04a8c6e9ae3074c2c285fc9adf17746b6c2f90c11357617d8d2298730db461c4a4d949a1ce266bc73f0bf519a66ae87208c53029406142f185e2178466b429b85d6179c14d86690e7618a26b5c5db0c1135a62f382ac9acf178414d4d6585fa358e2f882be9ac302440a745fb8c1e17ea6afc37d0b31357639f85fa8d531aa410b438f8bb60e3a6adc6390a0530e630985fa9853113461c4b6f8bee025c5b74bdb844e30a23b3c7690ece004a0b2c16502562f6c5a48003082e01ca6acc64d02e21442030c5b500c1355e18382e8988f32d46234d558942133a6a9cb0b159133c608e805a851f31cc57640618b5201841474cb784fe0bc4140406180c231cc4bb428f95e22be45768cb7051e282a609c14d09790a3e22385b71592094403586790db61a045cf867b0d4e01844bb859f051e276400f8d0915720f9c1028cf100a12eb600e8a46851f16dc5648251088e0a3c54d8bad04422fba5d6c59f00c611ac21f8bac851f111c03089770b6e2b242cf846b1a520f9c06f828f1826014265bccb713b201844bb840d00c225dc014804d03f633fc4888915192e31c267fc04b0ace012265bc5b7159232dc36e8d2907ce33fa6a7c029165133fe03089770052007c55c8205009e33c600e80d9148d32de35385b718da2b22030c061183300544ec4bd78c6a35425dfc13116912eb628b8af4972f19e468c406180c2354a595c4390b5f11445b940618b6e2b240308a0b16562ce457c85af00c2282c2db8ac916562bc42248ade96571c4457a80611416167c33c86db0b6a2bc4224846b152211a428b8aed07ce2a6c25c80d509991c3e56f8cb704fd1b862eb897d07723032365c43916991a4628b846a8d1f08f403144bd847a01920c5c0af0a1501de08c8b2a80c316dc56480610836105c6a780530d22017c3478ad9028604dc0a38a9b14ea291c0c5815b00ed062e21f8af508722bc428b84bd031633fa03bc0770a2201cc4f0864d00660992347cd4f00c216dc564843915e21a4402f843f15ea167c11287ed0a2e1a3c54d4691887e2bd420d8417047a017456c86cb14ea0c3408987bf0e1e2d541bf851080c3353c2db8ac90b3e018c5a48221047a2b640308a9b177e04ac57a8a7509aa0c346a386910cce0f7c57c85af0d1e2bc21efc57719e1018637084071a9e018c11e8ad90b6e2b241c586e107ce08842cf8af11aaa2bd428b8b9707be01842d4824f15f11b865d68af11aaa2bd46a78063047a2b645a4859f0d1e306454d468f81fe04ac53a84d5061a03c434786e115222f5c5764c1995e2145c41083ed183135563888d53802e291a6a8c62f0bad353e00c8ab888230c0415e43df8dca1a743718b9f07be25dc2db8ac919d62d04125815b082212f402f44118b6e2b242cf8221082209fc0f58ab8897b03fc0c68989017a2b640a38a46882316dc564859f044208f42088ad887bf00d422d8911122a33ac5a0838307f20f7c1f084bd03c20ba4638820d00a1301e22b8c069a9b00bc0264c8f991e1b6a6a5c25d19d52fa61868be8983330dc5764bf381b20142590c9d9045a2b62463c02f07c111e60af80ec851f037c147822713b10a3e1108911122a2d3c23c806315ea017c57888c7027a050c0958a4715b229d458d8a0b051e0894564428f89aa2fcc0ad828f164230626a4c1430476017a6a3c30d022603c26a2c2ff0579350e0a1805e9a83047c4c44d3f856a0712680c1330e3511b623488c708d90b3e14e836b059d152628f85488a0f11342834c398cf21b3c61c806a856f071c0e681a7056e175a141c38b050503b626a810701d9302e21e8c0a9997056c6654a138052284c64a8d008f93100424e87c88a0f1b3c33c83d500d212c42834d3d886e2dca69dc073034200c40198ba69a73101c69bc5b508ed1c5e1da83f10e2d19061da871685970fcc1e540c5814e1902060c0c505960302620c0391881312e01b8c4a9a6b10f41e44cdb8272336a699c4d708ae142a676c1ed0d461822157c2af0d6633b2698c47b091d33b63918cec9a5f045c5234c0f88b2303a696c6d70e4534ae22884709a53111c2d084689a4f11341ea47c988760f1a3e1c7c30f8a0ef43e4445588aa01ca692c14b0141348e2ef8608811f023c0094d218fda11943f44d118a6e0f3a11acd21046a3442690c2351399344e04a8d129a3f11240354d1d8b5215c268dc29f054a027a68cc6db08d1345e34786e09a2b02cc0094d138bee0b0a11acd13158a08d45594d13846608c455a4d1193aa08bc4e1406d889a01b2687c44908d132362f08c8c9a1b1aec3994d0b881a1332684c44508d1341e21684231a0b180c3008594997700dc1f04061850201845cf8cba9a0723045ec891e953b2eac027450d8c922a72283c15b0a191406280841b0a0d3406025804d03ae31c25d6c45508e12d160a6823b00c90a3e0ad817102d601b45a2824b175a064c1474cff89aa306267ec3a7034533ee06983a9034533e61f48cc099ef) (ReplayFast.packedGroup 6 0x18043314cbb98961902325c5b708b215346f28cbb0c9607e26f2c5b71bb9378e06684cc9a9b0fec6a64de1846e0a626efcdd90bda15c26eec54d0add192e12d864b0b3537662b8856f0a4614fa6d6c5b70df111d6210841908e9036e06d84a7099d360e15a8dac9aab0e645e9c64d0cc504d609a850482ff05fc5e946a9861a1aa26a1c10f02062a52679c40d1651337e06c82e6868b0d1437f449781aa128424b452b8b5214aa665c4bb1a1532be2f6853e867b036419e4c9b81b23552633c01f12d12ffe0138ac297ef006c4b44bd785fa0ba2076c02101d92cc61028d1c8e63135c3984a2f861a0f7a44ec13d01310aee25382bb013903b600d80ec913304f402f45eb80e6000c04c82fd033103b62f580ec8fd308f46a147158c0a180428746e1849e15dc5ff46cd827a068a2f5cb1b02de333c22f817d006617ac06a861f804a25322f5c89f1136296a2e2c0cd02fa296a2bcc6b901960142295c16f0c922fdc28786630a9e2c5a24bc1410135122e1d3868a891335cc16085f10a010f0605a84cc81db1fa407683c088b7051c15a8dc3001a02621f1c5c50de203121e0c01b13010efe245848916610ce624b8338867b128422d40ed8fd20f8c0768cae8637187c18d40ed81da006c4b7433980fa3112141c1eb16d50a0626f8215896a306a076c01b01d90526082819081db227c4b080ed0291080e31786350dc10526013896881db03b44c28d290dba00944a686a7088e15dc59a8283044205244c141738716093c112828081db360c230897b088a080c36e86db0d9e05cc10186e50d3a1b6c36786e3173e1b74366868d088a118401283d507ae253438889830a2e0a0c2bc857b042a0f040768973071608946a08ccb05010a0e36a84d109aa25540bc8cd28407226c67c898309ae152c51741738b3e00941eb894d0a8205cc2b98c9a82e71b3436086a70daa13446ec84d10b0206ac295817312e60e2c1128cdf043a178c2f5830b061a0cf44aa80ff18cd05ce44d8c13047a051c15a898300ca073467984d5040605cc4aa40ed88f6121c44e8899182603b44c180a70e290856012894d08261b8c5cf86dd0d821bdc2c081ab0a560efc5eb897307160894141828103a2085438385e30bd60ce25ebc89b182608f40a382b5130601940e68cf30a2e080c27a8173020e2552076cc13130600940768bd699bf337c3834dd98782121c6ec8973044a0874185830d12aa376e0988c669bb3304c4c1802509aa2f5e4a68db312a928be3248c1b145e12d45eb4dd7804e270a657c7e9171b006c4a24707841217f438687068fd31fa40148025195e233a159c40d0ad9035e06b82b285cf10345c642e385c60b9a6eac37906ae0ec26e9c29f0546072266dc23d1b8d1fa61f18cdb0fd13746206898c9b9f10345094cdb88be103466d4dcd8b421dba6e3c14700bd336e014805514261d845d147e999b6270c1f182430e3e10343f44dc18b3e366a66dc2050052336c6c6c025133d34962a0858a850708941414201840207cc174421f8616087a66dc40d16c112ae25585d6826704cc07d489581560ba2449c40d1b190df61be82648d5b0894356458b8aee162a284c5090cc1116e15a8d2487c7336c1f1803508b622541f5891888b70fbc1f48892806b116c01a43e399b624ac302860307ce00a41f183e9124136d622f81791b6a03f24d9c46102f226ca5bfc4d516fd336e66d892907de0fa46e08c2711213706639891e99b7309c6e08dc715fa0fac4c04b7f820e13d2519ca330c5e18d45bf8cda82e701ec02a84190836004c66981a502e5371e1f38dc71b8227926e5cc71099d37260fd854f0add371e22f8a129b83309c1f783e91b8225ea6e2c43f09ae053427f4dc3847a34fa6e0c45f07d2309c1f38a1313bd141626e85049b7f04dc1204b598a9e2d62356c38b061a0a0435486ac9b5b01ec0998098946710fc09c8a3298d3138c6d6458b849e162a549c3790761297609880f49467140c280849f09b11c7626e8c688e2709644f083790529002e38e800b022a048c52e400b8e3a002c512415582b236b40aa417d806205f21f2c0330e2500d63018605006a0f92515ca33024e048c5154a339526048451949f181a227c2552c447088a2a926dec2a5054203ea6ddc3e908d134261f48d089b7305e45a04db788be05e40394db5800601ca6d9c07b02660ad404f4db1805226a2355c6ab0dc936be22f816f13c136b603d80fc9b570dd437f4c238bea0afa0b4c169184502d630280b505d136a6301856a9b4f0ad40e64be982262fa262fc40118bd314e0838c5285e309f41784b57887e2d5a67cc44519f129ee53d8d9e97ef11745fb4c6388be318a6d2c43908e9351e26a8d468bbb17743044d6785de359a6d1c44d07ad2d1621f8b4482db11840b64c4589be31126d0c16717d505fe22f817f070a01e20a4c43f0291304e21f8c1296df0d4c5b74d6586aa35926cfc43d079d344e1808d1299cf17c4673454b8afa152a6cec5770439366e2068570989304d46244d9986ee09aa6cbc20500a10fe601783f9170d0ac606d82b0972303445c84b7b96f6165223bc40b08ed365621e8642979b04d45e64d93887a26626c8c44507da0f5a6c7c14716912f960688be49b1b31c40274c4781b2311a33bc6910cee33c2599c4051665362e1208b42961b2c3436d4d8988ae)))) (q (q (ReplayFast.packedGroup 6 0xc4446d88970262005c465431191ba35dc1f3851701fe0a841528131026e0bc469a848709ea13e426880fd02b606340c78311111a02f446442f199d624420b1c6db0f2622dc02983f51812228433780ff0262058c498891f19f224420b1c4031b2a34d4243820b00a202ec0b188cb004623d20b1c6f50db61a5422482a1053e145c348818d09f21f840c8880b102a20bc0b1832305e122860298c0911b6235467c88d3111310f45a18bf9183e1f5611d81528f2722dc1fa8db511b90fd61fa89310892314a1fac2db05be039c0c0815f054222dc3ea830d168a24121d4c239075100be0178e2d07ea1e4a36fc2a1054a318a337c4e31b7919b622e8adc86770a8c14f833a82ab07f4701404191d623f44918bdd1afa01040aa83ed123d010602081559ba2226a020c88911420054151829f054a129404e80bb02aa010400c81e7067622920aac46302aa22ec222866d0cde1b3c36f8cc119a222ca450c015115922264508dd11112007444548a1802a005c4504b6596ca223c1f6890896cb0fbc5b24bdd92462f7447e4cd1888a135c6684ceb8036226a5eec8b71ba2008400a888e924723f4150892304ba2f74675815b1bf238ac6ce82dd05b60b4416f8e250e22371c48288dd1262247c4888105061a33e468b80ee9c5738ac47e8b43047610f462b8e3899570a7c1528caa9c732fe463c81529c570a846ce4df99bf223f270dc2a9061a20126fccdd1002e226a491cc2708c6386c2318df91245386e0aa891e9bf3055449c4c0985460a941da8c089b6b04e43734d9d89c636d264cc0291c59318e27180fc9343179c6ba487f89c604dc6de46e789ba36f2188c2a1053e0c8c197887e826701ec18881328cd707e46ef44918cd61b9c24842559ba205544b089a104aa32a40aa8be8934337440aa89a112c12fa600d8a9a934305544b3c015137105560aa82551c56371c388844b1ba225cc4c1811f1ba21c444c18dc712e635fc4aa84d51961055671582551c7a318c1f38dd11cb6326472c853b12d208ac62b841b094a2e646e889670cea19c433385b7134225cc5f48d9d02aa255264ccb991305318e71e8e2b04aa38e42258dd11932396c4c18cc10dba19cc4b3801f12d2318c70d496799e2016c00f8df918c6259a72fc3e912ed396e6e889449c7b38ac6e88945004225da71cce391c5738f412a8ca91c7a09546e387110036112c72d83ed1afe2b6453a8af51c56330272dc01b15e138f600a82551cb638f272ec53b1cb1396e72c853b0032270a72cc4a51caf10041e64e3d80363062631c1ff0a76369a1d4c1ff1c05095612a83a91c7a395c72c8dd118c62d0c4bb4c639ba208ec63189769cb3005c00c8a389caf374472ac01b0c3d39461f483ed12ed38f66e88e511c7a2532729cc7912ed38f61d4843f169239441d4825507a2374409c8e5312d22d146e885b712e60aa45a285811c7a2032729cb45087e0f442c08dd10b3e38f44b4895512e60aa43ad805508be135c186843306362012728c3a9002e006c727cc79148d09566e88255129a09541d48d951c9b006c5234255875208e40ff8e03002e374444f82549c970f9c6bc4c6397f2318c0a94e49890e34d212ac17d03fe0952244c301091138fe25884cc932712d425743a9932638fa12ac5b707520a4c12a8b46932700844c94c45804a28d2040c0811889264e72489931c8e2762724c993002a37444bb8e4783fe390e2db8e429c8b007451a47c98a761f22721c53b080215c2720c01512d138fe6e88945002e267a6aacdd112c1264e6aa8dd112d2005400b89929aab00646aa4c77887631da71ec2c50bea0b1415e82ff0ad6172c16a85549aab374471e894493430e946e8889b113e19946aa84cf098e02bc25a89a10a6618c271ecdd11c3938ee60c89769c6708a47194155861605e40aa871a9c7337444c04c6982f231a271bc30d14e138d603d81329c670c346ce4e3185f207b2717c13117f138b61d98ba29c572fa436d4b8788062e1a714c40318e2012a713c79b03621e7a6e3c23b1b8d389646788cd05d105f622f817c9ba3082c6e84e23881a15ba70bc20b180504260848a6c944b047470b47198c0a1322087c719021e049c5124d21845623da3f8cd210fe1380608e8a4e902f380440b4e219c42043c0938a849c4329bc0888ae49a87350c537811b14bd31be63781c49c3f387c08d81271551387e54a811d15c933be2228cee9c3b00744a64e1b845a25ca70ccd051c0d385e0818a849c2b2aa40888a5e9c2731cc5704e1184562b02707c0d91b05003615a8d3f001a036404c4e0d84562a2a705ce03168e0a62704ce01005a205a703c2e91bfa0a5c702c37b0b312fce2068bf284372c7c10d4dfd84ae37f2148c3ab0521380e14f82a303893806301856e9bff10246954dfd84b60ba26fdcbd90b0a368a6fcc11b023a25c26fbc1f90525310e6d48df6826b2f3438e8c43026937de0e48bd7853e2f5a6fac5b70ad537ce3248b470cc52d660198b589be30e94148459b8b3610b42a78b470976306a6f7c4e31701379e05580e499db049c0878a80875307fc2db8298825304a46f342599b5e09640b78715199e00cc22f83a899bb0be467643a9819a05a41d48cdc9bdb059c5c04c6f8bea31ba6f5c6010b3537a6006809e9bcf01ec5e34de182822ea26d3c2371b4d0e8e1d18de09bcb) (ReplayFast.packedGroup 6 0x241619389a0920307d45ac48f78326375247ac13114f523ae1118b3491cb01ec644473182e21cc2205c40b1a9d238617c8d6a91bb00bc47248d5808224a2459c05718c90ade6e982b680d322cc034840715c522ce0348d3715c5073629d8205079a07346b9804e80d301a446a8c7312e51916322859480d301a456c88dd13aa238445b88eb1166281a475c06915b22b8446e89d511c210f460f872f18162b944758a950a2e23bc2018b130a66125425183b3120e24146278ae7103e2b141058051009a130401685551051207e222881f16c523be0a98bf891d722dc59e8d8a91c325cc46ac06915b223744ea843d002e235246ec8dd002a25ca46ec8dd003a290a46ec8dd00d22b6425288db8a762e5246acc571485234e1298d1e8d9b0ebc23cc0d50d9901a66718069152a234c23c406980d211e60128a4280d3118c0aa8a0711aa112446d8ae5004235dc4ea86dd0db61a3433c847900d1236e38888da80d329bc650806891ab0fa470948d391aa0fa446948d591c2275446a8b3d1589238602c88da91bb007c55a48db8042275246acb4d083a23542318155140e11242348d290b3e2b9c63a88d115c1235609e80d10db619e45db846302aa281c65288d397a22b82468c64908ba23362cc85950496150461848cb80a2304461d81bd013123261d68c2e8a1b117428648c1844e2b1245ec0df117710346cb48b7880a2f3a3fec7fd0db922ce6e88d8a915b15fc62f4713827a3072018cbdf006209742d687131bed22965bd8262914304745ed489d881634da44bcb891a4d2246001804c911f0014026488d84622b02445c48304c921fe1bb8383034104ce27381328a47148c06e482f89c6015c1da8d88903f1684403c6790db61a423fec68d08f11b4633d86d10dba37ec68747f99b6e05e46ce803306fa2782101c4d71836192425a82030cb91f962d0844708d501c601480708fc7057c65246e189523782056c2230dc102ae05580ad00e51f7e4e98995021a2692241cb3f070601ca059c4830166020a3edc7e30fbe09d43ed47e1844e33c2349c69301e11ece6728d908f2710042674759887a2d32373cd290dba1a9c59a45d587ee37721d4c29f054a227219dc3ef054734a4097ccc3167104b606f8bf480830104017829f054a2444096889b025e22dc01288cd027a2cea0aacdd101d904be0208021122104b6020801b1221010616e82df0f66019c02088cd025a226c3c98163087a31ec01d412d80821fe446640418f66010447e824d00ce00bc0968931002e226c0aa843d16920c443eb81431a062374482867b0d1a351a096c02f169e0552020c2dd05be0b6c168812f1c4a00bc09688dd0082055600e88b6808335241d48905008223da097c02f01aa32aa096c12d025e015c604889b005e04ac3c9412f97f236f445b841b003a31ec466412d8f66019c1d9802f05ba0a8c16f829f054a0cec3ac80130076055446e87d7116e04b43de86e71262048c59d88cc825b0a7c15088050baa173c096812f120a18ec4078323075e201a3ebc43d0fa704ac5a44155853e0cec1508805005e055445b8d490fa5055614f82a10676201416e82df0f66019c1d982a3054a1d64009803b0fae055411b87d3861a241219dc7b300ce0ecc01782dd05460b7c15287d3002600ec3f2833b1a9208dc3f0433b920a0b7416d82d105be1fe471282a911ee07f419d47f9805e034465547e5968605543f0c8b70faf007c47b47d380a622dc00080151666226a3d9c8c10f66226c3e9801911ed1f4e3d9889b002a360445b4793802a22da352c6a504fd0106150829f1c3500be3c9802f04de118c07689110f66226c00a80408f67015464c4041808222da3c9c8c1005e0934020802f0f26089c45b4793805e09bc02082dd05b6098c14f87f90fca091418e824303562dac401474f82062f6a36fc04300250bc62c9856e8083118c017826f00820bc436f874f06220b6c16888f70f260ec448f891111820fa458586790db634a434589388f270a8c14f823d171d1d3e02982d105420a7c0148ba517462d2403184210eba1d6c5e28dd50ebe0c7c07688ef0d1e240237ac40d0ff91b7e020802712210bc6178804185460a7c36f8041047a14ec0e54041805e09bc36f843d02c60b7416d82df008200a4131887f0302363c37a88e1117a2344126815f0fa51bd616e82db05a20b7c0118e24808323ac017826f11ee0b4416e820f113600bc16f82d10dbe010407281eb119a02f43d94041828e010236fc905005e23ac13782db05a20ec421e85d50b9e0e2c5a18bf90dbe090431d84fb19991b7e150829f07eb201c4088327103d01062528d1a805f23f4020802f11d50c460298c08805f00bc460416380a638b2073c4a51a6900be22481630622005437a802f07ce039c00e80211116223c5cc8c53112d039e11083f4805f11240b1831102be305c37a8221002a0b6c16f80e7030200846bb802f07a2007c36f815511de1cbc47a46df85ba0b7c01d86de805f00bc448888f07e21f5a017cd77005e31cc48446f58622058c081815f08922c9402d402f805e1cbc48d46df8ea21d3c5d143118dbe058c22486f5062219c237ac8dd00b603fc33746df82c6088400a889b07eb0554690416387ea058c22483118cf201a40ad86df11b9058e3c988b707ea1a5436d86f502c60c4433788dc8623)) (q (ReplayFast.packedGroup 6 0x6e4180829f18460afc2e38b4703c637d20ddc37703be2f5a0dccb89001212146b9828b00be07fc6b285010802101c22041b7860202342e640a7832a2cd2004c06f1712130c18082bf0b8e0a7c5a3839d18460e6c2428b49008a09bc6b981f91bea00240ee87890f1e08443bd81af048e1df2037c1ab090a01141378d73014e01bc0ff821080df06e41cd80d5062a02342428b3500aa01bc180829f1b0e07640db81a5168e16dc6d441b980de0e6c5c484c3014e06ac0468485008a09bc6b981ff042206e426c8d87034a103a0dcc289120615ac3a581ba80df07fc0d58485008a09bc6b9806f03722742037c39b01aa023424283150602327414e828903be382c38a806f16690a766b98045090a06ac14e440f9486143a14ec26f174908463bd87870422177c4818cdd03a21e2a108c7810ef6228c3c340a78736121402283151ae60c0442c8853014e290c435829d0b7a17a42f2886110d232740e0884b107e08445eb865b0c0630e443388650e86160c0e8847d0a8d084642983770422214214ec485008a2e24261885b014e290c435831510a635cc42c829d06f220e406286f10e8a30e214ec045062a12145c48853014e290c435861310be130c42d829d1ae6216423d85ff0f1e1e3406a808d010a0c045eb8603187221943a087430dd2103c2138d310a3e03142768861107221a464e81d903822cd4037865b0525029e0228315090a2e24429878f0f1a35cc42c84c310b6217c06a808d010a06946c38033166a20e405380c50de21d1461c886b0cae21a42f284ed0dd913663c2878d0ef2228c3bf448587b6065c0488153029e104421f864287cb0c0447143db80ae0c54180829f0736023404880f50e3a03ec0ca8379166a10a427383db168e07e401981dd03b237d21edc5b70b8e18041ed439b97120c041d785c883730a145d240458b6e0112087c1a5038d0116022810f0bea06e42e8860107360f6e31d865c87370c04022810f0bea0b040dc83150e3a1c441d78d43117106e614f8301008a043c61185350bea06e426c82c1011a2e2407f8d73098614042428d508387350c35a41b98602011408785f50582308c04680ff062a03545a54045808a03fc18a8d7306020a7c0ff82ff08220afc2e3850100be0e6c0fc410f8ad62d64022c3af0089042e06a8109821606e40878123021106e608587de808b03fc5c483151ae60c041f2841b008a03ec046841116ea039460e81c308122e542808440808b0f9420e8419082e0a341458bc501fe2e24180829f008a164460e841118460afc6d485cb0ad607742938e071b0e0f6c2aa404587ca106420b828d050a0a2c5e280ff171235cc18085010912358c0e181b91b0e01141fb856b03ba310c01d837913c10f9607f852907ca2d242c8852901fe35cc28043e581fe35cc2828b8906020f942e4c40d01c90f9607f831506020a7c0468b49073617241f28bd68a5303fc18a85f116ea0234294871d01f6139c31d452981fe0c046b18c1d0372070c5ba85f1051a0a2c5e28d73053e16446d484ff14f610a426c852903ba2d1a5e2c42f083e015c02980ff1ae613fc1d78590976f073c66e4ba58f6e1f143dd87cb1147073c451495b84aa256a5ccc6030ad92e3e2aa856c971316dc5c443e581ea03ec0ca83e516692e265c485f50b8e0a7c2b8839d03f12e2618082bf03fe15c42b781c316b3240c1494b4b983a2d2a1f2c42307c92d2e6598590966b0de44744a438c020dec5eb490386ee180c0f08bd691d332cc0c0439b86f20e6c07a859091c7065c04880e4916b171c06a82c0914f02440ac46b5935e04144dc410b914e042c4c781131339042e08586b4914f048408745cd8582173404141dd83ba078c6c346ff89e613c441246a39c62176c351431586020dd418a83b107021bfc2db865c9147177c66e46a38d46181a2e4c5c9114622d408f88a68b931724481811b11d1172608e812711c50c560ca8197062a0dd42e48be316a9172621184291485115601984548887185c221431586020dd416085c906292cbe42687c709da1f12426c7cd104e13bc418484790922134276884683b306ec61141d583b20752592c3e71c912b6626b83f715b12c5e06f8be6962b037c6014a9f80a624c2465c05118222a7c4654ae7881a2b9a292c43d0a492b9e35c892295cb1ae454e4ae18482144a521c41b14852b6625c8b8102e22b6256ec44d1a4e2344258842d183511462288d3c919b11344664ad99882378a562c461005201d4025804d090602ac6ab4ab58b521a2c2668dc9162d287e0de82fe83ab075400945878b0e0dc4304873d0c7d0f062528c9e84d7075c135420789ae12e43208b811a6600dc50f41f781be300410381f7156a05c41e04ab581be1c540d08bbd00952a5632683830a2129ee20e8cd894df17846468c850e4514965a58d34835314940d445d38b92174c29f4a4396aa0c5403d84e71165290621c8dfe940f12e406a83f7099927566528cc319dd269661a86dc9343138c6f649738552202249cc43507fa34aa498c8ad087a117448f446f88a211ba494c41b123d248e028804d005a31c248fc3b3194e317a456c41d115909861308b1489cb139c2728bc088ff120423f80fa9237343416b42ff85fe358a488c29f05fe0ba21c8c395058e0e42484c5e1165e3232483c11d022a2902460c22d1181) (q (ReplayFast.packedGroup 6 0xc464578311122d0ffe18786b086d70dac46a436f9a7223521b5c3ff086a0c3c237431591d6199c3408b62861f16d446a42a5853e0a9459d4219889a094438741f389e218aa0ddcb1f1a3d029e3538218812b050c5fc405d901e0c7c40d404386de028c35b400980120e94004835106a6010c180840701ca017c15a8095014e0cfc1aa81bb00ba1fac3dc87f50fce1fcc2ef8a4d081d029e021800906a60d541808501012a07ca021c0a719e6010a16bca4713b2045454d40a7860200241cc8353067e0a7c00180291756029c38a42c387660ee429f404380860c0406c8b6684cb188453c41f189c638d2084c8e105f207c202ec109044e08ac558400b80160b5c4d6899d020226da021c043012a002418081f300120d4402185f7098a0172023c04716ee28b2023c10702322882021c00906a60994004804700860d441a982c285af0b5c50e899085af0464083898e858f04344d142c380be27a20dccad104462afa087ca251c2902361bc837700e1011e004835106a60cfc1aa831d008e0c3c046404780120d4c1aa81bb008d03d60fe81f4808f011c02180f5079a2bd207ac047008600241a987c301ea06540218009155204541b58a5281eb0d4c19f81b901ea294c08a810e83732a14081810f874e2aa2074c7271509017618080d9058e0b0a023c009074a130c0238a4300ba0654287405d80120c741aa833f06a20d4c0dd8047148603a402e80430602017c213831481d31f9c16b87f704221cca023c00906aa0d4c0dd805d00860d4419f831d080e017c0238315011b1fbc3fa87f305ae178c526404780120d4418082b5021e011c072405d880e00241aa804306a20d4c180842f1566107c01e80e5011a2b4c18780e9035e06e4107805d00ca2d7a217c40700120c04213c2b50b91107e20681bb12d9101e1d38008873703b4564436b856a3842132c355037503a613280e8861f211c1b5830f10f90dae27984f110f106e61b581b909e213b441d436b90ea21dc2778840862b22344f441b9837220f2187c4ef10f50b5e3fa87e70fe6176c6ba42b7844e2d7a021c00906a60d541808501012a010c0f9c3a701c9010e004835306aa14046898351008607cc087404380120d4c1aa85011a2602541a88493098a0b5c217842909ba136c0418043056d0b5e004835306aa14042608a430a06105c28542b797320ada021c043187d02ce05980830902131a163c20503eb274459441d59c0228c20ddc1bb165d04264e58223138103a6431885709da217202ec41f08320752004c0090602017417083b101d203540fa841081d30c04004805d05c20ec407480d516e903e63b7875704e61d4a074c315073603a440d83151032042418a87dd062a2054004830100ba0b841d8818309e606f407c40e987360c04004805d05c20ec40848195080e13cc2f283290c22103c39c87330e4a1aec16380e900120c0402e82e1076206543ec42c786d60c3a074c0f91a460b1c16b80e90fa1101e418810907360024180805d05c20ec406a80090602017417083b103060b042ec84ef080e20d21cdcd73104e0c04004805d05c20ec40cb8d730a02209408483010012017417083b1032e065418a8d7309e20e6c437888106d603a4194861105ae29b435e80f50e760b042ec840e8737042427883010012017417083b1032a0c546b985db084e0e6a1b9c3730bf5109e27885db1ada1c8c3848813081f0ca46ba439b90da21c41b580e90652184448d8d7482130c04004805d05c20ec40cb8d730f8a0c04004805d05c20ec40cb81090f8e188c1cd818309da1f2c203c607037b1a6c28d41098012017418a830105c20ec40cb8d730f9a195c213840e80df1a6c28e405d80ba01bc0de81091ae6101c213c7c50bbe1f2a203c05d00de06f40848a43062a109c20387be884f042402e806f037a1f2a207c7bf0f96101e0ec87ce87cb335c39043db918227321cdc5df0bca21a2108c73f187106f60cb8d6080df35cc037843f037a339c63041bd80de1c4424440f985f2348a037c29f00de0b945d3805d06f2290c07c8153836e2d2207ec1c316e103e6048815280bb01bc1bc8009062a06f420d80f901fa2e4c04883e50bea104402e824504210a7603482251399017602e8211840a30ca0dec06f06f20c546b98211032e339c04883e508220a7445381bd081a0e6a0dec1bd00c50e6e4488c62853b137427e4211862a01bc1bc8cf483b3181c0e1c73d1871042607f806f06f20c540ec810901ea08440e18068848f091c0348289823e044c52f426584ca13bc278888484cb220c2798886848f01a45548105150908460378379148606dc07f8b4883c708440f18a99020a29ca108cad714d2041c54741e3823e044c52c410980de0de452183150211077e12686ac83bb10842148510821303fc2448cf5036e2d2408441d9873e01ba0ddc0ff0dfe21320dcc87309e621da0dbc41708361442037c30100120ec445a8bd6808b098c62d8264801300241ed81b70832107c180804503b206e4037841103ba07546fa41b99712130c18a848507b606dc0dc80a7081d06e60048045082e2cfc0048419083e0c041ed81b7008a07641448287120615aa022cb890986002420d8417008a00cc521850a808b002420e8417008a0ddc14481df037634141364045890a078c0d581b9008a09bc6b98ba483c7) (ReplayFast.packedGroup 6 0x1c1c36b82c90e46182a18cc1d70856001c210804506323414217434386ca024446a82c703ae00fc003865f0c020e141a14365812211d21a1c42f00890b1e048865d01221dcc23a8601000e004400787570ede1d9c3b885db058e076c3b686470b0a181c390872b0e1a1c046b8876b068611942b2876086870ee41db892d0a32175c27686a4858f176c3b7842b084216042cb855f0c0e1d8439484650152168a0edc3b9076a076a157c0910cc90aae1cc8244850f0bbc157426b885210840b3851084a3179c2ed87a683cb0d0c3a641d38022001c007875f0ece06243a440918122074c32c877483a702443b985a903ca0dd42b1855d007e183c0e9826b0eda1dac3ab85050b122ed415541d3807e074a0f2c0910ac619643ba81e50f5e1eb407e87a883cb158c04886590eea183c3b8876b0eba0db43348b7083a7001c2108b3f090616a418c41d1856e1d520cfc88b04cd02462d4803f000e10840488b3f09060c62048c75f03a216a42b185670aba00fc0088007001e07943b9876d0ec21dc43b584c905ea1824390870d04ce1d5c0e983650bfa152412883d30eca1d9c2848751030a0e3c2a3831d065e067c04881a083cb159c3b0803f03ca1d7c2ae876d03a20f4c3b987710eca132417a85090c121d4439686c916221da20f2c3b5159907460d585630aba1dcc3b687710ed61d7c2ed82f50a3e1824696852c835f0ccc5b5403f84de1dcc2db87710bb6181c39480a9007e1d843b785a708ca1da201fc03f0ee61dc42ed86070e421c342db876f0aca157c3b5876d1ae21d5c1438664816b0ee41da82cd039e074416787570eda1dd4587858119d1010e0d581ad035e1d6c611876a807f1dcc3a985b70ede1dc447085db04de0044003800f0ece199432e83a5075615543a4803f0ec20b3c66e81ab008615643b581b10eb60afc2fb876309da0b1a021c7730b6e199432e87710bb609bc3a982cf19ba14fc3ab8421000e15543a4839d07561dbc470872105f217e41b7842b00221db42cb81e50b0a24dc02180b50ea114fe0d585b70ea60ee41d983b5050a164c3aa856b035a1a6c29f42cf87720ed40e781d10eae164c3b6403f8ee21d4c13783e7007e0b3c0e787568aab1dcc2db8665075e0eac008800f000e1d9c3a9876f0ee2238439186e90e4209a42ed871d098a1d8423288e10e5202a413785a6898b131426187630eca13b40628d310ea202146f344c987720ecc2ec85e30bb614fc3d540b58cba18041dc83b7076a02d42648a3f0c8e15542eb85f30ad51c760038b5a871b0d8c191838c84cb0dec132470f844a28ba205cdd108150f0620183c0859714ec16546bd84be24021f0c45907c117ae22688d081a7034c2f541cd880a0732178cdb514650b3e1dc83b505e1021e18e875b0eaa0b3c1ab80870e9906ce35e87990f2e06cc3ca43bd8ed61d841de87628e170044003800f0ecd0996215842905ca0dd4132470586960e020e4c0110bda072237fc42b08421bc61bb8e048ddb2d2412246d98bde12ba363ce3715c51af671381ad035e1e922e0c5c104a6093c50046bb8082242a35bc6010c2a29e235ac0d501391a962f9876283b7076c2aa45838eda160c3ba41c98be2072234dc5f50eb51a1e190831f0f350246048875a8c5b106403183571691166e28b859a8c571d7c3b9832f0eb518a62d08dba8c27037c52b410d9356266c08689e281831c1406045fb96c6330c69444ef8bf613bc08d811f022e26722e0cacb049a2832237c403124510be183846e858f1c8c38486e90e521c2c2cf86650c5a189c17e831d0b8210bc29680850c2503a607482c7139507ce2ed860f03e5184e0d582bc87270de40c983b083db09f40f682cd072517fe1c4859f04fa1f6a2fdca2b09de264409289b68b7b185c31d44ef89de241c2de89d289df28ac4d8437f86f20ddc4f0434f850e13ba079c0f306fe0d3a2f4c35d143d109e1a584268ba3065c18245cd86060a2c1d845cb86ca0e322dfc2fd06a20ec2259c2f507261b1c2ee40a585f6029431486870d1209a439684b30b7e182203ccc5900f10b3e1768d68818f028c1674009818e00222e4c60303c20ba22e3c2d31525170e2ca81e10b3116f608c811f1329166e22487fd08d514362d686490d16166c28645bb887a363a298cb3904a2113c640452f8a5e16f429842b7856e1c7c4e145b58c0a1332238c423083611c2237c1d708dd15e606a84a50f250f76302860307b903a6091805901d112f60a384bc8a8f0ecc4fa83b513ee106421085468aa70bbc484454787d22dcc4fc45358be20b02294c44507da3302293c1370476144a282c1d30b1217f2048c0910821081e1038b571849140e1058bf281ef138c07b41f7880607da280c45d176103d60fe80f5111e01440e285f5172513ce3558d2889df0c0c0eb820e89b314ec72b409f813e0894034449997c219ea247c13700bd027e11082271372088c5458b4319b6311454d407d80fa052c15a8499013d0f8601c855307c1102e20580ec89131a9447542198b420862242c6dd0d4e23aa240c43513f900c6230803088fb2d0c3ea8bf888df0e0c44a444b89c2142a217c5bb0b86123a213c0f3062502de05b8d14869f0d3c656441f844a0f7a065c20b1a990136026802d005615e2026c04b009a07ec065440f8aee112c36c4407812603921ffc3ff11a9))))) (q (q (q (ReplayFast.packedGroup 6 0x13a43ad8183037a021a054c009015210640488b49063a0d541ac875b0eaa0adc0d58b6b0ee102be1d983b7001e2df4257400b801200fc3b185ef01221d3420c8b490152002c1aa875b063a0ecc1db86390ee212bc17780851211002e1dc83b7013602bc2eb82d1001502be16c82e5076102a620c8091169200fc004842907720edc21083af074a0dbc3b1874d0bde026c5d885d6813710a400786170c5e03ec2c840918136024400480af16de17bc02280a90ee202143a4875b0eba1d5417d8325121102a6004835b1b55026e004803f01350246004803f0122026e3b180938126026a048c0090cb6031c01f8091050a1d8c3a4876f0ee21d5c5b782fb0b0e17843ad409180120d6c04880a901d2031c1dc83b705560ec42df82d905a209240e485d70c2e02d2074c35b05160aac2e640c78012195c3ba40a980120d6c20c80a9177e02bc5b786570886030e3ba80b58eb61d740e18086815f00fc3b140a9807e00243b1809b8bde0112048c193032e060c004803f0ec61d243a88b6f0bde0114051875b010a0bb406186890e5a021e6468770808b0ecc1db84fb095d00fe01f80090cb6195c3b787750ee20be42ef858703b21d5c3ae8377068900fe24380090ea60c0c01f865703b601143b7858308ea1dc42ef86070e421ca4386873f0152021c3b585ed0aca0024008800f000e1d9c32b858307720ecc1db876108ca24bc49685a515e6131c26786310bae09bc0ee80af01da185c1bc8195072623a2043c1db0eda002432b87750bfa0b3431f40458cb6002201fc0090cb61d4c1818487085610a420c83b30022001c210800f0ede1bfc01f85950ab6157c23983bd0ec21d9c232890b1632062c267403f8cae0022005c2db07610026048871d01221d4c3b98011000e003c3b882f90bb618243958701008a1d7c004874d0ece061c278851a80131da404887530012002c3b980870eae01143af82770eaa1dc42ed82f90c121c8c384803f1742198404d87050ebe1dc43ae861106c62c741c7819f05c61d8c0c181d305aa101a04dc31d06460e043ae40458ee21dcc2ed80910ea60be430487210e7e002c01f8011000e003c32c87750ece0dcc3a88c390eba01143aa809b066e0c74199874d07260bf43ad409b8c1e176c17c86090e461c245b68b1d03e61d6c3b18b6f0e99011620c8044810f09c43af86590eea1dc41b882f90bb60f9430440458682109c37640098ee602443a9800b0022001c007877105f2182c39087230e5a1cfc38486c9016a1a8c3b380450cb21dd41b98751001230e43ae40098ee6002c32c8775001201a40f981e4801306ac048803f07660c7400481b1055e174c18b400986f2003c17e82bf057a0ec41c985f70012026a022c011001e001c3b381ab01221d4c3b882f90ee600fc3af866116221d441c6875d010e18ac19880450ea9021e0d580690722061c3a681af06921d540d6875a808b106430e8347062e2d24124400b8cca002c043833f001e10a41a980fb0c5a011401f83a70e9a2a344e6810314cd021e043800b05fa0a7c048803f07720ed41d882e104ca1bfc2fa8c5c810f021c022803f0832018c1ed8754810f02440638045007e021c12487530ee61d5c0d581cf0d461dc2043c00b018e0bf40228419169a0af41608087035617643ab8bb70ee1031e00582fd008a002c04883b9076a1d4c3b9865d0ee20b3c2c986a30ad606ac611408781221d4a022c0910ea61dcc005809104fa0bf401f84290832001c3b780f904f20ddc3aa85bf06a232743b5804500d2178c3ae83290c221d343858b6f11ee17443b1875100921d2427e84ed05ee260c313893303d2031c39d404588322d543e982448017021c3b98251012209f4214800f0ea61dbc3b8875b1ada09e439187550e1201142a9808501d218b41d3835706821d3407d875d001613a448240e98ee21dcc3ad8045037e0e043ba860f14dd011604380910ea61dbc13c875504fa03e41bb875b0ee600fc215800708420c7415783270eba0e042138073008a170c1334087812200fc16381ab0ea61dcc3b8875b035a021c3a480e9063a0abc31583270ba20dd43ae40e9858e06ac3b8877304a202443a9875b035a021c3a488e10e5a1b243aa871d05f200fc1dc83b500d2154c084856f01d2197c3af85930b961d5a074c4290832003c316835706821d3407d8d5b01d1042604887530ee61dc447087230dd21c841348011000e003c332876707420e9c262408781221d4c3b988e10e421cfc05a81090e5a1b2439186b30eaa0be43ad82c900d2154c04380bd072a1d7a164c03f063a0902163c0910ea61dcc3b8875b191a1c8439f80b50d450a1e2f08286855f1dcc3ad83350e9906c63a9875b03621daa13ec7530ede09f43af42098f362dac3d0419f800e10840cf409181220aba0d7c41906962d241214091858e00fc04881ae837f29bc308875c835f0c0c1a78377000e06bc3168613076106be12181d081231dcc0d58091037e07043b88755035e1d6a048c773058e02441dc83b506320b2410485930cbd0d0e2d0839a841306ac3a4875f0ed61db417985e304121b5c39185dd0ee10b260488365058e075c01f83b3059236640768ac915f2373457842c9858e06ac3b9809107720ed43b582c90b26197218cc36501222354163803f06860ddc18c42c98bc616043b682090ee2) (ReplayFast.packedGroup 6 0x10740fd85630ab634145bd84cb05d206a400341cb947e1a2c1ac8248816f2a3405281cb01e62aac4b0822713f608640f38bf31c89001e00380b683cb001c36f41dd800e2e8a0edc0071819076600388b283a7001c62741d1800e2cda0e7c007086506d600381b48027001c009408f800e1014102804f0a760f3404781a5034e2e3a0e5c0a501e6258401481c719be39120e3c01f1515021e202853b0a9608140e38d9713320f340fa8c51083610746b9808706020d745d580dd0ca218820e4c4050a762cc20e3c405165107160fe8cf30a06385c0028c6f13a106b622281ac837f06fc54d41c396c619ec0e0c6a718d906fe01080a4835f00a466f419f84522fba052c0a5137103a610584050a4a0142052c0f301d20294397896081d3068407480a51b2a2a2c4448e2f004628d207cc19f101103a605281af01f203a454641af814a2d0c0d781a0814b06840528a9b004a140c51a40a595462a3405281a115362c2c33e86d307d200946938a350962036468541bb8b3e17aa07ec44901f903a60748aa3014a06ec52f81370a2608840578aaa83772aa405284d5037e2aaa074c0a5154603a40dd41bf96c630d433d41bb83760fa454d40a5814a27ea0dec13100f603645cd8c3a81f300bc02980f8837711145cb8b0a8367305407740fd96c6330c31440a581e6355405281a108c2325401480fd00ea00bc4768e28836308544be40fd88c603f20d7c8b7048102b6154880c814b06bc5fc80a51922053452f872f01e6255c4b189590e1e392c27940a5834206bc5528aab151a22dc5fc8b4315522a2c12080ad026e02920d7c0f308c625840aa8a9a835b23ac3558628834303cc4b0419f89460b120cbc4d5061a1a4c20741958c0637aa0c5c4610b5a00c4031841d1a09061e11480ae830b10b44be84b50a15042e218841d0405042626b8501040503ce079896681fb03b454d40f3803203ca05ac053016903e6476893081e72fa46c08a8a81d3168455540c7844202ba061c25d0a1902a600388ad087a014c12e8461015210ca05ac02f126102be12981bb17dd02a621e840118be2c4c30d86f2814b135452f409f9ba2256c4b1409b849e07ac1118488812f0d746b1409380ae139c5044091889a314a044cc710999021e1a38d7280df0cbc14d4045888a141c68c40438c8e197201fc44519de32f41eb401192aa260c4b08cc51291003e02088f080171814263400980120fac1f48980801325ec1f78afc800f002c3af80070012004427d876307720edc31a862f001e1d6c175803f063e1d7415080f30bae1d4430287650dd61dc201fc009000e18e40344011800e00243a68639001e1d6c1968068801f0024003862f0c6a18e41dc83b7053e175c16c8535001e128438c400f885210646738b78800f002420c803f169210a421080070caa01bc01f8007001210645a480630caa1dd4005875f06c21dc42f88ce7012e18ec3a487630c1a027c6ae40078022003c003876700160024021875b053e17c435b86628087002c3af8043001210640318b4906c2024418f8068807f00fc008800f000e1d9c005826f0012010c3ad829f0be21adc5e1404380161d7c3b882f50012323439686c916221c0c3a8875d01e61d340c3832d072100fe005875f007e0024022836100d200fc0228043010e060c044809100120d843ae861701e62bfc3a8876b06ce12cc3b8409180121d743b7834d04ea1d5a044c31f0112010c004803f008a0d8431d86150ede002401f804506c209240d5831f010e060c3ba875b1872339c2f487430e8e1d243a986a10d920bcc0f640458016010c6f2800907720edc1b78631008a17c42de8090808b010c0438183007e026c1db800b1bca00241dc836f0c6201a434380110cc61adc2f681cb008a08d43cf809306ce12ca049c79d01e61e42022c7a706561e82021c087007e002432a8043008a0024214842100df030c0798510808b002c004835f19ce0bfc0d081c101e61dc43ba875d01fa1daa021c0a500de002401f8011008617c41af8ce7012e01140e38561099d011600485f10caa0c3c1dc83b7057e0b0c16c85d7056e18343d087950f461e7c04f8d6e8087029400483b9076600440e28043195e06ca021c0a5008600440e2831d056e0822021c03f010e02940218045001219541358156808b021c00786b48087002400585ef008a024c042813f06121dc43aa875b0ea6010c14340a5801200fc1b08244812f025c022409f86d219a2043c0870ee1026e3aa827b0edd0246034875506421d72043c0090122021c04d83b9076e23b4318409b8122026c12287548137027c5464091801200fc00581d30126339c3b4875f00120bd40c287630eb6348c3a885df0e4603cc359875d063e0ab46b38085035605641b081d0811300242f8875a807f002c004800f007e074c0d180910bde18dc2f88c3d09de1ddc3c38783011228d2048c00b007e074c0d18087001210a4210874d17620ee41db86310136175a043c30f08ea2372037c00b0ebd00fe01f806f061e11d446a406f801210a41dc83b708422ec4318403f801210a40078c93007e042c3a6403f8b221d32005c03f00120044003800f0ec6002c0c180a9010e35cc5ba8749010a1dc432d82fb0ede1d9c0528765097e1d84232806f0c15021e008800f000e002401f8763012217bc00580af0ece)) (q (ReplayFast.packedGroup 6 0x276439782498032251211ac0631bad02b663b89d880c7010c056806284370afc58541ad853625da0a6c68d01d502b60568711029a393c01181ac829b10fc029802f07d2135c22e85070db634242cf8108815b02b40178c79087e014c0308108815b009c0d68c7908c6006c142896880c7010c056814d04be10fc0638062835b31e455c414d815a2ffc01380fd087e2acc6488b4500c629840348221191615dc129830d043502b621f8463046a09240d6825b04be095413085a104ae394c397871100c22d24523840d029a26340348d450159098663c8ac884bf31e457c41ad87d2118c11a825f018a286c4a4840d035a280c70b823b0a061044034897313d903160aa80c484bf097c00b871113d9097e23180ed0e2209540118a5484b731e4505425798f2118c57c8ac90686026a124c43f00c5031606280ec846b27fc5618c7904aa03b455c40b59402170450280b513dd072e26b845f039d02d62d086ac808702d402189c3004e276411a81cb139a027c4e189e9003225142228c53135e22e401781e983d222b42d6840503a20f14124825b04ae372a124c45d0b2e1bcc2a786531b9508d604f89e9039627344f589c3003225141058445015e322c0c3822100d219e436d86910b3e366c7118df10a662c3a0e5c09f039627a20e3c26f046a09240e3421586b61f1a0e5c26f0a2e090c15b87ec837f090c424407f88c200a401784e302f22f545dc807e81731c8c5b840b58086027c4c589c3004e276405a89eb138600644a280b9037d071e034815907160aa4422884305fa0af205cc029117200bc0bc8bd500ff098412f889318e21ae425d807f017106fe4e1809f13d200644a28dd1048626bc15b81070a2e00bc0038151109102d64f489c3003225146e889cd0a2e09a2054c43d1ba22fe46df8062808709dc054809f016a06fc0e58275013e0abc16184051a6a121c21e8517088a00bc16082150232322c33d86790dee1a1436d84f90d22188c2cf80430416149c02881c700d1010e47f804318bd08561dd827d04290b06011843d00a600bc1608a5501d22b52161c88914cd0afe111824d014e19ea157c517198a2c941574275805e101413a881f004610f44cc84051a6a09bc02982bf0583307c4678930857f24ec52a813105822b8213ac5171a6a121c157881f04e90abe3f186fb16fd09d60298a8711be24c20e5c1bf016a027c13b85170152014c222802f11f2101469a848703962acc1058b3301d22fe4028802d08fa28e407f8137017601a410b86910b3e24c440b42178dba1b9437b86850d3a13e4045832f0321072e47c8053103e24c456141bf813e09dc05a81bf015211140e580271592085c6298a7504ea0a2e11d848e84eb021428b80690552385c208880a842f140c52341f1998a35ec0ad826a8397027c0df80270046145c2228a4704ea29d40e5806915be088c126867b0d4e085c18581f0839709ac0ad81cb194909d62228c52843b145c57c83e9004a27546628a5502b6335454341bf8a2e2ae41f4802513aa33140ad8274816b09dc054802f05160abc04f8517037e02d450180e9004627b205ac09f0a2e06fc4628053005e02d42d08931143506fe2028d35087a2664014898d0096156c0df40b5880a34d4243843d133214e428b84450d2202d436e86e5118a1bdc353869d16fe27cc27282bf00d204dc11188eb14360b044f6811909ea104c10e81d3061611fa160c49b02662f0215fcd410046056c66989ec855f10f44ff88f9080a26646e88d35158a2acc05a85a115850a2e13b80a908c60a14231828b0536055401282ad94060aae28189ec8537282c6e88ac88517027c14d802f081a009c505846105150a6e23182870b42118c1438445090a1a42145ca0b122a284a143ca1b02aa2be2142c9ff02aa2ae213bc0a9158209dc20280e70046294a13bc02715e907ce10583e9126a1114234859f081a248c0f5c39d17a502d6014898d0096156c2b184c11066208c1e9882a8153027c0f581f3015209dc05a427b826e2fe205ac09f12d225dc13d80b5130a207c4b7827d8a4e061c034427b888a09e66298954816b227c05a427787da35ec662815b002e006413aca3919aa2982135ca4719aa29d2104c25d032902a60f581f3041200bc231897712d2252444f826b12de0954054898484d7027c28b802f04ca2614134c4850fc9099644f8a9e83b304c403d88e503b109462438b7e84130064104422998ae295210aca3d19522b22104c017157232a451c41f588ba341c5d841f3958200644c14149871605220f6c94d19aa00420f5c02717ed031612a8984817f02fc06241c78176071a0e5c67f0d3235020e3c2a9011506fe26088288343135465c8b7f09ee15d42f2847b092102de08f8107129d027e04f8aa2814b072c3f8407388be00a4017820d03f631ac039409f816e027c2d681bf0342101410581eb038e02920f5c53b0ae107a6202820b01e716b42b8409f837e068405b820b1c8602dc0798463013e27ec55580a51c1a02ba05bc0b7037e03cc0f4802f12c223b4043409d8802315c2528e5901b22e1c5f98417083a3044015802d0ac6156c04e8d0516f624420f4c0a5016e06fc079802f03d2315c72c896111da105c20e8b8717e600ac2b186b90ab62dea0f4c01f003a28a2003c4030052118402a8c1f01b2129472c8b9b16c2) (q (ReplayFast.packedGroup 6 0x6c04b802500ea22f44a64097803605b404b419180ea294a0b6c02501be010403a88cf0c261034015802d009b01340b88a5a812f01d404b416987a20262075c15f061a041407540758e2201d204cc0590085025e01380251295022e26881ce80eb01641e8800d027a010403a875901a2017c04583e707d2232c4d48d9700a2304448a8061056200ac35c8099012e0e5c332408b80b20f440068075169a10743ac8041011605a448a816d0342282a0b6c0610bd505a602c83d1001a01d45a6841d082e0344045813d08c605540b480d3918a01040d1819b06f2034a0b4c0d10082066436d8d090b3e341446681a306f6034e206804c80eb01641e8800d0d9a022c02c83d1001a01d40b480d300362d3420e896f161a06ec684416987d20fb40b440d381a601d20b4cca912ed034e6548061011601641e88191001901d6231807501da006c4a440758082022c02c83d1001a04f40e284610eb205b403a891501a605a20e2cca9141506964a4801913fd066606886790d9e30a46528bd91b4633fc0ad824b0a82000c015802d03321674521809883432f2410689f081a705bc06941918bd610745a6414987d20fb44ba408f88ba023a045c05907a20034231814901161d641438af907d2019c59e8ad504ce093437a408b8292022c4c24149811601641e8800d02921c4c6e38069167a260c4b4819712aa05940c38948829301641e8800d027a32a40d080d100be08840a483e707d236c40288ac90322282a0a4c05907a200340d08b4d027a052465481a5038a07341338c8b04a619ec33c87bb186a1b6c2758cee839b280c133824f0de9071656485fb141506960b281a4834332a4045846312ee25bc07680fd12910526654805907a20034231814915a6068407e8a16829305245a6419183ce0862045c3ed00b20f4400680411952022c0c88165169a09640d241978226065a0d2c463034203b41a18a7508da13544d2419180b20f44006813d00c6064406a8cc68323006c564406387da34a436d867916c6018a045cca90115058656480251479018e00d8a0a801b010c03180a3001a00bc102853b080a2e64043403f848a0732006c0a3013e00fc0218063001a058467c89d882c3058436d8679194a056c3fe819107d22fac4d341918a2e1034410418b8672074a0b0c98b08162762051c04300c600340518945018b006c4ec40a38a76251400b80c4807f010c031800d13d100c62cf88cc801b360404f8031007e1114051800d07d2314c53a818b02c22b220c5c00d07d201841028445161619f43698e230a820f640c2c4b1017f138c60d400d840a11146608d7b198a1b6c0ad86790d9e2f646d1824b0a82061405f800d031600946a9418b961628f20c2c205047216b4149400d99a6003452e8423085a0e042ce40bf9616299a051ce5100ce02fc0f6403f805e360401f408f89c215fc0e7403f926a2bd41f4845d011e260c10285a90c9228fc2f58d9b0bda0612018cd810316027c01780310a2e282c0128cf913da1b7437b801b129208140518069007e0ab2051c147056a00346e18de904a227ca01fc20519f21b9434e86db0d9e1b7437b802513da0fa446288c3117e145c222811f13120e2c0ad81910176028c2068cdf196a00ac016803f07aa06944f98cb909aa2dfc29084f70c4a0efa0d2c13114ba035c42a837505d1062e6c0802f013e00c4230802f08c6062c07681a5122a373a0c5c2390315069623180ed159225dc00b8a47034a336c03441a58a52005c1f684450db61b3c1eb83d50dca1a7436e890f1226145c112838b1a82056c13586c10dee32e45bf86ef0a4215ec23d85e507c500c650b8d8108c624d40d08239006106860768af482c308e40e2400d826208f4006406380c6010c0b081a1088a027c29d89eb13d2262c40f89cd03fe322c33c86db0a521a446e089448343010c0318161013e27ac4f4898b13b2323c67c41619b0205840d0809f088a06940f681f11416207c564823918a629d40e2c28b038907c60128cf90db619e40f88c8b055507c601283e90a2e07c440f89d5198a299c6508a3c83e333e4012844513da280c36e86a70aee093c61a8cb909a227cc10f8dda83db145c4a4897713aa0fa4012815b03d9069610e8a1a834305840178b09142e2bd44c180fd15a6323c0f94161813e0fb404780bf8036005c0f88a0a811f006c57a408b80362be2037c0550052023a031c04300c627a405f8161013e145c02a81ab08c614ec4f5894504aa10140148205139a0f34027808f0fca121c05d899f0dba1b9408c86f70d0a1a740c884f509f2022c269806e82c302fc0218063002e14ec062ce59133d02fe04f804300c627a405f89d908c603120aec1a506f902fe22284630a521b743718b9f002e006c4ed899704aa057405f89ce82bb27142d08172817f34044d385771971018e03180be829310f457a40bf813e02fc28b8d8115e902fe05f845f1b0200bc48a8dcf12ed02fe222809f08c60fb405f843d08ce243c4898af915ea1b7436d825506861bdc36787b307aa005c2a18a471afe29d408381a0817f36041f68445013e118c487891315f22bd412a8cc115920d0c36e86db0dca1ecc37b86cf0d3a15141ea8017148e12f46bf824700d229d44c4814916fe05740b080be846b29dc2d08a6280c7118c00d80c4808708d403180431386) (ReplayFast.packedGroup 6 0x2261e8809f013202b41f383ed07d201240038445008222e44e6898b13b225145b1853b040a266406f867d082e106c17386d3005a0acc6ac8bed011102b604c8049139a0a8c4c540998092118c07689cd13b202642d0844507da2a4436e86e30db61bf436783d50962117c0b78577049e30d42c684d10c7a1452052c6c5197e056c25888971949027601081ac808712646524007813a01244e1801907a20274021800700922cf44a2409d8042005400f8ab912d200741e08a3880eb16b40fa850c80e70dbc12c4007800e01cc03a402780922e32003c027000d01fe076898a80e70084003c00700e601244e6407380fe001e039801f157201cc0038ac3013a1cbc720409d8b4211141e880a5013e027456040a5803a15e451c407380ea0f44021800700e601244ed801912822c6c0248315130d01ce039807507a2010c024801901332e0c4a2407380ea0f440218007009201cc056831513d501ce0248073003224f2039c04900e60a8c1f6894480e701244f54007800e03f404c8a0b014a034c2d481f5081a16a451f80731bbd029623180d3081a037c2da86bb029102761138676800f31dc07e800700ff007c5594007813203f40208401014a001c50b89351589001e1e8800702c2012404f811d0a2e08c4020807f013a27b43458a3f042a071a0b0c04108022e0c46280ea800f01044ff8007003a28e2052c09901fa1004024844507a2058472080150462059404f80a50ced05960208949113e14aa0b0c015130501fe003807f02a206fa052c59f014903f61e880430132012407e8987137622a44558149003225020a4cbc9041a2c5207ec3d10086012405689c300920922056cb831315026607e8099015a1cbc00f8ab881fb02640568c7701a700544bb40ad8132012405640998132034c00f8ac0813303f4069809915920274084c01d147903f6069801f0132034c55c83d101fa228404f40fd8082037c20285b501d503e62528b9081d7037c55a40d381320f4402180410092276445c80b588ba1a2c32480df115a16a41d6839f0b32165466585c88147106c26f8bc113310266051809918cd028e04c80491289026600a801900eb01244e140638e6a10b4336404980c610fc024864300b20f440218b4f00c5012602483e900ea028c564407580920fa41f38063087e01641e880d3014603e45a7809f0086304c03a8b49027202d203ac06300920f4402c8b4f0086304c04f80a301a60fa403a8067013204e42e08b0b0cf61a043468b9f01fa168411a80eb15b503f65a7809f182603f40b9806881fb2b6c3568a768133099c2e08af900c202642d0884e816b353c05a8a0c81f301241f68e5f0147028c02440d380920f9c031805907a2034c5a780431a9e018c02480d307a22d3c04f805900861cbc60983e914162c2c034854b0cf61a3407c80eb14e903e648a82f081a7012405183d116ca018c21f80530b520422051c3e71af2018a04ccd2f00d101260318c910091025e09c84dd087e13fc249849f03a5018e02c83d101a6018c04b80990341018e03180d300b20f4400688bd07ce2f3c0a44099801a04ac60e406380b20f4400680d3117a058402c83d100c6028c0698c1d0256394404b406380b20f4405181611ca202640b0846301f205940bb894900c6368450d409982c2394407c816100ea03f404c802505462be4585867d0da6061469340fd948e28f407e8da1032d05860698bcf07ce06ea069c05907a2034c00683ed00ea079c0b68b3d004625a2069c161009201641e8800d02ca04ac0d280df01a50696024805907a200340b28161034906ee024805907a21f5c006416180b20f440b0800c832f009452a416d967a25320b0c161009205a60958cc882c301243eb807502c205a403a82a314aa009457c41699b42012204cc025159101260248097087e190c04c40498092299c0b6818300b20f4402181971b2a065c0b6818307a201640218049012e01d451e88b7002e05a20cbc09702da060c1e88059008610fc321804908c6065c0bb4191968a01a20bbc39b140505b604b83d1169e027a024c04918f2025a024c049002e01d47264049812e01240b6872f12a905b60248075144e009453a4049812e012439781698776394a04cc3d102da0262024c09702da05a460983d1013e09bc21f8463032203b4034897707160c340148b49040a01240bb8c970ba20c4c4084191832e06440128a0a8323065c137807513da01d42318190832f0f440b6809f0fc619ec346809700b2010c60980eb00d106460768a4682db2d3c04bc16d012e03e40c888b71581064601180f9032105b607c8191002e260a04bc09715ea03e602c83d1001a06ec0d08d491b2a05b403a8a2700d203e4530416d967a3524034819706de05b400b8265130905b66a48069032e0dbc03a805302d906ee02c83d1001a025c53a81a1012e07143f4823904de07b40fe829b088a06ec33d86dd17b22cb423441c5839a07120f6c977002e07120ddc68d037506860f381a1012e01641e8800d117a36040f641f38a2e027a07cc2a901f107c671f8d2681f3100407c8d3483db005c4bb41e780b20f4400681990342025c0e6c023157106ee6a38068834306ec0d041c580ea291a0ddc075012e360452341a180b20f44006809700ea291c0ccc0951b1505b6467893114a9025e02c83d1001a)))) (q (q (ReplayFast.packedGroup 6 0x216206866502961ae4078404995a22c6c02489e5160e05b450a4049963611740fa804911aa1924582873102160292024c48b0091018e21681b080933684024808509d2055c024845d0c923684056824515c60214274809915420eb432e85350249012652884e903ea012447e80ea80930ce40fa845d01be2c6c3248049074e04fc0ce82a5014205c44be80a480932fc406f8183007a0124571824500c60304119829c80c707d406f8b1b00c621fc13182dd05aa075c5fe406380c6064c55040c1909220dc060851c81430ae4050416d838219ec59c406d8d0601b20a1c005159901be0a1806e82cb0b7c16e803b03b902c606f88c90336068c1cf8bab17fa06d4058820082c3036422d414b8cca0dec32e4149916e06620a2c0051601001e2a68006816702cc0d481e4813b165c04e8b6882830b2c1f983e10baa083c1688401181e153422c8605096e15a445686451781001e1f08006826718ec5a9853d079d04a6185841e824f23ac4de402d899e264c01641258f7a1efc19287b881f31f6c09285ff01f1049640e82711001048625a8b9c815b0c6c0564013820e004a051c4e1014500fe45b803e81fb0fdc07e410f88ae286203fc4db00fd04260678cca81fb30dc10340f984e61fea079c041122d03c61cf83ad01be2a7206bc069044a08b44e340d38de20292062cc4b19460ba204cc09915c502b61c08d5f16a9028625380a0814b170c131859880bb0fd402e8323065e2012024c04915c502761c383830b31026604c89e3024a266a04cc1270242293a024cced0092278a044cb5d006e07e42ea407d97c21a5a037c0df19f9004e226801280b7007c00e8a368093044c4d5401382be06ca006c05700f6004a003c8a50b2d001600680150092001c72e800d003a00144a640518d1a19cc08884d51972016c10980f0809f00540064049815a0014069800c8063103464d402d81be1332002c005009e39740034005809e00340188021000e07f4020804907a200140448051167a027a002c00d006200840168061009e001c0fe858107a200141f38e0919bd00160068031007a09bc04e802d0da219cc02d8221001a00c4010804f000e07f40248cdf000a34fc590404f8062001c0fe8e4300dd011624a83c880630034027872f006200845644031808a03fc0038205009e026403e803100590266052804e808b013c0168007007a00340d584450e5e02b40228ac8809f001c062853b1cb20314016800d07a203cc02780d7013e2e0c0e1809881e70424006409993da048c50b407d87ce311a027c02d007a003400381ab088a01162d08577044e093c02d8675173e1bf4333827f196e162c2c683df03de084434f4031801a089c373402d801a001c02483d1009e008404c80f3008a00c40168144806307f437084a9013e00c408d8068805b03fc0fe8041122a0184028809f17ca2ebc001802d00562f1a028c183023601a411b807d034e34fa022c0ff004207f402083d10112011404f80d1175201441e18da701f101160c1811d1c3e043c49a804481e70264006804f0042001c02480f30e5e07f40308a4705ae04841d1806881e70f44006804f0132035c04f800703fa008458b808881af047408a8a528113022457a4099800e0264006814501ae397452a40d7803a003204cc0990e5e035a018c2370061035e0798099001a013c0208021000e07f41e8891500c203f404f80d102822f945d78bfd0006035a07ec04f007a09bc0068021035a03cc04c8007009203f4652867b0ce6016c19e8b2081fb056c0af8bcd14e903ce04c80a58e5e01ba04cc099009e001c0fe853b080a03ca04cc007009e0034020802103fa01241e8891500c201bc04c809f175e2f941d1802d00562ef40348b2102520a5c02d8a7504961aa4338409980de0104027803d04de003401081ad08c601242208af5122a001c0488a7500f6036415d818a80df00340108bac809f003400383d1009e029404c80a500de2b5207cce2101f2387a037c00d17b602940378a1a813303f4091811d0222049c52a809f01322a1a07ec72f161101be0278007001a0f44037801d14a9029602781c9000d013e003800d040a03140568ac915f2013c50580a507ce03f4034813301be32d424b8a4702422f6a099ca0b15920f4404f811b17b5029602780a5141503f619e8bac809f001c35e8041040a013a03ec91505ae040c03e8a74818b003400383d1015a2b2457a80c514162f6c044c127023a048c0888069013e291c0448a74818b06bc5d640ad8042003204cc069011303446c1402784661ee2006c007001a1f240248089004e2762044c00d009210344ec8c9b1b1901fe31784fc809f00a4206804f01c6135c22f8bb118d605fc449407d80fa36cc09984aa806334fc0a582b51bd100361e8803103060032022cda71b6604cc62a4031813200c40568049018900c603f80ad000e14ec20084d907961254251841d0836105c04480070a960fb40448049008222e42eb864f00620112075c40d01d502b6056807f0092273402483d1013e25144ec80df081a0fa4585867d0da607c2056c0070a76100404480491662251203fc049131602241e8809f000e012423180ad00fe2762056c0410a9614ec20084d9079622e406e841b0c9e3082044c04913d6022404cc049013227641e8809f167a2e3204cce47000d) (q (ReplayFast.packedGroup 6 0x200a05ac011000209bc05282b7048602b46c28b50815b00544c540a59afa025600880b5184e004450580010b4215dc298854107ee301a01ccd8513090046008801b1b0a011a008c01b130a029400d800512f600e407e80a500360044231826f01da00144bd89491136025415140a58036260c00d801108c609bc076800512f625242d08447014a26844b088071671029600885a10036118c13780ed014a00144bd8025140e2532001c003189a03da008c039018200446e38e54807303bc01c833b08c609bc07680211315004601c8005002225ea03bc30d02be0534024c67b18fd004603b801101fa0492008c00100720044092861f09c6376c1c084e3000a043c4bd40118072260c01c80770182000405b80490b02118c0638010809300e44aa8001007201dc06080b70092118c1b78949015a3312024c94712c6256452f8449009102de00280b700d2037c6a5897a81bf25544c284d5088e32c2056c3e70776002432085b701be02b205bc0b712e2257c0828952816f0a2405b8958812b0f9c04a407780ee2d3c092407780d20494089812b00ed044e01c8001024a260c4aa8113004a253409e830d054e0c4c3df4125800200e4077c0211289031e4c28d850011030601c896e809f0094525404989aa044c658403980360006024896f000201245644001807231e40008ad30093013c0248976809f01240238049000231f44c14049800200e4063804f00920dbc63c8005123a2a7a027c36f0182031a022c43d08b20fc40228b1307ba013a063c03900020dbc06380ef024e049421f8643000a006455b412588c62bdc0928aea824f36540028019157503be61380c780720004063804918f20512063c0390002031c5a780fc818f031c57a40df806e07ac0c040c798fa285c63e8b09018e2d0a064c08f1762031621d8c5e807300e460c4095825a2b6201cc0390127005402640398002005463e89e88003000401c896e811310045e083c6807300040a1800100722b2203ac5a9028100e600080c9002a2732003c5a9000d000601c8001008f00144bd4001808e00e46be8000809f14dc29e809280030dbc0008089130900060008447009e025413d896104f22522027c001087a111c03a806912aa0b2c02740a5929225842cd895480eb00041b780a4809f03144b4400186de2514000812718cd000602780011c3a013c27484ef02b2037c49f404f87e203ba01cc047009e00e46be8074807300e403a80c986de10f402983f308ae12e41ee891f0192317a01cc039002a262c09f8068808b0fc4022413f830e391c4e1412d8c06301a093c1270e2d00e601c8075002a262c22389b9025a166c34889af0db619e46268dee825b0e942cf8581015e088414a829903ae09b41c28662807301d41b7800187e6115c38b84b907ba00e400081711bc5049e29d81ff046e2742092c25904a9042e0118a4a80eb0054002840113be039c00b8a4a809f011c0278d7d0216013c12e836f00e9000622b871709722e0400084251251042e0028b02809f011c027836f021600544f5410b802a001404489de81df129464340df8a2e1f1a027c36f087a037c5a18b4d0472013c0778a4b01122952077c0ef0112008c56140ef80462aea06fc0df002e03bc085809e81df145c0778449198a31fc1f3867b1a6a1bdc12840ef800a03bc50840f187e234d4589843d00a6301c0478522811311641f985ad0a9a0f7404488ad16f5037e1b780df000a03c40758a7e81e3361454340df802e149c00280f1160610f449080df1495042e21e8c7b146903c621e80c1045103be21e8c7b13d903ae4908a9e81bf23d424d84ad03a5034627181d88193186422540a589c610f41f88457105e0f7462f8619021d011e4bb80b51c760dbc0528046818b13542bb8bfb1c65029612c81691416031453a407782ce33d41c08152808f02d471d836f00ee029454d846304aa111c274804703c629d426a8aed00d22d042bb830d02b6105407740478a2e118c12a8dc7008e29d45768a47168202f40ad818d16461a52052c0a51535031626a84470aee234c36a867a814b0dbc71d80b500ee282c2238c5314e901de03b846304aa36e4576407781922a6c068859f018a04c450588d30cfe1a6428b800509d22bb4523807702b60292062ca0b01a2167c223858111a619e436d8cc107ce2ae4002823919c2105c20d891515da07fc00b856f148e1544472826d05220312064c00515da06ac27489150191034622386910db619e44698a0a8193309401b803907ee16dc0528b4702f619ac33240c188b20fdc1ee864a816b2be400280b19b0a2bb2056c5b7014b1c540f583f7184a12e45c08cbb0072133426384df0756199406486d880e312e405f400d805205e4634800d02ba01c2050c005003a28ea04cc4571a4a231a037cc73009b00144ef402d98e62842015c02d061e184c0158b1503f6103406f85b50099017e36e86a7024d01260028aec805b01240a48049169e017c016404980920214024809911aa0014037800518e62c6c50880a102da2c0a050cc73124202d204cc049000a01bc0028021051d00b606f802c810b00146398acc80df31cc4ef405f81a204f40d183a700bd01260248149009201bc024805f01be2d3c016c40d025a04242da802d0b9e17bc042405f81be014c1d48b4d027a2ecc02f80b10481) (ReplayFast.packedGroup 6 0x3438880ad0092026c025814b002602c2025cdc700c1012622e86bb014a33540ba80d100f604c435d80a500c900c608080e300361b0c030871108ba3614018804b012e02dc07480f70272235406f844d081a01242b9868b021216a437880da8097019c025815b00a1012e6c2871100ce03ec0d5814500ea02140258013029a04b20adc71101f703642068205196a116c15d8a3f0d1618ec2e384e10e6900c603084e300f604c407d866f0e2203dc09c80d9081a30f401885bd147d036e06c86b9153a036c6ec41018036018469c850301ed0346068841d02cd01962d6823b056201946fe815c81c71b0c092406181c6291c030801d13b1018607180b308a601846d240e38036038a077c9fd083610740ad40e381c625dc07180ef01ee10e44fe40438202057c02141678c9216c422e85c31be5038e0b380e30166034e2d5845300ce30b4345864901a5038e0b380e30165059e0b385ab0d61038e2d9845308122c9c20e83ff0416385c07180cf1b9238620b3c02501ad034e20e80d282c3014c21f81da82b711742d486490e6a056c336415d883a02720adc5c31709055e21e81d10ae6086c45b804081a31174068404b99b6012a057cbdb015d0516388805e820f041c08e810a822b04540a24153851604b2024ccb9009102760ca809c8243137c090410581ee01de00b80d680b7041403b40018002016a0a6c00114d50436000810c82970004363414980020c420a2c00103a9050e00081b882830004583413f8002236209cc001125504be0008926825b0004571412b800222ba093c00113cd049600089e4822f00044a14113800226d2085c001135503f6000892e81f3000447340f78002260207ac001157d03a60008afc81bf000455340d780022942065c00115a1031e0008ac68183000456740bb800223ea05cc00113c502de0008b04816b000449240b380022bc2057c00115d102b60008aee8153000454b40a780022912052c0011219028e0008a4e814300044cd409f800228c204dc00114e102660008a22812f000454140958002235a049c00115010216000895080fb00045244075800225e2037c00113b901a60008afa80c7000448c405f800225fa028c00112b9013e000896a809b0004557404b80022592023c001151101060008abc805f000451b402d800226fa008c00111e5003600089d6800f00044e44005800222c2001ca15000301d4000846300960554037826f005600140038003001a262c4fd8a1107f631d414384470b4200440348c13142e1a4437186fd01310046037800108c6012c0aa800d04de00ac0028a11000e31d4143824f0aee16844fd8173044a029c357400d8006011c028800d00020814025800518e60584027400d80020814231804b02aa01bc1378005008200342cf85a118e610344908b0308ba1a2c51f8d1d0c9217b4017400d805a00342248001000a31cc66f81450b361a4453e80110db500b6006806900021124025800518e605145258517023e1a442468217017622ea006c053000201bc0028041087e00342cf85a118e624841018b02801b1c44037806907160004231804b02aa09bc002804118e624841268a4b022e00b453e80970272003413387fb0cb6213a016c06903be01ba001c00108c6012c0aa8005005a0004639805f008e00140268a4b0006000406c840d00de001449080410e22051428b803114fa057c3fe84d5020e01f43f2818f0d7e2c0a018c14719aa01ec27188e502ea33dc5724003800201bc00280d9081a248402080070212133c25380030b3e16846ec8b030d72117434580630de1000e00080050062051420684490b361a4453e86db0262000c0de40318062000203ac021009501be000808500be000400285030196292a02fc0250095014603780008097001c0008005051d003621f800c8073307411c80f4805f018c06940118262000e33c8002801b04e45074007801a118c0008011005600bc00380051242028c34581090e6a0de4573400d800231d4003c0010e5e00140038b01000a00340038b02801b001400380010072374402f800d088e118c015809f0096035c33b89de8097000401c8dd1001a00a45a1803f048100360028007007200040258dd100be111c231802b03e6027c23586dd0ce6007c3f0805114ca02840068aac80bf1684566404b800e012c4ef843d0d1e2aea025c007007206ac0008dd100520154202805f015226342dd8b130096033c0fd80b280bf118c000802b03e6271c02f87e48073001c0a28039008f001c04f846300022cf40154039800e001458180050022145c0038acd142204bc3f24011800e000400880051b2a2aec074810a8023001c00289df003e391c55d400798e600060038047002200140038aed000200e40028b03000a01040754039800a001c5dd4001802200140038aed012636040088001000a001c2d0809b1575001e008800712ee00e421e82cb000e01d44c2801112ee00e444f804101e101d6052800712920044000807512d100e60038039000e25140088001014a05b44a44075844602ba003c095000e10f41658095000e10f4008800104de01d40088001012a029400383f3162609bc1338c070aae156c5fc8b4301f20d5c1204007802200040528095016a02b40d5826f07e60b2c29d8417083a001c1378267049a1ffc29786d70172))) (q (ReplayFast.packedGroup 6 0x28a003c007025a03dc001801300520154007803702aa051c09b80b3080612546c08d93185626340fd81a9019e020c0f2400f824a007407b800302aa012c059400781ee000c009800f000d004601a8062801f055424e80b2800f008c18e8003000e003c0148dd1008600fc059400f80063744026838b008200bc08c800f00220c740c1803b02b200b43e08027000602342e6846f004a02ca01dc003063a060c4168036805701540e5400781ee00ec07b80070047000c00984a50055001e07b831d030601140038022808b000c6e881ab0086362c059404382aa000a01bc00317f200aa011c0230141001e07b80031ba2001c02181ab063a00dc0ac823f0f7100de0018029170e00da021c11b023e02e201dc0030e5e00aa003c22b045e001a000c001141500e600089ec806300044c540138026000c015c1550165004e46d8c0b00260492006c11502320282001c003000334e40158125000200c400680b70282011433d86a711d6067c0c880ca806300ec0008031028200e406f802b024a003405b8c13025a113c02d8c91012d00e601d802b024a00345a780b6806300ac4e180f5001a2b04520871112d2005c51c401b89c218640e7400d9a72010c00680df009203a40278031012e00e407b801b0166039c03b4031800200c40a04039809e012407480010282010c2718c8b0cf61a9c02880f50072032c6c080b3004a035c7078ddb025204b201cc28b007101460d5819f17de054c0a1404f809e103407b404f8802006c0594049801a037c0008141089e094c03586810dfa15dc1fb8c070a82163c31e804909c6043a024c0010282113c6298096806313540af804e801b00c401d802b001a01240858bf1004a0282024c03b006200040158127089e094c2bb8cb9180900c601880490076032a024c04900760ebc23c80d680930094006403184de00c401d800d003603da01dcb2b0076006c006403b805622744a2400d807624e401d8043087a360462b800c808700ac092403b8056276459580b2806f0084059402b805600ec69c80428057005401b804901b2385c0154049809211dc015404f84a601b42074049803a035a015c021113a0074015804f014e031c02480a8809f0074025c3c101ad01260248103023a026c62480ac80930fe4057404580022f2c0a0404382da032a01dcd390002050201bcdad01ed00660a0825501d1003600680d68013048c0888098800b117c3fc4001801212040008009000a15e406b4013803e03d2002c005003a0492006c02301e900160048001001a001407b400d805623540fb40058032360407a4001801a037c0098009017e00040028013012e1d3c065400180023614074400181be004c000811d17b6004c01b8005002a013a000c8d5016e004c0048085000100de009800918e600dc00e83c100f900de06f8013006e04745ed803b0026001400f804c807700dc009811d17b60014004836b0176021a01bc07b0011004e00484810012010c004804b0026361403180f3153d004e025804500ce012401d84e9001201bc08581070e2e12e40af80370162004a025c04b008b001401d84e90012015c029805f087a09ec5a1808f025a09040998045053e0a8416882db07620172022c43d03a215f402b808f008a018c028405f80a601c4037405380ae019c002804900120f44092843d04f62d0c0b281d1011e15f4120807500a303740408d10809300246398049029203ac03740498092012e01d8125089a01440258c5301290146629813e80972a7c0044049824a002421e813911aa019201dc00d001200ec021c0f911ba2a7c089403b808600240248053009600ec05c812f016a03c4034403b801231f401d404b8092014c021800907a2012c01dc00900ce135c0308b8b00a2053c16f82dd0076058a029c0430012014c05c80b5087a363c02f4053801212740308dc502560142025c0b9025e02d454f4043800a11740048c7308061cbc03480b9025e02d40608053087a302c0738157092a128c051809312fa022c0214005800a002402580de800b027400280090096029404b8091017f007407480d7097202c663d841b18350296004804b016e1cbc052409d800a0024025809d014b005407b409d8012012c1b5813903d10006271805708ba002421d849d011e04d45d880811a220002042c4e302762e2a03dc72f016d00160048005009710d41fe8b26800b002402584e9000a049421e807b18ae23ba03dc00909d222242dd81048027045c0508151017a1ec43da82d301c90016002801300eb181405f401380120dac54f4005800a015c004836b00260744047857d01ba0204044401380120dac20e8005002602fa032c40300ae07441e4808f1905012e004836b0092012c02f80b700c31c44092405f80a2017c00b80a280a31174004843b09ae12746308bb100a2014c0b08d9f011e15f42f682810bad014626b8b8b08761274630814f0c660312025c4030e5e02e4073847c809300241b58049017204bc54f404989c6015c22e800908760322018c89d0055004e25d816680131b0c0598021001200360338dad01dd002600680130166018401580cb140e00240748b0b0cfa1b4c2d48adc80270184006845d01aa0dbc092813d11322d341538cfb034610745d9816b1bfa0a3404e400d801a034c01880b2801b1b0c01880610152) (q (ReplayFast.packedGroup 4 0x5e5958007002e009a007c00100261ec400787c0805b00f4072401b88a2006a014c183022900260068008804f003406b401f801a027a00ac00701bd003e0148026801b003c65481250002003400a8006801f006c059400d801a044c007801f008d003e00d8e5d0165003600d8ca901650016007800480070034001402b8056000a014c37f0005009e0078304804b26cc00140238156000a010c17d0005006e001800f01d9006600780ca8027117c001400f8002003a008c7c700261ec2007c003184e0044007801880231be42dc80030036003e2d680030022003c001401180220dbc061401b984e0062008c0030022095410480fc80330064001401383121f02002c005000734e4001400f84ba1cdc20e89fc801b13a400080ff020e1c6c0064001801e006c009802300021b2c01080308047006c0078001004a00e200dc9390027000c007c36f004605bc38a845f001e130469d400f803601cc009800e803704840b7871508be015420084cf004e0224270801b1841009e0708401024205bc38a845f083606dc6ac8647019a01e45e081d703c215b2011c16f0e2a117c69d816f0a1e193438a80cd0066333a009c16f0e2a117c6d78d3b00462a541c280130a1d008e0b7871508aa117c2e24013898611c2007c0ed01650026086801d0012) (ReplayFast.packedGroup 3 0x1a72002c0068001001200bc003800f002e02e40018004801f00bc00780068013000400a80010012007400f40098012003e05e80268013002c006802900020164002c00502a200243e080210002003400787b1074200b2004c013002e002c0118d39000e00641c5800d03060e24010800500120544008802d00360c043db87bd05061f2a011c0011a72037a00dc023060e00b2005c025003624e424e843b00fe1004005800111ba031200dc01b005610dc059402b8b5e02ca012c01b002e1144059849d087600340c1802b18c229ec31c814f000b00940024017802e2cac017c00101bd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21098 : (runProg 6 (evenMask 217) (s21098,get4 s21098 0) p21098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h38 h47 h52 h54 h72 h85 h108 h111 h116 h118 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s21098 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4822 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,Z7108,Z1029,Z1029⟩,(R u116 (R u108 Z1858 108) 116),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z450 65),(R Z5677 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1225 u8 8),Z7371,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u121 Z2100 121),Z3388⟩,⟨⟨Z672,Z6494,Z672,Z672⟩,⟨(R u91 Z1423 91),(R (R Z7784 u54 54) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2378 u112 112),Z3762⟩,⟨⟨Z771,(R (R Z6860 u54 54) u118 118),Z771,Z771⟩,(R u91 Z1592 91),Z2806,Z4136⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R (R Z4861 u8 8) u72 72) u112 112),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1095,Z7178,Z1095,Z1095⟩,(R u101 Z1894 101),Z3155⟩,⟨⟨(R Z511 u66 66),Z6034,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7455,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2156 108),Z3510⟩,⟨⟨Z688,(R (R Z6592 u54 54) u118 118),Z688,Z688⟩,Z1502,(R u57 Z2499 57),Z3858⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z6917,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,(R u128 Z1645 128),Z2869,(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),Z5086,(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨(R (R Z1143 u85 85) u118 118),Z7242,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R Z1957 u118 118),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z587 u44 44),(R (R Z6158 u54 54) u118 118),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1356,(R (R Z7554 u54 54) u118 118),Z1356,Z1356⟩,(R u108 Z2253 108),Z3599⟩,⟨⟨Z710,Z6721,Z710,Z710⟩,Z1528,Z2594,Z3882⟩,⟨⟨Z924,Z6953,Z924,Z924⟩,(R (R Z1733 u33 33) u38 38),(R u57 Z2923 57),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R Z5180 u124 124),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1194,(R (R Z7317 u54 54) u118 118),Z1194,Z1194⟩,(R u101 Z2000 101),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R u108 Z610 108),Z6294,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1387 91),(R (R Z7702 u54 54) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u111 (R u101 Z2316 101) 111),Z3692⟩,⟨⟨Z727,(R (R Z6790 u54 54) u118 118),Z727,Z727⟩,Z1546,(R u116 Z2685 116),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z7007,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1814,(R u57 Z2950 57),(R (R (R Z4792 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4828 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1033 116),Z7128,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u108 Z1862 108),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z475,Z5954,Z475,Z475⟩,⟨Z1236,Z7403,Z1236,Z1236⟩,Z2122,Z3439⟩,⟨⟨Z676,Z6534,Z676,Z676⟩,⟨(R Z1446 u124 124),(R (R Z7840 u54 54) u118 118),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u111 Z2427 111),Z3776⟩,⟨⟨Z796,Z6892,Z796,Z796⟩,Z1606,Z2824,Z4168⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4876 u8 8) u72 72) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1100 21),Z7188,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u101 Z1898 101),(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u91 Z541 91),Z6062,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1324,(R (R Z7476 u54 54) u118 118),Z1324,Z1324⟩,Z2161,Z3524⟩,⟨⟨Z698,(R (R Z6618 u54 54) u118 118),Z698,Z698⟩,Z1510,Z2537,Z3862⟩,⟨⟨(R Z878 u85 85),Z6923,(R Z878 u85 85),(R Z878 u85 85)⟩,Z1649,(R u128 (R u116 Z2890 116) 128),Z4508⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R Z5095 u112 112),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R Z1147 u118 118),Z7257,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u37 Z1962 37),(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨(R u108 Z595 108),Z6190,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1364 27),(R (R Z7649 u54 54) u118 118),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3619⟩,⟨⟨Z715,(R (R Z6745 u54 54) u118 118),Z715,Z715⟩,Z1532,(R Z2618 u52 52),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R Z933 u66 66),Z6974,(R Z933 u66 66),(R Z933 u66 66)⟩,(R Z1760 u66 66),(R u121 Z2931 121),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R Z5190 u124 124),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z7343,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R Z2034 u8 8) u38 38),Z3339⟩,⟨⟨Z621,Z6328,Z621,Z621⟩,⟨(R u91 Z1393 91),Z7733,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2329,Z3708⟩,⟨⟨Z755,(R (R Z6803 u54 54) u118 118),Z755,Z755⟩,(R u27 Z1560 27),(R (R u116 Z2694 116) u124 124),(R (R (R Z4024 u8 8) u72 72) u112 112)⟩,⟨⟨Z995,(R (R Z7024 u54 54) u118 118),Z995,Z995⟩,Z1819,(R u57 Z2954 57),(R (R Z4803 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4838 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1044 21),(R (R Z7142 u54 54) u118 118),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1880 37),(R u57 Z3112 57)⟩,⟨⟨Z497,Z5994,Z497,Z497⟩,⟨Z1249,Z7435,Z1249,Z1249⟩,(R Z2141 u44 44),Z3447⟩,⟨⟨Z680,(R (R Z6558 u54 54) u118 118),Z680,Z680⟩,Z1483,(R (R u111 Z2432 111) u112 112),Z3823⟩,⟨⟨(R Z803 u8 8),Z6902,(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z1630 u64 64),Z2841,Z4196⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,Z7194,Z1107,Z1107⟩,(R u101 Z1903 101),(R u128 Z3188 128)⟩,⟨⟨(R u91 Z550 91),Z6072,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1345,Z7506,Z1345,Z1345⟩,Z2170,Z3550⟩,⟨⟨Z702,(R (R Z6662 u54 54) u118 118),Z702,Z702⟩,Z1515,(R (R Z2567 u52 52) u54 54),Z3868⟩,⟨⟨Z898,Z6935,Z898,Z898⟩,Z1653,(R u128 Z2894 128),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z5112 u124 124),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1158,(R (R Z7269 u54 54) u118 118),Z1158,Z1158⟩,(R u111 (R u101 Z1986 101) 111),Z3252⟩,⟨⟨Z602,Z6238,Z602,Z602⟩,⟨(R u91 Z1378 91),(R (R Z7664 u54 54) u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2276,Z3644⟩,⟨⟨Z719,Z6771,Z719,Z719⟩,Z1537,(R u116 Z2630 116),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z6983,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1765,(R u121 Z2935 121),(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z347 u72 72),Z5354,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1206,Z7354,Z1206,Z1206⟩,(R (R Z2059 u72 72) u112 112),Z3372⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6370,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u27 Z1399 27),(R (R Z7745 u54 54) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2345,Z3722⟩,⟨⟨(R u111 Z760 111),Z6833,(R u111 Z760 111),(R u111 Z760 111)⟩,(R u27 Z1571 27),(R (R u116 Z2699 116) u124 124),(R (R (R Z4040 u8 8) u72 72) u124 124)⟩,⟨⟨(R Z1014 u52 52),Z7059,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u108 Z1846 108),(R u121 Z2979 121),(R (R Z4809 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R (R (R Z4846 u8 8) u72 72) u124 124),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z7161,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,(R u101 Z1890 101),(R u121 Z3142 121)⟩,⟨⟨(R Z506 u66 66),(R (R Z6017 u54 54) u118 118),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1253 u72 72),Z7447,(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2150,Z3472⟩,⟨⟨Z684,Z6572,Z684,Z684⟩,(R Z1497 u85 85),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3833⟩,⟨⟨(R Z824 u72 72),Z6908,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u128 Z1636 128),Z2856,Z4292⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5070 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,(R (R Z7212 u54 54) u118 118),Z1133,Z1133⟩,(R u101 Z1935 101),(R u128 Z3200 128)⟩,⟨⟨Z560,(R (R Z6092 u54 54) u118 118),Z560,Z560⟩,⟨Z1352,(R (R Z7528 u54 54) u118 118),Z1352,Z1352⟩,(R u111 (R u108 Z2201 108) 111),Z3579⟩,⟨⟨Z706,(R (R Z6702 u54 54) u118 118),Z706,Z706⟩,Z1522,(R u116 Z2581 116),Z3876⟩,⟨⟨Z914,(R (R Z6943 u54 54) u118 118),Z914,Z914⟩,(R u101 (R u65 Z1704 65) 101),(R u116 Z2904 116),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R Z5162 u124 124),Z247,Z247⟩,⟨Z1182,Z7297,Z1182,Z1182⟩,(R u101 Z1996 101),(R u128 Z3299 128)⟩,⟨⟨(R u108 Z606 108),Z6264,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1382 91),(R (R Z7694 u54 54) u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2307 101),Z3670⟩,⟨⟨Z723,Z6782,Z723,Z723⟩,Z1541,(R u116 Z2676 116),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R (R Z6998 u54 54) u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R Z1791 u3 3) u33 33),Z2946,(R (R (R Z4781 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨Z352,(R Z5474 u112 112),Z352,Z352⟩,⟨Z1214,Z7362,Z1214,Z1214⟩,(R (R Z2063 u72 72) u112 112),Z3382⟩,⟨⟨Z668,(R (R Z6392 u54 54) u118 118),Z668,Z668⟩,⟨(R u27 Z1403 27),(R (R Z7766 u54 54) u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2355 u38 38),Z3747⟩,⟨⟨(R u111 Z765 111),Z6848,(R u111 Z765 111),(R u111 Z765 111)⟩,(R u91 Z1585 91),(R u37 (R u21 Z2719 21) 37),Z4126⟩,⟨⟨(R u116 Z1022 116),Z7074,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u108 Z1853 108),(R u57 (R u27 Z3003 27) 57),(R (R Z4813 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1030 116),(R (R Z7115 u54 54) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z1859 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z455,(R Z5796 u112 112),Z455,Z455⟩,⟨(R Z1227 u8 8),(R (R Z7374 u54 54) u118 118),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u121 Z2106 121),Z3390⟩,⟨⟨Z673,Z6512,Z673,Z673⟩,⟨(R u91 Z1425 91),(R (R Z7794 u54 54) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2379 u112 112),Z3763⟩,⟨⟨Z777,(R (R Z6871 u54 54) u118 118),Z777,Z777⟩,(R u91 Z1596 91),Z2811,Z4140⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R (R Z4864 u8 8) u72 72),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u21 Z1096 21),Z7180,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u101 Z1895 101),Z3158⟩,⟨⟨(R u27 Z518 27),Z6044,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7458 u54 54) u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2157 108),Z3512⟩,⟨⟨Z689,Z6594,Z689,Z689⟩,Z1504,(R u121 Z2516 121),Z3859⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z6920,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,Z1646,(R (R (R Z2880 u52 52) u54 54) u64 64),Z4368⟩⟩,⟨⟨⟨Z175,Z5089,Z175,Z175⟩,⟨(R (R Z1144 u85 85) u118 118),(R (R Z7245 u54 54) u118 118),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z1958,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z588 u44 44),(R (R Z6159 u54 54) u118 118),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1357,(R (R Z7564 u54 54) u118 118),Z1357,Z1357⟩,(R u108 Z2258 108),Z3603⟩,⟨⟨Z711,Z6723,Z711,Z711⟩,Z1529,Z2606,Z3883⟩,⟨⟨Z927,(R (R Z6956 u54 54) u118 118),Z927,Z927⟩,Z1752,(R u57 Z2924 57),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z5181,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R Z1195 u85 85),Z7333,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2011,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R u108 Z611 108),Z6308,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1388 91),(R (R Z7709 u54 54) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u111 (R u101 Z2317 101) 111),Z3694⟩,⟨⟨Z732,Z6791,Z732,Z732⟩,(R u27 Z1554 27),(R u116 Z2686 116),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),Z7010,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1815,(R u57 Z2951 57),(R (R Z4795 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4831 u8 8) u72 72) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1034 116),(R (R Z7134 u54 54) u118 118),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u116 Z1863 116),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z482 u9 9),Z5962,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1238,(R (R Z7408 u54 54) u118 118),Z1238,Z1238⟩,Z2134,Z3441⟩,⟨⟨Z677,Z6538,Z677,Z677⟩,Z1447,(R (R u111 Z2429 111) u112 112),Z3780⟩,⟨⟨(R Z798 u8 8),(R (R Z6898 u54 54) u118 118),(R Z798 u8 8),(R Z798 u8 8)⟩,Z1620,Z2829,Z4172⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4879 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1101 21),Z7191,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u101 Z1899 101),(R Z3181 u64 64)⟩,⟨⟨(R u91 Z544 91),Z6064,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1329,(R (R Z7486 u54 54) u118 118),Z1329,Z1329⟩,Z2162,Z3525⟩,⟨⟨Z699,(R (R Z6620 u54 54) u118 118),Z699,Z699⟩,Z1511,Z2541,Z3863⟩,⟨⟨Z883,Z6924,Z883,Z883⟩,(R u128 Z1650 128),(R u116 Z2891 116),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R Z5099 u124 124),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1148,(R (R Z7262 u54 54) u118 118),Z1148,Z1148⟩,(R u37 Z1970 37),(R u128 Z3246 128)⟩,⟨⟨Z596,Z6210,Z596,Z596⟩,⟨(R u27 Z1365 27),Z7650,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R u108 Z2273 108) u124 124),Z3620⟩,⟨⟨Z716,Z6750,Z716,Z716⟩,Z1534,(R u116 Z2621 116),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R Z934 u66 66),Z6976,(R Z934 u66 66),(R Z934 u66 66)⟩,(R Z1761 u66 66),(R u121 Z2932 121),(R (R (R Z4765 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R Z5191 u124 124),(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1199,Z7344,Z1199,Z1199⟩,(R (R Z2035 u8 8) u38 38),Z3341⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z6338 u54 54) u118 118),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u27 Z1395 27),Z7735,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2333,Z3716⟩,⟨⟨(R u111 Z757 111),Z6821,(R u111 Z757 111),(R u111 Z757 111)⟩,(R u27 Z1565 27),(R (R u116 Z2695 116) u124 124),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z7034 u54 54) u118 118),Z1001,Z1001⟩,Z1822,(R u57 Z2955 57),(R (R Z4804 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4840 u8 8) u72 72),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u21 Z1051 21),Z7143,(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R u37 Z1885 37),(R u57 Z3118 57)⟩,⟨⟨Z498,Z5996,Z498,Z498⟩,⟨(R Z1250 u72 72),Z7438,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u108 Z2144 108),Z3449⟩,⟨⟨Z681,(R (R Z6559 u54 54) u118 118),Z681,Z681⟩,(R Z1494 u85 85),(R (R u111 Z2433 111) u112 112),Z3824⟩,⟨⟨Z806,Z6903,Z806,Z806⟩,(R Z1631 u64 64),Z2850,Z4214⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4894 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,Z7196,Z1109,Z1109⟩,(R u101 Z1904 101),Z3194⟩,⟨⟨(R u91 Z554 91),Z6078,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1347,(R (R Z7509 u54 54) u118 118),Z1347,Z1347⟩,(R (R Z2193 u44 44) u47 47),Z3564⟩,⟨⟨Z703,(R (R Z6663 u54 54) u118 118),Z703,Z703⟩,Z1518,(R u116 Z2570 116),Z3873⟩,⟨⟨Z901,Z6937,Z901,Z901⟩,(R u101 (R u65 Z1692 65) 101),Z2895,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5135 u124 124),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1164 21),(R (R Z7280 u54 54) u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u101 Z1987 101),(R u111 Z3257 111)⟩,⟨⟨Z603,Z6254,Z603,Z603⟩,⟨(R u91 Z1379 91),(R (R Z7675 u54 54) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u37 Z2284 37),Z3645⟩,⟨⟨Z720,Z6773,Z720,Z720⟩,Z1538,Z2639,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),Z6986,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1773,(R u121 Z2939 121),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z5383 u112 112),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1208,Z7356,Z1208,Z1208⟩,(R Z2060 u72 72),Z3373⟩,⟨⟨Z647,Z6372,Z647,Z647⟩,⟨(R u27 Z1400 27),Z7746,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2348,Z3724⟩,⟨⟨Z761,(R (R Z6836 u54 54) u118 118),Z761,Z761⟩,(R u27 Z1572 27),Z2700,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z7065 u54 54) u118 118),Z1018,Z1018⟩,(R u116 Z1847 116),(R u121 Z2980 121),(R (R (R Z4810 u8 8) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R (R Z4847 u8 8) u72 72),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7170 u54 54) u118 118),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z1891 101),(R u121 Z3143 121)⟩,⟨⟨(R Z507 u66 66),(R (R Z6018 u54 54) u118 118),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7450 u54 54) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2152,Z3473⟩,⟨⟨Z685,Z6578,Z685,Z685⟩,(R Z1498 u85 85),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3835⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z6909,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,Z1640,Z2857,Z4320⟩⟩,⟨⟨⟨Z139,Z5079,Z139,Z139⟩,⟨Z1135,Z7229,Z1135,Z1135⟩,(R u101 Z1936 101),(R Z3209 u118 118)⟩,⟨⟨Z565,Z6094,Z565,Z565⟩,⟨Z1353,(R (R Z7536 u54 54) u118 118),Z1353,Z1353⟩,(R u111 (R u108 Z2203 108) 111),Z3589⟩,⟨⟨Z707,(R (R Z6704 u54 54) u118 118),Z707,Z707⟩,Z1524,(R u116 Z2583 116),Z3879⟩,⟨⟨Z918,Z6949,Z918,Z918⟩,Z1712,(R u57 Z2915 57),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5169 u124 124),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1183,Z7298,Z1183,Z1183⟩,(R u101 Z1997 101),(R u128 Z3305 128)⟩,⟨⟨(R u108 Z607 108),Z6270,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1383 91),Z7695,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2310 101),Z3689⟩,⟨⟨Z724,Z6784,Z724,Z724⟩,Z1542,(R u116 Z2677 116),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z6999,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1801,(R u57 Z2947 57),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5479,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1216,Z7364,Z1216,Z1216⟩,(R u57 Z2067 57),Z3384⟩,⟨⟨Z669,Z6464,Z669,Z669⟩,⟨(R u27 Z1404 27),Z7770,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2374,Z3749⟩,⟨⟨(R u111 Z766 111),(R (R Z6853 u54 54) u118 118),(R u111 Z766 111),(R u111 Z766 111)⟩,(R u91 Z1586 91),(R u37 (R u21 Z2720 21) 37),Z4128⟩,⟨⟨(R u116 Z1025 116),(R (R Z7079 u54 54) u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u116 Z1854 116),(R u57 (R u27 Z3012 27) 57),(R (R Z4815 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4826 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1031 116),Z7118,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u116 Z1860 116),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z459,Z5805,Z459,Z459⟩,⟨Z1229,(R (R Z7385 u54 54) u118 118),Z1229,Z1229⟩,Z2112,Z3413⟩,⟨⟨Z674,(R (R Z6522 u54 54) u118 118),Z674,Z674⟩,⟨(R u91 Z1426 91),(R (R Z7805 u54 54) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2380,Z3764⟩,⟨⟨Z787,(R (R Z6881 u54 54) u118 118),Z787,Z787⟩,(R u91 Z1597 91),Z2813,Z4154⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R (R Z4869 u8 8) u72 72) u112 112),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u21 Z1097 21),Z7182,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u101 Z1896 101),Z3168⟩,⟨⟨(R u27 Z522 27),Z6046,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7459,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2158 108),Z3517⟩,⟨⟨Z690,Z6606,Z690,Z690⟩,Z1505,(R u121 Z2523 121),Z3860⟩,⟨⟨(R u65 Z859 65),Z6921,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u128 Z1647 128),(R (R Z2884 u52 52) u64 64),Z4448⟩⟩,⟨⟨⟨Z176,Z5091,Z176,Z176⟩,⟨(R (R Z1145 u85 85) u118 118),Z7249,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u37 Z1959 37),(R u128 Z3239 128)⟩,⟨⟨(R Z591 u44 44),(R (R Z6160 u54 54) u118 118),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1358,(R (R Z7640 u54 54) u118 118),Z1358,Z1358⟩,(R u108 Z2264 108),Z3613⟩,⟨⟨Z712,(R (R Z6728 u54 54) u118 118),Z712,Z712⟩,Z1530,Z2613,Z3885⟩,⟨⟨(R Z930 u66 66),Z6972,(R Z930 u66 66),(R Z930 u66 66)⟩,Z1755,(R u57 Z2929 57),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5184 u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1196 u85 85),Z7334,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2028,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z612,Z6318,Z612,Z612⟩,⟨(R u91 Z1389 91),(R (R Z7720 u54 54) u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z2320 101),Z3696⟩,⟨⟨Z752,Z6798,Z752,Z752⟩,(R u27 Z1558 27),(R u116 Z2689 116),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z7013 u54 54) u118 118),Z985,Z985⟩,Z1817,(R u57 Z2952 57),(R (R Z4799 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4834 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1035 116),Z7135,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u116 (R u108 Z1864 108) 116),Z3105⟩,⟨⟨Z488,Z5986,Z488,Z488⟩,⟨Z1242,(R (R Z7431 u54 54) u118 118),Z1242,Z1242⟩,Z2135,Z3443⟩,⟨⟨Z678,Z6540,Z678,Z678⟩,(R u21 Z1455 21),(R (R u111 Z2430 111) u112 112),Z3784⟩,⟨⟨(R Z799 u8 8),Z6899,(R Z799 u8 8),(R Z799 u8 8)⟩,(R Z1628 u64 64),Z2830,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1103 21),Z7192,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u101 Z1901 101),(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R u91 Z546 91),Z6066,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1330,Z7503,Z1330,Z1330⟩,Z2163,Z3545⟩,⟨⟨Z700,Z6622,Z700,Z700⟩,Z1512,(R (R Z2563 u52 52) u54 54),Z3864⟩,⟨⟨Z894,Z6926,Z894,Z894⟩,(R u128 Z1651 128),(R u116 Z2892 116),Z4688⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z5100,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u21 Z1151 21),Z7263,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u37 Z1971 37),(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨(R u108 Z598 108),(R (R Z6222 u54 54) u118 118),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1371 27),(R (R Z7657 u54 54) u118 118),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R (R (R u108 Z2274 108) u112 112) u124 124),Z3633⟩,⟨⟨Z717,(R (R Z6761 u54 54) u118 118),Z717,Z717⟩,Z1535,(R u116 Z2626 116),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R Z935 u66 66),(R (R Z6979 u54 54) u118 118),(R Z935 u66 66),(R Z935 u66 66)⟩,(R Z1762 u66 66),(R u121 Z2933 121),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5199,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1200 u85 85),Z7347,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R (R Z2037 u8 8) u38 38),Z3351⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z6340 u54 54) u118 118),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u27 Z1397 27),(R (R Z7738 u54 54) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2341,Z3718⟩,⟨⟨Z758,Z6823,Z758,Z758⟩,(R u27 Z1566 27),(R (R u116 Z2697 116) u124 124),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R Z1011 u52 52),(R (R Z7050 u54 54) u118 118),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1825,(R u121 Z2977 121),(R (R (R Z4806 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R (R (R Z4842 u8 8) u72 72) u112 112),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u21 Z1057 21),(R (R Z7149 u54 54) u118 118),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u121 Z3132 121)⟩,⟨⟨Z501,Z6000,Z501,Z501⟩,⟨(R Z1251 u72 72),(R (R Z7441 u54 54) u118 118),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u108 Z2145 108),Z3469⟩,⟨⟨Z682,(R (R Z6560 u54 54) u118 118),Z682,Z682⟩,(R Z1495 u85 85),(R u111 Z2434 111),Z3829⟩,⟨⟨Z809,Z6906,Z809,Z809⟩,(R Z1632 u64 64),Z2853,Z4256⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4901 u8 8) u72 72) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,(R (R Z7199 u54 54) u118 118),Z1112,Z1112⟩,(R u101 Z1932 101),(R u128 Z3196 128)⟩,⟨⟨(R u91 Z557 91),Z6080,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1350,(R (R Z7519 u54 54) u118 118),Z1350,Z1350⟩,(R u111 (R u108 Z2197 108) 111),Z3570⟩,⟨⟨Z704,(R (R Z6664 u54 54) u118 118),Z704,Z704⟩,Z1519,(R u116 Z2571 116),Z3874⟩,⟨⟨Z910,Z6938,Z910,Z910⟩,(R u101 (R u65 Z1698 65) 101),(R u128 (R u116 Z2902 116) 128),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5138,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1180,(R (R Z7290 u54 54) u118 118),Z1180,Z1180⟩,(R u101 Z1988 101),(R u128 Z3292 128)⟩,⟨⟨(R u108 Z604 108),Z6258,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1380 91),(R (R Z7685 u54 54) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2285 37),Z3663⟩,⟨⟨Z721,(R (R Z6776 u54 54) u118 118),Z721,Z721⟩,Z1539,Z2646,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R (R Z6989 u54 54) u118 118),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R Z1787 u3 3) u33 33),(R u121 Z2941 121),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z349 u72 72),Z5388,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1210,(R (R Z7359 u54 54) u118 118),Z1210,Z1210⟩,(R (R Z2061 u72 72) u112 112),Z3378⟩,⟨⟨Z665,Z6378,Z665,Z665⟩,⟨(R u27 Z1401 27),(R (R Z7756 u54 54) u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2351 u38 38),Z3742⟩,⟨⟨(R u111 Z763 111),Z6842,(R u111 Z763 111),(R u111 Z763 111)⟩,(R u91 Z1580 91),(R u37 Z2714 37),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u116 Z1019 116),Z7072,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1848,(R u121 Z2981 121),(R (R Z4811 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R Z4855 u8 8) u72 72),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z7173,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,(R u101 Z1892 101),(R u121 Z3144 121)⟩,⟨⟨(R Z509 u66 66),(R (R Z6019 u54 54) u118 118),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7451,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2154 108),Z3475⟩,⟨⟨Z686,Z6580,Z686,Z686⟩,Z1500,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3840⟩,⟨⟨(R Z826 u112 112),Z6911,(R Z826 u112 112),(R Z826 u112 112)⟩,(R u128 Z1641 128),Z2858,Z4324⟩⟩,⟨⟨⟨Z141,(R Z5081 u112 112),Z141,Z141⟩,⟨Z1138,(R (R Z7235 u54 54) u118 118),Z1138,Z1138⟩,(R u101 Z1938 101),Z3211⟩,⟨⟨Z576,Z6114,Z576,Z576⟩,⟨Z1354,Z7540,Z1354,Z1354⟩,(R u108 Z2205 108),Z3596⟩,⟨⟨Z708,Z6713,Z708,Z708⟩,Z1526,Z2587,Z3880⟩,⟨⟨Z920,Z6950,Z920,Z920⟩,Z1726,(R u57 Z2916 57),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨Z293,(R Z5172 u112 112),Z293,Z293⟩,⟨Z1184,Z7301,Z1184,Z1184⟩,(R u111 (R u101 Z1998 101) 111),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨Z608,(R (R Z6282 u54 54) u118 118),Z608,Z608⟩,⟨(R u91 Z1384 91),Z7697,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2311 101),Z3690⟩,⟨⟨Z725,Z6785,Z725,Z725⟩,Z1544,(R u116 Z2680 116),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z7001,(R u91 Z977 91),(R u91 Z977 91)⟩,Z1812,(R u57 Z2948 57),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5492 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1219,(R (R Z7367 u54 54) u118 118),Z1219,Z1219⟩,(R u121 Z2093 121),Z3385⟩,⟨⟨Z670,(R (R Z6482 u54 54) u118 118),Z670,Z670⟩,⟨(R u91 Z1421 91),(R (R Z7773 u54 54) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2376 u112 112),Z3756⟩,⟨⟨(R u111 Z768 111),Z6854,(R u111 Z768 111),(R u111 Z768 111)⟩,(R u91 Z1590 91),(R u101 Z2738 101),Z4132⟩,⟨⟨Z1027,Z7080,Z1027,Z1027⟩,(R u108 Z1855 108),(R u57 (R u27 Z3014 27) 57),(R (R Z4816 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4827 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R (R Z7125 u54 54) u118 118),Z1032,Z1032⟩,(R u116 (R u108 Z1861 108) 116),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z471,(R Z5841 u112 112),Z471,Z471⟩,⟨Z1232,(R (R Z7395 u54 54) u118 118),Z1232,Z1232⟩,Z2117,Z3432⟩,⟨⟨Z675,(R (R Z6524 u54 54) u118 118),Z675,Z675⟩,⟨(R u91 Z1428 91),(R (R Z7815 u54 54) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2381 u112 112),Z3775⟩,⟨⟨Z793,Z6891,Z793,Z793⟩,(R u91 Z1598 91),Z2815,Z4156⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R (R Z4874 u8 8) u72 72),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u21 Z1098 21),(R (R Z7185 u54 54) u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u101 Z1897 101),(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u27 Z531 27),Z6060,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,(R (R Z7465 u54 54) u118 118),Z1307,Z1307⟩,(R u108 Z2159 108),Z3519⟩,⟨⟨Z691,Z6608,Z691,Z691⟩,Z1507,(R u121 Z2529 121),Z3861⟩,⟨⟨(R u65 Z866 65),Z6922,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u128 Z1648 128),(R (R (R Z2885 u52 52) u54 54) u64 64),(R Z4460 u124 124)⟩⟩,⟨⟨⟨Z187,Z5093,Z187,Z187⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R Z7254 u54 54) u118 118),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u37 Z1961 37),(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨Z592,Z6162,Z592,Z592⟩,⟨(R u27 Z1363 27),Z7644,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R (R (R u108 Z2270 108) u112 112) u124 124),Z3616⟩,⟨⟨Z714,Z6733,Z714,Z714⟩,Z1531,(R Z2616 u52 52),Z3886⟩,⟨⟨(R Z932 u66 66),Z6973,(R Z932 u66 66),(R Z932 u66 66)⟩,Z1759,(R u121 Z2930 121),(R (R (R Z4761 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨Z300,(R Z5187 u124 124),Z300,Z300⟩,⟨(R Z1197 u85 85),(R (R Z7340 u54 54) u118 118),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2033 u8 8) u38 38),Z3326⟩,⟨⟨Z618,Z6320,Z618,Z618⟩,⟨(R u91 Z1390 91),(R (R Z7730 u54 54) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u101 Z2322 101),Z3707⟩,⟨⟨(R u111 Z754 111),Z6800,(R u111 Z754 111),(R u111 Z754 111)⟩,(R u27 Z1559 27),(R u116 Z2692 116),(R (R (R Z4022 u8 8) u72 72) u112 112)⟩,⟨⟨Z989,Z7014,Z989,Z989⟩,Z1818,(R u57 Z2953 57),(R (R Z4801 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4836 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,Z7137,Z1036,Z1036⟩,(R u37 Z1879 37),(R u57 Z3106 57)⟩,⟨⟨Z489,Z5990,Z489,Z489⟩,⟨(R Z1248 u72 72),Z7434,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R Z2140 u44 44),Z3446⟩,⟨⟨Z679,(R (R Z6557 u54 54) u118 118),Z679,Z679⟩,Z1470,(R (R u111 Z2431 111) u112 112),Z3787⟩,⟨⟨(R Z801 u8 8),Z6901,(R Z801 u8 8),(R Z801 u8 8)⟩,(R Z1629 u64 64),Z2832,(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4886 u8 8) u72 72) u112 112) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1106,Z7193,Z1106,Z1106⟩,(R u101 Z1902 101),(R u128 Z3187 128)⟩,⟨⟨(R u91 Z548 91),Z6070,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1331,Z7504,Z1331,Z1331⟩,Z2168,Z3546⟩,⟨⟨Z701,Z6624,Z701,Z701⟩,Z1513,(R (R Z2564 u52 52) u54 54),Z3866⟩,⟨⟨Z896,(R (R Z6929 u54 54) u118 118),Z896,Z896⟩,(R u128 Z1652 128),(R u128 Z2893 128),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5111,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u21 Z1152 21),Z7266,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u37 Z1974 37),(R u111 Z3251 111)⟩,⟨⟨(R u108 Z600 108),(R (R Z6224 u54 54) u118 118),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1377 27),Z7661,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R (R u108 Z2275 108) u112 112) u124 124),Z3642⟩,⟨⟨Z718,Z6768,Z718,Z718⟩,Z1536,(R u116 Z2627 116),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z6982,(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z1763 u66 66),(R u121 Z2934 121),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨Z343,(R Z5282 u124 124),Z343,Z343⟩,⟨Z1201,(R (R Z7350 u54 54) u118 118),Z1201,Z1201⟩,(R Z2058 u112 112),Z3353⟩,⟨⟨(R Z642 u5 5),Z6362,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1398 27),Z7742,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2342,Z3719⟩,⟨⟨(R u111 Z759 111),(R (R Z6826 u54 54) u118 118),(R u111 Z759 111),(R u111 Z759 111)⟩,(R u27 Z1570 27),(R (R u116 Z2698 116) u124 124),(R (R Z4036 u8 8) u72 72)⟩,⟨⟨(R Z1013 u52 52),Z7058,(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1831,(R u121 Z2978 121),(R (R Z4807 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R (R Z4845 u8 8) u72 72),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z7160 u54 54) u118 118),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,(R u101 Z1889 101),(R u121 Z3138 121)⟩,⟨⟨Z504,Z6006,Z504,Z504⟩,⟨(R Z1252 u72 72),Z7445,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u108 Z2147 108),Z3470⟩,⟨⟨Z683,Z6570,Z683,Z683⟩,Z1496,Z2450,Z3830⟩,⟨⟨Z815,Z6907,Z815,Z815⟩,Z1635,Z2855,Z4264⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4906,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1132,Z7207,Z1132,Z1132⟩,(R u101 Z1933 101),(R u128 Z3197 128)⟩,⟨⟨(R u91 Z558 91),(R (R Z6090 u54 54) u118 118),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1351,Z7522,Z1351,Z1351⟩,(R u108 Z2198 108),Z3572⟩,⟨⟨Z705,(R (R Z6701 u54 54) u118 118),Z705,Z705⟩,Z1520,Z2577,Z3875⟩,⟨⟨Z911,Z6940,Z911,Z911⟩,(R u101 (R u65 Z1703 65) 101),(R u128 (R u116 Z2903 116) 128),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5159,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1181,Z7296,Z1181,Z1181⟩,(R u111 (R u101 Z1995 101) 111),(R u128 Z3294 128)⟩,⟨⟨Z605,Z6262,Z605,Z605⟩,⟨(R u91 Z1381 91),Z7691,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u111 (R u101 Z2304 101) 111),Z3666⟩,⟨⟨Z722,Z6781,Z722,Z722⟩,Z1540,(R u116 Z2674 116),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z6993,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z1788 u3 3) u33 33),(R u121 Z2945 121),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z5401 u112 112),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1212,Z7360,Z1212,Z1212⟩,(R (R Z2062 u72 72) u112 112),Z3380⟩,⟨⟨Z666,(R (R Z6390 u54 54) u118 118),Z666,Z666⟩,⟨(R u27 Z1402 27),Z7757,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2353 u38 38),Z3743⟩,⟨⟨Z764,(R (R Z6845 u54 54) u118 118),Z764,Z764⟩,(R u91 Z1584 91),(R u37 (R u21 Z2716 21) 37),Z4052⟩,⟨⟨Z1021,Z7073,Z1021,Z1021⟩,(R u116 (R u108 Z1852 108) 116),(R u121 Z2982 121),(R (R Z4812 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R (R Z4857 u8 8) u72 72),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z7177,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,(R u101 Z1893 101),(R u121 Z3149 121)⟩,⟨⟨(R Z510 u66 66),(R (R Z6020 u54 54) u118 118),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7453,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2155 108),Z3508⟩,⟨⟨Z687,(R (R Z6590 u54 54) u118 118),Z687,Z687⟩,Z1501,(R u57 Z2490 57),Z3854⟩,⟨⟨(R (R Z827 u72 72) u112 112),(R (R Z6914 u54 54) u118 118),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,(R u128 Z1642 128),Z2859,Z4348⟩⟩,⟨⟨⟨Z161,(R Z5085 u124 124),Z161,Z161⟩,⟨(R Z1142 u85 85),Z7239,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u101 Z1940 101),(R Z3233 u64 64)⟩,⟨⟨Z582,(R (R Z6157 u54 54) u118 118),Z582,Z582⟩,⟨Z1355,(R (R Z7543 u54 54) u118 118),Z1355,Z1355⟩,(R u108 Z2251 108),Z3598⟩,⟨⟨Z709,Z6716,Z709,Z709⟩,Z1527,(R Z2592 u118 118),Z3881⟩,⟨⟨Z922,Z6951,Z922,Z922⟩,(R u2 Z1732 2),(R u57 Z2917 57),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R Z5175 u112 112) u124 124),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1193,(R (R Z7304 u54 54) u118 118),Z1193,Z1193⟩,(R u111 (R u101 Z1999 101) 111),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u108 Z609 108),(R (R Z6284 u54 54) u118 118),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1385 91),Z7699,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u111 (R u101 Z2313 101) 111),Z3691⟩,⟨⟨Z726,Z6787,Z726,Z726⟩,Z1545,(R u116 Z2683 116),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R (R Z7006 u54 54) u118 118),(R u91 Z979 91),(R u91 Z979 91)⟩,Z1813,(R u57 Z2949 57),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z5591 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1224 u8 8),Z7368,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u121 Z2096 121),Z3386⟩,⟨⟨Z671,(R (R Z6484 u54 54) u118 118),Z671,Z671⟩,⟨(R u91 Z1422 91),Z7774,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2377 u112 112),Z3760⟩,⟨⟨(R u111 Z770 111),Z6857,(R u111 Z770 111),(R u111 Z770 111)⟩,(R u91 Z1591 91),(R u101 Z2740 101),Z4134⟩,⟨⟨(R u116 Z1028 116),(R (R Z7092 u54 54) u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u116 Z1856 116),(R u57 (R u27 Z3015 27) 57),(R (R Z4820 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21098 ok21098)
