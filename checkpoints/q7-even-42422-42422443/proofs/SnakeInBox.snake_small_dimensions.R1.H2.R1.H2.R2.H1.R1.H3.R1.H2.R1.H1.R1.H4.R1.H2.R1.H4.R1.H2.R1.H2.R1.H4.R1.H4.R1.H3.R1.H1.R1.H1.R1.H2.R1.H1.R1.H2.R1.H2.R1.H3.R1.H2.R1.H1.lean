import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s39613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 720657313635237908) (lf 57349)) (node (lf 10773132748219717271556) (lf 1116999920441557020) (lf 8707863109667572662340) (lf 10773132748219717271556)) (node (lf 9371810785588751483038) (lf 95668786282536) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843361) (lf 9150666047623862812768) (lf 1843361) (lf 1843361))) (node (node (lf 9740205143286557491204) (lf 3408183) (lf 81373390077966) (lf 9740205143286557491204)) (node (lf 103915728511117) (lf 136352529481848) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 139653010145376) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900350637) (lf 129754385711212) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1237015) (lf 3260781) (lf 96766955749396) (lf 1237015)) (node (lf 1466515) (lf 1035933476740448320) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 9371972895929856196636) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 12617932860) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214846487) (lf 15302418532) (lf 7305703376888051138596) (lf 2214846487)) (node (lf 104466222637234) (lf 1135030260728823904) (lf 104466222637234) (lf 104466222637234)) (node (lf 778331) (lf 1144031964640034902) (lf 778331) (lf 778331)) (node (lf 16980549821) (lf 81372987424776) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1204359) (lf 3293455) (lf 10738565152) (lf 1204359)) (node (lf 8412526040113757855906) (lf 1026927928028200990) (lf 140751448047696) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 16107536496) (lf 141300197744817) (lf 141300197744817)) (node (lf 8634112179769926238370) (lf 806225706286743560) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 3195205) (lf 8191093037137563779086) (lf 1155211)) (node (lf 3288719375) (lf 1144021519413788718) (lf 3288719375) (lf 3288719375)) (node (lf 1794255) (lf 7895918118056491204636) (lf 1794255) (lf 1794255)) (node (lf 1648379043114500142) (lf 12013649934) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 18143619768329) (lf 3375481) (lf 8191291198819703324692) (lf 18143619768329)) (node (lf 9002839869819446395028) (lf 1026930675532202056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2007253) (lf 8855301933377975222302) (lf 2007253) (lf 2007253)) (node (lf 1040503) (lf 1062958375723958342) (lf 1040503) (lf 1040503))) (node (node (lf 999903581619609750) (lf 878297595049787416) (lf 108862657576996) (lf 999903581619609750)) (node (lf 11658630518499585720348) (lf 1117024658312331376) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 123159933780124) (lf 9150395804158429397038) (lf 123159933780124) (lf 123159933780124)) (node (lf 70927023841377) (lf 7305649318299359805448) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630814725) (lf 3326235) (lf 1062946278478807088) (lf 4630814725)) (node (lf 11745419399) (lf 954855489308098600) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 138550545711156) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 999873892053663752) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7600842271574514024582) (lf 3244369) (lf 8707745986390446866446) (lf 7600842271574514024582)) (node (lf 62125695688745) (lf 1116991672963498036) (lf 62125695688745) (lf 62125695688745)) (node (lf 5302181903) (lf 7084333436405832597532) (lf 5302181903) (lf 5302181903)) (node (lf 132507057660081) (lf 936847139521822752) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715094446217) (lf 3408255) (lf 8707601881097975398432) (lf 101715094446217)) (node (lf 1368215) (lf 1026937276360065108) (lf 1368215) (lf 1368215)) (node (lf 14430036119) (lf 7084387486198430908456) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 639588122027474952) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516225564) (lf 1035911486507892760) (lf 107763951239216) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 98966247473176) (lf 139101174472877) (lf 139101174472877)) (node (lf 105784551419033653416149022) (lf 9372026949020989390894) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926620958785) (lf 7305793433487435923464) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2617368583) (lf 3195179) (lf 13959790672) (lf 2617368583)) (node (lf 97318121808009) (lf 102266125246522) (lf 97318121808009) (lf 97318121808009)) (node (lf 954873085387358340) (lf 136352327729216) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108012517094375590) (lf 107764153155652) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 87970862596116) (lf 83418980732527781374738436)) (node (lf 132504104607917) (lf 1080971125435793466) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271053890756686) (lf 8855337961075482624028) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023651) (lf 999889285216452644) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 1597612) (lf 107762877497376) (lf 1286173)) (node (lf 12416622761) (lf 1035945575126450262) (lf 12416622761) (lf 12416622761)) (node (lf 16711852233) (lf 1116991675178090548) (lf 16711852233) (lf 16711852233)) (node (lf 2072701) (lf 6493893499862860808200) (lf 2072701) (lf 2072701))) (node (node (lf 1008911880453079196) (lf 878297595318222876) (lf 108864268189756) (lf 1008911880453079196)) (node (lf 8523358271) (lf 136349911810076) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329633) (lf 9298167925027583557696) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224555201) (lf 9445732839631948070920) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 882786900220870676) (lf 286727)) (node (lf 99517145063587) (lf 783713205909569566) (lf 8191291226307494019142) (lf 99517145063587)) (node (lf 70922862567473) (lf 109962437656616) (lf 70922862567473) (lf 70922862567473)) (node (lf 17248821457) (lf 9372063005305799114848) (lf 17248821457) (lf 17248821457))) (node (node (lf 9740205152083657170948) (lf 3178813) (lf 6493974567954688507918) (lf 9740205152083657170948)) (node (lf 130304812884133) (lf 139651064365182) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 138554572243056) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091565) (lf 140754065391744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838725143) (lf 3211631) (lf 103364025614356) (lf 5838725143)) (node (lf 64325524299797) (lf 1116998270033264704) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 9298275991627431346204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 13153894451) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022421519) (lf 16644137080) (lf 8707655926492527198244) (lf 18144022421519)) (node (lf 137451705688242) (lf 1035953271707844708) (lf 137451705688242) (lf 137451705688242)) (node (lf 1794259) (lf 1144037462198173792) (lf 1794259) (lf 1794259)) (node (lf 8658083935) (lf 6493974564656153624584) (lf 8658083935) (lf 8658083935)))) (node (node (node (lf 1335435) (lf 3227925) (lf 846766899294863396) (lf 1335435)) (node (lf 8412526040113757855876) (lf 1116999920575774750) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728417) (lf 98967723868206) (lf 141300197728417) (lf 141300197728417)) (node (lf 55531981545509) (lf 720650715156185096) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 94567463469188) (lf 3342661) (lf 7231916388498450808846) (lf 94567463469188)) (node (lf 385039) (lf 900818890849321012) (lf 385039) (lf 385039)) (node (lf 1925315) (lf 9150296715071022415900) (lf 1925315) (lf 1925315)) (node (lf 8657969261) (lf 1112479277846396948) (lf 8657969261) (lf 8657969261))) (node (node (lf 10330428900450345598996) (lf 3473785) (lf 122055723565076) (lf 10330428900450345598996)) (node (lf 93696104730989123072213014) (lf 1080973874818842696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 783720904437121064) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 13960110160) (lf 2089207) (lf 2089207))) (node (node (lf 1318945) (lf 878304192119652376) (lf 8707800041680603316260) (lf 1318945)) (node (lf 106115557187765) (lf 1144046256076603504) (lf 106115557187765) (lf 106115557187765)) (node (lf 138553499222172) (lf 9150422825756193669166) (lf 138553499222172) (lf 138553499222172)) (node (lf 70927023808577) (lf 8707601867903835865096) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13221568645) (lf 3326241) (lf 891820487754694724) (lf 13221568645)) (node (lf 1384489) (lf 1008898684836642856) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 126456320278586) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 98415821291534) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 5570207763) (lf 3375445) (lf 114358739402766) (lf 5570207763)) (node (lf 1369155862660497448) (lf 1144013270727770164) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14027448519) (lf 7084360458003596869660) (lf 14027448519) (lf 14027448519)) (node (lf 132506990543024) (lf 1112511164489383968) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12416458905) (lf 11543863363) (lf 7674638256163890004000) (lf 12416458905)) (node (lf 1515577) (lf 1080980471888609364) (lf 1515577) (lf 1515577)) (node (lf 14430150857) (lf 9298023796645367906344) (lf 14430150857) (lf 14430150857)) (node (lf 8523833435) (lf 792710509358350344) (lf 8523833435) (lf 8523833435))) (node (node (lf 106113677910173) (lf 1116976279800709144) (lf 108863462883376) (lf 106113677910173)) (node (lf 139100905971869) (lf 86871887822876) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025162911) (lf 9298059832039456702516) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304359002353) (lf 8707745983091911983112) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 1062971567246245982) (lf 11208302727)) (node (lf 828759099802173604) (lf 109964250415176) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630279) (lf 125357748158536) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 108861047365702) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190675) (lf 3490145) (lf 6936714443421567451156) (lf 99516071190675)) (node (lf 1080961229026328744) (lf 1135014320964337722) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123159329751240) (lf 8855392004271011168284) (lf 123159329751240) (lf 123159329751240)) (node (lf 2056371) (lf 1112518861339328548) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477269) (lf 13087752250) (lf 108862389141536) (lf 33537319477269)) (node (lf 12953526425) (lf 1135024763170685014) (lf 12953526425) (lf 12953526425)) (node (lf 15101141145) (lf 954865387127341114) (lf 15101141145) (lf 15101141145)) (node (lf 114852675792889672658419772) (lf 8190993954647226564616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2617548835) (lf 878307490923020316) (lf 129754989428796) (lf 2617548835)) (node (lf 8523341871) (lf 95668115193886) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450596896) (lf 9372026958916594040896) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9482770506747171700960) (lf 666610819571810318) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 548899) (lf 3227913) (lf 9933258772) (lf 548899)) (node (lf 99517413531813) (lf 878307491057238046) (lf 8707863110767084290118) (lf 99517413531813)) (node (lf 70922862469153) (lf 11678351406) (lf 70922862469153) (lf 70922862469153)) (node (lf 1859683) (lf 9372081032898448162936) (lf 1859683) (lf 1859683))) (node (node (lf 110512261111941) (lf 3309885) (lf 7674566188674247294990) (lf 110512261111941)) (node (lf 1062952877965025444) (lf 963865987097739310) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399365) (lf 5829873772398985314328) (lf 14027399365) (lf 14027399365)) (node (lf 1135039063399415980) (lf 792711607729127438) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10671546515) (lf 3342703) (lf 8191237155624174780436) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 1144019867797536832) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308434414017740820) (lf 810742501530304542) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549861) (lf 1062957276212330564) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375596047) (lf 17046790270) (lf 7305793448880598712356) (lf 6375596047)) (node (lf 68723839311931) (lf 1144039662764933220) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386011) (lf 1117024660526923888) (lf 16980386011) (lf 16980386011)) (node (lf 1153061709118619870) (lf 7674566185375712411656) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1597603) (lf 3408153) (lf 999889286625738788) (lf 1597603)) (node (lf 3154436131) (lf 107213927809064) (lf 3154436131) (lf 3154436131)) (node (lf 141300197630113) (lf 123156980039726) (lf 141300197630113) (lf 141300197630113)) (node (lf 64328208785445) (lf 882803942382665736) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1216014783430647814) (lf 3162443) (lf 96766553096206) (lf 1216014783430647814)) (node (lf 855780697969049742) (lf 963869285632622644) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1053962173398139018) (lf 7084306414808068325404) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8657969201) (lf 891811142442729492) (lf 8657969201) (lf 8657969201))) (node (node (lf 84122774184073) (lf 3219847) (lf 140747421515796) (lf 84122774184073)) (node (lf 1515671) (lf 1135017070347386952) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248672326) (lf 1116987276863143976) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1693423836756623476) (lf 14899634270) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 53328528793625) (lf 900827138058944536) (lf 129753378816036) (lf 53328528793625)) (node (lf 139100906021045) (lf 1144050657881211000) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034719) (lf 8855301942174068244526) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926889590897) (lf 7674638242969750470664) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 1062957273595084868) (lf 11074183301)) (node (lf 31339370061833) (lf 1080971124227833896) (lf 31339370061833) (lf 31339370061833)) (node (lf 55531042054213) (lf 139650460008506) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 98417029251104) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1220629) (lf 3359063) (lf 140747018862606) (lf 1220629)) (node (lf 97318524526761) (lf 900822189384204346) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893165199) (lf 7379535384781250838556) (lf 13893165199) (lf 13893165199)) (node (lf 958547) (lf 16577200160) (lf 958547) (lf 958547))) (node (node (lf 6107389981) (lf 10469531676) (lf 7231970441589584003104) (lf 6107389981)) (node (lf 8120639541) (lf 1135023667417153620) (lf 8120639541) (lf 8120639541)) (node (lf 16711950551) (lf 9372026945722454507560) (lf 16711950551) (lf 16711950551)) (node (lf 16980599003) (lf 936825697434468360) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454623) (lf 1143997877564981272) (lf 8707800048277673082928) (lf 123708011454623)) (node (lf 9298023808194401697948) (lf 98966515908636) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8265145767599913156766) (lf 8855337977568157040698) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358969537) (lf 108860778528776) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355835527) (lf 3309873) (lf 1153051256375214188) (lf 13355835527)) (node (lf 828759099802157192) (lf 123156846174304) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 98531217785703672605851654) (lf 139651399532616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441600868452) (lf 114358605504592) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 99516071190661) (lf 3457381) (lf 8191093040436098662420) (lf 99516071190661)) (node (lf 1466419) (lf 900827140743299136) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9371909845535072895004) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1112497971423395888) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805813389) (lf 13423370312) (lf 114359947362336) (lf 10805813389)) (node (lf 16711622809) (lf 1026943873429831776) (lf 16711622809) (lf 16711622809)) (node (lf 1008923978503880856) (lf 1026926279700283456) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599021) (lf 5903624711100845686792) (lf 16980599021) (lf 16980599021))) (node (node (lf 811043) (lf 963856091493089308) (lf 108864805060676) (lf 811043)) (node (lf 12953575583) (lf 117658348077086) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 9371954905720602493000) (lf 17248821471) (lf 17248821471)) (node (lf 9482770504547611443392) (lf 846754804666957838) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 882793497290637344) (lf 1204357)) (node (lf 125905424130181) (lf 963857191004717086) (lf 9445795924111591833670) (lf 125905424130181)) (node (lf 106115691421873) (lf 13423181896) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 76974941724680) (lf 15504023779) (lf 15504023779))) (node (node (lf 900812293645844612) (lf 3440961) (lf 6493992582353198022670) (lf 900812293645844612)) (node (lf 8707709976289488437388) (lf 1035935128356700206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936859236700815496) (lf 1080958478770372632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584145455) (lf 891811142040076302) (lf 7584145455) (lf 7584145455))) (node (node (lf 14429642887) (lf 3473779) (lf 8191246162823429537812) (lf 14429642887)) (node (lf 134702322458773) (lf 963880280748900424) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 1144008873956327454) (lf 14295916693) (lf 14295916693)) (node (lf 16443547829) (lf 13288128563) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218043535) (lf 711652313336627224) (lf 8707745998485074772004) (lf 122606218043535)) (node (lf 35738221977629) (lf 1135033559263707238) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101239453) (lf 1144050656337707128) (lf 15101239453) (lf 15101239453)) (node (lf 1148555360443547838) (lf 9445453616455050592264) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483101701) (lf 3195163) (lf 891809492638416944) (lf 2483101701)) (node (lf 11342766215) (lf 837761898996252712) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595480224) (lf 105565196386356) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497681093) (lf 1112497968739041288) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 783713206178758790) (lf 3293515) (lf 103363622961166) (lf 783713206178758790)) (node (lf 855780697969049742) (lf 1026927929504596020) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 663631) (lf 864785696924631068) (lf 663631) (lf 663631)) (node (lf 62129722499121) (lf 9933086740) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893321) (lf 3441021) (lf 7305649331493499338784) (lf 10268893321)) (node (lf 1466519) (lf 963886881576763476) (lf 1466519) (lf 1466519)) (node (lf 14967038163) (lf 9297942731852075089960) (lf 14967038163) (lf 14967038163)) (node (lf 17249018101) (lf 16577822828) (lf 17249018101) (lf 17249018101))) (node (node (lf 53330676293661) (lf 1008889888743620632) (lf 103365904662576) (lf 53330676293661)) (node (lf 106115557138605) (lf 86871619387416) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364451415) (lf 9150611976940543574062) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889525313) (lf 7231970428395444469768) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1006706695) (lf 3408169) (lf 13288702022) (lf 1006706695)) (node (lf 97318121824421) (lf 1144021519011135528) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115941660810297348) (lf 123158187999296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208400238163494748198) (lf 135800693030948) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 46731190542357) (lf 3539287) (lf 7231844334202947633172) (lf 46731190542357)) (node (lf 132503030849705) (lf 963872584167505978) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192777) (lf 9297996768450533867548) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 882803944261713956) (lf 2007267) (lf 2007267))) (node (node (lf 1270064574955225106) (lf 13087522846) (lf 8707709967489032486944) (lf 1270064574955225106)) (node (lf 3825541145) (lf 1008923977362178134) (lf 3825541145) (lf 3825541145)) (node (lf 16711868569) (lf 1080959579624177710) (lf 16711868569) (lf 16711868569)) (node (lf 17114816699) (lf 1152998479548645384) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454617) (lf 756690508633669660) (lf 140749300564016) (lf 123708011454617)) (node (lf 1564735) (lf 116558702215196) (lf 1564735) (lf 1564735)) (node (lf 9371950412022486253726) (lf 8855392024062220468288) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751857) (lf 8707800026287440527368) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1122313) (lf 3473717) (lf 6936642382528994508814) (lf 1122313)) (node (lf 163831125229602) (lf 126456924831846) (lf 163831125229602) (lf 163831125229602)) (node (lf 8486466154191170060422) (lf 139652339056726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441600868452) (lf 1466508) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7822230220957885309074) (lf 3424615) (lf 7231916391796985692180) (lf 7822230220957885309074)) (node (lf 417811) (lf 1008911878976176192) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 9298167905236374257692) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 16577331248) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684861589) (lf 14362894422) (lf 8707863089876363362336) (lf 12684861589)) (node (lf 499771) (lf 1080987063388209219) (lf 499771) (lf 499771)) (node (lf 1117015867118911640) (lf 1144019870012129344) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249050861) (lf 7231790284410349322248) (lf 17249050861) (lf 17249050861))) (node (node (lf 1351717) (lf 1035913685531148316) (lf 114362363281476) (lf 1351717)) (node (lf 17114325179) (lf 136350046027806) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490641) (lf 9298239987019668127816) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227907) (lf 999877191997833230) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 738671712144752660) (lf 155653)) (node (lf 10773348921001831055364) (lf 1134992877333479452) (lf 9445732872617296904260) (lf 10773348921001831055364)) (node (lf 1581121) (lf 98967321215016) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 9298240000213807661152) (lf 17248821457) (lf 17248821457))) (node (node (lf 9740205152082650513412) (lf 3424567) (lf 8707529813608332689422) (lf 9740205152082650513412)) (node (lf 130304812916909) (lf 138550008963196) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 131956697071716) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639725) (lf 129751768293484) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677910035) (lf 3309933) (lf 8707655917696434176020) (lf 1677910035)) (node (lf 1482805) (lf 1035935129564659776) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 9150666010240467468316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564565) (lf 1062952878165819452) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214846479) (lf 15436636262) (lf 7674638258362913259556) (lf 2214846479)) (node (lf 1126004373065261234) (lf 1135030264486920288) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 745555) (lf 1026943871886327904) (lf 745555) (lf 745555)) (node (lf 16980484285) (lf 8707529810309797806088) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1335431) (lf 3326223) (lf 1062937482385784864) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1035914785042776094) (lf 129757271130206) (lf 8412490009117514285188)) (node (lf 141300197744801) (lf 16644407416) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 666607519627640840) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3227973) (lf 90169483231246) (lf 1171595)) (node (lf 3154436111) (lf 878304193998700596) (lf 3154436111) (lf 3154436111)) (node (lf 1925327) (lf 8264852999531353325596) (lf 1925327) (lf 1925327)) (node (lf 1648386740366983214) (lf 1062947927880466446) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 18143619751945) (lf 3408249) (lf 114359142055956) (lf 18143619751945)) (node (lf 9002857884217955877012) (lf 1026930679290298440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745045) (lf 8855337962174994251806) (lf 1745045) (lf 1745045)) (node (lf 974951) (lf 999913478498795600) (lf 974951) (lf 974951))) (node (node (lf 999903581619609742) (lf 810731505138958360) (lf 8707755005684329529380) (lf 999903581619609742)) (node (lf 11658900736126696767516) (lf 1117024662070427760) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1135030266031145116) (lf 9297969756748374245422) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70927023841345) (lf 7674584199774221926408) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9463472261) (lf 3178785) (lf 882808890453426236) (lf 9463472261)) (node (lf 15503581351) (lf 954870334661230632) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 105565599039546) (lf 581699) (lf 581699)) (node (lf 130307497435301) (lf 12013600776) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1204243) (lf 3260753) (lf 9445615749340171108366) (lf 1204243)) (node (lf 62126769446959) (lf 1116999922052169780) (lf 62126769446959) (lf 62126769446959)) (node (lf 778319) (lf 8264925057125391384604) (lf 778319) (lf 778319)) (node (lf 141303419117745) (lf 1112503467907874848) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268876937) (lf 3441023) (lf 9445471644047699640352) (lf 10268876937)) (node (lf 2023591) (lf 1035944471856726100) (lf 2023591) (lf 2023591)) (node (lf 122609976631495) (lf 7379562412976084877352) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523849851) (lf 666609719791747080) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516225560) (lf 1035935126880305176) (lf 8707746005082144538672) (lf 10625756967207516225560)) (node (lf 139101174472861) (lf 102264782405656) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424664121374) (lf 9298276001523035996206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926084087873) (lf 7674728314962298044424) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 1062963870664851536) (lf 4764852231)) (node (lf 101716168319113) (lf 107214867365946) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026930679425286276) (lf 138551351017536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135255433986214) (lf 135802840514628) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 83418980840616371656237074) (lf 3342687) (lf 8707583860102396117012) (lf 83418980840616371656237074)) (node (lf 132504104607913) (lf 1116994971498381370) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271053890756680) (lf 9298059818845317169180) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023603) (lf 12013830180) (lf 2023603) (lf 2023603))) (node (node (lf 2214830101) (lf 13087653934) (lf 8707745996286051516448) (lf 2214830101)) (node (lf 12416622745) (lf 1080981567642140758) (lf 12416622745) (lf 12416622745)) (node (lf 14295834777) (lf 1135006073687605300) (lf 14295834777) (lf 14295834777)) (node (lf 70926889607277) (lf 6936615357632695353352) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1008911880453079192) (lf 837755301926486044) (lf 114361826410556) (lf 1008911880453079192)) (node (lf 4228341791) (lf 138548935098396) (lf 4228341791) (lf 4228341791)) (node (lf 70925010214945) (lf 9371954901322555981888) (lf 70925010214945) (lf 70925010214945)) (node (lf 141303956250849) (lf 129751499767816) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 891794099475628052) (lf 548871)) (node (lf 125905424130211) (lf 810734803673841694) (lf 114362497499206) (lf 125905424130211)) (node (lf 70922862567457) (lf 125355600674856) (lf 70922862567457) (lf 70922862567457)) (node (lf 15101206689) (lf 9298276037806919712880) (lf 15101206689) (lf 15101206689))) (node (node (lf 92919001325703) (lf 3195197) (lf 6936696425724523053070) (lf 92919001325703)) (node (lf 130303739076749) (lf 878300895061114926) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 139654083887216) (lf 14027399367) (lf 14027399367)) (node (lf 139104127590573) (lf 806232303759261710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 3260783) (lf 8707709960891962720276) (lf 10268893331)) (node (lf 64324987297813) (lf 1116999922857476160) (lf 64324987297813) (lf 64324987297813)) (node (lf 1531287650685304900) (lf 9372062967922403770396) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114405) (lf 13154803780) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636831121423) (lf 16644595832) (lf 7231970443788607258660) (lf 34636831121423)) (node (lf 1548349) (lf 1080989267981631588) (lf 1548349) (lf 1548349)) (node (lf 2056411) (lf 1035953270164340836) (lf 2056411) (lf 2056411)) (node (lf 115457138711704186634616894) (lf 6936696422425988169736) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597579) (lf 3277077) (lf 882795696313892900) (lf 1597579)) (node (lf 1368103) (lf 1144001176099864606) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 102266258800686) (lf 106115288670369) (lf 106115288670369)) (node (lf 64328745918533) (lf 806234502379896840) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 94568470126730) (lf 3162439) (lf 7305703364793423233038) (lf 94568470126730)) (node (lf 4228243471) (lf 900827139937992756) (lf 4228243471) (lf 4228243471)) (node (lf 1925339) (lf 9297870667660967264284) (lf 1925339) (lf 1925339)) (node (lf 7584194641) (lf 846775146168942612) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330428896601853558792) (lf 3506553) (lf 8707863083279293595668) (lf 10330428896601853558792)) (node (lf 1515699) (lf 1117002668079775816) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 954857690277511208) (lf 14295802005) (lf 14295802005)) (node (lf 2023655) (lf 13959618640) (lf 2023655) (lf 2023655))) (node (node (lf 18144022470681) (lf 864774700667502616) (lf 9445669804630327558180) (lf 18144022470681)) (node (lf 106115557187757) (lf 1144046259834699888) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 9297996778346138517550) (lf 1826911) (lf 1826911)) (node (lf 70927023743073) (lf 9445471630853560107016) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 936856484028481604) (lf 10000375941)) (node (lf 22542605918217) (lf 1008913530189774888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 131953878499386) (lf 1728707) (lf 1728707)) (node (lf 1062975421309026468) (lf 98416223944724) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10134659219) (lf 3391829) (lf 122055320911886) (lf 10134659219)) (node (lf 1369155863667154990) (lf 1144021519816441908) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14966989007) (lf 7379508363183486566428) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011597390000) (lf 10737836064) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12416393353) (lf 10201686040) (lf 8191147090228696973344) (lf 12416393353)) (node (lf 4362543157) (lf 1117009265149542484) (lf 4362543157) (lf 4362543157)) (node (lf 16711868629) (lf 9371810772940340330536) (lf 16711868629) (lf 16711868629)) (node (lf 8523833403) (lf 846753704886894600) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863954589) (lf 1116999920173121560) (lf 8707755012281399296048) (lf 123705863954589)) (node (lf 139100905906333) (lf 92369446043676) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202833862815) (lf 8855464075059188760628) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304359002337) (lf 9445615746041636225032) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 1153043559793819742) (lf 13355786375)) (node (lf 792726454291169416) (lf 116559776407636) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 56630687899719) (lf 126457259802696) (lf 56630687899719) (lf 56630687899719)) (node (lf 137454793089250) (lf 135802974732358) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 117108525670547) (lf 3514795) (lf 7231862348601457147924) (lf 117108525670547)) (node (lf 1080969475564880044) (lf 1144016569262653498) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131955422773448) (lf 9150539909450900865052) (lf 131955422773448) (lf 131955422773448)) (node (lf 1859795) (lf 882802288551682096) (lf 1859795) (lf 1859795))) (node (node (lf 88521223348365) (lf 12886040640) (lf 8707755003485306273824) (lf 88521223348365)) (node (lf 16711688377) (lf 1135024766928781398) (lf 16711688377) (lf 16711688377)) (node (lf 16711950489) (lf 1008908582655885370) (lf 16711950489) (lf 16711950489)) (node (lf 14020102025499227619388) (lf 78074452492296) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 303139) (lf 900805696709787676) (lf 140750105870396) (lf 303139)) (node (lf 8523341855) (lf 102265185058846) (lf 8523341855) (lf 8523341855)) (node (lf 1585337444088807456) (lf 9298276011418640646208) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 9482770506747171700928) (lf 720654015100354574) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 9518817198302440767492) (lf 3260681) (lf 1062930885316018196) (lf 9518817198302440767492)) (node (lf 95119098552453) (lf 900806796221415454) (lf 9445732873716808532038) (lf 95119098552453)) (node (lf 96716463925156082222497824) (lf 12081004596) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6913040483) (lf 12013633655) (lf 6913040483) (lf 6913040483))) (node (node (lf 110512261243017) (lf 3326269) (lf 8191075022739054264334) (lf 110512261243017)) (node (lf 1062946280693858444) (lf 963877534318641198) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455598217) (lf 8855139800492854706200) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930598572) (lf 846775145766289422) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429642899) (lf 3482023) (lf 107762072190996) (lf 14429642899)) (node (lf 101716973625493) (lf 1144021520621748288) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531287650685190164) (lf 954857689606422558) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980549845) (lf 1112503470458011718) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357582479) (lf 17047249022) (lf 7674728330355460833316) (lf 88521357582479)) (node (lf 33539064504349) (lf 1080990367493259366) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101288605) (lf 1135039059036438640) (lf 15101288605) (lf 15101288605)) (node (lf 1153061709118619838) (lf 8191075019440519381000) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 11007000612) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 878297596123529256) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 131953073193006) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13134604257418382426180) (lf 891787497708085256) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1216014783430770703) (lf 3195211) (lf 8707655914397899292686) (lf 1216014783430770703)) (node (lf 104465417232550) (lf 1008905281906409524) (lf 104465417232550) (lf 104465417232550)) (node (lf 1695823) (lf 783720903631814684) (lf 1695823) (lf 1695823)) (node (lf 7583965233) (lf 936847138716516372) (lf 7583965233) (lf 7583965233))) (node (node (lf 10268893333) (lf 3375485) (lf 6493992592248802672672) (lf 10268893333)) (node (lf 2023609) (lf 1144024265844047944) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248672278) (lf 1144008874627416104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 16577708126) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53330676293663) (lf 954846693215076376) (lf 140748495257636) (lf 53330676293663)) (node (lf 103916399599773) (lf 1144052853146370172) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 9298023799943902789678) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590881) (lf 8191147077034557440008) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 1153029266142658628) (lf 13221666949)) (node (lf 10920724719606218145828) (lf 1116999921246863400) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 55531042021381) (lf 109964048269376) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 87970326437920) (lf 1892455) (lf 1892455))) (node (node (lf 46730922074131) (lf 3408215) (lf 6051252713483388846100) (lf 46730922074131)) (node (lf 106114751783085) (lf 900827140340645946) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972559) (lf 8264979100320919928860) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 1062947929088426016) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6107389983) (lf 13087506460) (lf 7305757417884556427296) (lf 6107389983)) (node (lf 4362543145) (lf 1144030862913814612) (lf 4362543145) (lf 4362543145)) (node (lf 15101255833) (lf 9298275998224501112872) (lf 15101255833) (lf 15101255833)) (node (lf 16980598971) (lf 999876092217769992) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677893785) (lf 1144021517937393688) (lf 122057602613296) (lf 106113677893785)) (node (lf 9298023808194401632412) (lf 102265050841116) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918371161194654) (lf 9298059835337991585850) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358904033) (lf 8707754990291166740488) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355901063) (lf 3326257) (lf 5903624714399380570126) (lf 13355901063)) (node (lf 19998818338) (lf 123158389948512) (lf 19998818338) (lf 19998818338)) (node (lf 8486466157489772093634) (lf 131955623329876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 200118633341028) (lf 122057804316766) (lf 200118633341028) (lf 200118633341028))) (node (node (lf 117110136316053) (lf 3539301) (lf 90169885884436) (lf 117110136316053)) (node (lf 434227) (lf 954868683447631936) (lf 434227) (lf 434227)) (node (lf 6107603027) (lf 8412724189696705167388) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 1112503468981616688) (lf 2007157) (lf 2007157))) (node (node (lf 12684894365) (lf 14228217940) (lf 8707800039481580060704) (lf 12684894365)) (node (lf 9150449853405299277976) (lf 1035951068926492768) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253227672) (lf 1080969475228827712) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 139105067180221) (lf 6051198663690790535176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11208532131) (lf 963877533110681628) (lf 8707755023276515573828) (lf 11208532131)) (node (lf 17114341567) (lf 123155906297886) (lf 17114341567) (lf 17114341567)) (node (lf 15101321377) (lf 8486529204579442917448) (lf 15101321377) (lf 15101321377)) (node (lf 9482761497348356702400) (lf 882783601685987342) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 891800696545394720) (lf 1335429)) (node (lf 125906229502117) (lf 1008893187278503966) (lf 122059750096976) (lf 125906229502117)) (node (lf 106115691421857) (lf 14362706006) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772459235) (lf 135799082385416) (lf 15772459235) (lf 15772459235))) (node (node (lf 7379454317793297612932) (lf 3522881) (lf 6936714440123032567822) (lf 7379454317793297612932)) (node (lf 1433647) (lf 1080971124630487086) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 8855301930079440338968) (lf 745551) (lf 745551)) (node (lf 8523751471) (lf 891790799531458574) (lf 8523751471) (lf 8523751471))) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 108861583835156) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 963880284506996808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 8855220868584682405918) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 13289021510) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592719) (lf 878288798956634136) (lf 9445615761434799013924) (lf 122608365592719)) (node (lf 68723839311925) (lf 1135033563021803622) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980385949) (lf 1144052855360962684) (lf 16980385949) (lf 16980385949)) (node (lf 2105473) (lf 6493992579054663139336) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3244315) (lf 936845488912203824) (lf 4630585349)) (node (lf 15503532199) (lf 864783496760524840) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933327044768) (lf 109963242962996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307497681061) (lf 936847137911209992) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 927828394254614662) (lf 3342667) (lf 7305793436785970806798) (lf 927828394254614662)) (node (lf 104465350049934) (lf 1035926879670681652) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465167) (lf 954857689472204828) (lf 5436465167) (lf 5436465167)) (node (lf 70926083956785) (lf 806234503990509600) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88520954912905) (lf 3539325) (lf 7674584212968361459744) (lf 88520954912905)) (node (lf 1564839) (lf 1008922874092453972) (lf 1564839) (lf 1564839)) (node (lf 14430134471) (lf 9371729708147047514152) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 17181335680) (lf 16712114361) (lf 16712114361))) (node (node (lf 53330676293657) (lf 1008913529116033048) (lf 7305793455477668479024) (lf 53330676293657)) (node (lf 106115557138589) (lf 92369177608216) (lf 106115557138589) (lf 106115557138589)) (node (lf 52232909938719) (lf 9371972905825460846638) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889394241) (lf 7305757404690416893960) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 1062958373106712646) (lf 2617319431)) (node (lf 92919941079177) (lf 107214062059566) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910645915652) (lf 125357211287616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 127008828350631) (lf 96766418903088) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46732801155093) (lf 3162463) (lf 7305631310497920057364) (lf 46732801155093)) (node (lf 132504104607919) (lf 1008908580441292858) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078771784) (lf 9371783744745506291740) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2007251) (lf 891811143516471332) (lf 2007251) (lf 2007251))) (node (node (lf 1270064576834289692) (lf 11275427880) (lf 7305793446681575456800) (lf 1270064576834289692)) (node (lf 8120639529) (lf 1026938372113596502) (lf 8120639529) (lf 8120639529)) (node (lf 15101239497) (lf 837768498280611892) (lf 15101239497) (lf 15101239497)) (node (lf 16846250171) (lf 5460875831733246869512) (lf 16846250171) (lf 16846250171))) (node (node (lf 864779649745649816) (lf 878294296783290396) (lf 7305793462074738245692) (lf 864779649745649816)) (node (lf 4362592315) (lf 123155772080156) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 8855401031261475225664) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 9445669789237164769288) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 22541666164743) (lf 3506485) (lf 7231790287708884205582) (lf 22541666164743)) (node (lf 103915728511141) (lf 131952939196528) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466157489704943750) (lf 131956428636256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057873125) (lf 1146999) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 7822230218758660702340) (lf 3178861) (lf 7305703368091958116372) (lf 7822230218758660702340)) (node (lf 1482931) (lf 1008913531800387648) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 9371954881531346681884) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 882808893070671932) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684861581) (lf 15033524320) (lf 129753110380576) (lf 12684861581)) (node (lf 8254890043) (lf 1080987068958376032) (lf 8254890043) (lf 8254890043)) (node (lf 1794139) (lf 1117009267364134996) (lf 1794139) (lf 1794139)) (node (lf 17249050813) (lf 7305577260705321746440) (lf 17249050813) (lf 17249050813))) (node (node (lf 55528088969251) (lf 1035935127148740636) (lf 8707800059272789360708) (lf 55528088969251)) (node (lf 12819226783) (lf 138549069316126) (lf 12819226783) (lf 12819226783)) (node (lf 123710025113761) (lf 9372026963314640552008) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260675) (lf 9530605582) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 792714907673296916) (lf 286725)) (node (lf 10773348927598900822020) (lf 1144000076588236828) (lf 129755526299716) (lf 10773348927598900822020)) (node (lf 35738356162593) (lf 102265856147496) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101206689) (lf 9372026976508780085344) (lf 15101206689) (lf 15101206689))) (node (node (lf 79791760605869319544422404) (lf 3506487) (lf 9445399576558056931342) (lf 79791760605869319544422404)) (node (lf 130304007577741) (lf 138551552737404) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 131956831289446) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091621) (lf 135805524869228) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3342701) (lf 7231970434992514236436) (lf 2080579607)) (node (lf 33538930286613) (lf 1080969473014235200) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 9298239962830412316700) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 891820490371940420) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228128799) (lf 16107266160) (lf 8191147092427720228900) (lf 4228128799)) (node (lf 1126004373065261234) (lf 1144037459983581280) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1007707) (lf 1080987067414872160) (lf 1007707) (lf 1007707)) (node (lf 9445872513900345131196) (lf 9445399573259522048008) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597575) (lf 3178773) (lf 1153009474933358624) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1080971123556745246) (lf 140752387571806) (lf 8412526037914533249156)) (node (lf 106115557105825) (lf 16912842876) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930162520133) (lf 720650710592782344) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 774704907278172292) (lf 3260741) (lf 8707601871202370748430) (lf 774704907278172292)) (node (lf 4228243471) (lf 864790093830291508) (lf 4228243471) (lf 4228243471)) (node (lf 1695883) (lf 8412426952121298173980) (lf 1695883) (lf 1695883)) (node (lf 13503584177087937364014) (lf 806232304161914900) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 31338296188949) (lf 3424633) (lf 8707800032884510294036) (lf 31338296188949)) (node (lf 466967) (lf 1035937874786959432) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 8855446048566051340318) (lf 16443416773) (lf 16443416773)) (node (lf 974935) (lf 1112511167710609488) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843072142) (lf 878300893584719896) (lf 8191291207615796346916) (lf 8191210140627843072142)) (node (lf 11658900734477227950108) (lf 1135039056821846128) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 138553499271324) (lf 7084387489496965791790) (lf 138553499271324) (lf 138553499271324)) (node (lf 70927023808625) (lf 8191093033839028895752) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 891816089708183612) (lf 10000343173)) (node (lf 15503515783) (lf 963862688562855976) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 109963645616186) (lf 811075) (lf 811075)) (node (lf 134705543946405) (lf 16577003528) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1543675923) (lf 3293521) (lf 108861181181966) (lf 1543675923)) (node (lf 62126769446953) (lf 1135006071473012788) (lf 62126769446953) (lf 62126769446953)) (node (lf 6375989263) (lf 8855220867485170778140) (lf 6375989263) (lf 6375989263)) (node (lf 140753663525072) (lf 999887084515123232) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 101715631349897) (lf 3506559) (lf 7231916398394055458848) (lf 101715631349897)) (node (lf 2023575) (lf 1035944475614822484) (lf 2023575) (lf 2023575)) (node (lf 9076798001593970114710) (lf 8265006128515753967656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 720652915320291336) (lf 8389615707) (lf 8389615707))) (node (node (lf 10625756967207516209176) (lf 1080947482781679640) (lf 7674737344151785357360) (lf 10625756967207516209176)) (node (lf 103915996946589) (lf 105563317338136) (lf 103915996946589) (lf 103915996946589)) (node (lf 105785658228184424395685918) (lf 7379535397975390371892) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 116061638510494949099438144) (lf 8191237149027105013768) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 9597689991) (lf 3260715) (lf 1153035863212425296) (lf 9597689991)) (node (lf 101716705222793) (lf 105564660129856) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 139650862661696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 108861046964275) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 9445453623052120358932) (lf 83418980840616371454885892)) (node (lf 864788446912544936) (lf 1116999922454822970) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 132506252353737) (lf 8265096193911231774748) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 16577232932) (lf 2056419) (lf 2056419))) (node (node (lf 4093911069) (lf 12080734260) (lf 9445615759235775758368) (lf 4093911069)) (node (lf 16711622837) (lf 1080981571400237142) (lf 16711622837) (lf 16711622837)) (node (lf 16711852185) (lf 1144013272942362676) (lf 16711852185) (lf 16711852185)) (node (lf 70926889492541) (lf 7231763262812585050120) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880453062808) (lf 837755297094647836) (lf 122058407919676) (lf 1008911880453062808)) (node (lf 8523341883) (lf 139648446742556) (lf 8523341883) (lf 8523341883)) (node (lf 1585337444088922192) (lf 9150666030031676768320) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141303956250817) (lf 140746616209416) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 936830095749414932) (lf 286739)) (node (lf 99517413499043) (lf 878300893987373086) (lf 8707800060372300988486) (lf 99517413499043)) (node (lf 35737953509409) (lf 131952670539816) (lf 35737953509409) (lf 35737953509409)) (node (lf 17248821409) (lf 9372063014101892137072) (lf 17248821409) (lf 17248821409))) (node (node (lf 110511187370119) (lf 3244349) (lf 7231844330904412749838) (lf 110511187370119)) (node (lf 130304812884109) (lf 878304193596047406) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912455614601) (lf 138555109113976) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135039063399416036) (lf 806234502782550030) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671562903) (lf 3285391) (lf 7305793440084505690132) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 1135012668542779456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1531270608053633044) (lf 9372080982320913285148) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712114389) (lf 13154312260) (lf 16712114389) (lf 16712114389))) (node (node (lf 52229017165839) (lf 16912572540) (lf 7305757420083579682852) (lf 52229017165839)) (node (lf 35738222026805) (lf 1117018065000661092) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070931) (lf 1117018063457157220) (lf 14967070931) (lf 14967070931)) (node (lf 141304358985951) (lf 7231844327605877866504) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1335443) (lf 3293461) (lf 891802895568650276) (lf 1335443)) (node (lf 3154452519) (lf 1144021518340046878) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 105564793733166) (lf 141300197695665) (lf 141300197695665)) (node (lf 64328745918501) (lf 846751500763291656) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1171471) (lf 3211591) (lf 7674638246268285353998) (lf 1171471)) (node (lf 97318524477583) (lf 954862086377865268) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794187) (lf 9371657643955939688476) (lf 1794187) (lf 1794187)) (node (lf 7584194609) (lf 882803943187972116) (lf 7584194609) (lf 7584194609))) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 9445732846229017837588) (lf 10330428900450345598984)) (node (lf 1564857) (lf 1117002671837872200) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 1008900885806055464) (lf 16443416725) (lf 16443416725)) (node (lf 2023639) (lf 16577593424) (lf 2023639) (lf 2023639))) (node (node (lf 35736342749213) (lf 878307490654584856) (lf 122056797306916) (lf 35736342749213)) (node (lf 106115557187741) (lf 1135043458626453624) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690034775) (lf 8265006131814288850990) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023743041) (lf 7231916385199915925512) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 999906878811783236) (lf 11074117765)) (node (lf 26940786647049) (lf 1026927928699289640) (lf 26940786647049) (lf 26940786647049)) (node (lf 1859779) (lf 136351925076026) (lf 1859779) (lf 1859779)) (node (lf 1099004218327990436) (lf 135799619289108) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14161191059) (lf 3490133) (lf 8707863079980758712334) (lf 14161191059)) (node (lf 11216124835161333678120) (lf 864793392365174842) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14027448463) (lf 9297969746852769595420) (lf 14027448463) (lf 14027448463)) (node (lf 140753663295664) (lf 12013797408) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 6789122479188201341064) (lf 13087473688) (lf 96767761055776) (lf 6789122479188201341064)) (node (lf 3825639465) (lf 1117009268907638868) (lf 3825639465) (lf 3825639465)) (node (lf 14430150809) (lf 9298167911833444024360) (lf 14430150809) (lf 14430150809)) (node (lf 17114833147) (lf 882782501905924104) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910169) (lf 1134990678310223896) (lf 8191291214212866113584) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 11544002588) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699579551) (lf 9372026952319524274228) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002305) (lf 7674737322161552801800) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134610055) (lf 3211569) (lf 15838838892) (lf 10134610055)) (node (lf 828755251310133384) (lf 116561320181844) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 56630687883271) (lf 131954818023496) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 114358605185075) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 3309923) (lf 7305649324896429572116) (lf 99516339658901)) (node (lf 1080969475564880040) (lf 1144021520219095098) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 131956429430990) (lf 8265105201110486532124) (lf 131956429430990) (lf 131956429430990)) (node (lf 1859763) (lf 882802291974373424) (lf 1859763) (lf 1859763))) (node (node (lf 10805813397) (lf 13087801408) (lf 9445624766435030515744) (lf 10805813397)) (node (lf 12416524441) (lf 1144031962425442390) (lf 12416524441) (lf 12416524441)) (node (lf 16711753881) (lf 1135009372222488634) (lf 16711753881) (lf 16711753881)) (node (lf 17249050875) (lf 8707502788712033533960) (lf 17249050875) (lf 17249050875))) (node (node (lf 6644080675) (lf 954848892238331932) (lf 7674737355146901635140) (lf 6644080675)) (node (lf 12953575611) (lf 105563719991326) (lf 12953575611) (lf 12953575611)) (node (lf 1843423) (lf 9372062987713613070400) (lf 1843423) (lf 1843423)) (node (lf 9482770506747171569856) (lf 738668413609869326) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 738678309214519328) (lf 1106053)) (node (lf 125905692598437) (lf 954849991749959710) (lf 129755660517446) (lf 125905692598437)) (node (lf 96718788228421268288241696) (lf 12483657786) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778806307) (lf 76974941167624) (lf 6778806307) (lf 6778806307))) (node (node (lf 756688309476966532) (lf 3350935) (lf 87970459942926) (lf 756688309476966532)) (node (lf 1062952877965025420) (lf 1008901983371526190) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13490495625) (lf 774711505085333528) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399366828) (lf 882803942785318926) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10671546503) (lf 3359091) (lf 8707745989688981749780) (lf 10671546503)) (node (lf 103915996881045) (lf 954873081494143048) (lf 103915996881045) (lf 103915996881045)) (node (lf 1745107) (lf 963864888861179934) (lf 1745107) (lf 1745107)) (node (lf 16980549813) (lf 999907980940656710) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282383) (lf 702645114081869848) (lf 8191237164420267802660) (lf 105014166282383)) (node (lf 68723570860085) (lf 1117019160754192486) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980336797) (lf 1144046258291196016) (lf 16980336797) (lf 16980336797)) (node (lf 9445881521099733975230) (lf 87970057289736) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3522841) (lf 1062939681409040420) (lf 1089541)) (node (lf 11342766243) (lf 810740301231980584) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545776) (lf 138550143057966) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604257418382426148) (lf 891811141637423112) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 9961593105864873598982) (lf 3244363) (lf 7231970431693979353102) (lf 9961593105864873598982)) (node (lf 96768768655502) (lf 1008913530995081268) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436465223) (lf 810742501396086812) (lf 5436465223) (lf 5436465223)) (node (lf 70926084186193) (lf 1112511163684077588) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88520954929289) (lf 3391869) (lf 6936714450018637217824) (lf 88520954929289)) (node (lf 1564851) (lf 1144024269602144328) (lf 1564851) (lf 1564851)) (node (lf 12618104419007622332438) (lf 6641611585233067819048) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693419988264583224) (lf 1153057309192093790) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 35736342732825) (lf 954870333587488792) (lf 9445795905419894161444) (lf 35736342732825)) (node (lf 139100906021037) (lf 1144052856904466556) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001951) (lf 8412616113201252728878) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590849) (lf 96766150443016) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 936857583540109382) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 1135014319756378152) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953868501719538221060) (lf 116561118134336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913024071) (lf 135800424595488) (lf 6913024071) (lf 6913024071))) (node (node (lf 46731190509587) (lf 3424599) (lf 6493974571253223391252) (lf 46731190509587)) (node (lf 132503030849709) (lf 954865384912748602) (lf 132503030849709) (lf 132503030849709)) (node (lf 999913480378695822) (lf 8412553052910864777244) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2023669) (lf 1112518861070893088) (lf 2023669) (lf 2023669))) (node (node (lf 6107389971) (lf 10604339230) (lf 8191201133424225517600) (lf 6107389971)) (node (lf 4362543129) (lf 1144030866671910996) (lf 4362543129) (lf 4362543129)) (node (lf 16711868617) (lf 9372080988917983051816) (lf 16711868617) (lf 16711868617)) (node (lf 17114816747) (lf 9396355080) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863938201) (lf 711654512359882780) (lf 8707863098672456384560) (lf 123705863938201)) (node (lf 9298010295745849426076) (lf 105563585773596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161129118) (lf 9372026955618059157562) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358904001) (lf 8191291192222633558024) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 6051198666989325418510) (lf 13356032135)) (node (lf 19998916654) (lf 125355869429860) (lf 19998916654) (lf 19998916654)) (node (lf 7896134315035445444742) (lf 123159664394326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 200119438671981) (lf 135804585345118) (lf 200119438671981) (lf 200119438671981))) (node (node (lf 6641530511650192507012) (lf 3359079) (lf 8707601874500905631764) (lf 6641530511650192507012)) (node (lf 483379) (lf 954870336271843392) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 8855446047466539712540) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 999895882286219312) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386137229) (lf 14228676692) (lf 9445669802431304302624) (lf 103914386137229)) (node (lf 1531963) (lf 1035951072684589152) (lf 1531963) (lf 1531963)) (node (lf 1117010369560772760) (lf 1116998272247857216) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980598973) (lf 6493920521460625080328) (lf 16980598973) (lf 16980598973))) (node (node (lf 15235063971) (lf 1008892087766876188) (lf 9445624786226239815748) (lf 15235063971)) (node (lf 12819325103) (lf 125354929586206) (lf 12819325103) (lf 12819325103)) (node (lf 15101321425) (lf 8855464086054305038408) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 891790800940744718) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 936836692819181600) (lf 1597573)) (node (lf 125906229436549) (lf 1008913529518686238) (lf 8707863116264642429008) (lf 125906229436549)) (node (lf 141300197744829) (lf 15033794656) (lf 141300197744829) (lf 141300197744829)) (node (lf 15772475619) (lf 806222407751811080) (lf 15772475619) (lf 15772475619))) (node (node (lf 900812294652502150) (lf 3547567) (lf 7231862345302922264590) (lf 900812294652502150)) (node (lf 3288719375) (lf 1116999921649516590) (lf 3288719375) (lf 3288719375)) (node (lf 181425459019842) (lf 9372026936926361485336) (lf 181425459019842) (lf 181425459019842)) (node (lf 8523669551) (lf 1112497969141694478) (lf 8523669551) (lf 8523669551))) (node (node (lf 1253401) (lf 3539315) (lf 8707754996888236507156) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1008916277022687304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 6862999530218191224862) (lf 14295916693) (lf 14295916693)) (node (lf 9298276040562678857908) (lf 13288529990) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 855771900802154638) (lf 878294296514854936) (lf 7674737337554715590692) (lf 855771900802154638)) (node (lf 68723839311901) (lf 1144040758518464614) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980287645) (lf 6862999539014284247086) (lf 16980287645) (lf 16980287645)) (node (lf 70927023841401) (lf 6936714436824497684488) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483200005) (lf 3277083) (lf 999895883695505456) (lf 2483200005)) (node (lf 11745419427) (lf 878307491728326696) (lf 11745419427) (lf 11745419427)) (node (lf 9445602263833815416992) (lf 123157382692916) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 125909316706469) (lf 1112503466297262088) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 927837190347636870) (lf 3178833) (lf 8191237152325639897102) (lf 927837190347636870)) (node (lf 1450033) (lf 1080962875944468532) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 1116987276057837596) (lf 6375989319) (lf 6375989319)) (node (lf 141303419347153) (lf 882803943993278496) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715631349909) (lf 3359103) (lf 8191093047033168429088) (lf 101715631349909)) (node (lf 1564823) (lf 1008922877850550356) (lf 1564823) (lf 1564823)) (node (lf 14967038151) (lf 7084360464600666636328) (lf 14967038151) (lf 14967038151)) (node (lf 17249018041) (lf 17181892736) (lf 17249018041) (lf 17249018041))) (node (node (lf 10625612834976808796184) (lf 1026904287253135384) (lf 7674728336952530599984) (lf 10625612834976808796184)) (node (lf 139101174472885) (lf 11543969816) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364451359) (lf 9150620984139798331438) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926621089889) (lf 8191201120230085984264) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 1153030365654286406) (lf 4764803079)) (node (lf 97318121824393) (lf 98967590363188) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377215173) (lf 126456722931776) (lf 125908377215173) (lf 125908377215173)) (node (lf 135255434215622) (lf 96766419460144) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 46732801187861) (lf 3211615) (lf 7674566191972782178324) (lf 46732801187861)) (node (lf 106114751766697) (lf 1008913531397734458) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513262256791076936) (lf 8855301932278463594524) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007219) (lf 936847139790258212) (lf 2007219) (lf 2007219))) (node (node (lf 1270064576834273298) (lf 13087604776) (lf 7674728328156437577760) (lf 1270064576834273298)) (node (lf 8120639513) (lf 1026938375871692886) (lf 8120639513) (lf 8120639513)) (node (lf 16711950549) (lf 864790096044884020) (lf 16711950549) (lf 16711950549)) (node (lf 16846119099) (lf 5903597689503081414664) (lf 16846119099) (lf 16846119099))) (node (node (lf 1008894837821505688) (lf 94568470110236) (lf 107764756545596) (lf 1008894837821505688)) (node (lf 4362592303) (lf 125354795368476) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329681) (lf 8855446067257749012544) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224686305) (lf 122054918258696) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 7305577264003856629774) (lf 40134926082057)) (node (lf 97318390243469) (lf 131954482970736) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 136354475212896) (lf 1646665) (lf 1646665)) (node (lf 139104396091627) (lf 2023564) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957683957892) (lf 3195245) (lf 7674638249566820237332) (lf 7822230220957683957892)) (node (lf 1532083) (lf 1026926277485690944) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 8855464061865049227292) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 891816092325429308) (lf 8389566565) (lf 8389566565))) (node (node (lf 846764701413179532) (lf 15033983072) (lf 140748226822176) (lf 846764701413179532)) (node (lf 8254890043) (lf 1117015862219309152) (lf 8254890043) (lf 8254890043)) (node (lf 6376087635) (lf 1144030865128407124) (lf 6376087635) (lf 6376087635)) (node (lf 16980549869) (lf 7674512142180183867400) (lf 16980549869) (lf 16980549869))) (node (node (lf 29139809902597) (lf 1080949681804935196) (lf 9445669822222513602628) (lf 29139809902597)) (node (lf 17114325167) (lf 139648580960286) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 9372026969911710318676) (lf 1843409) (lf 1843409)) (node (lf 3293443) (lf 1062927586781134862) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 846758103201841172) (lf 155655)) (node (lf 95119098552483) (lf 756691608145297438) (lf 140750642741316) (lf 95119098552483)) (node (lf 35738221944865) (lf 105564391079976) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248821409) (lf 9298276029010826690656) (lf 17248821409) (lf 17248821409))) (node (node (lf 9740205152083657170950) (lf 3522871) (lf 6051252710184853962766) (lf 9740205152083657170950)) (node (lf 103915460010125) (lf 139649520590974) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614661) (lf 136355548954736) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057823917) (lf 140749501988992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838675991) (lf 3162479) (lf 7305757411287486660628) (lf 5838675991)) (node (lf 33538661720085) (lf 1080971125838446656) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 9372026939125384740892) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 1112497972765573188) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375612447) (lf 16107724912) (lf 96768029491236) (lf 6375612447)) (node (lf 137451571470514) (lf 1144037463741677664) (lf 137451571470514) (lf 137451571470514)) (node (lf 1827035) (lf 1135030262943416416) (lf 1827035) (lf 1827035)) (node (lf 2089087) (lf 6051252706886319079432) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3195157) (lf 792723703766319140) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1116979578335592478) (lf 140753327095916) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 17047060606) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930162520101) (lf 806232303356608520) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 85771370446980) (lf 3293509) (lf 9445471634152094990350) (lf 85771370446980)) (node (lf 516143) (lf 878307492533633076) (lf 516143) (lf 516143)) (node (lf 1794243) (lf 8855148809891132719132) (lf 1794243) (lf 1794243)) (node (lf 1974385) (lf 806234503185203220) (lf 1974385) (lf 1974385))) (node (node (lf 10330320810210796666888) (lf 3449251) (lf 9445669795834234535956) (lf 10330320810210796666888)) (node (lf 516119) (lf 1035937878545055816) (lf 516119) (lf 516119)) (node (lf 14295802005) (lf 9372026940224896368670) (lf 14295802005) (lf 14295802005)) (node (lf 2040055) (lf 13959299123) (lf 2040055) (lf 2040055))) (node (node (lf 999903581552427150) (lf 837753102903230488) (lf 114360215797796) (lf 999903581552427150)) (node (lf 11658900736126696718364) (lf 1135039060579942512) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 138553096568988) (lf 8855274920576303972398) (lf 138553096568988) (lf 138553096568988)) (node (lf 70927023808609) (lf 90169080578056) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3277089) (lf 12617613372) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 963877533915988008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 123157785346106) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260036) (lf 1062947927477813256) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 172051) (lf 3342673) (lf 8191291195521168441358) (lf 172051)) (node (lf 11216124835161333678120) (lf 1135014320561684532) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 647183) (lf 6862999529118679597084) (lf 647183) (lf 647183)) (node (lf 140753663525040) (lf 999887086193197088) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10805780617) (lf 3309953) (lf 7305703374689027883040) (lf 10805780617)) (node (lf 9076653869361316282518) (lf 1080980468130512980) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255893) (lf 9150449844055423057960) (lf 15101255893) (lf 15101255893)) (node (lf 8389615675) (lf 738667313829806088) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357631641) (lf 1080971123154092056) (lf 8191246178216592326704) (lf 88521357631641)) (node (lf 139100905971885) (lf 131951596797976) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862871) (lf 8855301945472603127860) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304359002361) (lf 107761266884616) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 14899314782) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 107215270019136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026937276495052932) (lf 123158724870216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726115) (lf 108863664783430) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371656237060) (lf 3440993) (lf 6493992585651732906004) (lf 83418980840616371656237060)) (node (lf 8855301943827497320616) (lf 1135009370007896122) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080987069898670280) (lf 8412670146501176623132) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056403) (lf 1062947929356861476) (lf 2056403) (lf 2056403))) (node (node (lf 4093878293) (lf 13087703092) (lf 7674737335355692335136) (lf 4093878293)) (node (lf 12953526441) (lf 1117010364661170262) (lf 12953526441) (lf 12953526441)) (node (lf 16711950537) (lf 864793394579767354) (lf 16711950537) (lf 16711950537)) (node (lf 68727329366077) (lf 7305550239107557474312) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1335331) (lf 864776899690758172) (lf 8707863105269526151228) (lf 1335331)) (node (lf 4228243487) (lf 11544018974) (lf 4228243487) (lf 4228243487)) (node (lf 1585337444088922144) (lf 9298239982621621616704) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141303419248833) (lf 9445795890026731372552) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 999880490532716564) (lf 548883)) (node (lf 125906229436579) (lf 864777999202385950) (lf 122059079008326) (lf 125906229436579)) (node (lf 70922862534689) (lf 138549740404776) (lf 70922862534689) (lf 70922862534689)) (node (lf 141302345375905) (lf 9372081028500401651824) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 110512261111943) (lf 3277117) (lf 7305631307199385174030) (lf 110512261111943)) (node (lf 846773498580074636) (lf 878307492130979886) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490512009) (lf 139654620758136) (lf 13490512009) (lf 13490512009)) (node (lf 1080994218402152620) (lf 792711603165724686) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14429659287) (lf 3309935) (lf 7674728321559367811092) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 1135014321366990912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650685304852) (lf 783720903766032414) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712114357) (lf 16577495108) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228112399) (lf 16913031292) (lf 103365099356196) (lf 4228112399)) (node (lf 35738222026781) (lf 1135032463510175844) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846151899) (lf 1144039661221429348) (lf 16846151899) (lf 16846151899)) (node (lf 141304358756543) (lf 7305631303900850290696) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597587) (lf 3375385) (lf 936838891842437156) (lf 1597587)) (node (lf 6912548903) (lf 94569275416616) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 109962840309806) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930162274341) (lf 846775145363636232) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1216014782356905990) (lf 3227975) (lf 8191147080333092323342) (lf 1216014782356905990)) (node (lf 105015240155279) (lf 954870335466537012) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925259) (lf 774711505353768988) (lf 1925259) (lf 1925259)) (node (lf 8657969233) (lf 1112496870032703508) (lf 8657969233) (lf 8657969233))) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 129752305074196) (lf 10330428900450345582600)) (node (lf 1515687) (lf 1135017066589290568) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 1080958479844114472) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1062963873282097232) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749209) (lf 900803497686532120) (lf 8707863092075386617892) (lf 35736342749209)) (node (lf 139101174472891) (lf 1144050654123114616) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701915) (lf 8412580084404233699374) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023611969) (lf 7305703361494888349704) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 13154484292) (lf 13221601413)) (node (lf 31338833158153) (lf 1035935127954047016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 87970325880864) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 945853788350218387) (lf 3539285) (lf 129751902421006) (lf 945853788350218387)) (node (lf 1369155863667154984) (lf 878307492936286266) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14966972615) (lf 7084387479601361141788) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011597390000) (lf 10738393120) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3959676957) (lf 10470121500) (lf 8707655924293503942688) (lf 3959676957)) (node (lf 3825639449) (lf 1135023663659057236) (lf 3825639449) (lf 3825639449)) (node (lf 15101255881) (lf 9371954888128416448552) (lf 15101255881) (lf 15101255881)) (node (lf 16980599019) (lf 891789701160681480) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954585) (lf 1135014318682636312) (lf 114361021104176) (lf 123705863954585)) (node (lf 9298023808194401697964) (lf 95667980976156) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161194702) (lf 8855301948771138011194) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358969585) (lf 8191246156226359771144) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11208351879) (lf 3244337) (lf 17181016192) (lf 11208351879)) (node (lf 828759099802173576) (lf 117659288035414) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98530627489893313900199942) (lf 138551887888456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930661) (lf 114361222922320) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108525703317) (lf 3391845) (lf 7674584206371291693076) (lf 117108525703317)) (node (lf 1080969475564863656) (lf 900825487919087680) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131956429430984) (lf 9150548916650155622428) (lf 131956429430984) (lf 131956429430984)) (node (lf 1728691) (lf 1112496871911751728) (lf 1728691) (lf 1728691))) (node (node (lf 103914654638221) (lf 13422911560) (lf 8191291205416773091360) (lf 103914654638221)) (node (lf 16711622825) (lf 1144031966183538774) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227720) (lf 1008911881190768704) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304224768189) (lf 9445372551661757775880) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 319523) (lf 954870333855924252) (lf 8191246189211708604484) (lf 319523)) (node (lf 12953575599) (lf 109961766567966) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 9372081002112122585152) (lf 15101321425) (lf 15101321425)) (node (lf 9482770506746634698944) (lf 792711609138413582) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 792721504743063584) (lf 1138821)) (node (lf 125906229469349) (lf 954870333990141982) (lf 140750776959046) (lf 125906229469349)) (node (lf 96718788228421268019740704) (lf 12886310976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13060754226330580041762) (lf 98415687041032) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 900803497552822404) (lf 3375425) (lf 8707583856803861233678) (lf 900803497552822404)) (node (lf 1062952877763625100) (lf 1008913530592428078) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399305) (lf 864785696656195608) (lf 14027399305) (lf 14027399305)) (node (lf 8523751527) (lf 891790796242968590) (lf 8523751527) (lf 8523751527))) (node (node (lf 14429708439) (lf 3391859) (lf 7674737328758622568468) (lf 14429708439)) (node (lf 134702859460773) (lf 954873085252239432) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916741) (lf 1008900885134966814) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 1112511167039520838) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326799) (lf 878287699444989976) (lf 107763145932836) (lf 122606352326799)) (node (lf 68723570860061) (lf 1117019164512288870) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386005) (lf 1135043457082949752) (lf 16980386005) (lf 16980386005)) (node (lf 1153061708849987774) (lf 8707583853505326350344) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1409359877) (lf 3162395) (lf 882802293383659568) (lf 1409359877)) (node (lf 11745435815) (lf 878300894658461736) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 102266661453876) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13134604253569890156580) (lf 891787500996575240) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 96217938911367) (lf 3260747) (lf 7305757407988951777294) (lf 96217938911367)) (node (lf 104465417232526) (lf 1026919680415924276) (lf 104465417232526) (lf 104465417232526)) (node (lf 6376005711) (lf 837764099160358940) (lf 6376005711) (lf 6376005711)) (node (lf 70926084186161) (lf 12013699092) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10805780631) (lf 3416479) (lf 7231862355198526914592) (lf 10805780631)) (node (lf 1466535) (lf 963886877818667092) (lf 1466535) (lf 1466535)) (node (lf 12618104422856248573974) (lf 9150368779262130241576) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693423836756623416) (lf 15839158380) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 53328528777241) (lf 963853892469833752) (lf 7231970450385677025328) (lf 53328528777241)) (node (lf 139100906021021) (lf 85772107743256) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701855) (lf 8855446057362144362542) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889525345) (lf 8707655911099364409352) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1105927) (lf 3375401) (lf 999907978323411014) (lf 1105927)) (node (lf 10920724719606218145800) (lf 1144006673658003496) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953940559313576148996) (lf 117660629778496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 98417297686564) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004497941) (lf 3490135) (lf 6936696429023057936404) (lf 29139004497941)) (node (lf 106114751783081) (lf 954870335869190202) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712209) (lf 9150422815860589019164) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 846775147242684452) (lf 2056437) (lf 2056437))) (node (node (lf 1270046982769180690) (lf 10603749406) (lf 103364830920736) (lf 1270046982769180690)) (node (lf 8120705081) (lf 1008923973604081750) (lf 8120705081) (lf 8120705081)) (node (lf 14430052505) (lf 1026916384095633454) (lf 14430052505) (lf 14430052505)) (node (lf 17114816731) (lf 1062926487001071624) (lf 17114816731) (lf 17114816731))) (node (node (lf 123708011454621) (lf 711654507528044572) (lf 129754184122416) (lf 123708011454621)) (node (lf 9298023808193998979228) (lf 109961632350236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918370892693662) (lf 8855337980866691924032) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358772929) (lf 114358336749576) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 6493920524759159963662) (lf 7305658333200028598407)) (node (lf 19998916642) (lf 125357413204068) (lf 19998916642) (lf 19998916642)) (node (lf 8486430125394151096454) (lf 131955757547606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 200119438647396) (lf 1146931) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 7822122132367603810436) (lf 3408231) (lf 9445471637450629873684) (lf 7822122132367603810436)) (node (lf 417827) (lf 963875882702389312) (lf 417827) (lf 417827)) (node (lf 6107586579) (lf 9150593952646429409308) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 12013928496) (lf 8121131109) (lf 8121131109))) (node (node (lf 10537312397) (lf 14362435670) (lf 122056528871456) (lf 10537312397)) (node (lf 4228358203) (lf 1080987065200279648) (lf 4228358203) (lf 4228358203)) (node (lf 1117015867253129368) (lf 1135012670757371968) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249050869) (lf 6936642379230459625480) (lf 17249050869) (lf 17249050869))) (node (node (lf 1017911383462019235) (lf 1026906486276390940) (lf 8191291225207982391364) (lf 1017911383462019235)) (node (lf 12819325087) (lf 131951999451166) (lf 12819325087) (lf 12819325087)) (node (lf 15101321377) (lf 9371972920119112007752) (lf 15101321377) (lf 15101321377)) (node (lf 3195139) (lf 936826797214531598) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3260687) (lf 999887087602483232) (lf 1138823)) (node (lf 6641602578041397330052) (lf 1026907585788018718) (lf 129756331606096) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 15302230116) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 666607515064238088) (lf 15504007331) (lf 15504007331))) (node (node (lf 900812294652502148) (lf 3178821) (lf 7305649321597894688782) (lf 900812294652502148)) (node (lf 401455) (lf 1135014320159031342) (lf 401455) (lf 401455)) (node (lf 1695939) (lf 6862900449926877265948) (lf 1695939) (lf 1695939)) (node (lf 1648386740367179854) (lf 936847138313863182) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 18143619768341) (lf 3252619) (lf 9445624759837960749076) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 1008916280780783688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745093) (lf 8412580075608140677150) (lf 1745093) (lf 1745093)) (node (lf 991351) (lf 16577511494) (lf 991351) (lf 991351))) (node (node (lf 999887088878010510) (lf 94568201674776) (lf 8191246171619522560036) (lf 999887088878010510)) (node (lf 68723570810909) (lf 1144040762276560998) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553499271380) (lf 7084360467899201519662) (lf 138553499271380) (lf 138553499271380)) (node (lf 70927023841393) (lf 7231862342004387381256) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630683653) (lf 3293467) (lf 11812306992) (lf 4630683653)) (node (lf 15503515811) (lf 900827139132686376) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 131953475846196) (lf 1597507) (lf 1597507)) (node (lf 134706081079493) (lf 999873890375589896) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 927837191354310794) (lf 3211601) (lf 107761669537806) (lf 927837191354310794)) (node (lf 35737416622121) (lf 1080971125033140276) (lf 35737416622121) (lf 35737416622121)) (node (lf 647239) (lf 1135001674567352348) (lf 647239) (lf 647239)) (node (lf 141303419347121) (lf 891811143248035872) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805780629) (lf 3383707) (lf 90170691190816) (lf 10805780629)) (node (lf 2023615) (lf 1026937272601968724) (lf 2023615) (lf 2023615)) (node (lf 14967038103) (lf 9297969753449839362088) (lf 14967038103) (lf 14967038103)) (node (lf 1153058410315284664) (lf 1153057310131617900) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756950164884652056) (lf 1026927927625547800) (lf 8191237171017337569328) (lf 10625756950164884652056)) (node (lf 106115557073053) (lf 95667712540696) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825364418591) (lf 9298194936729743179822) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926621089857) (lf 103363220307976) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1543626759) (lf 3162411) (lf 999913475881549904) (lf 1543626759)) (node (lf 101716705222821) (lf 107214464712756) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276696404162) (lf 131954281152576) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135255434215590) (lf 103366106644540) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 83417800140907063963435012) (lf 3277151) (lf 8191075026037589147668) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 1026927929907249210) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271052884099144) (lf 9298023790048298139676) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056439) (lf 999889283538378788) (lf 2056439) (lf 2056439))) (node (node (lf 1270064576834289682) (lf 1409163) (lf 8191237162221244547104) (lf 1270064576834289682)) (node (lf 12953526453) (lf 1035945571368353878) (lf 12953526453) (lf 12953526453)) (node (lf 15101239449) (lf 1008905284121002036) (lf 15101239449) (lf 15101239449)) (node (lf 9372081034554964132026) (lf 6051171642093026263048) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8265006124671624773784) (lf 783712106397941788) (lf 8191246184813662093372) (lf 8265006124671624773784)) (node (lf 4362592287) (lf 131951865233436) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 9150593972437638709312) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224686273) (lf 8707863076682223829000) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 8191020979543525720078) (lf 9740061028098481635332)) (node (lf 130304007577765) (lf 136350985707640) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 138553498501216) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639781) (lf 129751768203315) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957885309060) (lf 3244397) (lf 8191147083631627206676) (lf 7822230220957885309060)) (node (lf 1466531) (lf 1026927930309902400) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 9150611967044938924060) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 999902483382517820) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 15301959780) (lf 7231916400593078714404) (lf 1302559)) (node (lf 1007675) (lf 1117015865977405536) (lf 1007675) (lf 1007675)) (node (lf 8255168603) (lf 1008923975818674262) (lf 8255168603) (lf 8255168603)) (node (lf 139104664527037) (lf 8191020976244990836744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894308389) (lf 1116978478823964700) (lf 122058944790596) (lf 55528894308389)) (node (lf 17114325151) (lf 11544100904) (lf 17114325151) (lf 17114325151)) (node (lf 2105569) (lf 9372026971011221946454) (lf 2105569) (lf 2105569)) (node (lf 3318163) (lf 1152999579328708622) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p39613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac4ad83030e4e009c07d85711416252a58ac93710ed282e015852f094a007c23a832f065a0d341798725020e282c58a8af300fa288c54a812d105e202c43f832907c20f6c1ef8b5315aa28542e58ab18eb21e5254ac331065a028c0d481af033a2852511c22f0cc62d0a505c0db259a25ba4dbc80b10fe0ca2328c72712b6009c00f8017152a1cfc1b883650ca215742a8856701f62cdc55889b71632026c96846518e4e2a5439f836b065a19442aa8a228ca31c9c54a873f0ca20dc41b5832d12b6007c00b809b1416152c511485b9132249c42d4a0b8e4e1cfc1b28371004e005c07d8a0b15662cec4dc92d11639282e393873f06e215c41b2836b06620cb405192cf164a2a944d187af020a2b249588a0a964b005c01387270e7e0d941b880fb06d62c9457989ab15de4b4606d92cc964b005c01387270e7e0d941b880fb06620cb405187af164a04149688a1525622d4a968c10501b64b449668b32a5a31d343ca85cd259a284a967c4ad0b3d3ae65a787bb15e52d5e56287bb15492a5625687090e1a1c3c54a8b5715612a563868709095a2a545abc5510b3d26ce4d98b3f162a07fc03e8fa6952b1c34384895b095a167c3858b5b03fe1c3459b80290e1e005c1128027003e15ac2b380fb136e026c58c80db00fa3dca328c727065a0dac328854b0aba288e57b8b570f761ebc5b492a316d91946511836b065a1c9c3288b3715e6154459d87bb0f5e2d3c9518b5294470d941b5832d0e4e2a94558855115661eec3d78ac513834a8c5644651804e005c1b2837101f6194459280db1d7119461b5832f065a256c05189c115ee288c328822d05762a424e0c95b164a036c013801706ca0dc407d836b003e155404d92cf12b627041978727152a2d7e372865e95a31eec3d78aeb0ea62eca4e0cad1004e005c1b2837101f60cc419680a325a6069c4e04a95865a0cac1c4855112b62c9406d870706920cbc0518b5f15d62b6c328822d05762a52575c2f30f5e06ec5758129071a20cc187880710f52d7e19687270f252c961b8836b065a1c9c4d589b70aa22b664dc89cd0f5e4a8c4e84ad1804e005c1b2837101f60dac196832b045e4b443288ad114470cb41958ad907121d643a98b6d0f462da24e0c01f002e27045af8a2301b6155404d8b2500fa4b0a969c027002e0d941b880fb003e4b4c4e08b5f01b6155404d92cd16494b4e013801706ca0dc407d836b065a0cac11792d10ca24b4c568c55115a2269c4e6875307112b4606d8ad0a5a70cc4196832b095a12940518ad907121d642e785d90bee0672568c371065a0cac00f80170aaa154404d92cd163a2b443d783890eb22cca968c37106d6007c00b8af71356155406d809b259f2bbc966c07d1f01194638382f306e21cec1b583490056005c1ed838d065221fc4058875061e0c3406d81f903fe26dc4cf89bd0aaa154423089cd0d16194292bd257246d4b2e1218662a5931c2439f410b87e61d340858794a58f1ba41a352c58e9a1bc2085c4ad094a028c0158029003e005c2e8810b039a067244bc7192555104e44b8412a587028c7ad81911efd4b0639483fd0f2d4afe0a3809aa57b11fc71a52bba5761f0c3db8b0ca5772be43dc8b80a5732c243e18b7ca56f1eec5bb52b5900e20ca959cfa308fe3e7a958c5cd034d0e1617e8384a55f0bf439487590de129d653a81ff14b94ab617d831ca5570bec19049cd937227343dd89aaa5532d6c2288b36a54f050c04d43858eb20e1247ac8f5127e215a952c93f11a14a8e3a68792856f3d447a6847f1e9d0ad615a833b056d3506300813f02da079269ec8a510572434415431b85f60c6a658ccb11a7a0e4c6a052a185fa1d4c1c3529f8dca192294ec2fd0701192e395823f0c3e197a21ec64b0db2194221cc43d065a10e26a3cd4b1a8a1e9c6a3529b9bc638143df8e089c17379470587a31c194a660b8804f014d4a5e3eb83f30f294a561b6826ea5270134938529182d610b6050804b014d10862168421068d4a3e29e847481530284145804d01514a3647f88a3923e228a945c36704de4a2619d8434a50f1c9429b5285809605dc0535283809e118a23bc44908ed4a06050804f015149fe5d78b7d0f5e2c2293ec36706da078a93dc27d015149e611d866284d709ac19782708217043408585d1095a00ca05ec0a3017949de12186190cbd49d605180bb017a026404b811707f60db4919527381421324224807108ea00cc27480a7247a02ec08883fb0b92072c0d05271814202a2937c92f10bd49b6220862f08ad219e220862f0082115a3ffc7ff10cd49ae36084eca4d301042208457040a499e453885391c2214a430c93110c1499615080b0a4c702c491fd23f10c14986020824d0902497e02e8082a4bb0a7c139525b86da09a292cc53324af1b4c4699255926e245a455c92f1155494e4268931101d49463568672a49f0ca443a924d927e21fa925c2610131492603180b0a46b0ffc3a69234a48f24bc40c5245826a0d1a921c92f106d490641c923f9262206a427c91f109d48f626680bca477128c27452398dfe1daa474c8eb11d148de2788532a46b1ca42e587cb0f2948ce395823b068d0e161fc838884330fe43ac83848417082c10c8032a4631ca4917c2430cc948b611d865ea457184c31a522980e611ea109c207042600ca398c71f0e61) (ReplayFast.packedGroup 6 0x29745c289a303c529760508029002e1f044fa8a650e2a1c443be8225052d26ae1e183cb15cd267e95a892a86470bec19141fd86fe148c28f852103fa26ac0b98abb133e07924eec7a70f522be24cfc38b06fe1c7c1de83c113ba29744cf80d705e60d4437d8948937b0bf44de4a758e9a1e124d5c9ab12f5095e12b8735143721744898928935712b43de87b30f4e27d44fe89ab02c2169450d895f145f0b844c24a1ba54200a400b89b90e9a1e144e28a2f133e298453d8a5d043e035c1c9868514ea43a24e2c0a10052005c147868b044926e60508ba9138a2a1a4d5c9ab137127f617d835f063d27d65758ac4937302844dc859d13fa27744e2c689052926e60508029002e2a0c5d2828f052a1a1c11249ab9566167454182e1174907f625680a103fa05f42d292a1143626e43de8aeb087227d44e289ab156727f417089dc938b267c17089c493eb29741708abc937302840be8ab3137227d456d80d70726401a50dd2a1014205f405182fb063e0cb4198835f033a286c575c7bd0f4e1f045888a65160a1d34552c6890f0929263428784943727d456d814f143526ae0db80d7014240020fec505157616743c181fd14921f0451d83c1145d07f61c5871f06b62bac0fe8ab3137227d417986fb01ae2526187883190ee200c491873483fb0d6c3b08029002e1ef43d387c110620f044ee899f1292297410f81b701ae434c86c90e303fa07fc33a928d08b520c61c580a3154a299458889ab13ce0bcc37d83b501ae06dc566830f10ee053c4018a0f10620ffc0ce810102512bae1de83c715cf29943e08a70957712b42d28ad1077e2aea56ccb1512452b465628b810f6a2be2562c7b30f822c3255dca710f662a0a55bc10d15530ffc0ce4a958a4603f20d1c3f10339067e0cf833d0345042e394810a93470ffc4d14a0b96fa12b4252835f086e0fcc1f88baf0baa289c2db81b106f2455244dc8091135274600b801f013127362fe85a0938317f42cf49bd87da0e024d1c0a3022e4ac239dc35f0e360bec39d437f86fe262239dc3bd0a460c7a328c09509310dfe4ad84a50056007c00b87270ca214bc1bf86110e7615842b2870d08ea2aa44d1809b0e7e01f41978b250cc62aea39dc37f0ca2256c39d861115661c9c4de873f065a0dac5528b570f5e27024dec7270dae1c245ab8ac50f422b244d9c3f30f251cee3088aad0a5e1294015801f002e15ac2b3809b08ea11844d18aa900fa2c9455d89af0e762ada4d7c7270e164b4c197873e8e7711447e346118e4e1c3c1b2873e86ff1c9c4ad802b0052009c00f801706060dfc39f870b0e1a119c11289cd0ad6159c07d809b136618444de92d1164118460ff86110e7626ba4e6c72706fe1cfc384870d259d1cee06d90f28c2311448cb437f92b60d3418186510e4a14bc39384ad094a028c0138017065a0cc41b5873b06e2282c2b3856101f627341bf8af315f226ac06d81070c222c44967874d0f2a16ac2e89237033a23440d4880b105e04a2308c52f095a12943c385b30b9e44a21bfc52f0056009c2568503002e0c0c07d8331065a0cac3928ad9020e274459d84f10e0e036c1bf86e50c222b6c3a992af17021e8c5c246118e0e0d34179872501460e34187908110ea202c46892370b5606440d38a1a86ff0d3417983890de22b6c308838d061e21d41bf89159016245436949d1820e0cc4197832d06560d34392852f03761ebc4e88a9507122b4458c8b5295a306ec08387250e0e036c0948aeb105e1e5440585ab11a248da54ac1070e4a1b9454a866109e2036c23481290a6a288e952882e93a31ebc0158027095a140c1a689d10dca2a5438380db14464abc5684a959d721d345a94a238f7606ec1a682f30e0e036c0948aeb105e1d344058b9915ce21fc1178b5e93a31294015801f08f61ebc01384ad0a060d34257802907121bc431089d10ba21e5458e49d18f7601e4051819d131a12944e887850c721a14276849893a312b454a49cd8ca214bc0158027095a282c2b085030ace0dc439d836b06620cb4195895b069a1c9c25784a5014600a400f8afd08f62d0c51189cd13721f0c3d789c513a21d3437887950c421744342819d0f0a2a560b985a094470cbc196832b069a0bcc3928107166e2cec5118a951d721ebc0968b53105e1d34405838910fe2b545afc3db06512d0e57989ab166f13c438380db020e04ac597c83110062c06465850e95fb282c2b0856706e21cec1b5832f12b60c0c328872716022bf42478662963b2d4c38380db15d52c06014801725a61864244864d0c8e087c345868725762e9495b8b0495fb14bc0138017060603ec198832d0052089457e8ad916022c66197832d16be1e4a580c4ad094a028c2e781a716321ebc59d8b0114352c665a98a2b1603036c9614afd804e005c18180fb15e626ac57e80db03fe3dca505c37106d60cbc19683030ca214bc393895b094a00ac014801f002e026c23a8a0b0aba2c6458e807d164a2cbc58092d3044a2cdc57e4b2f80fa129400f802b08ea0cc4197832d095a028c59785cf034e2d0c9698b730f5e2e72969c6190cc12d0e1818029002e08940518f6b1fba3e9c0c881ff143d2cde0ff8fa6965f0cbc196866316e61eec9518b98964b11ac7e84b1d95de2c743dd87af165e4a8c5994b1995b226aa505c6510a5e007c00b83710136)) (q (ReplayFast.packedGroup 6 0x14441b382e3087210d419d880b03a615e49458269092e1b3c3428689044d202e25685a08a23144493f41ab8b3a06aa39fc33b04d107564d187bd0f4e2ea20d5c713254204040d581d513121ca439f41d58202075493f88078e4e1cfe1b7873e83ab04041b381d510071c9c39f41d586ce2df457189ff175e1eac5d082e3086a0fc40a78a268357040438981d5014206ac3a6877110062e143d28b7705c60a54538480381421ef43d38ba905c60a5454341ab8e2607540808785100606ac3de87a717520b8c4dc41ab970a1e940d548038e5226ca1bfca7b061f1ef44bd41d58a221d343c289f515f21efc0d5cb770d1229c2085c0f30b4104061bf81010e76200a080c37f10060c3c0ea81010356042c3d3880707822a1a404cac511a1042e1b483f302160f0c21b410b895a042a403c369087210dc1f989aa900b094c194924d10ad0c3e1878803820225ea187c37f061e1cee3e0896a8a2327745174297959203745a9410b852e042a187c1ab03aa04041bf830f021627f2187c1ab03a6040425682978a9a16820eac37f02022b444e283f303560da425685a503a62aec21b410183560dfc08081d5052e166c050817d15660efc4af42978aa6157c06880ed052e1be437d8aac852f144438f829714822b5452242978a22259438f82f3061e0a5c1c58948852f0bcc38f859b052e20c418842978e3e07e40ff8ad501422da45378b5b0f620a5c3438b62861f0bcc38f80a10e6a248c4018877061e0c441c581f903fe29ac59f859b052e1a1c5414531901221f2288c35b06a228d2190c2f3061d04060d585530abe0dfc38f853113b227b44f8835b0df21cd4490880b11a204042d585f7246e265408489d4820325dc39d81ab0abe14c44f6855313e213c41bf86f913b20d6c38f856913d61cd4491880311961444490880b11a22634080813f134e201c501832108d61e744fc8a050e560fcc3cb41018aa627c42af89ed020220124bbc37f0a6227641ad81ab0abe27b437c871f0ad227ac39a8921101623442a989f102920da44d383208203040409b810d246e27540c38afc900b15a44f58553094a007c0158475100a25da4c6c1ab0ad227424bbc14d2586073c4ea480580f21204242814d0c16445a298c1ab06fe14c42fb81d9156625ac3d4895b132114c639d81ab0aa615a42af837f161a201429885fd125225dc00b802b08c225cc4b7887f82121c7c05186f909e2143c464880b11a214d44c6887e925306b44b5453183560dfc2af85690aa624a40a18017005611844cc85f5140e25542e58a190a622bdc3d48b6c94332d4c3d48af2940f281c51d85cb0f52295a298c5ab094a007c015847512aa172c2988b330f522bba298c35b09e21be438f80a10e6a2484491880b1006234446585310a22120415b49998146067c50787a91456256e394899892531c7c0518928900b1cec0d585530abe0dfc38f80a3100a24a62f6819f12b60d6c42e8a150df21cd44918937143213c4580485d81422bf40c3900e900b06ac1b48b0d0abe005c01380fd077a26f421b83f1100a28e40a78a06900b009c00b81ab0abe03f417d83690e2a0ef418e81f9086e0fbc21c82bd0e76154c1bf897306b61c7c37c8735124624a4401880511962174287825309e208b45484b0d8356157c575c4ad0b4d2b5627887350a1e2af64918a13926e232a39dc1ab0e76253a4d3c4f10e3e201c23589f90e5626544ea8109246e16ac2df8a0513331d343c849958146067c08685cb033a28141f887a913cd26360848191246d21fe848847f2119201e05185350a6204242d5819f13a91cee2af8017005615a42308553094a007c23a80a3014218042fe85ed033e058c7f5901b2032407c80e819108fe284a190ca030f6a279a0d5c321035626420fec99f025506ae1bf81ab0f3a26320d5c94b03fa21fc2cd837f0e3e0d7439d8833035606a40e889650df6253c4aa80d7020a201c09441ab90fe1cec41981fd0b36028c4a785ed033e259406b81ab12a91cee0fe859b004e005c07a887f03fa009c00b859b0e7603da0d5c1ab15f920ce17d83bd06be1c5418f48079066201c495873490ff25ac190837f0f522642190c1fd06fe0c8455e43d981b22bf2190c60107b21bcc37b86f90df61d343948027002e17b42cd85970f2a03dc59f8aad065a0cd4190821b14d50f665738a650e9a1ca401380170bda166c2cb879501ee0f641fc83fd15d621fc4cc89a7029e265243fc87f141e28544ea81b501b2438243fc87f035e06ac4f3487f95fa21fc4f180d915a921fe08282f5029e0d6c38f89df045a21fa57ec0a320e6064486f4aeb9472281c0a789d895cf1d3439485ed252d2b1649f8920957b1ca40fe8abd07e617b43cb425786b61c7c12b4abd86fe2ace4c687b512d52a96489885c95072d3c3d88b4694cb028c2e5819e94bb0bf43ac838890ff0ca443f880b12421cd2517cb110f822e1244cc899124b249c49249c5938a2e143ce8b80938b1ecc3d38bb293472ddc3d28b8483fb0dfc2568027002e07f42d089a302f205b44e280fa93fb25ec3d38990938b12b42cf8715138a277452e8a7115f22e143df874d154a2dda4e2c43906be10dc1f9897b13571ef43d38ba905c22a1a4d1c37f0e5e07f42b984ad0b3e168405089ab02fa268c4bd87bd12be028451782950efa27f44e249a393ba) (q (ReplayFast.packedGroup 6 0x2840b88a4495f3048c39b8af7837a2bce41b892f108529165228a149323161c4c84aef80ca010c04c4ae78bfe1692571c1c515b7231c424c895109102fe05180be95ab101c0e0494b8b4a252c2cf4ad194de130c9044acd853e0b2a4fac9f523c12a4606380de94cb181427449f5952229944fa4ac99fa209348d04a6581420af40b88a64958b12e49054ab1823a03da4fac9f5098e3fd2548ca9102ca2ac21c1c75307052b062588abb889a1bc2559c043014d2a4655889f515220a748624a91880e2a42558c9f5098e423a445c93111152ab61b4843295230de451cca390746217c4978888885f10bc0f14a7fa4de23ea4fac9f514fe065c543c4c3241d1cde24d87369507183c2764a7fa0b227d42598a2694af04ec04b4a19852a30824fac9f51432130c8ef4a1994ae028c15e8a1902c229960538a45815601341484a1993ea29140bf8a650986286253dc60309d9282e03280bc93eb295c4fa81611416454c2168163220d282e4fa816522d127d68f08a45033627d420382bd253a0de46218c4b189e1f7c21c49f5948a05fc24d89f5141529168b48407014612cc05f829b059621b4498888b1489295e52b904502ca406a52bca572089223e486888e94af406c203905b14ae19d2538c51f0b4129be25b920e908f24344234a3b853628ec1658a6b90be24bc4354a65893627d64fa88fa94af2404486888f148929260b28a4586f20e8a520c8f9124e250a513c0a3144d28ee14d8a3986f209d251ac5870ba928be3898784943f028450f4a2b8146287a513c0bb002a285250fc0650175286633a9210942b028c507c171014d282e33a916a940f21c44624a058e5a1ca42ec4a038e5a1ca42e749fd866e1bb432f49f982e607924fbc303044920f6486883c8b47148c0bc85a293eb24bc41b89f186f2056a4f5c243056510be211842f068d279e18082ff0065277625b91fe93ab1d8433a47398e721bc2438c8e110e127460cb85d09393014c2958460938b064c0ca83469207238448145d780aa11922e9c5d70942174a4dcc4a3095617424d9c72907f22ac23cac7290f2926ae024849508c9269e1b7826e93470bec0768363063d0e0617e83809333020440cc819125e20324cac331065a069a4c8c5f30b4922ee45d849c9313171c45f49858c0216921c0c3f70701204648f881092ff14142cf493d958a24f24b9c81b12df24c447e40178f36005a4b2c5770ae21f3c4aac70d100d252e291817c927f0fcc3ea843a92530cbc21d48a186620cb40ce487f927e24f242ec5810322056239bc0c702b1198640d85c7926222821ecc5230b410c760a180968357036c19040298e3e1cda00bc0290c02171c0d58029002e13944b74017820206ac014887f002e17b4051819f0b36217200bc0290bda028c0cf89550052166c2e3831d004e005c4a7897312de15a407b83d91295171e18e81ab00520404051802b002e11f423086010bfa17b42cd819f10fe217433085c712a91986014859b0c02028c2f6819f020206ac2fe887f10ba234418e8989002e00ac23e84610cc227b44f384510f5227dc50286850e9a0e14367843d10fa0b7c10b83cc90bb21744a7487f85c610e43c186ce90bb24a44aa46618146067c00b802b08fa1184013885d142a114450f86610606037407e90e090bb2174228897290bb25cc4688989002e00ac23e8461004e217406880f701fa21fc2a983030cc24aa242ec85d01ba25fc330c685087a085c4b245c7a2be028c0c8908c86ff473c8e4847f23810c762cb8028847708ec33041ab8356261214bc027002e04fc07b41ab8052165c0d5802915ce04040d583670052166c25784a50056009c00f801711a20a5c17d8715077a20cc1bf831d01ee08442b4855303b21a3c23a8439086e1e1412c833f07e21b943308a870f4a171a14bc59b1322028c013801701fa18042f6819f132a1e9414b885d14552656051819f16962b0451380dd10b926464ff87a51409263619e814c86ff1c441b382fb077a085c18e41ab835600a408088d116121e941bf8b109293036c88948cb821213c429a437fa46a283c1c28acd0b36053c4f341ab805204043df81ab0e520dfc300838515c62994513859b1291171e00f84a508ee028c5958b9516ce289c235916903064312288c7290b8e1e5419e854483571eb43df810111a22eba014c101005206ac46888ca835700a40d58100861f051c04b41ab86ce26140d582718e4e4b220d5c30f131100a60d581010052005c288836705c60f041de86c70d9a1a141138271094a25de24b84e892d714f42e8473b828e077a288c73b0a21257e24b826e906314543784511820223444c441d587fa08dc15d41ab835618440ea8101106207540d5810105f60d8438a831d04220c7c950851105c610e421a83f102da2a1c4b5895f0f4e29c24b5cae30f4e2b6a4afca271293053c4ff41d5820206ac17d83610e2a0c7410b8211063e4a8425784ad0d1e1e14291874d0b420754076816d0c22232c5718a0b139106ae08081ab11a31c9c1bfc36f259106ae4c481010356232c1b381d507e610d416e837e9197232c5bb8ba10f822c12465d2b911961ef457c437f83560dfc53f48cb8f7e1f045bb487d8e22292243bc33b065a09ba0d5c1ab020220c640589890e771cec4bd480b86ce0fcc1718434835706ac0808029002e) (ReplayFast.packedGroup 6 0x4c4e220805d090220044548454a623011c0328261261f051c04a530d8b0222ec42081588a4b19a433385178a2e14943785245828a4912985c46f08aa22ac44f53098092149c9745307809603f2982c04d04fa0292981c62f03d619dc53f8272a60313f406752ff900222a297ec48912194bee31780c7088207ac24e88bb116620f442a88a302b2081406e845aa5f3044408a8032a5ef491c05752f5903602ba979c0b5247e09ca978c04f24fd4bbe12482c8a5db07ac13952eb8e2e1922974c49508c14b9e035803288e714f423952e5853a4b8c40d80b0a5c7218414e88b1002209ca970c1eb100222ea96fd2bb08ad251e14e9263128d4b760a3809ca5b7005405d52d9a5aa09ca96bceb901294b5643488baa5a7013c05352d180b24992967c43103c523de48388f6a51f0aa4139527b80a6119a93ac89b0da504d609a892ea46f243c350508f808e098404a4ba9883e423a580c0530a56119a568c059015d29be02c80b08183134403880c0928f0a7413a49378542492249ac19110ba001c057493185421a8a497c25d04ca0d1a493c4d100e202ea48fc00904e524762698b009237019493a4919896a2ea2465c7251195245e267928e9227028493d46598e46196222ac44108a91166220845888b7110422d44578882115a299c7250a6523ae39292368e671c7c39947358e3e1cd229ac7250a691e2e390878a88e3110c238430d85e60c32188c2f3062111be221846e87070bf41c1489d95a2225625a8a6e906b227441a4881924e2202400c8951001224e44a889290d322544344855912a2152420c8951081208e44a8822916324c445847f792621fda426c9311099235e47588d6919b23ac46648f1922623c2483c937122d23be49b893491c324dc477461791c2185a476c8e1128d224647088908ff3247c3fc48af923e22ba441c92f11051fd649787f491b724bc48348b9925e236a369c91d0da522de48d86d2916b2464369461791da185a24ec8b7093922ce45a849c916322cc24e488591721272441c8b109390ca644283289103220c19447fb91020ca2009c7fb00251fde3fb80129003200400947fd8ffa004a3fcc7f900251fd63fa8012a493130492452cb8092118a4d5c447135508ee395823aa5471ca495145d7888e175a95cc72b2595202e3ea880aa52f1ca494b52778e5649da93cc72b24f111ee224847a88e7112423940b9814602e2060c0a3018148a622492288f231ca43c8438985fa0e221c3c2fd070d1e6639487988f271ca43c945038896140a055c0a10155029605080a488c3111c23047978e521e5a067c301019d0c7e17d831ea45f1cac91746658e56199232ec72b0cb948b6395922c8cbf1cac32f46638e56198a23cc44908f111d622484748c431134310445f888e117a233c44708cd1196223846488c7111c23141f785fe07da05dc0a3017548f6051923c814f028405345458e5a15124fec44725711b8e37189fc9393111c4e452c9899a28aa942c7d911a104063cd8100a5070284942490d888e4a0a485c6a30b86242c46fc90d11bd4b0e2478096a577171c40752b980aa14a43228466a56f18045384ba18b162e82958c44909122722926c4cf12d5076e09d8b4b04ca09744e2924d03b54aa625085a0a5330ab41a3490f91c2243a93fc4470a3e119a92ac7890d45274626985870be62742926c9c50146107c16b834700da02e28efc049088e147c24a8460a11f10ac75c5007901e206c04080af023a05fc0ee4eb980ce01a41a34a0f8142283a402c3591009354e3b0857b0b3d315e9468672956702840b88ab2902f225440b4bb381424a625d7c52f023a15c25d4c48309bd027e8f285dd23c5027604e8015013d2e96223851f00aa1182114c3290da6495444042218452006c1104ba18b121bc25cec005160b002403f4ad1960a2b425ccc14b01292e5613a8b858ffe20fa5bbc4bf16ed221e194889d110d2dde5bb8536907324c441c4b8186ce10ca5bec943124a1cc25bbc6ad097248325b9c5f509d92db622584b096d3111c02a846296cf10448f5421985fa08625b1cafb16261e9c5854b5f8b0e16825adc07700652d5e1b381e496a71d5c3ca48d59aa635343d38d5490bf235442f4b4f87fa0aca5a5c065008a0252543c369150e05325a3c40716870de46214b3f98ca31643d38c609677148c2cf4b37908e06f2599c40705952cae0a381e291f3249c47c4873912a21ca592c15d001a09da590c4f90de12c7608e80de87b317b41ec4917922e1b4a58cc02304452c46011821e961b059456a4537897e14da582c4bd24352bf601284b091fb23f449888be8a6f14dc8f04827901e02264988826810f02240008086950f0cf421945378a6e2a1a562c51f0b3d14de29b8ac495f305f42d24ac5898e4312414c91f105128ee41d89f5818e05724a5c92511cd20de41b88d5925e227a29bc4b3158a17bc2c389f50ec2167c4a584e9160205fc2d2817715fa058429b916b223a101c57c8fd31476282a29bc4b3158a17bc2c389f50ec2167c27484ed057a1d9458284070b56135c2a485610ac6173c36387d518c22f1462c8c570e3e1794083853711ce249c46a4b09846e0aca582c4b315fa45a2580c5490ba1252e2598ac513ea1d842f785870b3e252c57ec5870bde065c2e8854914c9252e4fa8ac50bde1d842c3894a948b)))) (q (q (ReplayFast.packedGroup 6 0x18c26080b49ba70e7c1c98dd2a977262426f54b9807e1152a5bc4df007e51da9ecc6fb27b124ee298893aa96b12d426f4faf80c601647d754b380b2020aa58c05101e9505e35c94508a6f0b2c29b8871282d52be06394aaa95b0b2ca0a92489a473744670814f1a4552ae9af94a9a4822172a01c05101f203dc17d9402a94f3ae404d54a58972220aa51c6b909c152860bf852f0b89527e0bf85d0a93b010c04b549b8b02220aa4cc54b08e9525e2ed85a8a92b018c238549387f60aca9dac16327694eee15093ba822b04540868096a923025c04c823724b5523e04b8099046e4eaaa46c0432791522e26684e8a9131e242e1548782f6521614080aaa9070db4136548180c611baa3fc60d08520792a3ec379117621a413a547b917a1372a3cc05d08dd51de4c48454a6fb048c0b180c701c22094923924326f922d655288b4a8eb08bc12a54738c22087aa38c07d04ad216e11b82688ea300cc4f3823d068d105e42d84168e9f1d3c3a884b0a8df00540118226a8db065405f546b853e09d2a34c47f09b9519e0b885a0a8cb181427654638df61cd2a30c1d7077610daa2fc07109a202f2a2ec6ff06aa0e6c0d5545b80d611d42a98096933f1be4094899f0e6510563d183e1082951661ef8414a8af0f244d1545581b604a244cc7b506ae1ccc44c8414a8a71ae448c54518976137ca1580b0a89f1d343ca540583221604a0280aea89b2e843b8859ea837506c48c544b87fe1e62a24c5ff2841511e2d085a90af61d8444188fb0ce9244e0268912a88b128ca21c9b90b9e0ffc3c9544183de08cc1394859954a21e231ac25310b218d2a1fc19703c550662c39418a87b12ac347485991c22162a1dc04b02ee02929b6c03726d950e628a852126ad50dea1184dca86b05c49b14137829204dc1a352f7a5ee20329aac6950d1e1d3c9aa543389a6065c05d54318dd619aaa17c1eb0fed509e8239283284d50b697b88bca857208c4635429910622f2a13c499208e013c23e91e123723efc884844300ba00dc5d9915726da203c489918f03d6031c3fb461f818e187aa12c183015d215642a8904a847205c46354218ef2167aa0fc1eb018e1fd2a0ec1eb0405506e45788c0a833134c2e85417918a137a986c0c726195056923886aa82717c42d25411898a0634059540f853a491c937891f27b55036020885f24d9502e10d80f8a81313044a354078b8e1152a02c8231175198601d84c109022b443308456a7d71c649f5540381960d1a91bd237110950060048082a7ff4c540ae5261890200ec93053dd853e4f729fec14316954fee9f993b0a7bb22ec420886927b9499e9338202a7f312fc45853f7a5324fd60cc80baa4c3498431792dea7bb4f740ac53f3920622129f8c0410c5e116a9f7c063098202ba9f6c54108e90f662c3817707b14fae10d92aca7d3287c1fd8a0aa7cf134c0cd8a1ea7cb0a8405953e3891e4f86268806b08ee246c23a53df80d611242478916a7bb003413953db898e49929ecc3510e654f5e1549248a7ab0d0415953d38b0e14f49e884b10c3a11ea9e8c53d0cbe11ea9e7c5a50b421c4c3a786f0a79b031c9c753cb8552498e931928ea7930a1493853c785524bca9e2c6390c7e1bc29e1c81b278325bc92853bfa51e48fc92453bd87ce08cc32a8228a777060c26380b327731a849dbc90f10414df602c937ca76b00dc02c936d101e203441c924726f94ece0c18ad0a5eb147c24484608c3f110c03181830fee4bd20fbc23f0c3e07da9d8c62f24a14eb60329299125e4eb29d7c5ed0b3d4eb60a08b4aa757052c09c8346973324bc5cc53a98b0e17b42d085a50a421454560c77126ae2b029d3c5810986220a94cc0bb253202f29d2c363063d4e8e28e9356a743050c9cfc065211d4e762c385ed0b414e6e0cc819b068d4a661fd9298a733011c032924aa72f161c2cf53958186003407e830304094e4e1078032a7230cb40d0538f830e4e362c08158a71717fc2cf53898b06161428788b7919a22da469c4f10a66143c50988d2a70f2bcc0df5385804608929c1d23f01654a9e02292a6a703011c04b537f80ea0d1a9bcc4c526f14df60c18737015d4dee06380e0a6f306340575377808a148c0a180f6a6eb14e428153738d3219ca9b8c77d0a5a169a9a1d3430de14dbe02c8080a6db048c0404837906e11529b5c29d25d94da602180a68ffb1ffc3fe536785164d9602680a4a6c70a14055536186ce09a29afc4c5032202ca104c20900654d760cb84d314554d6e30385a4a6b3051c84753578cd24d5633386f0a6a71afc3bc8690a51f07ac947535197421bc433484b0a69f188c22b534d916223729a5c68f0d261de436653498a76140a9a3c56503c94ce62629338a68b14ec9a1c0cd0a052da6016822281ff190c5b440f981fe006407c53418ee21bc222ec6390c7e11745d085a70cfe12c299fc68d267b1df45b6c77117422db4378533b87ea0e0a99cc191015d49fe02a864324fd4cde3ff882ca66b125404b533380ca071c0ca8193266324bc04a532f8ef21a32996c28525014cae2ca85870b16164c3cc87eea65301543218466a64f1fcc3f8874d0f314c961fc87590f314c8e30c865ea64318d447888b4a63f131c537c2a914dd4c76251868ea637271405d80bf00da0abc1a35319817601b41a35317898e4b4298ac83d0939) (q (ReplayFast.packedGroup 6 0x218ab1bc059200d58d60748032ac3712dcb0d563380b24de2b18c5fd09d958be48a89330ed52aee2258abaaaf74f540d05273a4e21334245957b24e6249c275823d07f60b5415953cd82c64f324dcc44909a2161c2f6853d096226e42e7859f03364a8ab16c28b0d254dee091816326f558aeaa78918ac5300e41269580ac4f132424384eaac4b1244486562380fe080e0048202ac43188c928561f8972587635584dea4cf499c22b536b849a016401c936b0105586e2ef84dca9031204a405619809e147c230561789222722b0ac4c5015d4dae407886126d5584e26584ecab5b132cad6548f80ca4b24a47957eabf3031cae5533b839a544a1dac3b526752b66afc8ad927b14ffe1bc93feac2314fc2e8515583224552b07c7470ed50c863828320ac1b16d4097560b8e3603cc9d2560986ba53cab03c35b005158164928028ac070ebc95056018aca03d2affc107025157f637a8732abf71c0419055f98df60c32afbc35f2beb1c5495655f381da05f2af8c379211557be0b995dcabdb098411155eb8f4657a63a1878aabcf49bc13a55e58e661dac4778922a707131c9c1928eab47131cad155e3a8564d7aaf0c98909c1577e3b8956e91331bd444c55dd8ef616923a5c74b0f1522061b08719042e4aaa02fc05f00c22202aedc3f1086d105e1a9841704a557661b2831eabaf0d9438792acabab21fc42b55d387ea4a72ae8c7830d21573e0f592689167228c459497b92fa25ec019548f87f6523aae6c5230ae10c76022831c91c7208c47155cb8322217492094bcab930efc21c55c78166505416555c585920d4c16555c383d64972ae0c7810de156fe2c384cb2b7556f60388032ab7717bc2ea55b3a62e0a84ad955b9a4ca533e92394cea9fb1314a7e55b7853a56d693295b3a82a0b221d1c04d074556c614e82c895c7048c5714d53809a0a1c93843a3850e02920aec0c7011220e444580e102ba0e8c2828d52ab5f508c271558180ba120cac055ad8bf613a2ac0d581123156a626995a8ab571f7c0f255a9832e289aad3c36306355696462890f0d3d11ce2678472ab47564c05855a18a7a54baacfc06526d2071c05c559d818e022441c888b01be566e0ab81af074156662d3855b0b49565ea1484da8313017c0c480aeab2b050c04e52f7a5ee020258cc0151631564e410890f0d455646011864b08ed563e25f8470ab1b1a84ac5c86912215626264848d2b0f01ac23b55858c321972aa1c4c92a85209e042882701bd560e25d805909be5606a118082aaff019491e557d808649c2abdc07124790976032826504ba271405c49f9884a27e2abcc83f2aef1ffc13b557586c20c6aab9c16f014955c612d81f3043d55be320863b0de1242e05d80bd02fe0a6c485556d89a602eaab5c1cb124d55a625b84e093330aa44cc55678852109436643e385ea0f8c4435565845e558e3098658aac3062c568555f89721aac270549f8982527aaaec7830c0a05cc34985a50c8218ec5d0555b8c162caaaacc4b909bd555e4a1878a862f088c11081f5062e1bc2aaac379093a221441e87ff164949b6020926d114e1ffc481862f03d649a413b867706060dd43b083d4aaa70a340555539880e0b3aa87c5f52a1d516e24b80430992516ca9c52e980864ba2aa8c6b909c2553e47e8672aa9b00ec2428454aa97282c9f4948ea93f22ac9238063290202bc297949eaa9317f42735547895619f42d35545899217f4aa1c48b09d111c602e8470aa8317bc274553f914e240c338553d8c1213baa9dd24f28b954e624684e8aa6f065c49349178892122448b545580e223ae22489168a27161ca24450d8a261b442864325869e5152097c10911d5049e0978325024d4dfe039937eaa6b1324265854486f70dec1145533925a1cd2a98d21f08fe4852a97c587099e173aa96c04f08cd54ae02c84bb286f50dc0405529892e050c2bc552780ba12040405525897e11baa91c2532a43286c39a450f89e2143aa8fc3f103420cc421b551d8d76138aa8dc05909762b4440c94e0aa33184c114551780e2134423a5515890a3f8aa89c369086d544624284dca70b00549c2550f899613a2a86c4b90d66137a4c6c369131a10daa85cad9062154263009466aa0f060c0ab55058a5e540e2609480aa0312ec26e54ff818e2172a7ec19115a12f765eb8bd908a22f72a7dc59b18cd53e60b880aaa9ef1e0c3c08646a9eb05e407c54f38df21ccaa78c5cb29df0ffc3cb54eda14642fc31790cea9d705ec05254e9983a136460c4d5d987e317c1c68c4a9ab701542334cb99ab6357465a838d197135766ad838f072635726b1c2fb06022a5265fc2fb29d232fc6b183971969356e65b8d5b0732359a65fd4e9072a0e4c65f54e985fa0bec6b68d5b073e32daa69c2fd05f6534aa73c17307a55396a728d771ac60e346b654e5a9ca359c1ca8d5ca9cb0e441cd8d5aa9c711fc78f52df80764b7ca7054c581e65312a70c48500760202a6fc4bb0161266625d8059133202c2a6ece43090a3c2aa6dc05900ba3a62a6cce8d00b238aa983c2fb06024c1aa6bc17329ab1dec2d454d382e610a43bd83d0a9a305842d454cf917a137a49ad243248e131449a54cd907a230aa65c8bf09bd532602c80631e9d531e0898032a98b1c6c95554c3822200caa60d0330c5e41b2472c87f11c952fe25d80b2a97b) (ReplayFast.packedGroup 6 0x22f22ddc5bb29c65b1cb8d8e3d09023c4ab8dc48508fe38e2b63c4d12d8d538e2dd8f2d0e5a1cac23e806508f2538ab8ac62f12065c543395719818e5c5e1bc8156abab1d9433a54758d5a243c4388903053e19d435186a105920b2cae294952baa51d2b8ac7ff10a6507416092ecae2711fc82c5711a04240fc9ef86b92ad2419a2ddc5bb1e52113c23f94dd1e360194051844913ce010c73c570f90aa19da2ecc5d90aa61752b86c03b0bda0f642c391170246058c063970b233a4fc428296ff0b3e478c3b08407060e0e9c06f888d90522232b85c3d9222e058c2c385ed09a6354c8f18b77080e0de40ae8845121206f40bf85d50f0e1ab4b84c29f0d455c1e1d386751127224c4825395907221349ca938eac47048c9e6883f1076214c4089622ae0b3ec424091c4ae0716049fdc44127f55c06a5288bcadff17b42c3817b0b4123d6b7f96c483df1ae414f81ef2aa20b24ae2956511ea51d2b73c29f2dcd5bfe53f92ecadfb05941bc946b170a5aca2e0c1870b021702b7dc581262a4f32b7cc4c308823e8cb7bd3b1293623eab7ac1652aa95bce20383790596579c43556f1880e0de46d256ef8f1237a2b76c5ff2db15b9e9768a7f276107be14f86ad0882130c91b86a10afa15fc484891112de218443993b10ce64974ae282c90c5618940f788b504a95b163178672ad734f3c2585493924e524ca2f491b853e1a822ddc47d1236134426985bb20c25b045778249089e11041bf9171243e486c14f86ad274e23ec43593b1058e469c2038d5323c516ee364847d089e1104242847f2d8a0dfc7e89059242a483c35c806500864da42ef955f012e31ec0b088bd118e04742a994a5109206fc2dd8c769237246cb5c56e387e210cab5cc47d2d724184aa596c1a41612047eb56b988fa121423f8fd120b2552e03280432a95246e23e807108ea11dcb5c96c120c2246c0fc826b089e10f490f91cf1fae18bc1268c0aad8301c423e84852dbe3f8c7ca8fb52d8218bcb7156df83f201c423b84751236408481f906d29824f7cb6f56b9adce11f4038945f124e0fec23a81172dd65ae2b73c47d00e25b9cb75c07108ee11d49f0891b2dd3011c81956e788fa11042428fe31f2a5b047da84b70bbe1ae427096e5ad7622f2b71c4b72dc3177caa856df8d72419caa7d54f2ad15ae6b5c81a0adbb5b642d0878117415b6eb6c877717415b662d285a90a422e82b6bc40b03815b560518065008e279aaccc4a12b314e4e10e939296d300645b456d385f60bfc11353f580da4fd2b68c449093225c2b67c4ab0d214c6e98d83412d9b01bc94c56cb855e02fab64c071124e064c94c56c78e561cb4038847aaa8f1a54aa38692ad4b123c0a394c2ad1f0abc0ca80b8a987024404e4b4b82762d2a9d6c2832d4914fe2e585cd0ae504ce03681990a7e032c099811a82830244a2f82af055a249c268844900ca028c022968f1696279c0a093ad2d3248ce395847a8123517c157892709a2019413294c3012211dc23a86e3022e48caa61c26528be0abc156892709a2112403280a313ce4f84b4c847b0e56192ca6156c588fe45a2b61c2832ba15b064758fdcad7f1a34255859ead7b12fca3c567bacf6586ab5dc4b729355ae623e8fd709025154905546f844251bc16c80bcad6f048c9b6800701bd5ad60a18b4b04ca4fde269806527ed5ace2c0818702b55ac617d82fd07a952c624280510442089c124802d296203f408e8505010e4aecaa656af88fe137aa5ac47f296925fe2ed897ead5b098c04a56ab97422702ab4c5df2ad126264c484e2ad5306c427056a789561a4ab52c7830d295a8e43488c6ad43134c0cb80bead3f128c349569d8e324ab2b4dc6d70dca193298cc9c526314a6e3c4929aad331cb408b8346ad2f1abcac056958f0605cc4c8525589864952b49d51305dd530e03280a3125e0244a6156918e221932b47c1311695596e266965aad1b1e24645565b892e5922933c04124cd57f626294048c3f130430f531380764c4a48dc04312354e0e1549382a5bf121496f499f86ba267aa04c06328114f4626793d092631ab449855eb806e596aa40c4c129012b661a88ad8a8c31ec4afe537d806e4df230bc35f28c111162228616a6770fc499d5571808e55c2a4ac3e12bd51d2e260949487cb0f943a554d78c0e535aa31c35128c54dd62c6937498af315c22b55f7877a57dab45c04f08c153161b194c4a8af1c54a2b56898e16201ab43c4a30d215a162ed85a4ad0749040af5681acf6137ab3fc7f5101a020ab3ec47d2a1959ee4c48456acf30aa40c69382acef0bd417b8276aceb132c2fd926aace71044165567187de0ae2b37c6ad0d4159b638c8646abdb011caf6566b8992123453256698c3248b2b33c14713f159962c396638be61682b30c48f254d200625d844105f20bdc02c84850076137c40088c6acbf1af434840139056004ab2ec04f0149596e17c82f32cb3048c06f5657a66e037a965c493259559562c593c4aca70174a705651896a120c238564f8bfa522ab26c783034204d62c393ae80cf019c04b81350131019e0348067248a24bc04e564b851a49c2b24c6c109d5295e0228a56a497011c925430f80ca0c3ab23c4c908e95916b0d9643a99a4f32b20c2a1295558fe23f8866ac7b22f492388bf10c20a7448f9264ac77128405d5639909e))) (q (ReplayFast.packedGroup 6 0x110488593af1aa6479c2ef8fbd161a393a8f3d27523cd4ebe9b6800924b9442e6a9804d0146134c2c385ed07b2167c2d08161275e51048859475853e5bcaa20c1232d6e021c1819413849208929d7c03103ea12c43a7866a9f7b442c586912a82bb0de40ae4e4fad760f648f341ef83de3e52711c587282507be0f78fe31c2a3e9a70fc4f1116f22dc28741ef9fc6543425c8d5303f207ba109c5870ec24eba0f7c8bf0b8e21840f7850508aa001492e41ef8d7222fc4b786750ec21104458857b117a22ac46288710b3e394c2ed8e4f1f7a387c711821303dd393e35c88bf12de19d43b088c510e220e47279275880e2b327dec7611eee3dfc3b285871f0a17c42cf4e5382ee169a727c59f0bda4f347de4e1981a61fd2237d03f08de41b42dd90331c2b1ae4b8e446f88de16ec0988f4520da110435c8e4f1ca612e4a8688bd117e25bc43088c510e2243c2e3954d0076115c3818625082b0a7ca3588830cea0b2cae286a30e8e0e442799275082911be83685bb08de00ec25c950d117e231446085c710e2243c408954d08ae1c0c31281218b8e5534430896f0d72110414f967704e609d448d88b10cea5714165944100121d1c1ed872309e6538448381210ff511be0fc906d026216ec70c8e152a1a22f445588c5117e12e435c821328e908f69b69010826304c41a1833f068a0acc0328a0b0172134c0d042138b8e219c23741318262473c098823d04255c562c09554847b45c4b9e823d2e295c7e1a09728ae2b354c8f196fd2435552e356971c847b134c50593e7008601940518f290566552c11b823d012a3ca422785690aae158cba2973ca7ab4f54433540da81a4bb29ead715114d1706af3889e88a75c9cb964405878a0892109d061026316ec2e0813108a61014109914ca5370cf49ea51c7a4de09ca109c2132e7922561f883bf0865084e44a84050d72471c364971f2536084c584529b8086052c0a18aef0ad215b435c90e122ee00fc62b86232e620ff41f787f125355cc68bb82b3047a0894111828708660c7c36b87150f321fcc94dd17d0bba4a6ab8fc29f1865225620286b9238e113c44a843d0d92320cb04c62f227d225644a806500860254202825b2c120acc109c8950086019422080a327d2127c9b492711aa6058410956098086019422080a326d2282c0b0849f24e2354c109c213018645dc8ab93ff8b024ffa8e3c4d31416471cb8f84d314164f9c22780a316120acc5778337047a15a42ab85632e89471e0218065012a134c5058ecd2e625c7a56cc39b15b137d61bc8b95972a055a206c2fb05fe0892202c405081a471cb0486ab089e5d4c21e974f028604e4b9b974d09421d8436497511be95d4e8e3974aaea315a42b1859eae9b19e447f89031146231422b8f13007e43fa8e3c4b5096e471ab04c065008602541248405081a11048e996090086160445d96f5108246e49e6974cae9f18bc8c3574da2020a1c977574b8882354c8e991b92e671604b7a440d89a6282cb99814b2e9608dc2068268ae975cf4b998aef0ac6155c2b484d314164f9c0218065089e028cb968337047a5d16021858726d2167c2e7945725461d3411287770c8e2aec30d84b0ae67010c032809504923bdcb989609a30e07ac63bc62f24cd103677b9730880b1ae4b999745112a101404986c918d9101635c974504920194021809700f2137c462887126d249c43649279178e321416482cf03761c8c119840d080a104463d855b0ace153c6398c8718ee58240838921125626dc95a82f3025630fc068974984220d841e2831aae8f17fc63d5745ae6622545778065008602542b1856902725ccc35c84df117e25bcb9b84a12e8727542cf5737a7d2068450f57338d72134c505973305365d0c124936902f62ddcb9b57438086019404a85690ac61ae42c396ff0b3e2ddc3b084df117e5d064b7867488a704c42e085bb08a55cfe3598986ae7b010cb9dd36924e25ce60bd8290ae6f137c50382c888a745ec2299214ae63134c9f393f52e4d114e8eb86c9096a110435996af18da22f422984b52936488a977c175014911b62ef922288a712d435996af118a21c403280430146261c4f388bf089e134c9f393f514160a6cb9b92ef089e10f4641898708820254b988c0d0296155c2b182430ea231dc6398c850186114c23691b103f61fdab9bc07903f25c9c04a972d181a15a42b6822b18f6321c2f1835b04aa286c0145735a50644bab99c04300ca028caa5897113cd5cc604a972f9e6e4eaab96c09527565cae17d82ff0dba1bb43238224ae530cec0d04131826241b2b93c26304b60d1ab92c4070a6d5c860868346a8eb21c425c94750bbe07ba098d03f0b825c842dd86b92066416443384b511462304b57411b8262032c08d4b0d830e2c32b91c1790b41168e3bd85a2ae43170482c84b50d725abc45e88ab118a22fc2dd81f900f211be4878861088222c414f947524ba1a8c00485b908dd170603280a30892170402189e727c55c7e14d88f5227d5c7602096df8c5e315a2e0ce79091e170426896df2065170626884492daa1704247954a9e2712dc2ef84da8b833c4c81184d100ca16ec24793df08ea41a429784b70bbe586c45e88b90b815c46016821ea9eb0c54a7a56e5a9c603041f883ff0fd9538e1fe83ef0fd93c4e9ef844120ce5b94b884e3da936) (q (ReplayFast.packedGroup 6 0x11f424289eb1dc2010c7da4ee1861e3ed24f5c47f090a11f450a801500860134a1984b92a2a27ac7e797031f4127ae268892728be11dc0ca89ea882b010c18742b78186098c20a82b69dbf1604a004415aa72105450a8015009a50cc01d8edf0d5612dc22096de9dbf52ec8c24e3d8d56315a20ad539082a1ae425b8e3c882b54e470a86b9007606a42208a15002a0134a198edf1dc212e4a868c57117e231445e862b0c4a25bc43085c710e2243c20a954caa7354e48eb572d852253e2a9cc6b32a715c362b181e4aa73285402680152866488c25b84df117e171caa6850511822044a7c860102e24aa414885a9017602f4a6b83c1032a1b2c0f282b318da04742ab824308f654e2b6fc60102e2511c282954d2d76227a217c60d085d5ab618980f8856f030c13182b72d59320e21e8c82ad5b2acc7da5537888222c215bc2b72a6e2acc35c8a15009a5c747d3553788822acc7e9953709725ab47ef5573850e55ca15bc2b715661ae425a8a15002a00d402694332dbe18040b886b908825c2ea23850508aa5bdea4d889eadbf0a7cb6f56eb8e5a1ca42e956df91ea3e92b56ca15009a3ea4b0ec581292f0a7c0f592d8856f2acc7f142638186113c131848508fe41b415b84b7207e121423f847d089e0adca4b9058a9eb1604a68c8b11211525e26884411eaa39e4b7b96ea856f11f415b807111d6419a15bc2b726ba415a131c263207d5006459886684c7098c061906d0972500435c8e3ca8031ae426f88bd1156419c4e8852f0a7a51e482c53758f9a4a8a131c2631ea9499eb05831f0e2a16a20a2c047028a5ab2229c3ef0869098e13184530532113c5bbc43d0b77530460f446f8e4e15da229c0c30c02051c0b981e50852098c83686b9089e10f436794c11905098e061906d008e0c3c247845316ee11bc023844f1cfa098c36e86ed0c8e0a54b69426380ca051c023809504c6096c12486010d7211044e280b903c60a6c20182c7293621aa237d35d20cd114e03280c3028e011c04a825b0c02113c0b981dd032a064c0238e7d1cf2114a098d5f501f104861f782b2818716ec0988121018611ba729c03b02460c1c0b4940124d12a460b28123060e2a42061c0c3239d2bce22b928d0ced27de0f389f68187030c8b84ab1881245d20aec1651ca62bcc58640c39fae487c9ba92671fae05746a980c3101e204c423803b0b8e1154282883923c6101c02581772436061c0b28ab1271d030e7eb815d24ce354c8f1804b0076148c0bb921b080e061c2c0816529ea047407c80f70606030c0ac883f2486224442183a715aa1d84a4b52679fae057490f92672436534489154f5830e02040de8007108a20e49c754d1a3c6101c091816915ed532e92e8a6b1599499e9338d53234d2ac60de80c31561500600680de95ef061c57b93cc82bb05748b85375a4ce469a0aecfd702ba487a29fc4bf1105057693383d902ba14fc87752678076219c317824d1152499c40b94008a7f048c29f88a9102e021c12691a68a7f219c8d3415da246354c8f181650076048c063815d114a22a4415881701c24db4282805d0a7e5c2a0aec1231aa6478c0b284070bda00ec22a85050a7e5c3402e936d02ba203a8cfc7e708713ef61f987968a3314647de4ecf8a4653d2237d061024304c42dd846f0972048476794d10076532c8cf9375226652ee35596dea33f467c89986ab2976219a8cfd61d0b0e534445f88c112de171c40888672a9a141435589b921ce048cb29919f2301532e0908ecf29965cb48a586ab1c7b137c2208e3cae5b3b3c090974b2997534435594cb0bda161c4b785c72a9a1414ba154d188823e2435584b929a23ecc71e8f12a9a312e435594cb0d56171c4b783d91eea4ebea5c850522154dd601d974f2cf6474a8f3c75b070d467e1ec853e9d9f04848eb4ecb82ca394e1bc96b282430484a8641ef82ce27d2090c4b903de048472988bf0b8e5534462890f10e222f435c803b0b8e115c312862b10c225bc2208ecf1d9610527dec0cd26e9394e090917a9c9f05dc2d04121824254324dcc9d51ca5048672794d1117e25bc43085c7118220444638849024226e40f788bf0b8e5534282896f1c2a1ae422086750ec204d435c90f323ce46b24dcc1ef2a9a141435c8fbc8a7f161c26880710892028c29e85ed13724f4ca9794190b3e0d0419787c7029a14fa7dec6750ec23ef2090c1ef29a2393c45f85c72a9a14144b78e150d72110433a8761275e0484876919f0b0e394a090c03b117e171c22b86252a9a1c0c4608811118a243c43884b50241467e35c90ed23ce467a9d7c8bf1182204443093aea9a3393c0f794d12a195ca60f58307040154e6b298087049a468aa68c03b117e171caa685052a7244bca1d82912876230440888bf109a05ecb9686bb29a2021c041811d00125ca2b96c8c11022231443888bf109a53440438083059e047400484112e5303e418183c7040216a42ff91b4aa7323044088123010e534612691b0a8831ae4a9c4e4faa1a393c0f788bf0076171c22b86252a9a1c0c4608811118a243c43884b902413ef6091936d010e0024139829b057e3ef406051e7896e25bc33a88b10ec215ec729510b8b0e17b4ba14fbd82fe070c0de85db29a1393ea8686b303de00ec45f85c708ae188caa68505118e21244608811118a21c44308089117a) (ReplayFast.packedGroup 6 0x11dab26d48d05c94a66110948d09a20b96b8990608443596ca46806505ca4e7c023826104fe5f1c09c814b0442405673e929884434e649cf85630ad209fc13084a125525d44a24878328ae088434298152d253966357906e90bf39f49d544279cf239f449742e5a91a110405182e514160ab4157885f202a400c8178e591cae12e49d596fb20624fd49d4892f013a109c0be485fa91a282c14d806501765e5c9fa8041055e028cbd5964d0a0a217c22a57ab8b0e17b4501817d1cf24ea2bcbc2af053652340d0810d29862274bcb54c3891e530abcbc1eb0882573ebcb906685cb523422084b309a60b9480a90032df640c2172c4a300ca573c15780b907e20fdcbd582830f065f5c1728881079d5eaea4684d309666062ae7d48d09a6128c259844f2f56606414187832d865f5c16d86232d360e241e783032b9d5eaea4684d30082128c259981b05065eacb6197d70d4e188c22b889f1146490c460981d203a40349e6905eb03b136cc0e8f130bc641aac0ed0252f1e407ac0dc4b3291a606622090672022408482380c702c64ffac0bd04702ca4082c0ac065055e02e41f882ecb0271a4434a86670c99111624b8444b023125cb27532b8d7e10c499552cf828e1834967580f8e5a15cac06c7890d5e17743008e04a65718340f2932726561584a10580b8b2a1a4ab1dc4310c0e07929bbc17926ed3b567698ed5068d109e03284d301764fd421380a30b0e58ec2f6964d012a152400e85cf096219a43c9563b8f06019409c85632ea25934b1d44278506109ac04c5ff0ef21fbabd5c2830d7e5eaac03c523289160162509448a7230cc49c854e98e5653a2c01cee51dc64eaa213c6bf084d5cbe79c972e98d71a64635580187e20682ae0d243279953a637193aa8eeb1dd4ae052c7a9d2308236fc6df258d5ffe3c297fd8db219aabfdc17d0b515fe628e80cd01ed52c618a94b0afef01649b657f5878a03eabf9c58724995fc612f8259068d5fbe29194d4939b148c4e656478bfa49aa246c06b091a591aaa3c45708aa188c2829546a8d312d4a3457ed8c1649aa03dc201000e01ec06f42e785ce5f8619797e0afd7171cbf4c0d908a95f9e24b85fd09dd5f96035848f01365f8e4038578af6f1324bdb576f899617bcbb757e1865a0aea9a1d3710b4e1dc49a156638b0e05b4b314e9d9d323a7437857df8956169a3a5d24711561d2abeec3ed05d925ae2fa84c912d55f6e26292f6afb317f4954954896bf17bc5af49899312115abebc7830d255f563579558a913131c2c0819129115f4e3c19546afa35e64bde9788acc301acb3057cfaf8e0ba417783ef0842544abe6d23f04e95f2e15682af27555cc61809730af9355148d04427884e0bbabe3c2fb05fe087abe2c49724955f0e361953cab2b125caca57c1892e543abdfc505272d1d2e92486990e955eee26497baae97219c45387ff2e955ef63618a7aaf77122caa457b9820e234abdbc48b09cd0ade17d82b6916b22d412957b58ef605f2a80cad103625402bd9cecf023a4b7abd8c5690b515ebe1bc97ad84ee00340ab57ab884e0baa1d3c76508160e9abd4c10d02995e9e3c38b3f0f521ebc63e57a59e5211fc78d57a38c5e4bb4b1c941caf433cec79e89c4af3f4e9c45e485f90be4bb220bc3e1082d5e7623e8a64af371aa426194f5a9ea4952bccc7652ed55e5e2c092d8a87f5a8415785f7032e5baca19806f09a650faa91c35b2a4550fe09b9319085650fabcad6d52f27243c462961eaef7115c946977aaf2318bc579578f8bba136abc6cfe52f17120490b57898c5e46cabc3c2a924a95e163088224af07240cbb257818046006c04b577f80d611e2bbec6a90d5648829acc26116324d62b33c6012ccd39167228e43068d5dee3548670aef318142d252f780b24bdabbbc17f02ad5c06b80961eaa7f54fc22b57758c021052bb9c5db2a015dc625084ea826304fc0b6852302622cbabb7c587293d5db6317953f10cd5dae3548674aed31aa462b576788fe46823f8c7270e521fc2bb0c6c32ec15d963558674aec71aac33957618c1e13ba47bc74911ed51dea3b84deaebf512c0ef575d818e4ffabadc49f09d95d662908830aeaf01c423a57558e421c8c34f4445808a523a0f8c1f108892cee2fe8b3aa72f17bc9cb575386f2579aba7c5f314695d360bc85a8a9ab05e4a6a574b85364bb207cc52301f1032e06581a0965f180429185a8875f0ebc1c1412989e2041c5978128ae8b05b42d45743827e18040b685a903be57dc07c4e199c32020248dc90f12355cde22681f500655cc617d80faae0b12f4a4d56738d6e59ca2bfc57f11055be62a2856e91cb1c44327478b8f1623942f356d589721a829f0c47f090a3f4276fc1431d9d27ae0a185230af110560b985a8856f0d7c1a34263891e112402396d527c1030e06182b71dbe11f4131841513d65c2cb8249eb93d6030c76f847d056e105413196f8aae70134ab9570b80e25cc2b7cc47d142a56a400a804d2df21204b85973189a211dcb8ed45f0486524ab85d6e723395be6b7c8fd4adbf011c1874edf81860adc4f582632dbe005401a804d28663b7c300970a9dbf110476f570b82e21104356971d234a130cb8556df8186285415b4edfa39a460c2618edeaa730de4a355515827e3b860b580f493d7098c90f42b7a0c2098e0618263056e))))) (q (q (q (ReplayFast.packedGroup 6 0x1147c88fd9050a02ac938804b1efa11160b0948723c60c1c06383791d0a218c4328829107a223cacd80de8027004c06f424b82fe55b2062c0c504960c3e94190328497092c06284bf061e4a0c153437b86f23a12125c0c52506413a0edcc8b29e22fda062c0c504960dec89f848103b50dee0228f948497011412584cd06f640cc7d3848100ba43cc091803b0102203c4b785c7290e115cbe8918e874f01147d3437b897e0114187837b0c5e01042668c572ed21a9c53d8fe486f711f4b2742a7808a3d52125c24b234d097600682788497011412582a71efa120412e430f8902219c44f88ab08e2219c45389030c5e4dcca0642a783d618bc020948723c60c1c102884b24de0de413b424b808a40347a8848100ba219c95d936c818b458482791972226110c02294871f8e017401e91dd1e1a3c240628a9081930e9c4498678818b0c1c0f5803d105a209442987ff0fea081410092ed04ee032406286270c5a092c12782a706f50c2e1ad825284cb219c452882b0c5e394a12ec04521de3df40edc62f10ce229c44f940d120622ac9b9958e81231c541914045808a4e6424a80450122244c8274141a6ae5f5a09dc37923d1046ebe3827f2e55019e0248495061d01168ef804501223c3a022c0450146019403384470092279a033c0911e1501160338045028202440328265063a12548f84045808a0194b47813b14ae2d2c0ed892f04ba4ccc16b811b0a9e078a132c06700ca099424a831c84cb019c22280670122019418e96b508fa12fc221916123f247fc2ef970528f5019e03282652d1e019c021830b1abe0252185c0652d1e0c2c4974273970a27d2033c06504ca5a3c048904f0092125403342659e563c9c0218265092e523a132cf2704ca09ca789c8fb0ce509ce021809123be4f8c8f84265a3be3c9c25f844300865234048806523f2444c8b092050d5607ac13280bd09a65bec8ff42658122019414d82ad055e09cc9d587ff012a025c462826508fa3c4c9fb91fe9e5702448ef91969e4f477c048904e9dd356349764ea98ac21fa26c1c4a326a5297e52f81ff14ed357e92282ad2b3d037e01e816901bd34b66af8d2d03fe360a06fc30701bd3a160f582769d0316040b3837903d655e44fa4133860e0812048c091274204ca47ec8fd2ec504ce048928302652bce14092ee8273019409c414b81460abc3a84133812201945798133027311f418e4133826655fc14d940d206504ce8308af32066024494c8192812304e4099814b08fa4e6457780911e4e2e66bb391a6829711f49cc90328267052c48981390266052c0a3804300ca4c3c185968f01463cac24f89e71dca4cc2185c04306720d14774825c829704cc988814a826704ccabf8b99061655f25ccc13300ca5f140a5c139206504ce09c814b0266244c8d341338296010c09c844100ca04cc35589131d02434c7538ea91d0a2e648784e818086019474084d327ce282c1568f2b30060252795ca0b00863ba616892709d0312e489f84412df646b2099c14b027204cc740891321e93a060a58139122612e4021813300ca45047748ee71b9646bc5ccc4d327ea4f9c5cc4dcb88825bea42fcb8502ad052e830814b055e0ab46e5813900ca405404a8e7910bd052e0a586ab0882019405e84d31d0240048078e85af3e3c4a740c065017a134c25c844120ce5bec8104dcb82725ba20a5c1330272418c81a8e8120263a149cf97cb097204cc811844100ca02f426996fb20d104e609c8ab302952e665cc93f6829704e40218065029611f404c8dcb1e4f55f4168957e9b9704e40218065029611f404c8091049204cca988dcb053608826e5c133029604e4021806508fa0264048953103f2113c21e8097017a12cc269927105020b7cad38dcb088245c490d96fb2245372e31786ab08fe372c88d830723c1052e09c814b2afa55fc185c2d1092e2bba0f8c5ef0341052e0a5819303e25d2c50541f189a6448c90d8f271e5607c20a5c133243e0c2c156813900860abc099806522b244bc79c814b2593134c9fa4f39ae5e3ce479b9330829712e40b1948702954566099917a861704e4021813300ca4da405e81610966134c9388281029744bc220814b2df6488a0a5d1792eba456209cc1392afe0a6c1858af3029611f404e824904430104bd1414ba5920434266814b04412bce099906c861704e4abf829b02662bca09cd06102720244172932a82730c2c23e809d029604e417284d104410c2e099830b09a6282c14d8af3a81a41b2185c133265639b4738905f201a418c0f8c867114e1ffc481889f0c5e130c020844103d650342bf888304ee4dcc934976915e615f41ca81f1061658ba995c133084f41b40c9c041297504ceb2d813326565234048935d113a0194b4795cf259e064c21346e18dc21932995c06502665a3c9ae948d2d4a051c96e932b113a573e17290611cb2419c2208581110622f4bc7906e8d1f113425486912d221a3aa74c0472f8d530e41c88dd0b854ff626196faa02b09848194133acb604ca110c0651cf24052099c221291a530c505829b055e4e8481993fd028211040f5842702662274ae754c3a91a08840a0929909a61284c03844120ce4084830905920de5c1435788bd1e254a660a082e48443088423e9299099a592294cc22108fa019494c8a0b055a0abcb2694c329d2) (q (ReplayFast.packedGroup 6 0x54475588b1187a11042958efaa0e3060c8385245917a557a838c2fd17d52ef60bc8bbca0d309fc7584f2185fe0bec32182269e2b013c97a4d6382ee358a758c26129d12ee65dc8ecc9c6b38d471884831e0938d624292bc977b1e0cb584bb99cf22ee45de8ef697870c1c1bc8c36977b1bb419b833506722ef40d08bc300e24f425e1c04509ae0cac19c82fd1c6a08f4941814d1d62048c5e18379290e3bf25dec92709ae08f478a84d3017602fc00a93c91e421aac94189271c6a01141958339029a3ac40918bc705aa2ef25dccef709ae0cd419c85ab034239e49418187124e38d4022832b067205345dc812320d138d6022823d1c6941a611e8eb09e4f19242334e7f888622c266fc337066a0cac19c8e44999f0bfc180844925cd30f60bb93068a4f337c1ca8cce8427311c61e838d18b1032e0bd8783051a5ac2062d3550efa1a52007c013001e416202dc96f042619c2007c00f20c201c426886ab097223ac29e85ed08fa11eca9784df0ca61e1cad2400fa0c2016c06580451eaa12e483385df0a4e22f445c85231dca061c2c0800f0b8605940628e7f20853b9622093a69d07177c8ff4af380165292293c6ab2ad2587c242904c8197014c03884d10892028c0654465908606fa007d243001d032e293848908ca11dcac8932324ee00cc19d80cb0181003e9d3800f271d016e02d801320b1016e038805b122e016c03884d1091211dcbab85410a3e117c99192770676068406048b580aa4bd230ec61d0cbd109e1c8827480b70a9c82790610d5612e433682bd0882121401d842709be404473d88bf0b8e553422b85090a0e189445881630d5612e426f88c1102222fc044896f00b61d14bb2408783fe5d8a02dd36d00b6048c04396b72bd622d222ec421264d004e009928308b92b063218b0088bb408411ec01325060a9c0099283047a41840098ac1008a11a4580863f0c72120c15e80a3139214ac73c8e7d1742601c83785e3105a22f446388ab10925af4297934302c222dc22e9067284e061cb6b48b7814622da560c23d20c2004c580862320da2156355962a847b08f4827445d888e05e43c189c90a562c0422e85a38942169a11ec01310aa08f40258af2847b21542408013097e110c830823d050600ec0bc87832a8e227c4518883118215ecb429510847b2b0424084bf088608f444f88a3110623042bd97d52a22587c83885db0b4539fe2ff94d4847b5534240803b08ae1c0c06884bf088608f481a8e7f1d0607ac314938927f24b6445688bf2ca21a6426f4ac184f601740bc94b10c465eca42ac0132506004c83090471cf2028c5608855116f134c2c385ed140622da42ac4bf088605941bc885520cd2b06068823d20d922de2c385230a3204d43be8ac090ab160498a96b2847b00ec24084bf08861aac71e961f0c56189445f88c5117a25bc43085c727f2243c45597652cee5534baa96bd0e8a13cc45b4013808a004c7ca801321c208f4a438f27002644fc02e803922ae110c412444590aa08121d3d783114d004e7938013047a01141d384451dca3f1c9968fe29dcb11a4022844f093211fc0228c19050a3f8a222c4451dca41a4897932d222541a601c848300ba11a49b6880f290e02248349281050a2a448f45069893241a49024ee5890611a422784991dca44bc834c28518313b9601c848300ba4db4834880c888b11148d8932d232d1116241805d21e646c47718ee502464db496f88110c46394c460882d23650e9e7938013008a49147c08045047a004c7938445248a0e9c94c92bb88fa58647e35299a90e4a649698fc6a533058401e8fbf060e0de4ace9267917e587a1d3c3a7248b1aac221805d0906246480988bf21e621849fc803903d6405613b81550fed1116022847f248a111480a524588fe1aac809819321e545663348388a0d3110ca0f501583263dca809c05d1232508c9b64445808a12fc221961f117e25bc2e394b910ce1414b7d976504263e92009d12300263c9c11e8045088a08f4a4391e31e4e110c02e8037104a469a009cf27047a110c02290dd1f2244ec02e803700264a04140882523c53cae23e9618888b3e8c795844525a53ce6282968a9e5701140098fa29e4f244c11ec23d20c13c361b19266916b0d3445a4f09894617b429c9442847b011411e8f5508fe12fc02e90211cfa404473c812326da4b7c4088623118220b4b57961f20de1a9c52b906c925f1afc4974e538d7e295a11ec23d008a40847aa904f2022120c02e936d10222304b0f882d20da41bc3bc827f0c861afc34a4d5f88fa2e9211ed033047a113c009823d2042357c23f84269abf011423f84bf1eaa404402e936d101e20442e388c12a9a209cb0d8505170b41bc289906696971de4b5f4a578bfe1de4b5f94390d1908f682782a720c24084241805d047a39f483690111cf24db440888c1105a41bc28f85ff0d7e1de4a2496bf0b12595211ec48300ba587c4608811047924be3bc86949127061c9e68581298503260b483070eca0322416c5e30d5e138a413c5e30d5e1382238c48323f1031682987892099004e06291f920c211c402e804108864a0ca4391e300264374412c1eb018e0de43fc88631d09004ea4391e3250611c402e84810082110c90f82850156004c22b88a70ffe0dea009c16123c6448c0918307018e209c0fd801288e3) (ReplayFast.packedGroup 6 0x46b425d91a709665502995c5c9214613048d084bb0916469a2e4d32b26624ccc245892729161724a8b5333897e4682998c4b9234d4cae26191aca62b1acc25c84e0a6031244aa452ef83064fba56cc10507c654ca42cc7b515b10956186885904a90c461a780db06214a6694c92ef1bbe1eb470452ef8f561f0c6f652998f7e1ef43d28de2a0e35e9c6404f218cce1882781c561293103ae08880eb26013bf626697bc9dcf02f41fd80ba82d705ac9b44ee389a25b22089c5010226033a770c5ff2bb93b6e2fe8ed3899a13b2766c0592c293afe6068c0705863002592c84110d22c9275ed41b2ca13aee1f983ed0ebd3a8e03884d108ed03e60b6813f01f138be41c815886030c0479b42ff866e0cac13782ff1cf10c06717808f027e0c0473c4e2f9c5e39e220ac78308290c0617d830100963b8274ec8c52ab13a5617d83010096545217fc2ff05f60134145821e9d1b05bcaa94e8b890a5434a1593169c8f0164adc4e2f8152032c75b8ee315b63c02710c03b007e388270ec0a305fe0c0422495bc9a1f39e461ecab3011d2f0e02280c2879b0bf417d8281079910966228c3b071a314a1e6c425079901ee004807a968f122428f845e94d729ac1644adb85fa0bec5e1489590e22cca377c7990fd1187e56d81c0811f39e45a38beb187a187c15e84d7011e1bbc44a8ebb1d7a3afc74584b5126e491c05488bd1da61ae4b574895912a032c44a861f057a0cdc19a84d7187a2d1c04786ef05620cac2198d0f053a3a34145957c9a1f02a47178ed6912b135c30f82bd187a2d1c04786ef17d6010c19a832b1a1e22542198e47096a38747888efb1d2a1ae474cc407053a3a4e0c195c69c8f0af419b833505620bf474c8efd053a5bc270ec2ff05f612d470e8ea31d261ae4b5788bf118a25bc43886732882188ca094e1d896a24dc92388bd2d5e1ae479b4d0f9db23b6c7738e8d177311fc0318f20912b010c37686dd05fe0bec1438bb88ddf010c050832b05fa0bec03289e726d249c424f896912ce287c44a896d071a1bbc0618ed91aa63bea377c0a92c963b5a047cb470086028430f82bd066a0cac17e82fb1c3a023c03289e72c9625a44b3843312da0e34780408f9d9a187c15e8337066a0ac470e832b1c8e10cc047829d185a101c780408f8c3e0af419a832b1c3a30f45a38d0f1c8e10cc5f5804301421bb437486dd05fe1bbc17d83011d3a3a4c23f84072afa25b49778c5300661a2c047907118b5391e5a38e2b8086592a687c2bd066e0cd419c8ebd1c563a54158829d0306391c146819d1a1d391e75e82bd066a0cac2198efb1c5f101c6164e2b9d7a010c05082bd066a0cac03289e72c9610cc77d8e27880e25b270ec1f9168e010c30f82bd2e7531de49b829d25d92d1e61e861f057a135c5a38e271c5e0a3463b8e2b1c62391c06186b91c3a23d614e88f498ef187c61e8b471c4e38bc14682bd09ae31dc76c8ee7090a030c98a4c77987a2d1c30f8e271c5e0a341958337057a099c78581eb049a0af426b8337066a12140618c7705624a647514e2f9c4e0cac19b861f057a2d1c1338c3d0dda1b7417d8e2f1c562ffc60981ff183e032c3274e2f9c4e0cac19b861f057a2d1c1338c3d1c5e3b6424280cb1e063b9c98ace8d29b23c8635c8f05853a5142717c24d17fd38562428e149c4f3c0430f8c3d168e389c1958337057a099c17e82fb1c5e101c75d824d18060e346024e2f8c3e0af419a832b08660bf45a14e27857a0cd41958433066e099c37686dd05f6389c7158e2f080e305c83892ef18b61a2c3274f0386560cdc30f82bd168e099c61e80a109ae0bfc19c830101863af47888ed91c621ae412680391462560478280710066012c0a68ead024632525a3c61f057a0cd4195932b086630f417e8f031d7a2d1c77d4f038152187c15e84d7066e0cd406182b10142013498a89e70c3e0af405484d70186015c19a832b265610cc78184851c4e38bc70e8407260d3c0e30f82bd09ae030c19a832b08663c8417e82fb185230ac616838d1e06505c74953158c3e0af419a832b265610cc61e83370892127c0128e35262a0a2c99882b12666112417e82fb12d2259c4b68963071a0afc1618e2f1dfa00ecac053339d2a3c147888e31097658f4a2953318c3e0af426b80c3017a3af47888efb05361ae4b925315809a0bfc30f82bd066e0cac17d9314a657013430f82bd066e0cac17f82fb050e4c56137821ea5db48fc9764c3d987a05ec9694bbb82462eea809c48320254c4635c958098ab120c9b64c3d9e02187c76682bd066a0cac219833905f6101c8ef92d318724bbc2ce8c3d18aa05345e280db1d6d4c1e14e8c2ca5df0bf417d92e79872310c1ca8c62a57b50545995299853a3002838cc0703fe30e2790c29d1d413bfe027828b1e4130f62958c3c9773191c11347fd8ffa09da30fcef71772187c7664beb81422faa30fc61f1d413aae0508447009e279a6b1c27d1d61333e324890c992307ac099c03d02652fae0218cce8c3f0cd419c819d0c3e39e24ebc04b1ac5187ea4380a103060bf44eb804325062fac4898ccf06f23b5c77e8eab03d600f430f49d7830612ec83883791c5e0164568881b103a204494c89d702ee3aac09193b529c211f4b0c8efa93af38bc02c818306560ce44eb95fd1dfe0f64755814d0246324294cc37902c6))) (q (ReplayFast.packedGroup 6 0x10d2acfc4912a1d567647e955ea66b017499a559b8bde132c273558f8b8e58da92cc10724b14eae25d96fa9f4f148409a4069813a026403493aa9b270d84afa4d81a44e5e249034d7f846e364a68bc4a109461d7a68acd151afe345c2df8d889a2b360468a85b31a3136062da85b71b01382e8038e0b1f4e37a2ac6d379248e22f423e961aaaf3586ca159378a6df048c9b7555d88860174241967eaab3203c0415541a6f254cea159568aa631accac0525f8072093492f55159f7e53be1268138a9d34774a6cc62f02714e1e0c39386a00f1e1c80353e39c3a4f8a11ec1a904791a3e223868ea987110cb8254bb8a465d0a9f0d3e12d813b8eb638ee2a837110c9fc4931898e24c2383c5f328350f360b783cc86231c1c1884b7389962dca597c16d165d51861ad94609d83023c7604f2f86023cba29bc66d0a6d242e261890aa7a7133c9e952fb807e4beaa58c4c32b4952660b4959ca91f0a24aae4317881a0c5a9e7c4ab279d05460a8957ea8f71d54258544389222e92166c403059950de6db92c11c0950b62fe95cca84f0aa4afc541f8552572aa0dc58728cd505e0c19412863b123c18e541389760164a169510a80f17ecb095387a79a177c0b18123270d4fde35596d4a7eb130cb3753f3888614fa9f2c0a917854e8601c824d01054dce26f942326dd4d4e2428192a62309349885335896a120ca1b51ada7e649428d3c4a30d1946862829446a32f131c9f24b37966e207a202c4912c310126024933484471014111518787fa1e4a89fcee7056543ce7d38e0b20673e9c8195007a1e6382c7d39006a1e71e943d6879f1bd5428e1fd82b8a0671ee47084fa78f7e1ea47d350078f4a1e746f34fa78f6a383a6c9c3fb2d31114e16b836708a5216e6b98d930f4636520a8c147092e182c04e815106620dbc2bc8577061f13e40acd53514c905460a38497013a182c27782d9046e05640a896df056105661f783fb2ab5054616c885a827304e48d3903302b2128426684c9214646840a8913f252243cc1879197007e2acc30294671f4e1414240940726a50c3e8198151176644fa0a8d03302a24a0c8794151a06604e48d38151235a056426690a3099246840319379103620e49d093691f4e2074408936d08fa12049b9415982b20c3c87941598272469c0ac847d0b9317f4274415982a246b40ac913f0272469c9e6883b102217f42e489771f4d172609c91a726da0174be44159a06604e48d38151235a172494890f327ea468480390a327ee465c50a8ab314ca05c451394f90c0a519400a8fa708fa05fc353923d05360b548c3805d007e16042218159010222c44074159807e031c08e81e508060b2c43688390b8e05629fbc139234e4f9e2488a64a00f40cc9f38139234e40cc94890f3007e4fd48d0806302a246b42e48ab314ca05c43028fa708fa401c41c85c70b02064406392f702b35fa40ac53f58272469c245813914ca469a9e8c0750c394e7e2f0878917e653bc640535b90364f929a9c151235a206ca7e534384861872984cba1268546c63bc935a95cf1de4573518fad3a1a3209cc1392065255e6a0816d01f257dc597413992ae46c49cf8fa7008604e4b25918e827305448d69309227e177c9cf8fa712ae46c4a46918702ca2c344228843108e20e449a88c3279a428cb0d813921e54c269cf8ab31f4d255e9cf8fa726a64e7c7d3804302a246b42c085c90352061c98488bf2ad21ae48c3804524e2067c14089572dea463a984c151235a16049cf8fa70b9220e49e690f3261254dc8cb539f82a246b42e4939f117e20e49fa913f0b024f3487993d1232e4ac473f91a0a7eb4e7c45f8151235a160481993d127cf2ecc8cb53d18b9254da9d0c151235a05c40bb913f279a43ca70cc0371c314e7e9cf9032a733147c9cc8a56a73f4e7c2428f2b232d4e7e0a891ad0b92586c26f913f20664e7c0b893630d66461a9cfd61f23614e6631f8639174251229c7c61908ed4dceb0c9196a6ab186c324532b85420b2a972c6230d2946ce35994749beb5a6c3464c4990e20b2a0a8c15120652ede2828134973317bcb9141758d0e13aa0a8cb9902f62e640a892c909a605d487980a726d202ac00a8fa7050250cc05e8ee7227e0acc0b18123065e05345db41519732428c2e4948702f6461c9b482a11f4e016415a8947179e0544972417582ea10b25ccd28321e6463c0b385c9018e2e640bf8c49214631461548379016649040ab4c498336134c0bf80c7231e059c9aa8587189202f414d8df498930284012806f00e202dc2588663234244fc8c78379253a3124615869d053e1a64628918718961d543c986c304792e66879816726aa44fc5cc90a309a6249c05f8a1f2ada468414d8fa700ae0de4af3880d26da11f4241950f234d2e66063816726aa44fc2e481832366465c5cc8057015e206c41c9716a3673cac9da932a9733060c2c38b99276a2fbc7d385ed249a125c5f991a1234e178c9f791b31036491c2e388bd2972587c282851323612e6623e950f11d62e629aac5870b9217cc0b895a915662ecc507946721463e9c8cb80350a0a0164063935502fe077408e80e11056022445290072a9a11f4ad691a6a6ab01642e480af1036171caa691a708aa132cbce5353956644fa999c917002a4bd2998d63d09bd4cae8ef8fa68b934cac2e490a3098a) (q (ReplayFast.packedGroup 6 0xc2e398893d07c9090605b824103b217fc21c424182c208fc05b960b048210e418585a90ef21f7c14a8319085a05942109016885b46e4210c6ad053e356218ccced23d10c2e941842c84b3177cb1e4241827e10b210dc21b04822ff42d98bf0813f027c8f542418b6a16dc63c423986c602dc11c423f816e0d8c1f78239886633c415b422bac1616a20f9c363047200ccad380470299068e0e6980082970d8c0748cda816f052c2b480b72c1657dca9085a882131e7467d40b78456052c2b4813f0286042499d83f1034606842698d23016e11242238498816f042499d822b027e0fc40d080e90346134c0a585691a46028c05b81430aae582c1b1823f2c6a3382084c22b016e582c15e83192a4207e408489bd0296108409f824103e615a412c83ef05a608ac07480f12a420c641b1850d07de0d0c4a7875084b3582c15e83192a4207e408489bd084208ac09f80b7048207cc39789d904720834185424185ae0b7405c9788816f08ac0a1813f01e254842108319029626f4b058023016e0b8c16e821704b249ec6568b5b00e2068c55e9046816f042439781f92a420c6415e960b016e33a458c40b7845604fc0a585570ad203c4a90842106320d8c9f588d305b60904be79743128a02dc0d14945add6328473a48d3ac160c64a9081f902121cbc15e8bca83e7276c4f781f30df25ceca91822f13f50c2e6578cbb061632ca0f9c9e113b60c2c4f741098456548418c814b2c160d8c2b68ceb02121c0c67f93eb19790426a908319029615b42b4855702125d0c4de8cd703e60fc41bc976683e70c644de9521029615b466b81092e86342c2b48cf70aae33bc2d9960b19d604fc06895130f360f944a08a130a1d042618c89bd2a42052c2b68cd7140227fcb058ceb0aae33bc2b48cf7027e034419d81f32a2608e43cd806f034632a4084960d0b6a235c4a283e51a161f3468486ff11a508aea90842106320af4b05836305f6569c18f81f90daa1bcc3879791029a107c09b97f1045633f465e9523195d27664f689ff13b20c2c4ef579186c60c7c387814b2a42569c18c89bd2c16051c0498045034633f4bc4d047157a32b2a90c1d301da05f448995a6a0470d8c8114d238d8613b211fc2fb2d8e01c411f847a9a2b340c682d02120c2419cae690589a0701147fd4cfd83f20af4674c2d31795338693d8498885b0584786431982c20c640ec813f1e191086982842d2b4d0c6618c81610296582cbd8431982c20d8cafa9305302d08fe11f842082970d8c18c831f027e052c16d836306324ab44d1930503f20b8c15e960b19c2605c5e5cbcb17b22f3c5f0830b845a0c2c1ad86f92a4133863f28610993f004c7c74abd993e3fea286d743056e1cb4b758d151e650c6638c814b05c60b841b183192b4e348c7868b1903b2492c0a64319ac161c540a582e101da4a0c2d481d9302e2f320a5d60b02961bcc38a870f0e320c64ad380d101da16a40ec92832f122af46818ce119d233f468284510a1a284c49187310f361e74a8983f31a0d2af655e82dd17992af60688bcb17b22f745f08be328c22af428657898b520764c0b412f8b7e04babc1d4c1209d0c660a587190632582c2eb89bd06c6348c786930503b2053402281a3302e5e42691c1d3029a09849258b1904fa05f20a5c363063e04fc0a54c75a0da5df4691421b990231d42df8bf28297582c4d183632f065f6418f89c9137a03a407892ad2f2e11c4224930504365b1ca2f80710295086ec0b81a32f122f7410d8bccaf3b3d542429060af2f4c14c0b8bd6af232f74bc4d1dd22c2327c85f578386c6050c18f464b8c965dfa65bc7270e521fa2656ccb722ad11c69f08cad08e247c264fc3790306327a65bc379196d5d9e2e98ca123c95d76281875f0de15d5e223974b8d0a191aba1c72907e60adab9dc3ef0e56090c15b502383a603b40a64cf18daa04fc18f4b5b86c60534074856909325d6c27684a5099a2d6a676c1652045336e18f86db019d09166698cd70f4e336a11fc23f048a08e2656d3e11f8d286e18586f514361cc2651c6910c8d32866508ca319da16fc67d4ca38b6e16d46784ca1994632842d98cacae5f01bc15680b8ae4b1ab435591bcae4701bc05c57178aae11dc2a25635a7265a7211cc0f12c6908d611c82349e7311f479c57138322504ab82c04d014d527ea4f880cade325942e756e9828e125404e52c380d6051c96156d7828e01ac247949c88cb060c49a8464adab23f4b0f52b78b0e05c495b56c98ef22cba9d5c44127555b062669464ad6f0634bed56b58d7a47a2727c52b1c9d5ace266926aac7b12ecb1e94a2ad6306348cb56a58976227c4519247115623049f795030b6a13726c9c2111b2508d611a8032ad331d543c8552f846e0ae2926c60715531de42d440738bda161c29e88eb249a54bc0398aa8ad2700e403f569190722184bd752f383224bcab42c331067a10dab3fc37923b94a7e36b929eacc71b0c2fc467783d619dc53f8276ac1358248bd565b80825e4257ec4cd15fa48f2b2ac4492ca945568aa908aacab1324258564da53a0fd4bee562f83fe04e2b0ac37923d517e62fc961284cf0cec1968266abd74a448be55cfa7de50aca3455b98a46598aa52c16d2b714916a529244ab9b018cabc55bd8c2215e2adcc13f01f22cbc3008d4103ba0ef41af95a587e2) (ReplayFast.packedGroup 6 0x19b436444c180c61304adb42c78d4e0cdc19a829f2b860acc6948d3b24de1a244358d390f460b1a4d5c67312e649924d1c04d141d25163178f0a927b498409c492593261e563d4898a8b934924a0a967287d7015420643e786023ca21ddc4970b910ee6a778cde8633013420643158b02565a15bcc41071a313a10ec5cd07fe045c3ca86e70a89083e1f38105136d07ce43081eb202a22c20aac15504ed03ce24284ac81e3016496f408d8d825a1c935408b83e603c415b808b011a0ee41dd83a9077a0d8c2d494c501e6083c10e814d0ac6073420d842907d60c5410485a4862b16a428f82fb062a5de4492937f08e20c62286c7b300510c666228bef029e2f5a18ac4a10b0e29945a983190b52147c17d937f0a1907ce0a3808d01e20adc1dc83bb07520ef41c5831507e616a42a681f2862b02341dd83b913464d944d583150116087449e80f1077a0bec2d48563128a01a24d5c08d07720eec5e649a381160d8c0a18896929f19ec9aa494b8ebe2aea492c72906310426c09843c81e3252c0458109110203c42b482170abe24924a5c08d077a0eec1dc81d90abe0d8c04585ff0212085c2eb873f85c61cfc21d49459caa058c7264939888e1a4432745d7afbe574211cc9210471042604683b9077604245e641a387de0b6c21d4109811a0ee41de8c2502120adc04683b91845042604683b907523054084808d07722ffc0a781a284730d6c39a41a3811a0ee41c581a30bae309a0d1c08d0772068c5f341098abe0adc04683b91a5635ec11c8d7d0f3a042211cc55f011a0ea41dc8d690346053c68941098abe02341d483b91ad20adc6bd86f50472042449c41a38b96068a49ec08b02862202499c17f01710ade2b582b6924b118421e42b7811a0ef415b80f3077616a215bc08b0ada02341b18897056e24940a647d187e61f4421d4925843a220439382fb00d2107430842b7856e02323c5c4bb090a4bda2ebc6ff0e8e0d6c3ce95e488330fc41f780b8856f10a430841f39836309460a8c1d08320adc61389330b6607ca256c4bb26e510b606191c288331ecc3d08d98856f309460a8c230dea583a104c4ad094e00ca074c7891a31022e04683b9056e08240ec842d06c6022c01680e90bfe17f42f680cf0db61b9c95592972bda10ec36783ef0831022e1048553011510666088c210d36309a045c08d056e0ee427e8e7d0412076404583f306c61f5c20c843a811702341dc82b709fa08240ec855f13560eec21683a906c6022c36c85690bfe17f420c843b0d9e0cec1f8865f2efe0c5c63a44fd808653aa20cc08d06c608240ec83bd0776157c2d182b7135615a42fe85ed05f6106475c8475290e345418bc2e5209d022e04683bd077608242af82b72fbe0ee41d4836305f6175c04581432555022e372844d0dd6011c18b8aeb01150ade04683bd077608240ec855f0b46176c1dc8363023a053418a8b01287617fc2fe85ed03460adc21d83ef017e13f22ebcba12eb90ade04683b9041207641b1814d160250ec2fe85ed03460c5420c85db023a0adcb9784fd82723d54830904f1ff600e4242952a856f39f415b4209811a0eec1de83630b5253140798209029a15340e6842908360eec1de84fd0b4914362388c1889fb354c2c38b530436419a18cd6eb0631082604683bb077a16a4a6280471aa603cc1dc851509fa12b4253858b019e022c10444fd811a0eec1de85a4841339f418b408b808e022c104442d811a0ee41dd83bd2d4e5f4c2af85a487d7044c06784fd0add0c66393872d04363cd41f5831886870d0cb6643eb87d610b40a78bdb0f662f8a216cc4f0f66311a1f5cbf30f662fea18ccbe1189a053c5fc422b895e1a4a05bc4a90d2502361b180b7011a0cec219822b027e20ca122c2c1185508ae1b180b7011a0cec21981d303b208aa120c7430b6e0fac3c5423f8b6e0facaf44239872e583a106c94b0bcd052e4a585e882132494b03408d816e04244198239041a02340a582412c162f6437c8be084731f6c4a240b980ca02e2106c0b7021208fc106808d0296090411c83f12e8626f45ed842d13462f4a11fc1d90fc210e2106c241011a052c5f04109811a052c120823907e25d0c4de960b06c6253c9f5823f0a1a042466a8ca51a02339c67f8cf30b6e083418541098a1a08fc046814b048208e41f89743137a582c4ec8319048a175c49e810919ed0c66b058241011a052c286831913b31bdc3818cea8633582c4de974304720fc4120808d029608fc286831917a610b45f089a386162f9218ccce50e0610b418c4751842209a22ebcd0d0ea233e41858d088a1b08fc1b1894f27d602340a5824104720fc4ba1960b2bae15b42ac85d70ba632845ee91fe847f02340a58241047e5d0c05b850d179e2f7c34d8be486171e9c185494f848202340a58bcc928b04fc21c420d8df21bfc68441f390fe0f920a5c1d32be502360a580b72c1602844a281d328ae268c076902308721b6c38795a7008e17fc09a938b094e02340f9820d24e10236035808d2df125164a281d9129d251605b960b087225143ef850d0b51251611f8241016e10e44ec97430bfe25124ecc5db129f4a0c786494599f6330c34d8cf4927b1ecc3d08d0a91a7478c7dc848323b51d4667c8cab0b6e3432286c1d9233d10b65ed8bc90b6e2f92210c0a705290c6667b8cd319f6)))) (q (q (ReplayFast.packedGroup 6 0xf3608196308577076419b833506560ce472282bb1cf202841e682bb1dee39e40ec891309ee121c9418e2102065eec78d8457113e14fc2fc94c31e6114febb48f3a879b040c23e84812ee213ac78d84a32ca903be077814c85db076466f42e9898e22ea15dcf291cf23bdc0478e95079a244c17e82bb1dae3a9c1bc816702e22f4a15dcef7011e0f3478084f703b25374110c1eb0c5e219cb2d9269114e0e54abb41d99cf207643168ef7008a358ca468beb1e5e5e9461e8e9f1dba0aa4a0641d98a7e3bdc316804503b2092475081391cf20aa411082ba83b3125c0ec42bba91a3cda0eccef7066a0cdc02282bb02060ba4176832b09de02740ec8649086e0a0473c4649820654f2316c4f71e1514fe27b8ef720d20984023972a89ef01dc77b44938ca64fda1dcc123060e2f02114c5610ab61fca03bc22900ee39bc248822900ee39bc08184eb09de12cc26585db1ce6182c30496171ca23a1c72582f18f12224a03bc04f1d560bc41dc932d1226029c27b859902060cdc19c84ef09da124c266807689ef1bb436e8f26881b182c24884ee87732ecc76083b9008a4a0471d891305023b748f181eb00720de413b886310522a444eb8eb287730bc47558337067201dc6b18edd25020a048f18e9f1d820cd419c82fd05f606740c183791a3a275c1838eb286334ed479c937c85e3040c940827d0502589c76e91e313ae2b6c75942b983d64b840f987f91036218c057815304ed065e80390f31bdd040e15c81030772040c1f3411b89a617cc0cb8a34820719b408d8e7909ae0ae408180450dda1b7448982f10c92589208dcf29023608a60478bb31cf1046e33686c502060ae408d82d528be1b8c02286ed0dd21b7419a8647045238d424c808f1cf25a8413e8799090e37dc6f9869d1b69046e336811b0d8a08a473c94f9011d046e08184cd0dc619b405186a70dda1ba436e811b0c46191c22383190cd612c42bd8f1b08860bfe29f8f1282370cac36e82b90d86200c08184cd008a0cdc17d946f04da0bfc08d8f3a85ff3634698962f1ac1046e15c8103008a0cdc19584cd05f651bc13683350dd21b0c3c9811b1b1e3594b178d3282370ae40818045066e0cac26682fb28de09b43c487a705f604e479885ef1a59040e15c86ed0dd21b7419a832b05fe040c36086c30dc61e4c401811b1d6219249658f371e76121c6c58d8f1b1a1a743d48d5705b635c208dc10305721b0479b811b05523a8208dc2b905be0b8416a810305fe1b8c19a86e90d861e4c3608079081a07e4023827b0236124c23086dd0dd21e1419588031e0221645a9440d8dda1b7432492cb081a121e4a28138881b0cac36e88031b5e36e46dd87a91e75040e0818f2887d74a3c91f931e87731b0479b42ff9cf20ae437686dd066e0ce417f8eab00ee244c1dc8487121a1b0432443b98572244c0818edd02063a7c17f84c71d56015c9e542ff82060bc678582b905e21b0479442f185e208a435386c500820cdc19a832b06723cdc722862f18ae1204aa28f1a85e30ae4163c913027108a615c86c31e51040e15c83011a1e040c73c891329ba3c2c0c981388207040c687830105721a9c11482c70c465d8c4818e9c858f0b1c72b805507d60b7cb6942c7866e0ce475592fd00ed08a6180866d0dda1b7423e8e791226333a081c1f91a1e0c0433686a70dda1b740818e790c924bf2081c301066e0bc419c80771d56385c7248e131cce215401c94db12323af42219581090618b431388bf045e093c0fd9451095a25bc9fc87f70556040cbb2874509ee08a215cc33513b20ae42668337081a0cd44ec82b9066e2af477b8aeb06560cdc13782ff0772276457586bd058e3cea57ec2b3017d103600a82b301790b1e19a86e913b22bac35e87931dee0b1c09c42ff85fe103246acd4711aa1e8c3da87bb1c112bae57582b9066a0cdc15989d9099a02fc37486ed0cd6028c57e8b5b0672161c0d08bc90d8e1f7ca698295197e3c025e4cbc929a61b1a5e4c2fd05f60a5465c8e5e96b70cd419c858703420bf417d81730b2a072414a94e51cbd2bae4ec82b901461bb43748337066a0acc3358afd0af6276415c8335066e0acc91e8015014e133405f816102fe524c77b8f1b088612fc9ee4abd856655fa260c48b1d450c662438ea285730ae477b42ff8d0e5f1a15cc6e3098227643538337066a0cac19c82b905fe1af47508e451e6e0a84263931700b256d440d8821077225bc43882cb1cf20c6402686232f8e19e44a3828707223c0217fcea10572390c15c80590d4e1b1c55e82ff07710ae64ec958905723a8478d8c77027127b61498c10857327642608337066a0ae4195804713da5f1c3438aeb1d425cac78082a1092611845ad8b532dd210ca5adc2fd05f630a41c68c2a96a70bf417d8d9f1b4a0e541c98db30b3a330242cc2fd05f62d6c1a988591b4636ac6e18dbf071a1bec5a9485986a60bf417d88591b7a36a46d0822f07221c0412a485985fa0bec3da885923d60e446ce4b5b9a6a34dc42c8d3896a708bc12a4aeb8982011cbe382871cf113064ec86a7066e0cac12486e304de562477b8ea109823c6a55ec2a1098e56d24ffc4852b0527ee25c88fb11b65d544828873248e0a8449893db01660b2cae283e115e616f402f87492aad27b6023840c93bf102416549db807e116a4eccf290602) (q (ReplayFast.packedGroup 6 0x1a9c7aa803b0d7a4184bce84b92d013436b449472988b190431d8e7d00a204fc291816d188916ee7aa979d0902182cbdb905880a739f473c851900a5033649b942b2a19014e31d86410c86148c0299067028639f473c8ecf17422cbc2cf938b208e2cec81085db20de41840668ffb0b7601ac2479380819b011481f8b0d0d76211c461956880a739e473e851902861904028863b0a4631140b68ba1300e41bc32180170ee2166c55d956f2fca03340298611272654a403285bb1ff5146629185192bbe04d218fc32f063e55c2307c60f1da5342e25b978e8a07005400c853b0a06128423a4d0989023d52682c7270add34066808c1d0f561ef46cc4d019b2236543d38d8499ff1334268849899fb30845ff82c118211f1e3e38271065a4a8a61ec0fb187a575a67dc64d04fe191a67cc441117533de45095da8e8b0db43a24cf58e9a1c243e3878499e71bd4678c7430ed533be1f881c9086533b606d897699d70d9c171893e99d31e743a1923899cf100c35382c51d7d3396143965c93f71ab44fd976499c32a7c3da8a9c99bf1f249514cdb86ba07f466a4cd787e20fbc05f4cd58df21cd2669c10507be26da16bc3ef05ae10ea667c7db10b10c96083832499874d342e14cc18972565a1dbc3f7076d32fe1e38d92995b0ecc1c04aad842255d20e9c1d3155931e61b382dd086520be2c385a48da30d743d381072bfe20bc41a92a5125a14cc368873298eb4dfc23d48d78e1a2162194c7250652235c9434c4fa8f61e4a4bbc34f2bf5259606e80d9134920c680481632031095638281ff04a91b6e491946287c704141f14621808251da2ddc3171a0913e645096e288df5a6ca25433d9bae37e41c88dd0861f4c5c15084c72771056620494ca82a31de435f827f1ca61a44b67864126ae1454a244115853a470204ec151028e125c04e860b022a49f427781e305c611bc081966b067a3ae404b804704d20d0402481dd12ee1af4ad68cc1086a15141df83c30db61bac326969e82a3051c24b809d0c16045493e84ef03c60b8c23781032cd60cf475c8097008e0544024949d087a481414985ba82a3051c305849708de027408a927d09de040cb35833d1d720124336860b092e13bc0a3809d022a0cf493c8151092e051c30584ef197a04540f1809d24fa0b8c23781031d72025c023923b2f02202c21a929d0fbe1f943af859f087a15dc27c85210c421bc20a8c147013a078c1718cac822b182c24b84ef197a051c04e815102b231e46609761061e045441882690676069a418c159092e051c04e860b18f213bc2bb8cc12ec2045465e848d24f21f642b8870d12ca040c91d978108de5c9c65f875f189e18844184c4f892e182c0a384ef020602740ac8c790aee3304bb0811508de5c9c65f87e50fb2085c10a957d079e53948234115868231d408a430f89965bc20acc497022e0c3c36d8158861f182c24b84ef197a313c187854b0fb24e2a63ac04704d10c3e24b860b022e051c1874c4f822e182c24b8147013a201c187c30f0af110be63a8c4e867b182c65e833b066a0cfc19e81e3085e0fcc6608cc30db613e4bf14cc38a8a54d42ea4cc18ae225542bb4cbf87da0fdcaad446f8e5a11ba65ec4a109d101cea2a80728e8b08dc3a24a2385121a522ebc7830bad050614481408baf574451185d69977380470187b51bb932e628f97749967181caee4caf8f321fb2005d2471106002c9ed4cad88521b1a655d6d92dba14543ba4ca997425ae2652c7830ef61b1a650c331065a069263cc36d06de15da63acc751aee1e746ba4c758f521e8c6cb4c4f9b3635e43da8d98988b5cc45d097f92682169a620c7830bad30f6bfa80f6985712a41468c278efe1a42611c77f051202da3bfc7730efe2aea5c0c6b909764cc2133c2671701306e38a831e945f1d3c5174c198b0627d25fec5e1291103b607695a6821f043cb8b4bf9917e22f445892470b6202ba5f8c22d057e094a5f7c3dd11312fae2c395ee814b0a140524be78a0a1c1a5eeca0f2d8253e45edc01517b30b5405e4bcfa70e479215cc03d018e0ae25e6c581018e4b825e5c2a9277d2f26126894497835a8ca864b5b85524bb4a6f4b53832253f42c0968295d752a4a7e4adb8b1e1e3468b85d4957b53f40c88581018e38bc40d4a6b97424e2a2c6c4cb0b1a12c2511c4ab26e24e8a4eccee70341275e14f8ee8933f29acae1481980b252cc40c93da928b1ab4ad9490585421ae447d8905120627ec46d8873118a24c416587af2abd23c6035848f249509060d887a1048106b61ab81ad28b120260da8898825f1be409788090e650c9e0da80d90f6a2264193899e90b30dac401474587f65c82186c70107360c32371c58f0b9d04b6083812c877b1f341de843480a703ec02980510c99192638795d88c6f1c3c1b292aa82330464a63462d877a1f6c21a43118e060c4429fc63711e221e2095c10709e2036c29a8a2302550ede1db83828a4b360cbde44f7ad32256c3484487a6ce190c99485250b3a58b21f3d2812e724b4a1e6c17b2aa50ce627b82bb1e150bb625f88ba85770aec1f382ed0c1639e477b82bb09ee040c37686dd122619342768f37050a4c72176c2bb09ee3bdc08186ed0dba0cdc19a832b06720f341768e511daa244c142864d26390bb61e684cd09920bb473c8ea11e364a0c24093b51d6d) (ReplayFast.packedGroup 6 0x58c233fd5c912d90f8e1f1867f1aa647aa33fc91323b21194203917c8cf71c6c19143e38ba6116c00e84490cf649c414091eb2f1a0f8a33dc44923b23f9490b893d244d174e00e957d0ba647acb258287088e10f46c089808ba711948be936908ca55f42e995c91c4e4762307d5eb21c9174eabe845b003a127c48993c90ba60b7c275847d07c5174e012801d092e02621f1d227044204e216ec5d323b2244c2e991d90cf6119400e9271050247ac16e867f19ee25b216ec4650ba64764307867b003a49c414091eb0d3e258c0538031004a127c01789590e6e25a43e3896d05c20b744c3895d045a0f8c4b38395131e166c4bd85df03622534a8983f3146a48921f1d5d701da57dc4c5894d131e1c7c1ad946107c624b23e3c1af071a210a39bc9590ba64764307801d24e20a048f580a70f8e25b40d787371087253407689668f8f0074938828105c20b74b26473792b200c400e8025005e06cc1cd897b0b36263a34fc01d24e20a0405382d312da19fc4ac81af129a03b44b3838d073625a41da898e8cff0e044b48391071a263c4b388a12be919ee00e8025093e02ec05e9271014e244c1698cad050225b44b491eb07220e344c789670e2a05dc19145d388ca45f4b9f82bd09ae174c3674661803a49c41df80a68ba7119415e85d3003a592a307c46522f9174e21c8e2723d5170635996ae8b77083c42b82528adf12a41418c268a7307ac126955c8a4f111c22484712da1126ea6c8c5688cb0074507906e88b7111c90344598e22191a0fec10706ba07f43994375855252fa184c52705e30e341cd8cd881c317d4b5940538c860c2431d94f71cfa190473c8ba106ea419c311805301c2404426197590b3e5124bba85db20de0bc481043759cfa39e431186430c8218ec029830901c255bca7b85150269038607087730cd20a248088e7d1cf22e84ae884590ebe0dd4232906686eb1e1c22c90210cd20a24ae886a70ee6413c808803f176e1e34837837520c2116c2f184b92bc10dd682790110ee62edc33482892ba21a9c01f85ef0c1e169481f8161053e116c453889f121e490c3518737097e05fc4b5905881c31dcc334828920220dd43ae87592ba21a9c22c902108ca419c5db81350bda038426586e30a92543a070c163018e413c01f906108b6227c45288a3248620ac46089f502ae038424d96a888cb40843538e7d1cf24f3441e88c308ca1414b55956920c1119681093cd1076228c4ed904e88b305cc3b88984861339f431d86411cf22e84232904700a640443218623018e059c1bc85390dce1dc42b7889f2486055c0bf8459255e0c222b7d04f0ade404222cd243115627d42c090670be628d408d95bf0ba6133c7fd852f20b20c5ca8143098a721dc43348741208e0de4029901102ce031c73e863b0c8239e45d084650c86413c01f8e7b1cee188c3af878708b241842b788a7113e22944879243105627d40ab8c19093616040bf90670be62b6c2cf906f0a0a1abc07080e52fe61a7c351810506120c149de90588adf00fc22d85050c02167a22cce7d0c76190473c8ba10a721dc4334875f0dce411c1bc805320221194321904f007e188c302860f0b3e40fc282809d0ade1a1cb6085bb1ff6116414e85c08adf181473e8e7914c62984b2f8d6b1ada4d4483787bb09963ef46b34539a08e0de4029901102ce031c73e863b0c8239e45d084650c86188c55d956f070e14e4330856f094619eca3246618c0a39f431d86411cf22e8434585150b3d15be2b7906714c259542589059099a507c7fd456f94c2163229cce791cfa40440638ba10cc2227c92189f502ae16040bf90670be65d64bf98539026a174c3e3856f0ae6051c24c4661a09e00fc22d84570a0a11f4bce83170c02512428181472fc911968238053202239f473c863b204205a423286611ff619fc83087790ee241bc2f1840b02fa060c0e0975910864e7449a90668cff119433f80532022408431d86410ef241bc4c484b30996419c2f082f093131dc48239011204205a473e8e7916da05f41c3837913c51986232867f00a640448108e7d0c8639e431d86410c46028c33084cd16d91986051904f007e39f473c90610ef22db483784d10bc60c5c357898888cb411c02986430c761904311866108ca028c8308e7d209e39e457c847d062e112426895170a764d4257cd021202200fc73e8e792cf6419c2f68ba115f1119683086432042413c0299011007e39f473c86231ff612ec23284572cf6227c45488a320ce491c40b88c126de13747aa85e327be41bc82c8151126e40fa232cffb20c240840b4904f08fa5e7418b806b11d64e04833811d0bbe1192330c5fd1cfa18ec3208e791742014c57c460f84fe1b0434845198d7a183a029ce7d0c86413c73c862300a63d5401d8c452042344c33090612cf61462330cc452042190c82780531eaa188c68790591676028c3304b3b9a1e4164622902100a63d54321904f0c462cec330cffb0306198259dce7d1cf218ec32084cd167619fc5b64b3b9cfa39e431d86411675343e68797ba9a27343c0298f550c86413cbce84812f764162687c0531cfa190c8278e790c7619043428d0f2f3a2cee5d08b3a8a3314648334d0f8a46188c321904f00a63d5401d8c4520421a9c687906f1a261a1473e8e790c761904b554d13a09e41842f189889a1f))) (q (ReplayFast.packedGroup 6 0x1134223831110871c2c323431183f200c400e8611044a11342238449100e08ec3868b9b062215b42ac884316610c465c7861316a22b1c18889ce8c9f1c2c32749e982061dd467a49e39d5a1dd24cec66f14ed262600e80a6906345140b190f88cc30b8421c41cd839a1984223904e8bf7180441844eb893e5d6c2b384ea839b07342fd82e112c125ae22684490cb917ee05b85fb11870a544b045fb8872007450741cd810a02dc22389870d524812069ca55171e58bc56340b7816e230c22380d3217e0a844b140d3804a278c05bc4471e163c3c2fd88c3016e092406983ef12d60acc1978bb7087607347e394ef051225820e6c01d093e28ac0e692d692d7034c15a48e1889a112491745fb8bf625b2461c0d3088e47023bfc22f04ad17ee06984470bf6470236dc6db176a1ebc5c146db8f761e8c5c345fb810a104405b82bf0efe100c069844722c21b6c4618adb0ba60ff43cb86cd0bf61c7638e8bad0f822e0a461c6db088e021420491dd016e0afc3bf861112d6230c3dd88e092d712a422684470d221a34144868e91c318444b588e112cd25ae2b58371152e200c36b918691c3184405b8249088e007401288e10ac2157404d8b1f137601f47e348e1888e007401780fb222625d406d894c8db70214204844723ba02dc162877f003a00bc30786db1016184446187bb0f462b2c5c3855d0ad603ec5aa894913a5230e5428ac70d0e0a24b178b8e8eff034c04284471e1e3c2c8e0877f0812477236dc7a90db62a22405cbb10f462eb236dc7b50f522ed43448baa88a70ffc951442f810a2c3c585879d0f662c4ca788afa84870aa414f90a8822b04548db841122a10456204840b228902de042842f016e114c36d840306d60d9c08a824314a91b6e04285d31606294451e87b914a9114e2238f0b1e1e25aa08aca5106ce2c1a05bc0d3088e47047858f0f010a114c05b877f0d1247742048a66816f114c08a80b70db61beeb448a608db702144c78a670c671ed44c5411588a610bc08a866d010a1a1c405836f06c2230c36d8bad171e2b1c37d86130c651b6e21784530d0e202c1b780850db61c7458587b315f51c763da87bb16fd1b6e0428453085e1a1c405836f06c2034c22391c10db61134225840916162a9c3ce839f072a2c4c4f48acf0b321c7495746db888e4774146904e8c6718cc47086da901710bc1a4811501a6111c8e0866d010a293c54e8a3d14aa2934308837108121eec30986fd146e267452586330aba23cc52185310355114e217836712b910be08a80d3088e47047858f0f010a10bc3bf91dd081226243448a3114ce29e4229880b14b61a745444989810a034c22391c11e163c3c3bf91dd081226243588b069313111c8ee80d32382021421a83ed0d620de4570442f822a034c04284a9085e2624348868d0ba62a3419d8b3b14652a3606984471e163c3c21a8c2b209d10be217895c93c7127c05e442f81a6111c8e08f0b1e1e02143668a8f17b22a3454f840923ba0a2461189e3085d2f6606986cd151e2f6404e826a951b111c5ec80d3093e306422991dd086a4a2c1f883ed145628d41bc8a8c9833111c7858f0f0952523a5ecc0d3088e47047858f0f010a12a4253844b22c2104454f843908760cec1f682690ebe55bc6114a9f810a111c5898b0f0f421e2457d85f523fd2a3e22380d3238202145848a9f22c233ac208829f151d2a7e0698b09088e1b348e08c1917b20a7c54f4c1990165a547de4b0987fa2c225ecc447004a127c60c82a117b130660428a8f0f76182c54b4a33949e0fbc1f98a330d3a2962121c7b114a504562268449047619941218a33088e034c012849f022a2f6605e90be976f0cbc9444b6d889a11245c4823b14992cee10a826896070dbc4c44af98e521d3455d430d86960c3256dcce1151d2a7649e8a5494c712642b4809494c311342238031003a51cc347c70b0c99034e34786c1088e1124530804501a612642388a6894c3111c51a896105aa258a34fc56d01291a3e34f844d095200ac24f8a630d1e4cfa34fc4471e151a3e042869f0d1e298c2258a612add298e2238f0e94c3021434f84a90ee21a424f1c031003a34324edd689043d1a7e226844719f61a2c38585d313b61a7c4f18a35855242fa4f1ca9b153a1ec454f49db89521a4416985d2931312a413888030e161a3236ec32b0dba200a4b5c4a9089a00ac24f933c9187230c5cd493d947a1ed452948c3972e1ed458148a59736210e5b5846b23e11f1e25385650ad6167a39bc4a9094e0dac75d84368ba7174c5d38ba30f6a2c1a34fc025093e0b4c05e445b88b6261a34bcab50f5e2b2a2ecc5d90f5a1efc5d8460f8c1e1eb43dc8bb48c1f2eac3d18ba68bb32c4c3d28b0a8ba7174c58787b11615174e3df87b9175911963df8b7e88b7262c3d8898e887f00c400e8025005e25ea042c08520dd0f8e253849f0bb10b764c186971325034e012849f17b1021616e922108ca0f8c042869f003a49c405393c92b9102161f185d308b6119421f84490e6e0a14145828d23b247ac203916d1f32183c8a1805d00761204126830703d6080442588530fea2054453808501a6115239bc01d24e11a7e00e927107c6174c142828b23b209ac51e94ef1fc919fe4f4839f25422c3a1f1c69f07c6119400e92710cfe029a34fc3e3003a127c938896d05c2) (q (ReplayFast.packedGroup 6 0xbc08a8a94839f07340e78385154e2c2c0428b130f3a2c3c313822302c20074017859707f10e1604281cd039e0e145858b130f3a2c3c08a83c6870b156411141cf810a073431385d9016e073c3d48bab0bfa1b120e7c0850ba6073431385d9044609ec5728ba3071e040c1c2822302c21134223801d089600bc0e785970eea2b0c07e8b4d01ba3aba1c2c22302c2111c00e802f039e165c56180fd169a0374882427b844605840e680b7010a111c00e802f070a189c31b85d30762165c07e83cb169a2b0c06e839904f6441231bc085039a0e14313822302c202dc00e802f16162c4c3ce8b0f0762165c55383f981fa0fe2313c7c716c517ee0a78ace8ba7202c3da87a9176915660b08988878f073404282fb0e2a2be458987a715f6088c22385fa822b02dc1d88223039a02144b682fb0e2a2be40178161088e00743d487c715da165c1c780f706c60f1c0a792ad022a28b21e3c2fb0e2a2be41e38a888a17088c0b0801d005e2a54285453f8e521d340818aba8a1707341e58aa707f3021405b81cd044611940b0844707f22c4c3d38afb0b2e2bd406e827b220a0e4c33f8ace88cb111c0818f11160e1adc19c43f98e9a1ca4226844708961dd455d871315ea0374882839304322b3a1e5c085089a1f043d487bf0796165c3e38b7b0e521d3408197588797088c0b08085094e111c2d083f9079644142058399071e43645658aa30be626ca1e5c3cb246a0864232814f1546037456b4465941a037450b43f9894e05842d0844d08961e0413d83cb0e5248d49578775020628940a78ae087972d5406e8aca84f71134223844b1d5e278a0e7c08504460734585827b0b2e2d3405b844d088e112c17d83b115ca0e3c0e783cb13960364757877522090f2e38a82fb02c21134223844b06c64e9495587750746398a0e7c161003a00bc0e780f687631c543a983b10f09073e1b1871504f605842238ae5071e0f2c956814f145204560e78115260a410a1e5c3c7150109ee0b084a70f8e2dfc394874d0c4e040c55d87130b41088e111827b07f207e44a481cd016e021422684470796191c36b871108ca2b0c5d6880b06960c348c3887919c22a945f88a9d042a2a02232c0b7088e02141e5844d0c8e1c4451943cb844609ec1fc894912a6073405b8085088e00c400e8225044e11941e585d30e3a0b7c36791c10c0a10448b043cb8f7e1f04223859b07962dec16f88c923b9119611183f900620074113822504f625244a980b7010a129c22384650b3616741e58b7f0c4e0b7c08a946705291196226844907f200741118031044a08ec13d8b97171a184c561870503f225245d6853f0619088e1fc8953016e02142238031003a4814232850b0eca156411191dc8ab31134223966c8a1709ec05b89530ab22522232c0b7010a09ec4a9894908ca0fe41088a850f6a2a0213dc3f9016e00c400e827b2f0a0c462268447108509ee308808504f6252412486e92d120fe40fc895306221ee43dd850a84f709ec1fc8949010a129c22392850c22201c31b870d05be167c300811484f709ec4a983f9016e11342238031003a210c111427b87f2184431b827b0dba02dc25388a52d12252404289530dba0fe430883110f761ee40fc850b957e2dec5c58705061a16642a8887b16922d9446684f10a1518de018801d13b6089a1fcc95307f2193caeb81790c6d193e1fc894912a602dc042898b0f6a15664c78465810a166c1e4871514ea1f1a1fcc94912a6073405b8085088e193c2ac83f90ba6481448a8bad15861d945408465231607fc4aa8a9c88cb111c0bd8465127a07fc815491587f228f2232c2df05250fe62ac894912a602142cd83f90c4e11945bd46278f861f045d143f9810a25242ac89530b361f1c394864f016e1134223844b02061dd41fc87c1158624540ff86271502255616f829902e2045248ac7c7088e462c1c6821915c90fe604283f90f8d232620491c087f3111c66f83f92cfe2b723e3c7c7170e1ea45bf47c78f821ebc5d8462794961f0452945599292254c05b80850ab2166c38486270dba33d44038a4b0f5e2962374c9530b36252404288d114a21f0c52546dd8e4e113422586978dba1dd2313c5590e12254c2cd864f0c46252405b8085088e189c3748ed90f0a0f2c52f46278e121c9c226844708961dd455d8cf50ea61a5c0ff918b071a2b743d78aec8ab3193c3118627158e034c38289490696254c042844d089623242cc8b5113d2183c2a88b6b09e2142c4678531150a15643e392af139e2ba41c681aa9193129c4aa859e8ec715842cf46278c4e021405b8447240a1d94327895312ce111c0ff918b02f640aa313c64f0dfa252404287bb0f72254c3138abf16f615442cc8b65169213c428588cf0a6251742b589c68c4f193c37e8949010a1eec4a980b7088e48143b189e9146e292c17985990aa2290c523872509e2142c46488cf122a14c4313830c93d302dc25388070e1a167c2fe86cf11cb0b7c4b0464f9292254c05b8085149e1134223859b0c9e23945b887c11719193e226844b0e4e193c5b887c30f5e2e2c4f48b90949f260405b864f131628f60428a33929227063da898e929307344b648a5900e1b3c38689c08ab3111c00e802f0e1a2d442ac89cf187a25222acc44d088e11242b6855904762294598464f889a111c3274311816e) (ReplayFast.packedGroup 6 0x1d840694369806e588a1a9c4a128c901ee000807a83e3072c0f842d78dfe4e22123c4c327fd08e63738f08844f1a9c81941ff806e59620e7c4b9104d003e0d4800e839b130c2bf41ab80722a420d1c16315ed04562268449047503f64c780d3810a07340698031003a0094017898b0f6625ea069c0fd0ad2034c4c98115034606ac07e8ceb09ca111c00e80250892194207ec0fd034702140e6845a81fb073408a81ab01a602dc22684490206068c1b382e319d608ec16b843b17622e7c55083f107da03f438f86f5046628b457681ff07ba1c6c565835115b2073a0ffc2e306ce1cfc32086c68347073408a81ab044e25744b8896b07e61ca408180b7006200941a983690aa6068c49f8247057a0d1c086898b0dea157c0ff83a9254a08e21d4c257090225e44ac88cb12e90d4e4b5898b0dea0d6c1a9822d075224fc21c835f129a1cd44918b150716259c4b08977077e035c4a943a9857a51c44a643538dea0d4c15e82db13422a64117947086a70d6c37a893f08720d7c1c583531516268439a892314b62c541df897701ae27821a9c93f065e0fcc15941cf8abe274a0e6c0b7039a15740e78329878e159c19241cf839a157408a836b0e4e06ac06980b7039e1cdc21b833507e62aec385856707b9073e0e68567039d087652f8a30839f07342ae811501a602dc2248329043a31c41ee8b5515965a244d785510ad629645cf8b6f13a60d340e74329835604540e6836b0fa21c9c05b82bd057615bc2ae8311064b26044b8845112e907360e6811483ff08b41178a98835704540d584a703fe15740ebc1d70b4d089e06989928447129c0b985a483ff06ac0e6c8d7094e167a08ac11512d906ae08a896d010a262c3d980d300620074012802f12f602143d981cd03a225644c9814f035625a20e6c43f03ae254a0d5c3f314b9034e069898f010a1e744c540fd8952129c19f83ed1295034e3c38085039a034c07e855d035608740ff8ac7016e11242a885670ad62dac59889cf08a20d3c5c79689135e29540e78b9a843b157417d821c83ff02143cf80d301fa15740d580b708922afc2a885670ad62d9459489c704460d3cb4489af14a22e4c0e7c07d08d604aa0d5cb510f3e2d2207ec0fd0f3e1e845bd40fd974e1eac5c140d3894e06ac1e380fd01a62cc207ec3c7020607343c380850f4203f45b8855d043a15ac1e38ab90ace157400e802f01f615745a089bf01b62c8c224855116ba073c5b6846b2235073e00e80250492026c96640fd894e03f40d5c5670ec503f604287a1039a073c19280fd11ae2cf207ec103039a1e1c2ae821d0ad61574557801d004a03f40fc81ff14da290c170809704d503f62ae85511672007401780fb078e113401884490356290c171823b168a11ac09c911b044e03f44f781d72b9106ae5578031003a09240d54325963e157458b41cf810a1e840e680b708a2073c58f421d8e4e12a4253801d005e15ac3878abb0ebe0fb41d4861701ee19220e7c0b708a21bf42b586110aa226c45558b1b01b6073c467850e839f02dc2288531106a33b41928a69071606a433041cd8f0e045405b8085161e07343cf855d160e2bd41e3856715fe11445784115816e021420181150f0e1e8c0e685d30c1e159c2ae83c716622d442288b8e822b04544c741ab844a58ba069c611171e02dc018801d08a22d443868807044a034a08ac0850f76073c10e81ab0db604548c386d7100e10ba0d5c21d039e02dc2ae81ab0ace23841ee855107fa461ca7887970dae1d043ac85ab0ad6201c1fc83b107be0d4c5218b45136a2ce41948ad686a711445268b89137e2d7456f832986a608bc083846b05ea0ca21fcca3f162e2c8c4d88b1b15a62c9c1a9822f0dfe041c39284f105ea0f6ca8c41ab810a1ee4226844b08925a2438589af0ad60f1c3078b4914a2271c5c98551255e1bfc1a98723045e2d94570810705ea0f6c1c889b710ea06ac3088abe843b073c04280b707f208742ae94f10c1e159c1e383dd966a2e442288b54843b02143dd80b7089a112436d8a97043a0f745ac872508265a24308880704762dc455a870d16ea0bcc1a58b3d0466114458f856d1376041ca9d4413810a10bc08a43f9839e02143dd83f9022a2a5c50e8413085f10bc5b883c7878e1bea217c623149600c400e8611044a58bc55a441387ba02143dd80b7089a1124b448611100e08ec5b88ab50e1a2dd4179834b167a1c8c1198451163e15b421789ba87f30fe4209442fa8ba04149274413839e02143dc844d0896183c54d8a250aba15441ee8b4916ca1c942178b8b2d121c2c528856b255e0d4c11682bf138e2b840d782f50722334c209442f810a1ee405b84510ace2ca21fcc1cf0797159c4b8855d016e25844ba845113020f1e3438310876328842288a16870b0ecc10c4223971611445a441cf8c66021207ec965155e035c4da40b7816e03f41118161039d073636d8b13161e1e8457d40fd816e1c9c226844b0d2e03f41118161088e0074053900902ce410a07ec1cd016e088c0b0801d005e580407e41cf894e16942ae85a6839b184405b4115822a2e9c3e18b82822b1ee43dd8b7a816f262c05b81cf039a04541e582fb04f71c5457c41cd816e270404240b7844609ec0e680b70bf610bc50840b7839a2c2c0e780b7010a119457c87150a1504561118161003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e2d585b3044625e2076c98f01a6022c00e802505a2026604a8099094e5d42049c5b712b1022e045898f021e024c4b0821501d9049e012849f0be1024e049810f0cda095c093829912c1049e049810f0cda095c00e829124e1024e0938093046e095c9b04127821e263c04581270afe03b2093c1b70662049c0d983cf0126022c4c780d30fd60ff43f9810f0cda08dc12b8025093e0ac405d85cb0349049e087866d04ae049c4b041b7812608dc12b82688367022c08781b30952113427582170e3224e20d9c361012608dc12b8750821f024c11b8257021e0cb415941a584ae049c14983d102de0682087c093046e095c0878268824f00741d980a70525043e087821512c1043e4c78127022a043a096c7270e521faa087c1f912da26044c186fd245623cc298830d021d049e254808b0d1a049c049823704ae111cb3880c323865cfc8fd4127931e034c045858c81db26043378986812f0a7c15490ac8127022c4b18987022a1a644c1408b931e034c04b8609012e127c27484970116095c069844d089208ec4c1896d06ce1f541378993046e0752045c08b01da025c24f84e901a6095c2538031003a0094017849710ee024c3e78555134e173c1a08237017a06944c9894d12f609044ac409381a6025c35e81b304ae09ac0fc8093021f259c10889608127034c3cd834b061a2c54491812c811703b404b849f09d2034c35e825706da15b404981b304d64a540fc8341029a0344045856301a61e6c018801d004a00bc4bd8975021e262c1ab94f2821f248449192a51426174a045c0d30f36262c0878967011625b2087c3512a164f62076c097093e13a4253975104ae025c24f84e901da0d9c25380d30faa0a542ea81fd0846009405d952f0d7a1f942268449047606dc0d980d30352135c3cd810f024d07f6225844903f90a5612b80ed06ce034c21484a719de1692111c44b0892045c2a241fd8a8a0d044af41b796c22dbc34e8a928367113422386f30dea1bf43238b8c821f043c4e985b31375043e0d980d30f3606dc49588e9021e034c3cd85ea83672ec42d98b7e824f262c09389c313a606cc4dd4127824e06de1ae8732824f24ac47485e9021f2dd45c3869d152d03b60d480d3012e135c226810304ae112c01281e301da1fb439483ff024e16aca19878d2a5e1bc4379838901a61e6c08781b713161ccc49588e90bd225f2093c257012e135c06981a901da1fb40f186bd089a111c992944b0dae191c584810f036e049c37a86fd171906de1ae83551615049e069879b024e04b6399898a824f06a4069879b04ae007449588e9141e088c2f5829514e5043e4d689cb135226841c88bee81db025c069810304ae12a4253844d08961c9c3e780ed0ebe1ce2076c1e307ee0e241b7849f09d2129c24b855504de173c1a08025093e1b7c0d382370179025e04b812d01da1e1c06984a7021e1d8c3f6410f825a25b404b8127129a111c224849900f2034c3cd825709521f8c2a7855b131625e44ba86f5064e07f44a980d101b6259cba488810d261b2204bc0ed089a112411d8103003a00944c189710a4e025c0db810f0e8a075634e8962821f260c3c3844b004a127c224895907c6043c4bc846b0b7e483a0dbc4490e5a25e42358f1e825b03b43c380d30f361134224823b0206129c018801d004a127c01783670fca1f9c0968527012e260c4c5897b0dea1cc4490887f047e1a744ac89631afe1d144bc85cf0b663cca096c0d30fce1f941b380ed0f361134224823b0206095c2238031003a00940178499024e01e44c1898b12f625341ae850d124224ac43f92b5047e1a744ac896307e235fc4bc85b3025a0f940d481b712d210cc1d6895283671bd4069879b16fa08fc4cd869d0bb22682076c0d30bf6183c06980ed13261f4c0dd896d035200c400e8025005e25ec0d98ab712b1049e2238449024d06ee018801d004a00bc0dd412781261262076c60f1326034c22384490f9e1f4c0ea80ed0932024c03c8031003a0094017898b12da25ec4b1894d06ae2fbc286838b073624ac4b08967256a08441b0831b01a2049a076c1d501a61f3c00e80250a4e025c4c5896d12c62fbc1c5839d073625844a98967042203b2307c257093e009405e8237169e264a0ddc96d12f606ec4a645fb8faa264a2f8d13f0569176611b90a28aff12a422684470afe1c2c10a8ca289d72a144ce8a7c85a31634293425784ae1124226823b11ca13ac168896089d7260c4c3869912c5095e4c780d304ae262c2ec85270d8613aa2ecc01d004a17ea12bc98f0be2034c4ae82bd0e5e1bd430787f30fd618242ec852700f2095a307c95d057a113422486c30cba149c4c180790efd17c6069860f0be2262a307c01d004a1f9427585270bf71a7c04c45f181a6257415e86f512c20b84169898712c608b434d8257132601e43eb975b0a4d17662268449045a08bc4b192311305174e2b1855712ea25e4b06850f12b20344bd4458d8c125d6a2bfc44d088e1a3a11cc589047115be255944485e30e6417845598076549a2a9c1731965142e37c850e890f112c2c643bd87e60ef2232c3650c59116e2f88bea864f0e7419342ed88860bb221fceff090d10de2668d22885f01147df42278f5a089a209c587173108fe3d0823e87f30d7466a43df8bda5fca1d8c709199d0ea61f9937481a7) (ReplayFast.packedGroup 6 0x74081808b0e262be406b802b124a0212014c505005602dc0148025005e15ac0188324805f00a4012802f0aa2024c018850501ae00ac05b808513020f7422887a91659024e01580250116112c224874d0a2100c606b802b010a1e5400e808b0e22024a017c0290a0a00740158025035a15d2014c0d7004a159c2a7856900520d541ab89ca8053022c01780290e222602014c0d7003a00ac042808b089a111c01487a92e962e32014c01d0206022c57c8029172100be012808b005e00c406e80db0b36265a018c02f004a022c01889cb01b2166c500403181ae00ac04287a900620074081808b134a09ec4e94031804a022c06c859b12a500be00e8103011600bc4c5803101fa2be2018c02b010a035c3d48992805f262c38180d7004a022c39a8923162a284c19083990a16166c4f94029803a022c2269756803b00ac04280250052022c00e802f013225b44c3896700621efc91a898b12b21574384856b12ea2be44a680fb066a036c0d7944f0bee3a9204cc08b05f61c5457c803180560214014896d130e1eb44c9402b8056194c012808b0f961f74093402b92d6260a012c02912da022c018801d004a00bc4bd8099010a1de40154099811602643e081148057022c087859d12ea113422580850eee1db40858967069600ac1c6896905fa0edc95786f112b2264c396872712f204bc4c5402b81161db43bb877b088e00aa087c08b094e111c4a985a10e26043c042877b0eda1de40858967073200ae0158efb23d2040c15d975b130e1ae48f1410b81161db43bb877b089a112c17d86f10666306c0858523034b1c9cc07410b894e515c085414b8dee0c2a087c09912f903f638a896681af00a44b64099805225b404587c30f5e261c049c53f132500ae018802f003a00944bd808b094e1134225849f15f21bc44c98a0301264792014c0d701fa022c018801d004a00bc4ba80990352043c015960b10660d7c1de894d01a2264c0d28465086a262c3cd87df0fc20d744c3897b01261b444bc854912e213640a58028834b022c015810f01fa25d4b058099034a0fc42cb81dc8057043c04580fd12ea069406b801d014e12a422680310056009424f802f0b2e25ec0d981b9067e0cd499e88c2836700c4017801d004a022c07e89750132165c4bd896703521e6c3e68993012608340d941b9821e022c07e89750e26035c042843506560dac57c898b0f4e264a087c10f0115026604580fd12ea1c4c06b810f089a112c21c876d01ea1bc4195809881eb0ccc19f843281af03f4045844d08960af406b87df0f9a0ce44ba89870e261db4378872b05b9035e15e808b016e0aec0dc871315f2264c108849f03aa0b8c17082bd016e0aec04581b90e262be40fe8085003a06942268031089600bc3d3898b0e4e0f1c2b2854b28e61bc437195f7043a03d44a6809312ce254c06b90f0842307f44be41d5842207f404281d512f9084615e80b70576022c0dc871315f2264a0fec0fd0116165c4ba41d58f56261a0ddc7df0cc106e607e8974836f12047ea41b3811602149ec87db1315069604580fd0b3a25d207ec08b075203f208ac7091315043e1e0896081fb043c042808b132603f44c387a5022903f6045844d088e03f4388974a81fb141408781a512fa02dc07e8249088e00740128449064a139453141ad865202da0d2c08501161e9c08ac3b11315043e0458031003a009401787df0f9a1f843ed8987132625ec4c586f901261a6c185896312d20fbc1d74093821e024a07ec505011625741d4811501fa049e16e898681fb022c1d4899305c61f7c94280fd010a02dc4c583250f4e25f427286cc81fb1a1436340ef81da473c356921e81db1acc069c6ab23ad026619a84328117022c00e8025013203f40d280d301da022c12b8031003a009424f802f0f3625744c781d512c603bc3f187cf0fca0c444bd899312da260437e8961024e0e741c881bb12a5049e093894111de33c2093c23f036e5252077c0ed01a6022c4ae898f03aa258c3cd81a500620074012802f13160d6c37a8733124624ac49688ef11d2226c0d9896d01de254c1ce81ad12b20fec093897b0fda06e43b585e70e8216ac3cc4127873a1e6c37a8733124623bc3e9899307c233a440489750abe2532077c08b12ba034c0d280ed131e07544b181b312da25844c58257004a127c0778127072206ee4b48cad01760ad2093c97d0fa6264c3cd81fc81df022c4ae80d3034a03b44c781d512c606cc4b689610f36262c37a835b0e66248c47782570bb61fb410883850bb625b44c589690e8e0f6c91c8899024e4a6c4ba81a903760cbc077421187160e4410c896883671e6c4c5898f0dea022c4ae835b0e66248443f80ed04ae00c400e8025005e1f543f3899312f608fc4ac810f07ca25a40d9896083fb1bd41ad8733124623bc67941b3803a06ca0eac79b00620074012802f057e25b43ea87e70fca264c4bd898b07d20d6c37a8733124221fc11f95e9036f043c4ac41b3875632b421041a581da03f435e852681a703b40458257089a111c224895d131e034c29386bd0cba260c11781a5036607e48e491c11f6a12044b884e512da034c3cd8a1b13161f3c2b689930376105a0d9c447087a26048eb94d923810696045895d130608bc4c780d30f3603b412b84470fca262c50d91d7238207e4317843d1301)) (q (ReplayFast.packedGroup 6 0x4764509840b0f121abc49183dc87c7083404783eb08420f8c14283fb0ef2144c35f83f90d290feea46842107ee134c7b543e3884217b41f185870142023c1fd87790a26141428a851f084e47748d991c0884f12d423f80410c42115435388a3196e23049ab82b909a6170485843fb8842023c1fd83f709a6108e7b591df217d10863be8fa687f711fc1fd85e323b20beca8643fb808211fc2f683e328d222fc430888b0b8e115428281350ec20fec20bd5c323b10feeae191b9081629221fbc5ed0b0e028450182b904724d5a1f5c3f707d50fe628f810887ef00e402e85ed07c60f6422184d7002642e4412908087d7083404783eb07ee0ebc8e043f7a5e2147c09a868b25010fa61f491d921f24db4a11882c87d30fdc2f183e903f90fde9d088111182138ca8e83e887d701742f6858707b216ac05083c5123251a435385e307d21de42898cb70a0a14542908a572a9a4d5c31188a905724b7c40b84d30246049c83b43e98d6647621f2c783051a592c0bd80352a8d0f8e3c1817b105d08ce119891887c30d7c18d43dd87f21f121edc00d02650f462ef8c7a849f113ca6c843d093231a2119c48300c655e401c84b5088622f44609247115606e4408924903125584b28947929661c8c119824f110e236429984f527e50f3e09196b6879724dc15092bc84f7018cb0f86ab117a5144923827b27dd0f1e92392ee878b00ec02e847f096a22fc45e88c10b8e22ac408954d08ae51e4b29936d0c625ee2188c31111110ef62038b66876f508ca8e43b385f64c521d7c6b303f902465f1809117a1007600e8ca8875b007462743ab803a28ba1d4c01d25f1046600e8118846b007411a4393803a4d421adc01d13cd0d5e00e874e861f00749e9420b803a082a15cc01d096100ce00e8032854b1acc02084b50886570ca4b88630ffe15ec45188c508aa25fc26d420d841a408212ad28f14fe5d92108cb2519f108361068211054a095415c91df1f1d0ae6489928323be12d42218f5d1ee23e1c03182b884ab0a94106821122d2521c4899283088612d4187948d06ae0954031839321b20ae489b4255a11a421c23f825486af425c1b39140861f3d741b38f86854b0c3c15242dd8d663c12152d16905ba0a941ab936902f619b41ad8379281245321adc35b23710d3614e818e854b0b749b4817b041a0d34844836705490bf625d82fc87335bb4b6d876d2eb216821c9c47f06bb4f5ca15961e831f0de42c0819126be206c41c886104ba057a02fc2a12a721ffc9378861104222144358909232e4f6c9af858505965714351818f00be1024aab434d86ba083425a834d070b24dc40d88612a710d9e0318b5a86bb083425a908d0b8222fc430953906990d6e8a88bb923d10d5e106909486ab24d445e4351896a533c49b434da116454417ec93728561702106c21109ae083417e434b86f2031c5ca43278eba0e1a17ec2fd23be0b7217ec4d705fa19b4061916086430a6c49942fd85fa0c3e969817b23be0c3a188d26f04ed0c3e1088f891f1654e47958bc085fb12e4108928305fa3e3c8a3916b22b6436c02193690152592c01f816122720c848a980c7060e218c1888829109e5434072845119210bf626b82fd061e4da40bd816100ca010c2219283064e0a9486a91b9018e0de41238e8522960cae432956d065320f4bbb4327853e1acc19088630ffe49bc41488c510d61704164913721b24544124803d060e0c960638b1d01290c86ae1953922690c461bc81eb117e22f4426888b2bce080415f83a0861f02a49f29162861b570c185d6a30b810bf67c48f971f1a02a42e08f8705f722fc17cc8612b850b761088f9485a30a7c359950d0a6e22fc4b78861084e5d92158d70f19210a968a780a9226509568458221211908ee14094ea8423095410883eb21290846108823a85474b9422b4083807222fc45e88c10b8e204422b8455010607ec70c429582ce2af213dcebd0466120cac084ad06b216ea12ad021058e08ea117c4b509065a04a3b94b51d7a56043098703118208bc408863506b2156211dd14d0d6640848b4823b04aa246445f896f22f658849784257a87614ac0bb940b160109568b084d7018652d445e9247126e425211dc23b2299073670c81cd1c3d08ee11d916904aa093401c808f2b021a9c35d8ed1273245f211dc25522d2049c40888c1101e171c1268039096a120cac084dd0d4e1aec11d85db08ae11543118505169645f212ad021015204e211dc03904764512120c457047f1d2c44f423b849a54c2111c6b32299087647e84de842f15e40db8576820b0a9415181051009084626b801322d108360228c9e83fb0a7c126899e83ab0a7ca68925483730bdc17c87f4836f1c5c590415583d6219c453889f0ffe220c0aa87f4836746fc06190ae81cf16ac0c6939e81c71ab4187400381ce000c07141afa8565ac20d6cc4b17be0e4c61f412f976e59c2093c48324bd0456038945f09a20a6c249847a821f53bc8e9410b8916545a07ec3c50c9100be1cd802e81e710a43f940dd82f63b8206dc9050ce5035e3968d04816f3a0c8b04099807603ca049c32b05760af4219408b86660cfc21a4085820e336a018c03108fe12147e74031836e4822017c701061a24ec3b4402ba3c611fc8f04029869a0952012d3f1251a5b1200ec01d005600941e5802912ea) (q (ReplayFast.packedGroup 6 0xd4483d4577896a1ae426f88c1102204a42e94539896a049c0b88ab32506110c35c84df117e171c4b788bd0baa19d4b5d857b0ec2169c4c88f7f0a0a52e47e24127976605c4093804d1aa64d9c50a91e90a720e14860453982e2049c9b3804d142a0bf486743998c020e62093c127018e2acc15e84d70b8215dc50a80c3006a3f2429c91988bef059c5ef45778b82049c0638ab30bee3f242bb90c08bef00fc2fb8539019a42922fbc2fd1ed9170609381711566135c2348e8d0b8117c60638fa51f3a17ae0b382468b830af424c813904d62f5c6048167049a3efa093c1712506049c0269367142a1702093c2bd2506135c2f581270617030c88a412795664a0c25a8e8d024e43ac874830b2a71049e2f8812705f2203a2f8c30d1ef117ae94180cd210106e603187fc810300dc02e84b50886514c35c85d5117e22f44608ebd2c5616042c2858312de22ac0dc88110e46184c33a947901021bf492c45e9885e3d8a2f3c7192a59176601e942e8bab1ae4a1484de8ba743ac0938f788b9712d473f45c1819a420a2dfc167018e07ac1bc87f9147516ee063803b283e5a940c8954d01b21e2a2dbd283220116ce35594768b1b110cafe425188d2021a094c03b00ba12d435c94532b0251dcb4088bd1182094438188ab102251e409494e0826356e4a5d8995026115feb5694028af33ed45c08fe28aef4dac8cc45719eca3d7c1108f6289c7138c850456d9ec2030c7d6453f8b1e0ae229bcf63202641e2299d10520263ee2298c0c32409149e9eb942b039d13667da901322010f762329050878b00ecb3d434581524812120c345067e06745024233a70e40420e6c087041a073412086ab02720f14119850e878b090409c84d71ff6003c28784d9207d090623f835d08fe19b426b846503263fb20e6c08720da021c12081cd041a413c28f850f078a178c2ef8b84878b120c28f95cd20ce17b409a85130ee21e0c83786af105a31ec460887d10222c04bfb901084830734043820d20da023c09c82fd0482188c73e903f1ca641bc2f181832b9d07360e6820d010e0f1409c80871ff6021c1ee85118906143e82791df1ea90f7604384d7002640fc106904f20ce477c2ef8f5500ba0f720e6c0871ff608340438139078a143c0e683b7808a40fa0e6c04108fe021c25a8443041a135c009903d1cba396c7a485df2c3659ec02e83b7117e22f446086310c5247642e388ab10225a5caa6947903f60732287c30d0271142e2f185df20d50f1609c83c51ff6142c286d1df209d142e26b8f5500260ebc81f43c5878a3fec022830d207d0f1623f85ab09ae3fec7aa8013078a543481f44f590722184bd644eba50644a2271c22123c9136e3b0965a88a34e1c8654423a1964e1c84043f98186433a1e3c83927990a9617e84b50d5611fcb0f88c5121e5d540c9803b100209ea043c2a5078e021c10ecbcb0271021e106813909b6021c21184d700260fe2043c6ab096a021c02796190a3e119c23e86230439021e106813909b64a0c25a844322265bec0638163057a19b4b9e803d057a1aac7e284e30a0a114414f886324de267c41488fb010e0392271d6ff026a3ee43b08307080e5c1a26dc6ab09ae136448c9013117e138c00984db2101138e88086ab123222fc26dc96f0a460fec4dc44d980724c421e3c2a5041a136409c963f078e227a26cc47f0cda135c355961f032622fc4b788390b8e4a0c2329075297214149e6910b214112c65ad8138895b0be440d4451ab863ed2120c04108fe090422842a5854a12a61b38138894f048c4cc446b8ef232dc52b42a5854a135c09c84a7219e004c2358fe323be4812253c4d708ca433a186c4b50619127ebcf961a8927135c232446b81da07f48eb44658026030a228c4b508fe0104b40415da38247fc0ae91dc889b177c0ae44498cce0e4a1dec3bd23b2102c8dc4435ab8642c2213ca1f14164fa4abd43e381420ece2c384d305710a96106808f02720f8c1d98427054a10d422485df08973f748ef91fe8893023c21385ff08460fe4224847d2c323f1c14f804300ca524461844498d660bec2714435811e109c106848300ba10d42ef83af23a5111e1d791be886b023c213877907ba470477c92f10a3e18e431f8a6a884f17fc3bc82850d7e5b3c3488cb7082f50e42cf42a5808211fc3bc820d082e177c15291d2882f11fc3bc9469117e171c22a850527160fee2bd941a87cb106463c43b780f211fc22785ff096a135ca349335117e22f408e85c711565534a3c85050a5e12642b843b3841a135c1d9948d076e0a14a1d84d709060174009908126da2044460882d21a10ede0098f6a87670f8c106808f076e0f941d985e30bbe480c8ef8fe087670ecc1fccfb523be47021f5c03d10490fa6ac5925487cb12d410683e50bc60c348ec43e588fe0834a3488bf10c2171c1f28439082e135c35783eb2372102c1f443eb88220fa63668c5e876f0edc2f183af23b10ede241805d076e47641eed3a10d6656ba1dbc48300ba0f7425a882d076e22f446088ab102251e49b6852f07d24bc428f91011df218e431f817726110fa694183e8876f0edc9d043dd89060faca3483dd117e171c1f243eb896a178c2ef91d9078a17021eec039090612d499a9469024622fc46288bd11820f142e388ed11562044b3d954d28f2049c318850f2372) (ReplayFast.packedGroup 6 0x120c25a819302aa41b444f934f1ca50946002825120cd09ee14a901084a311a40e681fb027200e4002805d0906110c09c851f12ae180480885812e0241b420a8825208d08c6063816701c907ee09c8067000a3d541b38d0283e70af419c943e830b05cc65541818d5e4342033c00500ce40fa0aac4431105019e09c830d000a40fc002904f027211a40e6800502aa1acc03396291ea9055609c800518ee3fea066c299258d021e7aa8005810e244c234800508d205c40e64005839a021c9b480cd2506135c2349487000a120c959847f11a609447bc40f587c20792043c4d708d2001404380cd06fd021e002847f08d203340438ab3039a0d140028469010e2acc0e68d53041a033423f86b928ea4772066cf2b0009021e002847f09064aea040c821053a3122002c0f505da001407a80cd010216dc3559012800b001417680f4800b03d40d48469000a354c0434005810246e407a80cd02aa058c0fd84b5088607ccb7a83790b0a160c002961f117e22f4b4883212bcd00161bc81631d223a3cb0f88bf117a25bc43096912bce5d94bb18277030a060411887670c2a00143699499060a221a0f9d2830d5613620aac1fb019a19b4040928309ae3dd483b80c323be43e207ac0cd250612d42218469041a03d40aa8a0f006a07ec13d805d054a07cc93342a582aa11a41068171260a04e2127c66d049d09ee0b893051766521c55984430ae256a421785f104a3059c1838bd12b4e0c6c1af823f8c0207920fdc35d019905560aa8469176608320aac15501ea11a41068ab3019a19b404084b509ae15b401b83510b0206cc38395a90a0a16cc854415588d20834040815504a24adc8e9415580c603d406380cd010212d426b844302aa00dc11f8eed2e4a3bac26f958104f622fc3fb81fb10a908fe0aa82a501990556234820d15660334336857881eb11a4106823f02e22acc066866d01024a0c25a84d708860b44a438a0f17664c1401a80f500ba0554ad4830b0b0222c493343518b96499a0aad07b02aa41d2168d0771766030c87c423f88d208340b88ab3019a4a0c25a823f290e283c5d99305006a03d4168830b0be62644b1b876112de5d92185d11123ca088487842d180c612d4221940481eb3ddc7bc82211ee5033606681a908d2073448982d1019a06a423481cd010203d48eb42d1819a0b44176c4690352244c0e642d1819a06a423481cd0102135c16880a902510b4604080cd035211a40e68d5323724a0c977881b1072060c0b2971922010336234820d1766033211fc0810b6d0336234820d019a05c45598081250607e4026930526ce28547db9103238642cc01b85bb045e47543838505047e52e2066c469041a020426b80cd024e46e416882ed1d1a04a2176c0c7156602041768fb72312470c0f585bb26262f9c8ea42ed80c6031c0b88ab30102110c3c1964b2d2a0a3401a82ed237e46140f592ff2a8d0bb603180c708864ce440d8fb50b7617648bf42d18102049c8dc92831d1a440a093d487286a47a2066c469041a049c0664129885a42ca093c16702e22acc26b846909322f5a066c469041a020494180cd0252049cad49077286a420a094d28301021604880943521ea0dec43482ec819b4a0c0408469041a04a4941808108d20834066803b02e212d43008251024e1c1c282958f2a990946031858c82534454a1a90f8824f43fca1a912a819b2acc7ba94351f05020606686b9010204a409384b509be231443888bf111621844b791df08d207346a986b9041a404c7df8469039a08340b186b9009e0d42094c127096a033435c84df118a21c445f8081111621844b78469250607346a9910908d208340e6804f0d720942093c4b5019a1ae426f88bd248e231443888bf111621844b78081024e04a403c8d53009a1ae4234820d057a4a0c977843f04a3101ca208165061504a61688081019a12d435c84df117e25bc430888b118a21c445e9247024e04a46a985c7107211a410684d7279a4bbc12891e507ee4f948ee43f79aa61ae49d790b484a312d406686b909be22f492384690102083497788bf10720b449e6816312de218444588c510e2049c09485c709ae101ca208b3304920a6c12893e51416134c2254251a17e013401f825108ad0b4604080cd096a1ae426f88bf12de218444588c510e222f492381270252354c234820d2506135c97782d120f24f9488242d1819a11a40938d5305a104a63368469041a0af494184d70252354c35c8469041a0af4941816325de0fdc21fc66d09ae14cc061853687ef013435c8351880e5104185c2490ce609461bc862304ee27dc1d041299ef24bbc0618f5a819b11a4040820d057a04a406681271aa603d48f484071aa647a402e8469041a12d4b9a812318aa05a440688131156211ca3c81c5037a14bc2ed85df02fe488c18c9419219d04a604080cd024e0af407a91df1fc503d66a984d726ce4ca4321828b087e16642ce87270e5203d434a87ed0d99049e2348081010d03360408251057a135c06680a90a61033604080cd024e094486790bf0102135c15e828b1aa6023c234820d096a00fc35994b52d0251dc45f86230a0a20e443093cd0252108428983f709464d2a094d53923c9049e066808104a20af494190812506135c054830a81032ecc09386b9156606a49418539010204a42bb804d142a)))) (q (q (ReplayFast.packedGroup 6 0x2c440a244ffa0b20014830421b8c2a47ac04f84fe8393072410d906a8c9f30bc6358c6c88ef184442c86d90c821a548d3827f0bf62edc945865f270a11da2fdc64f234e17ec403848f0db248b4ac3464f808e08542f846478f2e1e4419686d71005185e30b80fe805f0cb41b88995253a078c15b8567044e00ba23bc47b0aaa11da31bc2892d9e05cc4c245d78c0216362eb858d190e1e9c64545d7990231f43d28c7a878b12141e2446b8bfe11aa280cbbd0bad006600c850087af1ca41eb41b78e5a06da1a1c337068518d614f833883770f040dd46338a465d32318c4c517f1175e0bc85d6869f1aac66041598d620562095c34f02550d0e1a083428c5b58248b04629898e4f1a313c2c11859069e1d481a68c43011c3088271270a0dc404a4575841a459a27fcd891ade1e8c6c344fb8e521d5c37884ff09f615d2280c5010231185e2b09328805f31bc61d8c7118a61d0c3d1802e823304642a246158c222164a72460f82ce05948004609834e078a2fdc0470be301ac24792be8ba706440c390908b97170485e818322bd17060c8818721191616035852b091e16122b8c5710b821ee43df8c8c8b8331843d88c628b7700ec01f8f428b672cfcbd390710f82323a29cc539244110b62d9842c8b6f316463d87ad190116ce2c68c8b0f4232222c6c7bd0f56323a2c2d37f27da0d1a216c42d18fd160e02392c28af330946098395182915de00c97108a1314242bb87bf0f5a323a2bbcc870f52322a2b8cc89190e1ed462f456d988e31641c88c7e8a9f373c6e383951bcd089e11391e28a6f044c01943978a6e374c6e283971b9114fe65d853f1c0e1efc6f0453f8f721edc3d88dde8a73481c2428fe48a6f338c668839519950c261848cc7199a0e446644533989a32341c88c608a630774ad281e48a571cb4919450998be31843d28c64873701c42848ea2856f4b9c15b8391073630da293d7a719150f5e38992c4844f0f5c7df4197a00e065c70582270f6237b21ebc48523b90f561e9832d07da225c1eb43d387aa0f4c1af88968a23059c5e9450fac36533476545098a9211ea283d11323fe4e1c8b044d9a3a64404b22914c896b0164abc44a99ed60d347ee449390a620a403d446988d23512241cc13182a0e3460b44699a9a1e8c6a7446582be001c05a444b8d0e2d1a21fd4fd216110b663d87b118f9106e4ec80ba87f7059449a43f7a48e0a74a5f431d80d60c721eecca12bb50dfe2f185df24250d9e147869486bb1e0c65c43518daa1b821a2d18307d643f2134c23504d106e601e80c706f207ac0dc430b95664182182c28d2ba10bf61a691e281270cd404942ed8c022cbc07c813f0a461de4ade42d78a0e142448342cd82de4d8a040c08124c90a96376864c847b54548dc422fa3c60ef4558914883bf0e7469f41cd9fae53bc8e740ed8d5e489a068c6430619021e3349758810b470406190b080cf05cc20d81de80b744fc05e4005810a034407686ab00ce113c04380051eaa0bf41768919160214ac45f862300b503b60e6806681a3477c033c08500ce0014076835c80cf0344002906d000a021404381a9011e019c73e80531ca6149c83740d1810a02b41174085800a3fec04284d7047a021a042c2a5000a1aac3368085010e019c26b844308d2477c28f8ba51ab61b2423e8c730c465614b0f8c852e0222fc1768e771cf619544b780d105ae19c2152c1cd010b00147fd8085059a19b404381a90925021616684d7010e06a4182801309ae001404381a907ba001404286b3207d021623f808700ce0014a5a88bf06160a94068852302863b7c04283fb300d021603c81a909ae142c36683bd087237646ee8dd71936153c2b38ddb010a3792185c47f010e001426b8469093231b436685ff18ce177c83342a5861612d423f80870352023c0338005068a1de42ff82a506a252dc28297fa86a3001480842a58ef20a2416896a70cd2199ca248505054a5d621a2c1a909ae1b341868321877a0c5e21c8c5e861b1e0c511430b80ce00140294305810e06a400284d7060a19b47fd8465209d0c1600280870352023c26b8ffb0bda161c05183dd09a6108450182b926ae08e428a851285fb018c83385112af10bb680890131ea90b4614497d6859b001482742a5a96e39320e6c067000a49fc83640ed89ae11a418b4087810e11a41068067000a135c07681cd1ff60a9423e8ba5062d0a96002835d20d90736002804520da3d5435581cc81db019c00280ed1ff640fc03182a51abe0b72076c4d7000a030c076850f039b001425a84430906246445e88ab28f214bc4e893a720cd021e0438469041a07340338005059a09fc02993591ea90b36033927f045f08bc152c0051ff60bf4827425180a62c62117c005207d07ee334853e810f021c234820d039b001426b846900ce01e493f904f0076126473e866d060207e430081cd207e08bc0a88e58839b00ec24184b50d665434a3b88bd11821414455881128f22ebcb29408788d2083404380450cda0c04002903f0d660114002903f1cfa019c0328145008e051c300850f012a52d4124825b118a271443880b903c60a6c16641558bfe2aa2033c00508d207340aa8067057a0ce4a1f84a91ff5055626b81fb00f211a412884990906073403380050272419c82782bd0672180463385dd0b0241bc01c80051cfa) (q (ReplayFast.packedGroup 6 0x1e2425b8ff3203206341ce43b19a4e0f746f4439d8552564c1ba438f8bba31ea1b2ce050f2e0ffc0c38d24867b1384060c4d100e21e2425b85dd01810aae3c484b70bba083403884d109c2030645e839d296222e414d86530182528423d4189896e177427088bd1172491c00287890f3655040c6818900c2349ca5f85c30b8a3284aed82ab0afa1c9429a8de911b2103c44341db831a076a153c28305f502e67028fbd12b6191c29f402f8172486c05c802f067a0d941c791e50d7610241d88ab3054d0ec68f283b1252205c41da85f71efd0ed624286172a190ec67a99539090a2f021c7c2bd209a02a45599195088e3f121b2c0b9005e0cf48f286af06ca40f494881710bee43fa1b2c0b9286a419a153d1e506f2001462582a720ad0cf674684770972413481e86af067a3d4c00284af20ad0cf601d848503fa5a04249903081730e3c22080b903a316040e841d5853e10b20e8c6b10986075205cc1d10172473a0e8c02f0f361e241d880b908ee478c0228339067a1e6c0388ee328be5a3c21592c103a10cf624c84711bf64c947de895b067907466f491e3253a07446ea8383071a0d946e643b181720e3c22083b123c60ed481d92910152283c55990fd230600d40978fb0876b50d483043b188ee09c21c7d1f901731e6c2ee86af01720ec49608601071d0e763578526871f0a7c6db41d1aad6517c4938d0703a237a41ce838f1b2a383c1da8dd4895f123cb8540b9817207e4017879b07621e44b4d84ae85d700148dd42a78702249a05cc02f05d602e41538f9b1566409a153c045286a3d1a05cc2eb0d5e1e24017879b01520a9c7a480b919150a9e05482a685d71abc175857722fe1104242979f1a1515de35785dd098650d48158441090a0c52257c79712b64b040ca91a7017d0bae357879b01520bac81b803b090a342c45f85c708ae188cc06969912b61a32249c62306190bae35787890f3609fc17540b98f2e4b040ca80b885f713dc6ca42eb99163ef496082ea859f11f4b6f412f860e16042df837902ce27d441f8493107500be25782cf025e0bec8e6879b1e4600bc8d291e503d6056217dc2cf025e3a3482f412f859e12bc17d85770d621e2404b879b1d1a478c2048609258204bc6f446099b823ef46d8457785f60b3c257879b067242b4017918315663ec402c90ad0986025c0f592f285f70b3c257878909860bec35886090aed0b5e0208307018e0b5c0724609812e10b621695c28aef1e6c8178e6f005d0bee257903b059f12bc3cd866d060200bc17d857715663a348f286af0c12102431390bd21423da4242824d059e281ca8646278d5e0a843138e8b1f4a277c17c886c8c4f46547e28621849a56ca304d185215e13547d945d7856a30ca2bbc2fb0f3619b4180802f0bba12dc3578ab31d1a175c2bb860908121abc2708617918a18564388acc8c13426c0fe8f628baf1e6c3368301005e0bec7468ab30d5e12bc8dc85d7215242647b084851a1622fc430837a8baf12bc3cd866d060200bc17d8ab30d5e12dc2ee84e1117a491c1f48a6f1f3515de35784b70bba0a84af184e087d30aa41f4928e85f7419c2ee84b70aee0bec2eb45fb9c0a3ef46ee42fb8d5e0bea2ebc4af1fde1abc2dbc4b70bba138445e88b9291115de257879b0cda0c0401786af096e17748138fed054214e62708527918a146e487925485f70bec27044afa86a12ba123c0c7048d142617782eb046e5f8413644afa0c21e6c15e8339005e12ba26ac05916b512be3cd84af301a419a257d6990f22256c6fa44778f0605cc14196cf130910b6ac586a287631abcb4642e7898e07ac15492d8858753f44719488857f09ac0e68c0c84e31abc35891ce805f02a401782bf008e4b0c10d402f805e0afc138895b0762580c2c6859b03a210b416182e6876300bc15f827112b61422138c27111a21882138c0470d165a2413886110c290e0e94c852685871abc83042bf805e1e0c15f82b512b60b0c1d891d9244247ac35983832c0658546254383839232fc43b83831ab90ec64ad84af0a1209c4198832d06e2180430442c38f060ec48ec8cfd1842304494582c3182d0ec63c18477095e1424468861119fa120c8dc42bfa0de00bc15f83b112b6175a257c3b10bad0afe15f802e88ef1e0c95042bf84fe0afc4ad86011a0110b65f08bdf0f4a2f92173cbf7029e312a15fc8d105ce09c20e4cebf0392339c31341c998be0afc619402f805e05c49b3402f8c6e00bc32193290c2e146c4fe86950d1a4d5c13f96990116065c744402f8c6e00bc7de84af0392086c045847703ae235c21644778956162c2c4956f0d19072631b802f095e2edcb388fbd08ee160c21685390c02072434696bf0cd2199c79e975883933ef431d86412646193c0e48f3d1741072630081d70b4a15240e441d783ae167a257c27f0d2219a4b6786950c7612bc300859f1d125d62257c27f005e1a5432088591f7a10b6300842c805f00bc837421ba42e0014832402f8ae218dc393802f09aa086c257868d0cd2199c30097592d7d12be393863b0c8208543408ba102020ae210dc6470d2a1a4432091e70c02086a017c6470c6e12bc2fd8611005e1a342bb91e7056d15de04f86010b6d00be30881f90cda19040178802895f5a1c34a96cf0d2218ec32084af0cd21c9c3088807072615dcbac93488c2b) (ReplayFast.packedGroup 6 0x68a10ac4d100e2545c7518f030a8e153430c82e9042d068e8ef9061021e45c47eb920b00ba3cb47949221009e5864978851f0bfe11f4311821513fa354c31e91e31742101c72781a2842b3f5c0e68139042a00e49d0817729aa203c8f181652729068e7eb91230246068a10acfd722460da409c41d38832074a024c495121a4ba494092d3009e02840328aef0092085492d9491046a03acb914019805a0062087d1d32446043c19e838f2435043e911810f2436001445a920e821f0cf4135921b0d723f740878c0c867b486c19e9067000a5b5c907433da4460cf48bb438fa3fe3f7406184851702432a19ed067067a486c35c91ff0186432c25d838f1aa63a648f2438fa3fe0d9635c8320867f2434b458ea30c324baa19ed067009e486c00292f5241d0c86a6c8c8285ef1224a2f8b4724ee3a8a00ec52d0a3a0072179c62f0082036c9d882f305ee111218bc3db01bd036e35c862f01b50c1615093f685d30d5c2a387e90eaa13ec15c42c38bfe5fba141d195090a3e920e7c123178d07061498c20836f0ad46ac4197a32e062641182e8825701f4041879b031209c43c4812b12b649fc8ef826b039a3542095c79b04e202e4041812b0f221d5c562418981064cb403e906082571e6c70787bb0f6637a470688d710b218fcb5f407d8f12177403e40b98f3602e203ec6af0f3601f44ad8c8a80fb1abc63d800501061e6c03e8c8b1f7a15c203ec6470c2215ac2ae8567031215446e68c9d1bfa37ecb448dff1aa201f409540cb883e032a0c4c55d0ace117a065c3432631020e3cd802f0312020c062819722de47343588411019610e48f2829f06f206da0cbc79b005e031404181970d5e032c19041b79b9e574c6d840c58312417c0418197005e1e6c35783210312020c0cb81cf117e218481e95c32062014c1864083831200bc15e833905060a14a1d80831e4a45bc89082c323ca102c8b791e502d252347ea8123018a06f48b7817f0306431c00989272411031642280890356244c8d240838506062404180c5050a50eca4681b723ca102c0b285e3000a073c4638849038a07040bf83051f9e060c4938f68860b048c88c9417124e41fa0dbc28528761e0cb6193ad1aa605ec1e983d522b103160c491fe81070a0c142943b291a0af419c8189005e1e6c8af8ec9041a3e4c86f84b90d5e1104161803b090a06dc84980592b060a9c26f94b7010609243118505227a2da4a1e934901890bee26393b285070624141921a854f00ec1534283857a0ce40c4802f22ee0a0c8f2904d02ca1abc25c91e50816178c17d83171ff201147a99511060a22fc13f886106f640c218bc5e30306187c0e743059cea00ec242800528ee5a0482b85050c4650f49a280c485f71abc8f2840b0f3605f466e82fb2a3e011465381831ff10bee35791e5081633743cd898d1926403c0918f52850706240179177050641349d68623060a011400982fb0a025b1c78b4305839e22f47fc924703060dd217dc6af097216ec7a982a7890a5a020edc78305065b0cb678416832f00bc0c4917681971e0c06582c30e4e1e6c199833f0e5210ec0cb418983b60a9c0c4426d8bc209b2153c5e10f12130c220826d8b02061c6614189831247e20edc02f031245c20dbc013122615d4038826c831306240db841103b61aec15e802f0f360f3418b41b783121aec2ee802f041a06dc15342abad321e443ab82b8854f1e2401781db03121aec2ee879b079a0a9c204908b0542149c98a42a7857a10e46f493252582373c6d882a12be1076e0c486bb096e00bc0ed9569118a243c3c4970883b7076c10686bb0bba06da0edc6bb0f363fac3c482a119164b0461941b781824c520c4c02f0f361abc0c481b703b60f343c491b908720ef46f48797264a5a644ad84f7065a1a349f5838e83b70aac2db9088836f1e6c80b878906ca06dc25b85dd000a13840609038836f405c0ed8fee831306dc35784b70bba00bc3cd8189008a0a9c142891328760f349e480ab002a09b410682fb0f12004c4498f7a85f70f1463d86230b361a52136c04509a2517c493841b055a547c198826d05dd0a9e0c48045036e1abc017879b05560a9c3c48013060a0bec13f8c8b0f2e4c94b4c8fbd12b60cb48c7838e85f71abc17d4305896e177419e9044854f12dc2ee8283275a188c1e28e1b0f1214044498f42831306dc35784b7005e023c3cd82a7291a0a14a1d84f70f120e7418281890816061c1d841898bba1e2470281891ec641e424281231bf615a464e41898bba06340c494131c590c16a46823b275a0b0c18280350c465c6cb40439d8b6e4252182c30504760b0c25180150a550a9e357802f0f361e24153902105f609fcb468797264a5a647de895b065a1a34b4e838f1fe259e4814438f8816153a1b2c5dd0f360d9217dc79b0f120bea0dbc6af005e023c3cd8789036e40dc8a28eef071e0b0c21c83bd1bd253c40c38d2085870c140bd828d287231020dbc02f0bba1e2435781b7071e004c1618285279202ac00a859b2d0e160448542c3896e177419e9048836f00bc2ee87890d5e023c3cd839d291a0a14a1d84f71c0a0b0c0db83b50816172c1d843b5a16a3ee4882818d0246349c64e8ca12f5106de142830504764eb40bd8c41094619a43338015036e156c002975908ea3c1a161d48d0bba42341618f8c873b))) (q (ReplayFast.packedGroup 6 0x15ec2a9904688332acc27f43698646575c18d835f0dae32ba1a2c5dd0a710856002841920b507563ee95aa82d71e240ea402fa3be05ac1b4821527be00ba0b5d1df087e0da40b583450152001481c4345887e473a0b5c43f02d60014559903882d70da410a802f26ba10fc8de91c5215a1104031903b06d2010cb25816b068a46e221ac435027110fe8ef8369042a00bc21f8ab326ba00147fa80050d762accb4a84bb209211047348e6500be411221fc21506d200bc559935d1fee08541b4802f2d2a478c2048ab30d62415421dc9370c2a20821b4d1df06d1109e25d84b71ff10da65598368883f090c2eb4369a07e41b48278bc30616085420f93df20ce17741b4441f97860c2c20cc2e5000a2e047fa43f98bba528a1edc9032f310856559821527be0ba418543d5a7be47221e8d3df05d10e6623a95910a6d0d9e1bc8272842b2acc10a42ed88820faa10dc00520ad08568ef906f0436043c81f848f028e1de410a82ed06ce419c7fd9011208e031c0b3964086cf123ca2f96df1d4649dc1b3421b8436043c8308399028e08521ccc399074700148f843998ef22cbc220800520ae402c822833f818e17aa10ac60d0aa610a40b9858b2ebe60220a7c3d50ddd043e066810f23ad0496002804f25ea4722087c10f029e0e6406691d9024a00148e48489042a0cfa087c14f07320b5c066810f0746001402792f523be5864855820d1f5e56321d1d0ad2292477c7d89283063243f21ccc0cd2382030c08780cd05ae473c8a6808523b206342ff85df033e1aac692437d80864f8a16bc14f019a0df416b438fa1624a3c09c437d809e473c97a81c085af0b5c08780cd2382473c061837d096e3ed41c784dd117a491c21f438f888242c402c86312c3d0df62428fb485af03340a791cf2dae070214cc4b51fdd070600291c882bb1cac23c414f819a40fa096c4852c6d04968e780cd819a04949028125019a043c14c814f025a12dc0ae8d53038245942ef8d812aa1070635c84b722c2177cab488bf01ba17fc2bd8b79116105760a780cd024a04b408791610bbe05720a7c299038204940668171025a1ae40a7970505ae3f2c8cd824d000a47d4a2f829b133d0b5e15f8a44836f476c0b3910c829f04b435c810f096e0a6409280cd036e0b5c0b886070aa61dec214858b0fde090c15a944b264a33146d3814f1a350b5e1c790c2836f04b40668125053205c4b8286b9052206da14cc125019a043c09686b905ae414c14c901886ab2424b8442d7824a033416b82bf20a507060968399156607046a98125019a043c0028355084e1344106844d23b50d560e083991aa62acc09686b9021e12dc09280cd0b960e8c2ef956906aa58f41be4355918e21242ef835515aa42d21d1d08d0b020f6a1ced63d21690e6609280cd209d0e3e2c0819107b50b5e16b812c836f090c0db41c1ae7a07021bed08d02ca42d20e0c12d0d72070219ec19f0b962fda0cbc5810322065a096c0cd23f2049609683f9024a04b419e810f0d6612dc7f184851c8d0d9601d89fe867b04b41fc810f024a04b4061906d0d660cf20d7c5df035d07b6150935e825b0494061810f025a0d940f6837d071e43421c8c1871eb90e3e06186b90bfe0f4484a437d896e030c220837d1ede12142c085d486fb05c425b86070d7211041be803b090a4684a3b437d81863daa1bbc0052189089e7b38e15213d07b608781250d7204b41b2837703da030c066817107460e3c5c084a9044d0dde061839886cb030c1b290d106ca0494096810f01860ddc2ef85ff0d7231ea1bbcab321290d9608780c3024a1ae4096833d95660e62096c125018604b4087833d204a09647ff433d824a04b419e810e825b04b417ec0c31ff504b6092812d05fa0e3c7ac42fd857e049416bc6b9143104b60f6812505ae41bc214877b025a181c3f794d729a603cc0b98047028e08a439d854b0e7a0ffca538eb92e4e096c08882e90c961614252803285af07b4092810f008e1ae416b82e90be20924ad8886b208e40440b3893485af2cbc3b08e7713f507b61b28125824a487a0f4c0e5111a0e92092c10f019a0e4417e411f818e058c31783070266037c1d081e903da049408f837d06ee0b5c3fd42fd85fa030c86442fd873a41846a982fc873b030c21e94d9033e174c5fa43918616033408780c3073a432426290611aa6478c0778390881f26ac47d8009238d0e467eb805925a2251c040881b07225d021f9c30303fd06be0d7931486cb03341b241898882062498b43dd88820624b5843dba5c64d6a1eac7f307e61fa21e9c00520910ed60c48936871f12145c0400b871e002a1cec1cd04d610f48fc81a3a9b2302a066c39d019a068c1d8c00524290e7678a906d019b03340d1810f073a12dc978862317665b84106439d9e2a03321ccc191033e2fda1c7c9310b7a465a066d1df01990da6b1e8ffa819b068c08780cd20de0cf635c85ff18f6177c81042998bbe5d1a066d06f0346033419e826b0d72001428f94d705322b2469740cd83460cf4244860d0a3e535c066433d916a0ba60029058842b028c244805508c611843228214857f181c0b9842901e64d1ca6b423584d62ffa0d1d21f046a068c830817125e218f49108f291e5a0e6210ad6c71c3a085211ac6ad23be0afa10bc26b181903ce303877b01e5068e830804f25ea) (q (ReplayFast.packedGroup 6 0x12140ce820d276a4472222d43502e21c1c2f99305132214143b0954d114e171c48187ff025a5d94093837b214904b601d84bb0259098e1318ffa887f1604a3e426384c600cc24284b504c600cc19c843f084e1214238807d088a137a238c60108621afc3f8815103ed10fe019810520d9098e1318ffa87af114c09a426384c600cc0029059097600ec242906d07be05fc568881b248e171c45e84552faa1414289906e820b1aac25c84852c3e23144879755117a491c0c9805906ca02644009451020a2b42131c033090a587c45e924704c5027e26b8581093a565c41e89f1013d0ee626b824e873f41d4110907881e304e425d84850c5e219c078889f1146491c460950086cf12ec01d84851146171c4609773025906b619783310c1a1cf40d6433f800a064c8164205873e0812194c543279d0c8e268807101420f8c29e845d061e11ec3aa865b0cd5049605084cf275205c40ce4033824a00cc8e0412580660494019903e831f05ccb32403380663f1c01984771e2a063a0dbc1832705063e0198f5482a70aa435584bb2c3e514445f88bd001221849238af304f2054c05940b788ea3d0202ac711253e1e12019c055016e00cc0c781b68617110c02e83ea836f521c9418913036e083400291db221a06ac8c841b792264a0ca4395a9141e0054b47929d036e46448c590eb232a110c19f41b793ba05c494184ff290e0c2c8ed81b722090c2e4ee830b06f21442185d10d2222110c1bd858125a9063e9408913265a0a040c791e917664a0c1068005047f44748d181ab83564cdc1bd418fac3211f40c792f0837b0c8c29485e6836f4794221805d179900ce02a80b7014201c4268945f124e3b9c1568033290e4a0c489929d036e06f4187841b0662043418d823f21d644dc9c39194847f08fc1858bcf22090c2e1dc9112847f45448b18379050a30520dec913250613fca1a95a902e2049c8cc911524020de40b389e5025d06de05b8055067206dc1678114836f1344a2f82ad00e23b9cb638ee302e210ac09b823e816f015405b830b036e001485d41b789ae00140db91f30a0644342389435041a048c01b8998836f001402c84bb0d5606dc106954123de0f64886812303064ecc9be8163018e206c40f8505011220e442396ff03fe055c0de838d23b506dea4381712522476c0db891312a244341f5919086170014862805906162ecc1068005087d0c2e0bb930509610906b0c847d2da9063e31196d4816f015419c8f15016e063c281819d0a0d063ea1a818f12260d9a05bcf15016e42fa0c7d4870c02283c0b89291216a244c01a907b02ce427428080c7023a0dec1bc81dd0652219205bc18f097606742e58ad1248e22f405b955e833b0284267853d0b0e09041ef845d057222841ff8c75033a0d0430e418f8142521c3008a0f02e2244c00a818f0616133c29e870708ba20bc187847b0a2a196c1eb418f80b20aa45ad818f2315140e0258177014a4c141b390c08a0341eca4390b5122642740b380c7060e595c1bd44ff807200dc87544fb807200dc87a44dda1a62af489e44b59ff6419c25a9020895f1344051858703f60ae433385ed0a7a5d64289856e88bb17b4ad04055a09e015417443e5827240441f5904685ef001482d405585ee0152119d4e523d10456a8b847d2f2604520d6c6bf08b90156174933300a906063c687ee80ab0ba419c8055067212e495881ad1ff23fa40c093871fd506062448ba51fda4ac47f48b470c464bd400a851f03023fc4bb188fb11fe526c4278011026506b62448ba500b206b45ad9030835b2d1c311976312e653f20aec72d02b906060b9860107c901560d6851f25ea12245a380550a0641b426e85ff03ee060203ec6a709ae419c03e906e835b06b4119906c87cb035c65592a9271d08ce3c192b1197240841199066835b06b47fe805916b622d481a41ad8a3e4ac497a8489168e4ca400a85030c7e18e419184dd0c0217fc0be84af25421a140d683e489bb18e431f851f01ae51349e244af8b4e168c2958ba084c7098c7fd44a9a0de177483344a5818240f224ad71d08f5124e244970a85af1b2416b447989ae1a9c35a810e88ef00147e844759eae003c7a2439183220e42019c4890065096e3ad825a88cb031c5759176888f2d6c8a04445917a491c131443f8632446a0fbc059096100ce75180710146013c489968b014e07dc01989268833110c1f543e589ae47ac03e91e4879706448bb40758912245c486847300ea4c8a1b3c4d523310c2e85e84d523290b3e26880710a8214f420d426380b20aa4a6f425b8eba0ae210ad3b112e6465a0f1d4d9087a2fd20e9c06507ca074c04a41d78d5a0f2a0a2d1df005d03ae0b395390b020d9a019c0eb006500be0a28005005e40fcb6b91c8828b473c017c145000a00bc5598445209105168fc802f8616085421f8065008e0b3c987825b005e1a9c081826300ca0514061935d113a1b343038779165e051c55980051cd6402c4e294b71456078c28284a103ad0856185843f156600bc3668419088e160c10a4419956610647fd8ab327be411c1a6906688c32acc174444d8b02064423244478ef2181c08182892d2a559c2a994e7264a162c2c496a70fda1c9cab744458b0610fe21f8ab3209d10fe20c8ab3005e12bc83086a70d9a04e425c8ffb088239ec73b949700be) (ReplayFast.packedGroup 6 0x12e401d84850672181c3bc812f0a0a3c0c28a852128ee5b941c986a70dca1bba097c44129ae05548dc8161207a091c802401d8122042425c80330076121419c801d025b476435784a52fa900760b684d12d8e028c303877923625d14255839b0a0a0074a3b86190d4e4cba084c005012200cc242833901da04b40849283033a083485593b521f5042607683e30cd2199c0488587000a0ce40848ef10bda03c4bac9420825b161c26b803b090a05c438391b10a0a12e48ec827128ed04562c3845d07be601c29183d682130ce406a40ed812240fa065c03b090a53f4063819110362bacbf5951a813f135c25d84b703650246019803b090a113c26b83390122027c48994872506032c0768285286a4f24055820d002a0584002808701e222741bf9511117e231c2e3884908ae188c084969f093253ea084c0bb083605fc1c0951f066206fc18d81230906441a078c58707c6134c08440878d7e1de449785ff0d225b3c65b859f0c36021a076c3390066024404f80cb2506521c24280ed022a04b4106800506fe03c48f49219242244740b4840b15c6586a078c91301e104b607694871226283c0b880152d1e1e5c0968601025e02f495485052a9a229c45187ff118247a4242813d0d5e342c1bd91ae827b47a41bd91b4825f180450780152d1e53e415682d505a604bc39383831e7d04b60b8812d0942180495485a50a0a1d841d3954c825b283c00a968f01da1e5ca7c8a27017a0ab416a82d30c0204bc199872707065e8208ac3390066024404f80ed01964a0c4898485022a083400280f12422591488e4115867200cc048809f01da521c4898a0f02e253e43038431002a58ecb47811509424aa42d285050ec2553445389030aca4c9c353812d23d2553445387ff06f604e2096d4d90cf10456b478431017a0b543f8932706e24c6a076c0cb2506521c48995a9041a001424283b9047e47a2065c0a300e21344a2f89271dce0ab40658285286a02ac06c81a1022e48a4991934330160ae2065d45f055a521c9418913025a06a409e80cb09a201c4773892703420cc418d81172a3e4a74a2f811523d2120c16a80ed1ab904f6a438913250613440388ee7124e04b40d480d903420cc418d8117253a517c08a91e90bfe04f4169846d042504f62368c1c825b517c156948709a201c477396c72506244c01d84850882032c097812d29b238f2097c17129f204dc30082d303c904b68a091e921c604bc8bc40d9a8be0ab4065c07101460c3a04fc09100660ce406582e9013e036409684b90a16544403e9067018241ba096c0d9013e5b1c7298623078a419a04fc4d701b21104227809f041a22742428499025a01f483384a9062904b635f87790c0e10c415f87f30fde4c9409e8649025904f6303816d2e8a1594b1d413b855e51b2096c005084a411204fc0d9090a04b403e84b90076137ca3b8505013e407c0609024813f01f47718601124e10ac0a4841502fe07940b084b90882027c833412da04201c4b638ee32d1e06b2084c5ed084208e4501935681b30ba406ad6c7095d032e19c80330122035406584850882127c83340cb81b20ec406580d9041a419c25b803b090a110482c90110b02530c063834f283622ec44f84a9115a210422a94790a0a16d4a6b938d01f3059c82340f189ae121412740cb81b208340b689570a46180409f80f91a824aa40d283130195036683680d901e2408403896c71dc65a3c49384b9065e10ac300813702fe07940b0906708824c3480840f1a042148c03896c71dc65a3c0b6813d065e15fa06cc4850882587c0c988bd2d7640c206ac09101aa41b426b800e81ab024419c943f2041024613181090122035406c82852876108a06cd43521290356048810904c600cc242844f01aa0364140827d025a03c206cc03304c6042404880d5287603646a98451090a41fc287907881b3035422780d9025b53b41e240d9a19a4d4c85040d58076121422080d5050209f41bb929101b203c40968127025e4292096c4b70b0204e42428441280103c627190cc81b30e7c84140d5a9f24252048c10904c600cc242833900b20244142943b01aa55e42388eb501b2054423a912c81b3135487840d5850a50eca1a81f7260a05842328059088257f486f409180b204241318033090a0244abc922301aa09f407840d5890a50ec9da8059090a55e489440918212098c01980d9050209f404884bb00761214227844715a2206c2e3862d08ad024613e828100b200ec242844102e24a441b38601025a115428285a90ec204ec22291e901220a548d74091a3d20c1c04880d50bb1111613e8867027104ee948827d088903661318109287653e487080d9260a058423240d98066098ca7c80d922f605ec242926d0271036613194f928760424019847701b2031c8bc813b16a5036625d803b090a111ca8d8ad11036171c22a886701b2137223bc48521c6435c11090d2888f06448aa9179044244f2222c10509aa43d21bbd09721160884843410982120ce40198263088a06741bb4109867200cc1318447050a50ec222844f0bda067410684770d7e1de40848cb702a1042621086bf0ef204244974477890a4ed4002911f08eb178ca0b44478066111c1314471890a4ed2223c00500b20ce4222803b090a0414238827d088e06741ec84a7223911c6a1d8005088a))))) (q (q (q (ReplayFast.packedGroup 6 0x194c9ed93b70609064e08b84d7001e0af4061801d1ed5054e26b879b0bba1e243659436827b1acc25c82dd000251da08dc19d1ecd03660a98091822e00747f1400f81a60244a43800e803b034c26b801d057a045c06c80c30236121401d84b90d6651dc282950d118a21c445f886112de22f47458441027a354c33a876103264e9c09a927523c9064ea9c908a827b034c26b801d057a045c06c80c30236385404784852a1a22f40028e8b0882089c0ce93a72141046e26b82bd01863a2c86740d9890a00ec25c86b328ee1414a8684d7117a3a2c06c95090af61104b8040d98a0a0af406187071dca4332069c11b01b2045c26b800501a60af435980c31e9e3d5c7a08f45027a465c4109247121e22f449895690f0e11747a9413d82fe06341ef8f52824f0a84359800509721104a8682dd2e025e54462800100c2243cb409477126218ac312956309e623da08dc11709ae0074745811a81b3045c06c8f551d16135c08dc2bd05f9045e08d80051fa204f41e6813d024e003c08b80a902361acc25c844103263e747b181b71f15064e14f96f31c52389402f8f5c822f049c00784b9027a046c220819326ce05dc08b829f087e3ddcb7d8f8a822f5b1c00786b30cda0c0414f81a52de6045a0d2d6c7024e046c3368301095e3e4a0c9c1270236003c359829f03263e1cb798f9c83271acc25c89d72b86194c3ff8ea3118a59f2093c13d02e24d9c00784b90236110409381932c3a3e720c9c29f087d055614f9497085a16f49c14127827a19b4180812702363f720a8ce3f23ca390402f41498ca6246c462413d82363d52094c51301e1049e05084cf0b0e0ae433381fb02e217cc8d8856f14060ca208dc01d00761214336844109721acca8682a728ee22fc462890f10c2570c381811b09e622c208dc861053e59dc0844117895e4792084c10911621a8c35087490c264c82084c7210e461a9206ac4bb01a903660078091003a00cc22780d305020b34ab9843d1fc6536460f40d5896e3da2052c62f1921027e1bc818309ea206ca128009000e217c13b400f80660074048809f001e036400280a5021208347b380d51f75029622081171f1617a48f293ab0bbe16047bb9245009605dc05291e8822f036408d81650972110494180b7022d046e7ae80ed1f25045e7ad96fb1ed1042619c8033003a024404f800f033a03669418913085e001406c81091f9e3e847408f7a82134a0c489842f09a201c4a2f892708360ab41c08331022e0c6ca8b847b08fa4c8c0848285125e547c24140d9a506244c2178005088203641068fa11ef605941bc83eb06f6031c02b832a801f007404f800f1e963d147a080d582ca02de1bc81830235003e0518005013e024400e80330672035426980b702fa04a40078e392752049a007c4d7027a003c7f1413dad8e12bc06a4129803a027c7a240d59e8a3d2c22084b92e663f7205bc005013e024400e8339016e083445b8126816f02b426b80d5016d049e26b800f1fa5046e1548375103620e443080cb84ba055a04fc0cb0122007401980d302e24c14941811b23ca049c2f48f9d1eee160425b809e823702440698a0f006a4a0c0b89305019600740198fdd023612dc220858106f25554441816710963dcc31781eb040a19da076c37901d9046e0489435003a3f8a084c109032612e47d28f7306f216040b3821082133f7c7d48e811f0503b62c084b7055233e441188410899031625b80c48197032c048801d01da049c0b885e9122626447ce876104a903b600e8f4a8197024400e803301da034c50781710e0e4a0c4898991002a00d42828761021211f423f88eb1f42032c7bd4109874e1152076c091003a034ca1a8a0f02e21c1c9418913006a26442828f831f521d840b380c7060e0de40f440d3803a3d52065c62f056103162c083790421027e0c892fa813350cc08d96a100de2d3a048cfb5003b00cc2278091003a031404f80d323b2135c061848501da032c23c82a709be18bc45f88bd12de491c084805910020d9404c8ad128a208b41ac825310ae083ca7e8ef4821342646a995d52371032e22784d7025247542ee9712818b0244019801d018a042426b80c3019504262f6809109ae007406991d9018a410435a86cd18f6178c8a640c58122034c8ec8033003a00ec24284b90d5e51dc28287070189034e0488033090a034c076928302121362097c6c9021d0426076809109ae00cc00e80c301a6032e19c819d0195034e3cd809109ae00cc00e80ed01a6043c26b86c881a700ec24287070a0a12e40699476820b05b409f81d48197135c06180052396041485540c589ae030c82081051fdd007626b809100660424065801d018a02440198109025e4a0c24284d8825f1de40b8860726ce16a4282954d114e1ffc1c740c5818a00cc04884d70212032e22791d90d9a020a062c091021200cc24280c509b24a0c00e40c58ef200740488109097200cc01d848502e228549488e8d0152181c8d88015237216a4250858b01763b9c282832728960da4a3b83970d4e3aa200ec091021200cc242801d018a40f414c9016818b031481e900501963fba062c4d70972121422796c923b2031435384df117a491c81e94fd1fdd0076048800520720244084801d28be01c4268812da536106a00ec091021200cc242801d025a01c426896c70146) (q (ReplayFast.packedGroup 6 0x306060800f09ae2f0c04290ce826704cc0078005027e0c740a34133810a003c26b80c11786433c042813323d1051e042912e827f021417b9283223904763578344818b04fc0624117818a051c042917a818b021483640c1810a03fc90240af831a0dd2042c0af01fe003c26b811717860474062847902a203040a98193010a55a446388490bbe354c58690b88327054c0578117023a031423c80c12ad222f42ef81511aa658f41fd91b882a702bc08b811d001e135c5e180c5028a42548a680c102a2354c1a691568183054406284d7001e2f0c0a990cb0182474a0a9c4d7001e05148bb4151818a11e426b800f178653640a8954f09ae003c0a28139229a23d484a40c59226003c26b8bc302a212dc0078043088208ec941936902c20314b8a9108818b12dc09c80c5217206442c092fa82a3051c8bb800f09ae2f0c86580ff033e060c0f141479566003a093c1912619047600784d7022e2f0c057811d057a05148338ffb04b2408208ec00f03b240fc35580af022e003c26b8bc3023a09840939067084e0ba481096610bbe1384b219010824f049c08e800f028e423c26b8117178602bc21384410c0200b473e901117520794595816102fe4c32093c0af001e047402392c30435047608b80ff023a0af41498b76823b1aac81f811d022e5304093954f2041049e08b94c101fe10f400784d7178602bc213802d0642049c23e92dd05be2dda093c005001e31a4b40848f007e0104876411d815e419a08bc0af022e054c0a8800f034e0df40d680431aa6064c08e85df024d06b607f84d7001e0af40a2915f217a03066a980c123c9069e07f800523de1ae426b800f057a05141069569118e21242ef800501fe354c58691da82a3003c08d837d01fe069c0a881930bbe0964a769550823b1ae4ab488c71092231443885df001e123c03580ff080e51041249661013604740e181c5031a05a483d4193801e03fc26b82bd028a458208bc0af02a6064c07f800f1566354c4898479237e45148dc811706fa42a4ab483fb1179069e07f91fe832703fc8e0800f156603fc21e84d7008a4da40cf85cb17ea18b48ff85df17e617fc2cd8bfb0cde1b1419e415381fe413a0a8c0ff096e12ec85e412781fe0e7208bc0ff05d5030635c8116815f043c06080af024d045e14e8b33022e21aa057c00f27be054c057815109ae030c0028d530d5608340c981a5a8ea42da0c9c20d000a1aac8f09275281e21aa0a9c00f27be02bc6a991b902a2135c0618005041a42ac1ec90fb026705a405b40af815e003c08fc17b26d102be00784d702a2030c9ef80050d5608341ec80af026642dc84f8e971d3641f420396c511fe2404414884f111e047a099c2f30542001435584b9231a101c74940af800a1aac25c91b9230242ac87d862f2d8a567447d88ff248e20a44278133062e00240d880ae82a3003c9ef811a824f003c06093df01fe135c00290392092399473480c31fea0b9409340c1801e030406c813f808608ea06cc3d1001d030606080d912260ba208bd24724de247ca6f40d9822e4a0c08d94d9001e0114b6a847f01b1046e07f83a2822f135c08b82e5067d043e00793df021d045e07f83d2821f118400740ffa3be003a07bd02d036e3fd206cd0c50272446c8f080d581aa4a3a024c04500910356b1c8c90819b22f40c683f681834f7c00740918f1204ba007c00f018100ce3cd812e801f03640668091001e00cc35c811b2666035407b8f4101fe2d1a005d247001503de06680d50122003c01986b901ee122448680ff8c46034a07bc0cd1ed5034e14e840f0ce5033606980c181820332069c0d301b3030417440d38182003c01980910cda04fa060c0c1001e00148f892f10c46090404840c189ae0244336800f00660af436486b901823c5406940c189ae0244336800f00660af436480d90646043c06091fe81a70af420f40c189721ae406083f8812300140698fd1000a034c90a80f70152024207bc00520b2034e0a880d301ee3c5408b40f781a603fc07b800f00660af43598f4105420ad4619844b182105460698fe281ff03fc06c80d3022f003c7e340ff81a6003c019811701ef003c7a640d381a63c54836800f00660af407b82b501a6122407f94ef04d60a7c600413f916a0af414994ef0469036602780d88237003c0198117857a124a07bc00f00660af424980d281b31224958807109a2028c1cc40d381a6003c90240d3812202a4066c00f209d02460078033075e04e2047d43b0225014615e94ef042d00b6300816d1a82148c09f895700a20a5c07b81dd005a0fc40d3401d857a135c35386bb0199003e069800f03260a8415e811709ae030c048808f0d66007425c8441033e03646a982b502a20e445f440dba81e23ea048c00f0326023c0698441012203646a9819723c9036606d80d9001e023c2278441032e0a0a048c1930c02003c150808f0122045c26b82bd0d66007425c8441071605440a982d681b7003c0478091003a036c10a81911c7d023e007811b05420af408b84d701860694002808f01221acc00e80d3033a38cc10680db03063e848cb8d53104222547dd411b81a6135c00782bd022e06940618005011e007408d41a5801e064c06987070a0a04f423e800501221acc012801d097211040d28e331c6e3e846a9805f1f750696475847300ae) (ReplayFast.packedGroup 6 0x101c18240618d5a0a84263840703ae2cccae3886d10d606340c5896f248e236c33a979924a24f6cb3789310c4a0184af48a410cb1002e46d800a867f060c8cb433d856a27b2059d24101650cce0a282168657570c09c4329a3de4794888841923290c8e4ca853082df05bca4242f389960bca005c4c70015074e1df81d280a301e402840e78f36039a095c5ab02550c8601d84fe804f0cbc1a14019804e006218fc47d2a1d073622183b50af6073218ec06300b23dea18bc95b0f221d5c2cf4315898e4f2a189c19104450c3ea778818860b0e2c0d4818317d213e461643018d7a29ea17ec2bb1cc10bde3b097be813f059404f42f58bde20ba16ec1eb05b90bce2f78b5f075620ba175cf8d22c62f2489b40258d5a0092174d68b0b324b4a172c043122608ec0769283055e0fac0e042dd832218a20acc1eb0c5104f60f5815902790b5e740811a801f003c2e842d3a62e208448781890b7224c20e6c6ad0542018c49b95a3103a1e1c45795050b9d000600081cc845f000411740978002025a166c0011c750ac60008f28855f00048f142ad800239ba153c0011cd90a660008e70852f0004831429380023aca141c0011ea109e6000901c84c70004891426180023b0a12ec0010bc90966000921e84ab00047ec4253800246a2128c0012419093e000921c848f00048b942418002449211fc00123a108d600091bc845b000477942278002417a111c00122dd086e0008fd4842f00047e14215800247ea109c00123d9084600091f6841f00048fe420d800247e2105c00122b907de000910e83d3000489041e580023df20e2c0012019070e00091268383000486e41bf800243f20d9c001239906c60009148835f00048ba41ad8002473a0d3c0011fad0696000921a832700048b8415d800248820aac0011e59054e000911682a300047e64149800246720a3c001241504fe0009054827b00047ed413380023e4208ec0011f61046e0009192822f00048d2410f8002460a084c001235503fe0008fa281db000489d40d9800243ba062c001205d02e60008edc816f000482540af8002418204dc0012191023e26382a906f25f3405840858b4a256c6f8405f8f1202e200ec5c705520072017c4cf0b0e0ae2015c6c315050076263881b121202d4351817f0f0e5d3a007c4530b9d001635e83532361000600e800f09ae0004022814500561acc01780432c960df4106800528ea4782017c02b0d66135c0078001008a051425c9021000a41649ef848f20ce3a8c0a495688057003c000804500560df40e0402b801e0edc000c001003a003c02f82bd0d6600bc021964b010a0014047936702ee00ac0d2408f810a003c35982bd0002023c9ef90cb2ad222fc4308434811f001400090c4810b135c00782bd028a000484a405f803a0004007802f291a42c2017c0011ff500ae007806b091e057400e828b0142011c336830109ae13f41cc84a109464d2c320863b063e197cbbf853b011e1bc4105877101365a1c2a694490d99000600e802f018a0a2c0768085000a003c25d84d709fa02bc15086b3035e000401593df01b100ae2208f191e3a017c01540af815e007401780c50516003c27e936702c2021405b91b8818b02bc042800f05d24f7c06240018d660a84220802f03f212ec00e866d2a1a04f416e88bf118a002400088611162243c13c968109e60bd4381810881db02bc04280ff001e470408d93df035e47fa06cd6f323c903364879786815f0074017827f001e523425d866d0602021c174906f27be419c154811c810b003c26b8085028a00bc00e80a920410216017801d0152003c023826104fe23c41068251261d00be05780850d6600bc06681392cf2474a066c00f003a5234057802f027259e483340af810a1acc002801d001e4f7c174948d015d021601784bb003a003c04282a1035e04e406680432c9603648f284071666571c436886b10e2022492388c527b6138400381b101be13aa06cc01d001e0334021964b005e04e4042800527be0f648f0800f27be0a8400284bb080e2cccae3886d10d621c40449247118a4f6c27080070362037c88d40cd805e02140d780d920cd021601781b7010902be1ea800e810b0214002800f23024f7c05740c5a0ce06bc81f40af810a00bc8c29533005e02bc8c24085801e0074a46802f0976021427088bd248e03149ef802f015e419a062c0c5001d0216007801d291a177c17493df20cd01f632482b6805f0214017801d001e4084a468222805f1a9c087801d001e03fc26b802f291a01f430684310fe2045a062c01d291a0ba2042c0cd010a03140768133027e110425d813902aa453209fc1330882007400780432c9612ec8a58ec51d8e017c8f24133815a03fc89b915f0b824e0a076c0cd010a4082062c0cd010a003c00e948d2041021600780c500d6007407f84d7005e5234042848f2cce05740769067022e0fa4837411781fe135c007802f003a19b4180811681db40c40769028822f1afc52b8431259e11bcc0440cd801e4f7c10680c5801e03fc26b802f2cce003c00e80ff09ae00bca46905900c600740568131010a110400780ff09ae00bca4683e4818334f41184085801e007407f84d7005e5234827401d818204cc08b800f27be031400e808524460334ab44133810a0ec2062c08523ae045c09980c5001d))) (q (ReplayFast.packedGroup 6 0x1014023936b07364812059c08101665f047f18077010202cc0ea950f08fa4a0c89793b522f502ce0408077016605bc8f48309013a4a0c911804702620c7416e41319d02011a059c0b3244503de1bb96328167020405984971fc601dc94180b308fa45ec0238039079e44ba059c0812f86489c04085fd09de1a9c1f4804680ef41b402381f90166020436085fd00ee0af417e813d2fce02b407b96750262411c7aa827b20cd04f69d6835103b503de04080b30d825eec02381f92042087405680f680ef17f436080772c2e124428f840d09ce035c95481db02f90496827848120b1044e358816a80d75ac4150806a816740fc04085fd0102550c0238c7720b1020604080ae812f0164031842c8103011c0408125012e3a341574097824a02cc05684c7012e044c1b4805924c5044e0928ab302260614228813c830b1de471182f910364c5c0f6821a824b06dc0c94113836e05ec157817702e2058405980ad1d82070413081b10542031ca558223024a06e42ba40b3a86a064c142943b04c64d8c0bd82af251e21941bc883d06fd0206023808110362184947408181024c7c12a40819566091c040824f031a02ca065ce81048102ce9c180468103477c10a8043008e4f7c128806301020abc11d8c77047d02061ec824105da011e09c80470102032c12382971aa60abc26382a9022650ec1208379030602cc1bf4113808e04e404080cb048e0a5c6a982af04fa08fc207882110e203bc93a40cb808e04e404089a3052d027e3008184810302bc9b381611aa605c41578081098e064c0c193b3103620e443083790552032a040cd53055e4d9c0b880811226027c0d89539069a1ffc111882127be0cfa04fcd53055e131c04f40819aa60abc145943b26ce05c40b0813303ca031c0c184c718a1011e09c804701520202066c239090d02060408047122602b40668ef72396268c6a9819d23d20ebc8ea40cd822603348f441139aa6011a066c29d008e244c4d180ad056a45ec056818a8103011c48980811aa647a44d1928326d20584be084970bfa13bc35380cd2206509c8ea40cd8876101c1a6917881033f8c040804707b2510c4d1912f240a12041ce4081a446011c4898d53076101ae358806a808f011c836406b8a362082023c475207e020404e804700d61a9c35e906f0542408420894ac80d7011c1508081013a125c23a85fd015a0e9cacd84a3056a24dc410887100d636dc08980cd00a6469c4ad932b0f5e3702089c053265d033649b882110e2409493a8053061a47aa035c4a30d62014c997906e808f011c35386b12f7641740298e670829011e1508081013a125c23a80ad008e5eecacd839720360ad40c6819f1a35011e1508081008e027424b84750bfa02b435e80cd20ba4094264801f2b1201ac83582b5041206340cf8a0907310336066810188e64162066c081013a040480d90572d62033441041018d7a011c04e84970bfa1324ac4806b091a08240898399045659a4080420980d6148c0a192a72fca1b649164113ab22044c0be83990412005c2d2422b89920fec3c1828904560e620a0c6eb0db218ec0a040819eaa17f402984771cf239f420a827f0d82020414482d12d4e105a23cd7590b3d09fe029830d0d2a09fc04044778ef21e0c23a8081898e016481f906f208e1ac4204808088eb014c2fe86c104fe4c7493544738916007a17ac481074507562c385f5099656b4a0381710e0e0bd42a4856303aa003a238c7890bc2378a237c5f50d8e584a236c56f08ca173a1afc0ad056a4c1a177d57506360d7c17744658b1e1d5415c44618dd619ac24341b9888606e222fc3070271114eaa5813888a312b498b444d898e0bac9fd81891f0d112e8ec914317923e62223c4410886456a222d3c3262d10fe35896ee886b0fbc1fe87ee8863131ca689786867f24dc19f415182a215d2216c28327be04fa05ac4c72b2602d2215c0590542568a213c48b08e5109615c842386ae5ffa20fd595092e17f429189eb09de32f4942859e87f717f41fd41798bfa148c0bc863325523294276430f861e11f42778cbd194a16921fdc7830c65007e475801f07f5106624b97c2882b1af4235433f867e15d2209c3772821103e98b82a104aa5044924824f27be09421fdc47311d64f4401743f9a3be08321fbc605197a5d845d2851f14e2117c2cf817300a90fc65db812087cb5ad415743df8d5a0b2ca4a86a287af1ab40fe4203849a00e4408884f04064e8218cc489028d05460a8831902a50f560e0829504450f4e0a8813304360dd40f243d1813a05121e2c439045e305a1dcc16d0a462d7a1dbc52308250ed61bc8676876347a41d7c34d23ad0eae0c18bf4874f125caa443a3a93e5fda1cfd487052a0aba1ced76f101a5fdc8bd439b89024852189c0ad014e49c40bd8313033e57241178bec872f5eec82b439382e20e46b828138871f10440404383813a43821bfc0c702c6541a1bed37906ef0f1c40d4375818e058ca0f431383060c4a184c60b2a850bc626296fa83031dbc0c041df86120bc40ef4327a3ce0c9c15c4371a9b208321b2cab3290e4a44157836503c90da60a2811c86cf051410d436586f2160426280c702ce2174aaa883f002255da1acd4d923fd0d3e7e08fb918ee354c7cf43458426083c14e85c886870abc6a9811a860b00e401b90028317) (q (ReplayFast.packedGroup 6 0x1433682a108263e3422684411aa602347c540f9880a268c7da8fc7000a1104a6c91ac810b002c01b80c70b0206440238033016a02142628ecd15d60a5407c881a823b45446a982ea81f3058420286032e0a03e418780f72a6e20c207cc005237208f44a240f78c06154ca3f94d70ac632f205ac033010a180c02386c309de11f4bde84c90942244c00584c5000a19b420280b501ce111c3169161007e5bdc22b40e782e258ec2b19466816b011c0198405010a180c20c86c309de11f400580b5276a3f1a05ac0470066001448980850c061b0c277847d001600fca6c84572b82227a042c0470b56001433680ad010a02d422780e71226067c0c881e281cf03dc0738085229903de00280b50882131435682a129ea039c05a8441010a011c00584c501ee47ac0c8808c81ef00146a9817b26d2112a073c0b5098a372c00540b5810a00cc02385fd080a481c0739160816357e48ad4085808e00cc0b88605098a001404280b101221a9c27684ef2b3211f426d4091800a18bc2208091288d02c61c98046810b011c056808500b22ecc002920703221e243548a35016902160238033141e00d40b889a315662ecc00280851f963e7c35483e8810b04e400286050c5e021423e8a6509de4aa435380918a0a19cc94693f0810b00147f28fc70d52126a019c033010a064a046c167261900ce005803308820bc2019c085008e16ac04880b1035a0234002866d009e00cc18940b181220214023800b0b5602c410582350542104a048c085008e002c2d580910162085c021891304760b5c15740b1809e477c97a83d28123002c02380850b5603dc105804f04760f541574085808e002c0428091073e06b2048cab306ca0472042c2bd000a19b42d58091010902360028bc9008e002c2c0829503120d0a042c0051262244441181ec808f011c057406ba042001435682a12d6220844388b33208d011eaa2804700d640fc15484c507a25324058881d115e41640028f55179204e4a21904f05a65202035d021000a002c023903f0bfa0aa405682b50b5619b40c694111042243c498806b07ba14345f4833d19425ea4a218bbf02463d32035c5af1861011e00580470d8601ac20682bf098a413c220819101f24c32035c0470016106436197bb29920df48104047801601ac0238f5520de00142fe8037011a021423e9021209e110408f85050ac611544fc88a707b6411a08fc005023e1aa42d0857b08610216837808d0bfa551401b80590f1213142d58cbd209e41642208481023e16840428505261611542d688b2823f13140b08126811b0014336849107ee4082035d06f0bfa039a023c5fd013a4084073906e80174044023800b12264402005c0472202098c023800b080601ac1c18159290e0234884406b8b56098c0c681a9015a067c0358405222501ae002866d089e078a023c11f008e01ac4d190e0823f011c005840700d6354c884406b800a2f2409c4047857a002c02381e523be0f440fb81c107ba01ac203857b038603741574047808e06a455989a302623dca023c0471ee21014a2d8447032d011e00582bd00d6011c2038405023e4da40bd9108823f002c2038f791eee06c41ee4047877a047c7c2400ba022098c02389130015011e09c80470016551409e831d062904f6abe82e12fcd002e0059100816716041ee4047a02202cc002813d1aa6047c0c580471ee61014356842b21d61e240c490f7036315ec06e4047808e04c20c5c00501b22f240f2413d816602b46a9817b290e06fc8739369080a17f47ba90f900b2110415a81eb05520b9c31485b11b5902ce88480b32021002e00286ad2656002c43540b3816604f402381598272244c4d190d4827b0af41af40b3acf202ca098d011098a00143568bc9080a17f40988f711ef205c422091a1004904c68088405098a0014559970321b102ce808800503f216ac33680ad011a2acc8ef90d90c5e067c0c8843d1a3d02368088005010207040f2860102e201640f0817f02b1020620295451f02446c889807789020882023c18d035216ac056819f17d9001604085fd000a06a4059808100ee011c0fc80ad080a04f409882850d8249ac046816f263a1df41524131808e07e404080770166053c1e68005035210e4098414f880a1de435e85f92a7a13b425091a728925a6c2b0814e826301dc05983cd000a02040c583bd0261062e3bc86bd2a7a13b41149804826302b415a8130827b01dc04080b3079a00140d480ad291a125c15a84ef0d7a0ef421c8130800b02cc03b8081015a17f409e94351d1a07540b894f9000a062c0d8856309de32f43449778836353e40b894670b521a241a9418b864607720c2d4f902e217f4343868b28ca5664277416badb21dc4341933d2eb24aa209ec16b06720204056804703f204f40598077229a05be2fe9283079a101414293630d8249ac043808d263a14243be859d10b2263432685730dd65a14a9a416b808e04f4ae187ff10424c5c7ca413d810201dc559945b008e5f048b4928f0ffe208415483cb297904c61548c2c816701dc04080b328b63f8c0238081016604f4bdd86a70c4102ce04080b300ee04c40b591cb1f6e5f0404e928323aa453c1ba910282d705ac63b804682d704c403b80811fa60a849b497c12506058490894af223904c6098813d8166475a098c08100ee) (ReplayFast.packedGroup 6 0x1b1c35393df07a201e40168025003a0e2c1db8ca51dc24e5c0b0850500b2018c49b9011103600fc06395b7011203948108005098e005c9dd80d30cae00a202cc01d20b100ce00e800b20cd00b600e8017001600148ef802d044e3d4ca218bc9206100b600e959f015d0096827801d802e0014336801d004a00b401984052f82075408e8033080a00b401291dd003a00cc2c38005002e1ab40308bc900b2101401284c702f6354c770838f2335018600e803303aa5f04202802d004a005c0568e31033a0d3a019c02d004a00742c385ed002e0af400282af02f6354c7708a7102362f2410b833327be0d14105402d804a007400b82bd005a00cc03092b706650186019802d004a00741ec8017000a01848ef807502a2075c0994061802e001410b820b27be075c1094033805a009400e8017000a02b420297c103aa38c47c6819d03ae3f02016c025002e0a8400286ad003a4c5c4108871166600b420281d522c100b600b80050d5a0a8498b882110e22ccc0c9801d004a4adc1064025802e0a8400286ad098e00742c385ed00160094265802d262e038c2158945088a206c410881d0f0e25bc438890f115e173c33a852f07be52044a188f92ac900b60168047003a00940ea97c11f2900b600e8005004a0754be080170d5a131c2f6802d02722f24aa593b1012211f447d817b248e01cc49b8fba805b007400280250996005c35685870bda354c016931701c610ac40e86530f0e22bc21385cf0a5e52048f0402d9aa60074be08fbe804b0074012817113221d8400280170d5a036c33a4025803a005c00280ad005a00cc02382af1aa65bfc2828025029202e40ce4033803a02b42ba8ec1033900b601682af070a005a016c017000a1ab400e85ed02f620bc49b87612e82206a00ec01d002e002c00284c70d5a00cc20285fd005a47940bd8d5326d23e940488fc4805b00cc202801d002e0af40058005005a3f141e8945b22be075c8f7402d80c2011c0164061806617f400b80050d5a131c00e800b156605c44d180911f49011e00b8061000900ce00b801d057a002c00283670436088c8ef8211006601848f240338016007410d91df0422005c0028d532dce045a00ec01705420014005801d23ca1ab498b882110e22ccc0168171006500766a9817b002e002c00286ad262e2f2440d811712de10142fe9195031215ec4ea85a4802f005c00e800b23a5005e00280470a3e005c489801d00160d64a4391e50a4644a406a8138808f007400b80ad008e010c55981d9047649c40cf806b0bfa125c20c97e7027a32f406b831705aa0b7c2cf806925421002035c01d00160692023c01d0016011c2fe81a4808f007400580470942069400e8017001600142029283290e244caa284e909da11f4353808500b20c8424d8328808f005c00e800b000a19b405685a128ce05dc0bd819f23ca01ac202891306b210f41d5804680d700740058223043601ac0f44085803a002c7ee4047803a00b60059176803b005c05080050cda17b42c3802d09960ae400e94872cc6011ca87401d802e00b40ea914d005a007404280172f82132c2c385ed07b23ed417a9100810b00b400b840523810156183803d01824fc2016c1ad002e244c002808500aa023c04680170c5e17b42c3820f005a02c447d976a816349bc947408d810a015404685870bda005c002810901fe046c01680b111fe5daa058c01d0902005c1ec80d9007e204445197f708aa2f9c076408f810a0154046801d0b0e17b400b83d9000a023c06c810901fe046c01f802d09025dea047cbcb0039023600b804304760abc00e844300c62acc172808507b20014bbe815d04c60234064813880ab005c002866d009e147c233823b00aa04d2042c017122604e40468587002e03741ec808504c5023600b80050c464bc41b8408581aa0aba035c167018e048c17d806b1036022441c81ff071a0dfa035c183166e0bea016c7610eca16940bd82ae803b007401685870bda005c05080050cda051ca4384cb2cc6543c15c8047805e15242119396805f11b415c402d8b0e17b400b80a1015a133c29e845d005e11942b78339033a039c00f401d835a3bdc00b80ad03aa06748e44017802e40fa00cc6a90191005e057800b20ce17f42c384cb2f8211cca648101002e00647aa902109020e8c80883b7011e411a00cd59f209d005eacf904f2f82132cbde83b920de16eca0386a72b5a11f400284732992161c3368019272e063c00b84248033141400e84548017011c057800b008e01ac00c80590b5602b4b0b802d203258cc40f88df17fa414c161808f208501ae220801900b257f200cc047001602bcb0b8019098a16ac056806b1e9a3d24220802d0b023d1445888dd17fa3d6436197bb299257f2035c41f0015006600580192c2e4a0c8ef82828033011c04280191e9a11040cb40198016050c24b942d013a06442d580050542465c410890f27ea194cac4801926ee01aa042c047057a0a0c05b83d1016609e2023d283001500ce0028bc90721002e023800b098a02149b4819102c200cc220930c8067011c019808526d2058400580b5080a027405680c728b602348dd82432b950236a7f883d103e5ac415080b0810b011c0198405016a002c2628581010a03e40468fad1b963e22046c4c50016011c01980b50b02021407c8191080a)))) (q (q (ReplayFast.packedGroup 6 0x101c1c580b700320adc1c0838704324a741fa89270dca319419d8c2d0cca1a7462e40b780d20af403c81a90716099c21c8a870ef2032494e8433016e0cbc09080c0819306a4034807907160af4543826707da0fbc05b80c18182300c1608c28816f01a415e8079016e00045dd40c181820e5460782c1186903061228c0481730e2c1e28c170ef20f844de8578816f025c0df40b581720a4c16681ab1d81012600c8049099a589424881752501012600c8049012202d494880b3265a06b405a8b010c462b044e4847d0272080c431832a816b0064024932d01220e2c05481bd04d60004601845f04c502ce034813281230154027964b00aa0abc940809100320abc02a80ad899a4c02048c6872c49015600c866d01420244334809d01660abc8f284cd01520d5c05686930d1a0a141f28055237102b60568090816719a414687730d2602b6054969a813b134c0fd409783fa0362048c091079a0aba048c019099a591c00c84cd077600641e684cd060247ac0548091012e2854b608a2729f229943028171002a09aca258689247a08f42d483f10ac2235204bc01901520f3411e826b099a0c0421c809123ca47ac050808f012e0ae404d8015014e16542c984690bc2455a04dc4cd025a48f204bc23d04d647ac21c85fd09561334a4584ed0cfa1d8c46a409180320f3405484cd01420f8cad48b730bde161ca8786bd0cfa09ac2cf802f23d610e411e854b123a173446a408fa8961e64040c3fd017d01c6038849480ab47ac0398138803f016c03681a115f9006600c828529f2017c00c86c125060a145b98525033e13dc00f8101020e044c0c380e8803f006402f82850a4a1b045b9801f1226020402a809b011e018404b4081819247ac03091e480ab0c1c00f801900be1b045b9819f2506244c14282ef265a523415e8d110b960aec0b7401fa90e006604080550272007c00b8081056a0064abe824d04d634a2040c0192525015614f8016808f028405180328053011402f40259a961e846a4401f803255f40584019803e009400c8ab302350066145802501ca017c00f828d00324a4407c830b2371009602f801f25220a2c146809d01aa04e4ae18863109e02c406b8039049a5ca200fc05f002e0a2c14685fd029e10e401482b5077a0a7c6164019861202d2002c019000a05ec00b81710d5a00a4a3a80d4800b00141c8401d92de171c33a82f708a9001600c801d000a101405b83d701810076227844103f2006400280b1002e1ab409896c508fa120447d80b3003e4e9c0124019a90e001405882c701aa0064023804108824a0c00285fd2a8a020406380550a0a00a40599467097e01742bd92e080334a0c02380d70c5e001400e801908fa5f0c04895452f15011e20280ac803b001413280b0800b017c202800500be5f0404e9369003a0eec0bd84b3008e009407380e32dfa034a073c4412df600a2023c05f26d205ec0bb8005003a5f0404e80e702025bf4083400580be027424b957d0cda0a0413e92832f86001406b802901aa04e400c80468263114c05641298b420f0c2cf4127801206ac131400980d20abc0d3805f015e38ac5e18008823f0ab4bac407f88220572034c1a700fe047c03480ae823f017c0328045021e031494180d902ca0de4063829f2dfa2e54125811681bf028c1d9407f80fe148c03581a680ff069c0fc838b0352017c035804523be19ec106807f066a0cdc15d82930c6a024c20383070566367a03fc05f0352477c1068bc3071607e4035867b0a421454022807f26d2010cabe81d304c60c1c61c8407045a4d5c74083e3036501fe03f8169038901fe0d4838b02fa017c1c581f9008a0a3c1c581f900d619ec65a830703890026024820c800f11f49f0805f28aa0692001c30702d200f41268123000e000c100882b0012204c03f400782462144429882b102a037c0039692800b0014a76411d800a3db208dc0051ec1044e0029084820f001483f4101800a41ca07cc00520ed039e002907881cb001484c40e3800a423206dc0051e81035e002908081ab001485c40d3800a42d2064c005211503060028f64816f001485440b5800a42aa059c005218902c60028f6a815b001485f409b800a421a04bc005214d02460028f6e811f0014850408d800a3a82042c6a728e901ce261811280d702bc034807300be0fe45e18045021e05140768e2b055e01acb7e811680e7017c1fc8bc31c560abc0228073250601ac0df80759d0206ca039c05f07f22f0c71582af008a05140f595c310c620a4427928300d601cc0e096fd03d101ce020805f17864da40b08e2b055e010c032830704020924192406b80ca028c021835b025101a68ef805f27ca0832031c27902c60712030c78909861784449405f800a026a02cc4110f1217842fd4047800a4342019c0051ff500b600290ce8053001484a4025800a432a00ed811002f0014858400b8b56178402f4005800a55140054005803a416400e8029002e001401985ed0016132c01680251a120732005c029006600140168025003a005c0058299054e025c14186ad0542568c9ed803b0312038c3c387491036207422e85c7102222bc09f84810ab2520432a845508ae041c278862b24ad00a600e80af002e0af41e88029005a009400e9047008e4082014c4c70066161c0028017057a19b424b84cb2a92) (q (ReplayFast.packedGroup 6 0x3c00884cd20da5accbf6858101aa176c810906f030e004a007c0050022133400793e7000a00440078099002201dc361906f004e003c14d802b209e1104bcd9066804f0014008800f01320014013801128be003c03b86c3010a27e4823906f001e01dc01586a70eca19d402088fa810b0044305800e804f001400884cd017e003c0428077057a0ce401381c7017a39f409b4085800a133409d4077800a0044b60800e80c30014167810a80271e24661400f800a004476d8013001e018403b904f0882130c3c4826d204101de00280b30021018600886c3002641ba007c013001e419a020d06729864162010c005008e0104266859f0ae60d5ca188544801f011c00280110d86040c35380130cda13340138045000217bca8780df259202342c3800f140611f401783ad068e018416c82e304be520c1b0923d004200542a480fb272e2d7c182817d0ec21e044a784672f0654fc2d9905280c3001400884cd004e023408192c90b0e17bc50183470d86543c007866d008e00142f784cd0b0e00bca8785570a924e5c5af803502520302009c013058d012e18d867b272e4e4201ac047000a13341ab85950f0a03240204013800a00440098eda80633b6c002401380221014002948701a605fc26680bd02c21b0c3538045000200e4489928303d600c441f8013222644c4884862f0eca0ed2009c0c70026055c1bc961523ca53a48ee831f2ed100c60f589030ffe09dc1bc94e90ce5004e063938d107e1ffc13b83792c2a01848ab4011815e244c00280dd015e004c50a80130056521c02582af010a001401a889d055e012c0278045000201dc008811700620842008c3790b0200440f7407781b207dc03b8152802320fc41e87ff04ee004424e4085849e032c1294035800a517c14d892702fe0abc025804f006a02141bc858104ea218c432884f107a056c0af8167001a03640fb93030c5e0812042c08503d100c601882208027004ca4382ae8027244c00280e301da004c0b28149124e517c0bf829b06964a0c06c40e383260014022800103564a0c13140dd800e02ba06dc6a904b1035e28f938a81ab3bf400240d3800a133405d80bf002a0b5493840d1888248da066c36d06de15ca056c0ad000903061e48372817b00140538bdb015500a6002804701be199c26981fb0b0e17bc5018075005100b601680b70b0e00ac23780dd22ad02de01590208067011c3738460805b017c0198167000a031c01d83790bde161ca87847d005a4e5c282891d02fe20dc0ab402d800a161c23780b72a1e11f42f78ed309a6030403a80c706f2280c3b08cdf0fb21f7cadf85cf02fe155c1a58157053620fc05e889100ae01bc1d2802d068e0c0c124837280bf0014c088000806700ac8709283204100b601d837909ea556200cc3c7101d001602f8005005a00640194005800a00ca064c6d72ff903060cc9610816f132c0cd878f2b7502ce248964e8147096c1c440a19ae635641f789290241027e0a0809e810f0344041400180023d52020c0a3099a0ae2014c0c90ef217f423c4001800200a40208fb4805300a400382548083021c05084cd2506244c02080b181225acc3608285279202d41c58b73014b29ec1778015064e0294a8f80ba8083244c9418087005200047d48f83290e3bf404c81eb00823f9c0b38f95060e102c1bc8311074100a60148bb31f2a1014004402980023ed40438fc700024a0c4899487008200a477e80b30d4e593c23e80b10eca5db409c40b39db6021a058c2211f550296055859b29c902662668bdc80533f1c22081e501fe02cc052802b10964e9c014408582ce0d2a020c42f23710006000970502e23e546a9800901623efc0428eda800304e40008fe30082021e05b805e8083010400082bd010e3f1cb2780c2810f2ecc1748f9529160022020c0871f8e010423e93d4810f0af40fc83e70003021c0248fc70002133403a844106023f9407881d11fb900ae06080cd013200cc22d8019099600ac03440cd8132161c2f9804700660064a3381710b4a53e406095ad05e60f04b86400f8996161c2b08555001e167a064c42100ea132c2c382b9019a1122060c05f013307cc04c40b98d0e10f2012c0250f761ebc6aa40b7800a006408e407b8f1201ea036c34100da016a05ad3632792072c96d408d83365b2a043c01901b502063c9819b010101ee6408c7109ca322a03ac1030bfa3b4c046402986ce00a410d406b89a6132c02f406993465cb200bc069002d00fe0b9803e80d305ccb60803f81ee1b1a003d2830079000601e9291032602440348079080e0af41bc8007009200641068091071602841358001180a0c9c4de84d119fe4f846a1400781220de40b28049041a01a401d8079080e0a2c14f94752dfa5d4c51c86a7113e1d8400382a2807b02a40248091010e098c01e820d01da059c220803f06f60c1c1f588631052213c118807b0a0a01ac099403d84c600f4048837902ce0064ad49435022e043c2c0827328d500f6131803d01220c1c00c95a9156650d403a81eb24ba218c42780010401021e04880b701820a140d4806900f202d400c808701e202e4093810900c2045a060c069021e06ac0df40b9824e036205bc09100d2101c15e838b035202e405b8aad07c2569c6038bc5049a048c06c40b781220e2c20380b701824a845a140c18122) (ReplayFast.packedGroup 6 0x53bc03b8bfe80b702acb8280b2808b01b42fe803102f6029c00a80a300b6038c01f80452e3d02fe05f80f880030cc4088810d023a0004103813c819b326464b82c51929032e004827881830cbc19680c081931ab414f84bf088216040c393a727ba21ac40682cb036a1562056c6ad159901e603c814c814b01e4056407780f20292000c077000102fe24b800081770524000404380860002032c0650001025e005809680b31e6c02c40b983be32c2017c06b005d006600c81368163053c005408d830a001a033c08d00cd02561fd800a80c7002c03140538152014a040c9cd001501de032809480e3002c13140578016071202ac00b0381014600580d8802f005c0054049974a0142022c17b0ef620ba013c00f2a8a02d200cc1530101003e00792830109003e00780c8802f046c0a18105165d003e00b801901aa02d40198029001d006600b80b501aa006401480e08033005c05880d5016a2dcc35380330902021405a8033035200ec010849a802f02c4042801700aa00cc240805d00324db200bc0b50066113c19c80d10c0a046ca7c8a0f02e2268c05c80150036009c00b80399e42051200bc0b5002e01a2019c0bb00c202d2011c0090325002e0058147004601dc0d4813b00e1008e01181932562148c10680c3022a05b492680448047051c005c0b5015e015c4e4803303260124011825707b203bc0638569025e002c0d240238272015c4e4847d1602188c01981930012017401c824d0045015e10680dd01850116069808302b900ce94880ae805b030c1064023a83a494c9d04021a506013407d92932e0a05846a980a900f20184036963101fe17f409f847d004600b4074859503760084065810f017e038c019866b0fb21f2406781090b9e56ec02b852f02fe011408b80b12a4a5a4445640458b56018403696310d4e011420383e523ba478401d801d115a5492022cc6518b2310c62d814b18c1004e09482b70ada310c07e80132c2900b607f847d00da354c09f804d01f658c435385fd015201d407180410f3600b402285ab013a161c09a8a030066039c2a480cf0b9e1e1c3aa87d50cd60424037810b069203341f2811700c247748f0803b003a12fc1aa40cd8ada14cc12e960511cd00b6030806d0046354c09f80ff25265c1407e802d0ac24e5c15b91e523ba442422093fc804701b4030804d01f601e4b1886a70bfa4a4cb8280a9088e037c06681190af6026c022802300de03f407282250c4645ec17f9168804b009423441198bfa03fc2cf8561008b01b4071809b008a01bc00240cd80c2033206fc06100f202a401080cd801e4582010d7050152354c2ce85950bfa013407d9293019a03f4a2b8c1b06620082066c061015201b4b828595019602fc074859d0bfa19ac02680fb0dd607d408c8225006a033405640bf8c361162016c12106d602fa00fc7792ff5003e007802c800b003c00f80048137003c04d8004811f023c0024071801e01c4002408181020012050c00f0141016e007805b000900fe007803e813b037c0024069801e01a2023c047013a0012017c047005d054e023846482a33b4c002414f801e05e2097c00f025d052600783d0828b011c0b54143801e52920a0c00f07e104fe023832681df003c07740f181e2001209ec047001e09a209dc2cf000904de02382aa8117003c0454133801e09c208cc047023104c6007822e825b106c0024129801e0ef2093c5190009048666b8004823b011c1d4411bad82001208bc00f2371044e7738004821f4b24002410ba7360012084c0472e6d041e007970b0009030e002800f01850406007929a81ff593c00240fba4e6001207cd48b000903de00795c881d3011c1ab40e7923a0012072c00f134d038e00786c680df01bc00240e1801e475a06ac00f23a5034e00786cc81a3003c77c40cb808e0ae2064c00f2201031e00786c88183003c15940bf801e10ca05ec00f087102ee00791c0816b003c0d640b3801e0a42058c00f239102b6007826e80cb019400240a5801e09aa051c0bb0009026691e8004811b06540024085801e40fa03bc4d1000901b6266800480c302cc0024055801e4532025c0052572198c037923c808b001466b94e30fda0ffc05f4041800a003c0364035800a01bc11b923c802f003c00b4027800a4ae491e401380261ecc3d387c11bdd004e00987af0f763842009cdeb0f4237b2008c005008e13342f78587005d003e009802720ce001400880e1004e003c8364027800a004404c94870022009c48992830026003c8f48041008e00140088027099a5ef401880bd006a17bca878587272e15240174041800a0114000912b235e06ac8bc4027808e00144899283099a02c2009c047000a004426685ab00264a0c48980270d825acc024805527920a1405a838b0149009e00280130022003c26680271da610dc27480bd01a605840bf8491240a010402b800508824a0c00780450002244c27d912f018e4e3441d87f903d604e2020c047000a004406984cd017a244c941800f247a3b9c16a82db0146521c04c8035009608ca013c5fd0021004e002800f0022133400984c3004e416c2c084c128be018424586530536182c9f384ef20a21a9c06840278026001400896b30bb61334b2486c10986122c06a96c1015a417480d90490b021e240c384411985004e00284bd0886))) (q (ReplayFast.packedGroup 5 0x21c0508d59008e100c8c3885a801702d414f800b03fa30cc61080c102020a2403c81cf01d9007e002815d0056000c1ae8082800b000c3c18005003e00ac07994d70aa6181c2b2858b0fde019c3cc401f832600d400280030f06602400f803d0d02035c04e84a10b16023a01ec0b50012000c01a80050f0660242ff801f05121a0404e80772d361e6421a81c8806b000c1c58091055a11aa002c003083a10a43c185ff003e0efc4178ae709420104002806f0259007e001838b012217fc3c18cb72d9e1a449c586690cce047a001c045035200d40218031016a0024157800b007a17fc00f85050a3e0834049846b00ae000c02980c4806b010c01a8045035200c405a82af080e002c02798090bfe4c9403e87f2808701140d48031016a0abc20380bd0085013e005803d00c605f471180bd17a9011602285fd009b01143008192808b054406e4035806a05443bc815d02660abc05a840918be00d40958779017a00ac0d240358ef216442cd803523d617f40408601007a02f4098860f17a900d63b887790bda1e442cb85fd0c02020c0989329016a02f401a800900ee53bc6034035816a02f40988223087e06ba000c0bb0c0a046c03680270002049c022928302e2283ca7c83cd012202a401a80150d1204fc01f94ef0132050405c404583520072000c1a90002007201fc31b06c603d201ac03506da2d5a00ec0b7004e01d48108e7d20ce0a7c00e812720de1ac403992550272242404f88612a72411a00ed06d0cda00340269059007e4084013801d0192419a00ec66d001a113c022804d20b2017401f9021004e1ab4061803b003a203ca3a936d208e02c4808404d8cda5514061404588fa041c092403f8cda00de2278016806b00d405240178056003401b80bb002e009c808906701d6411a01bc02d007e046a006c00101860834000800d1766064a006c00104b20004004804d006e01140008009016a0144004824901860834038804f016a1ab402d847d00ca4db4407881501122184438925d24ea00340f382af050e339410f816107e50196004805d0631016e05a86ad0492030c106879b009e118cb4586230c7a04bc06381550562016c43680ad24ea100c1578287019a157c0c0851680b74f0405a4051853e1ab4164886d10de21844088b9d24b900de000800900b600dc1eb80b4806f002405a80510d5a0a7c01b82c910da21bc4308811160a497202dc00929de02d2026c12300e1011600080c30352083405a92d3250203dc03f80d30087317c099815c800301b4022805b00860134949806900ca028c089800103e202fa034c043008a01a40104043808a02cc9388043004e) (q (ReplayFast.packedGroup 4 0x38c0038b730059001e00080050f36038c2f6858700d6000c2278033009200bc00c85550b1900160028061001500160008007001a001400080c3003a000a003c007209d0016002800b800e02ba002c00b000e0012004c0010011002e0058001001a41b2005c1a900164a0c042801100164a0c04282c32506411c35694748017000c01381a90026002c008c01120dd002e00181230002030c01d84410352004400a90590ab2203c044883926f64f34282800b20cd005623993fd20cd004e80880118002030c2278003004253bc21e80770345002e09a97b516bd00260309204800f000400640038176017c01140018002001c1e6806d027e000c35e8019250602a4048810301e217f4aa280bf001e012c03b94ef00120234a7c8171141e1a2401f801b0172022c01c4009800e02a4a7780770d7a024405e809b002a49c405386890026009487280eb2449000600080bb00be032a000c0012a8a02ba000c00f015e002482c801d0002000c35e806d0d4e120402e906f0822002c808936d101a22acb5e852f002204dc83385e100f5002e00186bd20de01b42fe8029012a04dc83380bd08e10026057800580c2413a001c031000a057400f80b50006015400486b1053e00ac04b4003816a000c00f86b1009a002c004402b803e001400187830512) (ReplayFast.packedGroup 2 0xa1e6c0018001000e02d4009800e800f002c00a80610002003400380050022002482684c30f120a7cb848911002e21ccb3990208023004400ac6b10009004e07197ba802300140008037001a40842fe80070f36038c02c9066800f001c00280030002036c23986b1001d001e00080050f36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39613 : (runProg 6 (evenMask 217) (s39613,get4 s39613 0) p39613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h13 h21 h22 h38 h52 h55 h72 h77 h85 h102 h108 h110 h116 h119
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s39613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R Z6902 u6 6),(R u1 Z3 1)⟩,⟨(R Z904 u22 22),Z4180,Z7760,(R Z904 u22 22)⟩,⟨Z1603,(R (R Z4785 u8 8) u72 72),Z1603,Z1603⟩,⟨(R u110 (R u108 Z2474 108) 110),Z5847,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩⟩,⟨⟨(R Z163 u8 8),Z3574,(R (R Z7049 u52 52) u116 116),(R Z163 u8 8)⟩,⟨Z1135,(R Z4360 u22 22),Z1135,Z1135⟩,⟨Z1822,(R (R Z4888 u8 8) u72 72),Z1822,Z1822⟩,⟨Z2786,(R Z6090 u6 6),Z2786,Z2786⟩⟩,⟨⟨Z512,Z3814,(R (R Z7234 u52 52) u116 116),Z512⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4534,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2106 121),Z5182,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R (R Z6518 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u13 Z725 13),(R (R Z4028 u8 8) u72 72),Z7503,(R u13 Z725 13)⟩,⟨(R (R Z1494 u77 77) u85 85),Z4666,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u37 (R u13 Z2291 13) 37),(R Z5487 u22 22),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨(R u110 Z3203 110),(R (R Z6760 u52 52) u116 116),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3388,(R (R (R Z6942 u6 6) u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z931,Z4232,(R (R Z7814 u52 52) u116 116),Z931⟩,⟨Z1641,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1641,Z1641⟩,⟨Z2537,Z5962,Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3633,Z7090,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u55 Z1158 55),Z4420,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1895 101),Z5065,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u55 (R Z2829 u53 53) 55),(R (R Z6154 u52 52) u116 116),(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨Z570,Z3858,Z7267,Z570⟩,⟨Z1357,Z4566,Z1357,Z1357⟩,⟨(R u110 (R u108 Z2155 108) 110),Z5264,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6590,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z773 u77 77),Z4068,(R (R Z7535 u52 52) u116 116),(R Z773 u77 77)⟩,⟨(R Z1521 u22 22),Z4710,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z5518,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨Z3267,Z6797,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3449,(R Z6979 u6 6),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z4278,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4836 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,Z6011,Z2585,Z2585⟩⟩,⟨⟨Z352,Z3691,Z7134,Z352⟩,⟨Z1208,Z4458,Z1208,Z1208⟩,⟨(R u37 Z1971 37),Z5104,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2901,Z6318,Z2901,Z2901⟩⟩,⟨⟨Z605,Z3882,Z7408,Z605⟩,⟨(R u91 Z1390 91),Z4600,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2205 108),Z5352,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3105,(R Z6713 u6 6),Z3105,Z3105⟩⟩,⟨⟨(R Z801 u8 8),Z4102,(R (R Z7648 u52 52) u116 116),(R Z801 u8 8)⟩,⟨Z1541,(R (R Z4738 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2404,Z5583,Z2404,Z2404⟩,⟨Z3283,Z6839,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,(R (R (R Z7012 u6 6) u52 52) u116 116),(R u1 Z100 1)⟩,⟨Z1027,(R Z4322 u22 22),Z1027,Z1027⟩,⟨(R Z1760 u102 102),(R (R Z4856 u8 8) u72 72),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2644 u116 116),(R Z6062 u6 6),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z481,Z3756,(R (R Z7198 u52 52) u116 116),Z481⟩,⟨Z1242,Z4500,Z1242,Z1242⟩,⟨(R (R Z2035 u8 8) u38 38),Z5153,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),Z6383,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z671,(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z7449 u52 52) u116 116),Z671⟩,⟨(R u91 Z1422 91),Z4632,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2263 108),(R Z5440 u22 22),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3158,Z6736,Z3158,Z3158⟩⟩,⟨⟨(R Z827 u72 72),Z4136,(R (R Z7701 u52 52) u116 116),(R Z827 u72 72)⟩,⟨(R u27 Z1560 27),(R (R Z4765 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2445,Z5736,Z2445,Z2445⟩,⟨Z3306,Z6877,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3339,(R Z6907 u6 6),(R u1 Z10 1)⟩,⟨Z911,Z4198,Z7771,Z911⟩,⟨Z1621,(R (R Z4789 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u108 Z2478 108),Z5851,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z167 u8 8),Z3598,Z7070,(R Z167 u8 8)⟩,⟨Z1139,(R Z4368 u22 22),Z1139,Z1139⟩,⟨(R u108 Z1846 108),(R (R Z4899 u8 8) u72 72),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2794,(R Z6100 u6 6),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z531 27),Z3820,(R (R Z7244 u52 52) u116 116),(R u27 Z531 27)⟩,⟨Z1326,Z4542,Z1326,Z1326⟩,⟨Z2137,Z5190,Z2137,Z2137⟩,⟨(R u121 Z2973 121),(R (R Z6553 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z729,(R (R Z4038 u8 8) u72 72),Z7509,Z729⟩,⟨(R (R Z1499 u77 77) u85 85),Z4676,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z5493 u22 22),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u55 Z3219 55),Z6781,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,(R Z6948 u6 6),(R u65 Z29 65)⟩,⟨Z935,Z4244,Z935,Z935⟩,⟨Z1648,(R (R Z4813 u8 8) u72 72),Z1648,Z1648⟩,⟨Z2551,Z5971,Z2551,Z2551⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3641,Z7108,(R (R Z296 u72 72) u102 102)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4430,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1899 101),Z5070,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u55 Z2861 55),Z6180,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨(R Z588 u44 44),Z3862,(R (R Z7283 u52 52) u116 116),(R Z588 u44 44)⟩,⟨(R u27 Z1377 27),Z4576,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 Z2160 110),(R Z5313 u22 22),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6614 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z777,Z4076,Z7543,Z777⟩,⟨Z1527,Z4718,Z1527,Z1527⟩,⟨(R u110 (R Z2381 u102 102) 110),Z5529,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨Z3271,Z6803,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3475,(R Z6992 u6 6),(R u65 Z65 65)⟩,⟨Z989,Z4286,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4844 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2589 u116 116),(R Z6030 u6 6),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3707,(R (R Z7148 u52 52) u116 116),(R u1 Z415 1)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4466,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1985 101),Z5116,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R (R Z2908 u116 116) u119 119),Z6332,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨(R u108 Z610 108),(R Z3915 u22 22),Z7426,(R u108 Z610 108)⟩,⟨Z1394,Z4608,Z1394,Z1394⟩,⟨(R u108 Z2251 108),Z5371,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3117 57),(R Z6719 u6 6),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z806,Z4110,(R (R Z7656 u52 52) u116 116),Z806⟩,⟨Z1545,(R (R Z4751 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2415,Z5615,Z2415,Z2415⟩,⟨Z3292,Z6845,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R Z7028 u6 6),(R u65 Z117 65)⟩,⟨(R Z1037 u116 116),(R Z4332 u22 22),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1765,(R (R Z4862 u8 8) u72 72),Z1765,Z1765⟩,⟨(R u101 Z2734 101),(R Z6067 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z488,Z3762,Z7204,Z488⟩,⟨(R Z1250 u72 72),Z4508,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2059 u72 72) u102 102),Z5161,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u121 Z2941 121),Z6392,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z683,(R (R Z4004 u8 8) u72 72),(R (R Z7457 u52 52) u116 116),Z683⟩,⟨(R u91 Z1426 91),Z4642,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2267 108),(R Z5445 u22 22),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3180,Z6743,Z3180,Z3180⟩⟩,⟨⟨(R u1 Z833 1),Z4148,(R (R Z7727 u52 52) u116 116),(R u1 Z833 1)⟩,⟨(R u27 Z1571 27),(R (R Z4770 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2460 u44 44),Z5749,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3311,(R Z6884 u6 6),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R (R (R Z6913 u6 6) u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z920,Z4212,Z7788,Z920⟩,⟨Z1626,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1626,Z1626⟩,⟨Z2488,Z5872,Z2488,Z2488⟩⟩,⟨⟨Z183,Z3603,Z7074,Z183⟩,⟨(R Z1143 u85 85),Z4390,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z1855 108),Z4904,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2803 u102 102),Z6123,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u91 Z550 91),Z3825,Z7252,(R u91 Z550 91)⟩,⟨Z1331,Z4550,Z1331,Z1331⟩,⟨(R Z2141 u44 44),(R Z5209 u22 22),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2977 121),Z6558,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u13 Z739 13),(R (R Z4046 u8 8) u72 72),Z7522,(R u13 Z739 13)⟩,⟨Z1504,Z4692,Z1504,Z1504⟩,⟨(R u110 Z2358 110),(R Z5503 u22 22),(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R Z3258 u119 119),Z6785,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3433,(R Z6954 u6 6),(R u65 Z33 65)⟩,⟨(R u27 Z947 27),(R Z4256 u22 22),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1652,(R (R Z4819 u8 8) u72 72),Z1652,Z1652⟩,⟨Z2561,Z5990,Z2561,Z2561⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3661,(R (R Z7114 u52 52) u116 116),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z4438,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5077,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u55 Z2868 55),Z6198,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z593,Z3868,(R (R Z7289 u52 52) u116 116),Z593⟩,⟨(R u91 Z1381 91),Z4584,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2191 u44 44),(R Z5324 u22 22),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z6674 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z784,Z4084,(R (R Z7561 u52 52) u116 116),Z784⟩,⟨Z1533,Z4728,Z1533,Z1533⟩,⟨Z2386,Z5538,Z2386,Z2386⟩,⟨Z3275,Z6821,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R Z6998 u6 6),(R u65 Z69 65)⟩,⟨Z1006,Z4300,Z1006,Z1006⟩,⟨Z1726,(R (R Z4848 u8 8) u72 72),Z1726,Z1726⟩,⟨(R Z2593 u116 116),(R Z6042 u6 6),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z459,Z3716,(R (R Z7169 u52 52) u116 116),Z459⟩,⟨Z1228,Z4474,Z1228,Z1228⟩,⟨(R u101 Z1997 101),Z5128,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2917 57),(R (R Z6336 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u13 Z628 13),(R (R Z3979 u8 8) u72 72),Z7434,(R u13 Z628 13)⟩,⟨(R u27 Z1398 27),Z4616,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2255 108),Z5414,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3137 121),(R Z6723 u6 6),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z813,Z4118,Z7664,Z813⟩,⟨Z1549,(R (R Z4755 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2430,Z5668,Z2430,Z2430⟩,⟨Z3297,(R (R Z6852 u52 52) u116 116),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,(R Z7035 u6 6),(R u65 Z127 65)⟩,⟨(R Z1041 u116 116),(R Z4342 u22 22),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1788,(R (R Z4867 u8 8) u72 72),Z1788,Z1788⟩,⟨(R (R Z2774 u38 38) u53 53),(R Z6071 u6 6),(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩⟩,⟨⟨Z499,Z3780,Z7210,Z499⟩,⟨Z1254,Z4516,Z1254,Z1254⟩,⟨(R u57 Z2067 57),Z5171,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z6460,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4012 u8 8) u72 72),(R (R Z7464 u52 52) u116 116),(R u110 Z712 110)⟩,⟨(R u91 Z1430 91),Z4652,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2271 108),(R Z5458 u22 22),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u110 Z3192 110),Z6749,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4158,(R (R Z7737 u52 52) u116 116),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1585 91),(R (R Z4776 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u110 Z2464 110),Z5773,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3315,(R Z6890 u6 6),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R Z6936 u6 6),(R u65 Z21 65)⟩,⟨Z925,Z4222,Z7795,Z925⟩,⟨Z1634,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1634,Z1634⟩,⟨(R u121 Z2516 121),(R Z5955 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z190 u72 72),Z3616,Z7083,(R Z190 u72 72)⟩,⟨Z1147,Z4404,Z1147,Z1147⟩,⟨(R Z1867 u116 116),(R Z4962 u22 22),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u55 Z2813 55),Z6134,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u91 Z558 91),Z3839,Z7260,(R u91 Z558 91)⟩,⟨Z1353,Z4558,Z1353,Z1353⟩,⟨(R u108 Z2147 108),(R Z5221 u22 22),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2981 121),(R (R Z6585 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z768,Z4054,Z7528,Z768⟩,⟨Z1512,Z4702,Z1512,Z1512⟩,⟨(R u110 Z2368 110),(R Z5507 u22 22),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R Z3263 u119 119),Z6792,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3443,(R Z6973 u6 6),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),Z4266,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1656,(R (R Z4827 u8 8) u72 72),Z1656,Z1656⟩,⟨Z2573,Z5996,Z2573,Z2573⟩⟩,⟨⟨(R Z347 u72 72),Z3668,(R (R Z7124 u52 52) u116 116),(R Z347 u72 72)⟩,⟨(R Z1199 u119 119),Z4448,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 (R u37 Z1961 37) 55),(R Z5091 u22 22),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨Z2875,(R (R Z6219 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u108 Z600 108),Z3876,Z7402,(R u108 Z600 108)⟩,⟨(R u91 Z1385 91),Z4592,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2197 108),Z5338,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3090 108),(R (R Z6692 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z793,Z4094,(R (R Z7639 u52 52) u116 116),Z793⟩,⟨Z1537,(R (R Z4734 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2394,Z5574,Z2394,Z2394⟩,⟨Z3279,Z6829,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R (R (R Z7005 u6 6) u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z1016,Z4312,Z1016,Z1016⟩,⟨Z1736,(R (R Z4852 u8 8) u72 72),Z1736,Z1736⟩,⟨(R Z2618 u52 52),(R Z6048 u6 6),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z472,Z3724,Z7192,Z472⟩,⟨Z1234,Z4482,Z1234,Z1234⟩,⟨Z2028,Z5136,Z2028,Z2028⟩,⟨(R u121 Z2932 121),Z6362,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R Z3984 u8 8) u72 72),Z7441,(R u13 (R Z640 u5 5) 13)⟩,⟨(R u27 Z1402 27),Z4624,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2259 108),(R Z5427 u22 22),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3144 121),(R Z6730 u6 6),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z822,Z4126,(R (R Z7684 u52 52) u116 116),Z822⟩,⟨Z1553,(R (R Z4759 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2434,Z5721,Z2434,Z2434⟩,⟨Z3301,Z6860,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z141,Z3568,Z7042,Z141⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R Z4352 u22 22),(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨Z1815,(R (R Z4882 u8 8) u72 72),Z1815,Z1815⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z6086 u6 6) u52 52) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z508,Z3787,Z7228,Z508⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4526,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),Z5176,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),(R (R Z6480 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4020 u8 8) u72 72),Z7480,(R u110 Z716 110)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z4659,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u108 Z2275 108),(R Z5463 u22 22),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u110 Z3198 110),Z6754,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z883,Z4170,(R (R Z7744 u52 52) u116 116),Z883⟩,⟨(R u91 Z1592 91),(R (R Z4781 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2469,Z5784,Z2469,Z2469⟩,⟨Z3321,(R Z6896 u6 6),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,(R Z6903 u6 6),(R u1 Z5 1)⟩,⟨(R Z906 u22 22),Z4182,Z7762,(R Z906 u22 22)⟩,⟨Z1606,(R (R Z4786 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u110 Z2475 110),Z5848,(R u110 Z2475 110),(R u110 Z2475 110)⟩⟩,⟨⟨(R Z164 u8 8),Z3575,Z7050,(R Z164 u8 8)⟩,⟨Z1136,(R Z4362 u22 22),Z1136,Z1136⟩,⟨Z1825,(R (R Z4890 u8 8) u72 72),Z1825,Z1825⟩,⟨Z2788,(R Z6091 u6 6),Z2788,Z2788⟩⟩,⟨⟨(R u27 Z515 27),Z3816,Z7235,(R u27 Z515 27)⟩,⟨Z1307,Z4536,Z1307,Z1307⟩,⟨Z2112,Z5187,Z2112,Z2112⟩,⟨(R u57 Z2954 57),Z6522,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u13 Z726 13),(R (R Z4032 u8 8) u72 72),Z7504,(R u13 Z726 13)⟩,⟨(R Z1495 u85 85),Z4668,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 (R u13 Z2294 13) 37),(R Z5488 u22 22),(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨(R u110 Z3204 110),Z6761,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,(R Z6943 u6 6),(R u65 Z26 65)⟩,⟨Z932,Z4234,(R (R Z7843 u52 52) u116 116),Z932⟩,⟨Z1642,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1642,Z1642⟩,⟨Z2541,Z5963,Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3635,(R (R Z7091 u52 52) u116 116),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1160 21),Z4424,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1896 101),Z5066,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u55 (R Z2830 u53 53) 55),Z6158,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨Z576,Z3859,(R (R Z7268 u52 52) u116 116),Z576⟩,⟨Z1358,Z4568,Z1358,Z1358⟩,⟨(R u110 (R u108 Z2156 108) 110),Z5273,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6610,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z774 u77 77),Z4070,Z7536,(R Z774 u77 77)⟩,⟨(R Z1524 u22 22),Z4712,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u110 Z2378 110),Z5519,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3268,Z6798,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3469,(R Z6982 u6 6),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z4280,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4838 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2586,(R (R Z6014 u52 52) u116 116),Z2586,Z2586⟩⟩,⟨⟨Z406,Z3692,Z7136,Z406⟩,⟨Z1210,Z4460,Z1210,Z1210⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5108,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨Z2905,Z6320,Z2905,Z2905⟩⟩,⟨⟨(R u108 Z606 108),Z3883,Z7410,(R u108 Z606 108)⟩,⟨(R u91 Z1391 91),Z4602,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2207,Z5363,Z2207,Z2207⟩,⟨(R u57 Z3106 57),(R Z6714 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4104,Z7649,(R Z802 u8 8)⟩,⟨Z1542,(R (R Z4739 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2406,Z5584,Z2406,Z2406⟩,⟨Z3284,Z6840,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R Z7013 u6 6),(R u1 Z101 1)⟩,⟨Z1029,(R Z4324 u22 22),Z1029,Z1029⟩,⟨(R Z1761 u102 102),(R (R Z4857 u8 8) u72 72),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z6064 u6 6),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨Z482,Z3757,Z7199,Z482⟩,⟨Z1245,Z4502,Z1245,Z1245⟩,⟨(R (R Z2037 u8 8) u38 38),Z5155,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2938 121),(R (R Z6386 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u13 Z672 13),(R (R Z3996 u8 8) u72 72),Z7450,(R u13 Z672 13)⟩,⟨(R u91 Z1423 91),Z4634,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2264 108),(R Z5441 u22 22),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3160,Z6737,Z3160,Z3160⟩⟩,⟨⟨(R Z828 u72 72),Z4142,(R (R Z7708 u52 52) u116 116),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),(R (R Z4766 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2455,Z5737,Z2455,Z2455⟩,⟨Z3307,(R (R Z6878 u52 52) u116 116),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R Z6908 u6 6),(R u1 Z11 1)⟩,⟨Z913,Z4202,(R (R Z7772 u52 52) u116 116),Z913⟩,⟨Z1622,(R (R Z4793 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u108 Z2479 108),Z5869,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z175,Z3599,Z7071,Z175⟩,⟨Z1140,Z4372,Z1140,Z1140⟩,⟨(R u108 Z1849 108),(R (R Z4900 u8 8) u72 72),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2797,Z6110,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z541 91),Z3822,Z7245,(R u91 Z541 91)⟩,⟨Z1327,Z4544,Z1327,Z1327⟩,⟨(R (R Z2138 u44 44) u46 46),Z5191,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2974 121),(R (R Z6554 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z732,(R (R Z4040 u8 8) u72 72),Z7512,Z732⟩,⟨Z1500,Z4680,Z1500,Z1500⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z5494 u22 22),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3234,Z6782,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R Z6949 u6 6),(R u65 Z30 65)⟩,⟨Z936,Z4250,Z936,Z936⟩,⟨Z1649,(R (R Z4814 u8 8) u72 72),Z1649,Z1649⟩,⟨Z2558,Z5974,Z2558,Z2558⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3642,Z7109,(R (R Z297 u72 72) u102 102)⟩,⟨(R u55 Z1168 55),Z4432,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1901 101),Z5071,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u55 Z2862 55),Z6190,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨(R Z589 u44 44),Z3863,Z7284,(R Z589 u44 44)⟩,⟨(R u91 Z1378 91),Z4578,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2161 110),(R Z5318 u22 22),(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6615 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z778,Z4078,Z7545,Z778⟩,⟨Z1528,Z4720,Z1528,Z1528⟩,⟨Z2382,Z5530,Z2382,Z2382⟩,⟨Z3272,Z6805,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,(R Z6993 u6 6),(R u65 Z66 65)⟩,⟨Z992,Z4288,Z992,Z992⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4845 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2590 u116 116),(R Z6034 u6 6),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,(R (R Z7163 u52 52) u116 116),(R u65 Z434 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4468,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1986 101),Z5117,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2909 u119 119),(R (R Z6333 u52 52) u116 116),(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z3974 u8 8) u72 72),Z7429,(R u108 Z611 108)⟩,⟨(R u27 Z1395 27),Z4610,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2252 108),Z5372,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3118 57),(R Z6720 u6 6),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z807,Z4112,Z7657,Z807⟩,⟨Z1546,(R (R Z4752 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2418,Z5639,Z2418,Z2418⟩,⟨Z3293,Z6847,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R Z7030 u6 6),(R u65 Z118 65)⟩,⟨(R Z1038 u116 116),(R Z4334 u22 22),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1773,(R (R Z4863 u8 8) u72 72),Z1773,Z1773⟩,⟨(R (R Z2748 u85 85) u119 119),(R Z6068 u6 6),(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z492,Z3763,Z7205,Z492⟩,⟨(R Z1251 u72 72),Z4510,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2060 u72 72) u102 102),Z5162,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨(R u121 Z2942 121),Z6453,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z708,(R (R Z4006 u8 8) u72 72),Z7458,Z708⟩,⟨(R u91 Z1427 91),Z4644,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2268 108),(R Z5447 u22 22),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3181 u46 46),(R (R Z6744 u52 52) u116 116),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4150,(R (R Z7729 u52 52) u116 116),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1572 27),(R (R Z4772 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2461 u44 44) u46 46),Z5750,(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,⟨Z3312,(R Z6886 u6 6),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3355,(R Z6914 u6 6),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4214,Z7790,Z921⟩,⟨Z1627,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1627,Z1627⟩,⟨(R u57 Z2490 57),(R Z5879 u6 6),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z187,Z3604,Z7077,Z187⟩,⟨(R Z1144 u85 85),Z4392,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1857,Z4917,Z1857,Z1857⟩,⟨(R Z2804 u102 102),Z6126,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z554 91),Z3830,(R (R Z7253 u52 52) u116 116),(R u91 Z554 91)⟩,⟨Z1347,Z4552,Z1347,Z1347⟩,⟨(R (R Z2143 u44 44) u46 46),(R Z5213 u22 22),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2978 121),Z6572,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z755,(R (R Z4048 u8 8) u72 72),Z7523,Z755⟩,⟨Z1506,Z4696,Z1506,Z1506⟩,⟨(R u110 Z2359 110),(R Z5504 u22 22),(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R Z3259 u119 119),Z6788,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R (R (R Z6955 u6 6) u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u27 Z954 27),Z4260,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,(R (R Z4822 u8 8) u72 72),Z1653,Z1653⟩,⟨(R Z2562 u52 52),Z5993,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3663,Z7115,(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4442,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1958,(R Z5088 u22 22),Z1958,Z1958⟩,⟨(R u55 Z2869 55),Z6202,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R u108 Z595 108),Z3873,Z7399,(R u108 Z595 108)⟩,⟨(R u91 Z1382 91),Z4586,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2193 u44 44),(R Z5326 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3074 u52 52),(R (R Z6676 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z787,Z4086,(R (R Z7563 u52 52) u116 116),Z787⟩,⟨Z1534,Z4730,Z1534,Z1534⟩,⟨Z2388,Z5540,Z2388,Z2388⟩,⟨Z3276,Z6824,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R Z7000 u6 6),(R u65 Z70 65)⟩,⟨(R Z1011 u52 52),Z4304,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1732,(R (R Z4849 u8 8) u72 72),Z1732,Z1732⟩,⟨Z2594,(R Z6043 u6 6),Z2594,Z2594⟩⟩,⟨⟨Z463,Z3718,Z7188,Z463⟩,⟨Z1229,Z4476,Z1229,Z1229⟩,⟨(R u101 Z1999 101),Z5131,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),Z6338,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u13 Z634 13),(R (R Z3980 u8 8) u72 72),Z7435,(R u13 Z634 13)⟩,⟨(R u27 Z1399 27),Z4618,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2256 108),Z5415,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3138 121),(R Z6726 u6 6),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z815,Z4120,(R (R Z7678 u52 52) u116 116),Z815⟩,⟨Z1550,(R (R Z4756 u8 8) u72 72),Z1550,Z1550⟩,⟨Z2431,Z5670,Z2431,Z2431⟩,⟨Z3298,Z6853,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3551,Z7038,(R u65 Z129 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z4344 u22 22),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z1812,(R (R Z4872 u8 8) u72 72),Z1812,Z1812⟩,⟨(R (R (R Z2776 u22 22) u38 38) u53 53),(R Z6082 u6 6),(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z2776 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z501,Z3783,(R (R Z7211 u52 52) u116 116),Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4518,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2070 57),Z5172,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2946,Z6464,Z2946,Z2946⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4014 u8 8) u72 72),Z7465,(R u110 Z713 110)⟩,⟨Z1446,Z4654,Z1446,Z1446⟩,⟨(R u108 Z2272 108),(R Z5460 u22 22),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3193,Z6750,Z3193,Z3193⟩⟩,⟨⟨(R u65 Z859 65),Z4160,Z7738,(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R (R Z4777 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u110 Z2465 110),Z5774,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3316,(R Z6891 u6 6),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R Z6937 u6 6),(R u65 Z22 65)⟩,⟨Z927,Z4226,(R (R Z7808 u52 52) u116 116),Z927⟩,⟨Z1635,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1635,Z1635⟩,⟨(R u121 Z2519 121),(R Z5956 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z191,Z3619,Z7084,Z191⟩,⟨Z1148,Z4408,Z1148,Z1148⟩,⟨(R u37 Z1879 37),Z5008,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u55 Z2815 55),Z6135,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨Z560,Z3840,(R (R Z7261 u52 52) u116 116),Z560⟩,⟨Z1354,Z4560,Z1354,Z1354⟩,⟨(R u110 Z2148 110),Z5231,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 Z2982 121),(R (R Z6586 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z770,Z4056,Z7530,Z770⟩,⟨Z1513,Z4704,Z1513,Z1513⟩,⟨(R u110 Z2371 110),(R Z5508 u22 22),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3264,Z6794,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3445,(R Z6974 u6 6),(R u1 Z39 1)⟩,⟨(R u91 Z971 91),Z4270,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1657,(R (R Z4828 u8 8) u72 72),Z1657,Z1657⟩,⟨Z2574,Z5998,Z2574,Z2574⟩⟩,⟨⟨(R Z348 u72 72),Z3670,Z7128,(R Z348 u72 72)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4450,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u37 Z1962 37),(R Z5093 u22 22),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2879,Z6294,Z2879,Z2879⟩⟩,⟨⟨Z602,Z3879,Z7403,Z602⟩,⟨(R u91 Z1387 91),Z4594,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2198 108),Z5339,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u108 Z3094 108),(R (R Z6698 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z796,Z4096,Z7643,Z796⟩,⟨Z1538,(R (R Z4735 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2395,Z5576,Z2395,Z2395⟩,⟨Z3280,Z6830,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R Z7006 u6 6),(R u1 Z91 1)⟩,⟨Z1018,(R Z4316 u22 22),Z1018,Z1018⟩,⟨(R Z1737 u38 38),(R (R Z4853 u8 8) u72 72),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2636,(R Z6053 u6 6),Z2636,Z2636⟩⟩,⟨⟨Z475,Z3750,Z7193,Z475⟩,⟨Z1236,Z4486,Z1236,Z1236⟩,⟨(R Z2032 u38 38),Z5137,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2933 121),Z6366,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z3986 u8 8) u72 72),Z7444,(R u13 (R Z642 u5 5) 13)⟩,⟨(R u27 Z1403 27),Z4626,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2260 108),(R Z5431 u22 22),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3149 121),Z6731,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4128,Z7688,(R Z824 u72 72)⟩,⟨(R u27 Z1554 27),(R (R Z4761 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2435,Z5728,Z2435,Z2435⟩,⟨Z3303,Z6862,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z149,Z3569,Z7043,Z149⟩,⟨Z1132,(R Z4354 u22 22),Z1132,Z1132⟩,⟨Z1817,(R (R Z4885 u8 8) u72 72),Z1817,Z1817⟩,⟨Z2780,(R (R (R Z6087 u6 6) u52 52) u116 116),Z2780,Z2780⟩⟩,⟨⟨Z509,Z3810,Z7229,Z509⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4528,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),Z5177,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),Z6494,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4022 u8 8) u72 72),(R (R Z7483 u52 52) u116 116),(R u110 Z717 110)⟩,⟨(R u21 Z1456 21),Z4660,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2276,(R Z5478 u22 22),Z2276,Z2276⟩,⟨(R u110 Z3200 110),Z6755,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z887,Z4172,Z7745,Z887⟩,⟨(R u91 Z1596 91),(R (R Z4782 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2470,Z5785,Z2470,Z2470⟩,⟨Z3323,(R (R (R Z6897 u6 6) u52 52) u116 116),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,(R Z6905 u6 6),(R u1 Z6 1)⟩,⟨(R Z908 u22 22),Z4186,(R (R Z7763 u52 52) u116 116),(R Z908 u22 22)⟩,⟨Z1614,(R (R Z4787 u8 8) u72 72),Z1614,Z1614⟩,⟨(R u110 Z2476 110),Z5849,(R u110 Z2476 110),(R u110 Z2476 110)⟩⟩,⟨⟨Z165,Z3578,Z7052,Z165⟩,⟨Z1137,(R Z4364 u22 22),Z1137,Z1137⟩,⟨Z1831,(R (R Z4894 u8 8) u72 72),Z1831,Z1831⟩,⟨Z2790,(R Z6092 u6 6),Z2790,Z2790⟩⟩,⟨⟨(R u27 Z518 27),Z3817,Z7238,(R u27 Z518 27)⟩,⟨Z1319,Z4538,Z1319,Z1319⟩,⟨Z2117,Z5188,Z2117,Z2117⟩,⟨(R u57 Z2955 57),Z6534,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u13 Z727 13),(R (R Z4034 u8 8) u72 72),Z7507,(R u13 Z727 13)⟩,⟨(R Z1496 u77 77),Z4670,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u37 (R u13 Z2296 13) 37),(R Z5490 u22 22),(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,⟨Z3206,Z6763,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,(R Z6945 u6 6),(R u65 Z27 65)⟩,⟨Z933,Z4240,(R (R Z7845 u52 52) u116 116),Z933⟩,⟨Z1646,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1646,Z1646⟩,⟨Z2547,Z5969,Z2547,Z2547⟩⟩,⟨⟨(R Z294 u72 72),Z3637,Z7092,(R Z294 u72 72)⟩,⟨(R u21 Z1162 21),Z4426,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1897 101),Z5067,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u55 Z2831 55),Z6174,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨Z577,Z3860,Z7269,Z577⟩,⟨(R u27 Z1365 27),Z4570,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),Z5294,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6612,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z775,Z4072,Z7541,Z775⟩,⟨(R Z1525 u22 22),Z4714,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z5521,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨Z3269,Z6801,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,(R Z6983 u6 6),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z4282,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z4839 u8 8) u72 72),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2587,(R (R Z6016 u52 52) u116 116),Z2587,Z2587⟩⟩,⟨⟨(R u1 Z408 1),Z3694,(R (R Z7141 u52 52) u116 116),(R u1 Z408 1)⟩,⟨Z1219,Z4462,Z1219,Z1219⟩,⟨(R u37 Z1973 37),Z5111,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2906 u116 116) u119 119),Z6329,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z608,Z3885,Z7424,Z608⟩,⟨(R u91 Z1392 91),Z4604,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2222,Z5366,Z2222,Z2222⟩,⟨(R u57 Z3111 57),(R Z6716 u6 6),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4106,Z7652,(R Z803 u8 8)⟩,⟨Z1543,(R (R Z4740 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2407,Z5588,Z2407,Z2407⟩,⟨Z3289,Z6843,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3522,(R Z7015 u6 6),(R u65 Z115 65)⟩,⟨Z1032,(R Z4326 u22 22),Z1032,Z1032⟩,⟨Z1762,(R (R Z4858 u8 8) u72 72),Z1762,Z1762⟩,⟨(R Z2646 u119 119),(R Z6065 u6 6),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z484,Z3758,Z7201,Z484⟩,⟨(R Z1248 u72 72),Z4504,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2054,Z5158,Z2054,Z2054⟩,⟨(R u121 Z2939 121),(R (R Z6388 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u13 Z674 13),(R (R Z3998 u8 8) u72 72),Z7452,(R u13 Z674 13)⟩,⟨(R u91 Z1424 91),Z4636,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2265 108),(R Z5442 u22 22),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3173,Z6738,Z3173,Z3173⟩⟩,⟨⟨(R Z829 u72 72),Z4143,(R (R Z7723 u52 52) u116 116),(R Z829 u72 72)⟩,⟨(R u27 Z1566 27),(R (R Z4767 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2456 u44 44) u46 46),Z5747,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3308,(R (R Z6880 u52 52) u116 116),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R Z6909 u6 6),(R u1 Z15 1)⟩,⟨Z914,Z4204,Z7773,Z914⟩,⟨Z1623,(R (R Z4795 u8 8) u72 72),Z1623,Z1623⟩,⟨(R u108 Z2480 108),Z5870,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z176,Z3601,Z7072,Z176⟩,⟨Z1141,Z4376,Z1141,Z1141⟩,⟨Z1851,(R (R Z4901 u8 8) u72 72),Z1851,Z1851⟩,⟨(R Z2800 u102 102),Z6114,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u91 Z544 91),Z3823,Z7248,(R u91 Z544 91)⟩,⟨Z1329,Z4546,Z1329,Z1329⟩,⟨(R (R Z2139 u44 44) u46 46),Z5192,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2975 121),(R (R Z6555 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z733,(R (R Z4042 u8 8) u72 72),Z7513,Z733⟩,⟨Z1501,Z4684,Z1501,Z1501⟩,⟨(R u101 Z2313 101),(R Z5496 u22 22),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3240,Z6783,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,(R Z6950 u6 6),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z4252,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,(R (R Z4815 u8 8) u72 72),Z1650,Z1650⟩,⟨Z2559,Z5985,Z2559,Z2559⟩⟩,⟨⟨Z300,Z3644,Z7110,Z300⟩,⟨Z1180,Z4434,Z1180,Z1180⟩,⟨(R u101 Z1902 101),Z5072,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u55 Z2863 55),Z6194,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨(R Z590 u44 44),Z3864,Z7286,(R Z590 u44 44)⟩,⟨(R u91 Z1379 91),Z4580,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2162 110),(R Z5320 u22 22),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6616 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z780,Z4080,(R (R Z7557 u52 52) u116 116),Z780⟩,⟨Z1529,Z4724,Z1529,Z1529⟩,⟨Z2383,Z5535,Z2383,Z2383⟩,⟨Z3273,Z6819,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R Z6996 u6 6),(R u65 Z67 65)⟩,⟨Z1001,Z4292,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4846 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2591 u116 116),(R Z6036 u6 6),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3713,Z7164,(R u65 Z441 65)⟩,⟨(R Z1226 u8 8),Z4470,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1988 101),Z5125,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R (R Z2910 u116 116) u119 119),(R (R Z6334 u52 52) u116 116),(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨Z612,(R (R Z3976 u8 8) u72 72),(R (R Z7430 u52 52) u116 116),Z612⟩,⟨(R u27 Z1396 27),Z4612,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2253 108),Z5401,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3132 121),(R Z6721 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z809,Z4114,Z7662,Z809⟩,⟨Z1547,(R (R (R Z4753 u8 8) u22 22) u72 72),Z1547,Z1547⟩,⟨Z2427,Z5649,Z2427,Z2427⟩,⟨Z3294,Z6848,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,(R (R (R Z7031 u6 6) u52 52) u116 116),(R u65 Z125 65)⟩,⟨(R Z1039 u116 116),(R Z4336 u22 22),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1785,(R (R Z4864 u8 8) u72 72),Z1785,Z1785⟩,⟨Z2753,(R Z6069 u6 6),Z2753,Z2753⟩⟩,⟨⟨Z497,Z3773,Z7206,Z497⟩,⟨(R Z1252 u72 72),Z4512,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2061 u72 72) u102 102),Z5165,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R u121 Z2943 121),Z6455,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4008 u8 8) u72 72),Z7460,(R u110 Z710 110)⟩,⟨(R u91 Z1428 91),Z4646,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2269 108),(R Z5452 u22 22),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u110 Z3187 110),Z6745,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨(R u1 Z840 1),Z4154,Z7733,(R u1 Z840 1)⟩,⟨(R u91 Z1580 91),(R (R Z4773 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z5751,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3313,(R Z6887 u6 6),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R Z6932 u6 6),(R u65 Z19 65)⟩,⟨Z922,Z4218,(R (R Z7791 u52 52) u116 116),Z922⟩,⟨Z1629,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1629,Z1629⟩,⟨(R u57 Z2497 57),(R Z5953 u6 6),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R Z188 u72 72),Z3613,(R (R Z7078 u52 52) u116 116),(R Z188 u72 72)⟩,⟨(R Z1145 u85 85),Z4394,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1859 108),(R Z4937 u22 22),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2805 u102 102),Z6130,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z555 91),Z3833,Z7254,(R u91 Z555 91)⟩,⟨Z1350,Z4554,Z1350,Z1350⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z5214 u22 22),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2979 121),Z6582,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4050,Z7526,Z758⟩,⟨Z1507,Z4698,Z1507,Z1507⟩,⟨(R u110 Z2365 110),(R Z5505 u22 22),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3260,(R (R Z6789 u52 52) u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R Z6956 u6 6),Z35⟩,⟨(R u91 Z964 91),Z4262,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1654,(R (R Z4824 u8 8) u72 72),Z1654,Z1654⟩,⟨(R Z2563 u52 52),Z5994,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3665,Z7118,(R Z326 u5 5)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4444,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u37 Z1959 37),(R Z5089 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2873,Z6216,Z2873,Z2873⟩⟩,⟨⟨Z596,Z3874,Z7400,Z596⟩,⟨(R u91 Z1383 91),Z4588,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2194 u44 44),Z5327,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6688,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z789,Z4088,Z7565,Z789⟩,⟨Z1535,Z4732,Z1535,Z1535⟩,⟨Z2389,Z5545,Z2389,Z2389⟩,⟨Z3277,(R (R Z6825 u52 52) u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R Z7001 u6 6),(R u65 Z71 65)⟩,⟨(R Z1013 u52 52),Z4308,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1734 u38 38),(R (R Z4850 u8 8) u72 72),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u55 Z2606 55),(R Z6044 u6 6),(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨Z466,Z3719,Z7190,Z466⟩,⟨Z1231,Z4478,Z1231,Z1231⟩,⟨(R Z2009 u119 119),Z5132,(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u121 Z2930 121),Z6340,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u13 Z637 13),(R (R Z3982 u8 8) u72 72),Z7439,(R u13 Z637 13)⟩,⟨(R u27 Z1400 27),Z4620,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2257 108),Z5417,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z6727 u6 6) u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z816,Z4122,Z7679,Z816⟩,⟨Z1551,(R (R Z4757 u8 8) u72 72),Z1551,Z1551⟩,⟨Z2432,Z5704,Z2432,Z2432⟩,⟨Z3299,Z6858,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,Z7039,(R u65 Z130 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R Z4346 u22 22),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨Z1813,(R (R Z4876 u8 8) u72 72),Z1813,Z1813⟩,⟨(R (R (R Z2777 u22 22) u38 38) u53 53),(R Z6084 u6 6),(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R (R Z2777 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z506,Z3784,Z7212,Z506⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4520,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2076 57),Z5174,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2947 57),Z6475,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z714,(R (R Z4016 u8 8) u72 72),Z7467,Z714⟩,⟨Z1447,Z4656,Z1447,Z1447⟩,⟨(R u108 Z2273 108),(R Z5461 u22 22),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u110 Z3194 110),Z6752,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R u65 Z866 65),Z4162,Z7740,(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),(R (R Z4778 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2466 108),Z5775,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3317,(R Z6892 u6 6),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R Z6938 u6 6),(R u65 Z23 65)⟩,⟨Z929,Z4228,Z7809,Z929⟩,⟨Z1636,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1636,Z1636⟩,⟨(R u121 Z2525 121),Z5958,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3620,Z7085,(R Z192 u72 72)⟩,⟨(R u21 Z1151 21),Z4412,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z5053,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u55 Z2824 55),Z6136,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z565,Z3841,Z7262,Z565⟩,⟨Z1355,Z4562,Z1355,Z1355⟩,⟨(R u110 Z2150 110),Z5235,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨Z2998,(R (R Z6587 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R Z771 u77 77),Z4060,Z7531,(R Z771 u77 77)⟩,⟨Z1516,Z4706,Z1516,Z1516⟩,⟨(R u110 Z2374 110),Z5509,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3265,Z6795,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3446,(R Z6977 u6 6),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z4272,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1658,(R (R Z4831 u8 8) u72 72),Z1658,Z1658⟩,⟨Z2577,Z6000,Z2577,Z2577⟩⟩,⟨⟨(R Z349 u72 72),Z3689,Z7132,(R Z349 u72 72)⟩,⟨Z1201,Z4454,Z1201,Z1201⟩,⟨(R u37 Z1969 37),(R Z5099 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2899,Z6310,Z2899,Z2899⟩⟩,⟨⟨Z603,Z3880,Z7406,Z603⟩,⟨(R u91 Z1388 91),Z4596,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2201 108),Z5341,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u108 Z3097 108),(R (R Z6700 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z798 u8 8),Z4098,Z7644,(R Z798 u8 8)⟩,⟨Z1539,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1539,Z1539⟩,⟨Z2398,Z5578,Z2398,Z2398⟩,⟨Z3281,Z6834,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R Z7008 u6 6),(R u1 Z92 1)⟩,⟨Z1021,(R Z4318 u22 22),Z1021,Z1021⟩,⟨Z1752,(R (R Z4854 u8 8) u72 72),Z1752,Z1752⟩,⟨(R (R Z2641 u116 116) u119 119),(R Z6055 u6 6),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨Z478,Z3752,Z7194,Z478⟩,⟨Z1238,Z4488,Z1238,Z1238⟩,⟨(R (R Z2033 u8 8) u38 38),Z5144,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z6370,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z3988 u8 8) u72 72),Z7445,(R u13 (R Z643 u5 5) 13)⟩,⟨(R u27 Z1404 27),Z4628,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2261 108),(R Z5432 u22 22),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3150 121),Z6733,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4130 u22 22),(R (R Z7693 u52 52) u116 116),(R Z825 u72 72)⟩,⟨(R u27 Z1558 27),(R (R Z4762 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2443,Z5734,Z2443,Z2443⟩,⟨Z3304,(R (R Z6874 u52 52) u116 116),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z161,Z3570,Z7044,Z161⟩,⟨Z1133,(R Z4356 u22 22),Z1133,Z1133⟩,⟨Z1818,(R (R Z4886 u8 8) u72 72),Z1818,Z1818⟩,⟨Z2781,(R (R (R Z6088 u6 6) u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z510,Z3811,Z7230,Z510⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4530,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2100 121),Z5179,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),Z6498,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z718 u77 77),(R (R Z4024 u8 8) u72 72),(R (R Z7485 u52 52) u116 116),(R Z718 u77 77)⟩,⟨(R u13 Z1457 13),Z4662,(R u13 Z1457 13),(R u13 Z1457 13)⟩,⟨(R u37 Z2287 37),(R Z5480 u22 22),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u110 Z3201 110),Z6756,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z897,Z4174,Z7747,Z897⟩,⟨(R u91 Z1597 91),(R (R Z4783 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u110 (R u108 Z2472 108) 110),Z5813,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3325,(R Z6898 u6 6),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,(R Z6906 u6 6),(R u1 Z9 1)⟩,⟨Z910,Z4190,(R (R Z7765 u52 52) u116 116),Z910⟩,⟨Z1620,(R (R Z4788 u8 8) u72 72),Z1620,Z1620⟩,⟨(R u110 Z2477 110),Z5850,(R u110 Z2477 110),(R u110 Z2477 110)⟩⟩,⟨⟨(R Z166 u8 8),Z3579,Z7068,(R Z166 u8 8)⟩,⟨Z1138,(R Z4366 u22 22),Z1138,Z1138⟩,⟨Z1845,(R (R Z4898 u8 8) u72 72),Z1845,Z1845⟩,⟨Z2792,(R Z6098 u6 6),Z2792,Z2792⟩⟩,⟨⟨(R u27 Z522 27),Z3818,Z7239,(R u27 Z522 27)⟩,⟨Z1324,Z4540,Z1324,Z1324⟩,⟨Z2126,Z5189,Z2126,Z2126⟩,⟨(R u57 Z2956 57),Z6536,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u13 Z728 13),(R (R Z4036 u8 8) u72 72),(R (R Z7508 u52 52) u116 116),(R u13 Z728 13)⟩,⟨(R (R Z1498 u77 77) u85 85),Z4672,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z5492 u22 22),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3211,Z6779,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R Z6947 u6 6),(R u65 Z28 65)⟩,⟨Z934,Z4242,(R (R Z7850 u52 52) u116 116),Z934⟩,⟨Z1647,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1647,Z1647⟩,⟨Z2548,Z5970,Z2548,Z2548⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3639,Z7094,(R (R Z295 u72 72) u102 102)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z4428,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z1898 101),Z5069,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2859,Z6178,Z2859,Z2859⟩⟩,⟨⟨(R Z587 u44 44),Z3861,Z7271,(R Z587 u44 44)⟩,⟨(R u27 Z1372 27),Z4572,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2158 108),Z5309,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6613 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z776 u77 77),Z4074,(R (R Z7542 u52 52) u116 116),(R Z776 u77 77)⟩,⟨(R Z1526 u22 22),Z4716,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z5528,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3270,(R (R Z6802 u52 52) u116 116),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3472,(R (R (R Z6988 u6 6) u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z985,Z4284,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4842 u8 8) u72 72),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2588 u116 116),Z6018,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3696,Z7147,(R u13 (R u1 Z411 1) 13)⟩,⟨(R Z1223 u22 22),Z4464,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5115,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R (R Z2907 u116 116) u119 119),Z6331,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨(R u108 Z609 108),Z3891,Z7425,(R u108 Z609 108)⟩,⟨(R u91 Z1393 91),Z4606,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2250 108),Z5370,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3112 57),(R Z6717 u6 6),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z804,Z4108,Z7655,Z804⟩,⟨Z1544,(R (R Z4747 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2414,Z5604,Z2414,Z2414⟩,⟨Z3291,(R (R Z6844 u52 52) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R (R (R Z7027 u6 6) u52 52) u116 116),(R u65 Z116 65)⟩,⟨Z1036,(R Z4328 u22 22),Z1036,Z1036⟩,⟨(R Z1763 u102 102),(R (R Z4861 u8 8) u72 72),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2732 101),(R Z6066 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z485,Z3760,Z7203,Z485⟩,⟨Z1249,Z4506,Z1249,Z1249⟩,⟨(R Z2058 u102 102),Z5159,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u121 Z2940 121),Z6390,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u13 Z677 13),(R (R Z4000 u8 8) u72 72),Z7453,(R u13 Z677 13)⟩,⟨(R u91 Z1425 91),Z4638,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2266 108),(R Z5443 u22 22),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3176,Z6739,Z3176,Z3176⟩⟩,⟨⟨Z830,Z4146,Z7724,Z830⟩,⟨(R u27 Z1570 27),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2458 u44 44) u46 46),Z5748,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3310,Z6882,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R Z6912 u6 6),(R u1 Z16 1)⟩,⟨Z918,Z4210,(R (R Z7787 u52 52) u116 116),Z918⟩,⟨Z1625,(R (R Z4797 u8 8) u72 72),Z1625,Z1625⟩,⟨Z2481,Z5871,Z2481,Z2481⟩⟩,⟨⟨Z177,Z3602,Z7073,Z177⟩,⟨(R Z1142 u85 85),Z4380,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1853 108),(R (R Z4902 u8 8) u72 72),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2802 u102 102),Z6121,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u91 Z548 91),Z3824,Z7249,(R u91 Z548 91)⟩,⟨Z1330,Z4548,Z1330,Z1330⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z5208 u22 22),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2976 121),(R (R Z6556 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u13 Z738 13),(R (R Z4044 u8 8) u72 72),(R (R Z7518 u52 52) u116 116),(R u13 Z738 13)⟩,⟨Z1503,Z4688,Z1503,Z1503⟩,⟨(R u101 Z2316 101),(R Z5498 u22 22),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3247,Z6784,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,(R Z6951 u6 6),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),(R Z4254 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,(R (R Z4816 u8 8) u72 72),Z1651,Z1651⟩,⟨Z2560,Z5986,Z2560,Z2560⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3645,Z7113,(R (R Z322 u5 5) u8 8)⟩,⟨Z1182,Z4436,Z1182,Z1182⟩,⟨(R u101 Z1903 101),(R Z5073 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u55 Z2867 55),Z6196,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨(R Z591 u44 44),Z3866,(R (R Z7287 u52 52) u116 116),(R Z591 u44 44)⟩,⟨(R u91 Z1380 91),Z4582,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,(R Z5323 u22 22),Z2170,Z2170⟩,⟨Z3052,Z6618,Z3052,Z3052⟩⟩,⟨⟨Z783,Z4082,Z7558,Z783⟩,⟨Z1530,Z4726,Z1530,Z1530⟩,⟨Z2385,Z5536,Z2385,Z2385⟩,⟨Z3274,Z6820,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R (R (R Z6997 u6 6) u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z1003,Z4296,Z1003,Z1003⟩,⟨Z1712,(R (R Z4847 u8 8) u72 72),Z1712,Z1712⟩,⟨Z2592,(R Z6041 u6 6),Z2592,Z2592⟩⟩,⟨⟨(R Z455 u77 77),Z3715,(R (R Z7167 u52 52) u116 116),(R Z455 u77 77)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4472,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1995 101),Z5127,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2911 u116 116),(R (R Z6335 u52 52) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u13 Z621 13),(R (R Z3978 u8 8) u72 72),Z7431,(R u13 Z621 13)⟩,⟨(R u27 Z1397 27),Z4614,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2254 108),Z5402,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3136 121),(R Z6722 u6 6),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z810,Z4116,(R (R Z7663 u52 52) u116 116),Z810⟩,⟨Z1548,(R (R Z4754 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2429,Z5659,Z2429,Z2429⟩,⟨Z3295,Z6851,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,(R (R (R Z7033 u6 6) u52 52) u116 116),(R u65 Z126 65)⟩,⟨(R Z1040 u116 116),(R Z4338 u22 22),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1787,(R (R Z4866 u8 8) u72 72),Z1787,Z1787⟩,⟨Z2764,(R Z6070 u6 6),Z2764,Z2764⟩⟩,⟨⟨Z498,Z3776,Z7207,Z498⟩,⟨(R Z1253 u72 72),Z4514,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2063 u72 72) u102 102),Z5169,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2944 121),Z6456,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z711,(R (R Z4010 u8 8) u72 72),Z7463,Z711⟩,⟨(R u91 Z1429 91),Z4648,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2270 108),(R Z5457 u22 22),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3188,Z6747,Z3188,Z3188⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4156,Z7736,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1584 91),(R (R Z4774 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u110 Z2463 110),Z5752,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3314,(R Z6889 u6 6),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z6934 u6 6),(R u65 Z20 65)⟩,⟨Z924,Z4220,(R (R Z7793 u52 52) u116 116),Z924⟩,⟨Z1631,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1631,Z1631⟩,⟨(R Z2511 u53 53),(R Z5954 u6 6),(R Z2511 u53 53),(R Z2511 u53 53)⟩⟩,⟨⟨(R Z189 u72 72),Z3614,Z7079,(R Z189 u72 72)⟩,⟨(R Z1146 u85 85),Z4396,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u108 Z1862 108),(R Z4955 u22 22),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u55 Z2811 55),Z6133,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u91 Z557 91),Z3835,Z7257,(R u91 Z557 91)⟩,⟨Z1351,Z4556,Z1351,Z1351⟩,⟨(R u108 Z2145 108),(R Z5215 u22 22),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2980 121),Z6584,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z759,Z4052,(R (R Z7527 u52 52) u116 116),Z759⟩,⟨Z1510,Z4700,Z1510,Z1510⟩,⟨(R u110 Z2367 110),(R Z5506 u22 22),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R Z3262 u119 119),Z6790,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3441,(R Z6972 u6 6),(R u1 Z37 1)⟩,⟨(R u91 Z967 91),Z4264,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,(R (R Z4826 u8 8) u72 72),Z1655,Z1655⟩,⟨(R Z2565 u52 52),Z5995,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z343,Z3666,Z7119,Z343⟩,⟨(R (R Z1198 u85 85) u119 119),Z4446,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u37 Z1960 37),(R Z5090 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2874,(R (R Z6218 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u108 Z598 108),Z3875,Z7401,(R u108 Z598 108)⟩,⟨(R u91 Z1384 91),Z4590,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2195 u44 44),Z5337,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6690 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z790,Z4090,Z7633,Z790⟩,⟨Z1536,(R (R Z4733 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2392,Z5568,Z2392,Z2392⟩,⟨Z3278,Z6826,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z88,Z3508,(R Z7004 u6 6),Z88⟩,⟨(R Z1014 u52 52),Z4310,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1735 u38 38),(R (R Z4851 u8 8) u72 72),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u55 Z2613 55),(R Z6046 u6 6),(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨Z471,Z3722,Z7191,Z471⟩,⟨Z1232,Z4480,Z1232,Z1232⟩,⟨Z2011,Z5135,Z2011,Z2011⟩,⟨(R u121 Z2931 121),Z6358,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z3983 u8 8) u72 72),(R (R Z7440 u52 52) u116 116),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u27 Z1401 27),Z4622,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2258 108),(R Z5425 u22 22),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3143 121),(R Z6728 u6 6),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z819,Z4123,(R (R Z7682 u52 52) u116 116),Z819⟩,⟨Z1552,(R (R Z4758 u8 8) u72 72),Z1552,Z1552⟩,⟨Z2433,Z5713,Z2433,Z2433⟩,⟨Z3300,(R (R Z6859 u52 52) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z139,Z3564,Z7041,Z139⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z4348 u22 22),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨Z1814,(R (R Z4879 u8 8) u72 72),Z1814,Z1814⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z6085 u6 6) u52 52) u116 116),(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z507,Z3786,Z7214,Z507⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4522,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2083 57),Z5175,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2948 57),(R (R Z6478 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4018 u8 8) u72 72),(R (R Z7479 u52 52) u116 116),(R u110 Z715 110)⟩,⟨(R u13 Z1450 13),Z4658,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R u108 Z2274 108),(R Z5462 u22 22),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u110 Z3196 110),Z6753,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R Z878 u85 85),Z4166,Z7743,(R Z878 u85 85)⟩,⟨(R u91 Z1591 91),(R (R Z4780 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2468 108),Z5778,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3319,(R Z6893 u6 6),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3386,(R Z6941 u6 6),(R u65 Z24 65)⟩,⟨Z930,Z4230,(R (R Z7812 u52 52) u116 116),Z930⟩,⟨Z1640,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1640,Z1640⟩,⟨(R u121 Z2529 121),Z5961,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3632,Z7086,(R Z193 u72 72)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4416,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1894 101),Z5061,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z6138,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨Z566,Z3854,Z7264,Z566⟩,⟨Z1356,Z4564,Z1356,Z1356⟩,⟨(R u110 (R u108 Z2154 108) 110),Z5262,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6588 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z772 u77 77),(R Z4062 u22 22),Z7534,(R Z772 u77 77)⟩,⟨Z1519,Z4708,Z1519,Z1519⟩,⟨(R u110 (R Z2376 u102 102) 110),Z5510,(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨Z3266,Z6796,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3447,(R (R (R Z6978 u6 6) u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z4276,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1659,(R (R Z4834 u8 8) u72 72),Z1659,Z1659⟩,⟨Z2584,Z6009,Z2584,Z2584⟩⟩,⟨⟨(R Z350 u72 72),Z3690,(R (R Z7133 u52 52) u116 116),(R Z350 u72 72)⟩,⟨Z1206,Z4456,Z1206,Z1206⟩,⟨(R u55 (R u37 Z1970 37) 55),(R Z5100 u22 22),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨Z2900,Z6314,Z2900,Z2900⟩⟩,⟨⟨(R u108 Z604 108),Z3881,(R (R Z7407 u52 52) u116 116),(R u108 Z604 108)⟩,⟨(R u91 Z1389 91),Z4598,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2203 108),Z5350,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3100 u116 116),Z6708,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z799 u8 8),Z4100,Z7647,(R Z799 u8 8)⟩,⟨Z1540,(R (R Z4737 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2401,Z5579,Z2401,Z2401⟩,⟨Z3282,(R (R Z6835 u52 52) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,(R Z7011 u6 6),(R u1 Z99 1)⟩,⟨Z1026,(R Z4320 u22 22),Z1026,Z1026⟩,⟨(R Z1759 u102 102),(R (R Z4855 u8 8) u72 72),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z6058 u6 6),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨Z480,Z3754,Z7197,Z480⟩,⟨Z1240,Z4492,Z1240,Z1240⟩,⟨(R (R Z2034 u8 8) u38 38),Z5146,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2935 121),Z6381,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u13 (R Z644 u5 5) 13),(R (R (R Z3990 u8 8) u22 22) u72 72),Z7448,(R u13 (R Z644 u5 5) 13)⟩,⟨(R u91 Z1421 91),Z4630,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2262 108),(R Z5436 u22 22),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3155,Z6734,Z3155,Z3155⟩⟩,⟨⟨Z826,Z4134,Z7700,Z826⟩,⟨(R u27 Z1559 27),(R (R Z4764 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2444,Z5735,Z2444,Z2444⟩,⟨Z3305,Z6875,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3572,Z7048,(R Z162 u8 8)⟩,⟨Z1134,(R Z4358 u22 22),Z1134,Z1134⟩,⟨Z1819,(R (R Z4887 u8 8) u72 72),Z1819,Z1819⟩,⟨Z2784,(R Z6089 u6 6),Z2784,Z2784⟩⟩,⟨⟨Z511,Z3813,Z7233,Z511⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4532,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2102 121),Z5180,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2952 57),Z6514,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,(R (R Z4026 u8 8) u72 72),Z7502,Z724⟩,⟨(R u21 (R u13 Z1467 13) 21),Z4664,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u37 Z2290 37),(R Z5481 u22 22),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3202,Z6759,Z3202,Z3202⟩⟩,⟨⟨Z898,Z4178,(R (R Z7759 u52 52) u116 116),Z898⟩,⟨(R u91 Z1598 91),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u110 (R u108 Z2473 108) 110),Z5834,(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩,⟨Z3326,(R Z6900 u6 6),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39613 ok39613)
