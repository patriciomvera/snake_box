import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s23694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (node (lf 127557309112456) (lf 127552879132686) (lf 127557309112456) (lf 127557309112456)) (lf 139104127639725)) (node (node (lf 900812294652502150) (lf 15436636262) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1342104577880981538) (lf 8264898035527627112476) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 122060220809414) (lf 130852622024736) (lf 122060220809414) (lf 122060220809414)) (lf 16980549845)) (node (node (lf 101165338640520) (lf 1135014320024813612) (lf 101165338640520) (lf 101165338640520)) (node (lf 3825541145) (lf 9297996781644673400884) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 127558247841886) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841401)) (node (node (lf 34636831121435) (lf 1144037463741677664) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100905906333) (lf 127552476479496) (lf 139100905906333) (lf 139100905906333)) (lf 13134568226422340206628) (lf 3178785))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 16644636792) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053962173263921290) (lf 87971265249306) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 16040943847)) (node (node (lf 1216014782356905990) (lf 1135014318682636312) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103915460010125) (lf 9298023790048298139676) (lf 103915460010125) (lf 103915460010125)) (node (lf 1549304248956272664) (lf 103365099356196) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8389615675)) (node (node (lf 120409073885339) (lf 1026927929504596020) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 1008916280579457088) (lf 105016045559963) (lf 105016045559963)) (lf 1144037465621446814) (lf 141304358969537)) (node (node (lf 105014032031887) (lf 13423018008) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 5903651734897633214476) (lf 12953575583) (lf 12953575583)) (lf 13208364209916567371814) (lf 3440943))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 11342766243) (lf 136354475212896) (lf 11342766243) (lf 11342766243)) (node (lf 7449731087) (lf 127553684439066) (lf 7449731087) (lf 7449731087)) (lf 17248919785)) (node (node (lf 3557007385) (lf 1135014318951071772) (lf 3557007385) (lf 3557007385)) (node (lf 131404458745999) (lf 8264979106917989695528) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569883) (lf 1900648) (lf 14698569883) (lf 14698569883)) (lf 68727329366077)) (node (node (lf 33537051025421) (lf 1008911876090257472) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 1026943873765376096) (lf 33539064438813) (lf 33539064438813)) (lf 53332555735073) (lf 3260675)) (node (node (lf 53330676293663) (lf 138548935098396) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197728417) (lf 122055186694156) (lf 141300197728417) (lf 141300197728417)) (lf 16712016103) (lf 3522881))) (node (node (node (lf 11208351879) (lf 12080734260) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826474012186542088) (lf 8264979098121896673304) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14698602707) (lf 9445471644047699640352) (lf 14698602707) (lf 14698602707)) (lf 2056403)) (node (node (lf 10671546515) (lf 1135014319756378152) (lf 10671546515) (lf 10671546515)) (node (lf 466983) (lf 9298023798844391161900) (lf 466983) (lf 466983)) (node (lf 123709890928845) (lf 122058407919676) (lf 123709890928845) (lf 123709890928845)) (lf 9445872513900345000124)) (node (node (lf 103914386186381) (lf 139651400097918) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 9371954913417183887446) (lf 139101174472891) (lf 139101174472891)) (lf 1013431976714698912) (lf 3211535)) (node (node (lf 123705863938201) (lf 105564659515436) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736546106338197510) (lf 8191345237617185357836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 893035) (lf 3244369)))) (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608610) (lf 138550948364346) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 876611) (lf 108861181181966) (lf 876611) (lf 876611)) (lf 16980484301)) (node (node (lf 1269899) (lf 16913031292) (lf 1269899) (lf 1269899)) (node (lf 1342130966965370914) (lf 9297933718055750565916) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6510272597) (lf 8191345248612301635616) (lf 6510272597) (lf 6510272597)) (lf 16443416757)) (node (node (lf 32437673631771) (lf 878304193596047406) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 9298023803242437673012) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 129757942218856) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808577)) (node (node (lf 52228882915343) (lf 1144039662764933220) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401632412) (lf 120955406614536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 130307497681061) (lf 3195173))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 123159530176596) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906611405) (lf 90170288537626) (lf 15906611405) (lf 15906611405)) (lf 16040911023)) (node (node (lf 86871016292486) (lf 878297595318222876) (lf 86871016292486) (lf 86871016292486)) (node (lf 103365704188044) (lf 9298167905236374257692) (lf 103365704188044) (lf 103365704188044)) (node (lf 8255152219) (lf 127554355527716) (lf 8255152219) (lf 8255152219)) (lf 16980599003)) (node (node (lf 8043492070650799079562) (lf 878307492936286266) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 137451705696443) (lf 9298167925027583557696) (lf 137451705696443) (lf 137451705696443)) (lf 53332690051153) (lf 17249050873)) (node (node (lf 122608365592719) (lf 136349643374616) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 8117261023746805940236) (lf 17114325179) (lf 17114325179)) (lf 131407143297191) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3309953) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 136354743648356) (lf 11745419427) (lf 11745419427)) (node (lf 22549241934) (lf 9445669799132769419290) (lf 22549241934) (lf 22549241934)) (lf 140753462198504)) (node (node (lf 10182836931263069306884) (lf 1008893187278503966) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 130854635823246) (lf 1035937876733116456) (lf 130854635823246) (lf 130854635823246)) (node (lf 68725987057749) (lf 130855172161606) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180253)) (node (node (lf 4093911069) (lf 1116998270033264704) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977629) (lf 1117019164847833190) (lf 35738221977629) (lf 35738221977629)) (lf 8657838113) (lf 3383707)) (node (node (lf 10625756950164884652056) (lf 123155906297886) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1153027620231151776) (lf 8117414146134136815628) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16712016101) (lf 3227975))) (node (node (node (lf 1122313) (lf 12886040640) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 1008916277895102488) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 120957017227296) (lf 1744981) (lf 1744981)) (lf 8389599349)) (node (node (lf 14429642887) (lf 837764098019508268) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 9298113870836938735660) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 140750105870396) (lf 139103053717661) (lf 139103053717661)) (lf 70927023726687)) (node (node (lf 121506840682637) (lf 1117009268907638868) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399599773) (lf 78074452492296) (lf 103916399599773) (lf 103916399599773)) (lf 6913040483) (lf 3195157)) (node (node (lf 1008894837821505688) (lf 123156845821996) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1035937878814244998) (lf 9445732841830971326476) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16846266603) (lf 3227993)))) (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 123158187999296) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794253) (lf 129751902421006) (lf 1794253) (lf 1794253)) (lf 1957999)) (node (node (lf 147337511141389) (lf 783709902542848024) (lf 147337511141389) (lf 147337511141389)) (node (lf 7315234853) (lf 6862999529118679597084) (lf 7315234853) (lf 7315234853)) (node (lf 6510272537) (lf 9445777888822361391136) (lf 6510272537) (lf 6510272537)) (lf 13872528070710125199416)) (node (node (lf 10404224882845128286226) (lf 1135014320159031342) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711688377) (lf 9298167918430513791028) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 8191345275000580702288) (lf 140202833862815) (lf 140202833862815)) (lf 70926889394241)) (node (node (lf 105014166282395) (lf 1135043454868357240) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 130851011411976) (lf 4362592303) (lf 4362592303)) (lf 134706081079461) (lf 3408169))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 139652204838996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376005711) (lf 114359544709146) (lf 6376005711) (lf 6376005711)) (lf 140203773485231)) (node (node (lf 1204243) (lf 878307490923020316) (lf 1204243) (lf 1204243)) (node (lf 1062952877763625100) (lf 8264898036627138740254) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8255135771) (lf 9445732855025110859812) (lf 8255135771) (lf 8255135771)) (lf 17114816699)) (node (node (lf 1286173) (lf 1135009370007896122) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1026937276695609428) (lf 1548349) (lf 1548349)) (lf 6510338081) (lf 17249018081)) (node (node (lf 8191210140627843104910) (lf 102265050841116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 87970325725196) (lf 1581121) (lf 1581121)) (lf 1071984270166769830) (lf 3522871))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 6420169582758764707864) (lf 1384489) (lf 1384489)) (node (lf 14027432137) (lf 9445732849527552720922) (lf 14027432137) (lf 14027432137)) (lf 140753327947984)) (node (node (lf 10182981059645553131524) (lf 878297596123529256) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 11363716799950966136868) (lf 9298167911833444024360) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12839492374438441861204) (lf 127558113624156) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224653533)) (node (node (lf 51131384602653) (lf 1144019867797536832) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311901) (lf 9298122900026426048596) (lf 68723839311901) (lf 68723839311901)) (lf 123710025212065) (lf 3326217)) (node (node (lf 10625756967207516209176) (lf 139648580960286) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 581699) (lf 122055186694156) (lf 581699) (lf 581699)) (lf 136904835899561) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 14228217940) (lf 92919001325703) (lf 92919001325703)) (node (lf 828755251310133384) (lf 8412670144302153367576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16376307922) (lf 103364830920736) (lf 16376307922) (lf 16376307922)) (lf 8389566549)) (node (node (lf 2214797321) (lf 954857688331354156) (lf 2214797321) (lf 2214797321)) (node (lf 104465954029718) (lf 9150593961442522431532) (lf 104465954029718) (lf 104465954029718)) (node (lf 9298167940976811278492) (lf 130855172161606) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 140204578824415)) (node (node (lf 990879889489084556) (lf 1117010368419266646) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557138589) (lf 87970057289736) (lf 106115557138589) (lf 106115557138589)) (lf 15772475619) (lf 3162395)) (node (node (lf 303139) (lf 123156980039726) (lf 303139) (lf 303139)) (node (lf 114912455614601) (lf 6936696425724523053070) (lf 114912455614601) (lf 114912455614601)) (lf 68726792478765) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 14228717652) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925315) (lf 9445723835731228196878) (lf 1925315) (lf 1925315)) (lf 13503516619794991923246)) (node (node (lf 918828891447050372) (lf 1008913529116033048) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538124849165) (lf 7084387479601361141788) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120868889) (lf 120957285662756) (lf 8120868889) (lf 8120868889)) (lf 136905574121656)) (node (node (lf 87421711769747) (lf 109964250480692) (lf 87421711769747) (lf 87421711769747)) (node (lf 9150449853405299277976) (lf 9298023806540972556346) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 8707863122861712195676) (lf 140202699579551) (lf 140202699579551)) (lf 17249067261)) (node (node (lf 105014166282383) (lf 1144052853146370172) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 5903597691702104670220) (lf 8523341883) (lf 8523341883)) (lf 1099008066820260004) (lf 3195179))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 3154452519) (lf 138552827412566) (lf 3154452519) (lf 3154452519)) (node (lf 7449731143) (lf 103364428267546) (lf 7449731143) (lf 7449731143)) (lf 16040960209)) (node (node (lf 14161240211) (lf 1026927927893983260) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 8412724190796216795166) (lf 7449600047) (lf 7449600047)) (node (lf 14832853147) (lf 1622086) (lf 14832853147) (lf 14832853147)) (lf 2072701)) (node (node (lf 51129505521691) (lf 109964250579008) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 1008923977697722454) (lf 68723839311931) (lf 68723839311931)) (lf 6510321745) (lf 9482770506747171569856)) (node (node (lf 35736342749213) (lf 117658213859356) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228421268288241696) (lf 90169349013516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 57731273498665) (lf 3195197))) (node (node (node (lf 10134560903) (lf 11543863340) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 7084360455804573614104) (lf 57728185999369) (lf 57728185999369)) (node (lf 6107586579) (lf 7305649331493499338784) (lf 6107586579) (lf 6107586579)) (lf 2056437)) (node (node (lf 10268893331) (lf 954870334661230632) (lf 10268893331) (lf 10268893331)) (node (lf 103366442524836) (lf 7084387488397454164012) (lf 103366442524836) (lf 103366442524836)) (node (lf 12839492374438441811996) (lf 130856782774366) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104664395965)) (node (node (lf 51131384569869) (lf 125357748936804) (lf 51131384569869) (lf 51131384569869)) (node (lf 95507501207548606221221916) (lf 9150593983432754987092) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 141302345474257) (lf 3260685)) (node (node (lf 106113677910169) (lf 126455112319016) (lf 106113677910169) (lf 106113677910169)) (node (lf 1859779) (lf 140746884644876) (lf 1859779) (lf 1859779)) (lf 136904835670185) (lf 3293515))) (node (node (node (lf 756688309476966532) (lf 15033524320) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1044936279962452104) (lf 8265105198911463276568) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6376054855) (lf 114359947362336) (lf 6376054855) (lf 6376054855)) (lf 16712114405)) (node (node (lf 88520954929289) (lf 1035935128222482476) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639541) (lf 9372080991117006307372) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 127558113624156) (lf 69825498701911) (lf 69825498701911)) (lf 1153061709118423230)) (node (node (lf 990895282853224588) (lf 1117015865977405536) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139101174472861) (lf 108860778528776) (lf 139101174472861) (lf 139101174472861)) (lf 59930162520101) (lf 3293467)) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (node (lf 114362699792520) (lf 1163278) (lf 114362699792520) (lf 114362699792520)) (lf 13429788191944845590572) (lf 3162463))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 123157785346106) (lf 55528894308389) (lf 55528894308389)) (node (lf 745551) (lf 129751902421006) (lf 745551) (lf 745551)) (lf 16980484325)) (node (node (lf 900812294652502148) (lf 16644137080) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1342130966160048162) (lf 6641602571436743295004) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 122060220809366) (lf 140748226822176) (lf 122060220809366) (lf 122060220809366)) (lf 16980549813)) (node (node (lf 828750302635278472) (lf 1144008872681259052) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639529) (lf 7822284277342989189172) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 129757271130206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841377)) (node (node (lf 52229017165851) (lf 1035953271707844708) (lf 52229017165851) (lf 52229017165851)) (node (lf 7084401006900703232156) (lf 129751499767816) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13134604255219359170596) (lf 3211553))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 16913072252) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832771277) (lf 8117288053041151606810) (lf 14832771277) (lf 14832771277)) (lf 17114718443)) (node (node (lf 1216014783430647814) (lf 1144021517937393688) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 130304812884133) (lf 9371810766343270563868) (lf 130304812884133) (lf 130304812884133)) (node (lf 1549304248956256280) (lf 108862657576996) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8523833403)) (node (node (lf 120407194820755) (lf 1116999922052169780) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001528627387) (lf 9298113881832055013440) (lf 138001528627387) (lf 138001528627387)) (lf 1144036915530088606) (lf 17249067233)) (node (node (lf 122606218076303) (lf 116558433779736) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 84671790792716) (lf 17114341567) (lf 17114341567)) (lf 131407277777095) (lf 3375413))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 11745435815) (lf 138553498501216) (lf 11745435815) (lf 11745435815)) (node (lf 1712209) (lf 129752707727386) (lf 1712209) (lf 1712209)) (lf 15906709713)) (node (node (lf 5704491033) (lf 878300893987373086) (lf 5704491033) (lf 5704491033)) (node (lf 104465350049934) (lf 8265006128515753967656) (lf 104465350049934) (lf 104465350049934)) (node (lf 16846119067) (lf 1933420) (lf 16846119067) (lf 16846119067)) (lf 68726792364093)) (node (node (lf 51129237069837) (lf 1008913531800387648) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 1117015866312949856) (lf 68723570860077) (lf 68723570860077)) (lf 70925010313249) (lf 3318163)) (node (node (lf 35736342732825) (lf 139648446742556) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695649) (lf 127552744914956) (lf 141300197695649) (lf 141300197695649)) (lf 15638257865) (lf 3547567))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 7822284261949826400280) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430134419) (lf 103364830920736) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 14429642899) (lf 1144021519011135528) (lf 14429642899) (lf 14429642899)) (node (lf 1396149973103722518) (lf 9371810775139363586092) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 139103322218709) (lf 127555966140476) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513899808129212)) (node (node (lf 121506572230797) (lf 963886881576763476) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665325) (lf 9298276029010826690656) (lf 103916399665325) (lf 103916399665325)) (lf 9445746397716005126304) (lf 3244303)) (node (node (lf 123708011454621) (lf 13423181868) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023060679) (lf 8707854071681992327180) (lf 127008023060679) (lf 127008023060679)) (lf 909419) (lf 3260753)))) (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 13423345728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876635) (lf 120955809267726) (lf 876635) (lf 876635)) (lf 16980484269)) (node (node (lf 1155085) (lf 17046790270) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 7822203199355556839452) (lf 1417261) (lf 1417261)) (node (lf 8120885333) (lf 8707854082677108604960) (lf 8120885333) (lf 8120885333)) (lf 9298276040562678857908)) (node (node (lf 50031738724379) (lf 1026927929101942830) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 954873084245606452) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 140753058660456) (lf 123710025195679) (lf 123710025195679)) (lf 70927023611969)) (node (node (lf 86441664369572614550798358) (lf 1117019164512288870) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808193998979228) (lf 122054918258696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 134706081112293) (lf 3260709))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 125358553464916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14832738445) (lf 103364428267546) (lf 14832738445) (lf 14832738445)) (lf 17114718383)) (node (node (lf 95667109314694) (lf 878300893853155356) (lf 95667109314694) (lf 95667109314694)) (node (lf 129754989961380) (lf 9371954881531346681884) (lf 129754989961380) (lf 129754989961380)) (node (lf 6241869851) (lf 129753378816036) (lf 6241869851) (lf 6241869851)) (lf 16980598971)) (node (node (lf 8043618172539944263818) (lf 954870335869190202) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261210) (lf 9371954901322555981888) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 53332690051105) (lf 141304224751841)) (node (node (lf 7010483411371519295630) (lf 92369446043676) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 9445426597056309575692) (lf 12819226783) (lf 12819226783)) (lf 1071984270166999238) (lf 3359031))) (node (node (node (lf 1105927) (lf 10201686040) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 138555109113976) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 8560280126788628873242) (lf 184724396580942) (lf 184724396580942)) (lf 130857723298000)) (node (node (lf 10182981046451145162756) (lf 1134993976845107230) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1071961176664227982) (lf 1117002670025932840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555767837) (lf 122059750096976) (lf 53332555767837) (lf 53332555767837)) (lf 139105067180221)) (node (node (lf 6241394717) (lf 1116999922857476160) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311925) (lf 8265105231896812109908) (lf 68723839311925) (lf 68723839311925)) (lf 70925010214945) (lf 3178761)) (node (node (lf 87046201075363972919820312) (lf 125354929586206) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1153027620231119008) (lf 108861046964236) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15638241481) (lf 3260743))) (node (node (node (lf 1188963496369373188) (lf 13087801408) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101716168319113) (lf 1117002668952191000) (lf 101716168319113) (lf 101716168319113)) (node (lf 761941) (lf 122056528871456) (lf 761941) (lf 761941)) (lf 8121131109)) (node (node (lf 7895918115861830975622) (lf 878304193461829676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 8265105209906579554348) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344076) (lf 120959567364166) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 14093889002893577273406)) (node (node (lf 121508719763613) (lf 1135023667417153620) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021037) (lf 84671522357256) (lf 139100906021037) (lf 139100906021037)) (lf 6778806307) (lf 3227925)) (node (node (lf 1008911880453079196) (lf 136350985551916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486466154191170060422) (lf 5903651735997144842254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943843) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3260781) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 136352327729216) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925325) (lf 130851414065166) (lf 1925325) (lf 1925325)) (lf 69826438324327)) (node (node (lf 1206988891270258692) (lf 878307490654584856) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4094009357) (lf 7084360458003596869660) (lf 4094009357) (lf 4094009357)) (node (lf 8120885273) (lf 103365099356196) (lf 8120885273) (lf 8120885273)) (lf 140754200461544)) (node (node (lf 10404368998033204142098) (lf 1144009972192886830) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416524441) (lf 7822284280641524072506) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 8707854109065387671632) (lf 140202699612375) (lf 140202699612375)) (lf 70926620958785)) (node (node (lf 122606352326811) (lf 1135043458626453624) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 9445669789237164769288) (lf 8523358271) (lf 8523358271)) (lf 1099008067021611234) (lf 3457321))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 123159664394326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449747535) (lf 120956614574106) (lf 7449747535) (lf 7449747535)) (lf 1144045712696983726)) (node (node (lf 221203) (lf 954848892238331932) (lf 221203) (lf 221203)) (node (lf 1433647) (lf 8265006123018195828766) (lf 1433647) (lf 1433647)) (node (lf 14967087323) (lf 1540156) (lf 14967087323) (lf 14967087323)) (lf 16846250171)) (node (node (lf 2214830107) (lf 1135014320964337722) (lf 2214830107) (lf 2214830107)) (node (lf 35738222026805) (lf 1117009269243183188) (lf 35738222026805) (lf 35738222026805)) (lf 70925010329681) (lf 17249018049)) (node (node (lf 8191210140077751713934) (lf 105563585773596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862567457) (lf 8117288045344570212364) (lf 70922862567457) (lf 70922862567457)) (lf 1071983720075411622) (lf 3359035))) (node (node (node (lf 4764803079) (lf 10604339230) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 7822122132363240767512) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206733) (lf 9445777885523826507802) (lf 15101206733) (lf 15101206733)) (lf 958563)) (node (node (lf 10182981059645553180676) (lf 878300894658461736) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 103916265447589) (lf 6862999537914772619308) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839366271999406669852) (lf 129757136912476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224522429)) (node (node (lf 4093878285) (lf 1144021520621748288) (lf 4093878285) (lf 4093878285)) (node (lf 33538661785629) (lf 9371909876321398472788) (lf 33538661785629) (lf 33538661785629)) (lf 141302345490641) (lf 3178765)) (node (node (lf 88521357631641) (lf 13423149096) (lf 88521357631641) (lf 88521357631641)) (node (lf 680003) (lf 127552744914956) (lf 680003) (lf 680003)) (lf 16712016073) (lf 3195211))) (node (node (node (lf 110511187370119) (lf 14228676692) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936279962468516) (lf 9150539907251877609496) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134155184283858) (lf 8117414157129253093408) (lf 134155184283858) (lf 134155184283858)) (lf 8389566517)) (node (node (lf 270361) (lf 1008900883859898412) (lf 270361) (lf 270361)) (node (lf 1515577) (lf 9298167914032467279916) (lf 1515577) (lf 1515577)) (node (lf 9298154428528259072156) (lf 120960238452816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140203773386943)) (node (node (lf 990895282853224602) (lf 1026943873429831776) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472885) (lf 90169080578056) (lf 139101174472885) (lf 139101174472885)) (lf 15504007331) (lf 3195163)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147913) (lf 87970459942926) (lf 128106595147913) (lf 128106595147913)) (lf 68726792429613) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 14362935382) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925339) (lf 9445732842930482954254) (lf 1925339) (lf 1925339)) (lf 13503584176538449985582)) (node (node (lf 918828892453707914) (lf 1026927927625547800) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 59927477723173) (lf 9297996768450533867548) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120967193) (lf 122056797306916) (lf 8120967193) (lf 8120967193)) (lf 140754200363192)) (node (node (lf 102815008792731) (lf 954870335466537012) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 8412670162993851039802) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 9445732885811436437596) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304359002337)) (node (node (lf 122606352326799) (lf 1144052856904466556) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228243487) (lf 78074720927756) (lf 4228243487) (lf 4228243487)) (lf 1099008067021611172) (lf 3244331))) (node (node (node (lf 73733) (lf 3391869) (lf 73733) (lf 73733)) (node (lf 6912548903) (lf 139652339056726) (lf 6912548903) (lf 6912548903)) (node (lf 5302181903) (lf 8117414153830718210074) (lf 5302181903) (lf 5302181903)) (lf 17248936169)) (node (node (lf 115459056910483) (lf 1116978478823964700) (lf 115459056910483) (lf 115459056910483)) (node (lf 7449468943) (lf 8264916056523206393896) (lf 7449468943) (lf 7449468943)) (node (lf 14967070931) (lf 1704016) (lf 14967070931) (lf 14967070931)) (lf 70926889492573)) (node (node (lf 1946378253) (lf 954870336271843392) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 1026938376207237206) (lf 33539064504365) (lf 33539064504365)) (lf 8657838173) (lf 3162371)) (node (node (lf 53328528793629) (lf 123155772080156) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691421857) (lf 1146892) (lf 106115691421857) (lf 106115691421857)) (lf 66527500754985) (lf 3350935))) (node (node (node (lf 11208302727) (lf 13087637548) (lf 11208302727) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 9150395792063801491480) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14430150867) (lf 8117306070738196004896) (lf 14430150867) (lf 14430150867)) (lf 2007267)) (node (node (lf 10671562903) (lf 1008913530189774888) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675520925860) (lf 9297996777246626889772) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 123709890978005) (lf 108864268189756) (lf 123709890978005) (lf 123709890978005)) (lf 139104127525053)) (node (node (lf 88521223397517) (lf 126457260564582) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557187765) (lf 9298167936022699835476) (lf 106115557187765) (lf 106115557187765)) (lf 123709890896033) (lf 3293453)) (node (node (lf 123705863954585) (lf 136350717116456) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 8191291194421656813580) (lf 1630279) (lf 1630279)) (lf 9150634525732254580904) (lf 3342667))) (node (node (node (lf 900803497552822404) (lf 15033172035) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3154485283) (lf 9150548914451132366872) (lf 3154485283) (lf 3154485283)) (node (lf 122609976631495) (lf 120957017227296) (lf 122609976631495) (lf 122609976631495)) (lf 16712114389)) (node (node (lf 101715631349897) (lf 1116987274916986924) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 8265096203806836424750) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 129757136912476) (lf 53332690001951) (lf 53332690001951)) (lf 1153061708313116862)) (node (node (lf 1302559) (lf 1135030260728823904) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 114358336749576) (lf 103915996946589) (lf 103915996946589)) (lf 59930430971941) (lf 3326235)) (node (node (lf 24741763391523) (lf 138550545711156) (lf 24741763391523) (lf 24741763391523)) (node (lf 1044949476249747592) (lf 114358739402766) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906726117) (lf 3211615))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (node (lf 55528088969221) (lf 125356808634426) (lf 55528088969221) (lf 55528088969221)) (node (lf 876623) (lf 130851414065166) (lf 876623) (lf 876623)) (lf 15906676941)) (node (node (lf 1155211) (lf 16644595832) (lf 1155211) (lf 1155211)) (node (lf 1342130966965370924) (lf 6862963500321660567580) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 118211594469526) (lf 8117459193125526880288) (lf 118211594469526) (lf 118211594469526)) (lf 16443547861)) (node (node (lf 101165808427144) (lf 1144021519279570988) (lf 101165808427144) (lf 101165808427144)) (node (lf 12953526453) (lf 7896071253637961613364) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 130856782774366) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841345)) (node (node (lf 34636831121423) (lf 1117018065000661092) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401697964) (lf 103363220307976) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13134604257418583777316) (lf 3277089))) (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 17047289982) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906513101) (lf 8191075029336124031002) (lf 15906513101) (lf 15906513101)) (lf 16040943791)) (node (node (lf 1216014783430770703) (lf 878294296783290396) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 130303739076749) (lf 8412724189696705167388) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 120957285662756) (lf 1794139) (lf 1794139)) (lf 17114833147)) (node (node (lf 120409073901723) (lf 1135014320561684532) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 9298122889031309770816) (lf 138001394393243) (lf 138001394393243)) (lf 1843297) (lf 17249067201)) (node (node (lf 122608365592731) (lf 117657945423896) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 6936669403027247153164) (lf 12819325103) (lf 12819325103)) (lf 128108608413863) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 139653010145376) (lf 11342766215) (lf 11342766215)) (node (lf 184724396580942) (lf 130852219371546) (lf 184724396580942) (lf 184724396580942)) (lf 17248919761)) (node (node (lf 5704687641) (lf 864777999202385950) (lf 5704687641) (lf 5704687641)) (node (lf 130854635823270) (lf 954873083440300072) (lf 130854635823270) (lf 130854635823270)) (node (lf 9224371956933029675162) (lf 1949806) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658419772)) (node (node (lf 51131384569883) (lf 1026927930309902400) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 1035953272043389028) (lf 68723570860061) (lf 68723570860061)) (lf 8657838161) (lf 3326211)) (node (node (lf 53330676293657) (lf 116558836432926) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118368) (lf 129751768203276) (lf 869299194305118368) (lf 869299194305118368)) (lf 15638257833) (lf 3162439))) (node (node (node (lf 13355901063) (lf 12483387450) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378424328) (lf 9298023787849274884120) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14698569875) (lf 1310752) (lf 14698569875) (lf 14698569875)) (lf 137455329886418)) (node (node (lf 10671546503) (lf 878297596391964716) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 954873083708735532) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 129754989428796) (lf 123709890928797) (lf 123709890928797)) (lf 9445872510601273245884)) (node (node (lf 121508719730843) (lf 1008922877850550356) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399665309) (lf 9372063005305799114848) (lf 103916399665309) (lf 103916399665309)) (lf 1153045214564843680) (lf 3326223)) (node (node (lf 123708011454617) (lf 116559775957036) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044231) (lf 8781641047976964751372) (lf 127008023044231) (lf 127008023044231)) (lf 16040960235) (lf 3293521)))) (node (node (node (node (lf 548871) (lf 3539303) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608580) (lf 116561118134336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1486246157188972610) (lf 122055320911886) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 15906480301)) (node (node (lf 147336437276676) (lf 17047249022) (lf 147336437276676) (lf 147336437276676)) (node (lf 4094009381) (lf 7895990175650529263644) (lf 4094009381) (lf 4094009381)) (node (lf 5839167513) (lf 9445723845626832846880) (lf 5839167513) (lf 5839167513)) (lf 2039929)) (node (node (lf 50031738740763) (lf 1035935128356700206) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526441) (lf 1008916279774150708) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 130857722298476) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590881)) (node (node (lf 88521357615255) (lf 1135033563021803622) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 127552476479496) (lf 1564735) (lf 1564735)) (lf 130307766132901) (lf 3326245))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 136353669906516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15906480269) (lf 1261594) (lf 15906480269) (lf 15906480269)) (lf 140203773485287)) (node (node (lf 95668115988618) (lf 837755301926486044) (lf 95668115988618) (lf 95668115988618)) (node (lf 129753983254668) (lf 9372062967922403770396) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376087579) (lf 130852890460196) (lf 6376087579) (lf 6376087579)) (lf 17114816747)) (node (node (lf 8043618171440365453450) (lf 1008913531397734458) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 137451571470490) (lf 963886881912307796) (lf 137451571470490) (lf 137451571470490)) (lf 6510338129) (lf 17249050817)) (node (node (lf 8191075032088930599054) (lf 94568469331996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 87970325725196) (lf 17114325167) (lf 17114325167)) (lf 1071984270166999206) (lf 3408183))) (node (node (node (lf 1006706695) (lf 13087473688) (lf 1006706695) (lf 1006706695)) (node (lf 15503581351) (lf 139654620758136) (lf 15503581351) (lf 15503581351)) (node (lf 184724396580942) (lf 8707854079378573721626) (lf 184724396580942) (lf 184724396580942)) (lf 140753462198480)) (node (node (lf 10182981059645553180690) (lf 1144001176099864606) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 4094107701) (lf 7896161319033439420456) (lf 4094107701) (lf 4094107701)) (node (lf 68725987057693) (lf 127557308317776) (lf 68725987057693) (lf 68725987057693)) (lf 139105067049149)) (node (node (lf 33537319477261) (lf 1135012668542779456) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221912093) (lf 8412679184486756958292) (lf 35738221912093) (lf 35738221912093)) (lf 123710025212113) (lf 3211529)) (node (node (lf 10625756967207516225564) (lf 136350046027806) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1153027620096901280) (lf 114358605185036) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 15638241449) (lf 3293511))) (node (node (node (lf 1188972292462395396) (lf 1638539) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128104447385737) (lf 7896161310237346398232) (lf 128104447385737) (lf 128104447385737)) (node (lf 134155184283858) (lf 127554087092256) (lf 134155184283858) (lf 134155184283858)) (lf 8121131061)) (node (node (lf 1253401) (lf 878307491996762156) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 8412724198492798189612) (lf 1564823) (lf 1564823)) (node (lf 8265136760400524181660) (lf 122059079008326) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358887647)) (node (node (lf 121508719730829) (lf 1144030866671910996) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 84671522357256) (lf 139100906021021) (lf 139100906021021)) (lf 7181492323) (lf 3277077)) (node (node (lf 1008911880453079192) (lf 102266258800686) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1035945575395639430) (lf 84671925010446) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1126030764565946594) (lf 3178845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 138551351017536) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679499) (lf 140747018862606) (lf 1679499) (lf 1679499)) (lf 69826438291503)) (node (node (lf 774704907278172292) (lf 954870333587488792) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7315365933) (lf 9150395794262824747036) (lf 7315365933) (lf 7315365933)) (node (lf 8120967253) (lf 1343524) (lf 8120967253) (lf 8120967253)) (lf 1153058410180968632)) (node (node (lf 10404369013426501156891) (lf 878304193998700596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622825) (lf 7896071256936496496698) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 9445723872015111913552) (lf 122610245099679) (lf 122610245099679)) (lf 14167680482238421467232)) (node (node (lf 88521357582479) (lf 1144050654123114616) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341807) (lf 9445723832432693313544) (lf 4228341807) (lf 4228341807)) (lf 1062977070778040484) (lf 3522857))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 125358687682646) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465167) (lf 122056126218266) (lf 5436465167) (lf 5436465167)) (lf 16040960233)) (node (node (lf 10403111059) (lf 1008892087766876188) (lf 10403111059) (lf 10403111059)) (node (lf 3154436111) (lf 954873082769211422) (lf 3154436111) (lf 3154436111)) (node (lf 14832853203) (lf 120958896275516) (lf 14832853203) (lf 14832853203)) (lf 16846119099)) (node (node (lf 18143888236557) (lf 1144016569262653498) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026797) (lf 1135023667752697940) (lf 35738222026797) (lf 35738222026797)) (lf 53332689952801) (lf 141303956119745)) (node (node (lf 1318945) (lf 13423050780) (lf 1318945) (lf 1318945)) (node (lf 11806208975238779568160) (lf 8191075021639542636556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1908841) (lf 3506491))) (node (node (node (lf 4764852231) (lf 11275427880) (lf 4764852231) (lf 4764852231)) (node (lf 31338833158153) (lf 7822176175558769311768) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206729) (lf 90170691190816) (lf 15101206729) (lf 15101206729)) (lf 1007715)) (node (node (lf 2080579607) (lf 878307491728326696) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025317) (lf 7084360466799689891884) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861148) (lf 140752253354076) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664527069)) (node (node (lf 6241361933) (lf 116561655914580) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810925) (lf 8412724220483030745172) (lf 68723570810925) (lf 68723570810925)) (lf 123710025113761) (lf 3195149)) (node (node (lf 106113677910173) (lf 117659019165736) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630403) (lf 129751768203276) (lf 1630403) (lf 1630403)) (lf 16712016041) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 14362435670) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044928033423917192) (lf 9298113859841822457880) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16376365269) (lf 8191201133424225517600) (lf 16376365269) (lf 16376365269)) (lf 7852564533)) (node (node (lf 204809) (lf 1008913530458210348) (lf 204809) (lf 204809)) (node (lf 4362543157) (lf 9298276000423524368428) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 140751448047696) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153061709118554334)) (node (node (lf 8117414157133615939724) (lf 1035951072684589152) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 90169080578056) (lf 106115557073053) (lf 106115557073053)) (lf 15772442787) (lf 3244315)) (node (node (lf 15235063971) (lf 105565196386356) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 90169483231246) (lf 128107132035209) (lf 128107132035209)) (lf 1639370194860933164) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 15034024032) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794187) (lf 87971265249306) (lf 1794187) (lf 1794187)) (lf 13503584176538181550126)) (node (node (lf 7527046286980775231620) (lf 1116999920173121560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 8265006121918684200988) (lf 59926403915789) (lf 59926403915789)) (node (lf 1549304248956272724) (lf 129753378816036) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 8523849851)) (node (node (lf 120407194837147) (lf 1008905281906409524) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124059) (lf 9150539925943575281722) (lf 4094124059) (lf 4094124059)) (lf 1008928926708973726) (lf 141304359002305)) (node (node (lf 122608365609119) (lf 85772107743256) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 78074720927756) (lf 12953575611) (lf 12953575611)) (lf 1892455) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 3154436131) (lf 125359358771296) (lf 3154436131) (lf 3154436131)) (node (lf 7449862223) (lf 120956614574106) (lf 7449862223) (lf 7449862223)) (lf 16040927441)) (node (node (lf 1946361875) (lf 1116999920441557020) (lf 1946361875) (lf 1946361875)) (node (lf 11142328850567594819598) (lf 900815594260381736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16846151899) (lf 1802332) (lf 16846151899) (lf 16846151899)) (lf 70926889492541)) (node (node (lf 4093878299) (lf 963877535526600768) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 1117010368754810966) (lf 33539064504349) (lf 33539064504349)) (lf 6510321697) (lf 3195139)) (node (node (lf 35736342749209) (lf 125354795368476) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 108861046964236) (lf 141300197744801) (lf 141300197744801)) (lf 66527500738601) (lf 3375425))) (node (node (node (lf 13355786375) (lf 11678081070) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786378440740) (lf 7084387477402337886232) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14698586323) (lf 8707601881097975398432) (lf 14698586323) (lf 14698586323)) (lf 2007251)) (node (node (lf 10268893319) (lf 1035935127954047016) (lf 10268893319) (lf 10268893319)) (node (lf 134153036562613) (lf 8265006130714777223212) (lf 134153036562613) (lf 134153036562613)) (node (lf 123709890977949) (lf 114361826410556) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513900345131228)) (node (node (lf 103914654638235) (lf 136352865214584) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557187757) (lf 9298185950421209350228) (lf 106115557187757) (lf 106115557187757)) (lf 141302345474209) (lf 3326221)) (node (node (lf 123708011454623) (lf 98967589650476) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736550504854511682) (lf 8707800028486463782924) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1925227) (lf 3178833))) (node (node (node (lf 900812293645844612) (lf 15033983072) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3959808045) (lf 9150593950447406153752) (lf 3959808045) (lf 3959808045)) (node (lf 118211661586583) (lf 127554087092256) (lf 118211661586583) (lf 118211661586583)) (lf 16712114357)) (node (node (lf 87971199107208) (lf 1116999921515298860) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362543129) (lf 7084387492795500675124) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 130856648556636) (lf 69825498701855) (lf 69825498701855)) (lf 1148555359906676926)) (node (node (lf 18144022454295) (lf 1135030264486920288) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100905971885) (lf 120955406614536) (lf 139100905971885) (lf 139100905971885)) (lf 64328745918501) (lf 3440927)) (node (node (lf 55528088969251) (lf 105565599039546) (lf 55528088969251) (lf 55528088969251)) (node (lf 127556839325832) (lf 120955809267726) (lf 127556839325832) (lf 127556839325832)) (lf 16980484331) (lf 3244383))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 136351925076026) (lf 55528894341157) (lf 55528894341157)) (node (lf 745539) (lf 103363622961166) (lf 745539) (lf 745539)) (lf 15906676909)) (node (node (lf 1171595) (lf 16912572540) (lf 1171595) (lf 1171595)) (node (lf 1342130966965354530) (lf 7084324429206577840156) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 122060220711062) (lf 8707755003485306273824) (lf 122060220711062) (lf 122060220711062)) (lf 16443547829)) (node (node (lf 1269787) (lf 878300895061114926) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 8265006135112823734324) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 140752387571806) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023808609)) (node (node (lf 52229017165839) (lf 1135032463510175844) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697948) (lf 114358336749576) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 130307766132963) (lf 3326241))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 117661971955796) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027432077) (lf 90170288537626) (lf 14027432077) (lf 14027432077)) (lf 17114718439)) (node (node (lf 9961593105864873598982) (lf 774704907143184412) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304812884109) (lf 9150593952646429409308) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376104027) (lf 122056797306916) (lf 6376104027) (lf 6376104027)) (lf 16980599019)) (node (node (lf 6862900449933387776138) (lf 1144021519816441908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466222637210) (lf 9150593972437638709312) (lf 104466222637210) (lf 104466222637210)) (lf 6510338141) (lf 141304358772929)) (node (node (lf 122606218043535) (lf 123155503644696) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 84671790792716) (lf 12819325087) (lf 12819325087)) (lf 131407143526599) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3211649) (lf 11074084997) (lf 11074084997)) (node (lf 15503532199) (lf 126459138850916) (lf 15503532199) (lf 15503532199)) (node (lf 184724396580942) (lf 140747824168986) (lf 184724396580942) (lf 184724396580942)) (lf 17248886993)) (node (node (lf 5704687645) (lf 954870333990141982) (lf 5704687645) (lf 5704687645)) (node (lf 130853629116558) (lf 1026930677478359080) (lf 130853629116558) (lf 130853629116558)) (node (lf 1810525) (lf 2097280) (lf 1810525) (lf 1810525)) (lf 114852675792889672658288700)) (node (node (lf 2214830093) (lf 1035935129564659776) (lf 2214830093) (lf 2214830093)) (node (lf 35738221977645) (lf 1117018065336205412) (lf 35738221977645) (lf 35738221977645)) (lf 6510223393) (lf 3547567)) (node (node (lf 10625612834976808796184) (lf 117658348077086) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1153027620231151800) (lf 103363488743436) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108608430249) (lf 3211591))) (node (node (node (lf 13356032135) (lf 13087752250) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 963880281621315608) (lf 92919941079177) (lf 92919941079177)) (node (lf 8043744303020015894674) (lf 114359947362336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007157)) (node (node (lf 14429708439) (lf 878300894926897196) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 1008916279237279788) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 130854501072956) (lf 139103322218653) (lf 139103322218653)) (lf 2089087)) (node (node (lf 103914654638221) (lf 1026937276360065108) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021045) (lf 9372081019704308629600) (lf 139100906021045) (lf 139100906021045)) (lf 1153045214430625952) (lf 3178773)) (node (node (lf 864779649745649816) (lf 117659287601196) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 963880284776317062) (lf 9445723834631716569100) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906726115) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3178861) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 117660629778496) (lf 95119098552483) (lf 95119098552483)) (node (lf 1679555) (lf 127552879132686) (lf 1679555) (lf 1679555)) (lf 9298226494919463764140)) (node (node (lf 147337511018500) (lf 878294296514854936) (lf 147337511018500) (lf 147337511018500)) (node (lf 3020201997) (lf 8264925057125391384604) (lf 3020201997) (lf 3020201997)) (node (lf 8120967255) (lf 9445732852826087604256) (lf 8120967255) (lf 8120967255)) (lf 8658034793)) (node (node (lf 50031738707987) (lf 1116999921649516590) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526425) (lf 7896161325630509187124) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 140753461313646) (lf 123710025162911) (lf 123710025162911)) (lf 70926889590849)) (node (node (lf 88521357615247) (lf 1144040762276560998) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 129751499767816) (lf 4362592315) (lf 4362592315)) (lf 134705812644005) (lf 3375401))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 138552693194836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436465223) (lf 108861986488346) (lf 5436465223) (lf 5436465223)) (lf 131407411994799)) (node (node (lf 783713206178758790) (lf 864776899690758172) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 129754989961356) (lf 7822176178857304195102) (lf 129754989961356) (lf 129754989961356)) (node (lf 6107586587) (lf 140748495257636) (lf 6107586587) (lf 6107586587)) (lf 17114816731)) (node (node (lf 8043618172539877081226) (lf 1116999922454822970) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 137451705688218) (lf 1008922878186094676) (lf 137451705688218) (lf 137451705688218)) (lf 8657838175) (lf 141304224555201)) (node (node (lf 8191210140627843104918) (lf 98966515908636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 6936696424625011425292) (lf 17114325151) (lf 17114325151)) (lf 1044962122311188646) (lf 3424567))) (node (node (node (lf 1543577607) (lf 10470121500) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 22549364817) (lf 9445723842328297963546) (lf 22549364817) (lf 22549364817)) (lf 140753462165712)) (node (node (lf 10182981059645284696068) (lf 878296496611885096) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 4094074917) (lf 9150593959243499175976) (lf 4094074917) (lf 4094074917)) (node (lf 68725718556701) (lf 122060555403356) (lf 68725718556701) (lf 68725718556701)) (lf 141304224719069)) (node (node (lf 51129505521677) (lf 1135014321366990912) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311917) (lf 9150548947436481200212) (lf 68723839311917) (lf 68723839311917)) (lf 141302345490653) (lf 3227913)) (node (node (lf 10625756967207516225560) (lf 138549069316126) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1597507) (lf 120955675049996) (lf 1597507) (lf 1597507)) (lf 136904835899593) (lf 3342663))) (node (node (node (lf 1188972293469052932) (lf 1638595) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128105521160329) (lf 8265096191712208519192) (lf 128105521160329) (lf 128105521160329)) (node (lf 14765695186) (lf 130852622024736) (lf 14765695186) (lf 14765695186)) (lf 8389566565)) (node (node (lf 1677910025) (lf 109964250415148) (lf 1677910025) (lf 1677910025)) (node (lf 1368215) (lf 8486511174787770613804) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344028) (lf 129755660517446) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358756543)) (node (node (lf 846764701413228684) (lf 1008923977362178134) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557138605) (lf 9445426594857286320136) (lf 106115557138605) (lf 106115557138605)) (lf 15504023779) (lf 3326229)) (node (node (lf 1008911880453062808) (lf 116559910174766) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 128107132035271) (lf 87970459942926) (lf 128107132035271) (lf 128107132035271)) (lf 1941613) (lf 3195229)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 139650862661696) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794243) (lf 9445669792535699652622) (lf 1794243) (lf 1794243)) (lf 13503584176538450182222)) (node (node (lf 918820095354028164) (lf 963877532842246168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7315234829) (lf 9297969746852769595420) (lf 7315234829) (lf 7315234829)) (node (lf 6510256153) (lf 114360215797796) (lf 6510256153) (lf 6510256153)) (lf 140754200461496)) (node (node (lf 10404369013426366930962) (lf 878307492533633076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622809) (lf 8265006138411358617658) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 9445732879214366670928) (lf 140202699612319) (lf 140202699612319)) (lf 141304359002361)) (node (node (lf 122606352326807) (lf 1144050657881211000) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 9445732839631948070920) (lf 4228341791) (lf 4228341791)) (lf 1099005867797004452) (lf 3162411))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 127553684439066) (lf 6375989319) (lf 6375989319)) (lf 17248936173)) (node (node (lf 14161207443) (lf 1008913529384468508) (lf 14161207443) (lf 14161207443)) (node (lf 4228243471) (lf 9150539910550412492830) (lf 4228243471) (lf 4228243471)) (node (lf 16846135515) (lf 129754989428796) (lf 16846135515) (lf 16846135515)) (lf 9372081034554964132026)) (node (node (lf 33537319477275) (lf 1144021520219095098) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 1144030867007455316) (lf 35738222026781) (lf 35738222026781)) (lf 70925010329633) (lf 17248821441)) (node (node (lf 18144022470681) (lf 116558702215196) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705601592) (lf 90169349013516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 66527500755045) (lf 3522875))) (node (node (node (lf 9597689991) (lf 13087604776) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 8264925054926368129048) (lf 57727112224777) (lf 57727112224777)) (node (lf 123159329734856) (lf 90170691190816) (lf 123159329734856) (lf 123159329734856)) (lf 1666398940121808978)) (node (node (lf 5838725143) (lf 109964250382376) (lf 5838725143) (lf 5838725143)) (node (lf 134702859460773) (lf 9297969755648862617644) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492372788973043740) (lf 127558247841886) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527037)) (node (node (lf 6241624093) (lf 117661167542358) (lf 6241624093) (lf 6241624093)) (node (lf 68723570745373) (lf 8486511196778003169364) (lf 68723570745373) (lf 68723570745373)) (lf 141302345490593) (lf 3244301)) (node (node (lf 123705863954589) (lf 125355600674856) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728707) (lf 130851279847436) (lf 1728707) (lf 1728707)) (lf 15638012073) (lf 3260747))) (node (node (node (lf 110512261243017) (lf 14362894422) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468488) (lf 9371900836136794882072) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1761367) (lf 108862389141536) (lf 1761367) (lf 1761367)) (lf 16980582645)) (node (node (lf 2214797321) (lf 1026927928967725100) (lf 2214797321) (lf 2214797321)) (node (lf 3825639465) (lf 9372062976718496792620) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 122060555403356) (lf 1826911) (lf 1826911)) (lf 1153061709118554302)) (node (node (lf 990895282651873420) (lf 1117015862219309152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472877) (lf 1114120) (lf 139101174472877) (lf 139101174472877)) (lf 8634112179769926238370) (lf 3277083)) (node (node (lf 124255955353763) (lf 117659824472116) (lf 124255955353763) (lf 124255955353763)) (node (lf 127557309112518) (lf 90169483231246) (lf 127557309112518) (lf 127557309112518)) (lf 1639378441399517228) (lf 3342685)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 15302459492) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925259) (lf 6936696432321592819738) (lf 1925259) (lf 1925259)) (lf 110621361574202983892762670)) (node (node (lf 1171471) (lf 1134990678310223896) (lf 1171471) (lf 1171471)) (node (lf 59927477723149) (lf 9150449837458353291292) (lf 59927477723149) (lf 59927477723149)) (node (lf 1549291054145634328) (lf 130852890460196) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8389615707)) (node (node (lf 120407060603027) (lf 1008913530995081268) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751533025091610) (lf 9298167921729048674362) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1144037465621479582) (lf 17249067257)) (node (node (lf 87421577519247) (lf 95667712540696) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 8117206980551277395980) (lf 12953575599) (lf 12953575599)) (lf 61029942616135) (lf 3326251))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (node (lf 6375989263) (lf 122056126218266) (lf 6375989263) (lf 6375989263)) (lf 17248936145)) (node (node (lf 5704458259) (lf 1134992877333479452) (lf 5704458259) (lf 5704458259)) (node (lf 131403384938639) (lf 7822257249148155150376) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967070875) (lf 1818718) (lf 14967070875) (lf 14967070875)) (lf 70926889361469)) (node (node (lf 6241361947) (lf 1008911878976176192) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 1144031966519083094) (lf 68723570860085) (lf 68723570860085)) (lf 70925010313297) (lf 3227907)) (node (node (lf 53328528793625) (lf 136349911810076) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557171361) (lf 120955675049996) (lf 106115557171361) (lf 106115557171361)) (lf 128108608659657) (lf 3408193))) (node (node (node (lf 10134610055) (lf 13087653934) (lf 10134610055) (lf 10134610055)) (node (lf 10920940888539839889416) (lf 7822257240352062128152) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14295916691) (lf 8781388857392947822624) (lf 14295916691) (lf 14295916691)) (lf 2056419)) (node (node (lf 14429659287) (lf 1116999921246863400) (lf 14429659287) (lf 14429659287)) (node (lf 134152768102564) (lf 9150449846254446313516) (lf 134152768102564) (lf 134152768102564)) (node (lf 121510733455517) (lf 120958896275516) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345131196)) (node (node (lf 121506840682651) (lf 138551888470140) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557187741) (lf 9150593984532266614870) (lf 106115557187741) (lf 106115557187741)) (lf 1153045214564942032) (lf 3162383)) (node (node (lf 106113677893785) (lf 102266124582956) (lf 106113677893785) (lf 106113677893785)) (node (lf 12027664488512300269574) (lf 9445669791436188024844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7449976939) (lf 3211601))) (node (node (node (lf 7379454317793297612932) (lf 15301959780) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7181033507) (lf 9372062965723380514840) (lf 7181033507) (lf 7181033507)) (node (lf 122609976533143) (lf 129753110380576) (lf 122609976533143) (lf 122609976533143)) (lf 16980549861)) (node (node (lf 101165808427158) (lf 1135001673426501676) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120705081) (lf 8264979113515059462196) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 140752253354076) (lf 69825364418591) (lf 69825364418591)) (lf 2105473)) (node (node (lf 18144022454287) (lf 1144037459983581280) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971869) (lf 122054918258696) (lf 139100905971869) (lf 139100905971869)) (lf 107598678076773038304280612) (lf 3490079)) (node (node (lf 29140078370853) (lf 13423296570) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249747592) (lf 122055320911886) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906726061) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p23694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22404281b90e46227c4a681c11189227e663817511161c246e188831b8a221a391c1b9198e06c420e851f17fe2324462870b119906e60d8841d1afa06d4044808510ea06e42a7817083832ffc5da854d1baa05c445741b182ea06d404480871b8e1c64391894d12f6070444f81b11195371e0da8dc71b4605d44438de7176b06d45da85669b8f331c2a48dc7127d371618b8d449afb147c43a4a7b8112021c1d080e703551cd62ea8de0837f0e8c39283ca82eb05d443c873514f606fc4254a7b90ea1cd40ba81b514f521d60da8089010e06b46f241bf810e06d404481bf10a60e840d580e7092221d253dc30f14f603fa691c4f11ba929ee016802b0032008406f8a7a8e6b05d40da887910d237140e282fd1096139606d80fe82eb13940ba886889cb1cd46f18175036a37b46fa84e51afa213a272c3c91a46213c1b884e510c203144384df5836e212a6f6cde3036a37b46f9c3cb05da03fa6f8c8830e02222a691cd23109d37b66f18cc706220c3c39a8bff1106212c380888b0a1a37a624988748e6b1cd44294da5810e0e7c6d24de382ea1cdc4344dd5811202146f68ba3029e30ca422c109063d1cd60ba81b50112021c0d6850f108a21d443483a10e6a06ac44180db0926212a422c1b502ea070c43442fd8112021c17482e50355070e04480871ba905d60da8175198e1c140e18da31115070e6f4885282eb1bfc6f48de3036a0224042808710a6368c0d684f711161a746f783930dd6212c42181c305fa211442787bd02ea0cc41db4def811206d404380db03560b9407f4ded826a04e45df4deb908a210a6f4cde3076206d4044808502f605c40dc491392260eda6f3c45510d9378e6f18de70a9e331c6e1870f110635742e9886c9bcf378c6f2c85317ff02240438de5186a05fc5ff4de58112021c0c1818717d9378e0da8089010e368c0d6854f198e1c1444549499b1e25226f0c3150d29377e25681890225348e0b5886910960c3c6918ddd85da0f2a6edc1e3079137663a988350ee2375e05981129bab0e841e582e90355374e0898d330ea537462ec8d649b9f126c4254dcd88b612126e5c3ab05860bbc0d54dc98f92209c3b14d99810e36623e0c7c10f8621026e3c1b5011200b401580190042021c6e281ad0a320ebc0d58a7b10f207144254dc590a6070443c4dc390a606f442547b3908a1eca44fc97b038a227a6e0c3ab05852ed627381b9909e06e44294b998112021c0428bb5174206245cc4d898b9a36226dfc5c5048d1efe43488830e12222a123c2470b5d0ed63df83b49b7b0e7c6ddc243058536e62e886949b6f0e841e54db5862a19dc2ea86949b67175449a4d938cfe364a6cec30d1b370e8c1e34d639b36358a6a0c25d05c635043c74d9b9b3636726d0c15717511ea61d48da08e8f1d1c3d44db18d4a1bd20dcc1b910d136be09f8c209b03139c0f18d809b5b0dcc1828dab8d060b726c0c089010a36026d4c8451051369e443870f10d11e4e41087929b4b0f2c17382c29b47022404385110359368604486b1065d367e04282af010a00ac00c860704620aa26cec9510e2625fa416c82f1059366e3838709127d366631582c69b0702246c14d978d4a1b7a6cac30505b9364e30186de9b231e944154d8f9b1e25ec387893e9b1f1c34389894c8363036c1d781aa835b06b417681b09b1b04fc5d04d8b83921d5441b87829b1319fc30185931b0f197c36e4c25863a30926c2c6830dc1360e1ce8326926b19f4185869492271efc3d2c83d0f491eae35886f88e931d243d582e29207244c481827d126936061bc81749aff1a1c16f4d7d811202140b84d7b8d6219926bcccc30d7632f24cac28f05222f124c8c991132a1c144a44d77993a2ede14b8bb69aeb1c444c84d73855a0dbc1184d71852e17842fb42c98d4a1bda163c2c705d60b223b6c81d0ed935be22d84708dcb12e409446e383220634178459b8dca196437145958d560cb21e6c24b0ae616b2082c5950cb6166a07ec10505d203f21e4c3cd05ca0f226b6c31304ed35ae04282a5085a012404c4d69861a09dc6b3c2eb078d1e86188869a857b0af417187a1105e1eba1f4c3d507d1359618a869a9ac726544bb870b12913586186831303d911d6311842108c2144c357848305da1be2237c46f0cba11d22d8c6590cc211b213cc2470b6109d613a82e704f1357e18a869894f7036c06c851d083a00d253cca7914e629ec2448a7c9abb0c5c34d4d5b862e1a6253cca6d14f2122c5374a6d891e12545364d59810e02aa6abc6790d2535560738519075e120c33086f89aa7021c05480ab00fa01ec07383ab0626349a695c0851a551e5e41a87969aa31d643f9c81d0fe51e7601e825700d91d0e3a1879c9a9f17942104d4d897619926a5c6d50cc91e6641b87989a5f34bc3cc4d49897e10826a3c05300d9351633b86968f8b20d43e24d438f1220dc3a64d41908a1eaa69fc0f1039134f63cb88350ea534ee02a80a29a7309b403e471b875e1a9438d4d37906a1d7a69ac0f905e134ce41a87709a631dcc697c8370ec134b640a88010eb534ae21380989a5315ec2fa471b8a221c6c37c4d27848e0bc2692c3a90d620caa691c30f03be03fa2d9c24d0b65348612385ac8b8f091c2e383e30b5d347e17a8207068e0b4268ec0df0905086e107821b0069296e17a82fd14b5) (q (ReplayFast.packedGroup 6 0xfaa1f3c3d507cd15de1ec85768153021c0544099810a026204bc085012d36d63948db4903711a4276461b8c36141440d87ff903a1ffa6e9c13b0166374c0494e3f81ea1d5601c804d00d61d543a64e27896e389a71ec479081a0f7c3e988370f8d207e400881e9c771ba430d4755906e1d5471c4e3780b238da71cc297011d38de02d82f097fb02142158bfc9c671d4c7194e358bbe186a6a0c3011a8138ce14b80929c6312cc2a8851c810700ec0414dbd810a10ac0b48dbc9c5f00e471747518f761d42717c08d0ebb1d743dd87e7089138b63ef8e1d011938ae0468755106e1d34041c0f500d502060408017010538a636184d4846b014c705422d846a007411640ab810e018415f80aa9c4f12d43324e25801e045a137c26f05e11ec617187c30f611dce41b87729c470c341e24e219c422ebc5d28139179138867108135029e30ea710cc730286307a70fc74d1c3b20dc3aa4e1b87ae108270cc03b1c15385e66f86bb19d1385625984ec9c271abc37c4e118d8617da707c3a7065538363aa88370e9a382e07b806a97432e840a6813702a22ea25d0ce0b02b205145d04e0b976605046114403880a100c696c6c31a59382650b8a110e0e284a703c3d7090938160f581e9061e0f1a696cd2d0bed208e41186569bcb379408b4803804a08ba3bfc8030efd379600782868ee31dc46f281ca9c0711ac2694e0181b6232a6ffc0f700dd37f62698dfb8fde1f7a408c811106e1f7a6fcc8370eaa37de0a980909beb0f1417681008ed320dc3b44df381e6032a6f8c51b01ce12123b5c8270ed537be05981169bdb090c1624de981ea01be01d806e9b1f021c28e80a908b6363a6f3c7711bcb20d43c0484b8966212a3c3c7bb0f0d02b604380ac9bc703c401d8dd9816603226eac4230ab6115a6e7c031084129ee2ab8a7a9b971bcc28f4dc78d560ca26e1c3d90cc936f602280968f7320dc3dc4dbb861e0f126d4c797101d36963dd875c9b47100c6eb4d9980ae35623c2c81d0f091fbe41b87ee9b1f017c2424d81897612126bec08717fe005c0544d758a8e113a696c8130fe61352691c4b30a3d344625986ed1a2134562598d118a9e147a65ac54b089d322634086de985702146154c6f810e30aa631c7df186315142274c2b80ae02a260ec75d0f761f9c2274bff8856021c5fec169012d2fbe01c808e976b1834304838a975b00e40364ba3826a37644664777903a1dda5cdc54718f529ee376851e878729ec04743bd877a0f0c1784a7b9a5a17da4ccc6291ab1264629c8547191125de3f387f7088e100c2694951929a254429685391a3525464a68d150a4e345a4a6c52f0a8a14ec68849498052006c216809c91d3349c1f448cd807e051c04648cb80fa01ec18980fe919306540cc82f0902b200440a48c588361472311c623084122be07184828f570ea43d548ad862a09da453c30905b9227e4c8889f129a1c044a8489f8e121c3c4cc488b80d61d7e3af88350e9521fe4a48d8f1aea25da43ac2e905ca06ca42ecda71105212e2a884f09087023c3aa88370e9a01aa3edc7db08191ea6047872f888e070e3ae87bb0fcd07061d38326836306c404481c3198e210c443887f0e5e14940f181e503ba07044278853077e0eec42588650f520cbc44586590e021a5c441484b909602240428019004204245d18c31086a112c3ef88370eaa03d401f8b6b011e01e413e887510b91cbe44381c3198e107420a8089010a21e439787030622222c3d483a31b3221941e3885d113e13c442784cd177e04ec619489f86ea09f442c487f910e210c0e18cc70362107420a808717f621fc43c872f0e0614fc188888b17fa0e8c278816b078d21fe0428087173602245f681e30276213a43ac0871b791d3e413874e908710546f38457110e070c66387230e5f220c38688788e470c442e9869a85fb0bf44568343114d0bf61a2835711d1070e0d883c11b06221c43281c10e460754429873311060bf40e1472390f2221c20e841509e2213c266834519690bf61e081c110f2360c4328109109e077c6e741c3910e02240428c2b067e0d0c430885905520abc10c822510aa21fc32085bd186d07066c188650112078c0ee884f10a60d140dbc109185506c60d8873702ea022460e8cc703860f246d281b707960e74429885d10ca042413e884f06ea21620dbc1b1036e0c446f88886836f1ea41d18da3036e214a0d8c175010e2fbc0448c1d0362062463582fd0f520e8c0dbc175011230740428bad005600640438865063a0424631884f06ea0dc442c827d051e217462a8dbb045506c60ba808717de022442981ad0386070417e86ed10ba0aec637417582ea221c0db81b1036a0de439783c8836f06dc0d881b510861c8c397c72f036206d438e82fd10e9210e3978175083a105469188be8e5f05d444381b7036206d439787238386214a0dbc1b1036a2ffc391884f037606dc6ea88791096153c1878df28e472ffc0d881750e4606d417e888706f21c741e44723836205d46c0888685fb107428f8a7b0a3507166d48842837320dc40841b1836206e439181b50112021c20e81ad0a36039c17e887910d2071407f884a8e4705d44438723037202240da8087035a143c17e81b1113e331c39588831bd2212a44fc6ff1a8a1efa391cdef0371070604480871b9506e60d88175036a) (ReplayFast.packedGroup 6 0x2316462851b075e1bda7b8c7930f4d3dbe0af8f6d897213b27b5c54f1cfd3da605886e49d8f3b1c3ef4f678a8e3d6c7054f659b4a25da7b1c0391ec3053c0464f5f80763d762178547046a3d6e79d84469eb312e40964f578e9e020a7aac053010539f673e874a82171e6470e85e1052e1f44048808f0216001414344d1881a1fcc2684f539b5a08b27a8c03f027602cc04687530eae1f143b583df1df212440654f4f833602a277dce75094e3bea7a6c2b301593d2e0f8873c9e9303d40654f478eca1f9a7a2c7ad0fb93cfe1488f3e9e8705fc0504f418a82111a79fc5e10af617d4105878d8f1a205a79ece550bbe1f4a79dc7510fcd351e2f08053085e1f0c3ef87dd0fc206e43e2874f0bea351c1f04e1f8072387a105c1f104153ce63e487e09e6f17d440887c29e6b00e4799c7c31e63070c0474f2f89561f42762c03b1d89354e2248d530fbd351e2dc8d469e5b153c2784f2b861203fa794c7650fb5397e72f87ae9e4f3a4408b432b8d560caa792c03d1ce53c5e2f087db0ef61e7c78b4395872a0af2753c4391d4d069e0d380a89e2f3c5c0894f238bc21eb2790c055087602823e9c7c90fa53c7e3b28ece9e3b17843e84f1b98560eac6cc4f19835230aa141c5e105053b2e0968ecb0251208602e88209e0b01147824f17801e0a0a78ac42b1e093c4e35d854309b13c4617c86909e1f0aec69d4f0d85de0b12776ceed0dc93c2678480ca9e1713c427686810d4e1992784c00900d53c1e0598ede9e0b058c04b4f03834630aa780c17b03913bfe15d8e7a9dfb014c01d8e551d06382a77dc7f30819368e01d804d1c161d343a587731a6e368a700ce0100f53be624483de8ae71f243ba424b849615cc0fb482187ce20841f44ef781ce121a137c5df0be909a6134826e9deb12b4779c43d0f591ff609a84ad0306140c3fd87fd0ee61f24089800907bd3bc63b787f69ddf118c2424e8b8a563a2a739c23500a610dc23c8e729ddb0684775c421025a1acc1944ee9896613aa773c17b015d3b9623d84669dc703b40e44ee1842e00d276fc183095a044a70fc1471c3e382a76ec5e30505395621c8e549bcf379c0e44e0d809a383276dc025046137ce2358df29db334bc0524ed787aa353a76ac06705e13b3e21f8ece9da703f44ce4da382fe368c0504ed18166032a767c18701413b362f28d4981123522765c3a71b8d3b2612b8d4682070c240814ec79c3a2332762c74f1c153b0e02280969d8310b4152804901393afe3b687589d7b1dac3ba4ea58cfa3a9240ec18910393a060238e809d7719f416e4eb388f23aca75cc19b18dd3ade05588c918dd3ad62ae84f09d6710e42cf83dc9d6302cc09d8dde9d5f08ac117859105b93ab623c83de9d570a3c734c5e303e239a26a5c429084213c42f48d4a9d53389c33285e908413a9e2f187d09d3b10fc74e4ea586161a5a751c02f045d3a8618582dc9bd337a45f74e9f89821992405c80b0fd615fa70dc6d50d92389c70d86649c5700e40aa8e2a9c3f387c0464e9d8312028274dc28f17de1d4c721cd371c85208e3ad87530e8634dc4114e998ec2387404846b187521ac437e4e438882390a74bc0a900be0bc26f4c7570e9e37a274ac45b09053a4e02280989d231ddc2064e8f8d12229a72cce590fd93a3625581169d17129c2694d3581f634d2744c47f01d539d62538e749d0f36940464e858d021b82741c7c50e953a0613680789cff1bb428d4e0f816604fc08940e58d6a383a070c0e101ca00d273ecd37014139ee0538d2f050539e60b4842b013539de0f882829ceb149c26947458bc207c43a287da9ce71d2c3e283de9ce31f5c3f84e6f802e02a2735ce6b050539b671b80789cd71e7c3ed4e6985760a0a733c7530121399603182b3015d398e0f980349cc317dc20584d494f712fc53d4e5f903e186272ccd33095639640894e5d82aa024272dcd330956045c72cc0110f59395e2558dee9cab167c1f04e5387c2394630c8e4f903e1f32726c04d00d5392e01c808c9c9311e44134e47895a2072722c04d0141390e0268e2f8576028a6e9c063015d354e70e8a6d807e023a424c08f107b0004051483b8d620ea419448378312377c41ac009014120be2d183e8904f01541ef482580c602a2411c0a300160a0a410c0571aa5207601f8dd2900f10bc71747c3885e11223ddc49b14d90f761e883dc87c30f441f043df87a20f7a3dbc7c30f6d1e563e1879485c720bc17147458f761d123cfc7bb0f3d1e363dd878c8ef71eec3bd476f8f761dba3b2c7bb0ec91f4641b87d08e7b20dc39e4789906e1e22402c821100d200641e88228ff320f441d47eb907a20123f4c80110911f6640e87ea8e7f209c39f47d7904e1fa23e4c8270f911eb641a87ac8e7720d439d47d5906a1fe232bc8250cad10363eb840c8fa71f5420647d18fa610323d7c7d908191eb63e8840c85c71ebc17147418f5a0b8a00ac74100291cf639e80148e8b1d1400a473f8e7e005239dc73b002939060448087035936e60ad8097082204a269dc43b1a751c8e3998722915f118c4574d9d862a36e2392c7251b391b9604486e48257022409541278112049a096c089025904be044812e87db0f541f640af810e02ba52dc2ff14b504a6044812888cf0f5c233409b810a026a04ec0850139025604280949a3f19d468f43eb87aa))) (q (ReplayFast.packedGroup 6 0x1bae382869d0dd542061d2832e9c4b00ac00c8ea51aca08c2142c7971a660a14140840b1c493b662208ed91cd141fe36984f08d471a8c375507d860e1a1c11082de905f0fbc41746998cfa0c2c34c507b861619f416d50798d12365283bc28f0f512b26044808502de07840bb841d082a0c240b582dd15921a24275507587aa0f5c7f84d9b90fa21e401a472186221c846cd4df5861e077c6fa5073804602a2838c67b1ab541be377819d0a3d41b65108ddf9aba359404040a78312377c69880a6a0d70dd41e450698a723e72833c04705a609ac1155065808a407a831c16d208d41860b1809ca0bf34dc3ee87c2a0bb01ec2eb80789333018c4cc83e895b70f0456d505b8072416604790579c3a41563ef8f7ea0a71b64332504f8966413a828c4bb0a353fee0278ffaa09f153428f504d9eae1d8a722c43f1c89411e0249046a097012415080989b73063c05480231b71412620c8632a08f0a8404e504580c20b12821cf3b089d409e0299026a083018c41283e702f611dc281503f8aaa115a813d0270f8540f60cd8d7c85b30c2416c4dff8fc21d3c6ff503b8a8e3b1a80cc0f30391185e03187e52032207c20586169cb7017403e47b980aa39521acc31d0bc6396a0dec0b30ed21dcc3dc80c9022206f41ac49ef88d627ba811c4ab204537ee6fd84d4a073172c0824ec79d8e113a81bcec7089140d633e88a69cfb39f4035427b97aa0a4c67240bd84f602f439e4803802e200a819c025079a0fa2764c03d1d91394621c8e5107c140c602a8e550f9e1d9422080a2a05f0fc4816c05d07d13aae22a8a408adf15bc2d54d3d851e3aac69e8e5ca057010421a84491c5f1f7c70e8e2ea05310d40268449204f3cec0364bad88923cec5d64ec59d8a1f82812c0411c5f0a3c047474b808a34aa204c74b1a6e38ba203c40700221024811831d0ef31de43a18286a0470c740a281169e0b10ac7825021816a0634094501f82ce025280ec26703e608aa80dc5910b12199230dc0a91ab205ec159861aa0331f943ee881f0faa1414280817b08ee02bc1f682b30b3a1872788c5291e21405e1e0864ea02b10cc2188d04a0270c240804dcf8866112a192c08909860c946e748278876209a3d7c54701ee3d6a206c5e1052a0c7420687af0eee1d0c08b800f1f3d404621682a70135380602b8e0118dd3c7e72480551e3e1f3a807c4ab0272044a714c1510a56129c7144fb9889620442fa48278f8a34dc02a8827014211dc7dc500d8852106c2fe84f287c3014c1f0500b8a9a115a804c45b200f039c2414fa9884e3ea2465c07b07ce037c4654e8789aa3a1c3fb500583362092801c31b05660a221cac395050d40062138ec29dab019476a41c3807e02340e187c29edb058c7b64fff81b614727fec04d1c3d11362a2844c9ff701443a44ff98fc6111a397c72f01193fde02680829feb0f542104ff380c60f9a7f8c0df0909373e6e7812c937326fc4db848b13713d6e02684351eb601aa76dc0171db5210e026803910853fbe4df849513753fb61f08f3908913fae2178fe98a8e111a7f3c02f04613f9629a84469fc73b6c03c4fe181e6268a7efc5d704e93f7619a89f49fb710ec4134fd980a61cea7ebc435088d39160c48e448533054c14c80929fab14441d786fa9fa710ac0b6809c95a7120c3dd434d869a0d4c1a08afc950f2b4c56a8a8306662a1a56acad3066e0cf456a4fd1809a39f40364ad98a5a111a569ca8515a60d2456c4adb82d60e2256bcfd115c22b5c1998ada9fa33f4456c833f15a93f4619c834b15a53f3e09e8c2c9f9b037406c80349f9710d4051488b809a222c0514fc982d61b4c2774fc784321a2a7e2c57b17a520de6998d37087e20da7e1c7770fc5324e02a8f849687038c01a4b3b88f215ec59d4b3d8d120b7a59cc29f053a324a535ccb7053232724f3c9e913ce123c4f54a6794ce2ce4534848f14d52ce624984911685299e59c8a6709362cf2113c22702093f0621a80a4814f015421d80a69f7f14b4788c43108992de621a844896bf19b478847478e8e21025acc7b310712d3e02a804d16f12d2e026806c94f334c46ef47bb94f21eec5a58491091a2d625a5cb4f092e2d7a3ddc4990f76124c5a54d5188d635427dec5df08661eb27ddc17b08ee141a7a2cf4508953ee60bd851c9aa305547cd8d5109a53ede25584d49f6b01741f34fb3894e10c43e844f580aa0f82277c4ef082213d27d8c3ab05893ebe21380969f5b14e42234da38266368a7d0ce1d1a6e3e840464e0f8956383a7d5c46b1ce93ea61f884569f4f1dec3fb4fa5831e02a27d1c18f18dd3e8600080a09f3f17841434f9d888e1f7c70e8f9b807e05540464f9980a60f7a7cbc017004612e40b1812d0dca027427883a706d6371a7cac22b045e172449a4d5f8bb2357a7c9c6291f2309342d64f8f897e04aa354c03504920bc2353c6a70d5210827c6c017004a08ca7c5c2c1033202b27c4c3f300ba20ba7c3c42b02d213b25a4c6a3063d2d1e0318d588e331c641d6862b05912d16382839307712b2e31186f695931a0c4534ac7968a2b2c56485b7158d2d165a385bd0b762d125a3cb490b722d1a7c2c43508923d1c0514f838d4a1be27c0c4b308413dfe21984489e7b0f4479e4f7d80a63dee72a8f799e721f0a7bbc14f1c5a3d027bac3af0df93dce3d6880f0bed) (q (ReplayFast.packedGroup 6 0x1db43c54edd85663b7261dc13b18751aa60ca86a89f2f02cc7cb50e18db64502829c6cd20a543562a090e0a01f14ec86a483582fe20d480751698f921e6a8b3c05d07e20f9a05cc0b908e1209e2a688268dc71b8c094516588f22d8629786e916c1458e3ef8fe89c1b38340465161887e39f270ac54d1c29457e25d8522a2bb1b6c214860ea01b1b6c8064811830e3c82226c7a510221132861ce1d2185396e1f88e5aa2b71f143a9400f863a3e7c0078110a2b31b9c70487090e1629028abc4c508411e9635e9106876b1e941da515582f63e3a8a9c5990bb5454634388a687d701741f5514f9daa11fc1f6514d8ab6108c2784e7d809a39f2413c4b3104d0f0e2ef83c2a2973a9411843c38d7a0f0a8a4c4351e61208e15d808f9046023a8a3ce9f025d45161f98e5aa2870b9c0805141897205942784ee9884615347744e2d826a38b2354c05721ba011c75c86a8a1e714c48794d3980ae34e289fc31d0509371e02b90dd1d6d0d861ce83611b8d02fe05f806aa27b0f640fa8034a27705bc27751398cfe1662895c433225530be09d8c2ea26f05ac2775135860a0bc269cc0471a71397e2568e5ea03f012480f513380c60fa4893cb47049a3ec26dcd1271b7144c60058282a25f03d409f80caa25b15442598dcaa257177c30c5129855639e2893c0171f4942868508f10a24b2044222501f8542407a891c3e9104a16940cc819504d234d404051218336344288fc6c3028a135238ec71d059144763f08fbea2371a1c16e48c99d1e0b7434184ee8d53021c1ea8b47104a066446486a9049a446645783eca1bb011c07d90dca22f090c1395115873e0f1a889c39f0589376609b80f1059e37622dfc5bf07d9444639b83c89dbf04dc76f46b38d660cb2887c3ed0b461002886c5a907d9045609b831d0229442e0fa85769dcf012c7734f2d89663cb2884c7431ced441e2ef85f69cc30544730473b8de21ada05fc0bf0e75202e2b4880b0b4143d687a8b46a20b143c2b241cd8f0e0732856c4a72159440e1bd8230a20303fc03c50ff88de1eea786c2ed1e19398e2568e62a1fb0d2c17c40b5816a00d287dc16d055543e617782e701fd43de135826705e143d615990f0a1e711e48754e358dce38d2878c5e1052239da206c4ab028a10324c8c535132143be1d282c4a0e7068c839812e9baf04cc6eb44d38956134a3c6c2b3168d17e62f0820b0f1a17e2269c13909a541862159060a1db12ac7a08fbd0fb943ae0c184ad0a053a462568e911e0d43a609b840ca1cf058c25c812a9f6320947d88b46a18f10ac86350e580ae018c1fe4c238276051c0aa8c229dc308a47704ea380363a8a0d3c05f034d4036214900d0c1d31ce0aa815318e51136219844c9e633cc42244c8f8a5214fc6474edd83e23b72754c4291d513a2e0a78e8a9de7129c2f18ef2a1c7014c72a4115895a060c08a50e18a6a152c68d50df834602a2372c15f031e41cc37250dd84d601e274fc4c31d3d436e20890d98836183a86bc7df1e21435634784a2a1a710041f450d1833602b2728c59f1ca1433e00f803304554336169822c8b2f196432f8596a15f423c1f64e9791923a5a847c0e705e141be1c2811b0715407621486db02d6212a7cbc13b022138ee21e8e3a9e4f157c0f54db188723c9a3e0c7050f810d660a283588ffb10dc3fe4d8f904a363a37dcdb10df53c7e337908e909310d44244ed985763b621dcc70f07712d7e21d8f1e95ab10ac7cb434d869a2b5240ec4ad10390be617c8b5e9c4b355c71244078aae41ba009c013080d392621d8e489d13019474446eb885a42ba351c04720390e4e1c986ea89eb10ec27a439987321a8a7e4c55d1f912d261cc8b4894f7064c53d4e57827e395a831c42b20c5432e1b8907885b70dcc16d472b8e56371259ec3091679367633c8d9c949f178c1434a17949a285c3878a4ea1930b7411650c789723fd2862c4b902be13c2861c7df2183151c7eb50bf84da020285ec17b025d42ee1f88dd4a17338dc03d50b78966154427640158eda005285ac04501290f8621783e0a16712e40b284f2a163064c25f815d025142be1538098a15b14c423c84370a0542ae18b8696a15310d47d650a78a8e4062852cfe51f863c1a465c04500ba0fc446550a38ac62872850cf1d0fbd397e21e8e5e9fcb10c47f2509f8842370e1eb8dc29e0304c4780509d9e1a06ba776c1630972109c0428faf0036007c7764f0782663c1a84dc2a50c1d42664bb87510ede3c2284bc0f11da304cc7684f3f807a3cfa84ac9a7092628ca849c67b0d2542463f781b909a6102c2fa4f3f84ae3cfa5a2c05316893d5e7ab87569ff3134c21887f31ff13d9629c8f9b02aa11ac7b24d53851e354a7b6c257007a40a2092c42b1ed9039609280e4a10f10d47a04f2780aa3cf2756c45b090136460ed807a89c313842374b5fa10e36445af4e6f885a0272731c31d0bc63c9a710ce6f1f5d31d61ea80671cc52d1621b8eac8df71bec3d583a3071118c631884208f831a743e08b44984b02246124c1f983e062463a46c78d421b1a5f1c13b027e2f8a5d0cba11c41423e1a785f30d89423633585bd21170c0c3484d5f8cf6357a1dcc2ff0cd20ce435083b90f831f0436250898baa3592843c66d05a10b6e182868305b52fae044808717e20c745f550858cee1a4a841c3ad0df5) (ReplayFast.packedGroup 6 0x1862011c023010201c4211846f01f21144134841101da0eac1d6905b0a3e121c40e8b0b211218fc16342cb985a32fc0c48bf881db020401182431a69008e13480ed0046011c211808108de03e4228841100fa015c163863f1bbe0b2c1d58dcb090e2c2c50d848914390b2e02d91d0849b440c11740ed8046114469c863d058d008e04080fb08a209a421284110596093401186470c7a279c34b80ed0b66454a076c6630cbe03b24f3c65d0cb203b67f8834d0a35008e12684510596008c040842301da20762358cbc81db108c228846f084a041466189e7084e29ac8b780ed103a474c51890b10561279e65289e719f129ae5dc8fc5166128c672e81550eae1dac06580b3185920765dd91d315c90d3631583ad0ded0936211808108de03e42288269084a109c2438cc3049a04141a6846b16163574394881d1a02329c4f3c57b16612076235852716b62d547e28bb8869b33ac6528cf9167633da126c423084e28c48f18a31084e45bc21284510596008c134842308220acc8e9824d18de0d34098812908d6302c61e881d19ed0d3604987531a6e11ac6758d3b1815093621291d30c7a191c040834d04d2020407c80fb0c7a11441658425075609340ec91d30c8e121c21184270bb635fc5668b0f0562279a126c24d05e10d3607d8ea51b8a1a5c32c82c703b2074c1d5817b084a109c7d182ad161e0cbc1a68e469463191c31e908308a20b2c212808101f209a4243842308de109c58585c91d4a37145628ab503b229ac5eb9189146129ae5878a6a85ef0bdc7b84b0f884a109c16382ad18de074c1c54a6b856229ac5724b0b965e2cb42478b32959b19fc6c385988047006c011807c94d72ce45354ac5965e2b3427d8ac516622c2c59b8bcb16692b365a68acd16a62c3c5a884fd1797080c3818cb096b7149c8be8b550be62d6a165c08101f609a42128423084e10440388243222e191c31e90b905960e7c1d583ad03d6147c0988cc322de32f48ee8bd717a22f2c5ec84390bbe149c25383d10d7611ac26851dda3a6024c3ac87f31f5632fa85cd05b0589020622882690102090c8ed90b90baa18f41658eb918de06542438a66a173114413491db23ba42e417484871d7247828e9d1d31985478e2358bcea3c3478404050b98102445c02390b8a3c3090c8efd1db05854776228808123ba18fc8448a66a3bb476c2288ded0101476e1cf83ab03d947663318d1ca3af1c043838b28a3ab0c3488a426984d240bc31482c684d340bc12683f100ba0f9c75c8c6f20b6065424186631a6a02041348f929c8f391c5e351d3853a32528e8c057058521d643a8d60a39f10b48d550198a6240623fdc1891c1e34c479047519f3605543fd462f80a62d143e78751010515c6317824d0ae14736253852d1aa1466e09d919a9fef1f843a78ff6a33314b42238f391c913ad63688eb4a1df46643f640bf807602fa86fc6330dda1942144cd2f05113f4e1538fd2a13311ac84c5073a1be068c839806121de02b28e5c1a30a3d472635d8d70a38f209422b850f1fe5381e2a684b3034e021c6cc862b0c4a146c7038f80a38b0c3c08041438286392a7d6c4331f59411e0b09046a387015c05751c182fe3c8287ec70f21f93dc61688f7104c12a662e48d56950f11ac66f434d950e0d3454c8a91066a2a4a54cc34706762a6206ec0db01ba02a25d2cbc9027e2e928dfc951146629042458a28a37b1c0450a51bba2b229128dcc5e70aed450e1779142a0b735641d580a89ef3011c117830721ee38dc05a4de5828602323cfc46301c602ea3bdc77b0f3e379271ccf7907c11ade209841107460e7435b4a6d852e416a085c29714d9001e70e8e39000e042a811c0b303e21cfc3ba9022a36f05ec63751b58db644da8d9cf471e1d46c60b39010a35f17942148f809ff709cc03c47bd9ff61ef28d6ca0313f20cfc52151ab82b63b0a8d4cf85000245228d3c2a51d25350e02286ea93eb27d44fe833f1429082e0368d430415469601c8f309f431f7c7d087dca34705ec8534835906a46863ee9086a33f04cc85348359a6e34cc41a50c3a18623328cec4291dad466e01f872e9d8b10bc0298ec51e8141ce25f90729fc311ac7f04aa195420cfc54c4e6f854e39ba8cccd3320453aa62c58ea89f7b095c037400d801a3ef28c0c1512301206e25984770a1e206c24f51979d2a13ca2b8c5710b5946560a58bcea327080c0ff826e8d0b1a146b751918666071a2b7c8150fca3eb21e6c0411eed09e613c856f079a08ba79bc5df1e6d416614e90589cef0a3473b50d79f66435a8c7c7c50ecd46360d180ac91930c24464518b8a823e72870c42921c1447688e8b448f17060c78384ad0f1546265ec86e917a1461e21c8479168a1ba43e587ff0a014616146831d149d3cf602984391e791f4e3e98b44a307055c8c0c6c309b1458e6b58cc2a04b458c8124e2f9c5e3efa7dcc2910bc215ec7dc517f9cd60acc6cc517d82aa39743fdc7fb0eb145ee88e8eb2a2f301e417384e4a23b1f2488e4bb785222eda8bbc8e7040623da8bac6610dbd45ce0218149059e03226f7c0df090d293e0f88a4e8ef312b409e831d03e2178c14687791bdd45c6149828f1941391e6708e471871458e70e9162a2df00fc0218bb89d230f44748516d8522082a8b5c295001d1fee3f98faa8f171dcc3fd85048edb)))) (q (q (ReplayFast.packedGroup 6 0x132e2658737105a31c4619883982762f9a416c82d107204244dd870d138120e6504870d140520b64e4870d139d1cde4df8a0702122732265cc47187a30cc26589bb0e1a26fa1e2c2d906e60dbc18482eb06e20ef42678c75078a03fa20fc415083e183a1e2d00d05d619c40ec83c1202e10943078457083e106c2f483f11596147c1e28def137230cc6674671881e106430744cf85b20dc4184837306de0bac1de83570c82190c31a83cb03b2133c6d08b3d201a404c71b807d07e61c8c16f865d0cb23fc437b91bf0bb713ec86c851e899f0c242678047020116960aa8f9b1d7e034a267c2d906de0c2417586410796076431a864306e20ef41ab8b3d05be403432e86590cfa1bdc08080750bb616947f88521237d0d5e1848357099e2cf21abc2d906de0dc48068cbd05b20dc4184837305d60ef41ab84c8877b079439b83ca86af0b641b982eb06120d5c1e5873718650d5e16c837303ca30ca120c415081e090216cc309077a0d5c16c84cf84ce0402266cd9b1106125443843579b5a0d5a1e2c4f71bde13e21abc3091d760d5c2668f5b140e0c241de82eb078a07947ad8495140513361ab8309077a0bac1e281e51c2e0f1c37f81d9099a133c33883450d421b1c41f8839105a1ecc16e86870f6e210424a8ab1211a2ae2420c309077a0bac1e281d913991ede1cb8844899b0c241de82eb078a079452188ff06af3a3c5178309077a0bac1e281e51d1e28a470b8309077a0bac1e386ff078a07647ad8e8f099a0d5c55b8b1d072e04241a286a1063e1edc42082dd0cce1b1a1abce17099a0c241de82eb078e1bfc1e281d91eb63a3c3348357155e16f455f834519652afe747830922362c6a557c6ff099a19a4845882b0ff22804363c3450d8d0d5e5578abf072e04241a286a106ae1b1a70bd035077a0c2417583c503be07947478c6798ce26ea638c9bb092a26da633cc67136d23264e089c30e0226fa130c303047209821dec8c91d1e0ef41e481e503be26dc7528fee98cf12544df4c4b8e1a1c0c55643bd86120ef407f4c398a5614a46334be183ca4442552caa7154a16f454048c98612385c46449d197c2274463d813718792f8666f8c39027231c24e8c151028a3082464c131226a0e8484f8f5b1d1e0c2416e8dad1192197461989d1024e04ac7c7801b0822025c68e84f919c2054c5f049d1826223244e84c338262402c26549d1996604f461949c798961a3c62748ff892a292a27dc4110a3d13e647f84fb13a213e44e344fd99d233842998cdc89f713ec27e8a3aa19302a416150838612420a45dc3091c2d22ce45988baa18f019c88648b39166125445a4e1783ca03fa6d0c1f3045d30ee33e90c920f52e966d08ba502aa30ea5d2cda1174931d63998934926311042ef87ce91ff291451984ff139122fe2d68e1719c916b635f86bd19f50d0663a85ac85fb0bf447f8931068222fa84fc3a32269426614a8bc69b43054c09e8da0a1070b7432e80baa017133c2668a289f8b122c43b4329873a0ca2030c06101513dc624488769eb70c241ce82dd0cb20ca2264c4cb137613244db44cb938228bc2658a42848309141204f51807611ac8974f0b80923eba784c155100d3bfe699878120313bbe31582c49dd701043d44ecf82f61e1c8cf4eb59ea2466a753c18722c1395602a8ea71ca9363e2a684b3033643448278d8f0e323ba2754c43502fe028469b91a09a9f2de43ef810b9c3a042a120c2410069127635686f4890f11e4297849c84130b3c104420d810e353a02fc8250152017c2434209841a00141044c7f9932334412b8b7c983f15ec67c400f8ee61e640074b298bc63bfa588c3d507f927b64f68c7c8cbf2c441998b288aeb00cc0fb86630cbe15d48ab49ed93da31fa5f8cc1f17e127b62bd8c5687230e3c1c889ec87cb22bc01a83e501d2121a629cce9063a314a41ac4351069380e36485fd0daa427a6bbc5550336069c0568d771c061212739c0391ce53a9e79c8b789a633ac46988e44965f02cc255803b165d208e0a588229d2f061c80c4e4f8d0235ba723c427207d0b0616080ae9c87117c22e812c9c07198425d834d0a3d35de28e8521097a0d321abcb59063d0d562de820321f90d4e18382f086870d0c19d835506a62a6a1a1c34315220d5c580434386860d0454b4afd86aa0d0c57e4995932a35da6f3c335069e0d1c5804d919d9e3d1c7f240f1830603c22d3c2930b4d361e38491d69a7310a475a4cb78112431a4c8c1b51321323e2a08c8e87730e3c1dc4ae587a23a9a2c4c55115c907d62c481f49797108c8054b5b833a44b25aac3f51a712d4e00b8f148c33039c30c40e381c63bba30dc43d0c352d460448eea91d33b544744617887a185a0dec14903792d3601d8f089677106c7854b398d5a108259bcfd5210602b259ac6270a352cce0ad8fae966340bc02285c51cb52cbe2358b2d1de244ba596c5391c052c3e6c58e4a961700ec29c80f51eb52b6621887dd15b12b962598f86958b10d48cc4ab581563e2c74b40f19e0e14d409980f11bcd169e14b8cb68b0f161c75441f583ea169c8dc4a6b88923cec7264a319efe390c3ee4823807614e407a90988f9f0a5c41147658f721f3c3b28f0e93cf07a48e281ea8c33143c74a445198de015c6c843ab8d560cba134c29722f903b63dc80819c9e01c62cf85df0872) (q (ReplayFast.packedGroup 6 0xf54442849b091e21347f888769aff16ec442488b8072222a3c7c40f003e025a20ac40f003e02641ba809684bb10543c7825c9a9b0fdc4374d2f87aa0fe44374d2382ce3eba68cceb10ae639222fcc2910bf1088e10a82230069344e1748ddc95432a8454dc33306962a6a66ac08909724672669c65d22e92cb6255813f165931ce2378466979336747ca4bb39e8e3dfa5d7cd070ea233fa05acbaf029202d2415c4bd20351fe621c8e528e2f1a9433b87170dbd19561b9872d060a44522bfc2010be619bc2de908d106220ac40287f90afe195478f4baf98e602d40ab8bb2922319e42c9490f92221c3c48740b5816a051c0a58bc8816b31cc5d740598112016405a4ccf897e472a644c625168d0cae08d83a7065531d61b481c098e30c341e34c6b83be36ea565c4b309e11d763ae809091733b541f648ab96722b2a284c5091455229645288ab040622e2634c13b176204cc5d34c1f860a0dbc1e3465388aa172c1fb429980820a622c2ccfb183e32922c0c5810ca61612633c28b0e962652571c29519652a0e19f8a8295bf2b7c5714c638822115a626c4350f5130ee39c8f7503d530e62ae907e986b290c619ca410e1e28425b3ce1d18c52d961478f328047115c0118d98810302047594b2b8846156c1fa845695f31b6c369864895ef424c347852f1d552bd65b28b670e1e2caa09dc13b18592b8609d815518792b7e57a8ae10e022b7a57ac7090e0a2bd2571caf915c61c3c57b4be3860a0c341184bbf8bc20a442fa4ba996360a9c3384b59881e007c04c4b4396360a8c3384b1d8d0211b2419c2a520f620ec419894a96371b2c36b8dc2957f1a9c64447b585d60b9413b477f885602721cbc515200d0c7e1cb831f03161dfc3da461d847209721f5c6e91c761874205859d0a0211dc1f544d1894e10f42684ab9865e0e1a55bc529094e3d12556c03d1eb90436021810c850714a42538ff8811f177c21a82970576023c00280010d0e0a0a551d05f1e4109c6186824304e12a7e25d8420953b2ab454f8aa30e0e2a72556cab7155a1c2c5534ab78e121c4c55545a9a0b606ba033c0670b520fa2558cdfd088909b6023826d2289140e21784790a5a140a557c5391f7129ae7e680fe9493178414a8e10948b18dc2b34a3b8092025a519c3110d2928ae1d18e12941319cc1a582d086170c2c61d4a058cf642aa33ec67d1d41070608d81c0940319f418582de81d303a45a147e39f9a01ca195c36d06550916122821a8c2705b480843dd88f2102c202852d0fc61ffc28086131f7e3ce41ee47e38fc63efa4fdc52f230d27ae271846c8fb7178c21c87da93c70aec020828f011d276e25385291d0d1e2e0598f508e8b0134715410f8dd21e2a086c0b3052207c43a2810f0e7e1d843cd80a1021a3e7a4ecc28b1cd1275e03190d2939f15440cd8d229397018c7f985c307d927263748479147520ce380895284c319a413087010f2a20cc84549c7884e412a4e2c60b0e02253a105c2570af6082a45dc57b13ad1d263878ce88d0f34bc7e5451393b627642db89d6899b03d426544c9807e3cca22fc9fb0666282220ac39b01aa1d22087c79903e23c7439e810f1f3d0d5e29f854318f10b662898e1280eb29045218701148901ce80988bb00ea0b641b8837306123cac1dd8d7f20fa08a41ab841500e6271a20ac4ef0d0e11c41eb84b508be13c420a8ee086af11bc16c8075099222ec79583c1061235fc10b8229099a41f41dd81d906e20d6c1b98357138e271463349c79c6e01f24e2c073139227144398a2d1452280408485cb006a123c4e389cb144d27264e78a411b36280c4e4848b0b96042451989cb138d273e2448495110a28dc01a879f1397118c7c78d1c899b00a4010846f099923fe6358c3918d121c614b8bba908b04ec61a484187ea041241fc39f079520e60bd91c2905b0e8c37c46978d2e46545d841039846040c5d4813317651ede3578d4c878b2e9c09f8bce80eb404c16c836f00ea2cf418483c504cf011c13343bd809202520f9c14b1b5d01d6184807501fd040e0a58d8c80eb0b641b8837303ca0d5c16c8103077a07cc03a8bbf203e1b1a03ac2d900ea0dbc4f1410383e6040c16c8f2b03ca0dc41b9835719a51b1e1488c988d2f05540a38c7a8b4b00fc2d243bd91760ef2267c3a1073e470a1dec4c905b20dbc1de82d906e20dcc1ab84c900ea07cc08182d906e20dcc50e89b51446133c0ec86970be620b4524469783e6040c0a38c8a899f0dc41ad83310d2e17cc267812b1f1e104468c814708ae322c68983c10a663352267c08b099d1a5e5248a0513961c3433486a10f6e2d6436344cf97c63132264c67d05b20c24264407585b20c2403a867d0993132434b44cb886a29aa03ac075099607cc16c836f077a079422a856680eb404c45d84cf03e6040c16c836f06e201d404a8cd3052e2efa416c4951455133e16c837106e60d5a265c2d9061213261e080fe877b27a44f5849513c907ce45d901305b20dc41b984ef167a0dbc02381f304cf099c6d041f385b20ef4795410386120b640f98103078b03fc1dec3bb1a69040e0f982d902060eec89a4357986613220f9d01306ae0b641b783bd167a07cc023822e877b0b641b9836f099e31d41b8901106120bac1de835b201a0f1431b85e50796183c0ec84110256132a39bc13f1071) (ReplayFast.packedGroup 6 0x331c66082df05b619c414586350c86331465d80af03f209944a789450406081448b830b196641ec35f8983197a0d145dd88331152234c494434587aa3ccc65c430b8516105c0188ba90b9a0d8c1bd8bbb18ca0c2c4584265815e0bac66082df05b6190c65d8635198a19c4145810904a2331c20b803104ca2ea42e6836f06ea0d745dd8c65114a0c2e09682e1826a30b2132c2eb198218d420b8031196609941cf83a1073a194c185426585be0b6c33882eb198202bc0848635183e0f1c17382c50ca623e44858203120d02be1758cc108320b7c20782db0c8632ec31a8671051604241288033003e009c64a82a3213608c45dd826517c6307c88a83a1015e2fe447c91a884cb0b7c20782db0832325484d8bbb0ce20a8c65982eb1982190c65d83d5197200b408485ef129e25142c088090f2a195441d8929068a201c12fc26505c2097a32accc705be0b6c338802d0212094400f80330f2208c216dc2df005a042416d860b0ca91e4675289c48cab25141288033003e08bc46e88ec85b70b7c08482510066007c305822f192a0b6c2c5d17703fe0804490430b825e217a16fc60305d633042c68c950b16042466383150616181c47781ff12320c1416f430b85d6172c660402d85d6331c1d8802d19820c5418543358b9e257a185c3d519720bac660802d0832103c338828b0c8632ec185909b17763cd40848251003e00cc185823103f2331c19a802d0ce20a2c1758cc10c6a33143218cbb0b9a32cc17d85ef04ca1e4475287eb111e16044c3430b998e0cd4016867105160bac6608635198a190c65d85cd19660424128841700623d6c185865520f6223c4c9897d131e3f5441d8933025e234e18e8c2c911f331c387833911a220ec4974655998e24943828339124e20ec48a430b8e220c2c83d89248b9b0f5465c843917522d0c5dd8c951dd614fc2998cbd203a32fa19ac3d519720bac660802d198e17346328cb3066a19c45d48b43051618d43218bbb192a331465d80410872152c3d44335998e0bac660802d07620c562e585c91bf90c2e3888713132509c646c89930e2625f2016c2eb1982331c18a802d0d062c6c6e186a50d5609c46598335125e1c2449b427184e2182c47e42718e12263c482402d9636106420783d9005a09c470d846f150e21ca138c10904a209c420c840f07b200b464a8e1b197a11bc18543158212094420c840f07b20f5c01686771d4a09c458d8e1b08da32cc65e8c95061711ac167891a84e300cc00f858d0461042613881090cee106420783d907ae00b46a28ea51b8a0c544478e1b11a611b432a410984e20c2c38c8cc712b604244b088df0bae25724b0c70911c6175c4b041098212256c46a89eb8bae24e2433c68113d509c6084895b198e09c443348d1932e1c144c948678212256c6638e870ba6235a185c10912b6331c013886711aa234418588e11eba1c4446d86351faa359a185ccc712b6042443388d51b7e182c3018b1b119e0c2c659834711a536fe46888d5004e3a1c46f87130e12236c471871b0c6a359e05788f8938b252c4e28952931f1c3c384860b13350b261d782c89307331c4a7894b0e021c344a98fd5128524262eb8dfc91f3331415d8bf89153105c01881630251219e161895a90bf2fe46628c2d05760c744844615996617361d98c648587175c43742718bae17546fe410992b6331c42b830d0c2a04241e383a30bae1754758410992b6215c30a85cd05463254018895b10ae18542e6835d082e0dd409682a305160f5465c8c2d03e209c431a8cc50212194c5fc41098872178c02a82bb1cf6242408488a884e30c341cf8243107e0b0c1388eb71bd917362e686708c2b215c186895b0c2a2c6c1e34615873e0e8c1ce83d907aa18d43058dbf10be23e448288e50c2a331242fc85f04fa219a4adc2eb19812366387871112f1195606288d88ca7009c6ac42eb87b20f542da8ea11ea2194c305860313060bac32a85bd12b6091c46b498387b200cc00f83d51316261447e824711be08bc46ec2011929195632986030c163a842da8419081e0f64019801f005a0f5417585bd0caa1a9470d8b1b1b0a08cc46e89478c4e16aa46ec40f003e3afc47c46558c06182c66389830e121c1c4a3898f11ba25d432a84552092193a32ac30d0066007c32a8233222d263e1ec83d50b5e2c6c4c6c2e71acd260e1ec83d5131e091c471494787b20f544a3824711a90bae3018cc707b20f544c185ab0b5e189c58d82e705d626241e387091289194e1ea85b507b23a847a88fcd0ca616ac31c8627198e0fdc7584653998e0f544c5898d0b7a1c344c1895b0ca625d27e6cf511d4216d4663888107b20f542d583d907aa091c31388df11c21c044714f518b6a0f641ea8f510b5e0b9c34d4f5d91c21c144714f5b869632544c3820311c13d4675088809e731a946e14a0985ea2822795d1d50e4a412278fc5bb12b93afe04c8ddc9d772224442870f10d53a862da8ea10c7235361ea8d4c9d6325744af870112c13a861ea8cc50b3e32e2743ce1711c135fe6bf88569ca725642db895c9bbb45c46ee8bc69c2338444c64c4d851e313271bc8fd11f216ec4674e1791aa1c3c46f4e1193161c3c4a34dfd92722574387895e9bbb0a345dc435786ae33cc2a58c7a9b77247c38589269b5f1dcc3cc916a9b430c3441f4d8d87ae))) (q (q (ReplayFast.packedGroup 6 0x3302158c24d040e00cc00f823304020314428802d198e105c15884e709d20e041aec6151f0e0aba158c3d907aa081c00f824d006608c4123825f131626142b489230cea07e4100802d198e09c44c98a090ca21e9c22a88051ca6160a126c201049a097e103802d0066007c844914b07b219e42e48592840f081c5008207040209360628851005a331c442870f1112331c273837f0d06365c13d420784020314428802d198e093412f820719860d744c985f311fa0ac40b682ac86bb081c663834584021c3c4444207998e080412f8851018a139c274824d005a0f641eb9053068a1c4c491835d040e23f4158c2b102d218521aec27b081e32841d9833318ae24bc7b78d24868b25944bc84990916226483a896e84f709ec4c0870912f109ee389870b132d097e10080c510a200b4663825f09ce19dc13d83450e2e1cd446d870b11c50d1606282df87b20f5c829427b84be214406284e7049a08040168cc70cee0f641eb90531b861c5c3558dbb04063284199892d0e1624da12fc24d04be24944af827b1ba2238213dc0c5040609ec2e98ca884f7105c20785b521260b7c275425f849a08040628851005a331c20b840f0e2209ec66185f30d7a0cd4275891f04be16d4849433585be21ba12fc66f079e0f541018ca3194228240b2816d0f4e30a48b78bb9100a1e4c05980930b06097c3a9856b1fb109ee1008cc70e22422446d82df11ad093610080c510a200b4663824d07b2139c13d9139061725cc389898484f70f641eb830b12e61c2c13d8988849b0804663824d130e1c3c388898512e6256416fc3d50ba611541fb424d998e00b408280af06290806057886a818b2144057802d0066007c0628201129e166c1bf8381049a0b7c115424d815e08044a7802d0b360e041ae88ec840302bc0168cc7049a080408289450b0a1aec6614201998e00b41268335117e02bc1b1830b128a0dbc46a820304020d121b7c5d912710d8e663802d049a0cd445f80af13d602bc663802d0d72330c70b8363062a25121b1c5f304060d16476837b122d0936663802d117e1ae40578033003e0d141b189eb062a09321b1ccc7005a02bc4a5870d128624e422a8650868b331c01688bf07b20d144888cc7005a22fc019801f211209321a2c033003e17242ea824c818b0b44062433599561aec65242d1998e00b46bc40c590a200b4019801f1112166c1bf8381018a0b4416fcd8904650b46016859b07020b444ca885a85a300b42cd838116b103164448851005a166c1c0803306fe0cc40628cc7003e08ac56682d10066007c115835c85a323f447388cf11ee0bfc384866d0b1616f448282d10e321e9c47287930c3907fe1488c94818b21440ff82df066a03141bd907a818b0cd41a28925005a0c2c4c388e1040632940628a0508d625aa062c3d7018a19ec23640c5914203144b5430b87b20c2a19ac02d07b20d8c33c83350b250d8e019801f1d4a08c41a2cdd112bd0b7e019801f05be0d141198db3045d0d16019801f17910c2e33c859885bf07fc480802d06b907fe428802d07ae166c33b86dd0d560dfc1c082df061607fc1a2892112e61cac44d8473018a259a1a2c37f070200cc00f8677061608cc2078363068a239a1b1c37f070200cc00f8677061608cc19882f50cea330c1ae88eb1b6a233c2c58ca505a217843d185f70f66204c5a487f31f6d0d76207801f068b02644ca430b87b2164c2cc85d1219d07fe33b802d0dba1a94428859b06fe249c1c0890500661a34663801f0e2a211c6618db50fde3e544718bb703fe05846148fb719490b7e33b802d0dba00cc2cd83810d4a331c207801f0e1624146618db51f2a02645db427ba0a61c5a0f2c67b08e1078e6328133185902be05781e5015e00b41e484170062078c835830a83cb10541e440af84f600b4207801f015e0c442e985c103ca105404b8721222a376c82484570c9907960f2802d015e0abc019827b0b92007c2ea8d7283cb09ec05785d3005a2d6413288ee815f00b40578b5903c7099442d40af805a0794057859b003e2ff415740af83ca09ec016840f003e0b7c05781e3012e0aba057ccc7081e00cc00f80af07460f1c22b85cb17c60aaa16fc1e5051609ec0168cc70066007c1eb864d05be02bc1d18725078e307c174830f055e2ff415582310b1e370c23986f115a50b7e661840f003e009c1ea8be103c6025c82e88890d7a336c5e38cdd1e6a2e120f2ccc706de0dd416f81e510a2218c060884c85bf00c41ba841706ba04b41bb840f09e20f1420a820484f700b46638417006209ec20a87a119860d14328837906c60d741bb812d229a0b7a1e2c8c1117a1c3445b4363805a09ec661841506c50de61ba837903c621c447e89010e1a23d21a2c02d198609ec20a834506ea0d8a1a2c02d198609ec20a834506c721c442d4345882a105c018830b86ba04b4634885085d714443d542df840a214216dc3d907aa251a13dccc1005a192416f862b222a0c4417582db07b20f544c685af055e09ec71b42eb8792331c207801f012e2ff46ed859b015d0b7e1ec83d5131a16bc016864905b610643198721198235fc44042db87b20f541238f2b0c9109ee13d8297213109964388cc2840b2b841e241098d0211c2057c0af02122604380897c82131c1c386899a815f264c4cb870312f100b6016810905d6) (ReplayFast.packedGroup 6 0x3cd21a2c28d068901b601e8053085e0f443ef87dd0fc234dc3e2874f1a763c841f08f9900da08fc1cd80d704aa0b8c3d8877d101a16842b687d11f6612ac0c543018076351a12ece39047e409c265830104b90ad601d82b486c712cc7b5434983e20a442f0839521e1094e36185f70806449206ac04d086a00f481484cb08923e1412982550fbe1f740dc87991a6e028406a839b0e8207c414885e11f3e17dc2fa86a10cde15e440083d30e7a116478e434585761a1c734434182f6068c7078c20856b013421a87dd0fc234dc3a780a301422d2c72682b7056a03546a0433d88c2118c76b8340866b12ac5d143039f4e375a069c7050e12292a066c0d30006033217fc33f067a270217bc01f1c262ce437c42c3885e3fb2131c03f0276024a127c3d1094e38f211dc1351d32470202dc05b049d08de66b82571935080e5778aed0b722aea018c34b0061071664a829b1965030647c8d3a806719a4019407d91f244aa019c2ff0d2207141c940318ce628243a386c4805b05847374027876a347a00fc02d066a009c00f886e804f00cc016401f87aa00b422a83f7003e009c1fc905d20ea01f2016c02d198e00c4394834480fb22147e28872805b00b4060886b00fa21f2060c0310cee21f4016886b00621c2c79c888c80fb1c4c442402d80621cb4016403380620f5c4334031911200b4161801f004e0d9c03c807d00d241d401980310e621ccc1b185d30d32356c33382371ee2236c4b9891f128608ec2dc8203018108de161801f004e0d9c03c807d0062174c838887281830d2c17b403180622212019c2c3003e009c1b3807d005a22041ec83d50b8616ac31f83f6806303041618367006600c400f80271b3601e483a848f10ed0306161801f004e0d9c016807d07aa11541fb85b50c76170c1618857111219a401686ff06ce01a4181908b10621e4c1318237069203021b3c02d1a5e191c588886e86c719e400f802700fa01e42e78d5a8693009c1a4435d85762fea161c3d507ae00b41ae82c308aa15642a98481005a1cc44428957091611bc4aa434d85d20bbc13b42c3805a0d74207845705860d8c1a6836e86c70d9c6af8379112e0d8c44a437986f20d8c248896486f325bc24b896286cf0de41b3896f093625c21bcc899113a123c44b436f882e0f5c1ea8481064b1214073851e8587103c1ae845705860c921b3c493092225e21b1c48d091222621aec2c31a990d3638f83458066007c013803106890d2685c82c6868b36346cd432580ee2c4218ac41b1189008e0118e0086170eb477742df86922a6a16dc16b18710b461eb8a9e85630f443ed427b885a426a011c451004509c61a78afc84bf04fc597425b886e43ca062c03f0189093606c9082848f108c70a42398e4e142210ec461072d081e1d1871c840b10f4731420185d2453a0f2c413167505960a58df2818f010482c40c5853e0f0a061c03d1bb1030611c823b121902be1ce830506b60f1a04ec50f035d00b60628131013a0304057802d0186031c2378164818f331c0168201018a02bc38280c6805b00b404e8677018a04c420b840f07b2007c1eb8031012e370c82986ab025a06de09d8bc7027a2e9a016c09d0cee0314098802d0832103c00f859b0dba0c9410340c18182027433b8f38818302740628131082e103c0608a0509e60b4406280af018f02740608a05124a031c4b540c1815e031406080c50262027416880c3882e103c1eb81e509e5030645080c1124902be752809d998e02740578eba813b0314098802d198e105c01880c3036e1a0c123812d1e720274384827b043a081412684e3114612644b6421d82621e3a04ec6831e72031409880af005a331c207801f12a61c1c4a1821d013a0df42cd88a709c6224c24c893a843b02bc66386831e72254c3838943006203140988417005a091c09683d707aa0814634824d09c61544449893b0902123449e41b7815e06dc48b821d08de24ec24c848b112641d449e421d998e02bc062825b12a61c1c4a184e30439096e3528dc30d020876063893a836f331c1eb870902120314098802d081e007c0db859b02ca087404b8696843b031409884170062087409690b10f550876098840f003e081e04b8204836f03140988417081e13b416f8131082e00c40b2871b0252349410381b7122a031c49541b7866e06da103c8c3018e231a0b2c96d018e249a061c0c5015e331c4a5821d040e138c4b48165198e0314057894b043a138c4b4824d01862272126c68307b20f5c82988a6848f1a0c35583670dbd081e1eb8b1d005a166c06281310832103c00f8247064a081c1be809d0409091e4b4802d018a1b743418164843b09ec3528dc30d021a0c103c96902cb031c49140c5815e00b4663841707b200cc00f83d710a20314100820704be09340b2821d09ce13a413d86a520a6364c1ae8232843b00cc00f8909062a08c20b2c24d04be081c0fc8201018a2144057802d198e0f6412385930cb219fc13882b11246264c46882f514120b6c1a687a71c22243c3c9825b1d0e087447e827d125e20ec1d48165065d096e11f83d50c3a096c78f806908aa0fea158c02d198e091c1ec85930cfe0d12123c24d04be081c10080c510a202bc66383d90066007c1ea8231048e0ac4387830b1c220d8c4c3430b8e260f641ea824709ce0c2c4ba83638b6e)) (q (ReplayFast.packedGroup 6 0x2145bb8efd068a125c662425b87f206d41ed808b22c6096a1fccc6507f232cc8d88cc287f3319409e85b902d236f422183db07f226d22e8c16d1d8509767be825c8b730f5465e43e1885e0f441f08cc287ab10bc1ea8c2c8b5f059c73745ab80863d2a1eac3d50891025e022842d0dd605cc04b43f780aa0fda2c5c497197d01b604583db03e601b45bb8053236236e41e88c95185a32cc01d902280db2fe40da8b77063e10bc03684488b0f32547648b7680db01b464a44a388221bcc0ce852286f312f420b42f9828a0de20f9cc650b56096c0f982f917a6110c2a0846f0c76159c8f18a2885f332f463282f9094642a43ee8d371e4205ec21783d10fbe3c7425287c50fca1fa43f785e10b5e15047ed8477197e148c0a586e70dda331c35d8f1309161c52251ccbd18ca10bc7a087df05f20f4425185e11e5e3ecc2e88c2c8947160c63242f98b7218d466141f384b607cc25182f918c9160e7af8b7685f30be45fc831f19f9128e12d81f322c631942518b9d0b0e2f5a251cc6517ca160c5cf41f398ca16ac12d81f30b162f5c5e884a70a82128c22745ab84b62f3c2c5cc65197a458c17cc1f908d60be2251cae50fbd0d661598e3483e7096c5dd8c6506b2128c2c5842f1e821f9c3c387df0fde0f442d590ed03e63c0c5bb41f396da07cc8d18c2a8b572e447818b2d1889162e2518c65171235d47818c2b0fce3b3c61e44a398ca3b1465e42f98a8e10bc22387df0fde46043f087d7029603cc78985ab05f2128a1acc5b918ca151c21785cd06b210b42c58447171e1f9c7818c2b00ae1e1c621817b1d0204e47714359885e35ac5c78d0d19f63c0c7a0904b18861f741ac8ce48b9b3d7c63245b99ad634222c5c42d19f51606043849684b72eec087c581021e1734632825b0bde162c2c7c42b0b1d096e2dc8c65085e329c2a384470fba1f143ea8b4504b62dd47828c288b9b16e463285d5198217fc79286350b9917fe31a8d028bab32a431a8caa8b7331942dc8aad0856021424b858f16ed16e604284970ba90d1661680f1197d043e2c0810f068a17fc6328aad16ee151c6e787df0ed203cc21585b91d8602cc0b69173196517fe63285ef0bab3d7c215858f16e9152e2a590c0868b31946568aad172210ac21785471e0a3b0c2238c4502da1f7c07980b3068a339a2dccf051859163e74990fb1d85043e0878cc2868b1da48b9410f8b02043c662858f00aa32545bb80451fa60d122c7cc6500d203f42c7803d0f5d163e03480550886163c1fc854716be03dc534854f194d152e7a391c0821f043c2a585b90b9b173421582ab02da3b0c5c145cd88563a4c5c7454b9956043e087854b0b7217545fc8f05049217322eac6411719152e63284430bfe0a9c1e485d517f209242b2854a8767331c1d98cb28a97331c659854b07662842124c045010a3c6402b8d99058a37b4173824909aa01e22ffc5ff16ee10ac74945ff80d2175607e8c6508860fe407989a0821f32a4320810e8b9b30ac6cc8f1b2139043e63285cd0baa17fc2f98b751e0a043a2f9c42b010a11b22eac42b1d262dd22e6c05318ca163e2c78cae8b83133c711458f9c323cec65a410f8b1e10bc6568c29195e043c653458f8a9614d465845818b022eec6618c65197a163c2e68c950baa17cc2e08cb28beb1b0c2a08f410fbe1fbc0dc8e608be705840ff81f10bc216bc65f90a90bb31f7c3ee87991a6e3e7c790831b22a9175663285cd00aa3aa461645cd992a17345fc84a7085e0f440ff81f10bc245fa2e6c5cd0ba32fe42e7cf03197d17365fc842f07a2015c6168139095602a40bd8d99056607fc78b45c1829617022e4c1612169170616785aa8b732ab463245af885e0f442538f29102116ae2a0846b01e625dc3b780cc8b1f31942c785a19d8a2dda2ccc5ed082d164e7628b8e8b1f32946328aad1711097602a8f7f0fba3e1469b825d1e41161e21791b31e81160e8d98fea8b0332f45dd8c650b0601142a0842f1e821f7c3f78c950b0e32cc737881d02c216022c3c7df0ed2054440e85868b0731942c1858b955a2dda2c3c2cf01e603322c1c58318c9161641a8c2c8497092c01a45839d8a2dd21a2c345196503060608c128b03134c616456d8dd605ca2b4c53920ed145e0208b64844714b43d4401f803e088a02cc01f00b1142600f88aa89d3007c55f4245803e0912070c01f01c1139e00f87e281d3007c07444d5803e29aa106c01f04190f9600f83e48953007c766449b803e3de224bc01f235d124600f85868903007c7704475803e18c2239c01f0d4d11b600f8f8088c7007c5a84459803e352a228c01f1a91108600f86228833007c23a4417803e108210dc01f043500d600f8034882b17848788da91a510f6628b82f68217042c1ec440f991e32321fdc28d1cd10fde53c8e9c87c33c741ecc7df0f850c7e5d98f0e81af178421783d1088e1f7c3ee87991e3a3ecc69b87c5050e12a47908fdb01ae0c7a1ebc46b15610f563ef87ef16590f4e35f853f1bf63f5a1e7c56f14910f1600f8f051e36015c0228c2b015602146b591af035e0ba406e86351ff50f0e00f8c2b085a083408e8ec2876b1ad419643a9894e14a426a439b856620e21cbc46520350e563f883938ed603321bcc5e309560c743bd82b086df014c2598d110a9e39fc0bd8477014237247cc4367851e) (ReplayFast.packedGroup 6 0x3cc24f43d587aa33dc29a8bcf194a010462643d587aa053c21a90a91eee3e840208187194d0f565e890a91b221f7c00080090ed205921e7c36f1489043e1b78c5718f60dbc5d88435021d0f160a4901887870ecc4d9439b808a00b21bcc137106e2b621b7c36f008a16bc6de91cf19760ade6598cbd056e30b21b7ccbb17f22eec1b3d02b19290d1624c8a28863f1afc4ed43018a723072171c23d1971088e1478222859b05dc5d2884e8587254443c42b781660ada139c05720b60ba406e82731cd90af633787c0856f43bc59642b585464332143c4731b090a1621484b9041903468c780d0850712e404485e50852105a13fc16f109d09766de83c484b71e1480c4259833a372a0f9c3c3012e01142d7842d03e6083211ec005197507ee75e8e0e83e7021c02b8d991856011476182bf023a05cc75c81950aea073601a81c388ca02ea0c7c18f170d06f623791e3136d063e6668257192d042e5ee863717bd001621780050e9e1f8422440059eaa00145bb406b8f6e1482002c06b02160012050c2651e61001666181bd08520284308806b000a063c0988153028e04ec63284b9204234e46598cc705461b6c80e8cbf232e1bec4e441bd831e01ac0aa8cbc831f0284035803f20ae0232099d0b91ab1028666180a1000a01ac662813317f201ac02a818f18ca06f46598153038506f680e8ac5197d063e0ba8d910b1504ce2f28429010e371c106849718ca12dc25a84b9197e406c61685351fca18dc063813503061f9c1d981cc820f0a4c3ae40c78546457205cc4ab223d003e00d8fe6800f17a41bc400580d6001c00280390999001e0028f09000a031c7be8517193e001c0838bf50b023262003c0050a2e447464d40059eca145c063842f0172015472a8ac5000a17bc64c8c9f085204cc75a8c26800b02e45628517001e10bc4ca8c9d19361f0c798875d0fbe001409880070bb2309a05cc517085e041c5b98c9917ea063c64d8eb90171063e2148517018e45ec7df8c9f0fba08343ea84a5236e140a083c00f132a1322077c0b307ed031e0078bbb192a031c1b38b76818f041c662800f177610bc06390691979031e0078bbb192a010421780ef197e031c632854720ed031e0078bbb192a031c66180411d7240745fc8ddd229103be0078bbb192a010414780ee8317063c0de410780d632546608635020e330a087c0410ad1041e020829d1e6503be2178222817340dc63240a1997a3d94035cbbb001f01ac05c8b770b9a0284087800e817b058c25c842b21c213c430089491d9502e6782800e814301ac007816309722a8c0bd812900363c52036c0b91d9501ae65e806b22c601b2035c06b00da022c1ed80a118ca07cc1ea85ef017a2fe41f084a70b9d02fe15085c8817b1f0c3ee87c51a6e16d42f7842f0886027c4088c9309ea0acc2ce88f9197e0f3c86f8cb30826411a050c06d203e10bc1e78cb280d701b403580a118ca35ac2c940a1814201ac03683d51b72056c7608c10814301b41ea815b1d8201ac5858b8e80d701ac2d08c6480d706d41ea80bf020e36e45fc87c30fc21d3c3ef83d100aa3e145bb803b060201ac05e80a0817f01b41ea8db917f207e485482b516ed028601d8055085e0f442248c930586409c26587dd0fc20adc11f825901de34dc3a782e301421df40c58283156e09fc05f4181894e14a46fd8f10818320ec095406d997a01b4007842f018232540c0810f18ca3d043ef8bf903f6330c2e783c3094e2b9466241fb885e15047dc4181801e10bc5fc8db918ca3d043f0874f0b0d043e6dc8bf88183003c04583db03e636e45fc806d81160f6c0368c6503e6043c0608cbc82fb00ec75340c1885e3d043ee8d3700aa3dec04f80c100aa36440078cc3085a12a465f4133993a12a464d410f81160f6c03681f318ca1f0c3ef81b9021e07f4652410f8a8210bc086cfb91929035e2bd846b212101b606b806d1616035464c40d781ae0c7c66240d780da32f464a85ef001e056c0da810716ee07fc0f890b505560cc406b853f0a52331c53d8cbe80db01b40868f6d19290436661800f239e2dda036ccc3021a32f4034806c821b04342168cc2821b003c8d58b7d00da2e0a007cc2d021a3d7c08681b504b616e4215808b07b6003c0b69063021e1f0c3ef81b91d86418c12e400f9966043412d90a5026607ec0da842f07a20af42f0858321d20a5418e84b1095e05f40c08f7f0fbe1f74007839b050906f615991c28303092466c417d863a0a540998c051efe1f7c3ee81b90f32003c142910704de0a1c0c0817d047a1b042b580050cae06f416687b0857b32cc086825b03f610bc3088fe9063a0a542f081330fbe1f743cc800f050a0a1c0c0817d047a001415e82cd037909765b981fd8bc20a4469441fb8a96043608685b918ca07ec65f903d17f107ee2dc8c651b7a18bc5bb410d80aa02cc12d842f07a20dbc01d810d198a1124813825d0fbe1cf40fd81fd1e6d04361b780b30b72319412d85ef085e04348318cb3068a04f41fb8cbe821b015412d842f07a2043464a436f8b7231946de8b76868b05a421580850b120dbc274884a84b7330c6b583f9068a01142dc8fd3196604dc12d81b5085602140598c9500860b3c2ea8bf91d260f141458cc5063a06f482a45d5a3820fdc3b18cbf0f92125c3dc8cc4868b0fe412d8cc30b72))))) (q (q (q (ReplayFast.packedGroup 6 0xb32175c0410c6e16ec0f781e70b9219f42e390db1d4617645d2812d05d617522ecc9b3135626f44e089bf135a1c3c2bf45c7808218dc2dd860d0b8e2e94044819303223b5c70985d581a617361d88ce88b93010431b85bb03de079c11685c7174a064c2af45c78c1a18dc4278ed70a16157a2ddc3c9016a05e44d989ab137a213c1d98cb3050e27041a589af0cfa26fc38785bd19210a1e3058609050e08b22dcc129025602bc00744cb88a2157a18fccb3198e2e046688ccd1786335c01d831e86f3132c1bc43d58802019c1ea45b599ba33840c08cde82b332f40ac8bba8b530064015822e8b43113c66e459388de05dc31b80410b16047c86d8ea3025e20ec2ed89510a2e331a08fc0890bca183400f811f1fe9162e04481f50bca08b4345860d1d3e3fd22c3c79f006916165508a91152e0ce454945839ad21efc66345138a2616f42dd8a468b03281c52583391425034e50b80d3237a284a2bac1e7081e02bc29f866489ff29344e684ff146d0f864d589bd136226fc4e089c30b7a0f822b5c9b1137e27041dc89b28ad32bcc578870f15b9152e5608ac3159e0ee4568452380ba148a130ca8115522a9c5558aa504c22a3a291c6271aaa0fb21d7c3af05ed103e23d84bb07da189c29141c1a3b618dc02081f50bca070439281d50c66176c2e384f912a246b467041c183da07041d7840e80632474018897a8a7f12f439d4529889e1f7c70e8091178d14164a8807485b3189c16c83ec8497189c125440f88be1412160c9c1189626ea0a2cce9028a103a0d0c1a10581145e57a8d8716c61c14593450d8d163a7a282c4f519d1140e5a380ab0c5242ba27ad159142d127e24f8cdc899b133427a833f164629942468b2489eb2964581848d160913365898a5d091a2c52265c4cb06763f72265c9f3068e27f2264c4c90cbe2c7a264c4c906960cfc58b44c995fe0ce458344b199c233a429991ba893f338467485331439117e4fa845f06720d2c4f9443f85e2104e2008066881f26bc17f89b0828b103c0a28be6881f05640a08c4e880b2a8454a8a93152e0ee454843f99d3e04a21a1c34315122a0c542414398a22e5c0a18be8828b05145d543b182a6055c5f3427187622b5c1388b0906762c621edcbd91a0e473467f43b18762379c56b43d5a11e0aa676a83e6850343542074223809a10fc5a5875f0145010665d82e30c6a088c15485e5196e021424b8041050246c46538c29214a315a140c041044602142168ed70bca0aa465b83b5092e32cc64d8c27063a0f5462a8fe51f860452020c04105022dda1eac169027a26c2140c2230552184c14083d5044602142f282a9196e125c12b803d17f20b2c21a8fd087ab088c15482810bca32dc0428497180230dc66b804d209a3912140c04104ea0a0412b8300850318dc11180850bca0aa465b849719660a346598cc7186e335c218853303e20c7422387df0f321e3414043d38dae183a154c2a919290d5e36b8664855301045bb8223055246c431a863707aa331c6328dff19690aa617182a9044610b4042835707b63b5c25280410c6e18d413a83d306010fde388833919d10f4e63f8257186e32cc663814507a630021f0c70118a50f6e020863507af2d1c31489d686af18d41ab8cc11eda2fe21abc0410c6a09d431b8223010a10b476b84bf1b72158c1e483d506ae2b0c1d9861519050f5612b8cc086af43541ab8c82844718d4111439b9d3e3b5a1bcc9dd13be0ccc4f04223844601040c78275060310044e94223992a088c154c04116ed088e1118bba846f03d44214223844618d4180804106f209d411b825710aa125c1478bef0736387421a87df0c6e30c460d423787aa215411b8175051e31b442c901d05510f5624b8d00879f125c200886c86f3088c1bc439b807a3cc21bcc28f060218d40438497046e37a2111c431007a088a180c25d197909ce286856284bb3d945dd424b8a320fb20f9c4770a01043e02b80ab04e60dba020ccbb192a043c020825d03e501065dd8301021e092c020808706f2125c65e8f611c3a1f7c65a8637198d0de665f8c2d1c5a3efa1b7c5a901510c065dd80410496043c043836f1d72125c6108c7b060237921b7cbbb008238bc65f42859f260fb2125c24b021e0a141b781a3015a0acc65e8bbb029e0104147808d1eee1d6c202910886df092c0878285197e32f41e78bba8497043c7d18c64821f32ec5fc82e3021e0dbc1258c65010a125c0228fd319aa32fc65983791859092e1b782e3021e31942f2842d010a3fd4252804504960e6c73781311aea1f7c3b983d5187a05fc6eb43d5886a15041eb424b86de319412585851979092e087836f05c6319421685e5010a3fd4022805d085a12a42b08991089e1f7469b87d5197e10d425280850bca061c7e0850505661b9c31b863307660f2455981230495043e5fc810f07aa0f6c0ba849687b70b8c0878bbb07aa10d466a8cbf185a0b2c7f281351f410f561b78c5707aa0b8c0878cd506de010409d808d16ce18dc64143d586de2ec2087c10f18160f541ed810f17ee01047b08e1d0fbe32d431b8c1487b7043c5ce43d5821e0dbc5f943cf808210c47bb410f821e10d41e78bcf204a32921e7c10f079e10d48c543cf821e15041b783d5079e42a441a87e10fce2e9c3eb878707b605ec34b90a687b712fc28e847723c6) (q (ReplayFast.packedGroup 6 0xe1418d87ab0242034c2b141218082181400782a3045a18dc1c287ab1aca13d4663410b8f6a0d3413b8d27048618ca069c00f02ba04c431b8d6504a210b42f7852507ae034c085844f0fbe38743b9811f0002000c0908c4f1832346c5ca8d3117cd042e0858c491726345c6988c168243050c746843116de2eb45d5411f9c3a1dcc0468be71cae2eaa08ec99111fd003e0208d6b001d046e1408cf4823311bc45940e580ba011c01a83971dad036624081c31dad003e020800f0b2207d430386050c0602d40bb8ba501b236542e38ed7076a0d0c65940d9801e180c30286070c6e01042c880e50cfa0b7410b822922a20ba417281190b8e03640f781e71dae142c0d94119810e018c0e6820c81cb003c30186050c0e171c76b83b504e232ca06ccba1023a27044d98749137d030623e80ea81772194430833f110d02d6044839a815f01dc68e8fb480b302a482d8502801f003c02e8041008e18dc2e380e50cfa02d46d582dd0cba1a2406c80af02f205dc05d8211006a016424d81190182132c0ef8ddb0bb62b4a060c6270de6446205dc041001e011c31b80e50b8e0364057817900ba02d46d5867d00f2077c0e981e10b2502be02e80b505ba19746d5867d0b8e011c08d8211006a02bc05d879f05da0fb466383c70c4e034a057c21100ba02d46d590db0cfa171c24d80c103aa02bc1d0812a8183148c060411b80ba02d46d590db04ce19f402380791d46046c5d283050bb1046e37184e502510366020805d016a011c2f2860d0432085400f8ed700f2139c12680d90246047c2288f2701fd03962e3800f008218dc2f2811b045a3594072813102f205dc23781270d72182476b84510242157c4a885b513d2280c19d89f8824f01040238233005e08b4135805d0bca183c34581270996077c1e386b71bb60ca40e0807a824f07d4291883b228d03960208047046600bc116826b0b8e17940a2860908e6076474280e523aa0f1c1b086330742049c5d289b507c626e2072c12f03b612a407241db8abe25448dd41458082011c119802f04ce08b42f2860f21b6010413581db07921c941e386b706521b8c5d288c90289076e02081d510760de4659411b8b8e003c02e80410c6e07d4306860b1dae046c0bc817721ba3a7c237869b0d15046e31b800f0b8e18340ec8ed70c16017402081f50236086c2328d6503aa31c4176846f0a1a02ea0eac0d303a9076602e862708320fb208dc60b0c1a0104007804700ba18dc0fa8079046200ac2378d5d1dae162c3458ba5076a0bac3db855f05fd02d6023826b061201e2007c6370236171c30484731b0a3b5c30586b9001e35a42f280b5026205dc090845106f216d205ac00f0f6a171c08d86091dae18dc305804108e636147c682d91aca35a409780b501cb2e944d989bf0e12270a05ac637001e35a408d860b0b8e18242398d85025e1ed476b80411f1a0b64370865d1aca179422880e5016a079c6b68d1d218d02d605a856315390396072837919ba157c258412f99d20ec44d989af068e26b208dc637001e35946b48513023605dc0bc8637001e35943da8d69069a171c02081d921b6076c097801b005e08cc209835283b704c40eb81190326076c22f83070422087c76a803483b733a427e8c330b6907662f2860d0432114422f82f701a633a208dc637001e35946b485c7008217bc0ea80d31076046c5d283c30ad5075667483b103aa26cc4e08219069626ba08dcd650f6a35a4020811b02563e3c20890db05ee0864069845f19d1075667483b1023b26cc4e0834f1359046e3da80410236436c096801b005e08cc18383d482371ed46b4860d04323b5c22f812307b233a412288ad01a5003e2e38637008216ec08d8d5d050e04746fa81d917c2381417683a3073a01cc175800f024d04760208637023635742dd81d502ee074c08e90db1d46144c097411d83aa05dc044860d1dae04842f2845100820a2c08d86370b760784098811d0b020c7c0ed87130e1a28520edca0314220ce452141d58236010431b85bb03aa436c1168ea30cfa17645d28129025a076c41d84f50b99075608d80410c6e16ec0da85ef0c1a07545d28d5d109e15ac1da8ed683ab183402086370b7617942288f270c1a022476b8041023618dc2dd819101ca048c1ec81d506123b5400f41d5808218dc2dd811b03b635742e4411b8082046c0ea860b1ea5075608d80410c6e16ec2f281e9026205dc0ea8ddb01120b34145860d04723b5c228867d02420f8408ec4fd02390b3686d822d1d4602bc0974239808218dc08d81e902ee02246ed85e50c1a3b5c2288121098228ac11c811f20f2019456942398c6e14a20f4c11b008218dc2dd831103d216e41668305045a183476b83b504721e8417543058cfa0c1405783c707460baa2dcc5b9097e157a188c0410c6e16ec1d081dd078e0c14188822d1db6367c3068ed701ca0b642e4c2eb032614a61ed83e192a246b21edcce909fa01d217fc9bb136226bc17f84fc85d72e941f0411b808218dc175817701120a1c08d83db21b608b4751812f0cfa144e41d84cb81a6331a1edc0410c6e16ec175811b03da05dc2f2860d09950c7e1ed8cf4823b14a466e411b808218dc0bb8089050e04c42dd85e5023604740c98ff50c1a08b433e8cb30b02331c06986270a260c7a175c0410c6e0bac14385c78112) (ReplayFast.packedGroup 6 0x7d4119802b004e01dc81683e7015e03a4304833c804f01040328031001e0a8c0728dc7036a099c31b833123be07b40f780f906da28444f489f9147a296c1c8802681f3148c28b40e98c4e145a072c07f0c6e359205acb41161a2c8417a802715cd01fe0208065008e017400782a30062099c05a83bb00fd02d602080650062003c02386370abe0a8c117802b045a24d405a81d901b3070c66340b58c120104018800f0c6e25442af82a3045a24d40da85ef028a1eac313854b016a28445208a43147a30d42bf40b58ad2080c685407f9a6a01e2018c0650082011c00781f50b22181431b80b5006201fc6ab856701b209ac07283cb07460e840ea851e81cb0104151863703a5036615185e503aa3fd401580850456040c08b8371023101fe018804100ca164431b856301b228cc08d807f04d60f2c1d1811e80ff010431b80310b2203645198065008e179407282ed05ca0e8c1cf863300ba11bc07f807f07c604a2072c041001e0a8c03286050c6e164406c8a330062158c68983cb20ce0c3c0158ed701ca406c230845d0f75039633085b115a50366007860500ca03643018041054618dc6ce821304420e143d5817701c903663018041001e0a8c0328605006218dc0fa8591016a355c07482ed01f2158c02e81cd034a03641c241a58082003c30286371dae01940ec82ed1aae011c01881f50bca0e94191863320360cf422e81298ac603fc3dd40e98c0601040fa8591008e02d407c82a30c6e158c02e81a5039a085c06c80e908de13543dd40f9808e0a8c17282d3034a1b2c19783831ad605c2018c04100ca1644302800f054618dc0948695006206cc1dd80f90bca01cc0ea90f71fea065c0148e8881f30eec07c41b3808218dc2f281d51fea00a42378ee520361b2c3788177913e331a08bc2a30c6e17940ea8ff5005608ac237860303be05dc80d81270a7e0d9445940318082003c30286370b22019409486950062157c020804700ba18dc08b821312a206cc0ec80291b3506ce31b8951023f180c0d941178776010407cc04700ba0a8c0398078806318dc2af8041001e0a8c302863700ca25442c881290d2a07e42f7860301f2088410983850f56145c072893f12f625fc34e803081cb3b5c35a80e481f3180c020800f0546181431b806512a21644094869520ca07d405a805d039a3b5c0ec84a50a2e03e417680d912a20e141c5831b026233d422787df0ee6047c0018117188d03e6023805d03ea164405a81a508de120406c88af01f21eea0d2c2a304560e14015832f0d6a3b5a094cd57024309ac16983bf01f60c62080c47f016e31ca069c47f1ffd01ce07c80730d4634d2033ccf90ea23402032c041001e0a8c0fa85e500ca06940ed86370286019c30786d70d9604040d580d28203199423d84bb218e3fd413b85a881a7179402082a30c1e1b2c36b84a903ea0b4c3328f8d0976103c7fa81210a221efa033c041001e076c31b81a501a606ac03340d38c6e06940eb80678ace01040fa800f0546076c03281a50252182431b85e50802019c13b80d3045a200c23f850f05ae04042ba866503c30d9429f4129854611ec86382770251075e31b81a50ace010400782a305a618241c28bb503b63e3431b8143034a01940fa81d708de103c3458d7b0995076e03286050082100443681d51dad06960328041001e0a8c0fa85e5034a076c30786d70d9619940efc47b097614747fa851b0042092a0edc04100ca06940ed86030bca07540d88ff483b7010400782a3034a18dc032804103a7179430181d303ab12ec41541d39fea07360bb8cc6834b019400780410822181431b81cd034a06ac1e583a11b9506ae18682b4834b07343028041001e10b40328411054618240d581d31b9606941d38171071106ae17482e505a63e3486986290c4e2d1c27d906f03550736007860500ca1044304825903a60efc0e641d39daa074c28e824b0a35074e23f843e839b06d402082a3066217bc17982b505a635847c6824b080228945118a1f057a282a0a1c9351aca08b2069c4a308020aa2032c6370abe0194020800f0546034c31b85e50286183c3658373105a073411641438c06050a0e6c30d0215070608189ba82870104069863700ca164451982c31dae28ac0a141b380ea331a032c6370abe0192090c5e500820a8c30786371fea006401580850466049c1bf884e80cb003c020806500921baa032c0d30242019431b831e8243010400782a303ea17940448ed70982130c74f901b07a50196020800f0546034c31b85e50366183c36b86cb0242070476b84c508c2100403241c39c1245648dd8713149901961f38f8d00ca200c16987b511d1070600c802b1ac608bc3da8f828367180c2008a23143a1c445054177803200ac5e4887e81a71824069412988223a8c2708466824324d46f0822c81a7010400782a30c6e181406982d3024205dc31383a3105a04a445c8661069a120a0bbc0d30c6e051649a855f0287141466341218c6e034c007804105a6181415181210c56189c3d583890252087c3da8277117209043cf815d023609cc0a1411b929a046a0a1c9f1025f27a413e8a028253200c86941218c6e157c31b80d3126a10b409041278e6e048e09d8baa824313d418f40d38c0a010400782a3045a034c186841304ed034e0208605001e0a8c11686370716))) (q (ReplayFast.packedGroup 6 0x1040078019003e017425b84b520361e842f280c721ba0f1c1768483074228ac27c8d0700b201d200fc019004e010400f802b0062011c301860b046608bc1838daa804f18dc013402f8a5a32fa013c01f083a02140188041001e10a42f28027005e183c1458065043201dc6748869110e0d2c430407780823894042800f19aa227c41d806b817601fa032c041001e10a400c8031003e021420e8027005e00ac02e8047046201e45648e8f09e5009e013800e805f007c018860700821644349802b003201740078cd5005e0884032827110ba33a2032cd25099500be86e80471d5d007e0188041001e335421481f50bca386c7fa84b7096a389c80d863704f6183c1da801f0aca00bc145807f02de06dc2c2401f8082006400784290bca07d470d8ff50c6e389c0188cd5036a10a425b805d096a406c30783b5051609ec2f7806500fe01ac344801f049a1e7c03b85250f7501de65d844f0fbe387403b8bba80d71a2c26f84db080a1324035813d024501ae2a2813b0a5e2f6a032c4b5076a24d434d90931aba0ba4241806b19d2133467a80650a5a341a03fc4fd0b421f7c70e8bc700ef06dc048406b896a1a6c17484831aba424c49a8cb3099a0164032c4c909ba161416f833706a22c0202cc52f0a8a332a018c041001e07d42f280c70db618dc2c88a991c4e46744418da7198d006600783cf0031008624b901d0aa22d6c43c832710ca21a4443863707ed006631b8041001e006401085e50792031c2c886db03ea009671381b12339008631b8019001e3354214804103ea179401080251c36021c720859510a621a443283b317d630845f8818918490096020800f19aa008400c81f50bca009413d80271c4e0ed42b28401093e117c017c6892275009e66a8429233a0834720886910a60ecc6108b9917e2050413f40258082335421481f50b22389c8ce820d1c82214c443886907662fc41a5834f10c2089442c4021801e01040fa85e5018e16440134019801e00bc31b8031008217940638d69003219742008065078e0bb424183e7002e00840128edb09ce1a2450c8a1b091a268200cc02f0bca003c02080c70c6e00c46b4801903ea389c6ca8d9f233900c6020802f0032003c66a85e5018e18dc0da80310daa165402c403180620b94007802f0c6e1a6c02080190bca031c0da8cd50bde01dc32c832d080201aa03bc041001e33540fa8e2700b246746928176806301040178019001e33542f280c7085218dc0da81f500ee08641a68d650062107425a8e271c26386c241868b0216100426d8ff310e900c666a83270bde00c203bc041005e00640078cd50bca031c1938637036a17bc02c86d50802019434d806b93fe282c51183b91441019632e82e905aa120c76d83e680b3010400781f50bde389c3498031a33a220c43288690772182c44340198082003c2f280c7085218dc0fa860f0286386c00c802b045e1ed47c18582805f01042c8800f03ea009e7138401001e21b48ce400f808207d400782a300ca01740188637004e00bc2b3805903560f2c1d183a101ca176c207835680b3010431b856703ea016437980e500d6199423d905080d70a8c16b86d7070a0e9c2ed4059808218dc2b3805904d60a8c13381f505e211fc100806b0dae1b2c33284bb020101ae86d8b3480b3010402382a300ba07d415a822d05ae01e407f84e508fe01ac069402f804e010400780310c6e019403482a30ac6046c01781ab00b236841e589f1073a04ba02cc1ab0c6e20fc0d58637054607e42f2822d1d4624d46d6835b06e209ec86d812d037e040c130402f8c6e009c08d856300ca00bc02c82ed00fe290405a8077212a120c22d80ae816b18dc013811b214501fe02c82e505da009c032805d0082011c8804059805e010400780310c6e009c08d856300ca0a8c133805d03ea17bc30880b504d643dc06d83e707da01dc03f86d70d96199405b80c118e6130402c81ac81b7017402381f901be039c03d83e3219228fc5208a3d13e208fc2db866b101502d60178041001e00c431b80270236158c03280470546099c02e81f5056a08b475182f105ae350c03c80db01be0fb403f837f07f2070203fc0e9198d00be020800f054600c431b8142804f01040328047001e0a8c01882670c6e01740fa85e5004e11bc0a1812100fe03e469a82f1016a065c744802f046636b41b8857481f31bcc0ce80e50cca11ec8af40e58bca1b2c191853e816b011c151826703ea179469a82f1032e3a2401780b7046619940f386cb03c1009e013804100ca00c400782a3077618dc3d0804104ce34d423789510abe02be5208345134d009e31b855f004d01fe16b86d70d15009e02081f5001e0194018807f015e18dc4a88026815f0a8c044815d015e0b5c1088e9f09360c840c8812a815f057402382a304660e2c1c1802f0dae0c841fc818d21ed009e072807f00820194023805d001e0a8c83280310c6e009c09380af042202d401a879f07ce01dc87f40b5883e0dfc45a40af8082003c018863705460194072807f008e371c0da82670bca11bc05780771a6a0e3402082a3066202d2057c05d03da01ec6e087bb07c63554319402781ca01fc020800f0c6e019401380af00ee07b40f7837f01f102be108805d008e40b41f3879f006a189c6b1402781ca01fc0208065008e017400782a30062) (q (ReplayFast.packedGroup 6 0x110c2c6806b19661b6c15180c721b619044e585e7198e112403a8545028232fc098901d08f61164882882480d73314219806b1775069664a819d198a2eec02c828f17de1d6c3a18edd168d06866628a6d177506765fc8a311989046665f802f0231064604384b321a211d44e7418d82d642da0c5c17f233d062614f8df682ef3da42d5416f8c5a0fb20aec13702fe3d0c6d7876082b34644088415581ee151c587414d826a392a0a2c063010e124423d85bf1fe50506219872e822f410c7de410b82162dda069c03d0fbe1f843f387990e9e1e1c87882b301a5042e085825d022e208c6324003800600247b3413d908a2f02097d12707d904ae70e82628253002405141078bc6278a07cc0fd01e62672070c383061207ba06dc3391281034e07b8e0b1dce0722067c3930f35026636181570536049204bcef11da1023e0a58395230101ae14991a480cb015c2e080d300f100c67818096804f3c8c7194013804e3ae4018800f197632fc6629015005e033c65d80271d7200bc018801323622eec0078cc5197e01946e787df0fde023a009c031001e33140138eb9197e32cc06d80451b7a10b48e78cbd013230b40ab828b002601aa06dccb31976009c75c8031001e40546628cbf177600bc06d80cf819e190465c8cc707a20f742278f450fca12b440f813d1859036e65d80271d7200bc018800f198a32fc660917b1b9e32e43ef80e11c3a0a6464a4065825600c4013814501b500c60138eb9198632fc65d803100ca041c5dd8dbd203e07fc07c4107804e00c465c83d11976330c75c8cbf1f7e1f7c3ee8e1d020e33142ef8ef51f4630b2083cfa31b8e07fc131408f997a20740aa8e7480cb009c0188cb907a232ec75c8cbf0862330c65980651b7a36e465e840d185900c60138cc301c22d1c0678c95056600c46604065804e330c5dd8297196632ec75c8cbf1f7e37e43ef4027811e041c6a180651976023c083800519720fcc3208cc7001e33145fc8435177604a480e8cbf11f2009a083c08f1976041c6de91cf056d041e6598065011e1904663800f19762fe421a8bbb0a8a112c3ef87dd1c3a34dc47c82931091023e03282e307e6023c022812e811f330c03282e31f12331465d8bf9011e2eea032c10719762eec5fc8cc1008a36f421a8cbd00ca16bc80f8cc3155e3252032c107177636f465e804517f232cc0a0800f085a473c6b58cc5013230b464a828b0956004c03241419976041c5dd8dbd197a2fe421a856f196629246614107825632ec5fc8107029a05040a2812882830d9c5fc410799762fe40958cb3029a003c083855d08521b4447c90c505260504616410797f210d40458159020d053665d8d4f198505060a0913f1ccd051621486d105460b6c25b84b52036436a07dc45b09d5036e09586d307823f240b5855d1d7207bc07d9071167a3adc06d873882872cf425b8ab8827b062c71d4035806a198c0fb412fa28a1714816412d800a33aa013c533004d04ae328800f0c9d04a67b28cbc824f35747528d651aae3f8a092c2530806102c6fd8444804f009c22540a1886a0282091c3bf07760bc208fc3e72066161a05bc6c307a212ac79787ad0f8e1fb405b40cf80ae0fcc891400b81ee01bc04f842b0076020c0058009009e014408d817b214e073c0a482fb19661b4c83190b3192a11a41a49193019d046e21580850972105c2ee8dd32006439a08ccb7708622fe47fb8446822f36e412f8c2c82172c2c5fc4101821a330207cccbd0862129c65c8c9507a217840f8824f1cd601541598d9917f103ae25c842b02c62d4c0d08463115e443c7f9406d82c612e4215812500da13c2074c4370fa501b6367806c81cb129c21883d121410386354882480bf3bdc02f40df82aa3eaa06ec1fb0f15036e358838681a7133c63540c1882e15c41f640bb88d22d3205cc04507e6208205bc0b91df2135a05acef109ad00666158e931e363c1400c81ae815f058c214809a80ff127437a86af082d009e3f287dd103e1f54013407580c61ba4218853300e901de0a68e4a80eb1f7403a86170faa0acc2ce8dd31f760fb203ac0630a6610f437487e50fba185c40f87d50b3a38ec1f6840b03e501ce1fd8cb280d702cc1024065888207c42f182bb051a39aa02cc0051971010624287ba8067066c1a0403185221052014c7090065009e21e83ea804b11045944021a00a35da00fc3ad0159006602b80a920b6021c02382e901ba03841078e6c801f08f465c8635001e007c24b804100321b2436a8029096610a40fa85e50cca3b9427181de803318dc007801f092e010400c8887004a389443488830e1e331a00cc00f0082007c00c805d19aa437431b8b5b203a0f1c010401f80320104023800f085207d42f2801f004e1b5436d8e1b0056180c3058d950465009e00f80270c6e0096020800f03ea17941e480c70b220092013c63700820064023805d001e36f400f8cd508521794013919d005200c46c190dd0f420f1c88a82ed07460e8402c8be11bb601e48cb806505160864035406585fa240c6708ce909fe1c04443405980ba43741e383a30f42360c27884eb07b6432c05d4031808e10a415180c702d60eec27984f100e6077403c868501d643da013c01f003201740208047001e10a40fa85e5096e12d4713901b018e183c3d0802717c2136c7e38078804f) (ReplayFast.packedGroup 6 0xdc5fc8cc116ee3254661804d0415016604484b91c064312028c003197500c60018bcc805f000c6de8b86805b36f41fe8dd48013153421184b3209e146c0cb8dcd090a06346698ee8800b11bc40e8a28800700bc0698547005a32f47d687df0fba1fbc3cc8003192a01646b58004800732f42a381b50866000c1e68bba800732f40048bf9088600140018045006210b47498ec3197e1584375828b00ca04c41d48ef31966036c527402d81a6151c0028429005a014402ccec71775014600291a7000500b60da8433192a00b46a98bba805b00245fc8443000a003c001804504923c147e9806f197d0026002809f01a6110c0048435001e23e45bc814700a1002601680d3001201642274009813e110c002800f11f2034c3ee8d371f96000400487df0ed2059465e4059836a15045cd402d805a2eec069854700b2113a016c02d000a0a945dd40518fbe1f7470e8d37107a0232016c02d005f0014221800f198900b60168051005d00b60288c9501a610d40028003197a2eec41a8f41008a30b43ef802d0f3201ca028c05101a632542a38bbb089e1f7c3cc89d900b31f9c3c380c680a3430c069402f886a041c6528f9d0a723292006d16907f5001666180050006110c009903b18c900160288003177600bc00280b917f100160028cbf001a32e4072812c801b00bc5dd805101a6001465f800d0bc2016203ec42b00f901660018bf901723c1465c8e9118590146017805900a1023e65985ad198d016602c843501a614d4225809f00063e240c387dd1a6e23e47e0407d897202ea028c005197d00be002800308862eec0178013023a32fc632800d197a158422587df0fde06e47148cb300fa0a8443d83bd13d204c4028407d812e3302028d0d70be20602017c0031b7a10ac65f8c65001a00bc22587e70f0e01448318cb30032023c5fc4051801a0402002c051012a32f400280030a7213dc5dd85cf017230b465c84ab07a210bc2f08f44800b000c29c8005197201747c483f307d233142ce8dcf0fca207c03e409580a202542218003002632f46328bbb01322fe47818c2b185a05ec25583031659026622180030026319441a9087185a1f7c0dc8a49017e32ca04ac051012a2eea04bc1fd1929025665e846f01a6025404c8ca90086052c2358097136e0584620409981a602640018c9517f2010c78180971859026629c8435021902560e28cbd01a6110c00180130a72011404c82ab012a05cc78180d501ae301a04ccca90132338a06bc6c302a2049206ac435210e17d43ef8ca10296035a069c443000602be0098c64814311ac8c14051814202bc5dd842b00061744215808508da17746598c65052a151c0798050815f02845dd8cc5000609246328bf90a8e373c3ee87e70f0e031c14588f9015d031e001804520c2062c61640bb82c613c2057cd370f2e44c47e540a18006110c009409788d603cc04b8b2c811f061c1e2407588d60b3c079808e80d7015c05481a91ab237b48bc82c48017041c65440078852021425984170bce001c0b485511a72002c18a404f9e1a0dba006c431197d000e5bb84430006013c65f800d00d6042c65e8005197201d4024906317fe32cc6328fe50fbe1dcc08a80eb185901d6001804f001a32540028cb9197e110c0078cc31f7e1f7c3cc90f4809f00342218003001e330c0858cbd00d610ac81e85f318ca177407b8547009e32548318cb3052a014622787df0fce06e43c385f70d721af46638d111e023cb2027c0051972018c2a38443001e330c79f8cc10b460fb4227854701ee1f7c3f080d30f321f5c09890f110363992006cbf9009a10d402c8443000601ac0858cbd001a325408c9063196601245fc800f1986013c632815d1e2a30b2027c42b010a11b42f581690b12154442581e509d211ec1b1400d8886003c06a8cc2801711ec0f24003821632f40ce806b001a01245ff8c6520c632cc07b85470006330c15280af01fa30b418e80f1197e17cc3598a610a9e0f241d98a5c80072ffc632854701ee001465c8cc508663dfc00187df0fc21f9c0dc87690ee61e643a78787009e002c0288c2d1dbe32fa027cf7f0fce1e1c2a38cc7009e1134145877e80a33dfc3f387870fc21d3c3f2881f0fbe1e643b481b90a8e03dc0028cb90866002c6168137039205ec6e983591a29003602c8c95033a042c65e806b001a330c0ce8cc500d6014465f802f0142319407b8117198232fc662844f00ea190466340a1a36236e4037ccb30ef230b2028c19d198a042c65e806b207a319407b8547022e33040a281f1207a319422787df0fc21f9c3b487990e9e1e1c320804f00a2068c08d4051985a461465982a7201a078c05d404f826205b41d981d0801b33142ef84430bde10cc7bf87df0fba1f843f381b90ed21e643ea874f0f0e003465f802f00ea331c32589cb08ee013c632800b21d630b2027cdb90aba21ec77a8c2c801b3dfc3f0874f0fbe1e640dc87dd192a00f4219903d18ca3d9c07b8051009e0034037825503fe2efc87891070af215f415982b90d3e374c3a081a3100212bc616406b888601ac0078bbb021632f40508bf904ca2fbc70e87df18623efc6638cbf1a2244840bd81a318ca0b840aa40a18886003c5dd8039014101ae02c819d088601ac200913280d706940d08cc300b206740438cc508662eec01c810b197a)))) (q (q (ReplayFast.packedGroup 6 0x10e2208611013e2eec7cd803f0ea61d5c69b876b02ca23e4094402f998602bc5dd401b8aa6331a009c09f098e006a008c147119a061c12d8758801704e40bf8e5909a50016308809f000a131c0084007802600ba002c611013e06d402c800511f2110406a8b76800b002c0da809f00b2022c0038013000a011c308804300ba32f465c855b1a324384616405d8c22027c002800b036a01640458007008e004c0218425013e32f465c8cb30ab611e40a980b902be3dbc16388f91d5a2a32023c005197d010e023826d00b9002e04f81b50016022c02c84c70c22004623782c711f227ba005ccc300162eec0088b76801b08dc5bb400b80a200140da809f001a022c21380592356002c0398b31008501ce005800d00a2109c8d5809f036a022c02c80050c2201cc021cd0318861fec677400b80a200348008131008a348c21391ab013e06d40458059000a11042ef807b0c8e2cc40058ced187e010c670407b813e06d4006808b00b201440228d23084e46ac002861100e6177c3a5828b200204c403d84a70a4e34b4041407b99da30fc17c8ce0801b0014006807b17aa1d44681407b801a06d404f800700a2001403d864704da32fc005c5270bbe131c65c881d0016331a03dc1b5013e001c0238051000a1844051805d87e201748b3902f1cb602fc03d40a3801a001465f84a7016d020e66d8db119c50036661809f036a001c028800501ae028c062864707ea42fc6f78611197a331c2ad816b001a318c04140c580a2035c06940a3836a027c02c80d70146191c65980c5198d028e6598cc1014632e205bccc11b6232e2008c0391261001604f81b5016e022c02c801100a246c46598645198e1afc29d8643000a03445bb846b01ea055c26c80cb0fe230dc3eb900e819711ac3c58ef109b1004604f81b5016e022c02c84c7000a1844065805101a200440b3846f058e23e440e8c2d027e2a2a008c09f036a022c02c84c7088232cc661881d007630b42ef80f509560042068c555032612fc0ad902113cd00f62bd803d04ae17e2065c00516ed02de04f8bbb000a032a021c055016d001604f81b5000a010c6b580130aaa3ea472383f501a5010e0da809f000a01146de80130aaa3ea47d78b331a46391c09883f5192a207465c8cc1185a32cc3dc8043059e02cc068406586ea0192070c3bf01c103a61e880e881df00ec7a440ed808e049a075c4231c0d003e31c800e81cb182470140cb96ee110430888f901a9001606580e5098e004c2aa8647198e14ec00240e580260fd46ea8cbc8197001c5dd80e50026155426380470c2211bc40e80eb00ba032a075ccc10aaa184465c859f0f721f1c70e8e5d051609e45ab853b198e191413240e58026035c66087651971035e85d8cbc81970fc48b3902f1cb6437481f8c6308fe349c21284070c9102be2ef803f015d0046361815709ae1fb43f887ad0ed600440654007800e035a06dc74516ed035e5dd8c951a7a32f206ac0f51115002e1e886bb09a1001e263800700163a6c64a400b80162dda057c4410f9d002e00580af16563192006ccbf22ca32e2005c4c7000e1104006800b16ed003607a82bb1115002e2638007192a3194220801301aa002c006816b0846156c30880d719861b6c8da901d21c219148a69093198e107403f813b0581035e14e857b04de203c65c87c50f71035685d8012817b1b3436c84710cc61662051c18922b61ee2037c29f0125006e02c8bbb017a035c0da80fd192a01bc02680f70c220b1c0b1844111f2006c051889102f605dc3b0406f80de06d407e8c9502c6184407982bb058e294400d81870376036c5bf401b82c63b6406a828b0636418400d8f5881b7153452b40d7817a02ea037c1b50c2203f407982c700dd035622085e3057607c414480a480df01bc4cf40bd812e014459883f520023c145e5816d017232ca04bc0bd17f2025c83180bb02c6184416388f9036a03f46598b7701ee052452840bb96ee368c61640978092021430880971ad602ec069ccc10576330c0768cb8812f35ac04b40bd97f2034c660800301aa3254220842b010a2ddc07b803d1d4e39f465f817f0a9a11b405e8c2c81ab3254082827516ee330c12b88ba800709d4001830081a7021430880450b1e3f4c02880bb19823254006ccb3001a32e2067c3f11795031e2a68aca817f476469040bba2ce40bc1f8903317960f9203ec149059e033c1fd4059997a001e0038c64804b153412384e91595001e0038059177601443218bf90c2205a404c8e7905163ebc00d80951e16156c5a78c95055600947ac836b00f9009616581f1004902e665f8c2d1f9e03bc65c4099812a12cc32386430106002204ac3ef1ba9020e2ad914d0592081c0f540038006063a037c00306b9016659580031b7a2f32003ccbd000e3192016c04d0882020a003c00717760164016400d801a1ee2003c06f000e000c63c4007806205a430880990006001c5fd402f80062dea003c0031b7a063c0b48095012e00bc0018611000e00ec665835d0445025630883ff012a0266760864a812b000c13a818f0006184404a40978c22192a041c40901050256163835d157901ce2138085008a01741f891ab023d01be0018cf280b30214211861121762ff473c81690ab601240378613000e191402c860b196601fc66384ef21263f3c160406f8516) (q (ReplayFast.packedGroup 6 0x5ac00180af0846156c30880b5018e453404f8c630c9202541fa8097007a028205ac28b0d72441c052c8171b4a098a042c6e5014a108c2ad90c51ede057c1b58e430ab6108c86281091edd013e1d682f6806700cc65985e9085a0a9c365860f00a235ac3218596806700cc3098cb2806700cc659401f9eea007c37e403380b602d42f291b120221bac0b080171ab2013c05a805b00a21bac00b80a91ab246c42f385e50066190c7c883ed0a1e14647d8864505ce36dc34d80d88067014402d86eb002e356405a901102c2420402d86eb002e35642f385e50b6602a482d8d4323620a9c6b5841b085a02140998ded05ce17ec32286430bfa142441f8385140232f40198cc71982150c56384550a2d02d6028842d010a105c05a82d1098202dc65940b980c604ba05bc05b23621bac00b836f05de003c09940b5885a021420b800f1966016c2168d4320221bac0b08017098a02a4285851508ae190c05a83fc8067016c63d8c7d18ee32045b880330ae6438a05ac12f00b500be21b802e81633c1c0c185370ee1000e0018c02815f000c5f640a780062e72052c003180d028e0018c128143000c5b4409f8006303204bc003181102460018c0e806b038c01a8484811f2834509848b141d02260448a2d0926268a044c48d091626a203eceff1e0d00c67b187590f0a00c201bccbd006e016e0018bf8806f37540118037008a01f46328bbb0846115c5e58559198e36641598cc3028e0a5c049875b103e016c65f407d8846115c2ac86431bbe18445e58b37198e375402b905b1b323304308868f197e319437480f300fa29fa041c455167d01f687c82c480db01b420b407b85360822036c31500da146a039c661097a01b4192851a80db12f4356841680bb198c2f682d080b7177c71d4055884613aa026cf750e7100f625680e8806314f469f40258bc23dca008c161200100360078cc2800f05a4785400588460042001c005001e330c028863d004a131c028863f00060034082859b08de20740478c95198215ec5ae4003800e0144001816720020094006863f198e1aec31e8c9516ee00f46604025801a014400380030c7e0094894846f0b361b1c155808f103a2ba2012c00302ce348c80080370c7a32545bb8cc1009a0092006c00700a2000c0248bfd08de18fc4e3859b011e20745174009895611ac05a878a800f330c5dd800716ee01347ab887117dd001e66180070c7e2eec0048cbd04ca39743ad88152392331a004cbbb0006001c006863f2176016c0448265001200ae09587c68013000c00390bb001a18fc02d80090c5632e402a843b04ca00ac313855516b618f47ed84771c62065c01888f31df2123c478909311f500c615682af01da0484018400d800e18f40068bbb000e017465e80678ea232fa02ec63f198232fc21180030ab6331c3478cb91c921f2c3ec848708d23dbc68c8c2c801b2eec003800d00ba20bc0258f8900da38ac65e405d80ba019a036cb8b0ea22e22033c0db197901761f880670c7e41b43478bae801b001c00190bb17760994006405b884612cc2108008806343dc02d82f0800f001c0188e3f1985001e00380038006319202cc0890972105a001c005001e000a023c455137500b631e83fd1795004e21182471c9e031a005c54d096637c48274003800600160028cc48007000c31e8050800700b4005804700b205d405d842b08da058c02e80030a9a004a001ca3b000501760b180fd096610ac83180030a9a091c0638ad50da61a043498d6f14ce146c0b783fc80b3011c0798b7702fa32fa023c02d0016014431e90010e9605b466080470a9a18fc663906b07660aac2a4868f01da2c9a023c02d00160144800816d1966232c78280b8805f11e401740438d1e29f2016ccbd00a20014662863d1982330c31f802d198d002e0058bba805b11ac0a580f3201e39c478940258f3a095c2bd874d0f1245b2005c00b198500462368621205d002e028808b008e0044005802510e2108c0ba81350476024465c8753205e20dc65f862108d90096005817f066a32f2005c00b18590046005802500222dda012c02516d9004609a80391c19002e028808b0112011c0058cbd097209940798147002232fc211863f0842331c827854902f6010a005c03f1ec21d643c287570ed6131c237814f0a7a022c079802d1aa211ac14e84a5136e002c4f2404780b201440028147119a00443a987591a0a1fcc0238cfd17960fc44138cf0808f131c29e846b1e2611bc0238a2880b33ff45bb40478aa6343a021cd8b012100be1ef87cb0fb21282016c14f0a7a03cc466846b0b4a1d643c287f303a207240508f1309b20bd450481851225002e0b280b10015009607987548017131c29e817903920da485e400580160014632401b808a15b4800401380da0092005c00b005e022c028802d16ee1d2c07982a5054e32540098cb3103a01f2005c02f00a200b40028611013e2ddc66188cb200232e4098800b012e3c141fa8c2d179602cc47c80a7197d002e028802f000a00b45bb88cb19720f4480081310e960a2c2ef84410c22027c65e846f103a14f477d800b197e30b40b08cb301421fd440a82c711f21e9400d8afa805f027c0218051005e00b43088b77197a011c65f88f90c86330481880cf1971011e04f8bbb028e110430881871d2e1e0469b88f90149) (ReplayFast.packedGroup 6 0x30b43b58787002203340e583331965008e0358bbb00121f540288063008a05ec01190ad00b501ae05180090faa0144031817b215a32e41f8806b04d2330a051cb771ec61d643f984c7014632fc40e8e8a8013131c02880ab001232fa055c0ab17761fb406f40ab8fda028c65f8fab027e052c616807318c9028e0288097898e0022049c265012500c603682b30f2e00c45dd80331ad6325473b85e3001e3312018cd33006a05ec027803118ca028c7078c2c80d7129c212800f012e01ac21e8cc480b70fc465c402b8056016a00ec01d00b502a605c805a80c3018402d407d80fa016a043cc8900b5002e043800a807f021c01f4025804a016a02fc05f00b5029e043846c8033006402d40a5821e016a051cfa500b502864cc805a813f1b9402d409d810e125a04dc1a700b5023e043913c8047008c02d408b9b8e016a044cff300b5020e899805a80ff3bb402d407b9c42016a03ccd9900b501ce6dc805a80db2d1c02d406ba082016a032c08708e5018e637805a80bb356402d40578346016a029c19f00b5013e031805a8097016c6e681a71d59011e043805b075e013c0564041810e1534259806c807b095c2bd80c30eda01ea00fc05b0bbe018c374801e806b209402d402f8dd211e404191648053014c017401ba1ca016a00bc05b00420014124401580b6109c1f791c68013021c02d800900ae011c01088cb008a069c03f900102e6271c03580ab006a18fc00d874b06f60e04032805b004621042378057002e01e400a8dd10112289c24c8a36802f11bc07f83170626023c00b8a3913aa28dc51a835513ed005e2378455002e3aac2448a2c802f122c2478a28802b016c02b8079134a37440444009804203f4004846f1fc232f2004c05b004201fc0238b770052209405682b30152005c6958faf02e6271c15381310096308401d80b30012322c6438c5d0f160f440f880148013008401e8c5b18b212ac3c5876f00120ac435d8c5f0c7e318201ec0b3007607c4878879b0ed61cfc3c583d1190900a65bb80f500e600a4045802100fe274402d8047084e00a451d84571fbe026c01e846f004203f40d39011103a29bc52a8a71013a0fbc31e85d300ba0102014c02900e7008407e8455134100a602d808708de011c03f802102e60cc401989c7035203f421384f708ae40e440e8a6f14e23f7c52a809d07de18f432385d300e629cc37b8a770e0e00a204ec9ed0a7a31fa014c5bd211a20a46f5839914be0cac1af8a750052298a045c0211da5011e010807f02e2040c0de804700423192023c07f00b6022c0108c2302e203cc04e8c6f133a139418b846f136a26fc4db8495008d02760108c23011605c407c407f80fe41cc02d407f80b6027425f809f0c4a01fa04fc05b013a014415f84530616333a04ed18d00b5015602d8087034e2f2c2a6842309660fbc323806d00aa121202ec0870cc2017204cc0870a9a108c25980c700261b4c036400580b6021c00280ea8007000c02d4087810e016a008c01102c203f452940978a4a115a04ac6630cb611c2048c03921c63a0c11a40858f7a0eda018c14f006101862a681a3199e018418580ac80ff021c20b407d87e2471a010c02100b5002e21184b300da0fbc039805d090a002c17686f680ab334c07d402180a2008403e9005034e360420390d10336018402a82c480fb3d3c2ab819b0a421bbc02a904521a10156028863f004100fe26d8619018100f630390388057018c4128ff320b6039c04e4027830601f2012c08701ca015200ec6e90039007e297861a803b10f423c859f1d661f343e5881f0ffe1404283840b02f63d3430f4003804a108c3728087066200fc0558f8b0006007c5ff80071afa005c00e8227032a356431486250aee105c25a816b0ab6048c829809103dd000e3728e7900050096372855b051639e44ca8027178a00945714027851639e44ca86e50ab6169c012c16b007e2ad47c583bf01c20b4c19786cd0715000e2ad8423000618fc02d81911f16021c17b8cc71baa18f47c5816b156a0efc070802b07562b7a001c16b0846156c01380a7000602bc05182970bc200fc04a809707a210e401e903f18c6027c8a684ad0d72009201ec095012e0fd40508099007a027a01fc16b0846156c3248af905b63cb41e084b718c600ac61d402782d6156c01f8199004e12dc197807f0c922be456d407f804e12942ad842308ae363c04a83f50c8e331c65f804d998a2ddc4fd8cb8804f156c0b58423010e13b405e914c803f108c2ad8085009a115c65982ad02d6007c5aa863d0bae172c013914d06fa0ddc76d81ef228604ca01fc061015a444c0f54027855a156c2118457003e170c2e5841b2216021c3238d8f0c7a01fc2e9809516aa0a2c25a8cc702d6414c160813d007e330c052813d17760f4401340a5985e2ef201fc437087a332200fc2ad0ab6108c22b8d8f005643946ac80a9003e439404386490c52189420b821d07da371c1fe402b82d61c8c0f78d5d20e23f2200fc6d305b618fc1e08739096e007a013c02b16d612b401f813b004d00ae0158b44812305ac2ad914d028644da026c0a7010a32cc0b584230ab60244369864705b618fc79683c11f9212dc0f581ef20e20132048c0030bc20a2c05a80a30c7a375404886b9014a35c2048c091198e05ac211855b018e44dc57b809e816b))) (q (q (ReplayFast.packedGroup 5 0x3c5bb80790566397a007c021197e002465e809f185a12b40038cc300063cf465c400d80a2002465e800d0c7a331c0108cbf0ab6375400380031972017c1fe84790a5e36f40458c67055a2baa006ccc7004232fc0288009197a027c61684ad1baa001c001864907ea0132003c013197e000c65c8051001232f4211864500be331c023800718ca156c0078010800f331c0098cbf001a002465e8051036a001c1d98bbb00fe078c61680f30161004e0018051001232f4211854d0966027404d8645004a3734020400d800632e40288009197a108c0068c650042156c3228cbf00be003c6638047002311e45b08cc4801b0cc40198bbb001232f436d800300a2001c65f8ee9013a108c322804b0081001e0018cb9001232f402884790a62190c3228cc1198e00743fe8cc5050630b2001c0510012000c5bb83f1014200dc662400380a2002465e8007013e31940088cbf006a05ec001807f177632cc1e287831c3a01da003c011197e30b425680b3000632cc7e78009197a014401a817b02261dd43bb876b0eb2004c85d855b16ee00ec07a80ef019211a41678c95000e2eec0378cc3001a009410e80a88007004465f804f00a2002465e80150da61b6c6638cc3004630b4256801f198a20bc00180128047004465f8009197a00543698cc700a2027c632853701e6009c1f883ef004603f466090850085009e05080828047115402840158022013c0288009197a108c01a8015216645040298e9501120fbc01f806c802b01440048cbd002a156c22a802a802b00d40368009197a0144008804f0846115c1f78013226e02548048284802730b40088cbf18ca078c0134011806a00846328051001232f4211807d16ee05ec02b8c2d002234cc0098bbb026a03dc01c808d0eb21e140e48549038e1d5c3b580b31f2e378c1c7815905ea021470f4013802234cc02b8c2d02f601440048cbd08460084053804f002a01b40f1857101660fb4088801302da008a008c057185a01440048cbd084601f45bb802118ca12cc053854d009e1d9c0088bbb002a01b466080870ae200ec84b83ed08d2004c23d879f1dd200940b6806519861924659803d0d9e32543328049011d00463a98057185a00840a68c648013014404b800900ce2eea004c01118ca0024699805100e630b472b8e0f02f601ec0b38023863a32ca008ccbf00121f142638051036a14ac0358bbb00462ddc07b8b45197200d4018817b1986016c024881d08de325406e814b00ea30b40088cb280b732fc00487c500462ddc5a28cb900a201ac5dd8d2b006a3ebc63a813102f603dc29581b5098e207423780fd1f56037452f87f10fee) (ReplayFast.packedGroup 3 0xb465f4001800e330c0018cb900a2002465e8423198a177c0008b770016330472886490566156402e801b08ad002e0048cbd00a2002c5dd8cc5000e003c02a816d0131003e0288009197a191c66380031972108c65f805f008e00ba005ccc500022ddc003800d18ca000c65c8009197a01440078cc10c8e39cc65f854d00162f2a007c00d18ca33140008b770006024465c4001800e330c2ef800d18ca000c65c8009197a014403c803707ea0acc66080710102167c40c8cbf0ff238740308017000230b45dd8135012500360038cc3000632e41e88051001232f4010809f197e30b4006863f0c8e331466085df0b3e)) (q (ReplayFast.packedGroup 2 0x34632868f00062ddc07b80068007002c5dd8051001232f4000863f198e00346328549000632e42118079000a32fc23c87fd185a189402c400b998201440048cbd000218fc663868f001a319421180f3000e2ddc0028019008a3c140524007801a31940288009197a000431f8cc70a92000c65c80690052) (ReplayFast.packedGroup 0 0x144000863d19820144000863f198e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23694 : (runProg 6 (evenMask 217) (s23694,get4 s23694 0) p23694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6453 u24 24) u34 34) u88 88) u98 98)
  have u89 := (R (R (R (R Z6454 u24 24) u34 34) u88 88) u98 98)
  have u59 := (R (R (R (R Z6455 u24 24) u34 34) u88 88) u98 98)
  have u123 := (R (R (R (R Z6456 u24 24) u34 34) u88 88) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z896,(R (R Z4840 u8 8) u72 72),Z896,Z896⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z7114 u24 24) u88 88),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2788⟩,⟨⟨(R Z192 u72 72),(R (R Z4032 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5081,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7451 u34 34) u98 98),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4364,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),Z5596,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2403,(R (R Z7759 u34 34) u98 98),Z2403,Z2403⟩,Z3265⟩,⟨⟨Z727,Z4672,Z727,Z727⟩,⟨Z1546,(R (R Z6825 u24 24) u88 88),Z1546,Z1546⟩,(R Z2564 u34 34),Z3469⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R (R (R Z4865 u8 8) u36 36) u72 72),Z924,Z924⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z7297 u34 34) u98 98),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u120 Z2833 120)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4116,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1138,Z5146,Z1138,Z1138⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7512 u34 34) u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z654,Z4448,Z654,Z654⟩,⟨Z1476,(R Z5710 u36 36),Z1476,Z1476⟩,(R Z2433 u103 103),Z3297⟩,⟨⟨Z764,(R (R (R Z4741 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨(R u91 Z1585 91),Z6917,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2616 u59 59),Z3539⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z964 91),(R (R Z4886 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1974 37),(R (R Z7358 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u120 Z2896 120)⟩,⟨⟨(R u10 Z471 10),Z4184,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1194,Z5356,Z1194,Z1194⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7648 u24 24) u34 34) u88 88) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3176⟩,⟨⟨Z679,Z4527,Z679,Z679⟩,⟨Z1508,(R Z5768 u36 36),Z1508,Z1508⟩,Z2450,Z3323⟩,⟨⟨Z787,(R (R Z4766 u8 8) u72 72),Z787,Z787⟩,⟨Z1648,(R (R Z6977 u24 24) u88 88),Z1648,Z1648⟩,(R u120 Z2678 120),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3998 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1013,Z4995,Z1013,Z1013⟩,⟨(R u121 Z2102 121),Z7410,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z550 91),Z4308,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1364 27),Z5462,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2366,(R (R Z7692 u34 34) u98 98),Z2366,Z2366⟩,Z3207⟩,⟨⟨Z705,(R Z4588 u36 36),Z705,Z705⟩,⟨Z1530,Z5822,Z1530,Z1530⟩,(R Z2483 u108 108),Z3384⟩,⟨⟨Z816,(R (R Z4802 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1788 u36 36),Z7022,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u37 (R u21 Z2710 21) 37),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,(R (R Z4847 u8 8) u72 72),Z905,Z905⟩,⟨(R u37 Z1883 37),(R (R Z7128 u34 34) u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u120 Z2793 120)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4044 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5100,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2224 44),Z7474,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z621,Z4376,Z621,Z621⟩,⟨(R u91 Z1423 91),Z5606,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,(R (R Z7763 u34 34) u98 98),Z2411,Z2411⟩,Z3271⟩,⟨⟨Z739,Z4692,Z739,Z739⟩,⟨Z1550,(R (R Z6842 u34 34) u98 98),Z1550,Z1550⟩,Z2574,Z3489⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z929,(R (R Z4869 u8 8) u72 72),Z929,Z929⟩,⟨(R u101 Z1939 101),(R (R Z7310 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u120 Z2839 120)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4136,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5176,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z2284 37),(R (R Z7527 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z666,Z4472,Z666,Z666⟩,⟨(R (R Z1495 u85 85) u89 89),Z5736,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2437,(R u120 Z3301 120)⟩,⟨⟨Z770,(R (R Z4748 u8 8) u72 72),Z770,Z770⟩,⟨(R u91 Z1592 91),Z6926,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2639,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3891,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z973 91),(R (R Z4891 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7376,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u120 (R Z2907 u88 88) 120)⟩,⟨⟨(R u10 Z480 10),Z4226,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5377 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2341,(R (R Z7658 u24 24) u88 88),Z2341,Z2341⟩,Z3192⟩,⟨⟨(R u10 Z683 10),Z4542,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1512,(R Z5780 u36 36),Z1512,Z1512⟩,(R u44 Z2454 44),Z3341⟩,⟨⟨(R Z799 u8 8),(R (R Z4777 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1656 u88 88),Z6986,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u120 Z2684 120),Z3645⟩⟩,⟨⟨⟨Z141,(R (R Z4006 u8 8) u72 72),Z141,Z141⟩,⟨Z1025,(R Z5014 u36 36),Z1025,Z1025⟩,⟨Z2117,(R (R Z7428 u24 24) u88 88),Z2117,Z2117⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z558 91),Z4322,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z5479,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,(R (R Z7696 u34 34) u98 98),Z2374,Z2374⟩,Z3219⟩,⟨⟨Z712,Z4612,Z712,Z712⟩,⟨Z1534,(R (R Z6738 u34 34) u98 98),Z1534,Z1534⟩,(R u57 Z2490 57),Z3413⟩,⟨⟨(R Z825 u72 72),(R (R Z4806 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1814 u103 103),Z7030,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u101 Z2734 101),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,(R (R Z4852 u8 8) u72 72),Z911,Z911⟩,⟨(R u101 Z1891 101),(R (R Z7134 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2806⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4067,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1102 21),Z5115,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2230 44),Z7485,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z639 u5 5),Z4416,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1427 91),Z5636,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,Z7803,Z2418,Z2418⟩,Z3280⟩,⟨⟨Z753,Z4722,Z753,Z753⟩,⟨(R u27 Z1558 27),(R (R Z6846 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2585,Z3509⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,(R (R Z4875 u8 8) u72 72),Z933,Z933⟩,⟨(R u37 Z1960 37),(R (R Z7335 u24 24) u88 88),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2847⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,⟨(R Z1147 u88 88),Z5201,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z2296 37),Z7560,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z671,Z4506,Z671,Z671⟩,⟨Z1500,(R Z5755 u36 36),Z1500,Z1500⟩,(R u44 Z2442 44),(R u120 Z3307 120)⟩,⟨⟨Z774,(R (R Z4756 u8 8) u72 72),Z774,Z774⟩,⟨Z1606,(R (R Z6936 u34 34) u98 98),Z1606,Z1606⟩,(R Z2645 u123 123),Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3980 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,Z4907,Z989,Z989⟩,⟨(R u120 Z2049 120),Z7391,(R u120 Z2049 120),(R u120 Z2049 120)⟩,(R u120 (R Z2911 u88 88) 120)⟩,⟨⟨(R u10 Z484 10),Z4260,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1329 u25 25),Z5401,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2350 u38 38),(R (R Z7674 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3198⟩,⟨⟨Z687,Z4550,Z687,Z687⟩,⟨Z1516,Z5794,Z1516,Z1516⟩,Z2465,Z3359⟩,⟨⟨(R Z803 u8 8),(R (R Z4783 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6996 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2688,Z3661⟩⟩,⟨⟨⟨Z175,(R (R Z4014 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1036 u88 88),Z5023,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7434 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 Z576 10),Z4334,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5491,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2379,(R (R Z7739 u34 34) u98 98),Z2379,Z2379⟩,Z3251⟩,⟨⟨(R Z719 u74 74),Z4640,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1538,(R (R Z6783 u34 34) u98 98),Z1538,Z1538⟩,(R u121 Z2525 121),Z3441⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4819 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1851,Z7071,Z1851,Z1851⟩,Z2762,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z920,(R (R (R Z4859 u8 8) u36 36) u72 72),Z920,Z920⟩,⟨(R u101 Z1899 101),Z7162,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2829 u56 56)⟩,⟨⟨(R Z296 u72 72),Z4096,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1112,Z5127,Z1112,Z1112⟩,⟨(R u44 Z2239 44),(R (R Z7506 u24 24) u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z645,(R Z4432 u36 36),Z645,Z645⟩,⟨Z1446,Z5661,Z1446,Z1446⟩,⟨Z2427,Z7834,Z2427,Z2427⟩,(R u120 Z3292 120)⟩,⟨⟨Z758,Z4730,Z758,Z758⟩,⟨(R u27 Z1566 27),Z6886,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2592 u98 98),Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),(R (R Z4881 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1970 37),(R (R Z7343 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z450 65),Z4168,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1163 21),Z5292,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7643 u24 24) u34 34) u88 88) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3158⟩,⟨⟨Z675,(R Z4516 u36 36),Z675,Z675⟩,⟨Z1504,(R Z5761 u36 36),Z1504,Z1504⟩,(R u44 Z2446 44),Z3313⟩,⟨⟨Z780,(R (R Z4760 u8 8) u72 72),Z780,Z780⟩,⟨Z1629,(R (R Z6949 u34 34) u98 98),Z1629,Z1629⟩,Z2651,Z3599⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3990 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,Z4980,Z1009,Z1009⟩,⟨(R u57 Z2083 57),Z7402,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z541 91),Z4280,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5443,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2355 u38 38),(R (R Z7680 u24 24) u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3203⟩,⟨⟨Z691,(R Z4568 u36 36),Z691,Z691⟩,⟨Z1521,Z5799,Z1521,Z1521⟩,Z2475,Z3376⟩,⟨⟨Z809,(R (R Z4794 u8 8) u72 72),Z809,Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7000 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2693,Z3668⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4022 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1041 u88 88),Z5029,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z2175 44),(R (R Z7445 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z596,Z4352,Z596,Z596⟩,⟨(R u27 Z1398 27),Z5508,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,(R (R Z7755 u34 34) u98 98),Z2388,Z2388⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z723 u74 74),Z4664,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1542,(R (R Z6820 u24 24) u88 88),Z1542,Z1542⟩,Z2548,Z3447⟩,⟨⟨Z883,(R (R Z4831 u8 8) u72 72),Z883,Z883⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R (R (R Z7108 u24 24) u34 34) u88 88) u98 98),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R Z2778 u38 38),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,(R (R Z4842 u8 8) u72 72),Z898,Z898⟩,⟨(R u37 Z1879 37),(R (R Z7115 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u120 Z2790 120)⟩,⟨⟨(R Z193 u72 72),(R (R Z4038 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5089,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7452 u34 34) u98 98),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z616 u108 108),Z4366,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1403 27),Z5599,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,(R (R Z7760 u34 34) u98 98),Z2404,Z2404⟩,Z3267⟩,⟨⟨Z728,Z4676,Z728,Z728⟩,⟨Z1547,(R (R Z6826 u24 24) u88 88),Z1547,Z1547⟩,(R Z2565 u34 34),Z3470⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R (R Z4866 u8 8) u36 36) u72 72),Z926,Z926⟩,⟨(R u101 Z1933 101),Z7301,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u120 Z2834 120)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4120,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1139,Z5147,Z1139,Z1139⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7522 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z657,Z4460,Z657,Z657⟩,⟨Z1477,Z5723,Z1477,Z1477⟩,(R Z2434 u103 103),(R u120 Z3298 120)⟩,⟨⟨Z765,(R (R Z4742 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1586 91),(R (R Z6920 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2626,Z3563⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3880,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z967 91),(R (R Z4887 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2011,(R (R Z7359 u34 34) u98 98),Z2011,Z2011⟩,(R u120 Z2897 120)⟩,⟨⟨(R u10 Z472 10),Z4204,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5366,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),(R (R (R (R Z7649 u24 24) u34 34) u88 88) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3178⟩,⟨⟨Z680,Z4528,Z680,Z680⟩,⟨Z1509,(R Z5771 u36 36),Z1509,Z1509⟩,Z2451,Z3326⟩,⟨⟨Z789,(R (R Z4767 u8 8) u72 72),Z789,Z789⟩,⟨Z1651,(R (R Z6978 u24 24) u88 88),Z1651,Z1651⟩,(R u120 Z2679 120),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4000 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u24 24),Z5003,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u121 Z2106 121),(R (R Z7423 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z554 91),Z4312,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5463,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2367,(R (R Z7693 u34 34) u98 98),Z2367,Z2367⟩,Z3208⟩,⟨⟨Z706,Z4592,Z706,Z706⟩,⟨Z1531,Z5850,Z1531,Z1531⟩,Z2485,Z3385⟩,⟨⟨Z819,(R (R (R Z4803 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨Z1799,Z7024,Z1799,Z1799⟩,(R u37 (R u21 Z2716 21) 37),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z906,(R (R (R Z4849 u8 8) u36 36) u72 72),Z906,Z906⟩,⟨(R u37 Z1885 37),(R (R Z7131 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u120 Z2794 120)⟩,⟨⟨Z247,(R (R Z4046 u8 8) u72 72),Z247,Z247⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨(R u44 Z2226 44),Z7476,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z2998⟩,⟨⟨Z628,Z4400,Z628,Z628⟩,⟨(R u91 Z1424 91),(R Z5608 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,(R (R Z7765 u34 34) u98 98),Z2412,Z2412⟩,Z3274⟩,⟨⟨Z747,Z4700,Z747,Z747⟩,⟨Z1552,(R (R Z6843 u34 34) u98 98),Z1552,Z1552⟩,Z2578,Z3493⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,(R (R Z4870 u8 8) u72 72),Z930,Z930⟩,⟨(R u101 Z1940 101),(R (R Z7332 u24 24) u88 88),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u120 Z2841 120)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4140,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5177,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z2285 37),(R (R Z7528 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z668,Z4480,Z668,Z668⟩,⟨(R Z1496 u89 89),Z5737,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2439,Z3302⟩,⟨⟨Z771,(R (R Z4752 u8 8) u72 72),Z771,Z771⟩,⟨(R u91 Z1596 91),Z6931,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2641 u123 123),Z3572⟩⟩,⟨⟨⟨Z88,(R (R Z3974 u8 8) u72 72),Z88,Z88⟩,⟨(R u91 Z977 91),(R (R Z4901 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7384,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u120 (R Z2908 u88 88) 120)⟩,⟨⟨(R u10 Z481 10),Z4246,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1199 u88 88),(R Z5379 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2342,(R (R Z7662 u24 24) u88 88),Z2342,Z2342⟩,Z3193⟩,⟨⟨(R u10 Z684 10),Z4544,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1513,Z5789,Z1513,Z1513⟩,Z2455,Z3351⟩,⟨⟨Z800,(R (R Z4778 u8 8) u72 72),Z800,Z800⟩,⟨(R Z1657 u88 88),(R (R Z6992 u34 34) u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u120 Z2685 120),Z3647⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4008 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1029,(R Z5018 u36 36),Z1029,Z1029⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7429 u24 24) u88 88),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z560,Z4324,Z560,Z560⟩,⟨(R u91 Z1387 91),Z5481,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2376,(R (R Z7735 u34 34) u98 98),Z2376,Z2376⟩,(R Z3234 u59 59)⟩,⟨⟨Z713,Z4616,Z713,Z713⟩,⟨Z1535,(R (R Z6767 u24 24) u88 88),Z1535,Z1535⟩,(R u57 Z2497 57),Z3415⟩,⟨⟨(R Z827 u72 72),(R (R Z4810 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1815,Z7053,Z1815,Z1815⟩,(R u101 Z2738 101),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3814,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,(R (R Z4856 u8 8) u72 72),Z913,Z913⟩,⟨(R u101 Z1892 101),(R (R Z7135 u34 34) u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2817⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4080,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1103 21),Z5116,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 Z2233 44),(R (R Z7501 u24 24) u88 88),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R Z640 u5 5),Z4418,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1428 91),Z5654,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,Z7805,Z2420,Z2420⟩,Z3283⟩,⟨⟨Z754,Z4724,Z754,Z754⟩,⟨(R u27 Z1560 27),Z6862,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2588 u98 98),Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z934,(R (R Z4876 u8 8) u72 72),Z934,Z934⟩,⟨(R u37 Z1961 37),(R (R Z7337 u24 24) u88 88),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2858 u103 103)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4154,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1148,Z5261,Z1148,Z1148⟩,⟨(R u101 Z2304 101),(R (R (R (R Z7633 u24 24) u34 34) u88 88) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z672 10),Z4508,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1501,(R Z5758 u36 36),Z1501,Z1501⟩,Z2443,(R u120 Z3308 120)⟩,⟨⟨Z776,(R (R Z4757 u8 8) u72 72),Z776,Z776⟩,⟨Z1622,Z6940,Z1622,Z1622⟩,(R Z2646 u123 123),Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3982 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z4912,Z992,Z992⟩,⟨(R u120 Z2051 120),Z7394,(R u120 Z2051 120),(R u120 Z2051 120)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u10 Z485 10),Z4264,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1344,Z5431,Z1344,Z1344⟩,⟨(R Z2351 u38 38),(R (R Z7675 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3200⟩,⟨⟨(R u10 Z688 10),Z4552,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1517,Z5795,Z1517,Z1517⟩,Z2469,Z3372⟩,⟨⟨Z804,(R (R (R Z4789 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6997 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u120 Z2690 120),Z3663⟩⟩,⟨⟨⟨Z176,(R (R Z4016 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1037 u88 88),Z5026,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2168 u74 74) u98 98),Z7438,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4342,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1394,Z5492,Z1394,Z1394⟩,⟨Z2380,(R (R Z7742 u34 34) u98 98),Z2380,Z2380⟩,Z3257⟩,⟨⟨(R Z720 u74 74),Z4652,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1539,(R (R Z6794 u24 24) u88 88),Z1539,Z1539⟩,(R u121 Z2529 121),Z3443⟩,⟨⟨(R u65 Z859 65),(R (R Z4826 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1854,(R (R Z7072 u34 34) u98 98),Z1854,Z1854⟩,Z2771,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R (R (R Z4860 u8 8) u36 36) u72 72),Z921,Z921⟩,⟨(R u101 Z1901 101),Z7166,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2830 u56 56)⟩,⟨⟨(R Z297 u72 72),Z4100,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1113,Z5136,Z1113,Z1113⟩,⟨(R u44 Z2242 44),(R (R Z7507 u24 24) u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z647,Z4436,Z647,Z647⟩,⟨Z1447,Z5674,Z1447,Z1447⟩,⟨(R Z2429 u103 103),Z7836,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3293⟩,⟨⟨Z759,Z4732,Z759,Z759⟩,⟨(R u27 Z1570 27),(R (R Z6889 u24 24) u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2593 u98 98),Z3521⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3874,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u27 Z945 27),(R (R Z4882 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1971 37),Z7347,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u120 Z2890 120)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4178,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u21 Z1164 21),Z5320,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2313 101),(R (R (R (R Z7644 u24 24) u34 34) u88 88) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3172⟩,⟨⟨(R u10 Z676 10),Z4520,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1505,(R Z5762 u36 36),Z1505,Z1505⟩,(R u44 Z2447 44),Z3317⟩,⟨⟨Z781,(R (R Z4761 u8 8) u72 72),Z781,Z781⟩,⟨Z1635,(R (R (R (R Z6972 u24 24) u34 34) u88 88) u98 98),Z1635,Z1635⟩,Z2656,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3992 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1010 u24 24),Z4988,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u121 Z2093 121),Z7405,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z544 91),Z4288,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1355 u89 89),Z5452,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2356,(R (R Z7688 u34 34) u98 98),Z2356,Z2356⟩,Z3204⟩,⟨⟨Z699,(R Z4572 u36 36),Z699,Z699⟩,⟨Z1527,Z5800,Z1527,Z1527⟩,Z2476,Z3378⟩,⟨⟨Z810,(R (R Z4796 u8 8) u72 72),Z810,Z810⟩,⟨Z1765,Z7011,Z1765,Z1765⟩,Z2697,Z3670⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4023 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1043 21),Z5033,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2207,(R (R Z7447 u34 34) u98 98),Z2207,Z2207⟩,(R u121 Z2975 121)⟩,⟨⟨Z608,Z4358,Z608,Z608⟩,⟨(R u27 Z1399 27),Z5552,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,(R (R Z7756 u34 34) u98 98),Z2389,Z2389⟩,(R Z3262 u123 123)⟩,⟨⟨Z724,Z4666,Z724,Z724⟩,⟨Z1543,(R (R Z6821 u24 24) u88 88),Z1543,Z1543⟩,Z2554,Z3449⟩,⟨⟨Z884,(R (R Z4836 u8 8) u72 72),Z884,Z884⟩,⟨(R Z1867 u98 98),(R (R Z7110 u24 24) u88 88),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u120 Z2780 120),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,(R (R Z4843 u8 8) u72 72),Z899,Z899⟩,⟨(R u37 Z1880 37),(R (R Z7116 u24 24) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u120 Z2791 120)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4040 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5090,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7455,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4368,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1421 91),Z5600,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,(R (R Z7761 u34 34) u98 98),Z2406,Z2406⟩,Z3268⟩,⟨⟨Z732,Z4684,Z732,Z732⟩,⟨Z1548,(R (R Z6829 u34 34) u98 98),Z1548,Z1548⟩,(R Z2567 u34 34),Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R (R (R Z4867 u8 8) u36 36) u72 72),Z927,Z927⟩,⟨(R u101 Z1934 101),Z7302,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u120 Z2836 120)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4128,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1140,Z5172,Z1140,Z1140⟩,⟨Z2276,(R (R Z7525 u34 34) u98 98),Z2276,Z2276⟩,(R u121 Z3132 121)⟩,⟨⟨Z660,Z4464,Z660,Z660⟩,⟨Z1483,Z5730,Z1483,Z1483⟩,Z2435,(R u120 Z3299 120)⟩,⟨⟨Z766,(R (R Z4743 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1590 91),Z6921,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2630,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z970 91),(R (R Z4888 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7360 u34 34) u98 98),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u120 Z2899 120)⟩,⟨⟨(R u10 Z475 10),Z4210,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5373 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2325,(R (R (R (R Z7650 u24 24) u34 34) u88 88) u98 98),Z2325,Z2325⟩,Z3180⟩,⟨⟨Z681,Z4532,Z681,Z681⟩,⟨Z1510,(R Z5774 u36 36),Z1510,Z1510⟩,(R u44 Z2452 44),Z3327⟩,⟨⟨Z796,(R (R Z4775 u8 8) u72 72),Z796,Z796⟩,⟨(R Z1653 u88 88),(R (R Z6979 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u120 Z2680 120),Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4002 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1015 u24 24),Z5010,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u121 Z2109 121),(R (R (R (R Z7424 u24 24) u34 34) u88 88) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u91 Z555 91),Z4316,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z5464 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,(R (R Z7694 u34 34) u98 98),Z2368,Z2368⟩,Z3210⟩,⟨⟨Z707,Z4596,Z707,Z707⟩,⟨Z1532,Z5851,Z1532,Z1532⟩,(R Z2486 u108 108),Z3390⟩,⟨⟨Z822,(R (R Z4804 u8 8) u72 72),Z822,Z822⟩,⟨Z1811,Z7025,Z1811,Z1811⟩,(R u101 Z2729 101),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3792,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,(R (R Z4850 u8 8) u72 72),Z909,Z909⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7132 u34 34) u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u120 Z2795 120)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4048 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1100 21),Z5107,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2227 44),Z7478,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3052⟩,⟨⟨Z634,Z4404,Z634,Z634⟩,⟨(R u91 Z1425 91),(R Z5610 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,(R (R Z7766 u34 34) u98 98),Z2414,Z2414⟩,Z3276⟩,⟨⟨Z751,Z4704,Z751,Z751⟩,⟨Z1553,(R (R Z6844 u34 34) u98 98),Z1553,Z1553⟩,Z2580,Z3496⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,(R (R Z4873 u8 8) u72 72),Z931,Z931⟩,⟨(R u101 Z1941 101),(R (R (R (R Z7333 u24 24) u34 34) u88 88) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2843⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4142,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5191,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),(R (R Z7529 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z669,Z4488,Z669,Z669⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5753 u36 36),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u44 Z2440 44),(R u120 Z3305 120)⟩,⟨⟨Z772,(R (R Z4753 u8 8) u72 72),Z772,Z772⟩,⟨(R u91 Z1597 91),(R (R Z6934 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2642 u123 123),Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3976 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),(R (R Z4902 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7385,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u120 (R Z2909 u88 88) 120)⟩,⟨⟨(R u10 Z482 10),Z4250,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u10 Z1319 10),Z5382,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2345,(R (R Z7663 u24 24) u88 88),Z2345,Z2345⟩,Z3194⟩,⟨⟨Z685,Z4546,Z685,Z685⟩,⟨Z1514,Z5790,Z1514,Z1514⟩,Z2463,Z3352⟩,⟨⟨(R Z801 u8 8),(R (R Z4781 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1658 u88 88),(R (R Z6993 u34 34) u98 98),(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R u120 Z2686 120),Z3649⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1031,Z5021,Z1031,Z1031⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7430 u24 24) u88 88),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨(R u91 Z1388 91),Z5488,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2377,(R (R Z7736 u34 34) u98 98),Z2377,Z2377⟩,Z3245⟩,⟨⟨Z717,Z4620,Z717,Z717⟩,⟨Z1536,(R (R Z6769 u34 34) u98 98),Z1536,Z1536⟩,(R u57 Z2499 57),Z3417⟩,⟨⟨(R Z828 u72 72),(R (R Z4814 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1817 u103 103),(R (R Z7056 u24 24) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2748 u85 85),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z914,(R (R Z4857 u8 8) u72 72),Z914,Z914⟩,⟨(R u101 Z1893 101),(R (R Z7136 u34 34) u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2824⟩,⟨⟨(R Z294 u72 72),Z4088,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1104 21),Z5124,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2235 44),(R (R (R (R Z7502 u24 24) u34 34) u88 88) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3100 u123 123)⟩,⟨⟨(R Z642 u5 5),Z4424,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1429 91),Z5655,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,Z7807,Z2421,Z2421⟩,(R Z3285 u56 56)⟩,⟨⟨Z755,Z4726,Z755,Z755⟩,⟨(R u27 Z1564 27),Z6873,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2590 u98 98),Z3515⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R Z4877 u8 8) u72 72),Z935,Z935⟩,⟨(R u37 Z1962 37),(R (R Z7338 u24 24) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u120 Z2886 120)⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1160 21),(R Z5268 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2307 101),(R (R Z7637 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z673,Z4510,Z673,Z673⟩,⟨Z1502,(R Z5759 u36 36),Z1502,Z1502⟩,Z2444,Z3309⟩,⟨⟨Z777,(R (R (R Z4758 u8 8) u36 36) u72 72),Z777,Z777⟩,⟨(R Z1627 u24 24),Z6941,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2647,Z3595⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3986 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1003,Z4943,Z1003,Z1003⟩,⟨(R u120 Z2054 120),(R (R Z7399 u24 24) u88 88),(R u120 Z2054 120),(R u120 Z2054 120)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z518 27),Z4272,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1348,Z5432,Z1348,Z1348⟩,⟨(R Z2353 u38 38),(R (R Z7677 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3201⟩,⟨⟨(R u10 Z689 10),(R Z4556 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1518,Z5796,Z1518,Z1518⟩,Z2470,Z3373⟩,⟨⟨Z806,(R (R Z4791 u8 8) u72 72),Z806,Z806⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6998 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u120 Z2691 120),Z3665⟩⟩,⟨⟨⟨Z182,(R (R Z4018 u8 8) u72 72),Z182,Z182⟩,⟨(R Z1038 u88 88),Z5027,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7439,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4344,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1395 27),Z5506,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,(R (R Z7747 u34 34) u98 98),Z2381,Z2381⟩,(R Z3258 u123 123)⟩,⟨⟨Z721,Z4656,Z721,Z721⟩,⟨Z1540,(R (R Z6796 u34 34) u98 98),Z1540,Z1540⟩,(R u121 Z2532 121),Z3445⟩,⟨⟨(R u65 Z866 65),(R (R Z4827 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1863,(R (R Z7083 u24 24) u88 88),Z1863,Z1863⟩,(R (R Z2776 u38 38) u56 56),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R (R Z4861 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨(R u101 Z1902 101),(R (R Z7295 u24 24) u88 88),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2831 u56 56)⟩,⟨⟨Z298,Z4112,Z298,Z298⟩,⟨Z1114,Z5141,Z1114,Z1114⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7509 u24 24) u88 88),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z648,Z4442,Z648,Z648⟩,⟨(R u21 Z1455 21),Z5677,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R Z2430 u103 103),Z3294⟩,⟨⟨Z760,(R (R Z4733 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1580 91),(R (R Z6891 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2594,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z947 27),(R (R Z4883 u8 8) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1972 37),(R (R Z7356 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u120 Z2891 120)⟩,⟨⟨(R u10 Z460 10),Z4180,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1173 u24 24),(R Z5330 u36 36),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z2316 101),(R (R (R (R Z7646 u24 24) u34 34) u88 88) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3173⟩,⟨⟨(R u10 Z677 10),Z4524,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1506,(R Z5765 u36 36),Z1506,Z1506⟩,(R u44 Z2448 44),Z3319⟩,⟨⟨Z783,(R (R Z4762 u8 8) u72 72),Z783,Z783⟩,⟨Z1642,(R (R Z6973 u24 24) u88 88),Z1642,Z1642⟩,Z2662,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3994 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1011 u24 24),Z4991,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u121 Z2096 121),Z7408,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z546 91),Z4296,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5457,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2359,(R (R Z7689 u34 34) u98 98),Z2359,Z2359⟩,Z3205⟩,⟨⟨Z700,(R Z4580 u36 36),Z700,Z700⟩,⟨Z1528,Z5805,Z1528,Z1528⟩,Z2477,Z3380⟩,⟨⟨Z813,(R (R Z4800 u8 8) u72 72),Z813,Z813⟩,⟨(R Z1786 u36 36),Z7013,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2700,Z3689⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4024 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1044 21),Z5039,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2211,(R (R Z7449 u34 34) u98 98),Z2211,Z2211⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4360,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1400 27),Z5587,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,(R (R Z7757 u34 34) u98 98),Z2392,Z2392⟩,(R Z3263 u123 123)⟩,⟨⟨Z725,Z4668,Z725,Z725⟩,⟨Z1544,(R (R Z6823 u24 24) u88 88),Z1544,Z1544⟩,Z2559,Z3463⟩,⟨⟨Z887,(R (R Z4838 u8 8) u72 72),Z887,Z887⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7112 u24 24) u88 88),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u120 Z2781 120),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z901,(R (R Z4846 u8 8) u72 72),Z901,Z901⟩,⟨(R u37 Z1882 37),(R (R Z7118 u34 34) u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u120 Z2792 120)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4042 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5091,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7458,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2981 121)⟩,⟨⟨Z618,Z4372,Z618,Z618⟩,⟨(R u91 Z1422 91),Z5601,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,(R (R Z7762 u34 34) u98 98),Z2407,Z2407⟩,Z3270⟩,⟨⟨Z733,Z4688,Z733,Z733⟩,⟨Z1549,(R (R Z6840 u34 34) u98 98),Z1549,Z1549⟩,Z2568,Z3475⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,(R (R Z4868 u8 8) u72 72),Z928,Z928⟩,⟨(R u101 Z1935 101),(R (R Z7308 u24 24) u88 88),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u120 Z2837 120)⟩,⟨⟨(R Z326 u5 5),Z4130,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1141,Z5175,Z1141,Z1141⟩,⟨(R u37 Z2278 37),(R (R Z7526 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z665,Z4468,Z665,Z665⟩,⟨(R (R Z1494 u85 85) u89 89),Z5735,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u44 Z2436 44),Z3300⟩,⟨⟨Z768,(R (R Z4744 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1591 91),(R (R Z6922 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2632,Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3888,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z971 91),(R (R Z4889 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7361 u34 34) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u120 Z2902 120)⟩,⟨⟨(R u10 Z478 10),Z4220,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5376 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2329,(R (R (R (R Z7651 u24 24) u34 34) u88 88) u98 98),Z2329,Z2329⟩,Z3181⟩,⟨⟨(R u10 Z682 10),Z4536,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1511,(R Z5776 u36 36),Z1511,Z1511⟩,(R u44 Z2453 44),Z3339⟩,⟨⟨(R Z798 u8 8),(R (R Z4776 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1654 u88 88),(R (R Z6982 u34 34) u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2683,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4004 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,(R Z5013 u36 36),Z1018,Z1018⟩,⟨Z2112,(R (R Z7426 u24 24) u88 88),Z2112,Z2112⟩,Z2946⟩,⟨⟨(R u91 Z557 91),Z4320,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R Z5466 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,(R (R Z7695 u34 34) u98 98),Z2371,Z2371⟩,Z3211⟩,⟨⟨Z711,Z4600,Z711,Z711⟩,⟨Z1533,Z5852,Z1533,Z1533⟩,(R Z2487 u108 108),Z3412⟩,⟨⟨(R Z824 u72 72),(R (R Z4805 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1813 u103 103),Z7026,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u101 Z2732 101),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R (R Z4851 u8 8) u72 72),Z910,Z910⟩,⟨(R u101 Z1890 101),(R (R Z7133 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2804⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4060,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1101 21),Z5108,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2229 44),Z7482,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z637,Z4412,Z637,Z637⟩,⟨(R u91 Z1426 91),Z5617,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,(R (R Z7768 u34 34) u98 98),Z2415,Z2415⟩,Z3277⟩,⟨⟨Z752,Z4708,Z752,Z752⟩,⟨(R u27 Z1554 27),(R (R Z6845 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2582,Z3508⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R (R Z4874 u8 8) u72 72),Z932,Z932⟩,⟨(R u37 Z1959 37),(R (R Z7334 u24 24) u88 88),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2845⟩,⟨⟨(R Z352 u103 103),Z4146,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5199,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z2294 37),(R (R Z7530 u34 34) u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z670,Z4504,Z670,Z670⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5754 u36 36),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u44 Z2441 44),Z3306⟩,⟨⟨Z773,(R (R Z4755 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1598 91),Z6935,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2644 u123 123),Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3978 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,(R (R Z4903 u8 8) u72 72),Z985,Z985⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7387,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u120 (R Z2910 u88 88) 120)⟩,⟨⟨(R u10 Z483 10),Z4256,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u10 Z1324 10),Z5400,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2348,(R (R Z7673 u24 24) u88 88),Z2348,Z2348⟩,Z3196⟩,⟨⟨Z686,Z4548,Z686,Z686⟩,⟨Z1515,Z5793,Z1515,Z1515⟩,Z2464,Z3353⟩,⟨⟨(R Z802 u8 8),(R (R Z4782 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1659,(R (R Z6995 u34 34) u98 98),Z1659,Z1659⟩,Z2687,Z3651⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1035,Z5022,Z1035,Z1035⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7432 u24 24) u88 88),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u10 Z567 10),(R Z4332 u36 36),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1390 91),Z5489,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2378,(R (R Z7738 u34 34) u98 98),Z2378,Z2378⟩,Z3247⟩,⟨⟨(R Z718 u74 74),Z4624,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1537,Z6778,Z1537,Z1537⟩,(R u121 Z2516 121),Z3420⟩,⟨⟨(R Z829 u72 72),(R (R Z4817 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1850,(R (R Z7070 u24 24) u88 88),Z1850,Z1850⟩,Z2753,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z918,(R (R Z4858 u8 8) u72 72),Z918,Z918⟩,⟨(R u101 Z1898 101),Z7151,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2827 u56 56)⟩,⟨⟨(R Z295 u72 72),Z4092,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 Z1105 21),Z5125,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2236 44),(R (R Z7504 u24 24) u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R Z643 u5 5),Z4428,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1430 91),Z5656,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,Z7811,Z2424,Z2424⟩,Z3291⟩,⟨⟨Z757,Z4728,Z757,Z757⟩,⟨(R u27 Z1565 27),Z6877,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2591 u98 98),Z3517⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z936,(R (R Z4880 u8 8) u72 72),Z936,Z936⟩,⟨(R u37 Z1969 37),(R (R Z7339 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1162 21),Z5282,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z2310 101),(R (R Z7640 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3155⟩,⟨⟨Z674,Z4512,Z674,Z674⟩,⟨Z1503,(R Z5760 u36 36),Z1503,Z1503⟩,Z2445,(R u120 Z3310 120)⟩,⟨⟨Z778,(R (R Z4759 u8 8) u72 72),Z778,Z778⟩,⟨(R Z1628 u24 24),(R (R Z6947 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2649,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3988 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z4972,Z1005,Z1005⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R Z7401 u34 34) u98 98),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u27 Z531 27),(R Z4276 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1351,Z5441,Z1351,Z1351⟩,⟨(R Z2354 u38 38),(R (R Z7678 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3202⟩,⟨⟨(R u10 Z690 10),(R Z4560 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1520,Z5797,Z1520,Z1520⟩,Z2471,Z3375⟩,⟨⟨Z807,(R (R Z4793 u8 8) u72 72),Z807,Z807⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6999 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u120 Z2692 120),Z3666⟩⟩,⟨⟨⟨Z187,(R (R Z4020 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1040 u88 88),Z5028,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2170,(R (R Z7444 u34 34) u98 98),Z2170,Z2170⟩,(R u121 Z2973 121)⟩,⟨⟨(R u44 Z583 44),Z4348,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1396 27),Z5507,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,(R (R Z7754 u34 34) u98 98),Z2382,Z2382⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z722 u74 74),Z4662,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1541,(R (R (R (R Z6819 u24 24) u34 34) u88 88) u98 98),Z1541,Z1541⟩,Z2537,Z3446⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4830 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z7085 u34 34) u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R (R Z2777 u38 38) u56 56),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,(R (R (R Z4862 u8 8) u36 36) u72 72),Z923,Z923⟩,⟨(R u101 Z1903 101),Z7296,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2832⟩,⟨⟨Z300,Z4114,Z300,Z300⟩,⟨Z1115,Z5145,Z1115,Z1115⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7510 u24 24) u88 88),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z3111 57)⟩,⟨⟨Z651,Z4444,Z651,Z651⟩,⟨(R Z1470 u25 25),Z5691,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R Z2432 u103 103),(R u120 Z3295 120)⟩,⟨⟨Z761,(R (R Z4737 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1584 91),Z6895,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2600,Z3525⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3876,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u27 Z954 27),(R (R Z4884 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1973 37),(R (R Z7357 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u120 Z2893 120)⟩,⟨⟨(R u10 Z463 10),Z4182,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1193,Z5354,Z1193,Z1193⟩,⟨(R u101 Z2317 101),(R (R (R (R Z7647 u24 24) u34 34) u88 88) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3174⟩,⟨⟨(R u10 Z678 10),Z4526,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1507,(R Z5767 u36 36),Z1507,Z1507⟩,Z2449,Z3321⟩,⟨⟨Z784,(R (R Z4765 u8 8) u72 72),Z784,Z784⟩,⟨Z1644,(R (R Z6976 u24 24) u88 88),Z1644,Z1644⟩,Z2676,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3996 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1012 u24 24),Z4993,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u121 Z2100 121),Z7409,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z548 91),Z4304,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5461,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2362,(R (R Z7691 u34 34) u98 98),Z2362,Z2362⟩,Z3206⟩,⟨⟨Z701,(R Z4584 u36 36),Z701,Z701⟩,⟨Z1529,Z5820,Z1529,Z1529⟩,(R Z2482 u108 108),Z3382⟩,⟨⟨Z815,(R (R Z4801 u8 8) u72 72),Z815,Z815⟩,⟨(R Z1787 u36 36),Z7015,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u37 Z2703 37),Z3690⟩⟩,⟨⟨⟨Z191,(R (R Z4026 u8 8) u72 72),Z191,Z191⟩,⟨(R u21 Z1055 21),Z5055,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z2214,(R (R Z7450 u34 34) u98 98),Z2214,Z2214⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4362,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),Z5591,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R (R Z7758 u34 34) u98 98),Z2401,Z2401⟩,Z3264⟩,⟨⟨Z726,Z4670,Z726,Z726⟩,⟨Z1545,(R (R Z6824 u24 24) u88 88),Z1545,Z1545⟩,Z2563,Z3465⟩,⟨⟨Z894,(R (R (R Z4839 u8 8) u36 36) u72 72),Z894,Z894⟩,⟨(R Z1869 u108 108),(R (R Z7113 u24 24) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u120 Z2783 120),Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23694 ok23694)
