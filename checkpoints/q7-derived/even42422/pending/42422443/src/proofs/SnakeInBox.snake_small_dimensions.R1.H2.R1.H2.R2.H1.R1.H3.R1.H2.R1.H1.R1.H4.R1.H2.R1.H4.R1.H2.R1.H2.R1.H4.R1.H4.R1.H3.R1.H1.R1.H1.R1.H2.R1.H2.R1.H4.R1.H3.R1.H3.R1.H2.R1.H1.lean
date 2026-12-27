import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s46758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 57349) (lf 57349)) (node (lf 855771900802154638) (lf 13087146080) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916399599773) (lf 135803645329416) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 1062957271447273480) (lf 15504023779) (lf 15504023779))) (node (node (lf 9740205152082650513412) (lf 3490133) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154436131) (lf 11543904352) (lf 3154436131) (lf 3154436131)) (node (lf 565315) (lf 1062947927880466446) (lf 565315) (lf 565315)) (node (lf 62129722712165) (lf 7305577264003856629774) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1220629) (lf 107212988088350) (lf 1220629) (lf 1220629)) (node (lf 11879702671) (lf 810742501396086812) (lf 11879702671) (lf 11879702671)) (node (lf 1925259) (lf 792723697793630244) (lf 1925259) (lf 1925259)) (node (lf 16443547829) (lf 7305757411287486660628) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501156891) (lf 102266125246522) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023609) (lf 109962706419784) (lf 2023609) (lf 2023609)) (node (lf 16443416773) (lf 1062963869255565392) (lf 16443416773) (lf 16443416773)) (node (lf 3162371) (lf 7674692301558441803812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 139651063988336) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401632412) (lf 720652914179440652) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906676963) (lf 6051198665889813790732) (lf 15906676963) (lf 15906676963))) (node (node (lf 7526974222789667537028) (lf 3457383) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339370061833) (lf 98965711093812) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 1112503467102568468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114652879) (lf 7674566188674247294990) (lf 17114652879) (lf 17114652879))) (node (node (lf 117110136316053) (lf 9664815200) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 810733701276532764) (lf 106114751783081) (lf 106114751783081)) (node (lf 647239) (lf 846775148047990832) (lf 647239) (lf 647239)) (node (lf 8389615707) (lf 6493992588950267789338) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537051025429) (lf 878307492130979886) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543145) (lf 12013461512) (lf 4362543145) (lf 4362543145)) (node (lf 14363033800) (lf 738668406630367240) (lf 14363033800) (lf 14363033800)) (node (lf 3178765) (lf 8707755012281399296048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 811043) (lf 810733704497758236) (lf 811043) (lf 811043)) (node (lf 12819325103) (lf 891789696731340812) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 6493974566855176880140) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842263877932630150) (lf 3391859) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 163834346455074) (lf 9664659552) (lf 163834346455074) (lf 163834346455074)) (node (lf 44535120453701) (lf 1112496870435356698) (lf 44535120453701) (lf 44535120453701)) (node (lf 974931) (lf 8707709957593427836942) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 1026927927625547800) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 864785697058848798) (lf 417811) (lf 417811)) (node (lf 941365585509941392) (lf 882808889044140092) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436586065756268) (lf 8707745992987516633114) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 103914654638229) (lf 878307492936286266) (lf 103914654638229) (lf 103914654638229)) (node (lf 8254890043) (lf 98415820259336) (lf 8254890043) (lf 8254890043)) (node (lf 16846119067) (lf 720660604922314760) (lf 16846119067) (lf 16846119067)) (lf 3227925))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 86871083188254) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421873) (lf 806232303759261710) (lf 106115691421873) (lf 106115691421873)) (node (lf 15436906664) (lf 8707655913298387664908) (lf 15436906664) (lf 15436906664))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1062952877965025420) (lf 1026915283241828376) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876623) (lf 882793492458659872) (lf 876623) (lf 876623)) (node (lf 9224480056518695862450) (lf 6936696429023057936404) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715631349909) (lf 837756396606275614) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 864786797510000686) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 936856480001851443) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549869) (lf 7305757417884556427296) (lf 16980549869) (lf 16980549869))) (node (node (lf 2214846479) (lf 963880284506996808) (lf 2214846479) (lf 2214846479)) (node (lf 68723570860085) (lf 98418102239240) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510272543) (lf 846766893925957640) (lf 6510272543) (lf 6510272543)) (lf 3178785)))) (node (node (node (node (lf 155655) (lf 3326251) (lf 155655) (lf 155655)) (node (lf 53328528793629) (lf 125353654616164) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557138589) (lf 135805524606984) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 5460875833932270125068) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 11342766215) (lf 138550009004156) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 806232304161914900) (lf 1614019) (lf 1614019)) (node (lf 1639378441600868458) (lf 6051225688587089690638) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 46732801122323) (lf 107214061830190) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 94568469757980) (lf 1450033) (lf 1450033)) (node (lf 15906513101) (lf 846775147242684452) (lf 15906513101) (lf 15906513101)) (node (lf 991351) (lf 7674728321559367811092) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 109964250415176) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 11543707760) (lf 1564839) (lf 1564839)) (node (lf 5839151175) (lf 693631310173929480) (lf 5839151175) (lf 5839151175)) (node (lf 3293443) (lf 8707745998485074772004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 106113677893785) (lf 756688309945958424) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 738667312688955404) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 7305577262904345001996) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 10920724719606218129416) (lf 1026922979286351930) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 98531217821735768226848834) (lf 1112518860265586708) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139653682086062) (lf 7231862345302922264590) (lf 139653682086062) (lf 139653682086062))) (node (node (lf 7822230220957885309074) (lf 126456924602470) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318390276241) (lf 837755299040804892) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712335) (lf 882802291974373424) (lf 1712335) (lf 1712335)) (node (lf 8255266875) (lf 8707601877799440515098) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537319477261) (lf 878304193998700596) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 98416626425882) (lf 8120639529) (lf 8120639529)) (node (lf 14362935448) (lf 891790796242665480) (lf 14362935448) (lf 14362935448)) (node (lf 3293453) (lf 8707746011679214305340) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 954848892573876252) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 936825693676134412) (lf 17114325167) (lf 17114325167)) (node (lf 1892579) (lf 7674566187574735667212) (lf 1892579) (lf 1892579))) (node (node (lf 97316511015053) (lf 3539315) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318390243469) (lf 138548129792112) (lf 97318390243469) (lf 97318390243469)) (node (lf 1477224663142154248) (lf 936833392875012122) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 111830139851395718072385586) (lf 7674737325460087685134) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 878294296783290396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 6862999530218191224862) (lf 1466515) (lf 1466515)) (node (lf 114912656949392) (lf 936852081955274803) (lf 114912656949392) (lf 114912656949392)) (node (lf 1711436585663037500) (lf 6493992592248802672672) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12684894365) (lf 1026927929907249210) (lf 12684894365) (lf 12684894365)) (node (lf 94905178124558541550665754) (lf 135799618306056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980287645) (lf 882790193923571720) (lf 16980287645) (lf 16980287645)) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3260747) (lf 10134610055) (lf 10134610055)) (node (lf 99517413499013) (lf 783718703803252776) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575585) (lf 792711603165724686) (lf 12953575585) (lf 12953575585)) (node (lf 1925227) (lf 8707709956493916209164) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 774706007795548188) (lf 3288719399) (lf 3288719399)) (node (lf 1679555) (lf 891800691847618592) (lf 1679555) (lf 1679555)) (node (lf 8121131093) (lf 8707583860102396117012) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635278484) (lf 1026907585788018718) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759956) (lf 900818893063913524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531287650685190164) (lf 1062957276212330564) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2089087) (lf 7674728328156437577760) (lf 2089087) (lf 2089087))) (node (node (lf 4228112399) (lf 109964249923656) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810909) (lf 135802302988296) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107619359) (lf 1062939679260966920) (lf 6107619359) (lf 6107619359)) (lf 3178789)))) (node (node (node (node (lf 548899) (lf 3211569) (lf 548899) (lf 548899)) (node (lf 53328528777241) (lf 1135032459752079460) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472861) (lf 1112467182681440268) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328745918533) (lf 6493893502061884063756) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 147336437276676) (lf 3375461) (lf 147336437276676) (lf 147336437276676)) (node (lf 15503581351) (lf 864786795630952494) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 846758097833058324) (lf 1613893) (lf 1613893)) (node (lf 1135037413930598604) (lf 7305604285601620901902) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801187861) (lf 102264245608506) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 1135001674567352348) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758931085) (lf 1112496871106445348) (lf 13758931085) (lf 13758931085)) (node (lf 2089207) (lf 8707800032884510294036) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539944263818) (lf 125357413204068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023591) (lf 7822284277342989189172) (lf 2023591) (lf 2023591)) (node (lf 14430134423) (lf 846753699786227720) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 7231970450385677025328) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 864779649745649816) (lf 837753103238774808) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4228341791) (lf 792710508217499660) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 6051225687487578062860) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 3342701) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879653541) (lf 105562780926016) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768159698950) (lf 1112477079225761818) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722499121) (lf 6936768483318561112078) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677910035) (lf 13087408248) (lf 1677910035) (lf 1677910035)) (node (lf 797232803100295312) (lf 8412580074508629049372) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1695887) (lf 936845484885434416) (lf 1695887) (lf 1695887)) (node (lf 16980598971) (lf 7674638252865355120666) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805813403) (lf 107214464090164) (lf 10805813403) (lf 10805813403)) (node (lf 12416622745) (lf 107764152983620) (lf 12416622745) (lf 12416622745)) (node (lf 1007707) (lf 720657306387382280) (lf 1007707) (lf 1007707)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 55528894308389) (lf 1144000076923781148) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 1062947927746248716) (lf 35738356162593) (lf 35738356162593)) (node (lf 15503777959) (lf 7231862344203410636812) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559503) (lf 3252619) (lf 114910844559503) (lf 114910844559503)) (node (lf 130304007577741) (lf 6641530511643681980440) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399367) (lf 806234503990509600) (lf 14027399367) (lf 14027399367)) (node (lf 2007251) (lf 6051225691885624573972) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768329) (lf 878307490923020316) (lf 18143619768329) (lf 18143619768329)) (node (lf 64325255864357) (lf 900814494748966952) (lf 64325255864357) (lf 64325255864357)) (node (lf 6107619411) (lf 1062952873400696883) (lf 6107619411) (lf 6107619411)) (node (lf 16980599021) (lf 7674584212968361459744) (lf 16980599021) (lf 16980599021))) (node (node (lf 12684861581) (lf 900827140743299136) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150620029082) (lf 98417028366344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553096568988) (lf 738678302235164680) (lf 138553096568988) (lf 138553096568988)) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 900812294115098664) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557105825) (lf 846775145766289422) (lf 106115557105825) (lf 106115557105825)) (node (lf 876643) (lf 7674737324360576057356) (lf 876643) (lf 876643))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34637904994319) (lf 711654509474201628) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695939) (lf 936836688792412192) (lf 1695939) (lf 1695939)) (node (lf 7852564565) (lf 7674584206371291693076) (lf 7852564565) (lf 7852564565))) (node (node (lf 50029859676187) (lf 878297596123529256) (lf 50029859676187) (lf 50029859676187)) (node (lf 466967) (lf 98967590207540) (lf 466967) (lf 466967)) (node (lf 14295916741) (lf 936857582130823238) (lf 14295916741) (lf 14295916741)) (node (lf 2089151) (lf 8707800039481580060704) (lf 2089151) (lf 2089151))) (node (node (lf 88521357582479) (lf 116561319559252) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900734477227950108) (lf 135802839924744) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12913288357932333383710) (lf 936845484885409800) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652056) (lf 126456924405862) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905906333) (lf 806229005090111500) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604257418382426180) (lf 7674485122781442850828) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 86321394720901) (lf 3539301) (lf 86321394720901) (lf 86321394720901)) (node (lf 26940786663433) (lf 837768496401563700) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910645915652) (lf 1112496870032703508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298226494919463764140) (lf 6493974567954688507918) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840614172431630340) (lf 109960827592776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1369155863667154984) (lf 783712103512260636) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1695823) (lf 936838890433151012) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583224) (lf 7231844337501482516506) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 18143888236565) (lf 13087637624) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543157) (lf 864793389479493690) (lf 4362543157) (lf 4362543157)) (node (lf 14430150857) (lf 1062926485121237000) (lf 14430150857) (lf 14430150857)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3277117) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 1134990678645768216) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 882782497342382092) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 7305604284502109274124) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959808035) (lf 1026930675867746376) (lf 3959808035) (lf 3959808035)) (node (lf 8486430125394151096454) (lf 1112485875318915098) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792527724592) (lf 8707655914397899292686) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 84023517438318590189256710) (lf 878300893584719896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 85769423945756) (lf 1466419) (lf 1466419)) (node (lf 1513271052884099144) (lf 1062947930162167856) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16846250171) (lf 7674692296060883664922) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 107214464221236) (lf 103914386186381) (lf 103914386186381)) (node (lf 864792845361676440) (lf 98415686025224) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1794259) (lf 882786895388639240) (lf 1794259) (lf 1794259)) (lf 3358995))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 810734804009386014) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779568176) (lf 693632411363393550) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504023721) (lf 6936768482219049484300) (lf 15504023721) (lf 15504023721))) (node (node (lf 114910844690577) (lf 3449251) (lf 114910844690577) (lf 114910844690577)) (node (lf 130304812884109) (lf 8412471985918548705304) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646789) (lf 792721503333777440) (lf 1646789) (lf 1646789)) (node (lf 2056419) (lf 7674539170375017906196) (lf 2056419) (lf 2056419))) (node (node (lf 10330428900450345598996) (lf 1026906486276390940) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568007182266614972436) (lf 810740299420041256) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 891820483057057843) (lf 14698602707) (lf 14698602707)) (node (lf 16980549821) (lf 7305703374689027883040) (lf 16980549821) (lf 16980549821))) (node (node (lf 34636831121435) (lf 1026927930309902400) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738222026805) (lf 98417296834568) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510305367) (lf 891800691847462920) (lf 6510305367) (lf 6510305367)) (lf 3244315))) (node (node (node (lf 40134925950983) (lf 3342673) (lf 40134925950983) (lf 40134925950983)) (node (lf 8412526040113757855876) (lf 98967590404148) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953526449) (lf 891811142040076302) (lf 12953526449) (lf 12953526449)) (node (lf 16846266603) (lf 6051198666989325418510) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 85771571191836) (lf 10403111059) (lf 10403111059)) (node (lf 97318524477583) (lf 7084306414808068325404) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794243) (lf 1062937480237834272) (lf 1794243) (lf 1794243)) (node (lf 16980549861) (lf 7305703368091958116372) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738740763) (lf 107213658914856) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515699) (lf 102266125025338) (lf 1515699) (lf 1515699)) (node (lf 1745045) (lf 1062958371697426502) (lf 1745045) (lf 1745045)) (node (lf 17047716032) (lf 7674638258362913259556) (lf 17047716032) (lf 17047716032))) (node (node (lf 7010483411371519295630) (lf 1144031966183538774) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187741) (lf 135802974158856) (lf 106115557187741) (lf 106115557187741)) (node (lf 1859683) (lf 936852081955274760) (lf 1859683) (lf 1859683)) (lf 3424553))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (node (lf 855771350710796430) (lf 13087211616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021037) (lf 129749620252680) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772459235) (lf 936857579513495560) (lf 15772459235) (lf 15772459235))) (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6912598055) (lf 125355869470820) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 1112518859862933518) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 7674512145478718750734) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 29138736029715) (lf 92368640958504) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745419407) (lf 837764099160358940) (lf 11745419407) (lf 11745419407)) (node (lf 8634058124478226382986) (lf 806241101328810020) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16443416757) (lf 7674692292762348781588) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426366930962) (lf 102266124656698) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564851) (lf 116559776186452) (lf 1564851) (lf 1564851)) (node (lf 14295802005) (lf 1112518864292118608) (lf 14295802005) (lf 14295802005)) (node (lf 3195139) (lf 8707709969688055742500) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 88521357598865) (lf 138551552344184) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298010295745849426076) (lf 1112477078286237708) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789637) (lf 6493920523659648335884) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046280383705464964) (lf 3506535) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10920724719606218145828) (lf 98965711159348) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670170696942895236) (lf 1062930883168067604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114652847) (lf 8707583856803861233678) (lf 17114652847) (lf 17114652847))) (node (node (lf 117110136348821) (lf 13087408224) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524493969) (lf 8412526031313100505116) (lf 97318524493969) (lf 97318524493969)) (node (lf 5302181903) (lf 846773494955343920) (lf 5302181903) (lf 5302181903)) (node (lf 8389615675) (lf 6936714446720102334490) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 900827139535339566) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543129) (lf 135799081689100) (lf 4362543129) (lf 4362543129)) (node (lf 117661972889752) (lf 792711602964119560) (lf 117661972889752) (lf 117661972889752)) (node (lf 3195149) (lf 8707800048277673082928) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 837755302262030364) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 891811141905858572) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 6936696424625011425292) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574581174410) (lf 3424627) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 163834346553390) (lf 138548129792096) (lf 163834346553390) (lf 163834346553390)) (node (lf 40136939708425) (lf 891811142845382682) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007715) (lf 7305793436785970806798) (lf 1007715) (lf 1007715))) (node (node (lf 10671546503) (lf 107212585173016) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 900814494077878302) (lf 1482931) (lf 1482931)) (node (lf 941365585509941392) (lf 1112496872717058108) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14020088513050675347516) (lf 7674737332057157451802) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805813397) (lf 900827140340645946) (lf 10805813397) (lf 10805813397)) (node (lf 4228341787) (lf 78073311641608) (lf 4228341787) (lf 4228341787)) (node (lf 14698586269) (lf 738675003700232200) (lf 14698586269) (lf 14698586269)) (lf 3277077))) (node (node (node (lf 4764852231) (lf 3162443) (lf 4764852231) (lf 4764852231)) (node (lf 95119098552453) (lf 86871083253790) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575613) (lf 1112477078420455438) (lf 12953575613) (lf 12953575613)) (node (lf 126459139653800) (lf 7231970430594467725324) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 936845490254913678) (lf 3219847) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1062952877763625100) (lf 94568201453592) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 876635) (lf 882803943993278496) (lf 876635) (lf 876635)) (node (lf 2007157) (lf 7231844334202947633172) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 900827138461597726) (lf 10805780629) (lf 10805780629)) (node (lf 134702322458773) (lf 95669055258670) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 936856486645727300) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664527037) (lf 7674692299359418548256) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 17044242358287) (lf 109964249792584) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 96765009592328) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620431) (lf 882795691481792520) (lf 8523620431) (lf 8523620431)) (lf 3211553)))) (node (node (node (node (lf 286727) (lf 3440943) (lf 286727) (lf 286727)) (node (lf 35736342749209) (lf 125357412712548) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 639588116323221516) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 5682236762817187397644) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3440993) (lf 1171595) (lf 1171595)) (node (lf 15503532199) (lf 139649520631934) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 806234503185203220) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 6493947546356924235790) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 29139004497941) (lf 98965710725172) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 1026915283510263836) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432077) (lf 882795691481915428) (lf 14027432077) (lf 14027432077)) (node (lf 1040503) (lf 8707745989688981749780) (lf 1040503) (lf 1040503))) (node (node (lf 102815008776339) (lf 116561320181844) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564823) (lf 139649520484464) (lf 1564823) (lf 1564823)) (node (lf 5839052823) (lf 720652908340805640) (lf 5839052823) (lf 5839052823)) (node (lf 3318163) (lf 7674737337554715590692) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 94568201715736) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592303) (lf 1112479277309526028) (lf 4362592303) (lf 4362592303)) (node (lf 125909316706469) (lf 7674512144379207122956) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1216014782356905990) (lf 3244397) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11342766245) (lf 1135009370343440442) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 720660606197432346) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128658297176238) (lf 7305649321597894688782) (lf 128658297176238) (lf 128658297176238))) (node (node (lf 7822230218758660702340) (lf 9664815216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766673) (lf 7379562406379015110684) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448463) (lf 1112496871911751728) (lf 14027448463) (lf 14027448463)) (node (lf 17114833147) (lf 6936768489915630878746) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537050976269) (lf 878307492533633076) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639513) (lf 98417029079072) (lf 8120639513) (lf 8120639513)) (node (lf 14228717720) (lf 936826793187459080) (lf 14228717720) (lf 14228717720)) (node (lf 3326221) (lf 7674737350748855124028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 29139809902627) (lf 85771571429404) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325151) (lf 936847138179645452) (lf 17114325151) (lf 17114325151)) (node (lf 15504007367) (lf 8707583855704349605900) (lf 15504007367) (lf 15504007367))) (node (node (lf 114908697059469) (lf 3195253) (lf 114908697059469) (lf 114908697059469)) (node (lf 130304007577765) (lf 139647641436272) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 1112503467505221658) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 8707754993589701623822) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 94568469520412) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 837756398552432670) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 936852088599216188) (lf 5839167571) (lf 5839167571)) (node (lf 16980599021) (lf 6936714450018637217824) (lf 16980599021) (lf 16980599021))) (node (node (lf 103914386137229) (lf 1035935129162006586) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393243) (lf 98416625664008) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980222109) (lf 891797393312530440) (lf 16980222109) (lf 16980222109)) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 810740301567524904) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 806241099852414990) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742819) (lf 7305793435686459179020) (lf 7315742819) (lf 7315742819))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 6420178592157042720796) (lf 4228259887) (lf 4228259887)) (node (lf 1794253) (lf 891811143248035872) (lf 1794253) (lf 1794253)) (node (lf 8121131061) (lf 6936714443421567451156) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 107212987826206) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 98967590010932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1745107) (lf 1112518863486812228) (lf 1745107) (lf 1745107)) (node (lf 1720444884832141374) (lf 8707745996286051516448) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88521357615255) (lf 109964249989192) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658630518499585720348) (lf 107756703342600) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 5839118367) (lf 846773490995822600) (lf 5839118367) (lf 5839118367)) (lf 3195173)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260721) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53330676293661) (lf 1135032463510175844) (lf 53330676293661) (lf 53330676293661)) (node (lf 103915996946589) (lf 806225706555179020) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918501) (lf 6936615359831718608908) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 17985282052) (lf 3391845) (lf 17985282052) (lf 17985282052)) (node (lf 8486285992611741450374) (lf 1026916382216585262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 846775146168942612) (lf 55531042054213) (lf 55531042054213)) (node (lf 1135037413930598572) (lf 7674539167076483022862) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83417800140907063963435012) (lf 107214867136570) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369129474381430824) (lf 1144008873822109724) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1941709) (lf 891811143516471332) (lf 1941709) (lf 1941709)) (node (lf 2023655) (lf 6051252716781923729434) (lf 2023655) (lf 2023655))) (node (node (lf 8043618171440365453450) (lf 126456924831846) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023575) (lf 864790090944610356) (lf 2023575) (lf 2023575)) (node (lf 14430036119) (lf 882782497342062600) (lf 14430036119) (lf 14430036119)) (node (lf 3383707) (lf 7305757426680649449520) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 864779649745649808) (lf 83572548173848) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8523341883) (lf 1112485874379390988) (lf 8523341883) (lf 8523341883)) (node (lf 16443547845) (lf 6493947545257412608012) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387271) (lf 3285391) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416524453) (lf 1135012668878323776) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 806234503587856410) (lf 127008023060679) (lf 127008023060679)) (node (lf 202317723697232) (lf 7231916388498450808846) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 2080579607) (lf 138551552508028) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544912) (lf 864776897878818844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 936847140595564592) (lf 1712209) (lf 1712209)) (node (lf 17114816747) (lf 8707655920994969059354) (lf 17114816747) (lf 17114816747))) (node (node (lf 86322065875085) (lf 1026919680415924276) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526441) (lf 108863664611398) (lf 12953526441) (lf 12953526441)) (node (lf 745499) (lf 738671705165299720) (lf 745499) (lf 745499)) (node (lf 3260687) (lf 8707755023276515573828) (lf 3260687) (lf 3260687)))) (node (node (node (lf 882795696851353733) (lf 3293509) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 10773132748219717271556) (lf 756691608480841758) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 35738221944865) (lf 1112518859728715788) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504007367) (lf 7305649320498383061004) (lf 15504007367) (lf 15504007367))) (node (node (lf 97317584773261) (lf 3375481) (lf 97317584773261) (lf 97317584773261)) (node (lf 103915460010125) (lf 7084252369413516525592) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646791) (lf 1112479278651703328) (lf 1646791) (lf 1646791)) (node (lf 2007219) (lf 6493947549655459119124) (lf 2007219) (lf 2007219))) (node (node (lf 18143619751945) (lf 900805696709787676) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661720085) (lf 94569275064360) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151123) (lf 1062952878165819452) (lf 5839151123) (lf 5839151123)) (node (lf 139105067180221) (lf 8707601881097975398432) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6936696433977169445004) (lf 954870336271843392) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1126003273486450842) (lf 87968916439048) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138553096503452) (lf 792721498568917000) (lf 138553096503452) (lf 138553096503452)) (lf 3522841))) (node (node (node (lf 891803995751956615) (lf 3244369) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8412490009117514285188) (lf 1026913083681701928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559217) (lf 882783596854009870) (lf 12953559217) (lf 12953559217)) (node (lf 1007723) (lf 8707754992490189996044) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 3154436111) (lf 774711505353768988) (lf 3154436111) (lf 3154436111)) (node (lf 1794255) (lf 936847139521822752) (lf 1794255) (lf 1794255)) (node (lf 7852564533) (lf 8707601874500905631764) (lf 7852564533) (lf 7852564533))) (node (node (lf 50029725442067) (lf 837761898996252712) (lf 50029725442067) (lf 50029725442067)) (node (lf 516135) (lf 864793394579767354) (lf 516135) (lf 516135)) (node (lf 14295916693) (lf 1112503470458011718) (lf 14295916693) (lf 14295916693)) (node (lf 17114833089) (lf 6936768495413189017636) (lf 17114833089) (lf 17114833089))) (node (node (lf 105014166282383) (lf 116561319690324) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126696718364) (lf 108856349188104) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 12913288354633530064926) (lf 1062946276330831880) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225564) (lf 1135033563021803622) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7084401006900703232156) (lf 1112473779751305228) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418382426148) (lf 8707502790911056789516) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 95117487743109) (lf 3359079) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339370061861) (lf 864790094165835828) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377182341) (lf 891811142442729492) (lf 125908377182341) (lf 125908377182341)) (node (lf 1135037413527748780) (lf 6936696425724523053070) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 83418980840616371454885892) (lf 109964250185800) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524526761) (lf 9297942725255005323292) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465223) (lf 1112503468176310308) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161144) (lf 7305631313796454940698) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 18143888236557) (lf 138551552737404) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639465) (lf 1135009369001033786) (lf 3825639465) (lf 3825639465)) (node (lf 14430150809) (lf 666610811518697480) (lf 14430150809) (lf 14430150809)) (node (lf 3260681) (lf 7674728336952530599984) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3309885) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 711654512695427100) (lf 2617548835) (lf 2617548835)) (node (lf 12953575599) (lf 882803942651101196) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 7674539165976971395084) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 96217938911367) (lf 3482023) (lf 96217938911367) (lf 96217938911367)) (node (lf 7181033507) (lf 109960827371592) (lf 7181033507) (lf 7181033507)) (node (lf 8486466154191170060422) (lf 846775146571595802) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007733) (lf 7231970431693979353102) (lf 1007733) (lf 1007733))) (node (node (lf 10671562903) (lf 900827138058944536) (lf 10671562903) (lf 10671562903)) (node (lf 434227) (lf 756691606870229022) (lf 434227) (lf 434227)) (node (lf 1513271053890756686) (lf 1112518862144634928) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846119099) (lf 8707709964190497603610) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361549) (lf 107214464286772) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 76973799997448) (lf 1531963) (lf 1531963)) (node (lf 2056411) (lf 891794094777597960) (lf 2056411) (lf 2056411)) (lf 3391763))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927599102173188) (lf 837756401773658142) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11806208975238779568160) (lf 806229005224329230) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503794345) (lf 7231916387398939181068) (lf 15503794345) (lf 15503794345))) (node (node (lf 792721505079378060) (lf 3473785) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 846773498580074636) (lf 810742501127651352) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712329) (lf 1112485875721568288) (lf 1712329) (lf 1712329)) (node (lf 1859795) (lf 8707556838504631844884) (lf 1859795) (lf 1859795))) (node (node (lf 10330428900450345598984) (lf 1026927927893983260) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916265447589) (lf 7084387486198430908456) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 891820490371940420) (lf 14430134419) (lf 14430134419)) (node (lf 2072813) (lf 7674638256163890004000) (lf 2072813) (lf 2072813))) (node (node (lf 2214846491) (lf 107215269527616) (lf 2214846491) (lf 2214846491)) (node (lf 35738222026781) (lf 90167939727368) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510305311) (lf 936836688792256520) (lf 6510305311) (lf 6510305311)) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 102266125287482) (lf 1368103) (lf 1368103)) (node (lf 12953526433) (lf 1112497969141694478) (lf 12953526433) (lf 12953526433)) (node (lf 1925347) (lf 6493920524759159963662) (lf 1925347) (lf 1925347))) (node (node (lf 14161207443) (lf 107212853870620) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 7379454319987958022172) (lf 11879702695) (lf 11879702695)) (node (lf 1925315) (lf 1062947929088426016) (lf 1925315) (lf 1925315)) (node (lf 16980549845) (lf 7674638249566820237332) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738707987) (lf 107213658980392) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564857) (lf 963875884916981824) (lf 1564857) (lf 1564857)) (node (lf 16443416773) (lf 1112518863621029958) (lf 16443416773) (lf 16443416773)) (node (lf 17047716032) (lf 8707655926492527198244) (lf 17047716032) (lf 17047716032))) (node (node (lf 720663361889681550) (lf 125353654517856) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139101174472891) (lf 114354578415624) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 1062952873400696840) (lf 6913040483) (lf 6913040483)) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 138551552344160) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 129754385448968) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789603) (lf 1062958370958917640) (lf 15369789603) (lf 15369789603))) (node (node (lf 9740205152083657170950) (lf 3162463) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11342766243) (lf 11543904368) (lf 11342766243) (lf 11342766243)) (node (lf 680003) (lf 806229005626982420) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 8707529813608332689422) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46730922074131) (lf 107213659177000) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226767) (lf 864785696924631068) (lf 12819226767) (lf 12819226767)) (node (lf 14027432133) (lf 792723702357032996) (lf 14027432133) (lf 14027432133)) (node (lf 1135041811574325428) (lf 8707709960891962720276) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10404369013426501148690) (lf 107214867365946) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466535) (lf 125355869110368) (lf 1466535) (lf 1466535)) (node (lf 16443416725) (lf 639588113840177160) (lf 16443416725) (lf 16443416725)) (node (lf 3227907) (lf 7305793448880598712356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 106113677910161) (lf 702645114417414168) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808193998979228) (lf 738667308125552652) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369789605) (lf 6936642381429482881036) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046286980976582794) (lf 3539303) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920688686960707141640) (lf 864793392700719162) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412670172895966150788) (lf 1062947928283119636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114456239) (lf 6493992582353198022670) (lf 17114456239) (lf 17114456239))) (node (node (lf 6641530511650192507012) (lf 125353990381668) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783057) (lf 810733702350274588) (lf 106114751783057) (lf 106114751783057)) (node (lf 647183) (lf 1112492473865175088) (lf 647183) (lf 647183)) (node (lf 8523833451) (lf 7231862351899992031258) (lf 8523833451) (lf 8523833451))) (node (node (lf 18143888187405) (lf 107214061568046) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705081) (lf 98415821119502) (lf 8120705081) (lf 8120705081)) (node (lf 14363033752) (lf 846754799297871880) (lf 14363033752) (lf 14363033752)) (node (lf 3244301) (lf 7305793462074738245692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 864776900026302492) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 891789700019830796) (lf 17114325179) (lf 17114325179)) (node (lf 1612353544697692230) (lf 7231844329804901122060) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 7600842271574514024582) (lf 3473779) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 163834346553378) (lf 126453501788262) (lf 163834346553378) (lf 163834346553378)) (node (lf 44535120453641) (lf 936833390257528858) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007699) (lf 7674728318260832927758) (lf 1007699) (lf 1007699))) (node (node (lf 14429708439) (lf 1135014318682636312) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 94568604106782) (lf 1532083) (lf 1532083)) (node (lf 114912791199888) (lf 891816092325429308) (lf 114912791199888) (lf 114912791199888)) (node (lf 1711436586065756220) (lf 8707755000186771390490) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 103914654638221) (lf 954870335869190202) (lf 103914654638221) (lf 103914654638221)) (node (lf 67624193450011) (lf 135799215603720) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980336797) (lf 792718200033984520) (lf 16980336797) (lf 16980336797)) (lf 3293461))) (node (node (node (lf 4764917767) (lf 3195211) (lf 4764917767) (lf 4764917767)) (node (lf 125905692598437) (lf 1134993977180651550) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691323553) (lf 806234502782550030) (lf 106115691323553) (lf 106115691323553)) (node (lf 15436677288) (lf 7305757406889440149516) (lf 15436677288) (lf 15436677288))) (node (node (lf 936845490254913676) (lf 3375485) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8707709976289488437388) (lf 7084360455804573614104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1486246157188972610) (lf 882793495881351200) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8389599349) (lf 7305631310497920057364) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 963877533244899358) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 837768498280611892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1531270608053633044) (lf 936856482619195460) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980549821) (lf 8707709967489032486944) (lf 16980549821) (lf 16980549821))) (node (node (lf 2080595983) (lf 1026930679290298440) (lf 2080595983) (lf 2080595983)) (node (lf 35738221977629) (lf 135801497583624) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510207007) (lf 891802890870751240) (lf 6510207007) (lf 6510207007)) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3457327) (lf 286739) (lf 286739)) (node (lf 53328528793625) (lf 125353654681700) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557073053) (lf 806222408020246540) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 5903597691702104670220) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1269899) (lf 3490145) (lf 1269899) (lf 1269899)) (node (lf 11745419427) (lf 810743600102408238) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 806241100255068180) (lf 1728707) (lf 1728707)) (node (lf 1639378441600868452) (lf 6936669404126758780942) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 46731190542357) (lf 107214464483380) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 94568469889052) (lf 62125695688745) (lf 62125695688745)) (node (lf 1679557) (lf 882803944261713956) (lf 1679557) (lf 1679557)) (node (lf 974951) (lf 7674737328758622568468) (lf 974951) (lf 974951))) (node (node (lf 6862900449933387776138) (lf 13087637600) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023615) (lf 837768493180338228) (lf 2023615) (lf 2023615)) (node (lf 12618104419007622332438) (lf 738667307118723080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326211) (lf 8707755005684329529380) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 106113677861009) (lf 783709907710230552) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592287) (lf 792710503654096908) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 8707529812508821061644) (lf 16443613413) (lf 16443613413))) (node (node (lf 1216014783430647814) (lf 3260781) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11879653543) (lf 1026926277821235264) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 806232304564568090) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139653681889454) (lf 7674584203072756809742) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 7822230220957683957892) (lf 9664593987) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751733905) (lf 7822284264148849655836) (lf 106114751733905) (lf 106114751733905)) (node (lf 1695943) (lf 891811144321777712) (lf 1695943) (lf 1695943)) (node (lf 16980599019) (lf 7231916395095520575514) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223397525) (lf 900827139937992756) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 98417297514532) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 1062927584632881160) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 8707755018878469062716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 55528088969251) (lf 85771571560476) (lf 55528088969251) (lf 55528088969251)) (node (lf 1581121) (lf 936825696293617676) (lf 1581121) (lf 1581121)) (node (lf 1892551) (lf 6493992581253686394892) (lf 1892551) (lf 1892551))) (node (node (lf 97317584773263) (lf 3309941) (lf 97317584773263) (lf 97317584773263)) (node (lf 103915728511117) (lf 6198808653873847435288) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 1062947928685772826) (lf 13490512069) (lf 13490512069)) (node (lf 2056437) (lf 8707800029585975410702) (lf 2056437) (lf 2056437))) (node (node (lf 18143619768341) (lf 878300893853155356) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538930286613) (lf 783720904437121064) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107603027) (lf 936852084572684348) (lf 6107603027) (lf 6107603027)) (node (lf 2072827) (lf 7231862355198526914592) (lf 2072827) (lf 2072827))) (node (node (lf 10537312397) (lf 107214866874426) (lf 10537312397) (lf 10537312397)) (node (lf 855787295844221082) (lf 135800021008392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138553096569036) (lf 936833390257324040) (lf 138553096569036) (lf 138553096569036)) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 125905692565637) (lf 837761899331797032) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171361) (lf 792711607729127438) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255283307) (lf 7674728317161321299980) (lf 8255283307) (lf 8255283307))) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (node (lf 3288719375) (lf 6862900449926877265948) (lf 3288719375) (lf 3288719375)) (node (lf 1925325) (lf 891800695136108576) (lf 1925325) (lf 1925325)) (node (lf 8389566565) (lf 7231862348601457147924) (lf 8389566565) (lf 8389566565))) (node (node (lf 17044376608787) (lf 1144021518340046878) (lf 17044376608787) (lf 17044376608787)) (node (lf 9002857884217955877012) (lf 1026919682630516788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916741) (lf 936857579513495603) (lf 14295916741) (lf 14295916741)) (node (lf 2089211) (lf 7674737335355692335136) (lf 2089211) (lf 2089211))) (node (node (lf 88521357615247) (lf 1135017070347386952) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658900736126696767540) (lf 107764152565768) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8523538463) (lf 882802288551657480) (lf 8523538463) (lf 8523538463)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 1144039659006836836) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971885) (lf 666609718650896396) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162274341) (lf 7231763265011608305676) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 17985404941) (lf 3457381) (lf 17985404941) (lf 17985404941)) (node (lf 1384489) (lf 95667176210478) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 846758101792555028) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1067481769849749676) (lf 8707556835206096961550) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980732527781374738436) (lf 105562780491840) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369155862660497448) (lf 6641611578635998052380) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1679501) (lf 936838887815667748) (lf 1679501) (lf 1679501)) (node (lf 2023639) (lf 6493974574551758274586) (lf 2023639) (lf 2023639))) (node (node (lf 8043618172539877081226) (lf 11543642179) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361316282518) (lf 1035926877187604532) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 118211661586583) (lf 891789696731021320) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 7674692308155511570480) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3195197) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745617040) (lf 1026904287588679704) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4228243487) (lf 846775145632071692) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 6936669403027247153164) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431687) (lf 3375473) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416589993) (lf 1144019868133081152) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093634) (lf 1112479278249050138) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 202317723697200) (lf 7305703364793423233038) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 5838675991) (lf 139651064135806) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912512144) (lf 9298023790048298139676) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 62128917192777) (lf 936845487502917680) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114816731) (lf 7231970438291049119770) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386186389) (lf 1026927929504596020) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526425) (lf 129754385539180) (lf 12953526425) (lf 12953526425)) (node (lf 6107586587) (lf 792714901499052040) (lf 6107586587) (lf 6107586587)) (node (lf 3293455) (lf 8707800059272789360708) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 10773348927599102173218) (lf 94568604368926) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 35737953509409) (lf 806225706689396750) (lf 35737953509409) (lf 35737953509409)) (node (lf 15503777959) (lf 7674584201973245181964) (lf 15503777959) (lf 15503777959))) (node (node (lf 114909770817677) (lf 3408249) (lf 114909770817677) (lf 114909770817677)) (node (lf 130304812884133) (lf 7379400274593406222360) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 792721498770374688) (lf 14027399365) (lf 14027399365)) (node (lf 2023651) (lf 6936669407425293664276) (lf 2023651) (lf 2023651))) (node (node (lf 31337759285257) (lf 900827138327379996) (lf 31337759285257) (lf 31337759285257)) (node (lf 93091568025198314593337380) (lf 6862999535715749363752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 1062952874139287612) (lf 14430150867) (lf 14430150867)) (node (lf 16980549869) (lf 6936768493214165762080) (lf 16980549869) (lf 16980549869))) (node (node (lf 1302559) (lf 107215269396544) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 135800423710728) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135026967093543068) (lf 846764694902669320) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3162395))) (node (node (node (lf 22541666164743) (lf 3260753) (lf 22541666164743) (lf 22541666164743)) (node (lf 8412526037914533249156) (lf 92368641327144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559201) (lf 882803942785318926) (lf 12953559201) (lf 12953559201)) (node (lf 1941739) (lf 8707800028486463782924) (lf 1941739) (lf 1941739))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 4228243471) (lf 6420223628153316507676) (lf 4228243471) (lf 4228243471)) (node (lf 1925327) (lf 936836691409895456) (lf 1925327) (lf 1925327)) (node (lf 7852433461) (lf 6936768486617095995412) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738724379) (lf 900827139132686376) (lf 50031738724379) (lf 50031738724379)) (node (lf 516119) (lf 102266124894266) (lf 516119) (lf 516119)) (node (lf 1745093) (lf 1062958370958917683) (lf 1745093) (lf 1745093)) (node (lf 2081020) (lf 7231916400593078714404) (lf 2081020) (lf 2081020))) (node (node (lf 87421577519247) (lf 117660831187030) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 108863664209928) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510223393) (lf 882808885621522440) (lf 6510223393) (lf 6510223393)) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 10625756967207516209176) (lf 13087211632) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697964) (lf 720652909616037900) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604253569890156580) (lf 5682263784414951669772) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 95118293082253) (lf 3408231) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786647049) (lf 900818891184865332) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 936830091722645524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114685671) (lf 7231844330904412749838) (lf 17114685671) (lf 17114685671))) (node (node (lf 83418980840616371656237060) (lf 116561319952468) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783085) (lf 6862999529118679597084) (lf 106114751783085) (lf 106114751783085)) (node (lf 663631) (lf 1062947929356861476) (lf 663631) (lf 663631)) (node (lf 2056315) (lf 7674566195271317061658) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477275) (lf 139651064365182) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639449) (lf 1135012667535917120) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 693632409685573640) (lf 14430052505) (lf 14430052505)) (node (lf 3293449) (lf 8707746005082144538672) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 756690508969213980) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 882782500765073420) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 8707556834106585333772) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 6420178585566483398790) (lf 3539313) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7181131823) (lf 109960827437128) (lf 7181131823) (lf 7181131823)) (node (lf 8486466157489704943750) (lf 1112492472388780058) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 958547) (lf 7305757407988951777294) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 107212585041944) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 810742501530304542) (lf 483379) (lf 483379)) (node (lf 1513271053890756680) (lf 882808885621522483) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2072701) (lf 7305793443383040573466) (lf 2072701) (lf 2072701))) (node (node (lf 12684861595) (lf 1135014320561684532) (lf 12684861595) (lf 12684861595)) (node (lf 4228358203) (lf 135799081369608) (lf 4228358203) (lf 4228358203)) (node (lf 1794203) (lf 936830091722391560) (lf 1794203) (lf 1794203)) (lf 3178773))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552483) (lf 864777999537930270) (lf 95119098552483) (lf 95119098552483)) (node (lf 11806208975238511067168) (lf 693632415926796302) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15369576617) (lf 7305703363693911605260) (lf 15369576617) (lf 15369576617))) (node (node (lf 936836693155233932) (lf 3506553) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1062952877965025444) (lf 837764098891923480) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 647235) (lf 846775146974248992) (lf 647235) (lf 647235)) (node (lf 1859763) (lf 6051252713483388846100) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 107212853608476) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 92367030583336) (lf 103916265447573) (lf 103916265447573)) (node (lf 8043744303020015894674) (lf 891820486345408580) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980484285) (lf 8707655924293503942688) (lf 16980484285) (lf 16980484285))) (node (node (lf 18144022421519) (lf 107215269593152) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311931) (lf 135800692178952) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510272591) (lf 1062937480237678600) (lf 6510272591) (lf 6510272591)) (lf 3293467))) (node (node (node (lf 9740061028098481635332) (lf 3391829) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154452519) (lf 105564660170816) (lf 3154452519) (lf 3154452519)) (node (lf 12953460897) (lf 936847138313863182) (lf 12953460897) (lf 12953460897)) (node (lf 2056427) (lf 6936642382528994508814) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 86871083409438) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 9297915703657241051164) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925339) (lf 1062937480976498720) (lf 1925339) (lf 1925339)) (node (lf 16980549813) (lf 8707655917696434176020) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404224882845128286226) (lf 107214062059566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515687) (lf 105564659777600) (lf 1515687) (lf 1515687)) (node (lf 14295802005) (lf 1062963868517138483) (lf 14295802005) (lf 14295802005)) (node (lf 2080960) (lf 7231970443788607258660) (lf 2080960) (lf 2080960))) (node (node (lf 855771900802187414) (lf 125357412614240) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399665325) (lf 114361222430728) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181475939) (lf 891820483057057800) (lf 7181475939) (lf 7181475939)) (lf 3522857))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 548869) (lf 548869)) (node (lf 18144022470681) (lf 139651063988320) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138605) (lf 129750358917128) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 1062963868517138440) (lf 15504007331) (lf 15504007331))) (node (node (lf 9740205152083657170948) (lf 3211615) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745435815) (lf 11543904376) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 1112473780288176148) (lf 811075) (lf 811075)) (node (lf 1639371844329750628) (lf 5903651735997144842254) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 46731190509587) (lf 13087637648) (lf 46731190509587) (lf 46731190509587)) (node (lf 855780697969049742) (lf 900814493943660572) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712333) (lf 1112485875990003748) (lf 1712333) (lf 1712333)) (node (lf 2023543) (lf 7305793440084505690132) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 107215270019136) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466519) (lf 11543642208) (lf 1466519) (lf 1466519)) (node (lf 1761367) (lf 666609712007053320) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 7674728330355460833316) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 88521223381137) (lf 711652313672171544) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 806234502648332300) (lf 1564735) (lf 1564735)) (node (lf 130307497681093) (lf 7231790286609372577804) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7527046286980775231620) (lf 3178861) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10920724719606218145800) (lf 102264245846074) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 1062930883906732052) (lf 1630279) (lf 1630279)) (node (lf 139653682086094) (lf 6936714440123032567822) (lf 139653682086094) (lf 139653682086094))) (node (node (lf 7822122132367603810436) (lf 125357412974692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 7084387479601361141788) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448519) (lf 882803945067020336) (lf 14027448519) (lf 14027448519)) (node (lf 8523833403) (lf 7674584209669826576410) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537319477269) (lf 837768491234181172) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825541145) (lf 98416223772692) (lf 3825541145) (lf 3825541145)) (node (lf 117661972889752) (lf 882783596853706760) (lf 117661972889752) (lf 117661972889752)) (node (lf 3260685) (lf 7674728343549600366652) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 1017911383462019235) (lf 900805697045331996) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819226783) (lf 1112497969007476748) (lf 12819226783) (lf 12819226783)) (node (lf 1612353544697692198) (lf 7305631306099873546252) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 88520417992845) (lf 3506547) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915728511141) (lf 9664659568) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 936847139119169562) (lf 44535120437257) (lf 44535120437257)) (node (lf 679987) (lf 8707745986390446866446) (lf 679987) (lf 679987))) (node (node (lf 14429642887) (lf 711654507528044572) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 1135001674701570078) (lf 1466531) (lf 1466531)) (node (lf 114912791167120) (lf 1112497972228702268) (lf 114912791167120) (lf 114912791167120)) (node (lf 1711436586065690684) (lf 8707800036183045177370) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805813389) (lf 1026922978950807610) (lf 10805813389) (lf 10805813389)) (node (lf 8254873627) (lf 98416222961672) (lf 8254873627) (lf 8254873627)) (node (lf 16980287693) (lf 846761396367736840) (lf 16980287693) (lf 16980287693)) (lf 3227927))) (node (node (node (lf 4765048839) (lf 3244363) (lf 4765048839) (lf 4765048839)) (node (lf 125906229469349) (lf 94569275457576) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575601) (lf 1112479277443743758) (lf 12953575601) (lf 12953575601)) (node (lf 15302459560) (lf 7674692288364302270476) (lf 15302459560) (lf 15302459560))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 7822284261949826400280) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 1112496870838009888) (lf 1695949) (lf 1695949)) (node (lf 8121131109) (lf 7674566191972782178324) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 107212987695134) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 864790096044884020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531287650685304852) (lf 1112503470323793988) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980484285) (lf 7305793446681575456800) (lf 16980484285) (lf 16980484285))) (node (node (lf 2080563215) (lf 1035937878545055816) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311925) (lf 103366105989128) (lf 68723839311925) (lf 68723839311925)) (node (lf 8523620383) (lf 936838887815544840) (lf 8523620383) (lf 8523620383)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3178801) (lf 548883) (lf 548883)) (node (lf 53330676293663) (lf 125357412778084) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 639588120886624268) (lf 139101174472877) (lf 139101174472877)) (node (lf 55531981545509) (lf 6051171644292049518604) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 15503515811) (lf 837765197866680366) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 1112485874916261908) (lf 1859779) (lf 1859779)) (node (lf 139104127590573) (lf 7231817309306648477710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801155093) (lf 102264246198330) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 94568469954588) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480325) (lf 882795694904606756) (lf 15906480325) (lf 15906480325)) (node (lf 974935) (lf 8707754996888236507156) (lf 974935) (lf 974935))) (node (node (lf 8043492070650799079562) (lf 125355869429860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1368215) (lf 8412553066105004310580) (lf 1368215) (lf 1368215)) (node (lf 14430134471) (lf 792710503452475400) (lf 14430134471) (lf 14430134471)) (node (lf 3514795) (lf 8707800041680603316260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 725166411895472272) (lf 810731505474502680) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4228341807) (lf 806241099718197260) (lf 4228341807) (lf 4228341807)) (node (lf 15906676933) (lf 5903651734897633214476) (lf 15906676933) (lf 15906676933))) (node (node (lf 1216014783430770703) (lf 3309933) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 101716705222821) (lf 105562780860480) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217821732469624815622) (lf 720660610760835098) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139653413453998) (lf 8707601871202370748430) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 7822230220957885309060) (lf 13087408240) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864788446912544936) (lf 864776896805077020) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 13893165199) (lf 1112497971423395888) (lf 13893165199) (lf 13893165199)) (node (lf 16980599003) (lf 7305703371390492999706) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397517) (lf 954870335466537012) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622761) (lf 98418102820912) (lf 12416622761) (lf 12416622761)) (node (lf 745555) (lf 693635708220506120) (lf 745555) (lf 745555)) (node (lf 3211535) (lf 8707800054874742849596) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 1134992877669023772) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356260897) (lf 1112503466565697548) (lf 35738356260897) (lf 35738356260897)) (node (lf 1892519) (lf 6936714439023520940044) (lf 1892519) (lf 1892519))) (node (node (lf 114909770817679) (lf 3342709) (lf 114909770817679) (lf 114909770817679)) (node (lf 130304812916909) (lf 774704908015468568) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399367) (lf 1112518860668239898) (lf 14027399367) (lf 14027399367)) (node (lf 2007267) (lf 5903651739295679725588) (lf 2007267) (lf 2007267))) (node (node (lf 13745439023113) (lf 878304192388087836) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638464533) (lf 864785697729937448) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 1112503469786923068) (lf 5704933395) (lf 5704933395)) (node (lf 16980598973) (lf 7305649331493499338784) (lf 16980598973) (lf 16980598973))) (node (node (lf 12684861589) (lf 107214866939962) (lf 12684861589) (lf 12684861589)) (node (lf 1126004373065261234) (lf 87964353036296) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 119860996178076) (lf 1062934181702746120) (lf 119860996178076) (lf 119860996178076)) (lf 3473689))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 864783497096069160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 1112485874513608718) (lf 12953559225) (lf 12953559225)) (node (lf 893035) (lf 8707745985290935238668) (lf 893035) (lf 893035))) (node (node (lf 5570256915) (lf 3359103) (lf 5570256915) (lf 5570256915)) (node (lf 26941189316623) (lf 7895918118056491204636) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679499) (lf 1112497970349654048) (lf 1679499) (lf 1679499)) (node (lf 8389566517) (lf 7305649324896429572116) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673631771) (lf 107213927809064) (lf 32437673631771) (lf 32437673631771)) (node (lf 466983) (lf 98967590142004) (lf 466983) (lf 466983)) (node (lf 14295916693) (lf 936857586157355078) (lf 14295916693) (lf 14295916693)) (node (lf 17114816703) (lf 8707755003485306273824) (lf 17114816703) (lf 17114816703))) (node (node (lf 105014166282395) (lf 1144024269602144328) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658900736126696767516) (lf 107760126033928) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 12913153246644708950046) (lf 891809487940616200) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 1138821) (lf 1138821)) (node (lf 10625612834976808796184) (lf 126456924340326) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971869) (lf 1112470481216372748) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328208785445) (lf 7305550241306580729868) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 147336437276676) (lf 3506533) (lf 147336437276676) (lf 147336437276676)) (node (lf 22542605918217) (lf 95667176276014) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 882803943187972116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135037413930401964) (lf 6051252710184853962766) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83418980840616371656237074) (lf 107215269789760) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1369155863667154990) (lf 7379481341585722294300) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 15906480269) (lf 936847139790258212) (lf 15906480269) (lf 15906480269)) (node (lf 206716307161204) (lf 6936696432321592819738) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1286173) (lf 13087637616) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 1135006070466150452) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 936825693675814920) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 8707709976285125509168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3244349) (lf 2483101701) (lf 2483101701)) (node (lf 864779649611399312) (lf 83572548304920) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8523341871) (lf 1112492471449255948) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 7231817308207136849932) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 3441009) (lf 96217938927759) (lf 96217938927759)) (node (lf 828759099802173604) (lf 109960827240520) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7896134315035445444742) (lf 806241100657721370) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 202317723467824) (lf 7674638246268285353998) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5838659603) (lf 107213927677976) (lf 5838659603) (lf 5838659603)) (node (lf 864788446778294416) (lf 900805695434719260) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1513262256791076936) (lf 1112503468981616688) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114816699) (lf 7305757414586021543962) (lf 17114816699) (lf 17114816699))) (node (node (lf 10537361557) (lf 1035935128759353396) (lf 10537361557) (lf 10537361557)) (node (lf 12416524441) (lf 76969236594696) (lf 12416524441) (lf 12416524441)) (node (lf 8255135771) (lf 846758097832804360) (lf 8255135771) (lf 8255135771)) (node (lf 3326223) (lf 8707800060372300988486) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 783713206245113886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 96716463925156082222497824) (lf 1112470481350590478) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15504023753) (lf 8707601870102859120652) (lf 15504023753) (lf 15504023753))) (node (node (lf 114910844559501) (lf 3424633) (lf 114910844559501) (lf 114910844559501)) (node (lf 130303739076749) (lf 774711505085333528) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399365) (lf 806241101060374560) (lf 14027399365) (lf 14027399365)) (node (lf 2023603) (lf 7231817312605183361044) (lf 2023603) (lf 2023603))) (node (node (lf 31338296188937) (lf 107212853477404) (lf 31338296188937) (lf 31338296188937)) (node (lf 93091568025198314593337364) (lf 7084360464600666636328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698586323) (lf 1112518862949941308) (lf 14698586323) (lf 14698586323)) (node (lf 2072821) (lf 7231916398394055458848) (lf 2072821) (lf 2072821))) (node (node (lf 18144022454287) (lf 1026926277485690944) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 90163376324616) (lf 1548349) (lf 1548349)) (node (lf 138552693850268) (lf 882793492458504200) (lf 138552693850268) (lf 138552693850268)) (lf 3195163))) (node (node (node (lf 40133852209159) (lf 3293521) (lf 40133852209159) (lf 40133852209159)) (node (lf 8412526040113556504708) (lf 95669055520814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 882783600276701198) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 5682263785514463297550) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161191059) (lf 107212585435160) (lf 14161191059) (lf 14161191059)) (node (lf 11142112670088899641358) (lf 6862945485923151052828) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695883) (lf 1112503467907874848) (lf 1695883) (lf 1695883)) (node (lf 112434676557187076642734132) (lf 7231916391796985692180) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 32437673615379) (lf 1026913083346157608) (lf 32437673615379) (lf 32437673615379)) (node (lf 93696104730989123072213014) (lf 1026922981165400122) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 2007253) (lf 1062958375723958342) (lf 2007253) (lf 2007253)) (node (lf 17047716032) (lf 7305703376888051138596) (lf 17047716032) (lf 17047716032))) (node (node (lf 105014032031887) (lf 1026938372113596502) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 108859637678088) (lf 106115557187757) (lf 106115557187757)) (node (lf 193520556703776) (lf 891816085010481160) (lf 193520556703776) (lf 193520556703776)) (lf 3408169)))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 1138823) (lf 1138823)) (node (lf 88521357631633) (lf 138551552344176) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401697948) (lf 806232303625043980) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418382180388) (lf 5903624713299868942348) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 6346382602072256233604) (lf 3424615) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31338833158153) (lf 98965710962740) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 936847138716516372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114685615) (lf 7305631307199385174030) (lf 17114685615) (lf 17114685615))) (node (node (lf 99516339658901) (lf 117660831580246) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526737) (lf 7084360458003596869660) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436465167) (lf 846773490995847216) (lf 5436465167) (lf 5436465167)) (node (lf 8523849851) (lf 8707583863400931000346) (lf 8523849851) (lf 8523849851))) (node (node (lf 15944730714125) (lf 878300895061114926) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639541) (lf 16576307208) (lf 8120639541) (lf 8120639541)) (node (lf 14295834777) (lf 720654007852449800) (lf 14295834777) (lf 14295834777)) (node (lf 3326217) (lf 7674737344151785357360) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 94568470151196) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 1112496869495832588) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 6051252709085342334988) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7600770206283894702214) (lf 3359091) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 163831125229602) (lf 9664594016) (lf 163831125229602) (lf 163831125229602)) (node (lf 1646665) (lf 882803943590625306) (lf 1646665) (lf 1646665)) (node (lf 958515) (lf 7674692289463813898254) (lf 958515) (lf 958515))) (node (node (lf 10671546515) (lf 1026904287253135384) (lf 10671546515) (lf 10671546515)) (node (lf 417827) (lf 837764099294576670) (lf 417827) (lf 417827)) (node (lf 114912791199944) (lf 882808893070671932) (lf 114912791199944) (lf 114912791199944)) (node (lf 68727732019261) (lf 7674728324857902694426) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88521223348365) (lf 864793392365174842) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124059) (lf 78068748238856) (lf 4094124059) (lf 4094124059)) (node (lf 14698569883) (lf 1062930883167813640) (lf 14698569883) (lf 14698569883)) (lf 3195157))) (node (node (node (lf 1543626759) (lf 3375433) (lf 1543626759) (lf 1543626759)) (node (lf 99517413499043) (lf 86871083057182) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806208974138999439392) (lf 1112473779885522958) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15436906696) (lf 7674638245168773726220) (lf 15436906696) (lf 15436906696))) (node (node (lf 936845489248256140) (lf 3539321) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1062946280693858444) (lf 900814493675225112) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745551) (lf 1112492472791433248) (lf 745551) (lf 745551)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 1135014318951071772) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 837765199745728558) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1112497972765573188) (lf 1744981) (lf 1744981)) (node (lf 2072765) (lf 7231970441589584003104) (lf 2072765) (lf 2072765))) (node (node (lf 2214846487) (lf 1135014321366990912) (lf 2214846487) (lf 2214846487)) (node (lf 33539064504349) (lf 96760446189576) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523620439) (lf 792723697592205320) (lf 8523620439) (lf 8523620439)) (lf 3326235))) (node (node (node (lf 9740205143286557491204) (lf 3473749) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6912548903) (lf 109962706681928) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 1112503466699915278) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1941613) (lf 7231790287708884205582) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 86871082819614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 783720903631814684) (lf 12819243183) (lf 12819243183)) (node (lf 1794187) (lf 1112518861070893088) (lf 1794187) (lf 1794187)) (node (lf 16443547861) (lf 7231970434992514236436) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404368998033204142098) (lf 107214464712756) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515671) (lf 1026930677746794568) (lf 1515671) (lf 1515671)) (node (lf 16443416725) (lf 1062963873282097232) (lf 16443416725) (lf 16443416725)) (node (lf 2064576) (lf 7305757420083579682852) (lf 2064576) (lf 2064576))) (node (node (lf 855771900802187406) (lf 7516979267) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100906021045) (lf 114357195898888) (lf 139100906021045) (lf 139100906021045)) (node (lf 6778806307) (lf 936856480001851400) (lf 6778806307) (lf 6778806307)) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p46758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14642a250d1a1a23eb473290c91bed442617382c0a1a3022c27090d1032e448c22991090352069c7398e290d1203d42de88a9115a064c47188b30776204441c83ed06320d2c0ff804d1b2a0a7472951239ede391c8648dd8a1a3147486891218a32447e2839068a1a313847db90d11ce144767b6819d1e85446e0658e02a21b146404584e11c0638140658689018644344545119916620e2877c8ad116620e41df83ee9f9b43bc7e68e46a22f20f43d55115829601fa889c1a3012944462ba85cea21f1db435647e591661f9286bd0d70d11443647182e710220c5a885c2e722060c5c3ff88e1101d44260d4819d1c71441e26f90d7a1ae229a882c08b018e43cc00a80bea20713841739101877e0b0a87fc0e5018543f62448511009618dc25050fb811a43e607a8b5aa19300cc86450f785c209ba87ac1a9012943ce28a808b018e43c60e380a0a1df13843448f6ea1db00cc04950c989c24322875c4ed09ce43a632686aa9fcb13a42738fe4a1cf02443d087a311c2238c3ea879702fe002404050e5839208da871c301018143860cf908ca1bf0d2c13a50dd8066020286dc19100420eec06282e7058543660cd90b901d642123edc8b30fb5435e47087d5077e06023a7c74f0eb21b82864d0c9012543562be8126a1a71cf43bf50d18d123f367e68094a19f11a423d8394a19b13a427790cb86920d1c01750c99f9a1a22863d0b71f8d431632684cd09713f962698fe4a1871cf434450c1877e29ea85fc8891029420601f9080a17b009c00c8517014d42ee027850d0b06127a85cc03b034a024285bc1f103e60e5285ac27f04c542ce01d80971f9a1a1a858c889115d128e28880a6879b01442514367868a0ff41b48367079a013412f80f5005d42be1a1811f07620da284dc345213542b603f90ab8f5a23843ca50a986fe0dec10142938c9e0a4a853c86d09c942964268870a14700fc850c093213f14dc84ec7ab107a21e284dc4430799426626d8540a12b024c3d280810f3323443cc50638116022484a80e091df418c477509791c622a2823d04706ad23f610288fd212b13bc04484f70116036c2a243c9867a05bc1e45091867a0f2247ed091040a023404581fb11f9424e47888ee91fb0814044808b11f94246046808b03b6078474548fd81c223f2847c5b303ca05fa846c0eb02fd422e83f8092a1131ebc426c8e31099421e3d08090a10b05fc841cfd30f414206048849520ff1eac41e8854a0fb216c46887b0a0f71ed405750798a46018c04a90779fae02aa423c847109223b2416c8f110591c6e384871aa0eb17ec30c5073804e005c0b18126a0d710ec83550719dc6389c0cd8ed6a0df1884370506da0a20d5a835c28706420c1a834c4db0a7d414e19d86eb20a5419e2b586e0a0a71c241cf9052a0cb11243554fe78242173a411c2a306ee3f9c3fa4821888a208a3c8c79110410d5e19d835690fb23a443e47d18686102c1d686fd06d11e3e38487d10f1e237438c506391e2234a82cc3a90e124162830d057054d1fee45d87faa0bf023404581fa904702341a2873707a91e4e1bb88230f26234c38c505d9086235e46c88d6a0b740f446e436d86860db282cc2a70e32415e3fd88bb11b541561a183ad06d1414e38c835520a3206c46a504f8276112c0fc41ff8af204b20fdc1fb071607fa826c54b0f1e22042b3504b84321e8c47187e2a0931e4442347cd91b21f32450c8bb114122fe3c988bf0d91411e420881b91d2206a822c79310460dda3fcc84311b21fe244dc8f11135410e0ac83771fce1f2245cc8bb117141061d382a702b61fec45d87cea07f13045fa503d8f1e1f4281dcde70982378a7e5c3451f9540e61a287110e6e1b8281bc34306cd0dae1a1836a9f971cdc7e55035913623c43e45033913623c43fa50318cde0b0a817c66f0d1140b66cb8d9309823652815c163038608da814c2430525409e42887c391661f0a5adc5bd031d0d961a1836496af2be45ab83df16b540961a2873107a5408e1a283cca04310ac22e83771fce20fa80fc1c30b06173a80ec1c70096028280dc1bf2033022402380a085170edc14590178ee21df280ac47908ce0e52809c08905ae145c02480a2a02322ac807c8d1109d3f1628a8047039a0282413c04b1f89202e17b83771016236441344b9891612e2806c08900961444051500b8592028a406c8bb1019402604580c0a00f00f404983150f46238c408500591c21ffa3c3c0930f4a1e1c4278496a0071204800c615092d3ffe2408615008a125a3c5c78b100d3ff633a85029ff70114240849704b23fe642987f191121fc27fbc7610dc13fd647188009fe702b47e7cfcf10013fc629585428fdb00f43f680929fdf011414e84c31fdb01740404feb91d2230242bc8e110ad3fa633786869fcf23c44114fe58c9a12e27f1c7ff11c21e827f0c06301593f7e2848fdd8a52150a7edc0ad1fb313841604fd78f423f5647087ac9fa723843ea4fd18fae3f3e47187ae9f9b22bc44487a88fdb095c2a4c7a50a8f23443f643758a8e139c2a4437186e20dd422d488d911e2232145c71305160e527e5c44507a93f26222873707a13f1e29880c49f8b14442504fc38b2e04f42d54fc18bf6186a7dfc3291f7b02741724fbb856a0ab41ca4fb987320f6422c42638bf6191a12ec25d04c600ba38bc7090e2d) (q (ReplayFast.packedGroup 6 0x145488d914721af14547b684530e7a44748a08f42902b148440a4b7b8b7a06ec5ad8191004200ac0628503060a19f41e74b41a0460f4c33e9184902b1cf428e85eb0a2a446c8a385151eda114c88e8f4303b645022f5c51d1eda114c6b98d6f01160c2428c84e11ce243fc87a82e706060c143d482e11112205440383130586435c160829507763d0c11c823d0b7a06547c5801901fa03e41378597072a0eb45bd85eb168144868ce81a92241467672481a31e39466e3c587dc90570ddc424882aa2d744748b547d791c61f5a8ccc04904e9465e014812aa32b0ecc23f519391ae1c5a8c8c57f0dc145ae7b68f4308a645aa8c7c797231b238c3d1518b891a140a8c4c55f0b554456244805109413f261a28fc8a1f307b487c50e78066439a3ffd1150ffd461e3058274a30b1dc418286aca30744c42e95177887a45dc1005181876a45fe8aa8168a2fb114c86451038376440a8bdc96f130e0c2c4be43d1868a0f428bcc2e1077e2de28bbc37f08fd45d63709139091e140a897c8e30e7a44ba8b9c7d5022a23843de517188a60c5a2eec5210bb945be31b8274913f236444f4817907a205a8b6c5550dc1230646086c8a2d70efc1f7c4df07dd45a60c1800d0589459e02381b301ea04b28b2c3bf1b99458e30591618c8619828afc02304e545761a5812ca243067471d43ef87de06047e988328bbb44842ee515b804a140a2eec5dd0a3a3eaa454c8a911c621c28acc2e7062d454628691508f7f1e5c043c8e30f7d021604380010109455e26d8374a2a714148a95155871611fa8a8c48922a217322eed1210bb9454e26a853ea2a316042b8913c90c32364430514f91a21f028a6c0eb0305452e46b888aa22b2384425488391b2220a400c345079d17764008309222a14742928ec90bba43be28a8089038e43ba2eec5150e7a17748a381d51eda114c28a911d1e86380c8a0d14922823c328a4c153224e442e10b8aef8faa23843f045dd8a2a451c28c85251d923db42298d73011244747a181db2216030c06280690a2a2d1404e85d315e216e42ee859715dd442e8858f42a1df43cc06390eea28f06ec8a1c5bd0ba545060e69142a27f21e43f3c83d0fcd44f628191398cfa19ec37050ff811643fa89bc453043544564009137227e14747db8e710a4a44547644805a1ae0efc40287db03014456045873d0a3213848a084fd0b7a44f47a18fb10346444c3d487a10f46222447088e3115e205440387d50f2e1a1c89c860b222a07548938f0d038645162c185d6a22b13e40458d6f1ae60314701801500aa01ac0348033094a128486785c3097e445411851418e7a137c2e985cd032e070c0d8855f2281450e2bc85d6a2833c347a18095007603ac3d087a511c223443ea87c103060f8408d513fa26e200427784ed0a1a14747388fb10a4a3b2489ec03f1ade35cc39e851901261ea44448815100e44e4355864f22760dfc03490c6a277433c3bf513989c20b9c18b83dd058544de400873d06121464270851d1f6e39c47b690f508a614943d48ec91112022c45788150d0e0c5c18c860b05ce0a547e69009018600540118e03053a3e2c3bf8275087a0eb423f50c985c229f27e6c30901c920064008fcd0a4a3af2800c0eb02253f367e68801219244dc29284e11d961a2445588d1109e035428580890a3213740e3901d014215047618031009212fc8008eaaa26f2004899c51d226544d60a58126a19320042928ecb1c2e43246d451338a4a3b2280fc50d203d44c639883cea247123c3704fcd9f9a200428e9123226244cc285851920d144ce1768ec8a263114c27083171022238c45486890a4a3b2a891c8010a4a3a7a7e6c8011f9a448c0d485251c2d3f364008fcd08a644c44718811062e13848998689115e22243d4809505da385a899c2ed1d9544c627088a90f461a2404a8e72a24b3db40d39124a21b06bc88680a0906b238c41a512f91521a22896c3b508fd44ae1df90d707de1ffc4708832a20f04ac880c34b04b5435e2709100a1a30d7c09548b3a19e08d241cd005114d2006045851d0612200445980c721ae3eac285883921ae200445980c70a3a3eac285901b1e023eb427090d103aa07b479b91270fbe1a2441e88b0a1af200445980c701161474184851921ae065c8839129818e022c88281ed1e860684892cfc51e194436275818ea1af200445980c70a3a44340ea81ed224a435a893c4df2119435e27084df1f6e435c7a1510d91662004868c519220922ce400851d11663edc73890c91c0522ce18480cf115b0b8454248018a3a434440091271f5520e60cb910290034344045851d061220040cb912908a644340d3819709c23edc88e8f0d0d12011c07a85bd115a064c45983bb10720fb41a581fea253022c7b6910d8196441e2859103814243be052804905b92006868851d225220040ea912708a6022c2708fb70d1222a4456910711c622cc7a187e31072085c1f783bb0a2a06ec2de85cf032615e400c8f0d0142054c88d4801a252114c28e90d10116146427090ef0196142c05f80c3002a0b9c05083171022238c45488010d12440c0dd8f44a1df4434045851909c23edc34488a9115a43bc47188b31e86204441c831706320fcc1f782e7052a0a741a583bb018603147c58021002a008c0c6809d04dd44a628e90d11eda449e06591258a16) (ReplayFast.packedGroup 6 0x6420c6c08d0319064e0468192832b02340ca44bd891612f225ac48b096902f604580bc9f8b022c7e340c5811603121eac34507a90f4e1a283d2831f02340c7455d891a1572052c0890149029e04480a6813f022404f449f8912127a07fc34901fd0da61a183688977122c25d44b7891612da304c48f0c111276244849c894b122425244a189121282123c347048d030e04580c2817f022c05f40a38112028a050c0890141165e38a8596963712248594a4d8a622c6a427c4892175209e0448fc48f57122441341619f2a3ebc0b08e670a2a071c81990c11f4e00c402484811f0218543378687114e22ac47088d110c6213c27284990b5a1e8e2af85ce82c31eac7d58f951a9e352c3d1808b019a01b42979009017e0be40ea81ed216e3ce423b85b3149a08dc0b08df91e063f9601988af833e22ba526c19703863c0c01d88af81d6421404b47a39f2a1eac7d58ebf0f4629323d6c84d0f2d1e8e7d787a3032e37e42de808d0066015c04987a90f42222447088af0f5a02ac0ea8b5b004219bc344873d1fca174a886c4812219467e32586e0a21b443424a50e38b7a4442859c0510a1a160431f84a4949b3afc5268f3896f714b428148158b762052526cdf90066015c403cb7b01251f5624584cb21751f0686d87ae8f473ebc3ea8df900ae00cc04887a10f4a238446887ad0f8202ac0ea90e31e721e8c526808d16b603d478180e70b7a00cc8888fa7100e08c40a58115092642ca888c50d2221438e6fc8057006602445bdc7a111c21eb4436c1e501551e8e6fc8057006602443d088e10f5a02ac0ea87a311c61e5c86b807f029608c4403c32b16191f560e18f03007606c479c80eb01221e8447087d5211d1eae7ca8faf16f6399c4038ebf1f5e2dec7338d4f1a96438c3d5819710da030478150f9811643e2060c0cd011640ac0b1857908ee08bc85b806b05f203048a3c4e709e6173a436c1971a9e352c0cf919d1e711eae6fc8b7b1cce00cc7d384c316f6399c8a38483012e1ea43d58889107a22bc42a886d092a157c33784e50d1216b439e85d0a33b033404581ed16b608cc01080f908ca11dc05e916b85f20e528a3cb7b1cce120c0d88f39012e1eac41e914190da19bc2d984e4a257188c31986e0a25312242ba84a4a1c70334871424b8496044a892c53106021aaa871c50d0912022c26c8575093e005429890e2a16719bc8594b7b890640cc8608b7b1f4d201e7d784831a9235346fc8033100e3e9c26190f12206436e47190daa21b043403f4807900e065c2538d4f0a1a13642ba85cf0b4216e47e148079bf200cc2418d491a9a02443d188e3100e3e9c26190f12205201e6fc80331f2a11f4244850d09b215d424e877f0c161cf44034b7b806201245bd8df8a207018c24187970f5e216403f8081015602b42558135086a09f441150f1807e18543c350db8f46024a86bc7970f5e01fc055814b03aa08ba860c08901a614548784823a1ba01fc1d38822a067143404480d320393fae39e85ad0b993f3681982a296f7130c7c086150cde125c5a0d0110d0d1e7e41e879e966b1434044901c95fb131429c480781221ea4402c889115e1a322f5c4890a1a15d4028849e87df017486e43cf879e0fbc2908faa89bb0ddc3648feb10490fbe2ee851b0d623eb21e7c5dd0a3a14641e784dd0a42201c0ea81ed1e8617ac89483bf100a0c3c1f745eb8a3a0f3c2f58521100e07b47a185191ade2d0418482e12181201e2ee851d079e13742f585211ae635bc28c8b1b01160c2406180bf05ce0c14010801500d20e5457e9129221a2d044038f4295fb0c241708a550bca2a02402c4df1009201e89583bf062229b453d82b305b917ae1e785dd0a3a0c2406385211ce2201c05b821f03da08947a182e10bd5201e29080c71ce2380c01980930f5222243d088e10faa201c59a8afc84f30acc1ca427184f2006c1384b358116146427081b10b7a436c5ad4b1b811601ac18180c08bd7068c582830f15fd13761e785190612177428e90ef0e7a022c26e85211f6e35bc6b98e711c061a1401980930f521eac3d08889107a238440388550faa2bf40d885bd22a217442f58fb095fb138426f8f4303460efc8b445eb8abe12622f1c1f507290f3e2908afd0bd607541e7851d011614647b68d6f1ae6178c7e28515224a3c3459a8f4303ee06ec58d8a4e8bc714747b6845315fa17ac0ea83cf061239c487a81a90f46238c3f191370bc60b845458a890ee629f257ec5210e7a17ac0ea83cf0bba147404583091eda3edc3428afd1f8a14548928f0d166a440c7a14b3588a645247014afd9eda114c6b98d6f03aa0c2428c84dd1ce243d40d487ab0f4620f447188550fc6085c0a587750efe1dc423f837f03fa16f48a891411f6117ae5bd83cf0a42146404580bf002a14747b685eb1c06145405081bb1e86076c86b43cf8a420f3a40ac5b90dc10f3e8a380b7102a177428e808b0a323db46b78d7308a63f3428a916b0b7a07dc0dd8b1b0baa2bf40d38f0d01ea15cc2c281932272443c1e74b1b8b7a1d5c3a68b1b079e064a58dc02b01fa44f257ec309166a2c6c23f830d07662bf28b5c1d522d5451e40a8b7b8a422dea88dc00d03052dee28e808b0a3235bc2f5851516f63db47a181db22d5205640a85212235450601f87870932447625f9188a237075439e851d1f9a))) (q (ReplayFast.packedGroup 6 0x71c0508049002a029439b851905ba46b4473510982c616aa39bcfaf02c2399c8f38ebf018e44248e48fa70e6e07b479c85b303aa43cc413803100923c0c7c091ef8c2a03ac240866f047a139485388290fb61fcc807817f04b2044424c51098e6e479c75f81ed1e7216cc0b08e67018e07547d791ef0fb61f743c5866f09ca00442418fab00da14bc8849008a3eb3f5405551f3898612b28f7c197035e06fc79c908d1e05479e0b08e671bf2479c7d380391f5e015c0e385150e6e075433791ef01a602ac7ca87af23b2425c42685ad0ba6173c39e855f0d16125430584bf09863eac8f8c64d0cbd47be7d781611cce37e48f38fa70072015c0e385150e6e075441380a11e0601247c08615047a47ac3d780aaa3db07bc4718192a3d712043f5884d002609640848498a3d33f3c16051e782c2399c0e385152066012c05382dd23cb18dc8f1c04b0a2a44a28f0c6ff0c81477e11e82c0a3bb193425a51db897e182c25051d78abe129239bc1611cce3ebc0e38df923a23afc02b91d701a63e5439b82ed23b21ebc05651d99fea19bc176882500220b028ebc1611cce37e48e88ebf00ae071c28a80891f5e209c46180a11e063e9c00c8031009212045ad8f811e7216cc07591d58cde08f43c690a6a3a719bc412473780ae1cda7f9c7ad092d1cde2d685b31e7206441dd82ed1fe61cda8e8c5312209473e3dd88a6a39b0b048e5c809214d4726288804b0141471e23e8234a38b0b8c19b51a3848a468a8e1c8c111394706121802ea37f11f419a51bd8c9e1aaa8ddc1ad235118fe315863f0dc146e60f3882aa36f190c25851b587760b128d9c0f5031d46866fc9183806602420b0c1610a3246848c151b18a1a013c2c184a4a35b03341809008a34314940b050319f760cd20b0d03102c23ebc3d08fd523423afc0f68f390b66402c78191ad235f19bc3dd51ad8902120c7d387d51f5546860ea90f8a1d314b487450f99bf2252e02b80aa82c3058481846b78602030a0b0c7a10f521e2c88b90f91a96353c0b086b71d7e252c5ad85bd0322008407c8fc5060a0c0c432913a8d6f3ebc0b090f90f421ea43c586b72341468e31286490c111ade7ea91a282c33e540b08ebf050303341808531018505867d790f902c246b479c8b5b01ea3c0c01d85bd03220eec07380210f423f546fc8057015602b421a81e705021e847ea8057015a02ac21a85bd0f4a1e643d4878b1a92353433782f3058a08f48888fa7104612fc261910f1f550a067ca87a5229e1e643d08d491a9a139c29685cf1f56157c241878108fa0a04118814b00fa04641cd86b711720dda8d6c7a11faa37e48d2c05710d9451602b80ac82c340c40b091a51d7e07b479c900b1e0616cc87c8faf0cde1ea485887a10f761a24240873d1f4e14348a251418bd21eea0b0c161206343b46fc4161a34a3afc0b090f91f5e1ea43d091170f16252c5ad85bd032200841dd8fc505ce40c24a5c3091f5e3ce48a082e7060a408c4a5866f05860b040ba8011214d450679c8faf1f8a01b47d584832281211e4238744a35714bc03680c4a35303d409351a59a96353c8d287af231a024c018803b007e00f47818fa71f02160c286901f163612948d3c5b90b7618ac37051a383ca468a8d2c16111e237e2897d12f0f5d468e17680aea3433ce42de819107761cde33782ed0585111639b8445100146160f2908f001202aa4a5cfaf011e0b84337894b16062ba40bc87baa1f343e428c85252307148475f8fab229301b4326913189a612e287cc1c31e0606c479c80eb0076065c7d780970f423f4c87c908f1d7d443e32684b8a1f33ce42d9866f0f7612042418fa71f5643c60368848a18f14bc03680bea18b015c3d08fd5015942ee33782ed216b02b4859c00b058142167ea901d85da3f1a805c1d51f8716cc4574fb991261d1257ecfd511e3015c474c2ed0159239e2928ebe904700cc41148e3868a460a145c13d0515238604590c691b306648a44787807e1e1a468c7151f8522be01d88ae919f146c57e48cd890243c2465c5290a8923262989184918f19f488748c58e1a42d2461c51520391dae044900a84c71c3413146458e1a1912323c70d0c8d125624084948933120424c44978902125a38cc7090e311636387858c8e171c2c3b544b1890612c2254c483095112be24184ae895b120c256435586760d521acc33b06b112ae24184aa917710a47dc488f835a43e2432c3452261212629690c48ffb21243fe47d390921f4a41ec8d910c91e3641e878c901320f440447f3907a1fca3efc83d0fbd1ede41e87b690d3238c434482591c62092009c8e300251fae47187ea9103223c440489591762252460c8e911811e0e4748782912723a4473488991d2224a417c8e9105d03c647880f090d72224435483b911220ea09cc8d102711e16468878490b7234442d47bb91c21eea3c0c8e10f01221647088848def233c37b486b919a1bda434c8cb0ded1b2646486c890cf231c364486591861b22431c8c50d91139643484e49053219c272482590ca13923e3c86b09c91eee43184e486ef20a41bb47b9904a0dda09cc7c7027103c63dc80f08f071eec07840138f06004a3c6c78d00251e263c480128f0b1e1400947818f02004a7f0c1af014213ac0c74fc78a463f82251c08909450f3624483cc96b702345ad4191811a) (q (ReplayFast.packedGroup 6 0x3e04461c2ed047a3f6a041cebf21e6005488280831f5614bc8874083a20a058409780c70112230c7d384811bf20174934808323a14aa63c58788a20b134c88244dd87860f1c26e5105897e04bc04480c711863e9c2408df902c2145c17c8fab00ba020c882822f09e6167c2e7408382c20be409792a31f02145c063823d20363c0c94d8f95053a4a840ea81ed1e7203ac2d9878900261e143f887970fb2094c041810b02fd4a9e11e825302061e12952c64d0cc542160b082f9025e4a6c7ca8df900ae4a8c7c0829d25424212951c51705ae01240535085a54602048428faaa54737e49508057253e42ac04052a182c204bc28b82f9006200dc05382d71f014a7e2458161025e37e402b8517011249c494ec67516f54a6e28b80d305a2029294cc7c30f4d3fde01f8ff6a52f126494ac60b0ccd4a4e0f288aea52314940f280aea51f04943818126a35b14c48d6528d812641fe83f8496a51719e433b86e0a513049409392878e0640da942c70106d949ae075819f211d48de0ea8b5aa3ff12b417386430d553fde91b8092825f399c6fc812f1fee47fa880c55f092644040944ff781160be40b08d4b1a9e144c935848b0a5e01b425c84b70c96163c7fb88150ec215dc2eb4ff78a26140c2e986791fed49fe40a86e10cf2140a935c16124fe3e546a58d4f1f5649ac7d3923f25073e04940c08b0a62497e33a863124bd49fe6a78d4b08ed49f63058496a4f73eec3325279852a020286ac04f21a949b6287926ca3ff399c75f8df902c247fc87687a11faa488493bc2e724eb19d487452738c96197a938c5bd1e7221b6292886ca4df09143258608a4db18f488a51ff9cce3afc09791ff24da3e5291ec29d247a0fba936cfab1bf20bb48628fc6a3ff47fc7d552698a26130c9348fa6a3ff0c2493591ff1f4d49ae0b0851324d318bc933c5750939499631892638562199a842d0850f29498625687d3a0fa3f1a097c4d30fa504a609780190251497e8d1918aa4bb08f47c0525b853a491e876918f21b918ee02b82ed218a149405646298a2618ec3149246a4b31d44370522983da03123e9c4bf1cce37e40198d4b1a9e3eac3e98ebf09b23e9c91484771f2a3fbc8c7809288ef03341408301149a07cc0f890b71f7611dc19a522982c201747c0863121da1e843d288570f3248a292bc05d00661e843d288570f32403c25683ef092e125492ac5fb04fe191c378889d1112186a8c5c5130d221d843a8881523161b82929c2b1066149462cb85a4a49f1d6c2eb524d8c12492e32184aca493144c3168621248f20542e985cf0ea2419a922c44110c9490e8d98f38a47348e40485241a31e024291dc67505961a523e9cfab097e37e473384d91f4e1f4c91d8f95247f3fbc91ed18f21d948ee18491ff9bf2431487687a10f4a463442b8799201e47fa862c7af1133463487647d382c23e043e982e705da3e5416582b108fa0cba3e9c5231bf2017401981610cfe08148a290c50f5e1ec4426879910b6125c24a807f07de12ac25685fb0de204d408683a70c3605643e98898a4731e943cc807ea46f42143d0520d80a2483291ac51324671d6c34850b58f521e843c58fd5216948c680e922f8f5e48b68c68094a4471e04843521b8c5e478a17cc1c705f1170e06982d120190be62e182f9229314bc8a442f98b860be46fc8e670066065c0b08ebf012e1ea43d0878b1faa486c9118f94a4571334250521b8cea0b2c7c0823d243643a22e1cdf91cce00cc0cb8fab00ba170c7d384c3012e1e843d288570f32403c24b860b24530fbc14a8661243f190c29084ac8b873eac90f8ebf05f2170c6fc522780a218f425245c38116058433a85310912143c2818e670066065c04b922705b6014431e85c30949489e3d0885702c2143c298867500ba0c048d686ab002a190c3178521095a12fc250521f9bf2399c01981970a46025c3d08fd521f207940d88f38a42b3f5c04b500ba012087c06242f99bf248547d382f920163afa837c62d20dd402e733921f1f5605840e181b11e063ce480590c7045648963ad877e85f337e473392151f4e0be47ca81970066025c3d08fd524470bb4910c5252289487e0cb8033012e1e9480781610986125c90ec60b240719d428986948af7186c44a886285f30be42bd8ebe85f30be47d581971bf200cc04b87a11faa1ea43c581610cea14b49018f81047a1934355921b85ce3f667ec9144a4070be47d5920302c10be618481971bf200cc04b87a5201e1e643d088571faa46340b08d4b1a9e130c24b860b23fe3afc17c921989ce13d434a457b819a15ea8ffcdf90066130c24b805d1a9235342918fc705ea47fc1f7807f095a43e4179829f118a04cc1bbc8a106ed485e40a8502a42b0584909c50f242318bc90342f9819a0be415a82ad216e02fc061806905fa0e5217cc0cd066e0cc4232822108ee0be4907c0bf00d20e52906c50f0c7a44a208dc8510f86046a905c7db09c94826240805d09861e3442a8494a40f19d434a52058f5a12522bdc28106020884199456d8ada15ec37052038c9a0ac4900c6310cc147fe01f85230986440a8fec855222e02428fdc7850fb205f28fcc6310d2943166fc90c5234147de34c85c90949479e023812c91cf0124164809e8e6f185411e868b10720b020b0c73702c2399c8f380c711cd479e0b08e670a2a) (ReplayFast.packedGroup 6 0x5475f85251d7e4c347d5812f0a2a015c0418f631e06054c97b8fa70086352c6a793111e7206ec2de8b5b03260754221894b0f621e6403f84bf0b9e174c100856b0aee1cc42c986e10c9612ea986c05701063d8c78192f71f4e010c097852309864c047ed8f390f2a06ec7ea8b5b03aa252a985c12f0a2a4c2c7d58df91d7e015c0418f631e064bdc7d38043090204bc98684bf221e0084037852523424c443d78f3924ba06ec2de82012627110c0c9531181063d8c78180eb03ae252c987c7af0fae423a986cdf91d7e015c0418f631e064bdc7d38043025e4c047ed8f390f2e06ec42680a1014e038c16882c91f5e400c7c0530b9bf23afc02b80831ec63c0c97b8fa700861204097852309864c047ed8f390f2e1e547ea894b03aa145492ecdf91d7e015c0978083037602840538b5b01c6039c164925d00254c264498742a60f0b4405146398c160962313c6270c721b8235bc0c90d6d4c169598794a607015c8935301806a015c7ed87970f2a1f5c7ea9126a5ff075c4a552fd8aea4bee265849ea5f3042412c52f7825e181e02585110aea136424f428f851e181c12352f58cde1a2a8b5c0bf22d64022979c3b106d1276624989d8a5e303ac90f52ef8eb6174a976c303060a0e528b5c44722d54bae1739008a5d306dc973c0f503254b960fb92e38a06064c39c8800a5c31e5c96fd18d2305441e0a5807b220d4b7624f84a10c4615b2257c0e7001a04b41a5825883b3052c10c412f9bf207642578fab025e3afc96dc06d221d4b3640c8354a507076c2d990d8a4d30dec0fe521f83b6399e2d9817e895f399c01980831ec604bc75f805d095e130c7d3884f0a1a15d42f592691e06127c7c081a502a6005404887a50f4e1e643f2807d052a0a747ca83011f8a075410b82e3089a0cba8d4c68b0e7a1732125c24b0f0112be02e80831ec6399c0978ebf25b63e9c25788cd1f5e144c966805d006602443d087a510ae1e6480783ef092e0a54305921f0cc512be0978ebf0116399c0418f631a96353c7c084af1e7216f48d48197034a3c0c2bc804d01ea46cc0938193025a07dc0fa816506c60e540358243005e123424784e90dc21cc42ea51a980ba120c01980831ec64204048855f0f4a1e647ed807f1e06052c02691a8895f399c02e84830066020c7b1812f1d7e35246a6819b210202443d087a5222e215c3cc900f07de3f6c03f8497074e1bc49418faf095e18342a592d10ace148443d90a70cda22fa96dce670066020c7b1884f1e0649060d292411fb54b661ca90d182ca434296bc30521fd4b5629880bea10b01a403583948bc707dc2f141d983b242121e2c0f5078a46ca969c19303ee2192968c5b50b6e4b3e2b388679102219a964d28b0a0507666fc812f1d7e399c0418f632592144c0ec92cd832e066c0d28f391e064b2e2de92ab81ea46cc2bc83c5832607dc95541d99bf24b2402e8483097e399c01980831ec604bc75f8d491a9a13647d3908101221e843d28fd30f32403c7ed83ef00fe125c1d381510de24a0c3078297049a1e042a7856710f622fc07890450b6e07641e28180a507352c6a79282a59312fc0418f631cce04bc75f808b1a96353c7d792c9032e066c0d28f391e0616f407a91b30af207dc0fa91111f4e23347c0804d024e05941ca85cf00d6090c274802ea593399c7d7805d090612fc01980831ec604bc75f8d491a9a02443d087a5222e215c3cc900f1fb60fbc03f83a709b23e9c4669081092e1bc430684af0a96159c290887b117e19b42d890a6895f129c25584af079e4b1e13f92c59f9a2312961c57d093d2bbe5778218a583015c8d052bfa08a1fd415352bd82ca05741ca52bb8cde0b147f18094a53b122c94e52b783aa02aa957d1a1043247463f287b2825f399c09791d11f564adc95751a9836e46a295bd2b700aa443a95bc03f256e024a95cc07107294ade0418f63256b1e84959cfd5234314948d0512783ae449c05552b181d60452957c12f1f4e47447d592438a1a15d424f8015221d47460978e6723a2490c7d3803f0f82020c7b192ad80c6148c8d05215a42a02aa921c0630a46020c7b1884f0a1a3c0c85c87a11faa02ac0ea81d71e722d6c00c8575093d474673380630a46020c7b181972486399c0318523025e020c7b1884f1e06474485c52ab90ca1752097c12f1ccd4a862ea8193253f110c432527182a62892921cfa7007e02448e8c7a11faa46860f080aa825f04bc842c4d31f550be602b807e82c341fc048412f8a46018c09782f9210a3c0c0b087af231a13647d390f9807e024a842c4bf01063d8c01d8df91fb7054c03f42f981063d8c3cb8795231a3f5485c8f0302c3020c7b19271015607540eb9242825f12fc6fc819700c6148c0418f63006646843d087a51faa1e6487c807f03ae054c79c81b71e05020e097808305f204bc0b092a325363e047ca8df9053a4a8484280571fb612fc934804700963eac7818fa7253e12043d787b10fd61e64953807ca21f14b48874fdb897e3f6c7d3848102c20be4097929b1f2a37e402b92a31f020a7495082ed047a47443d787b10fd6004c3cc825301ce01f41a5814b254e049478151d1a44237e27edc16105f204bc9518f8125363e546fc829d25421eac305823d04ae1fa47ea90051fb5441631787aa9fb7058417c812f25363e546fc80572546)))) (q (q (ReplayFast.packedGroup 6 0x493429b4fdb806a3f6a9b4c51b26cf1e649b2c87326b54d8e2b5857725154d860d991b2a6bf20040ca535d810634f425f84d91f4a398c28d9359a6b24d6e2fa8536a6b300cc6fc53579f5614da69ecd3d26994d460e3929aa6930eec6a1c5bd032534f669e8d4309b23d7c9208f909a874d2469e80830a3a13647af8f911a863bfa9a5c16702be0e52985c73d0ba5350e01a805d0906034c6a18d3f097e071c94d8fa90cde11dc23e8ebb046e435c2cf88250b5a173a8fad1f50f2934f669e934ca36b3fd48c6866f104a024c2d68005236a064a6a0cff5231a19bc4128095012605d400282c49a7b4d249858d3d09b2398a69ec0830a3a12fc01984d91f2234f46fc8f3500664d2c7af81630a6e35049a88eba9a8303340f6822e9a7b34f46a080330202024c9a9c03300ba1ea43d087a50f16215c3cc84ab095a0fbc9a9807ea6ab08e40095353826a09fc1d381590f921f3c44d90450ff60f0c151823d058a19c4323530ba6164d3626c8df4a44708f4911530ba6164d2626c8fa4a6174c2c041851d097e13647af8f911dfe398c9a4934d019a3aec6fc853726a34cac049534f8ad64a2a9a6d34b1e6a3d7c02e80930f4a46343cc887100fe14dc0a5932b045e07b475d534b9e6a06c47af53499a7a350402e8483033e03ac04887a10f4a3f4c42b87810f3212ac11e823f00fe04d441183c30b66060a99dc75b0ba613f4348532b80ba1e847ea885701564c662f084aaa61b11f411b530b806600d471252cba3ea21ba926c7b710f14906069901aa3d71dac16480c9014e3af40cb930103763cda89ec1d701553ebe79c87f38fe622c27d5c79f10f11e0e3c187b89f4f039c0094f9580ba3e0601992409ec71d6c2e64f39847a095a781c85b10e53afe43b85389bf342740494d4f8076024a6a6cfd5101d352e00593269a93122c89e47ff808a1ffc8014083810637e2575c84b1faa4cca2dbc37f06f6080215ec26b025104be2b786e0810704bc28a808282e7213424a4083a6763e9c04184c31f5612fc96d8aea81072bac8a482bd032e020c575817325963ce20b9cfab00ba04bc57582bd032e020c80c80c91f2a011c99d8fa7007212040b9930b1f0105ce7d5805d025e2bac15e8197010640640648f95008e029c99d8fa7007212046a58d491a9a353c9518faf079e19bc0b9807f029615e475f812909fa16b4135836304be209440a8859249905ce33784810f2e1e54426882510ae125c0b985b50b6e12b430686110f02218c11f88a104c53afe15e81970af2173a041c0831ec60af478181991e722bac75f85bd0a5e01b4245812f0112140c15e81971a96353c26993189d7f3c0c0418f631f56017499d8fa7098600e47ed8797109a0af40cc8f390b7a065c9864aeba6763e9c01c8481057a065c09780831d7e015c8f5804720324cac05380e305a20b247d78f810c2a08f4292894b0f5e1fac426801315d64cd2982c7b7214d497601c85230986252c8448496a3d73afc02b933b1f4e00e4781925d1f564d248f580152622020c7b1815300ae4cec7d38039260a01fa8f5c2bd032e04bc04180a1014e038c16882c91f5e3e0411e861523d54d2602b80831ec61ebc8d0525d857a020c7b181991e72054c75f805726763e9c01c8481032e148c261807f0f2e1e547ea894b03aa2d6c00c925ca65b1c04996533b825e012c99d92c31e054cee15e819701063d8c0cc90e31e710af615e8df8a64703cc1ca52ab892e214c42a87f10f3e095c25dc00b01010af615e914926763e9c01c848126920af409784bb008e3eac02e84c325563ebc28b92a301423e040648f9526170a747f7823d0f2e1e543c087eb109a039c129834b261604b2955d3231f564d2c7ca867f057a0f3c955533d898600e499e52ab81063d8c9a58f9526763e9c261805d007212049a4812f0976011c6a48d4d0cde4aac41490a70f32403c42d87df010201fc24b932f092a12ac150829902a2183430880e701ea152c79c84dd03054aae9a482bd097616b42d992ab1e714d2e15e812f097603244135349825e073425d43d18e620f429a3c57d02554d167fc8256a68710bc4055341852a0cc299fc60b240d4cf67f786151fe54cee09784bb2673011c28892c2a39f19bc8e78686a66f20ac46f42bd825e145415e5335808a185424c533380c6148c05553318b2612da997c039092a01fc2af9134a657020c0f08f62857b4cac7d384811d7e04bc25d804701063d8c6fc803900ae46843d787eb109a0af479c81b30142029c07182c905a23e047d7823d0c2a004c24c8aeb8abe12ba15ecebf26563e9c6fc80831ec6015c29291a10f5e16cc240882501063d8c75f8df900ae46843d787d703c216cc0c0816b03f604bc25d8047039a209c05380e3063e0af4575532d84d640da995c12f0976011c961c4d925854ca626c884ea5f715f497d513d8a5a44f2993c66f05814c960c9929f031d4c8e28a812ea64314540dd80a0a63f0e7c38c531d83ae148c03180ab0f5e1f5c97852f7a5ee140a972d2e516b54c6e11e8012a62b4c5408a5319897212dc325858f25ef174c2e786fb0e5a1b8225dc4bb22924bda98bc4d3221d4c56004807ea62312fc88752f79f56020c7b192f71f4e37e42618f0300ba010c7ed8797109a1f5c097851525e23ce40dd85bd261b173c985c55f092912ee6fc930b0032) (q (ReplayFast.packedGroup 6 0x4e6601f8090a607054c0cc80eb022a1ef47ea8fd326054e5e00a80210b7a06ec0c98b5b014e174c221840310c91fe61d087f8a72b14c4804469b8dce1c5a349c69309da1a6a9c9c07b20b10a3601790cb051a0e523fcc2a70ff21172397c133041a056a396c72d0e5e140a9c8c4370e154e3e18281f301854e362608536a71712242868502a71314540e385cea70f12042638786a70b1bac38c53838e4e42429c0c06d0a5e4022857c71f0e151e3e374878f02b1105e20b90aea6ef1bf4857505d874a1c6482e845aa6eb13844398538a6db1ac446753538a3e14e492680aca69f19d434b531d81ae0292982c5090a7d493e0f285b3260a02aa727c0d3014934f63d2918d201e400c727849699bf00f40494c919e06233a060c4bf010634f40608df71bd632446f58cdf0062010c0228db71bc207348f5c2c9014d337e6f591eb201e21cc28d8cdf26b637528f5c51b19be375424b860b23d6378480193771bf547ae02482c90ed6029c0648197037607346d28dc7263a36da66fc48101a6071c860876b253600c46f0936d1bf5324625f8df71b2232446fd803f19be37548f58855222e42e40488db7032e15e492751eb807e12fc24b84950c16157c7bfcf6309fa48ca780c6752465337e25f8df71b2232449b78dfa992300fc041851b0cde337c6488dd49a8f018c0554cdf807e120466f855f0af212549ba8db699bf024c3d087bb0b5a173c0d885b31b8d0306060851d007212fc66f8f93270235146a380391e023dfc8f58fad05a24ddc3168621102a1d6c34b934f0b9947ae9a990029e03012416491eb014e073478053819f263d84069876b1efe12040e3929b1f5a4db633790030c2a214c42590b10f761a2c2d6930aa497492c29b536b837602929b2c04921e54b1e2e785d70b5a1cf43dd88a70d111dae024876a99bf12fc66f92c726a7403c9b252c780ba00e424b84950de24d6c437887310ae1e6425684ab1fb6488c0404ee1847e0a0c1604cdf80ba120425f8cdf1a4234947aa81c71dc2212c807885710e612ac29b924b1f2e492499d4ee1807212542af85cf0bae16b4770875b1f2d3b8601c8497090219bc80188251c9d337e01c8481097e337c77080472482073405382d105923d948018f4a99bf017425f884b10aa403c42688570f3e21cc25684ab00fe020429b86430b0e052c14a924b00ba198425f85a5258e4d4c94d8cdf19ba49229a9cf651aae354c069847721ae3b02963c1c70b923d9433a82d10d2d492e33793729dc300e424a855f092e182c02e8481258e4d4c770936b0f2a3f5442b924b26d93b8677093511e094db69b6937785a2481a9b6cf651aae354c0e384770b9e3b0427984fd26d94dae378807f01020e9c082801326cf08f49aac241047e201a9a9c60b00ba1e5c42c808126274da425652c7807212542af84970c160174240866f2006393c41285ad0b9e071c0dd8ee11e963c5c02482c9056203ac904d35504e5393e02e879710b201fc04084ad074e4b1a060c0c10a3a12fc72792091cc94b168e188c4a413017401c93671fb601fc0408e25029615e4904884d092e1254378935b10de215c25684ab2447152c2b3887b11362312904c859095644362c385a49e6f4c4c8d94e4f807212fc648d0db01e1201e151936b0c3503c6438935a818314740608f931cb212fc72780f11dea4ddc7cb805d1a4a348401c84bf0f2e21641f7807f095a0a540aa86432446065c92486608183147425f8c911cca3d848868f011a8a351c01c81c30af203042e78ebd0b7a015c4038f36a33b1f04055510d9a8a351c01c920910e244348c6805701223af40cb819f233a3cda904cd451a8e11dc75e805726ee1ebc29b8481007248249b78faca41335146a3866f01261e8423b87bb1d7a38d62ed80aa992312fc71a8c90a06b070c0604e358af2040402e803901e230dc61a8e43038603042e78e130b7a38d40f280ab0f5e1ec4426879910b6125c03f8081095a12ac09a83a70d7f056481a88c481e3040401c90db00ba00e4240879710b201fc04084ad095604d41d381590e1a1f2c078887d067e1afc1a086c70ace4822727c05d0072024c3d087a510ae1e64256807f01020e9c9624c9583624672648c039090212fc7278c951c4a324486d80f08aa713f434a40f180ba1e5c42c807f010212b42558135074e056413f87c90f9e1fec151823d01261e849a987810aa603c29bfc87110de21cc42688570f324df624b84ad26f702049b8c60b26d3190c14a86609c9f4da402e803909024dc44268497092a157c9bb8e431c9e38d49bcc1b1247716f42e74e4f9cd2182c0758013047a48ec7275377a31a353a9b8c05d00721e5c42c807f010212b40aa93712446043424a937590aa445c6a753738bb21eea9b8ce431cd24dbe23e9224a6db1aac1738fc6a44709fc240809121021e942b18105201e488c24b82a31f824dae44487f6a6d319bc01c848126d246344268825092a16b42af80930b9e390c0d885b31c694da602e80390f2e1ebc42c807f010212b4255814b02aa161c9628c37186a390c23e84770efe169470985c9256f4adc11852c584fe120446692c50f0d4d3627e85cea21b00e44388873231a21343cc910d012134f669e934ca6bb01a480a4d3d9a7a12fc041935d09b23e947c8805d0a364da47ed8eff104e032475d85f52342) (ReplayFast.packedGroup 6 0x1de64fb873d0ef127de50a808d011627ec2f385df12d227dca81c43d2a0305141014441a63e26ca1eac3d508820cbaa7fc441060d53f63f88788a9f71b9438c54f98dde0d5aa7bc72708521c2aa7ac3ad29e71bf481b54f1905a4242a77c16f12b153b63919090a9d7110435654e98a3e41de83b9182a9cf02342019024a23740147e982c3057e138c88d54e5912623522a4c54904b14176372905ca9c71d7c2e9412389fe13bc046808903a6048c2e654e18066015c970d2e10101537e1d7870104ce0daaa6ec4d1221d3f663d08fd50f521e2c7ec51ff8a4647faa6dc4150ba953660d183bf012e0fc488c87a6a9af08f412954d58a0213bc04483af04c20b8c81b87010dfa1a42a69c2e706695346381812320a9533e3ad82e0a99b1e6403e54cb8ece1a5a491c2ed11d202bc005816f057d24864918921005d45fe1da822922fd53263758153053a520a7f0c1ed035e3f84050802109ce02faa63c5790b5553160e891d0a98706ec05354c186a62a7aa17d42f0c3119461558651205152fe3ab94a0a97b03b4099817ea87b0164a1e54bb897e4b6aa5cc06d005d52de0678ff0a96b3f54474501983664062a59c153053a01f29f4c8e91faa4fa2a58c0eb261d23660d081d708a6054c46c51a58a4a4692a54c51f11d1474602494a891b3236410b91d1129552be226841ca95b012416980a2a95707dc07a92e2a9530b4c05354a78f3221cca52c5f50a79528e1db82b6a9431d34370548f80ba1314a4788cea93f024c8c68871290952761d88364a9370c040649380a9330064053549789f600ba0eec05f03ba02aa8fad1f500fd52560ea814b0461524e1809394a2bf00548af54918a3e015c29c948f9f560202a46c42b1015439623890e4a9170714166809e83d703e40f5818ea9130ebc1b2548786c209ba29dc51d0a75521628e853881e3146c078455389d6154aa41c39f06b15206298806d0ca612e2a3fc5870b4544562829114a8fb18c428b82d7240d47fe0318fd510ae47fc056547b8cde0efc27287c70fb61e2ca3cc18328ef00349cf5003808a400c429878b2162185411e866f1ff64e7c345834b07761cf421154758a2e0b64052547388a60c62a38c1a9012d51be358866f0a7622a64548686a8db00e42638494a8d700fc24a546989b215d4a0b54678bf619b48e18262a8cb3b8413154638a0e14faa30c527099e1502a2fc05d0959517640a85cca8b7065c3d154598c621a4aa2bc0d906e93d8e3ae86928d7b144c7b14569a6860b122b2c5690d7a159295cc06f25715156288849ea47706ec91d5453876e05a2a28d1850f41513e2938596a89b161ca25c14b0b49512626380570a3e1e843d28fd50f3202b4055808127f604cc21a827d074e410aa23c1a3230951160b18128a887015c28f9357a6ae01faa20c8d10b4150fe02e84c300fd50f602d9044a8770ac413854398052006c0955197809a465c13b54378546415c38c5435813a0b8258fc35910362c7a9c2c54b0acd2c7e46a938495a707dc4004111963e04440868ad29723427c0484ad382162e42088c11115a52dee2458b7a95cf06940d38e6895a30d4c568479385321e4a572c0570a3e252c85593fa82232b940888ae6a867066c9cc51dd80da14bc25b4b318a5a4772596cb2b165a124c598543184ea0b72a17c88911a950b612883f2a857132c24e5429898e14daa10c0eb2841509e2698666a84b14342525423809a04ac0148274a8430efc0be541f83ae252c26f817ea83b148c9d24a49944a29040878a48963f2b4c58f810f1659506e28f8536a83306ac04854178a1a1272a0ac515038e0292a09c1cf025150463748718a81f14540e880a696e72a0429a8a7e96cf2dcc5b38b0107b22c125b3cb7307b60f7c5b3540d80ae47d404041ff86860d240ff540b81d600ec9ea8182a81319343558307226301b489854079896500c606851d01552dce5818b6507ca2dcaa02cc8d06a6340aa01cc1903ca30329f6c34506864fb2a00c7570efd10860e48420908b203442253ff80723fcc9fd53d382424f4a9fec1c30b06013c09653fb898e00e403f53f98a3e02b2856c51f00ae42b405653f780ae017463c53f598ca015c5ec51e786860d248f353f3807200dc68653f183924fbe3af85d0a7db072423a875f083d4fae0cb85d0a7d321bc29c51859fa63f542929184a7cf1f6c43a53e5a31a4f8e4388538a7c30eac087878ea7bf125c7fc825aa7bb188440a53db80ae018c6ca53d99c1603ac7044161807e05820a0c141005d4f5e32486aaa7ab1f6c3d38096a7a71c0c1b54b2586a6068459247f988560c2c13e87f8a7a30c2c13e9020a79f147c29c53cd80861252585cb0d16164f2e3428b10a63f1bac98f53c9807e422c24a53c78a3614e29e2c7130e221a9a9e1c06300ae37ba9e0c037277f015c04053bd80de12e29ddc04d02491e1e2408786a7731ac49a953b789f213fc1c3807321954ed68448fc69d7f0c5c2ee90bf1d7d4c8e0268129024e0d0c99144b38b2e12cc2d553b38a5214fa9d8c6b10a7541de02b9076a75f1e9480784950abe17422ebc063095917462e884eb0bad4c060cc9300a75b066c04a53ab83a20b3405253a99fa605f29d3c1b116b54e9603184aaa74711d411b53a18d02125a3dac7a90f6a024c00080aaa73f19bc162539d80ba12aa9cdd0a50929))) (q (q (ReplayFast.packedGroup 6 0x3d40da93baab3306ec0c8c5bd0321565e30a8686ab2b1a2439e95938a2a06ecac555918eae1b82352c1b30d4954ce28a95328ecb562c2e787651029563eac5958d8eae2052ac5c5d30ba215dc40a55898352086aaa0c6752a8152ae2de94aaa5d316f49745587835206ac77342fd85fa030c21e8332ab0b33cc64f8bfd02a6021293cc05524f2457aac1c3952a8e04ec2d2442588e21092ac0c4eb09fa1a5a8b5c06b22d555fe389871500da12f2abec1ed032155ee0d181ab1b5d55e60f685bd03622d6c0c8802111c6033417e81f3017955de01f95759bf214e2ab9c4c709823762ab8c713097949fe289927ea5a7144c34884fd0b993dfe2898f7ea36703d496991b2aa6354c49a0556f9b7a4bc46e6556d8a3a55ae2d987baa32f0d848cb82712ad3052c14a8084aacf054c7ed800902255536157954caacb16cc0ed8180aac70d0c1a28422aac30d241a28192aabf04fc09d93ba8f5b1eb4a36555d817e07d48b551438eb6450aaadc4c10a7155664328192aaaf13049e35527837a549aaaac1b103da2d6c01080bea74b14ac9d2545d8e7a5172aa9c1bd2285429607a81b5009a0d84096508ba116126229dc5f50a7514f624a90a50a793f8e19e833f007e3f8aaa8c4eb09fa1a62a55c08b21f606dca55554f803a00b4137554d86b609c2aa5c701206d483e85b920eaa9301a405f52eb80aa4baaaa3c715028a0e52aa2c7130cc1550e33a86ad0ee60cbaaa0c64d224954fe0cf817c88d711ac19b553d86c209c24d9c04513654f461d093d0a49f149492752dd89b24b72893c199224d4e5e28a9396a7ff131c9ff52938b664a4aa05c19f28154cee289933a8f1f0eac3c749698a4625a222dc50b08b553d63738718a8e300cca385303806a4c0a9dbc385276d47e616591f89fc3031c7f0548b81a6522a2ebc5230bad520e3759482a75714549d552c3809e4b0a98ec50b26394e3e298938e8d6f14c435b52fb809e4bea5a0cb41092d531628a94c4a9a31024a68440b881653d2a2ac04b28a94f4e1d893d2882f1bf420b51a38cf6468aa9dc2cf29953d8e1678f62aa733f440c25537aa6214e2a65c513299554d63c08795010154ce2de8b7a9fc7024c7f182c4aa63429424b552f82760802a96d04104a5549e2899526aa5716f40d885d2aa531cf42ea55278b7a1d9c2e955258a4e518a98cc8712681351e6a393192835548e3d495218f164e7a832c7850f61119683286a683df07bc2328232a90f0134a43551f8e7a1a32a2dd46b28b64e62840c4812101547628f848106820cfc02b84c7007214e43c68878aa3714443b544a38096128aa8cc047039a545e28a80a6aa2b054c08950fb836e43ea19dc33f067600f412955138b76189aa88c05d27f5543e28d84c528bd54362838ff0aa1716f40de85d4aa1319d435555078a0e5182a82c03f21b553de34087baa9df4d04a73d3e725e153562608ffea17721bc7ea88711fea42eaa08c18f09e602fa9e5d1d310e14e962848544a707136ca5b53779fae46929add18f01094d1602b90d6a68314749ad52fda7962c32972c5032247123489152cf8032007497252a18a2a073407a85bd25424d82392c5f10bfa152c39292cea5e3066497852b180aa4cba957c0c9292548ee0a9922783324ac2454c8a9119d470601b9193853a523a88ac07d0016095a82fc4d720bd418e1739340a0bf18dc88a504f8c161272588c4cd018128562de81b1222128463179468941b135c9824a098a1e12fc31784a093f7143c91349f78a1a4bf24ebc84b10aa403c7ea879f10e602b4040830d0a71271e28a923a93674d1424b498f853a015c01b88c292ef21c40058ff5264d25a626193a492b3012c2ba9454927f135442749258a4a02aa479c047014d230e040883f8f2a3f543cb8ff5118520860f092ae8d5f100c92246a98d5e13d435447798a2e029a393c3d716020d941b683ad0dfa2c141ee8b108d4b03d40c644ef891601c48e0445b81aa1512220c69f0d4a140a090c70302424bca1d2c3a90e31048e091898e84270eaca08412384260f5c1d289d7141a048c47a88d707f625dca6a844087f70ea438d4123811a048c508821307ae409422d89c6874b048c508821307ae023481289c707b226cc1ed895926ee24fc4fd8215074653544bb83a5142a10cc504831108ba20fc84994f6874b02340918a1104260f5c81289c70ee6275c4fd8a0d14120f6c21483d909de0e944ac898f1366237c9bb94d5209224fc4bb821506221172109c77907f6275c41089c70e4e084a3bcc7790246284404494cf131d1de61fd89d706121de4393c84311ae13be50683a50e350fee1fd847d09dd0fee0918a110ee628541fd89c70866116c49288f3105e4e0c8318225045653bc4b443fb811a0fec812445b824628443b98a1508661c9c3854213885227ec10989f708b5084e0918a110426256420c898e9043048c50894e7131d1de60468123142240944e3842913ee1162277c12314221dcc82f89fb142a179c4b44123941a1b940919505232623aa091c5010e7a13bc3bc904f13ae1a4441089c701120f5c1f083e3131e26cc4ac82e108fa048aa82c779141a1b9441089c720bb1c8c3a2504f8ef220844e383dd085227ec827893f042a4174506504f93f61de441089c708520f74046808b141a4174102820f209e25a24fbc3a51419) (ReplayFast.packedGroup 6 0x23142a5889d28ce2304344872110490cf629e88ab21220b9c4bb91490d62529401c86b1090221c443b8873212e3fd442690bf0f3251b424b91710de21834337932705861a2418b800b1fb64fec1058831003201347128e29067a146c4124831807221c442684970c1a182ca3686f110f21f9c439879910de215c43b90bf1fea1f5c84b86b1090219bc9938689062a0c5c0058239067e0a547ed93fb2992239460a82150a3620c44124977a2921ac46ca90510a3625dcaad509181ca14c429e88ab2702402400a802300aa414401c86b10cde2d043059091294e53267ed80811c520a5447250918d62146c51650518d6212045dd8bb71b2a146caad866f10e221bc3dd90971fea215c7f48689095612b4308860d0e42424229ec0e51156392c29e8e611b32395c14e8a4d05be08f453389b3056e0ecc1d783b70c2e0e5c5438a7d14f228ac38c845302a641b229ec0e5115614c429e8015009a402417383052a9128b601c88cf291e21c443788730532213442b8799092a125ca2f939d1fb61bc413193851102228a29ece611b32392c07288ab0a7a28b417383052a92583473482e108a629f423f83b5075a0ecc1cb8a2b150e29e453394c920a21c6ab06ca4d0a620d84b06806901e602fc09d9341025621c42af884d28d958361b08c5104f20e5423781650771552652685311cc236647258c511c5a054caa491871cd20b845738453147e29f48bf8a2aaa9355240ea81f51c7a58349a051878ebe0e54237877e945b398429882491b32039445590092702008c02a80691ce6146cb058a97145a461c1708a76a30f09241eb836120a62a32516cd991c9638b40a98a2d27fe05a41db83b1230d582e01c830d05d202043cb8795109a215c24a849728be57b6378955f9f82098c44d88908a7b14c4725960b05ce0c144568a4d0a6200e4628853d218e02fc739802300d2233ca47839510e20a541ad884d24fa09d229ec0391c9657b4716955f214a157c2fa853caabf0d840e7955f03f957b60ea803902a6583c71e85f5294a14f443c855f0fce57b2b07d4a52c1b21c443987d71fea1e64adc8fdb09c642cab05c03920124e0401180551ce6233ca47887110e60a544268799092e3f6c30588e51c5958262d9947aac0f1e2caf15605ab2a214a3ffc7ff2bc5580eaed8852900b201442956018cde3fa45a088a7000a401499355ff8c2a26caafec239264d57ee0228615168157e61a1834704e957de2cf85ccabeb16ccad055f383a20b7204fc1cb013d57c64399340abdf0a5433355ed843256dc573414d8c16239209cc0e900ca05342c58138abd71854af4c0452a613afe17395e29c3b30bc2f1956b1c6506d60da819291cb09cc13a836105c116d62298ebe867b0cf41dd83d70e4216b460a95e91c3a16d445f88e520b957a60de8192abcf101c3bf55d783b6575aaf2c043092d42462a891c328c920c6390854d118220f445f889d106221eca328567095a002c993939f05d64bc484881a7226d578e33791dea6eb3ffc0228615201e4dd45a055e1828a07f2aefc3612825575e0ce9136aba30c148d548ab91563ebcabf8c01098635caabfc4c709822fe27d7c52f2afd2b667d78fe8915712fc56c88ab17fa130c96d8d6e9157575c56c88ab1096214ca5d95c7239e57443f895dd0986573eae78f8aabbb379c02295db8c2a5656858866f2b2a3fa2ae8d1a3239e1204aec84c32b265742aecce030a4219bcab595931b99573e01c829d2b9d575e56c95bda97656f2ae7c6151e7156e60cc908cab2b1e2c3f88f39061a477a56cc8ab201e21cc26384c1297655cc7028def0d6214ea455c491011622ac1c38379070a1b4c36e95951afe312c6998cf317fa130c6b7848b00da432c02480471a2e190415b8c9f02d20a7430a815315b1565625f84c709824b6c5fa48aba9765654ade88ab239d4d863378f390fe71fcc34551cf9f6e130c70348abab8e124424095cf26c222ac261903b1b9a011430a8521222b16ccadc91ce91573db47018f431f1600e414e93350c2a157c88a88ab1e19575607980f70b2d22ae0e686150cde3ce42a388ab0d16536e39e85d0a22b054c97887dd0fb21fc43cc9114a6c31244aea84c326c240ea950d167036614542de951929b64a82aeacf8b26c356fc99a4243836603d402482d306c2474404f812509d605949b080b10485574e2bc94c52541573eae384812b8a57442618ddb2b9e3732ae8c4811eda3d0cae7c5b3298a573604183cf2b41572e010851503762d6c05880a0ab93178c87d55c79be2130c7cf55c5a346564eac9874d0eae419c4e355c38af24a82121c0f50092022c27484eb005e4d8412185e2ab8304ec07c8b5aa9871454a6155bf8abe271aadecd97098639c2acbc66f2b2d56e62d9866f047a55acadc55bb8abe56daadcc7e9239a0c3479c55b7837a4fbaad3c34b023909e61558278ab2f569cacb55958982131ca5d8491090240b4ab98e051bde1474358853b10de56546e595b58cde55aaacac6b10a7621c4ada95951bc956d62fa861528dd56ce0dd95b18b7a1752acad1a3212e1ac43379594ab5f55ac43755ad8cde55b2ad5c1a7043956a618190298c9e40a2ad3c83923bd45ce0a992f1033203ac8b955a5a1621a2a2f7c1db0b6617baad1c5b324164bc2ad0c19d28f5567e848882f0f7156762298082ab37)) (q (ReplayFast.packedGroup 6 0xaee15d93408f1b430c5d142bba292090c6aa82bb10e22134a36855f184212043c68b270d6220c2593c6b1164e3bba6aac2bb048635549a052c586a6094a8b1c29d05323e34aaf851b28bd44c6a888085053a3e326aacd55229200e4438884d092e51b4378855f10e61e6443788570fd63894a8c8ee1053a08f412980850696052ca0982dc9dc31c1c7c64e259de63fbc7874d5590e61e640a98fdb2a22021402a829d262e3e326a8c6b128e52e7e14a948e96834e74a26951085770aec5a08242964f14745934b41a98a1ac45a090510a712d062408871109a51b42af86b10cde4524a6283cf1dc12c9e84b866f205e209439e85ad174520c628d883091231cf4817488180ba38923c6c871109a51b42af88790fce21cc3cc8ff5212e1ac40a98fdb010a002c02a866f264e1a24173830b0e7a3f140ea93eb042d1b1e2af94228577090c15d93408d83468c2bc82ea8c1f0efc0ce8b2687831d5c2e642bba98a145401c848110e221bc4398879010e21343cc87e728da125c2af82bb0782183c36081cd23ce1b1a383c51b00ba517c04082992abd1b1e2e791a32b1d1b0643c87e7194a468c2fa95d72b263b6a1e0c039092e182ca36855f298a1454298804902a63f6ca88808500aa0a5418882e9034e559c10b834b03aa09c413a80bf013a0d1c12282eb8ba256342e742bb807221c4426849728da21bca62824909020f0430784530de2157c43c886f10ae21dc85f9473062e0a8414c82eb2abe543c38392a116821bc433882bb0c36224444b88810ace1b04363854f287a1e325a0d56d22923d12383d1491e1d183e378855f110a35447828d5525423cec30784e10ce219cc898460fa54255b479d43c190f21f9c439879910ee42fc0a98fdb2a2201541748453034e085c0ea91591f890ba698b8fac8487090c6048bd51f5e2fe428d86b10a7221bc42b8877217e21c47fa909718422f745cf8707090253145f48b4122e2001400082e90cde3fa49cf84ab095a1eec13186110c1a0f042a8c5512385090e1218ddd0c1e30846e8509196de414c5c4460f9bba183c6ee8ab58d625212307c86f234619bc5e884812b2655b46e042438486183c6109341156a36cc610934110de21c44268ff5090219bc8b1855f092a00149cf83bb25d242428b1d2a1212355b46e14ab58086308443887d7109a12542af92f1138e370a307d3411bd20114438884d092a125c30b860f10de22142408ab50a3a157c6df92a11b9e4244339855f1b7e4a846e78c07180644c62fa85ef10cf152c4339384a123301c60192d110492ad66f4804510e2213424a855f106a1f5c55a8de9020237ec16e8453034e0d4c1f583bf0e4e06ec6e74ab5a5e256dc6e7424384861ac455a90910a712ad6121851d15694246a629051a2920f3a55acb41000a010c4388ff5090219bc993939f104a0b9c2d686b110e2425c33786890e7a0eec437853120a20efc55a90911b5e2f2c2c28573118e468c37050918a2a06ec2e95051a98a36dc974956d1b8d3b8643890970d12209439e85ad15692e8e28a81cd0ba92d0643884810cde209442684950d62425c344873d0b5a157c55ac5150b99090e8a482428d4b04b401482768af704143c042439c0a4d0412193410af6010c4138dbe8af71a9433886730af51a9643788570a3614c45a08ba325d612b229ec0552011090e702851b0a623014438886f10ae221455a80050002010c2568dbf0c8614f427186690d561a9c05b87690bea17c40ed8dcf04861114352453d9fea120441285ad0a792ad642b884d0a36301c6018249092e12543788ab50ce219cc30d8891117e152c61bc4ab0952019caaf4ab5909a125c24a86f12346215c7fa851b180a0924a628dfb156a12b400582c5077e564c6e7457b90de215c438884d0a36092424b84950de230dc033857b2abe12a22bdc871109a125c24a86f1180e300c124857a986f21c44268497092a1bc443788570a36301c6018249095615ee2a5857a974721c428d886f10ae3fd45a090b309592d06438884d1fea092424b84950de22ad6770955e8a7b53146fd82c507760efc6e7843783664b9a19ec8ab01ca0cf41c0838d0e0e1c447d78bbd1846314c6198ba3188e00e4358936d0a36017499e948f10e221dc437887318560a54150884d217e215c3cc946d092e4e74a888fdb0abe1bc430581350296305ca118361186e11fc2299171156a2ac421b8792867b22ac29e833d1b1e39045a08e4d00721854a984b418a622d02712c51b007221c44378873109a215c3cc946d092e517c9ce80810de209fc2a5946696830394526833d1b1e3904617853d115619bc712801500460154034806d1cba2d0487f830504f24d0401c887110e621343cc84971fb6182c4728e229c4b293405f8b41262e397270ec63522712d0628d934100721204438886f109a215c70e849728be0acc8b1433d867a14f44558c211b1a00e46128c290d6219bc5a089772292394a610c6b126e930762979130945b065c1f5483180ba28b219ec53d0d620394455833d183a362c610883105ce19bcb0089772292391a60ac04d11c925de306861100721ac4240936d0a36523c438886f212e213441288570d1251b42a68721258a517a418c0391842307435884812702391c9b6851b291e21c44378299212e213442b946d092e517c9ce86f10c1a) (ReplayFast.packedGroup 6 0x3d6c01c90271e6216f4ae981bb1df6054c2e7855f092a404442a80090f3e3f6a813d4c501061204afa852122923e7a808c495204e5292664c49720221a2a662c23921bd1156a2684551ee253246628ee7009233dc6798039090214542bc81cd298a574c78e85b3199241443cb807f029604a40938363005603dc0458531234644e490b50519ee241448e94cc980ba45247b64cc5a98a331478e8cf719e65712662c083034216cc0418f7109024144a3d4b2b83b651ca3f1c19d2bb11156a26803922ba12ec22a8b2b198a020c22980470af20734ae18f270fc61e5c3cd87d70fca44d2662c4bb007212042bc92a11e4e16cca1e8cc5029601fc3cb91d30a424b32662d5190af2072ca0984150ba12cae22a944d22ba531498a87970f2a1e6c42b87e50072213424b860d0c2212542af87d70106114c0238481039a574c89a8b2b229233146648f43079e4e749f584aca26b076c0ce9135243d4c56a268455298a020c02380390af20734ae987e3165601fc0a5812701e603dcaa484a724a12cae02e95488fc7114c0ed85b3033a1f8c0a58129024e0d2c073817f0fba20eca6d83f288ab51348ae84bb007211540418453262a3bc40a981a722163c9c0dd8b2b0f2e2134add4b2b9de2054c7ed805500ba3e2c29784d3096e2cac56a8593076a05a298ac08322ba00e498a87970f2a1e6c3eb884d10ae1f9424a855f2b7e56344e38ed8ab7f114c0a981a725e2087410b85e50bc2271c9ce9548a62b457498a8ca1193e5634ae28ed8ab7756fc24a558d89024524a2547e383b601fc10b80090fc61f5c90f53158106114c01c8153034e3f6c885805d2a92271c2af8495204e4c52aa4d1491e85115625d803907ae531468a8d191de21154793943d1fb61e5c42695bb092950f602e92cda2923e2a22ac153007245cc97881990ac61f648858799229e11542288fdb2ace50f49665237a2923c328aed23722ba3e3a89ac21701ce44d28aed5cd1e2215e40e68047053a00e424095490f2e56348ae55499fde5522ae6c29d02a602143cb87950fd62134ae655df801a044aae6c29d0072120411e825322923edc02e87810212125291bd2372b9a3c42aecd5d70fc61f5c4bb55cd8af20734a6295d301063d1c22981db033a0efc4bb87dd1fa620ec3f083eb042e0d2c0a58128a46f00e40a994c50106114c0d3910b1e8e06ec4e3855f2b9a1e5c3cd80870fca529410b80e7246d57367ed958d80ba55268a48fb6a217076c88592f0a99300e47a894a7ac063ffaa52c1a7022951ce0ce8216a8cf00a49dd44bb80723ffc30a829d10aa26cc3cf84baa2bb1fac11e801304a6039c8ae544da89a212ca3380451bce51cc7035467a89a212c4298e071be2519ca39cc0117fa12048d191492bb1519eaed8de6a89b37c47038fff1bce376c24091a3229230047038bfd298a564c6e6944b8b665732975c5792bbd495612192eb24a94dd613c8660a5d71484a2652558486365c01c8e7501ca22ac9758853109621543c588570f3e49548a48e71273a161c724807f02963f6c9ba8e2aa5d7090c6cb80391cea22ac24084970c22183497587970f2a215ca25944da29239c2a25cc49189a39d49ce945f27d716249bfcff50cde474ca3291c38b62470a975c8ab0486365c01c8e75092a157c24b860b1ffe3954072848125d629347248c4f189639d47ed807f010238ac0a582952bbe508c041835f2b9257d471d52eb80aa017498b8e70a4ab14c47f5c00b00aa40241739326867b008c47242439156090c19e42ebab7e51b2121d25504863fac8a4851d25d63d6402e82eb1e923ffc4258857273a517c2c386431e923ffc429878b1d7e14c47a48fff10aa1e7c30a803909224ffc040814b052a1aac33085a50cf64782175d4c51eaa14543378cd719b612048d195931e2a55ac2d9884b28f651b40cb855f05d54dd62bc85a49f9b231413f81571f994bae28e934110e221bc975884d10ae22142c3946d273a157c2fa85ef138e3cba975c871109a51b42af88730f3221bc28e8481138e16940a595112b6a3cba92ad1490486374c7f592552bd6377a92ad3411bde146c92a52e78e720f4a92ac48110e22134437866f2ad63714ae98db52b7e4f32861c55f28993fae1218f5d1be63554777d34100ba146c01c937e9aab45247d04ab5833a25de1df95648577017428d803910e221bc439884d10ae1e64a36849728be4954040424385762ad428e824305761454438884d28da157c84b86b1090240bc7f591d28dab041402e803910e2213424b8873090219bc3c2833f12ed0aee15d82430daa35548a48f6e9aab3d4c29880390116146c7f787970f2a213442b946d092e4e74a2f855f0c16161c32186610b4a0edc15b838f07120c0c035828502d20314355804709f600bc07a81fc8dab0aec12191490da92c9e0e685ce8dab53147b2824919f633fc01c8f6f079e017436a88cf2346582c593879710b25444040939d28be052c14a85870c861984ac9860b0b4a3c7c24b8579077e212c7748ba38342446a593c51519f633fc3eb8ff5109a51b42af89c71e3e0efc15f82c3001a138c0c1819705d51b56124803910e221bc439884d10ae1e64a3684970de21c1a365d46d2a22157ca2542bb85761b54365839107021c4c2488b27056e19043304b278e220e341c094c508fe1df2418c10904a5))))) (q (q (q (ReplayFast.packedGroup 6 0x365c29085310072120406181ed1c7622ac72a8615222922ae11a824321ee14c406181ed1c7639c473a8d970482008c290938f189e312c526920f00720acc73a84810cde55ac42584970c1609d4828827284834e3c6278531189629349078397007231246268481017e40240ea81ed05ce14843378e3b0b6655ac8e991cd214e212c42c800d048208fc3ef8497273a06143088589115543de11a82431cea365c8a48e7121ee0084058937d28e74e9c71d537d8a42017401c84810b6619bcab588250f2a212c42c937ca187430c9ce50f7846a090c73a8e5f1b2e12ec72a8531189e312ca268e3b03da03141818305269607b48ae81b1005203e4118839504f211b41d690f6a89b148402e84bb1caa00e46248c4d090216cca2682e70cde474cab587c7239a1e5c42c884b0f16090411f808100fe4e7424b82c3054204d42c4861109b951366278c4b09023f140f981f1044a088c13c881d07720d7c1ad8e2b010650f60d0947a9a0f15fc1b1812a96831a8c3304235848608d45a084c70982341ca08d1491bdd341e26384c1258e1ac429880c721e60054024900905ce565c8a48de49683090c11a8d0716814fae2af946ca11b068484653a3802a006406381ed035e5042683c039018e14c49d193eb21e600540248047017e07540f6851d018e505416e93ed185a32e46838c8f0b6647ba9f5d3a30d62120428e853910e22134a3693e38abe4e242d691d2a74743cc02480c7149a4e3ca0a82dd27da4e8c9f1934b00ba3ebc6bd53e3818e29349c793a30296059c9a593ff056e1c4c3058660a747071c06393a2a6ff06fc093531586be04a2618c3bf14852d0612182351862031c298938f149a2f945f08b40a4970d7c1dc4c3198624b1c87980190062012428e924aa58f45247024c319862146c879801900620124925c515038e457435884810cde4b1cafd855f1b861254ab5884a986330246028c2d818e14c49c78a4d16834d2c90780c721e650540e38049046e11b416e4881837e08da11ac235098e12fc24892db205908d611a8243262a398428e88812292397428e84811682212c807885710e6492c9ce4b41a292397428e8039185e30cc7ff946d092e39342af868123462d0471981ed03624e9c2e880fd297d2d0624085b32ad620a43ca885b168123860d891472aa9220644091491cb9220601c8e61186230b42408539291e2204438886f10e60a54470956b109a1e647268e3328da125ca8881ed111e06c49d3855f0c16052c2e88231003200a43e88274a62b08d46c748e1abf6398236ac1c3024d0aee18288e0846b08d412182bb0a3a1b52985c79910ae2d02972c1ed0362451c06246d580721ac429c8871109a125ca3686f10abe21bc42b848122924b9402e948f273a12b436a9222a5cb425c972902f0362536a36ac6b10a7221c4426946d10e61e644378857273a544438786d4a5cb38e4808c5b323a52d7e886939c8577314c628851d20220084034806b00da45747398e3d0576433c3bf877d0ebe1dc47e48e6926960b845af8e5724ab3fbc3cb8795242f213442b946d273a157c8864b5f80da39cc02a82492c160efc53d80b316bd0aee28e80390a72523c14e82baa023147401c9011229239cc02e92171cae3fbc3cb87950f32213442b887328da125c9ce84ad2852157c30585870bc2190c9f885a50cc239a4172816302ce38b41b282b706a62cf41118a4ca42f452412492171c5a070c0b1804d0af2049caea85a4a42f14c46288c530116485c182830326961a7c05f85c50462495486785bd03d5171611585c50efd495671e823108ea39a41709023034244ee1df8b028d3f0c0c298808b03e202dc867913b046e17163be94010b961d342e2869f25c9485e8a48e7300ba14c47e29009201607b41128e3d0efe1d7c73482e10342582c57f50118a3a14e44388873109a1e64a36855f2022395c14e8fef010a39cc89ac14b09a616aa808c2490a3a14e415d91491ce508d66cc82351842363211acd990d62090c11a888f1b1214742d993e3095f12048e942359b322ee45de8243095e40440358235271e4d2a11ad01100d601a41218d99095e2ee45de9135216e0e542348234a26b090c6cc8d87202212bc89a515d83da4e9a89ac51d1b32120429895551b1244d4ada884aa26b008c00a8043092e182c15990df84ea457c828c35b05c140461218d99095e40446c35027836208ba808c51d0d622ee45db8bbb177a1204298938f149a45248049555017e483c6ca82e71b1207541cb866f0b6603acab584e52c0247348e9884b0fb61844306800b047e21649e6818509561584455c58b09b912be6c3851d0d6214e4438884d279a157c84b84af044e22442e844af9b0e010c28e86b10a7221c44268497279a1584378855f0c1a1474358853910de215c4388481095d207681488e0895f45246ca8bb7177616942c3937f095111563af877e87871744a798128848722ac1219255289a11547ad90111f463de405483c3095e3cc2406c03902a60d4c0d395df1ff512be0dd85bd0a2a185401c866f261633221e1cfff10963f4c42987f10c2a00e49788efb008e07341e1819d243e15e425743c39ffe214c3c587f10c2a00e4337823d1e72578c66482c51ff60a5c14f86ef07860d5c17b880d103940060ce815306a64002808c4551f465134a6280830a2a) (q (ReplayFast.packedGroup 6 0x754173866f264e085c005800d00fa045418885f2a4af12fc01f80930f4a403c3d08fd30f5242c404780e5149a30045fe925700d249e424c855f258e0c1494a8394a58f157c5fe8ddb01ca293429890ff23864a56337868b0e7a16ac1da877ea4f312fc94a5257807e024c3d490b10a62402433786671fd7199430586a30d161cf43ba4cf186ba413405e803f01261e943cc87a10f521e2c04780e50a6212043c3860b19e20cf414a91311fd64372898c2b3011e039452685311bb630045fe8e03239e01a413c830521fe178c8988dcca43f1484ab551cf97fa30045268531017e40242f182e7264e3734828c00d22c50cf602680e5067a0134298900911ca0b9cafe4cf1817a0d743c3860b007e024c3d287990f42215c6788dbd1e1a0fbc14a8fe38cc2190c67ac52128bd33c682680bd06ba1e1c3068611279200fc04780e5090215847f180930f4a1e643d08fd3011e0394526853100aa01a4678829505664374ac28ddb1802470c96b827899e3182c04987a110ae3f4c828805501261e943cc8fdb19e21e843378cf4a0a3008c00a82750686457c02a808f01ca29342988ddb239e43fc82891c39802178cab74fe3a79215842af87870c1a1844305803f01261e943cc87a110ae1ea43c58a4d0a62120405f900905ce111c3378fe3264e002c67a8c0117fa473c159958299eb215c7ed90dd19ea3db4290945f0f76470c46251cf9c0619845a086430eea12b43af83cea09b0d7405e91cf243e381a44bc5fb0de2186c8268896a43f3edc91f803f0126148492b516383364f5434f513b868604aa898c5212b693b86af18ef09c4b165c2d04d558b7a0652209c41305c91a7e0cd921e86bb0d7426384c10d3e50425efc35316d51a7e1ae84c1098e1a7c35892c691df1be432047318e3623bc385469f86ba52ec05e835d0982131c01f8e0501261ea434f95db1bc91a7e05e803f06ba131c25f84c10e62381404987a9217e1e845fa957f0902468c34f8bdf00424574ad68dca8d3f0b9c1818305062e4d2c22685ab0d3e08c42e4877e97bf14c480480c5118e0894111940120ce16aa398d149017a00fc049918d10e20d7429d95728be7124c343435d817a17cc1ae8d55294e1cc45ef4be38b5655a433347318a3a00fc04993870d02233469e914909021e843dd85ad007e34bc6968f77234655b479781b12afa45749d7873101fa56425efd1490a3a37bc5f18bdf1af700fc240878701264f2485186110c1a1a043d087bb10ae15342d885d9118212ac254889d00ce191a6aac51d1be63554459c03f01264f243d087a50abe4c2a1aec5f3017a023c072835d229200fc4598092986f146c69e48b3a31a21c401f851d116634f49a08f5891674d046e9435d949a34e469d8f5d2632065c0d4819b034a3e5c7998efd2b9215e40b2835c8be702f42f986b128e51c9e0e485d08be702f4a6d85f3229200fc39380930f521e843d287f110ae1e64807913128d6125c0a5855f0de23b848b190dd0016094c1a5810f1c4a1e3e0e181288e4f51cc01f808f1bd2337c3d487a127921fc441d8fd30abe4fc46fd82e50e4e068c0d58dcf111e36fa393c55f27e237ec10287271b7e058c0e1888f159e2c3c6e7878f0b6652f2393cde9047a04041a9825306220fac1df87270362373a2f9d1490be51c1e23a84548be7536c05e8c370a62092401f809327921e843d2855f10ae22143cc900f092e1bc43838d7b1aee147489d938f149a483caaa934b06fe11ec7a285a511661df42d9858703aa1da42f9513b9aee35ec01f80930f4a403c24b860b0f324f242af913b0296059c116808527f61df414a80551682207289dd3f1234635dc6bd85312a0a023c1709279227554162d28531011602dc18185c50462174486787570e9a1644370513b9f5a402c97285d11e8a40940d1913a986f30146048e050a36092401f848101264f2485187a10f4a157c42b900f092e1bc461b85870bb216943dd815f0cd223249a5827900d656a2a6dc0bd2a0a4524add803f01264f243d087a5231a215c3cc900f10e2125c3788ee1247e536aaddce051bba146c121558d875a0e52a82c0bd2292092401f809327921e843d2918d10ae1e648078871092e1bc4a64870729b74d047b754c9a6823772a5fc51d0485529e05e9473a90a5414438544d9bf2024a9cac60b0f0d4d96340956ca6333d747f0c03f012237e68c69318848717d485142359bf24f1a05ec0bd046a090c8a495c68e6f37342619548848714c41218fe1018e51cc00a900905ce00c49b28235017a51340e393950c2a19bc39b95950e7a214c2e894a58abe4cd2a39c24321e63f821aec35d02514d9612193651fc151368a491cea74706c41184fe1846a56f405e48aba7463f82120c083079e51ea05ec241017a08d412188ab1a6634dc61648ab848602f40248031115608d4a5393959a36345c616537d9df612ec77851cd82c644560df8124915708d412180bd1b0635fc6164241848643cc05ec235048639d472f88ab017a005400c8531222a02fa05ec0bd016e00548a48e710482365a05ec0150032473405e9115a22a51ca8e6c01503da38ec9ca91159b2e4524a268e70829b0a540a650f78fa208c2455d149046a090c73a8d9721ee4e3c627853118962934907837f269639c412088ab017622ca455c2351ce243dc1218e751cbe) (ReplayFast.packedGroup 6 0x23c24084c300ba082c3c393c900fe0a54150860b0abe508c472836104720f3c3c084ad02621afa097c0bd007e413404987a1016e02ec1ae84811c06088c097424182c615e436a412f86ba02f401f80930f521e2c3d08531090219bc12082e705860eec974812e848303140f6812e816f02ec05e904d06ba00fc04987a10f4a215c3cc80b704d2090478684c307de1e1c14a860b1fc5090605e803f01261e94807806b00d2008c00a80bb06ba023c1208305067a130c6b98d6f072a4d2c13c911d0932182c86f4241a09a02f405d835d067a130c3378055004200fc04987a10902457439b857b033e03ac2d9956b28161e0412085e50572072458c433d80aa008c00a80bd007e024c3d28799011e1e1c9e490dd0c16157c14a833c84d300fc04987a10902380c111c66f00424574097d21f1b9902de05e803f209a024c3d287990f521e2c85f90b1017614c41ae80b7052a04bc1058f0d04460b9c189844d0cde4c9c005877f0efa437439e86a3097e1a2c305865e8417130c1f7412f852a00fc04987a9217e14c40458c0117fa36f409782ab05660b9c18290b7241e0c4c9a5844d0b8a08c205bc0bd007e024c3d2900f017614c41ae820b016e12fc2618d731ade3c342098223818a07540f6857a816f02f401f809304161e8442b835d0f0e182c05b8fe31e1904463938082816f044417380bd209a4f242af87870c1a1844305803f01261e9410587990f521e2c05d835d011e12042b080b71ada35c433793270586002c11c823f00fe0cf40aa814f003213748ae8f42816f157c04987a50f321e8442b808f00ba01fc219814b021a08e405b822304e209a41e78b5e84d3072487b872684470b840e48727081e08c205bc08f016e0cf4111826916be28fc0e483ce844709c452481c905c1044605e93c90abe00fc049820b0f42215c05d853106ba4024062822302223c342908b5e822314c480480bb018a088c11281ed03aa402c05e93c90abe1e1c305803f01261e943cc87a106ba023c240857b00ba0fbc03f8433021e043411c81110f2609a419e479395fe0c2c5824111962a0c2c088457b9f863d0a219c57b00fd082e05e803f209a024c3d2900f017614c41ae8c0117fa36f410584bf025e104e18283032696447494b412f818a07540f6812e841702f401f80930f521e2c298835d011e1e1c9e4860b0abe082c173866f05864c9c11c833d003245746e683bf27e2020a19ec27304ea0b8420a87268417031497281d5025f3f0c6e640bb817a41341ae808f01ca2934097833d020202ec15b839707660ebc01f80930f52023c07295dd05be2a1c53e8a790dd61c6446a881b29060d5c91f84531ed902ee19e80bd06ba4134097803f01261e9480787990f521fc404780e50866008400a80550be6082c46680bb1ea1082e2618f8b0c2a0a7499a807d0abe441a05dc06900aa005401080bd007e024c3d2900f0f32293404793c9119a437403f932f0abe345c68d814b0256104c3c980bb060a29541ca820b075a29f23c9ca77061a2a12219c0bd06ba4134097803f01261e943cc87a90f16023c07285312012577416f82e714ce0a741508f511f16345468c84c300ba19bc161878700fe182c3088151150e2d043c9843315150cf609780bd007e41341ae80930f4a403c3d4878b011e03945268531182a402419e95dd05be0b9c15b8ee1076e0ebc5158a7902a6043c99a8f50982b04bc05e803f209a0d7404987a50f3201542f98c1509863db478694b31f15305601f88cd00fe3d440a98ef08be702f401f835d012657743d4433d817a00fc04987a50f321ea43c5808f01ca14c480495dd05be0b9c5338ee1053a3d447c58153287d04be05e803f209a0d7404987a50f321ea43c587a1011e039452685310902468c67885f3009a0cf414a82b32262130c7b68d731ade3054010805500d201f413c814b060a341c87f85e30e6e512c1b088c7025e04aa60acd6f1ae60acc5268531007e02fc80485e305ce1cdc8289326867b17cc67884bf06ba413405e803f01261e9480787a90f1642c404780e5149a0cf42618d731ade3fac010802300d2305430584990abe43241ca830506ba33c419e84c31ae602f404780e5149a35bc826803f01261ea4858878b097e17cc7f5806900421e948078023182a182c24c855f21920e5429890ff089610f4356866921a61a2a864c04d21a13fae0268531011e4024173866f264e08e47f588e4867b17cc0268cf1097e0d7482680bd007e024c3d2900f0f521e2c85887a1011e03945268531090230045fe8e03067a182c24c855f21920084034918721fe0c1496c51878c162ff4600866f0a4255ac6e692950bc543266ed804d01261ea43c5808f01ca473c1af816528720ee4137846f05c117ce678835d209a02f401f80930f4e1f943d2914f0f321e847e987a90f1642c404780e521920a548c384c31eda3c340a981a500fa01542f951878566039452685311bb630045fe918721fe02fc182806904f1461e5fe91c2a19333c425f835d209a02f401f80930f4e1f943d2900f229e1e643d4878b2162023c0728a4d24ae130c7b68d731ade3c340a981a50be60054011805500d201f493c84990abe4b1c18283951fd216ac1889187076a4322963cf6d0a6243fc0ea821706160c4454a52798c16124cad382748be7054c29880bf2012))) (q (ReplayFast.packedGroup 6 0x4df484a918917b10bde215827d07420bdc422845ca737215c9ce537da16a42da9add55509ce55e298ccbcb162a2f9a985c2b1066d4b962d981a328f54b6626384c12afe2fd423b52d7858e5532963c3a9286d4aee30a8cc8a563346c68b8476a54b14943dd5297858e0cba1dcc1670cce35c438083b8a52b12fc30586151bce130c8f88f8aa51b3f6487652798e024bca8fac05723e9495e38886a8a4973a4c0cf8e82a38b0d848e243c382c6070c2bc83c2a39f134495251c5a8ce521a88ec03f2239470e00c9558a31318547ff88530fe21e2caf18a8b1e71461e2698abaa1ef00fc0d580970f4a403c24a87990f5220ec3d0848121ee0d32898c0f5048144762918d3ca20f43b48c782f8a1ef10cc0a7810f07e208fc1f984291045437e163953ca0a311c482850d18c164a3285ac7110ef9352e28f957496332c6411b4cf1919a3ab258cc13b04651afe29685770ad644e435686ab0eda467a1a6c1ab007e024c3d2914f0f321ea43c5866f00fe002c004805900b642cc1628113085e0d3440545958356043c1ec807f00164aea145cb190b2a0a2c35f4bc388961df235fc47d0cfe00fc24886bf097e515c5e18de697b714b43268feb277a3b847dd46bf97b6515c35f4bdb919a136c6f342ad9bca13446f3428b9632165414584bf098211f401f80930f4a403c67882ad056a19fc248877f0efa1c443b88bdb1bca2fd499a934b23112f6e326910f0cbe4ae437c86dd0c812f0e30a877f0e7a413414a936085172c642ca8bc305162f6a5ebc55f27e10a2e23e88cd17b2147c3c393c90c16157c5eb85ab0b420a2c32f4bdb963216546a54bc3963216546a588cd007e024c3c387a10c16215c5ed8feb0cc62f0c6f24bdb8a3e2f5e269803f2aea23345eb8bdb1af637926a5c8cd1b412c666a58b189adb42d40494d4b897e00fc1588cf188fa024c3d490b11ad92efe04987a90f421e2c7ea8bbe982b4e6c29c4bbf9a9602b258cc59516322efa3bdc865088a1dea58cca49234611f4a0082b1007e120458c832f058e1e1c04993c90c161e848c6855f2a8a2d7c42b88710efe19843be874d0c86193c3b884450bae2fd4370934b0b4a156c6788c151c0533c62d685b319e2372a5e1c6430bad2c663c3860b16312efe52485951b5611f43bf873d0b2a2efc5e182b1007e19bc28e8cc90c1619843268da920cf35ec11a5051858e0cda826cd710df2199a60ac51f29ee4f3a2cac47d2802292433f803f0922024c3d487a521621e648078595097e131c60a8057209a1dfc3be8d710ee20a5415682b500fa052c2d585a90abe172499a82311a2e551a826c4bf056235b63bf8d6d0ccd3fae32686649dc30bfc3b886a89ae3199c33286010c8135b639e860b25e930563bf873d25ea182c30a866705623ab22cac03f01261e943cc847d149219fc04787872792182c2af93f10b2a015c0408295182a2c64171832e982b11f401f80930f423f543d2879900ae01fc0a58081052a1e1c30595452792157c9f8918d10e2215ca00848123462d7c330877f0b4a1df4321874d088a175c60a851f279e506c05586811a0f176c3dd4c159faa35bc370866f0a4a55ac2ad80ab1e8607540d8818c9683075411845958f0e182c466803f01261e943cc847d280229241848b41182a3ab46328c67186e3aac296864d0cc20a5419180810d561aa402a91390ee212f42ca8fba986f00fc61b4c15a792157c3c3860b007e024c23e8a490612468c1588b5f2a8a4fc43d0885728021204330877f0efa190c327874d0ee2111460a950f18f22054370934b0cde55b42d28e910ab633c60d88192982b00fc15c8ec896bf0ac4a134b41a792157c9f888cd007e024c3d2879908fa19fc0478b41238a0a54040820b00aa4c5c7554b418f0e182c23e82b1066a2c665a0877c962b0efc0d1911b210d2c168c6884d28b52a2e14a94d2949303648ab48e589e213a42a2481d8aee419a3e5c50727651e4e1b0959a8e6f06dcad846d5833e0242363c03f092e51ac30586c683b307540ec46bf919a379a2f9c0212561171614e935b19bd15ee7b886151ea1137687d8f428827157489c43cf836e17421aec1cf0ba102f60e793ee816f452405e835d016e3e8c7cf95c71be200fc19ec0930573148469e42698af204a2111c1b1032107ce0b194c6816f452405b41f18af21742097c54b026a04460ac87cb10fa159a05dc1c30ba102de05b80bb017a41341ae85f3022200fc04987a90fe21e8424095cf09864cf49e4855f0cde04bc0a6c16303861744118840b025104be0f685212ad63c9a088d04d017602dc05e835d0be600fc04987a50f321ea441d87f121621e8424095cf0986017410593c900fe4df4219855f021e0434097830d06160ae481783eb0e7a0442097c03f01261e943cc87a90f16130c99e805d04161e1c9e4807f1a2a346415082990c2218342b0814f0cde0b0c1dd84dd1e4e06c42de957c816f02f405d80b703e201a402a8023007e024c3d2812f0f32058c0a684bf0b5216ac2b7859683e3413405e803f01261e9409787990f521e2c05d80b702c608141ae82231ae635bc0f882e7264e002c11c814d097e01340b18579048257542d140f381e6165a0a6c04d011e1e1c0a690dc83e3058c2989009018a08940f981f104f2492c40e4223817a00fc04987a50f321e8442b804d0202) (q (ReplayFast.packedGroup 6 0xfc1fa8097231a21c41568ecd17ae4d869a08ea297af00fc1fa80970f4a403c24a855f011e2f5c9f882e297af0ab4766803f07ea025c6d687a5201e12542af84970f42215c9f881c3160e2f5c15a83c297af182c33086432a1e44721fad30b032e0ab401f808f01260fd41718bd71d46066c74a92e908064eba1fac03f055a024c0cb8eaf07ea3b040d18e9525d243ec2218865275d0fd611e82ad007e024c3d2900f092e023c9b0829504a22f5c75180dd03360cdc53c8e9507ea4ba29b0c03f1b5a024c3d287990f521fc49e4855f010a094c0a5834b28252f5e5eb93c8a617065c96c52fd8a4a47d296cc4db0af2451ca31529f8c1654c294ac513228548de1ff812ca367182c14a90dea2bf1d6ca2c42098a3e00fc1039429041244ee10891f4a23b134c76550f785f2147ca4a80aa8d331d9c2898698a19311cc3ae877ea0c74efc8319144a16750742f09332a0cf10fc3565059ab0e020a61bcc651f8e344a17dc2fb186d40a61a4913a9fc70b1c7f1502186860d1c1374fe388e64c2a772c7130cc911562398454986f0bfc1ca46a5834a06a46db42b9892e1254305855f009a0b1c1b081cf0d490ab63c3860b055a0ac459d82b896bf1344a924b3b89b6199a156c2b9055a25de06891568fa33eec19842ad92ee0c2401f87d10cde0ab430a8fff047a1ffc664885310aa57fc7fd878b222e09f41cd939f012e0a9c21783e30e46066ca7887f4855b25dc3e882b9007e368404987a11faa4ab42998de5055a443c02a91a08fa325dc3e84b0f9f76199a39bd0fb25d24a7c39b4aff89b62f8a4bbc2b90b2b00fc26ec0930f4a1e6426d93c90abe1e1c3058be2869b0d0cac6420d8126463443887a11faa147c883894b041a506a15cc28b007e12045af834d0572376c5ff8bfb09ba19bc2ca89772356380c2908aff1b7a069404b87a10f4a215c3dd900f0b6216bc24b86110c1a22fc3fa88d30c1614846f382b106121a6c3308643095a12a403385e9054a2cea57fc2b9069a2d7c2ca89772356380c1458ddb09ba379c33782b1007e120461b80830352025c3d0921f21f637324bbc59505720d341458ddb09ba379c33782b117f62ffc5fe8c0116be00fc24081d512ee36f40d280970f521e843d2878b1fa6215c807956f092e125430586110c1a158457f808300d645242f18e03072e04e429086610f76190c2d884ad1182002c03387b9077a0b1257fc2b106120b1c0de8aff15e609f482c8b0e92ef075415c834d0516376c26e8de705622d7c01f8c37010606a404b87a90f421e943c58fd3201e462424a8dcd0abe06dc2de91b30ba116561808b5e89bb00fc7ff885310aa1e2c88b8097033606946e68dbd067b4ba41dd823d273d0ae61a68b5f067a3b942ca830105723e0402a8fc485730c2401f80930b2a0ac418087870c161e943cc900f0f423f4c15c91ab1e1a3f1402690df0be6020c0cb897709b91656158803f01261e9c3f287a5229e1e649e4855f0f0e182c18481d506023f8c041806b2a8a165481082b9246e013407a95f9205140860d4803f01261e847e987a90f1638d415c95489fc70ac439f4ee5807e024c466834d16be0c2496682b9807e0ae219ec28b069a0c2401f911d067a3db21a6c03f289a0d325e9d0150ef90d361a6911d05163764145851b179f2f4c5e7803f20cd30de9ca90de8fa30a2c4668dd0869b00fc049918d10e24d041a64595834a054cab38595042d1cfe1638cf0869b447401f80930f4a1e643d4883b0f160c2461b87a12792157c9c3860d0c22182c4668b5f051612047a78ce919da0ac4180853100d63f8c7728561069a031400a802300aa457c13a808127f610cc163834b074e053c086823f1ec20a8c41187f5077a22fc39f83f0869b0c2401f8093186e0a2c77288cd1e9e19bc1808cef19d633b467487a11fa61ea441d878b27924e1c05481d50fa23d840d591891e36178c1cb94730d0a0d3487b814f021e016c859902107e51f467728cef19d6182c163954d04e20cbc2f184090fa23c6c0cf92fc9fc719bc298830119de33ac7e990df1ec23f8c0628021219255b4ae48f1a9fc733bc67581d523123f8c78d5029a192178a035c06b205146260d18e34a23b45245af4fe38bc603d48644e35877e4e7c006817c99e311cc1974b5f851600fc5af8cf11b56376c04987a11faa38d49568e029c6b2d7c67888cd2312379a678cb5f19e2015c87687a11faa38d48d090ed05160c2488e8f6c9c6b2d7c96c4d7b909a49f2678c03f19e20ac43c380930c161e8442b92951fc63b225afc28b1c6a4d8428f90a316be17d428f803f1a962f3c5e98d7b1bb12d7e3c3860b0516233428f90a316be17d46e85361851638d401f944d1b3d38d601f848126c2147c02b938721da352c85187a1222e1a047ea8e35214d081e28f887110de21cc8c68fd50f32460c4a5820705f14d861458309007e024c8c68c3710e24d849a08e9ea6c34e1c3058b5f007e024c8c68871119a0a2c9a08e96a5b300fc94a805721da1e1c3d2860b0f320204958c295284d4a56678918985621e1c305942688bb04ec0b4428b851603348ab828b019a462422e803f08fa0cd43bf829505621cf496c929526c24ac296cc45d051603348c4938125b14626180828a908b07b40ca445d851646b402a80cd06022934140803f08fa46fc14a82b1056a) (ReplayFast.packedGroup 6 0x479a5cec5bd2ac12df666b8383070e32dc0fe81db15e12dd60e8876705b2558a594c53301c92c8666b85f51a420e0c1bc847f0a660d141a18b2117262e641ef8b2f17362df2590c34506862c845c683e516522e6c5ba4b2186860f641ed8b6b16422e6e04e80e4972f0d141a18b9d2baa2e6c1ec8b96abab0d141a183dd07ce2e325cec34506862e4c5cc83e1173949fe316927eab9f0f8c16255cd898e0ab20dac0f5079606d2ae4c05113ed571e38086e08967122428694690aea18cc259816906f22054370872d0b9957169788f3eab7f163c65155bd8abe182c7bf53dd8c5a4f72addc4c10559521e0e7804d058e0ac41b09486a36f46dc33255b581ee04b2ad8c5870ab956a627985d4a90f04b40149486813f0324023809ea0430ac481047618a061d84945527d909649f2ad3c5150376569c99048e38032238aad3c0190b7a238e0c98b5b0886238aacdc8d50e2d564630591e2ab1b01744678fab1fb5561e3038e00ab0b11e43bf52d1a5a2474aa9ec05d098a54f2ac1c4bf12b155fe2af9454aaf70b34801557989b25152ab9c0c92ad314543b54ca381fa328a931c2ad097e498aab3c03300fe463c6a7555990e221cc8c6884d0f32460ca36810d2a215536158954caaab18dca34554d8c6e552626c8666a2bf0b2c8af553f80ba1304a9ed5051fb5544e02e84c126f721c44378873109a215c3cc849726f6543a9b1c60b25a71d6c28992d326c61a42a82c7992be153de2608594a9e3136433154db8eb61af496985b92a2518e6a3887a5229e1ea43f8803702a60d4ca5e8b85097e003431c9416a9b3182ca3454d38c1646a2a64c4c51f29531e2618f94a97b51c48c78fdaa60f145c9835369a6d2517aa59ca79293a28aaa53c3bf1e7d52563219467852a1992a2dd04d0ee94b3e28a808b264216f40dd92cea133142c84c544d89b65432428c3a9054520367ff88510f861854406544b8dfa0db2a24c19701ea46d258ec353077e2c72a1cc03d012d50de3b3841ca84725fc1288990970b01040d3941296a72dac5a982511709504e1a98112a8230d4c12c446b859e11aa2a4c1ab06a6152404b409f859a027a0bed19b02f932a66548ca507294f5623982e29837306c60c8394a72b1c542d2537d8af21af29b0c0eb2a7d4d563af9552a5b32dcc54252b78ae603dc09351bbaaf6371c0cf8db6a2d307043b381f0830305f40c0800d223b138c1624ca780ae3f6a651c56b0ab92d4624b860b0d252cb65a8825116d12c5e28d938c960f03f40c94afb86522cea3fcc529223d02ee9e4803f01261e9480784970c16157c7bf80ba80eb094c0048075022502ee05d82ad0ff22bec5838dbf1bba42e43d0918d1faa21c49a08e0716be4ab47024b0781761fe457d82ad007e12041848057220e43b49e487a10f4a3f543cc900f0102125c1d386f1194e015c8d08ee895f70ab47428dad1d463e0402e90b91d964634438934116be3b323fcca4901764474156803f09020c2404993c90f421e943cc900f092e1bc43fc8e071e22441c02b93bf074e329a3fcc03f01261e9480784970c164f242af8205055a0c2426e8ca31b7e381426991690ff206c49498dce8ff32c1c523832b063e0ca45968b170ff22bea8b4c197035617443af8dfa994700fc04993c90f4a403c24b86f10f321e84240910700ae4efc1d38ca3194f4d9c2194ca39946329ca24511d855a36b4766803f01261e943cc900f092e182c88e9511010a4ac4765511da792157c0a585ab0b2a447287bc057109621547ea879f21ed2f5e2c8855c95ff142456fc52720d12b56a1388b3863643a2121c3a700ae4514055827d048521fe02b9145015609f421a90448d8f11f43bf40bb817617f601f90d109c34f242af8f7e89bf137c27091688b2b146c459457b83b63a4a26ec03f0773024c8c688710f42215c7ea90b3283504a67ea8857216502ee09484dd0af60ee42bd82b1055a00fc70380930f4a46349e4900f10e2125c30590df1bf6157ca64804d007e058c8dd80bb0d8e373c39e834b29b115ee1568309007e441c9e4848121da1e8402b82490f4a1e649df900f092e0e9c37893550f02153c3d4878b0202159c1d3935510fe22543fd861b054617f413e82c089bb0ab401f8dad09ba0ab409482b1007e3b3404987a5231a403c43884970c16437c7609361007e024c3d2900f2792157c02681c302c607c436391bb0e7a0d2ca6c8e9487eb43b401f820d289104a61fa81290b2a0ee6156803f01261e8496c8197036e46146e74243826610d4821412987ea0ab409483b91c0e377428f824287730404156803f21da015c3d087a51faa403c24b91a119f215ec67e944882530ab45eb8e0706120ab41dc93c90abe00fc04987a11faa1ea43f88de9040a070c0b1814d025207541a58aff2666002c030805f1c0a094c82084d315a90ee69e4855f007e024c3d08fd50f521fc46f482050922065c9d78163029a04a40ea834b15fe102c999800b00c2017c70282532082134c14a83b915be10541e14bd7855a00fc88390ed00ae1e949e48799277e1e9480784970de20e9c2af87a1029608140808481038604a457f8f8f049a1e042a7813102212bfe3d08fd515fd1e0e09887829683147c95b4aff8a3e4ebc055840b16810fd61568dad07ea2f5c01f80970f4a403c24a855f092e182c3cc8afe97af)))) (q (q (ReplayFast.packedGroup 6 0x211c09b84b315ba0e0c1c38345069227ec5d4c5bd040206524fdc9fb020214cc33a953b03a60e0c1c2838706f2306c0d2810101ba05a49388bca93f70e141c18379070e0d1494e92e91836316c96f8ba9197e013c2c189fb205232cc0a5803d220e2f2a5d4d2df068a4ba462d8ba907060e141c3837918360ce41fa8bcaa5bf0d1497484bf109e32fc2638bcaa53b144c1a2834918263154642808d173a16f40cb819503aa02543d08fd526664a7464d5265802a4c5c4435239868e0d0c31e827695bb04dc259884705a248e493292df06f20e1c1a293130202054c0b4934726022dd463883bf15b94d1e16892df02a6145c5588c5b00ae4cfc9ff5313a62654645588c84a6270e0c1c3816b03f254641a28c5503ae2dd49598c92a5bf2f041a2834316ea54645f38bc7034e4c4c96f8bd8a62754645e3804316ea2f9c0d383470686012495182770376182c5e5849703ae03ac1df93a91095499691c82d1068a0d0c25f84c716ea54649328be7178e2f640d392df86a62c045b281bb077e2f2a959c3bf167d48e691c84bf256644145f652b3a47212fc88284bf05a20de41c3834316ea54649328d3f192e05a4686925386a6054c56d523985a2418c63a8bed0a3e015c0f0894b0f621e64a8c8fdb192d1c2e959886e896712cc42381370e1633ec916c2d10a2e2c8e3ad934e8e17318428f906317a2015c84f8c890e16338c5e88039098e19fc36e86d3002a012466886410c2a3ffc429884b262e1fc442b8ceb26263ce2385cce3164606ec0e88cad19ba1c2c8b7902119a145be33f86dd0da60d0c12483530c2a19045b6470b99c619fc36e86d3068a0b2404e8cd10c820efc3854b238a2a338c33f86dd0da60d0c0538b9d059a0b246568cdd19a219040d083530c2a2c8a84fc047039a07fa831c4890112012c8658385070e01cc5d5c04b13ed16361a3834322dd12ce09b8c1f18c22f4425984c519d643b402b851f0f423f548a280ab05ce07541a2834921d213f40ca81e5195912ce42381370966338c1a383430b1a33440288637056209d22c6cc1f17a200cc09b8c6100ae14cc06e88470a3e2eac19c824921da1e843d2918d0b1a3f543cc8871228a02ac17c93bf279e0b9c1d38133052a21fc19a88b527aa411e33f86b48b1b00cc28f87a10f4a3f543cc9062896712cc2638bd0896702ec60f4137908e163409b84b3255e307a259cbd10966338c263904719d60ab4aa08cfaa08f2f442598ce3098e0ab467d80390cea4494321950f21b621625c8d50f1553226442c4137908e16345e884b319c6131c1a4801500aa01b467583010a6204dc60f82ad19f619d435586432a1e216442e918d109a1e7c8c18197207e4cbc64441378b1a211c0368ceb0602146c02a801517a212cc67184c7175602a4064930719f604dc66882c924a504de01c84810dba1b4c19c834504923ffc11e86150ffe26cc320884b155210bc14b829f10ae1e044058137273912ce3038bd106860d2460f80330966005402a806d19d613148238c890afa2e448145047898a146c81f91830f421e9442b879909b212b4a4a90dc8967307c2448bd101160de41a38387069200bc0278169191240fc8c187a10f4a215c3cc84b319d6146c262950f273a0fbc3218587052a1364a78849b0b4512ce244808b068e0d24017804f0a5e132c8ee84b90dba1b7c36b8387096540fe0cb819f173a32b25cbc04f06860d24019857d02562e460968b4b8296065c91c48f5910e2fb42628d5a910f131c81f48838ece558a43ac51325391da61a18349268d1ca61a983bf15311c2e30a8aa88be30d4c69f458d908e0e0c1c3887503fa1adc1c1838703fa17d428e8b910b1a2ee40cd85b303b617d428e83010a6246ac5fa870b0d5a1da42f8922d110d1c2e2418669243e1e8404a458d83b617d4077834516960efc22a8c3481df16cc0ed85f50a3a00cc8b1819b001e03bc07691830f421e9c8c68fd3110a55ac3f288712aca17bc2f8872904364d04214870b098a23d4441858c972330645e58b91190a069459084bf098a4b6c6614b91979630641808531235603146618015098a14dc0ff8871032e4b7a594c4c721452b0e18085312a1121d61bc8387068a0d2497485bd173a05a40ca8197037606f40ea8875097e2b0c5948bc7098a4b6c64d4b29832e17d401d80910f4e1f9410c821b02a611345f38b970b9216aa561c4bf1772131496d8c4290eb17d428e8ac316422ee40a982190fca21d49a04b2180762e42561cbc71826427c8c14ab183762e72553c1cd23cd28c61cc83d9208e22ea475c1bd1739211e66b8b211462211c2fa88ea953f1bbc82e48eb87060de423f8c2f19ae23ac2068a8091d7292c0cd8b9d196d211e66b8b21165223ac6908345068617d45538a9f15621c8c377884711752ac63af8ac291d734841a28343154a2a6c3af8ab30e461bbc3a288eb11ae4c7c5584b2994622c841a2834307ae2ca45528a9b07c229f4a678ab29653335c59085f5068a0d0c55383d9153d28c6590882716420e0c1bc8b2908fe335c1c383452baa2a9c552821502d228c2aeacb2107060de4594847f1a42335c64681a716fa06ec1df8cb696fb0d141a18a4314820f645224b299642335c1bc838703a2209c5ce8c8d196e2f840b4819924e12c865908cd70bea2ca40e88b9d196e2df40cc8c8d0af2) (q (ReplayFast.packedGroup 6 0xd0c5e88bd917ce114c53e89fb15362ab405ac68f0c8102ce3038089026e0c24299838306f20d1407180b50136027444180b317962f445f680b705b211fc9dc8be6816714cc09b86070b6a0c2407180b5013a022404d8883159a0de41c282b707060a744a482d908fe02cc65d8cad08a62d5a4a4c1370a66181c2da830901c602d404e80890136220c566829d27e60d0c1a480b71ad2525435891e7024a523c2cd8d5b0b3e4772059c1370a66181c2da830901c602d404e80890136220c566829d27e60de41c282b707060d1c1a4847f15e62bdc4a4802f00da02cc57a8af91a8a0c3ca474af799ba06640ff8c9295e70d141a183bf16ae2bdc1f28b54959b0c241c18379068a33446868cb3016e0b6423f93b91a11220e1a28349031a558405884f9219502d609b83090a66038c1bc83850b6a0adc3038089068e0d24547851711061de4566802f00aa01b405980b511ea2bcc9f995091a2604dc5a68b4f026e0c241c1837916c60c44aea8b60969f0c3433a92070d56195c5c04b4d826e0c241c18379291e2d341878b4f2bab4d3c208847eaa13181c2da8137151e145c044834706922b34017805500da2bcc9f988f5053a02043cb87eb151e145c99f8f3895e723d45f68bf517b2146c0228af3299f4cfc24b4af39096215c25686432a112b361bc8385026e0c242da82b70c0e0d0c24588f5159a2f445ec8bed008a25bc4bf82512a612b364b7829d281e3344184838306f211fc6848453130d220e09b83090a66038c547838306f20d141a180470132220c23f8af3159a2d9c66e4af386122bca5a9c75d08452bce1c18379068a0d0c23f8ad796ce2f9a566c1370b6a0c241c18379068a0d0c566829d16ea11fc5b38d08959b04dc30385b5292a131c1c3837902d20e1418482b715ae322c0a98acd156206646594ad786862b5c11e89b315e6182c1088b52a92b0e1c1bc8169070a0c2415b8ce31a1a2fb464b829d02a62b345588199197d2a3e1bc8385026e0c242da82b70c0e02242998347070e0d2405b8ce31ad234345f686b1053a00dc4b7948f1ab601b4017804702d2325c0a98ad68b6b181c0448137061214cc1a38343009253142da90cb151e038c05894cf04ee18c4a8c9494a99f0c241c1837908fe0d141a482d7013a02dc0c68ce31a7e32fc9dcc4530c1d2a3e09b830907060de4a62847f0c0e0d145478ce31a7e114c5528ab115670efc65f4a8fa02604dc1848533070a0e0c05b8307011201242da90cb026e0c248098533016e01541c18379298a11fc54784c717a22f9c5e0845315652a3e09b83090a6602dc1c1837908fe2a3c1768c6118e23204866c4530d622aba547c34506862a345478a9107b2354c9dc8c708b6b04dc184838306f2531423f86070a660e1424584f1004a23d486682d7299e16d418395d509160d141a18913121a245c48483d906160c3c5f38d450072523aaeacc751ab635a45f695638a3e42ec9b645b5826e0c2429980b72012338c6b48d3f05ce1ac42da54cf89f20c241c1837908fe02740719561016e338c65f8d3f033a114c4a850cd8c0e02240248347069200bc24588f5219a04dc1848533068609dc13780a301c618c432e89e9016e1ac46b45495826e0c24299806d016e23d46718d5b1ad22fb464b86b12b1950460dc929ca7ab3f3caf153cf898a56329d4c6b1291d4d1e2628fda95670bb45484a9b868a0d0c54d8aa507c22aca954cbf5053a344a62ac2ed14d12d5e1a28343169e2d5c04e8a6e93f729bc1288a9a908f0f849cf44b397962f1c1df8353171d05d6954939e826f211c09b84b313f605d23b4c0890912012c865417582ea32043b48c0d128e31945e08c55098e560c63a4c55978202241c28347070e0d249a0887110e621343cc8fff18ea1224025802f00aa01cc7ed84cd18aa4c4e2be94548ed32f043b493f700aa57344248c748ed300cc04987a50f32573463a8769098a31e4642c9f7002a21223b4c0331f0201fc3b48c5482eb32149898174a04300cc262820c9aab130405d4c8582ea2b745e58ba980ae4ad48764add87060e1c1008aa7868a0d246aa4961847a23fe020941082eb23fc0ba8ab1213e32144b0879517962ac402b81531fb64fec25f8959197d2586558851f1faa07844a58bca91ff05d41c18387068a0d245d48c1882eb0e0c1c3816b03f20e141bc88ff02ea427c6548c0526024c0c25f84c70abe51546b4494785920124810417583ae05d40e894c5059a54642518ae903322f1c64b8c8b098e400a0bac66f03ae147c4b083bf17ce015c4a587af0f621e640ba8947039a324c0a9930127f612fc4ac8d3e928f2f9c02b81d7128e493a0bac3bf033205d464991d3154e12042c18d3e92c319bc0eb834512c2296c56e8be715db015c9274add833a2bb404e8b3e91ff0e0c1c3816b03f2075c299834518a223fc61a83bf01ba296a47fc383070e05ac0fc81d70a3e14cc1a28add01ba2ee447f8a5b129605d48e987ae95bb2b741c1838702d607e40eb853301ba28ea56ec383070e05ac0fc81d70a660de40e78c1301ba2ee40b48153144d27ee2598137108e2b744fd9347181a075c1c1838702d607e4299834501ba296c1df8c35059e29529a3d31301de2f023b4c14b009e1da2989c19b28a2025291cc2cb24714b7e0f08c0ca53b0e0c1c38345069249c6100818c93f7) (ReplayFast.packedGroup 6 0x29ce238841a945302cc1f88a2914e6301402b851f0062005404987a1231a3f5442b8871015621246bb84c5152750742f0853694e7012c018801515260bb43178f630c5e143c28f80770a66037c5f080930cea21249038057231a29cc6968419098a435a549c50f00a2012c01880150a660e141c18379068618bc4249207059e024c15b80df060e1e845348a8d15263f541288c3694530fc40258a2918a10fc602583f1142231421f8c3f10166013c028803106722a5c6328bad1916342428f81ab23061e848c68fd5228a0bb455284c522052a9602880151092344a54bc0b3152e28446404075801601d254bc3f10a3e00c404987a11faa1e943cc804f002a01dc1028339152e2e9c4248c9b098a4efc1219106952f2a5c5088d52952f00c404987a90fe20d4ca6b823d0062152430582952a910fc6059804f00a2012c01880150a660ce45dc8c0517822f645d08bc717ce143c1a981ab01261ea43d087f110763f5433a8a97061208f42a482530c161a4439e83f1285a0ef41d0884917ea3f1c999827d03ce4afa54bc34301be0b6c53c40b3816630140288bd900962ee403b80150062013c5e391ad0a1e08f451482db17ce4cfc2a44a6d868a0d0c3b384238392108a059ca11016528a633a875d14e51ca61a283430e5122a62389436901f0a741f746d783da063224dc3870b2d0a3603b8137802a46b2081c62f29e102ce00a8077016646b469c40b3809631440288d1d002a02cc0a585c5262e13146bb40b380a20de41c28309056e1364333849b0b5501de299838507060de41c38137061202cc03b8103011602dc36b8cfb1ad212240728c05051a432c028804f1a3a0adc6548169053a054c514428d80ee1b5c0818137061214cc05b8d69180a33ec146805500da35dc2628f95172e329236bc137051a0c2403b8533020602dc1a183490dae21c48c680951a9e43b40498197178e2fb4018857d02591b5e09b86b1290a040c25f92db097e04dc358880f11521b5c09b936d0bd62f6236bc1370d620a3466f918d10e21b5c9b6853b17a11b5e36b8103016604dc184853301ca4e041468cdf231a21c435888a98a7633aa407c137061201dc2998103016e23d49e38d5a8daf0a3466f87a90f163afa146c0b300ee314409b86b1061214cc08180b71876307c337828d01ca4e046218bb911521314305958d2362304a146c0b300ee314433781370d620c242998103016e30ec60f834506860b9c536828d184e0b7c8ef9005114e203c8179171062e1cf4a578c34851b02cc09b830900ee14cc08180b718761224628808b07060de436b8387069201445dc828d26da01b46214a6d8cde0d1c1a1887110ee425c7fa90bf0d0e578c18a860b184e0a540288274820702cc09b810314da0bb46064a6d94da318454b8871231a02549d68197253a316a54bc13700ee29b464086b10a763182536c13705da040e2998137061201dc05980e1070a0e0c1838343151a29dc17083d705be09248298a9680ef29b43ae85130cea1a443178533026e0c240598aa514da23ac33a8af3159a01dc8748103197e356c63a819b24612bce1c1838703fa14c487f4acd94da1d9c55280b30cea43a4539810318752a965368675154a1d7428986910c16532c16a8077016629cc61d8d0d19be08f48c687ed10e20a549a084bf0eea2ab63518664954b0e1409b8309070619d41838531151e040e536875d0cea01dc059851329961a4416a860b0206130455295e9184d2a9601f81610126065c9d7410381661b7c1c38c431a2600fc66f87a5201e125c24c84bf02052a6e01c9512951f0e141c1940894e7143c31786909207182c79c424f9a9a0c4a081c55f1c4901de0598c1f00ee338c01f80930f4a403c3cc8a6d026e0c24299834301ca2f44263946d092e157c305810305aa09c48cb8a79052a3224087808482072f44184838506f2334415b923f284e33aa03bc0b3183e04dc1848533070a0de41c383430a1e4b0c644803b1a9e1e8431784d901ca2f440b4926d19a20adc14e8a7114e629ac4818a29049e040c03b878087eb131c1fa4a6d826e0c241c1837908fe48924a4c345207e068c64492e91959220e2608c208b6b13040318a6c8167181c09b83090a6616d4441894905b202cc5ec8bed180a02dc3588bc105da565a059c1370c0e16d4441894905b20c2429980b31a1a347426380b7153502ce30385b5026e220c4a482d901660de41c28309056e0e1c14e8a8f19c62a944138168954b0d0c1a48a2902a6325c02381cb02492a3e11e829d061214cc1c28383098e02dcaff830718aa32024a4c88301660de41c28137061216d415b86070dba1b4c1a1894917b2299c53c825115062dd43204949910602cc1bc8385026e0c242da82b70c0e252468684c716ea2a3c68e8a9b98ca4fd4536c6b105da4d4a4a4c29d14cd220e09b86070b6a02cc441830907060de423f8385056e252454d8a6d053a33448668d1c94db0d141a18a6b14da0f645ab4a9b9a7e354c68489fb898e30824a4c1370c0e16d405988830a2e252469f8d09098e0a7411e89b30c163c024a4c1370c0e16d4059888306f20e1418482b7068a0d0c4a4845319a20a7453583d914d9252609b86070b6a02cc441830907060de423f8385056e0d145528a6f077e0a745588cb291070c241c1837908fe0e1415b86dd0da6))) (q (q (ReplayFast.packedGroup 6 0x2ee460684c70a3e015c24b884b21ee3f543c0832b015605dc0b68b0296af16543058afd184e08f403b81c30392304c61a83531ff62d562638bb896a7143c03b4afda6a201da2cac34304e30b2c158863104e1162e08180b30b16165457cc63115e502661a3834301312bce33a92349413282447a4099a0260b5c951809904ed230e2698be28f1f015c461459595f2131c1bc8385056e01dc57e816315e62d4c3c78c270b2a2d3c689478f80ee058c57984c70f1e2d3c621851b24a91e3e03b8163098e0d0c3c74b53898e01dc0b18af3068630bc3c7c78f27912bf61bc8385056e2bf45a7c4d31fd52d363b3872695fb19d457c8039098e01dc28993ed0eb61a4430584971096215488b879f01262bf46818c8b1a263424613805d15620204659830d077e2e8a57ec039092e21543cf8afd169a0d4ca028fef19352d366908fef1a892be61bc8385056e01dc5ec8675110e282457c8bc70eb61dfc23a8be706a6144c348860b15fb08f47fd4af9870e01dc36f816315e62ee49e4855f24a12bce1a18349008e4452443c4bf1fd623d22c5c10300ee0d0c2c588870c162bf45798bd9008a2be45dc809302c61e9480784990f1f157c3c74af395fa131c01c8af915e52bf63188887868e0d0c57e804d15ea09dc14a82d7169a2f845dc803f01261ea485f831505ce49d4443823517e92d362638039291e2d34a398c42969b0e141c18881060e49d257ec07722d201dc1bc83c295e7527c5048af295f301dc57bc3430692011c8e64af5868e0d0c02682749533145c063901a94db0b5453648a3838a51d22c5c8a3020628242c54a8f8a3e015c9f448a38072010c5e3458b82062a3c03b834506862a64579858b038a0b645a9458b82062a3c54c8af306f20e1415b88870686162c6898c9b15ee35141a98b588b1701dc1a1851b2ab621bc7ea858b17c22f1c5ec8be7203a0d4c55080c71781162e28d955b10e2213424a84970de221cc3cc886f10ae120403b820500ba523ca87939d2a220e9c462827f0b16228caaf903d049a10cc0ac4af3977230bc6219193184d2a664438103151e092454c82d7177230bc6098c43291e233c14c887110de213442b946d092e543c566c5632abd2a661a1863128fa09c45dc8b9f18852a3e504888728e52a368a4830721d128262968675151d220604583470692122ca5c46d78a26182c91945c38b2e16a2110c3bf16c9040e60285c318a202cc6b4810300ee131c05d80cd0dae065c9cc87a11fa6220450481d5044216cc870902b194928262e18c51016635a40818077098e0a0405d488180ee0d248ae8ccc820714cc69c80b7020632043d0851f15f91b5e2e18c51016635a42638077068a0d2405d88810dae3332440c5c318a201dc1a288811a3a28246a981a3186128261a2834308e20b1c20d4881816635a42e18c51098e00e403b80930f4a403c24b888127da354a440c343034629045be8a3f04a20c9c51e45c380ee170c69c80d3128e34744408c81115633345048a731aa61ca44138ca494e70d141a182cd14e528261c2838306f20e1c0df81c519521ca46a9488180ee170c69c80d3016635a428f80571102212c42a8fd50f3e02ac9fd81d50296471a440c0570a3e170c69c807701a6251c68e80b31ad200e42638bb528da125c4408a090156075453881e5199929c61a28349035e0632504c0570072131c2408077040a0ce41a283430f621e649fd93bf04fa0e9c128824d15321e142178131020a410a440c0b31ad2131c01c849728da015c28f85c31a7201dc06989471a3a12041c2838306f20e1c1a190ad015a052c3d88799277e09441268a79151a1e1418e8881020a32a22e1c0b31ad200e42638533068e0d0c18480b71902147c02b82ed015a1ebc3d8884d0f32125c9df860b052a0a748cc8d1c820743b462840b3820602cc4fb450f83622e72081c103015202cc2448385068e0e1c1a4850f00e600ba287c50f1aee143c0448c510206018c5798c048a1f143c05985c292e743748ed87ec85ef0d141a182cf286d040e05982f712e632045e08103181a29c43b441039412040c514c50f1451040e9fb810292e702cc4b98acc8207491c14a8af502062bde9548d2c820700cc14a80930f42215ca87864302052bd61a383430c7a09d2566c0b309120d1c1a4808b005e01b402a8077070a0e0c1bc8387068630146bb8d39098a2b3468e82b7006e0a740408797231a337c62880c70a224724535901b038a32a41a98d52959b02cc24483470692022c017806d1aee301402a8af323ca314217bc0b3091201dc1a3834905ee022c066802f00aa01b44b98c051aee2b3468e951b18a22bce0198aa4959b02cc24483470692022c017806d12e635dc602805500ee03341c2838306f20e1c01b8aa518a2522c45585111aa6333480d872919512a9628d84c5152f024c4dfc7a10f4a215c3cc8981895601fc26c8587029616a24b9c50f0b8718bc89442f78166320417b923918c90bde03b85c3181a12241a38349115231c417b8a71005d0bde01e8309040a0d140468c5b077e2c544c0890f06520cac4b982f7137d29c62878385070e01cc514c62f245522a603b83f1868a0d0c45440b380ee0d141a180150096014405983f11452320453888a9859e22a2538cc65178214cc1c28379056e037c635829d1092136463c84c514e1) (ReplayFast.packedGroup 6 0x34c263803921ae21341754d418a3e015c965942899f737ec299815319f63b0468ec51f03c247d267dc52f18ea4b3a675c0492181337635686a705ce190c9304cd19f2e020c05b8ec119ba33447d64cdd9f2e020c05b8ec1098e00e402b94a90f5e1ec44268799092e020430592b099a3015c263803919a2543c66e887110de21cc4268fd50f32125c24a93f91fde1bc4177955e99bb00e42638cd12a1e190c28f939d271a17844a5940d0f5e0a546bd866099a3015c42e885b0f3e1edc439808127f20c344674ccd810600e42908d571aa655649c68ca91e7633347608cd10bc22aa44b44cd1a18a4cca666cc95016d32a626285210b661b5445787a10bc24e6a632c0830a4201747b285f518ca3ea401c9429176221c40a9918d21da3c147348c75104d3196041805d265231947824ca581ae455a649ca4d271e483a577d2f10bea06640a98aee992311143564c8989821372640c037053a020263cc62124fd31d606480b698e30a749e04c65806a054c5d84c618a723eac17c4c5b8c860a5462ac4d90cc9314642490eb002a43a461bc67d25b930c639e86c68fa3147c35890bb0a710bf6a49806906020bf43e84c05ab9a02da5f1c4d317b50836019820c97a3524c1809381177e01a4199833501820ac47dd82e30f561dc432c86a89517147c02b80ad15164efa5dfd493149a4d72514c849002a28a25dac29d27512ec628d84c526ad2eb62328306974f130c8ff4ba38c9a2e8c8744ba58a5241a25d1c3230cc92e8615684bf06e92e7e2839382973b52d43d04b9789aa256225bc52b223d03e603780f9096e05145ad4a89950a2a243428a8296fb41f4a0e4b7590ae50725b2cf2d03ca3aca5b1ce6b00c638525b0c03f23fa12625acc5130b7a06c4977424f85da093c4744aeb83aa2baa2a0c4d50a8111b623682368b8316f40db85ce836b17040da4b57818e2cd24b9c1a5209642e2442c9732a151c9681581c30206102c0f845ef8de221bc44288710fae16cc2f792f12ad6076c3924433806a10ca5aac19702a620825a0c57529b52c8e0668301237d2bf61768bbe95af02dc06f4ab385b2503a555c015093d29ee0e380a094df0b643ae934e94d7035c7ee4a69877e446c41983ea9413075c9994973839e03d491b92e886b30e7408783588cef19dc3044925a012111c05f48b58a262c8a454c1a3012d081e019851f29d2081c89d941a910f034c9d5487f809247aa0f7c1bb0b7a145486080d30ba607bc8e145458a2a032c29585449047015c49243f194ea29bc1878a6882ef01dc6b141719922543a0b7c0070f1e0ac4443400782ee01dc059828b000e31d43c78c64800f01dc059828b000e05bc3c783f082df01dc2878cb2800f02cc03b851f04d21ebc00387a90f421e2c7e981e50156462402b93ed17cd001e28f82690f5e19bc0498095000a000400380ab02de05c48e5939e8f1f0144158858c8be3463428f8093012a001c0cb91b484d3463404980071a8105de13481768b17052c270c4d90b5509a603b847d016600f404987a90f161e847ea95e305ce01dc33f808f049209a488380570f4a1e649df829502962d0419782e308321dfa134c0b300ee19bc11e82c50a1e4fb45e583bf17cd05de5e080b3047a19bc5d28077051631d401e83090672337c3d487a10f4a1e2c42b879923be0b14173842f0a3a05dc9fb8c79212a12ac03f829f052e04d44054177899a193442490eb002a0154a33897282db01b429784b88207070c0b18268816702cc081816d02ee01dc2f88d270b1630ec5f688f50066024c3d08fd509c117c61848a0887e3143c65f417782da040c059807702ee30ec2c58d2707e22fb22c5c34525360b4406981c5035e29ec5598d3e87e30e141bc83430612026468693f3056e0a742c58c75018e0fc4535458b853a1e3a1f8ca99018e325c45185f0813318c404c417782da02cc5f680b3020605b40bb803b0b1631d46a58d4f0a3e0fc468687a50f321e847ea8bb106724efc883829d053e053c43f8595916a1ad22c5c3f11a1a05dc6a787a50f321e8442b8101011e2fb402988811ab60fbca87829d0c862b0c69343f197da19d412481771a9e1e943cc87a11fa63f543d4878b00762ec403b83390a26143c65f819f14da34fc1df8b1509be502c9b082e7086a138c2d681d5058a0fc4005823f18ea23a40f1882287e3022c298915b1f8905de64b8177009a01dc1a4824082ef343464b83f102ee349a270c6752a8243a463a82e70837147c8a243f180ee070c1a18bed0b8a052c1344177992e01dc1bc83f1078505b605981030b1605dc20d84e102d9106e45484c702da00fc03b88f50a1e49dc98c41778206162c03b8177039205b4305863100ee065c0b084c717ce00fc04887a5201e12642af8bd9047a15245e3816324ca40a20bbc60b0206162c0b6803f00ee05dc20d82cb012616543d284c7201e2f9c24c855f00ee0d0c5ec823d0a9251145e3441b80ee162c23e841a8b2b040c2c5878702d9106e03b81030b1605dc0b6834506861654066841b01751656081858b00ee05dc1a28343066e197453f841b898e2b5a0bbc345068605da0b6c077068a0d0c5798b5702da05de23882cf083505b6305859516a62bf46138c1916ae05b45aa823d0c160d1461a83bf1ff629ec521868f07d22aaa0b6c23d008a120403b8345019a)) (q (ReplayFast.packedGroup 6 0x27dc7c950ff8a66213c28684a7018143862628b20a1034204ade8160a1af396487f90d721c23caa87fce590072024a870d3771d61435e28387a5201e4de42af946b219b130c5af8f928bdf14742fa85ef26813f860f092fc8f8300fc3e091a09eff081c72c82098a162e92103cf7f1f262d7c7bf8f9301063f847588057040e3e040ea81d704113f86041848b016e14bc2898fe10336069479594ab1de93dfe3fc80f0964f160c59342099dea43ec7954173a2ae03c607880831bd6082446781731cb2071c04184c3007201742418d251a423dfc5498eb1016e42f6924933a9eff125424b855f0c16271c7bf8f2b024e02dc340924f1d6108266f581731cb21454041851b098600e402e84a710e221bc439884d10ae1e6424a939d00fe157c2c3814b0182168a0b9d4f7010503c66f58f55217a3bd40418039098615e40b98e5901e24634048943304123cac75885bd0d7a02da0b9d0bd1dea020c01c851b0986120c6918d1f2b863cac2fa9531268221c42f78172a17b54fc0414bb180ba054c2fa8bb0a0ff00e483f90ec99bb018c2918cdca17703449d250438a3e42ec9d84ffd8cea14540dd85bd05a242f499286969527147c425900f1faa215c4398a9326653cde1308f36850b0a140174be98c2a2d825e8c08b0a623ff20c3c0c9030e43840934541a6a2049a0c3c1870a8237d45e890cc830f19bc04190d7293637dc2418bd1030e37d42d68511009612240458be917ce14c461b85028a8314ac06485110a812f466528bd110a61e2c0648be917ce020c26095731bc208f4aff95e3052a0b9c5df833497a30324821808329aa43fa0c3c7bb109603240c38bd121ff55a46f04bd19bee43dc093808301920c245f48be729aa37d42888bd0a1ef0324870d307002a4aba0c3c4e50fb61f1c3c580c90116122c03690c727020b9c0ea91df05823784006823911ce01240178197030e05fc6e350d78a364336a4d8df6a167135c2828fdca15b1d6c2e85099a46a4f742e9509589da4d32836c6eb263e4c2446a4693a0da4a2c3aa862d0d2541b634a86970c5a188492c425b806e01f212ac25b000a0952825c7d71fea38d2821c0d70a564262302c3bf156a08f48cd939e848f181412348398cde08f43458839058940fe09383bf1e3d1b6602292ba8d9b1b3436c864091e7072c479438987120dec15b503583ca503280cd333249a2c5a809c19b230a1e84a1950058af24a827f6c0630e153f469358fd123493eb61a98a9c9f5701745d84fa980fe2c143cb4f978a2616f48ae9379005603f42bb92c89f2b14244654c3789da30da7c1c25b00f6044a7b2c3051f8923ce28b82d911e53cee85892f49e6f0ebca7947478e8e1aec3a44f058dd63c06836931e9d8324fc0b4470b8e164d0275fc15305f139a6241805d098a54d2712c797010137ee8d0924d0a7535fe01b829d1fd92bbe0ed8aee953f144c97746d587c22a7a0f7c88703dd0aae01d86d480d70aac0354d7b8906487a0a6c5790299077e04695328273077c09c4d77806a45ca63ac0cb18e929ce0e28a7294d7142c5354d5b81ea3cda2c6c0510b190d6637a835894f7145453d494983522522537c51714dd0bde23982f6994716e465145bf8b7e56fa6abc1c303e1354e00a95ca9a9b0b2ca2c4d3d875253ea679c07719e533ee0598d7e99d7148c8814cd1807234f2125c0410495333604692e2992b01148804ae7808647ba093c1270106136c09380830a0e2b9a632c7af231a337a573c1272766020a1d8cca501050ba614e803319be1fb43d2800b2999049e6fd82e91eca0ec40938fa909962b9c76085f523ba163c297808b1aae354c3ea857513ee25647829417003239a40a980ef12e63cec0ea85bd032a4e2c39c912a95cf0ec40938fa909960ba47b287d512b23c147348ae703c253a25d5d13915171db435342e98762129c5458bab05d23b02545ca8b1cd21e840938fa90a1a0ec497d857513ee3c149bc80310daa3cea5d5ca8b1cd2049c7d4850d07623f4c97d85751e0a4de49358f3a95170ec40938bab1f510ec60938fa90762181c73443b187623eb46fd851b024e3ea4262803300ba26fe4df91828763049c7d483b11e76067c28692c31e090ec60cb90e2824f14cc6fd84c719a2049c73480bb07622a2c6328fac951737ec263853319a2049c73480bb094e0ba603682e8876314cc6fd8cd1098e049c73480bb019a355c6a98c951e7640d42d98f05115e33340ea90c71f590bae0a5930c824f14cc6fd8cd105d63d946ab8d53024e11dc76041279bf6131c01c81271516125a093cdfb00ae131c1758f650a6633446758f83024e3cec01c8481151651b42af8cfb234a1ec43cc82f9277e052c12683b1002533ee3d791a4951737ec2998cd105d63d9406984c70072212c42a8fd50f3e11f454545f38f5e216485943b181ce03ac782804726fd0bae0938f3b0a6637ec66884c7007217d41758ec118ea0c04957938100aa3eb428d937b27190bae0eb8d40824f0bac7b285f5037637ec1758f650a663344263812701923b046a6941a824f37ec1758f65098e4d046fd82eb1eca14cc66884c70072355c6a9887110e621343cc946d0abe353476081271e0a3f6c67d805d1f59049e02380f522ce40642f9812709ce0ec4aae4d4d90de3f549608dfa85d737ec4558ec100ae147c0d7853319a2) (ReplayFast.packedGroup 6 0x30bc582804d191a2dfc66b8bafa98e2d7c6964b7f8846340c582804d191a150c6178b9f0a1e31ac7e88cb6960b136c5bb8543185e349c1a295251a5a01742618b0519ae3e0464692e9196e14846689432960b141c5bb8d272a4a34b426184230a8630bc01c8baf067252dc63593b7160a33aa2a1c50b15be108c6818b770cfe01242858d27070a0d1c1c3834909b63f7463a80730a02108c6818b771a4e34b426185290a16012401c838507060d1c1a18c6b060e148c355864328be216442e884d0f6e125c30582772242462432d854296ef108c82f8d0296db018c3e04423884609245b68d3300ee02cc33f93ed05b92db61248423174a142c28482de88472db4617803d08462f8433f80b31a6614241c28383242219d49038d270c16024c3d2900f092e130c5468d2c96db108c33f80b31a6614241c2838316da032c18385290cea481c355865727652db633f80b31f2a34ca211cb7f1a6601dc5b68423185e071c25144239a722dfc699803d01261ea485887f10f16108c3058b6d09b209241c283792331108e03b823d0cde09649cf868b068a0d0c39e83e1084603c25b6cb7f1a6634e412486dd0da61904693861516da30bc9c38be096db18541a18b6d068a2ddc03b9003098e2f82801c66f0db20f8407881c520052dfe69c82490dba1b4c8c98c2f232e19046938615070a09241bc82b717c2473c69684c309b62dfa8cbc50b070a0e1c26b900d0ed2032c03985270a7d464e124838506f212dc8c984d7232e182c8ccc2b70ccd465e26b8c6b047a00f44278c8d2526152465b88eb01e1464e69c823d04921b7436986411a4e18543f6824b852a2cea03cc0790495463e064900ca2e700cc8b98092a31331ac1c18387068a0d2406a809d19ae49c497f8cb6a2e7463c105516b89ee432a57ac60b15e9459e059858d2242349c30584c71991456e9f68082a2774c7c46a88930da93e4e7c987169023204489acff523bd44a60bb8a731a7d448602495f8a237147c57e5115a9b23fa211ac4c5006608d2883c2ed27aa4072881c2ed18f944064248015099a2cc4276867d093e12842aa912aa1ff10d40999044a1c33fd411e91d3002605ee0bd939ea1af015c9ff508b807e422a866c4e90ba5420624484e90d2e1902830cd3d075241823a3d4e50e8d1ba63748716a0bb147c26391f4a0af10f41004fe589860ab27cbc69b1f27452c2fb4c618a3e31827c8c0b71f391406280949681ff16f42dc80fe950718545414f7f872245aa589c4c72aed10c64978909061a24121e4c431079125561f1905c8247256c091802e92a7254c4aa802e95d32ba458985e716113dce2858ade9eab0b740534ef5810637d42628fa494a3292c51d85e714a13ac628b86909cb3139cad44deba5aa0c1a692c43d03f9348e27484f90b9d347e13e92c68d7f09f435f4d1da242020a654c7110ee92cd6156812694f700cc883428990a21b9414446bf8dd24b1a144d0570e2d0a1621c8800840f0a241424173897e55fa078c6bf040e3d540788f91166a03c47c88deb040e3d5472c803314f63bd468e80830a3a28547958fd10b66067c75881731f2632a48704d1d94f63bd40788f910a1a39646f582071eaa285426a94b71e563f447584a7b81e23e444278a7b09ae020a53dc0f121fe3e420b9cdeb040e3d5435f90c703aa07b47f28f2a81e303c472c82071eaa1afc53d801502e64c5c7c940f1840e3d5435f8d2501e23e4c68f8eb1016e431c88181d503da347477a4d1f9bd634940418d231a3e3dcc7958fd107e93dce6f58d250106131c28e8039040e3d5435f81b111324d12692c08f1bd6081c7aa90d70d7e513268ecfc31e55319617292d88bdf08f4a7e8f38840f17bc7c882071f2603c43e585ef1f2212fc6328f7f1bd531962f78f91040e03c47c945ef840e14342f784d5018117be6f582071f261afc4ac884f0bd6396477a8f732992020ca868eb118ca4b02103c6bf2a0e020c1038f910aea1f5426594551bd63bd472c85f502a625cc0ea81e1218e3ac2103cdeb0d7e541c04184c7040e396468e8eb10bde02da68ec6bf2a0e020c26382071cb2209c77a815300723472588d3130a22135458848af8182256235fc8af1cb21afc7c8804b22021afc7c888af1cb2256425388af1cb23e5c28a80c08ec313047f646bf9f2e020c28e88af1cb237ac07884c700723e4c3b08f55018e3ac435f89c71e56079489a91f48d7f1d847aa8deb115e39640638eb100ae3e5c0788f9301063494690855f28da212c7ea93f905ce1afa3b0cf9701e23e4c6f58083115e396410280e318ea17be297848b0072131c2408515011234946918d211a3e4d04a988871109a51b42af85ef1e5616f40dd85bf0ec217527cbc8af1cb203547aa8deb172e3e448668f7e915f023c6f588af222a3e447cb8eb101b6285479584d5109e3f4477a4f97896e22be6f5808f1a4a348404180e501be22bc0458f9101e22b5c2638f93220614bc77a8f971e56067c84051159bd6023c283911501b614ac8345115819e435a5a0d2b5217122be04190ff1dea020c6f580e501be396401d8d251a42445450a8f2b0b660aac65488af0f523e4c0ea878b13ee46ac02882e71ee62d04af18126a22b396488d9115098a4b6c7c951158a3a445288dc51d097e4456590819f142a3caa881c75b1aad43fe02790ff2203)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c20f1c0d90cfe001c36e86d3068a0d0c0f181f90c82345c30a83c715ee327c1a98b8f077e2ac466343c781b2078c0fc8d1717fa063425f84c31ade4b6c2c641f9928e02620f1c0d917fa00e404c80b1189633cc1568093097e130c3d08d6f1faa4b6c9608c7c81b3120404c838507060de41c38077051603645dc866f03c6309c158850f18362c8c5768c0c83c7026403b828b1772131c0c6842281b3026403b80d315ee29cc4a3834501b234246458ab119660efc0d081c71485036604c807714e6034c11e80d917ce131c3ff95ff05ce0a548df40d98c2a026403b8947000e1b74369867f0c82034c57b818d097e131c47a8bc701b245bc8878ad5035e005427680a0831b08f430a866f1ffe1b647fd885307c2548206cc345068612ca058c0070132358c1458c4a800f001c04c80d9000e02c41bc83871d8102c600384d70dbe0e1c88f8575289e168a003c099051a1e3c4018007016201dc0c681f91a26078c659833983da0a020fcc54300ed078e05980930f4219bc6bd418d81320a3400380b10f1e200c03b80b3031a078c04980cd067207e4036949286731e8424195ad016507e604c8077019a0814059833906862ecc11e80930cde1ea43d0878b2bc64e7c173842f077e0f1c6a284712ada0cd448a8487090a242c14a839908ae1fb44218613107906360668345069213540f684f3031a030c0cb82e7012e581c3d441e380ee03340598bcb01261ea43d0878b10ae19bcaf182e72702330c28e8483098a1eec9ce85d9214102c61468bfd0066024c5fe87a11fa6078c0668cf30162331c9789329193d02c60668cf30f1e345c146808b091215d455380b11092432c6b7804f00ba327c47586390105078e3c78d1703c6331c287884483c70c040f1816b07060e1c29881fd0185078e3c78d1706860d249fe8c9f0e52456a003c09903f2143c003416f9fae208a003c09903f20a341a183490faa001c0b793fd190a078c2628cc3033e326a0f1cbcb033e2f1a0b7cc8501320a340b78007100602443d093ed0f4a453c7ea87a90fe208141a1834927fa28bc5e08bcb17b22f9c5fa8bc70906018c99980eb06a61e040f18113047651a48208a718c160952517c4c51a8a344c6618c9b28d203ac1a9860b1f051f560fc8c7d198e2ff4146834306924ff47e88c9e83f30a34047807701ba33cc5fe8c7d03f2015c0cb8add198e1f543d091828fab3f547e98a09224e35bc3ea8c9e908b01dc5fe8cf306f20e1c1a2834325d223ac0b48c9f0106054c1a98a2e83f301dc63e8cf307060e1c94e8cc703f2066c0eb8a3a8ed30e141c38adf0ed214fa401c033007a2f623b4c07322d5141611e928c81b3036485944d5868a0d24422428d851a1da462584d5051a1da46258505070a0e0c1bc838714da30344278c13100603645dc8c1f04024b0496f8aa70f5e306c3eb85b32b7129b60688ff090070a343b4837518951da66529033009633cc83180c9231e2ff44a39307059a345c67d8083047a00dc5588cc7077e4e7c401914f2002427c64f458d956231f46798383070e0d141a18cc703f2075c1df8b49213e0d4c64f4173a60205cc98144dd993e1ca4663428d80ee40cc1468077188613742a1c06d235913765dc8c0d0a66015c5a984dd0f5e501a26ecb530fae1372280c015262d13761bc8383070e0e1460d807706860d249fe8c1301d6500c73381a108474fb461a428d80ee108c025828d0a1e3062146c42300960a346068bb900ba013c6098051184e00c428d8483016605e6075823d23aa43843c287af100602ac0bc939e851b0a34211c4230f1e137461384890116432c02a8077070a0e0c1bc838706860d249fe850f1826306c0758bb9006e146c24180b309ef16cc8ea44dda1e601da211c4a7070a0e1c21180730ed1108e2538385070e01cc0598489070a0e0c1bc83872196023460d866f181a018c241924e868f065c88840998846340c04c8d3300ee02cc33f834718d602dc693805109ba43cc61744dd8846340c04c8d33016619fc1a38c6b016e349c5f085431a5a131402e858c868f026469985431a5a2f842118d03068e01240288c2f09ba349a1a3c543070a0e1c0548073013234cc5f08d2d098a017427b80b30846340c1a383490a0229c4693803909ba30bc536866f174e1e5442593bf092e0a54342916689bb131426e4a718a860e141c380a900e602646998be11a5a131402e84231a061da42c68c2e8a8729c42a18c6a94e3026469980b30cfe108c68180b71102014469345438a862f8461790c514e2469465b458d8b1a0a549234a7181322d4c699454389162f8427b80991a6601dc2118d03070a0e0c04480492196220402a8c6b060e193435584fd0a861ebc42695c927124fac6934543813234cc28f8be10a8601da536c0991a6631ac28f8be100ee14e44378fd50a8746940558cb703aa29c227bc4f70a5a34b227bc53117c2026469984a709ee13c403b84231a060e141c38c6b00e6432c024804d185e32347e8850f196d02665f08b771a4e2bd466b84231a06150c69c8099185e00e45cf850f14da31ac65b8d2103462c16a28809295eb108c68185431a7202646178b771a4e0d145828c8d25d232dc0cd94330f4a1e645af8d2d09860fbc0b0829515e92c162118d030a8634e404c8c2f16ee2ebc693454396ee349c2118d030a86) (q (ReplayFast.packedGroup 6 0x3c7c11c8f15090a3c6c93a8a2905ce3c646e084c722923a1c02b8c7121564fe2242c2f31e3e121490d8f18890b0bcc78f867504723c5402284c11b823fbc3cb842f909a1b5c24b440589822a4a1e3c5090c5e135c93342f384723c541798e2f078e12fc6e08037053a101478c87ab0c1610bc78e84578d622b62217c4bf0a224eca202cdc1078e0bcc71784c709863c747b98f1a878f0f1c78c8dc1047212ec78a43c784723c541e38f1b1b8200dc14e840527523c72202c3c71e3637041798e2f21660fbe02e82391e2a0a7401b80cb010220fc74343c785e638bc26687ab28aa144404484cd091232c46569101166214b4281855522561cb439a877485e708e478a803d1b8243b414e87a50f320bcc25d808107de3c6402a88491e350bce11c8f151b8243b48c688710f4a1e643d487f1053a12fc1798f19041618548458f1b05d209542af910f02960d2c0878021002a04ac76742f39b820bcc1e88f1c85e712fc11c8f150d62233c9218f1a847337042028e2f0472181c78c4239880a38bc1e38f1d196232b4263842f1e3e08e474380c905e63c4c0c68f17059a0bf629882fc85e7101471782392ae63a1a11cc42f1e3e0f1c78e84c700721014717805704724fe43d787b11fea21343cc8fff092e4efc789860b052a012416495fd04e508e61e38f1d085e3c7c2028e2f05ce115c30586151e26012416482b1287609cc11c82f505e60cbc242851510fd1216226834b195600e428f8caf00ae131c240819708123c5c243946d090a1e643c293bf05f2153c08283a70f05121641b8484890f214c807883b090b21cc1f986850a71115e28f8057098e00e424084971096403c7ea88730156506c33785db254910be2028e2f05a2145c1e38f1d085e43dc743442f898e00e402b842f27f21ebc42694ce885f0b9c93a92071e36108e3058a93092d1016019809308463c641e38f1d098e1e948078033092e182c2028f1f196232b49694423880a284478f44058066024c8c683c71e3a108c743851f0f5e451417395cd1e3232c4656840518a23c6a211c3c71e3a573478c80330126147420290f11e3510163d287990f42215c1e38f1d2b9a3c6401984c5130201746e043c789b637045af8f1b078e3c7c1e88f1909860ab45358e2e87a314a48a943c78a520f4478990bb1d0e3e5406b8e2f1b8228349828f19097e0f1a1e8c5090cea47e21e3c509011e02a405d8f1501b648fca308f1a86eb012405043498216056482d931e866f1bbc1f3835486471aec3628566828f062484d4141828e050217bc40507a10aae002809684e303243b54221a01a57cc8e441f983a251d20f1c00700a60d0c0f18103192d078e029800703c64fb469f41e380a6001c0f18c3b0a1e32fc15587a11fa6067c1df85b32299078e02980070a1e32fc2118099068a0d0c89481f9038e068458e8d0c81b3182c84540d19faa208a058c4c30175014e05880b30902001c04c834301a200e43fc8cfb04e2345c11e80d903c6312c110808305ee327c02981ab1102025c6b787a100ba531c3c08cf301d6143c66342f7868600e41a2810325d233cc4a48cc728e22c541df87a90f420b9c3c58fd310ae2b0c93a84df0c8635bc136c4c328bd088605887f919f60bdc04c41e381b202c405987f919f602641a182711a2e0b440649307008e327c5588cc703c60bdc04141e3868a0d0c1a9822081b302c405987f919f6026406881e318960b443fc80b1016602640688cfb03c6312c06c8517068609c468b826d05ce481c9a7860b06464c1c0528337008e065c208844d193e2ac40418cc706a629a2191c1e3189631f40698cf306461ebc96043238072213424b84c3169e35ba136c1e318960cc40698cf303c6312c28b8c7d24ea481c6b7860b03c249720f1cc7d068609c468b823d0176130c8768fd924ee35ba06cc0d10ff202c40598c7d00ae026467d834304e2345c11e80390902145c06c9307014a011c0cb8c9f1562331c07587850f621f64a0f935119e5036614a87f9016202cc63e8cfb01320d0c1388d1701a20e0c1bc8387068a0d24069832319e603640f18cc7282249c40d98083193e05a492940d98a4603620f1c1d70072503426180d9a4ea35ba068c0b101661fe45fe40b18162026465280b116be10bc04c81e3055a307c5dc80d90686310c0688c0d25be0f1c92e860b28750346058809901a202c426d83750161078e05884bf0f9503660f184bf0132001c36e86d30cfe0364320826d0162141c5368507223e13c43b441e38132001c36e86d30cfe0364320826d0c1602c41568bb9007219bc24b8cc910aa1cf43cf8977181a1b1c60f8ebf05f2304c0a585792051036604c80d90562078a217c0b10847292404c40d98162026457d80d8878f2ee46138c1f1886303430a92df24b9078e59d80b081b302c404c80d917422ee46138c430c2a130c26d8ab881b302c404c946109da22cc05884d10cfe001c3698d70816319fc00380990dba1b4c06c81e301060f1c62582ad097e02c416386411a2e185411e95ef0fd902c606c81e3010602c41e3809918960ab425f8bfd098635bc211867f000e1b74369842f1fc61902217c34328762a0c68b4423a5b603721e3c0d903c6020c058867f000e1b7436981f90c82345c30a8099059a427c6798bfd06f20e1c64f816902a62b82058c09914e6) (ReplayFast.packedGroup 6 0x51e2008146845308a4896490b87660c9c23f442b88561162459c3ad080e11fa457c153163d228e2ba85d0910b4f9404a4881a10a0312422c39d29f11d9683880231c8a066471b47278dd6042c78042918d4e0a4435645858cea1a9a2b9c5730b0a45d2160c2ed15fa19bc002800105823f3c474463b808a3ce2314c4ff17a115568d8901f1636469a067c0cf1b9a008c9858dae88db46c4259863e87ab16ec39685d4819f008c6d780cf047206a46e382cf8af202f20cfc1630afa1382067cbcd1796065c85e80231b5e065c6e780cf1b8a0a2c9948dc8819f373c299808f06121ac49948dc9007e02dc56b8d9d1a9612fc0b1902b0af208bca8185a28047065c08081a5033e00ec11c8023019e46ec6e682cf1b8a11b46e7911b07aa367405b8dc888db2f345e590bc87ab024c3d490b10d624452167c75f059e373c1458dc90aea1c9a167c471059e0f52212c1450b2d1086049909d276103662af80d8819f008c0d2819f047200ec08081970a0e2f2c8dd8bcd0eca455c06780931b3a1e84294867b0f9612fc26791ff1b95008e3fc802286d7483c9a5846c80470dac2aa81a5033e08e40d58101032e331c9258ccb010610843b387270abe15d479f84251e864f2425f8022884b130c9e444219996331c7a38421019a11c414590e504662c6479f8167222242dc2798f7e8843332c66380b710890dae2aa81a5033e08e40d58101032e1fe4041836b0c763cc21b5cccb198e02a4238862911023d1c2898767059e1d9439384250d9e0dac9e984209103332c663828b108b20dc79f46299996331c16386291e8e0a2c79f850d00a215d43b2862b284918a628987670c5255442e94765ab161d942b5874e9087205497b483d8e2a1c4c25a47ff8516049a2aac19f007606ac0cb87ff1086211441e8f35098e15546a58e8c908b067c0d587ff032e32ec65e90bc908720f479a88430b1a049a421d5cd0d623caa41eccbb197a20de88885b90b76203a408c6b10165203e89594689007052c17447ff834a067c38382388047144c3b392492b16174c32584f30cee008c25c47d58ebe11c43bf4421a15208c21eac42508420b3ca9d8f630cf2537c1ea478f902a15c489c938a8f07013c2868583110913fe2dc84ff09e631e20e5c1cb23a11d4e27d84e905b21d4c34b477989d213c48344763873e3c123aac4fb091e123427886350cae2a2c370474b8e961d5489147538ea61d8c8914769831a3a5a18ac81106291ca601c92aa8daf3fe412a46c58712465235dc6fd06d10ec606388a282e700fc3b390d10d21047e08f949c81af0b443bc409b81361ca47a5409b8762026c79186d71d4e0c246f086bb1dd6378402b8b110ed23df204dc6d71d4e145418480d701061b146f0878302e63df404d89f7115d1e0e06b87830105035e0dd85bd0a2a035c47193208f071b5c7538de100ae1da6263870a8d8b1b5c75387291e96209c77587691e4606ec9908de12392006401881530d8a3df23b4c8271dd61ca47a58de10d771b5c35d8ea68e531b5c753903326a23df40938de1090219bc02b81ef249e3c8a36bc6d71e9604de09b90c08daf25dc04181870dae3c8c36ecd53255d1b5e064882715de3baa0b9c1731efa54647758153006a1aec79181bb29864c7400c80830d8b2d6c0ea905c8d77066426a4173aa323bac025918f29863a9c0b98f2282f301040bc45ef81d617ba331c55f209d19560db85bd21f6356c10046398592463a313c4c52479163626385fc8aab14cc60281268a87015c28f8039098e275a1e4c7230791149e1d98287056d14260f291a50b6654e226fd30f23490f3631b84d907991356a5891a4896703dc02681cf06c215cc0964485924a07f21e3c0391fe64efa179c0710caa12e213ccbd10b7616e431391e284970b5ca8c423985e63c4c25982791e36370417982391e2a00e426183c71c5e4f248b9809305321e843d28857201e125c378824b09a2121478e44d1aabe543a242c24b1e3e0fbe2898ba484970f1c71782391e2a370401c8093231a21c413c8f1b26da3c7426187a5201e125c305824b22e50f1e11c83c71d0e0fbc05b8c7528990f1e1798f1304f23c6c1e387af0f623f54426879910b621bc2428dc104f23c6c29184c328be190c11c8f1500720174040829526da3c7424b860b09b6198a242d47d1e3d0f1e11c901d1e2909e61e3848504f2134c6e082391e2a3c7478f86b105e63c4c87e8f19016e131c5478e8684f30bcc789852709a232c4656864d16624ef47f5858f04f2197c70e8464890b38bc5af8484899b036c8ab448784ca197a242cdc1078e3c7c01982f31e263c742428487098e12ceaaa8f18890f08e478a86b11a964b6c743448584723c5478f8f1d0d6212fc2668d4b1e3202dc74343c79b8208e457f8f1d07de039426982f31e260f1c6588cad123214b492f43ef85e651f478943c7897e131c9368f1885e708e41798f1f0cea121478e8529078e3c6c93a84d10c9a12e496d846500e20c1a1e3c487090a3c741798f1f1b8208e478a84db078e3f7c78c83ef247e38ba243c4851e3a0bcc78f8dc109860f1c78c448585e63c7c2428e2f007a337c3d28799090e3c6c25984c51b8112ce1798f1f090a38bc01e82391e2a337c3d28799090e3c6c4078dc0890f08e478a8a29262e3c646e08055053a131c040448585e6))) (q (ReplayFast.packedGroup 6 0xeb412884fb09f213a4218843b120e22cc203932d0d222c7c114812712260f8c47d94d10b9908a6274801d20460b840d780a0828f08a449986b903720dbc4828931121a0e9446a89071126051c1fb86d51225051e0dc890512620ea411489330d7224341d288d51036051c1aa8249125e241c128829112261c8c83686b111ca020a148c445126a0b7438f867f20d9051e11481b9120e0dbc218843b121a24cc12884fb004a13c41eb865907c2244c2228147052237aa114c251185e0924499892f1262243418e88f708560f5c32c8a6b07c208a421c8912885730bc124892f126224cc35c81b9120a0c7447b8d3d11be412448383a904a203c422f86650b3a1ddc48b86a3085624222cec4f909d21034a71445f8372241449989311a7a235443e802d003a0094015877f124211bc23a859c863b06e448289331a7a234c849831d20c2237c82488d51036236c45c8907075224341288c4301e21d8c422815308be245a621c25107ae411c16e4c2f837224144998931121a4c7c4699093063a0a225f3c27f10a124a605b8e5a924f13046f84659926624341f488fa8893287c4dc83e713b5100658f893286df24144978311122d06e6499836f03721004483441d883a1a145079053136910764dc9053143910061328b1e837306e41b7867f04a210041728906880306e41b7867f04a213a400e82dd014506e60dc83210cb106e6494837f0802249c20e86590eee11241b7867f050e094401284f1060e06e405f440186de19fc1288401120d24a632c828704a20ada493c36f124e24a2091c02d003a009401581230d0a257258ec48f09122c72494c4fb091e0c6c13387012101249e1d78659050e094413082b686df196449484fb09d22f9c3488777124e0dbc14382510eda30ba61ac48f091a0d0cae34c2f856e12341bc906e97cf24a41b78659050e09440128be7185e0dfc1bd83af1bd6241c0dcc25108020b7c20f81b9038a07f2617c659050e09441b782b6880313a400e840101420b7a60fc98707ce25fa5f3c36f04a20b7448349298cb20c841b7c36f04ca241a493c7110eed0dbe32c82491266249c1b786a30ee90dbe37689291f8224c4aaf888906de235438d4b1f924e1a1449746598cb224ca48dd10317cd1966012802d003a00ac49089310dca24bc27d84f10d56196c32c87171236249c46d85350d0a22e43594aff873e2c7a556c48f091a1c5437085990e0924761d587188d731bbc37289ba864f3e6c30a8fa28647123424584248637266c57f899684a30944184848f091224cc15889310dca1c5c46d88df1172412419186b90cfe19044838701064e0c6c486891712120e641f3842a8d730c2449989310dca1c5c46d88b90d6a24ba191c92f124e1a1435a431d86e6306c857893484a324cc482892f126234f437283090efe1dd423984790d7223dc556891b18364b1c124831d0cae249c128890d206e1c0c191891c863b1dfc18e84f109f61aaa18ec31d120d306e13e827f12121a8c4944aad9262241418484bf27262ab413e89088d7324cc3ba877f08fa11e4016802b003a00944908905125e24c469e88d510fa1b942ce891b155a14d4484827d1a7a236c45c83090d7219fc37292c70492306a2cec59f0b3a247448f85e1270a2404080845c983713e427484890b9a57dc2bb8d7093f317844fc4c19849219fc3204459874210a41ee84588a9301042a44c13807250fa606c1c929c5301601f849697eb189493743c987c60f22035c30300d51946038865095ab014c56a42f38a5a0bca5f3c0531a4d2f860198cea8a8f151c9534075800201d25ecc4eb2b1d2f2e01a9514978f00dc8004bb38332442a5d7cab12b252e8605b80e2908b0f5c4868907108a103408588fa96ff508c4b749f196fe27c25cfc1e504712e3e016801d004a00ac4ab822b12412dfe24989fc96ef282c24989f296a73bfc76b819d1dc52d265a480231cc6068471b4b499dfe3b5c0d18e26967719bc031924e963b1c043204b1992d6250c50e89f3137204cc9f04a83805a007437c8a8294db11145364b1189f613c421d906695ff1a144c84afd89d20074050832b014d2bee274801d014e08ac05142a9a94e020a152c2a906de0a9257bc445139d2bd60598d6295db1c443959122866f0e6419b4ae192f209444dc4add806613145064ad583c605da55cca0903ae2a9e82587ae951f0efc0c04a838dfa09d24c0c9c112a226041ef8f3713552766381836c93a727644e94a77930e0f644bf4a7392fe29b64c283e1133529ae48b893307ce2432534c85d0f6e23a2533c299054200e42a1849700c6147c358936d2a3a05c49a9886f0e1a23141788fd5114a46e44a54a49a1fe1fd41514a2f8de20a6442b84d0941b436c67549df847a0a7473449d7807e46724c0c95113820f8c4ef4949835650e24a3c50d0aea50aa43ac08d0b7a21d23a4c56b0b991d065428a67061a29da30dc481214d0c8e46a889310fa236c44a86850efe1d243a083ad07ae1b0c191861b020209241b24925873e53d2087c10f108924660f18053000e338a420c43b064a207a393c3ab0e4d207e116912c86e3113418883f086af042c1f28357103e206c81e884106e2056221ec43d0876030a293c133085a4112204c40920a90c86190852688b30c4422c43158cde0c520c4c18908860bda48ac4151e6d) (q (ReplayFast.packedGroup 6 0x123420b81b90eda1b84371877f087e13c4274853f070202d418d810b1416283c4a089fd123a14d446e888d08be0fe44ad410b821606e4187831b0e220ecc247848d0eda1b84381877f09e213a429f86150d0a10744dc83e907f22572085c1b9061e0c6c38883b3091e123420b876d0dc21c0c371877f087e13c4274853f0702288c5098945137a185457f810b07f2257a20bc1b90ccd0d161a284c30982381a1a2ce05098e3eda187c34503721c4405a84e9091e1234278853f061e0ecc148874f16ee27c429a808307b2111420b43b389e213a429f80b50912122c47a8438861f0d14388872b031206e405a89b51372124c4d7829100a60c3c32f86a3133d0d16388872b03120d143b989aa8313123c2468188868b06e405a834505221dcc4e94345816a06e427484f1068a1dcc29f89d51382276c4e98535085506e61d9845903721dcc4ed41b987660dbc1a28459139a1c443958c35137206e437c84e909e20f64239853f086111ce247848901663064829445987660dbc02984e909e214fc4088439816a122c6b784c317f910c637c848f0912414c04182490eba1902215c5c90ebe25441ef808283730ecc1b78053016a0dbc1a289cf0e221cac61a89bb143a1be4274848f091213c43b9853f1406277429a831107b2020c4bd89990eba06e21d9c42b016a13e427484f10a7e1dfc1d98a1f140a14d42188659133510c60418a6d07920fe60a3832b08f50ece3bf843f09e213a429f842b016a051c1d98a03263e235440d83f9131a0cac40f893d08620fa44ab8b8f173510c630581470916020c08784c10792422c04e8e6487f30f24206898c876710ac3bf84f109d214fc1d98a1d073e1c6c46a8893086211cc23a859d028e13a400e80e5014e0fe436a89cc88630ecc50e842b073e1c6c46e903d0efe10c44cb80b5098e10fc0a3832b103e250c397896b044a11fc21c85a8876713c4274853f085602d429a83b308b2020c1f08af688b31dfc27c84e908e611d422c8659881a174a22cc147003a503c07243b3816a14d43bf84f109d214fc0a3801d086211cc23a845907ee0fe41d94459885602d498f88d50a6a10c4449877f08b2167620683c888b31b544c244318efe10fc27884e90a7e10ac0a3808307d20f84536832b103e10c423d894e8863123c24690390dfe16aa215c0b509d213c4218877f087e14fc21589b90d7226c44dd85350e2e235446e8893111a11644bf81470656207c49c845f129a11ee1158b9a88bf08442fb445992fe10341fb894d12aa26a2215c711085510c638889bd08571db461a4417938a124c4e443c989f243321b7c6f915d90c8e246848b288102d6191877d016a0c8c3bf40b5816a0c8c4e889eb216a13c4274853f091e1234576874b0e9e1bf44d6842b263e237c82483d91176049c0418c2120a502d619189d113d227ac247848906860d143698053135a270c18783d9134626243519053049202d432f432386461dcc2188323028e13a4016801d004a13c4015853f13d60f241b7834306f20e0c4d6881f08fe0e7c49d8205044a08ac4b1895302660d22207c6470d864e421e4c14709d20074208840f08ea0ece05380e486df0c8c4f789e309e213a429f8431028e123c246836f07663b943a5874f016e0f2423d80e287670ecc27d848f091a13c41e493c50e9d0f2621d814708fe08942f3896286df13c427d86ac864710c41b789ed064627ac372843f028e105c40f893b123a234c41683c9087211fa1e4c14709f200b400e802500560894115896312a6063c1e48fc9138510e6246848b06fe165a20bc32313d610fc23a84391276105c4c4443986de13a427c859b0b990dbe19189e909e213a429f843f0e22051c1b789e70d46268c2d4822d070225d4186805308620394071912d0ea602da218c14706562622215c44513850dbe19184f109d214fc21f836f070216a220bc3d7005a0074012802b116610344d6872712a50e060a3832d09f613a4116912d01c6039405b82d90d2d0dbe32186648647278c4f7836f13de278c2f3832312c50dbe2ef89e084531994327830683730994320418986861bf437041478372245c0a3875b028e105c247848d0eae1d341c0890d04520f644898345031240e43708901126a1c541b74229828e1d5c3af84890451105e0a384f909d2122447d85cf0df61d7c3ad8381121a0f94114c2291a7e049c02988e5125e100635880828703051c3a687570ebe123c24683430dc20e0435d84010af24e52200c4f909d2105c7f343e38dfa2bb43be43a58d5e27321b7c5ed123d08a6016802b003a0094490814715da08a21b4c8df0e350c761c0838d08fd0a4637d8aec8373051c016801d004a00ac3b9893503722482128c4c3124d08a649a81b98bce24042ef8323123d051e0dc848f091a051c1148251120a24cc497891707421ddc498871b11b6237c45c904908b2244c81c870108021ad2144c26b1639048e091895e84a3051c1288407120d09461448147075a0944588847e8513241c0dc8147063a0eb41aa822904a20a44172890512662424124827d051224c2148c147063a0eb411484e920360d941b4829104921b8c4848d1f12610c760a383ad06390d5627d84e90d224cb434b431d8452051c0dc890512661dd44988c1b0d460a2433082492a950a460dc8904845324cc0a381b906de) (ReplayFast.packedGroup 6 0x26e4247848d143e0f8420e89cc8247197419140d5804a190c27d84f101aa1a9c27484f108720dba06ac0250cfe123c24480d50c821bfc13b40d5804a0c8c27d84f10ef210049e28754804b190c218832107f2198418d867f028e0ca416e831b028e0c8c27d802509e200ac13080d508024f1435384650eda4dd48918aad0e0a1dfc2cf890b044a052206ac31b028e0ca433f80b509f2122400e802b0eea1dfc21f8349103e242c09280d5044a063c5a4812287f302d450e8a0b0dce17ec1fc861d08b32224acd43f984920c8418d84310cfe190c0a384f909d219847df85d2874702d42448d2b07f2396a190c4310c8602d427d848909e20c8469f847286431164218867f016a051c50e8a0b132e17ec373871711a6236c44d8895118a098c30e89790506092448a89a51f7e0c8435783a288b3190c22c84fb09e211ce353845f8eae2bb222cc4e909e210e21d1c3a3130110c63af8430887341a42004431863619fc27c84e90efe0d242e9442b816a123c244848d1a1a3df4688874e88330744a714409898a40b21fcc1c7073f13e427485d307f2348a196c4c51f3108a6114832d13b50c8e19180b509f613a4244841913d2102437186fb0dfe1c0c2bf89ed13d61a444f289ad073e1c6434288db11aa3c2c44a88930c3e18641a986c30e85102620c89e9085610042068409224510ae27484f10a7d10262bc874d083227b427c90cd091e12344f5877f0eea102481c89ad2276270a20ed0390ee9106627484f1083a14fc215840d091e20740a3848f091a13c43b68419118e1d3c420877c883b15dc27484f10a7e10ac2d4840d22461d34206841c885702d4244848b11ea358a20ec48d0916106424d91228423280450e89b90422257220cc76d0ee9104613a833b1f09103627d84f12789100605a84891ac605dc40881e28707146c58b8f0309590e0628d8a9b0a6d0cb618589a485ef21bcaab40c18072305205ac0c1016a1dfa137c97917ce285a05ac2f70182051c27d84e90eea0e0c11594d1016a1a441a4831b065a0e0205ac2f7016a051c1c194d104560304137832b013a0f960a384e909e241a4072426f8dfe13ec247802d003a420432e826e870713e406090cc865b0cb41928cf1024e11145394349828e0cac206943484230eac10883488703051c27484f120d22e821b4c14709f613a4195869685ef030413bc4f909d217320e2c37f22a9042e30a87288183030426d80b4818303043be81c50822051c11582f706120c741b4810b04ee1d2a1b4c147038a08ac17b830917410bde0e28411028e08ac02982f7063a1d2c5d042f7818213ec27882f7028d0716060814709f613c43be81c505ef0c9435641c5838a051c3ad8ba084ef0de4029830908fd07160a381c5003a034c063802b1a46090406080b5091616642af84bf0e9a1d6c13b82f7070212541b48d2f152631ba1c0c48b1ae631fc24a8aeb07010da62458495201e21cc1b4854318f64db4641436989162fe45498bc485ef00e40218bc884ef123c40e8baf070e0e0c1018380838b051c0e2875b08fa2b5a0e2c0c10ef906be1979245083103061b4875b0e221cac0c480b5028e13a4016801d07ca197413b81c501820c2405b8ad701c60e240538205035e089c10f8afb05ee172458c84190802049a060c1c5003a0da4388872b031200b405a83e50cba09dc0a3875b09d2030405b80f115ae038c1c480a7035e2bec17b84188183051c274848b065a1114060841994ee26120e2c3690eb61c44247848d038a0c24029874e838b051c274801d016e2b5c07181c5014d0f961f2877328010f961b4875b0e221cac0c4954f06e619843518aed00a61dcc8bd4373891e122447743698eb61c44395814706d20dcc04e8ad706120ca4029912315060b8a1b9c75706e50f6e0a384e90916038c184844501820e8c4d589c107be25421d1c3a3129a0f6c4d443a387ca0f644a743738ee61d6c05a814709f213a4247848d005640e45768193070e0e0c02985cf0612167c05b8ba1040608c21b4c7730eb61c443958189091e12343a787590832014c18480b706120e141c1837907ae051c274848f0912037c8e88641056e0c1c1b488110452246c4b84369943a26e4829833b95c2282a0adc3a30266056c19d85270f910c461888986861f0efc4c2410b871a0e0c3a540b582160c3c05a848f09121dd437c875b0c81042e1b4810b061e02d4318877d028e13a4278853f016e2b5c57d80e286d30c2402984e9021613ec1b486970e96051c77280b5065a1df21b4c30900a6042c18780b5091e12342158431083a1c0458e8ee504921b8438e899907520da43fe899d075221441b98730886302d4187842b021625ba215c147091e122419687770df20ac4320441d821602d4244802d003a0a54137945a821702d4085877c84530c3418889a082170c3c247810b0df21224347864104ca02d40a384fb09d213c4195853f016e1ab45888228882f0c344be430f89e20c3c274853e861f02d4187877c87f31bec1d9c48f091a5282187c0b502161d6c0a384fb09e2199c196830e87030e0450389f912d90e061c089670bbe25921c0c5e70bda27d2187c0b720d61ab20dcc7150b41042e3ba80b5816a0c3c27484f10a7e105c3bf843f070216aa05ac1b909f613a41878691016a13c4245853f068a1c4418783b3091e)))) (q (q (ReplayFast.packedGroup 6 0x43e1d782672a95035632080070a1a44ac40a85710b9d02d62628d7e80cb07f4440402d833648bc504402b81b6541a012c3fd0241007600e877f004a007600e867f045100963ba84e909f60074348802b003a19fc0128323091e123431686572072286450d89b713961c8c1f0906c80570eb427d84e90d2e101c1aa401d804a0c8c015801d0cb6264a00ec02b004a0c8c00e86571325007601580b5091200b400e866104e6019418d8f8916fe03543ba83ad091202d427c84e90d46043c7ce8cf1250e1732087c997082e25ba06ac02b00ca0c6c33080b509121ddc351917b065e3e72032c02b003a00b4139806508160522032c02b2a8a00740168273016a12245bf8d0d076600ac00e802d04e62dfc21583d712fe1b8c37d8065035e0c240158147064a26644b78d1f12f9019605a814709123dd44cc899712de262c98f830d062223544be884110360d6449b402b8ef2009419184bf016a051c244848b00ca00ac06a8fb31c02543c02e885910ba46343cf87b721da39bc04e81231e1600d47ed808100fe3dac0a780d3018e08447ce8ec7061a3f1a06ac489064600ac0328025016a00b400e810f01aa1ac450b82250cb6195c5c8818881ab122456a8025016a122406a8b911bda051c195877d08be1dfa06ac40d016a051c24484f1091603547cc410f8912122c191802b00ca009405a814709f613c40878e6b013a08943588f99063e0cac06982cd01920f6c3564225864602d4244802d003a122c50b865b0cae1042087c489064600ac0328025097e02d40a3802d003a043c43788572a1e175c6c98da7019237b43588a170cb6195c0c4c2750676378a087c02b0a360c8c03284bf028e13ec247802d003a12342788539081a1ac4200810f013a062411282610eea1a9c32d874f0cae50c2130c4f909d21dcc2e942258efe1df41488d228313051c04e83230656034c16680c907b61df2087c40d016a051c24484f11cb6035618f832b118e1dfc3ab91228057009405a848900560354736402b80ca00940a3809d016a12240c48f6909163ec419184bf003a00ac6ff805d044a21743cf8fdb021e3c22112c489016a122c7d88323097e33d20c4c48b016a12247d88323097e051c06a8e6d01a6031c6ff8f9b1d8a01742918a690bad035605a848901aa37fa032c065091602d42448fb1004a0c8c25f8dff01aa39b40c4945f10ba1edc0a48147013a122c05a84891f6213ec1d68afd080e3e6c80e8ec5018e232423f4189891602d424485211f61035624580b509123ec419184bf21da1e8442b8cf480cb051c0c48065028e03940a4847505c1019606a8289004a0c8c25f80b5028e1224245809d00ca08947cc86b1143a282c50b895d0dce196c4bc869b11b637f444a829d1f0a1874169866b0bfe3e942ee853910e2425c7fa95cf0d11089619184bf016a051c244848b01a603246fe8f671d86019e02b870a80cb00940a3806500ce0626195814986860f8c3bf40678912023c1a180b5028e37b4a87885b10e6019c1d180e280cf0c8c25f80b5028e122406393411ead019628d8025064612fc05a814709120c243588a1d1416285c0b885390e121a6c32d8beb10de234c4bc88570752175c2568da700ce019406390451bae109c22888b313b5035605a84891f6a122424580b51f660094700950f10b246348768e6f016a12246b5834301aa1d340c440d5891202d46b5814709d2123c04e958a804b051c27d84f10c86035411280250512198419483af04c20adc14386aa804b05244cd89990dca089405a802501aa09bc4c885fb08b21862137c0b5091235ac1a183230eaa2c72112c14909f613a434b814901aa08941aa822b875a1dfa112c0d52bce052606a83430dfa2bb432184fb09e21a9a06ac025016a051c2478489091a03540a4822504de35a46b5822b0e9e02740d981271e824094187426f844a0094114c4fb09e208a49e2874a845302d4274848909e241a457a4225828e0354114809d044a08ae01280b5091239bc7008643004a122405a80d5032e08ac330848b1f6635ac6b48149064612fc247801d0056017401991830f4a1e6403f814b02561bfc3aa86408457122424580b51f660c8c25f82951c02017401992e0845305240808025016a26644bf899b0dd608a498f876311b623541eb8c1f14e6225440d9483049208ac83a8990845712243668284845313ec2748696844b08a40a34149829203540a384fb09d2089434b8229813a1dfc1b48228844b1d6c0a4c0d5004a190c05a84891ad235ac78581490cc2089411586f9076508ae0a3809d0efe0cac114c22b07c908963218025091202d40a486611332553c4bf83731f124c7c1a98747133505260128489016a122c7d980d5032e0c8c25f8147052a1974700803500ba02043cb918d230639bc04e8999132225fc2fd86e7285e2492091c323003a00ac087c12d0b3e049206ac025016a122406a8d691ad60e7a06ac75b07910096012867f064613e4274848f0912035450e8997051226e498f88d51036048c1b98641143e1bfc4f98149021e57dc4a14149943e26e40a383d708920fa41958fbd12b9048e321867f004a035450e89970512048c4bc827f13724c7c46d87fb11a6424c44d860b049218d4829826f02921cf434688b1102e08944ed822907b20e92112c44d0ee60c5c2078a208293) (q (ReplayFast.packedGroup 6 0xac40c781330a361314241826f2b762a6ca1482911c1a2a4c24b860b0cc2190ca87885910ba474c3db85db26650a4600e95bb0cde468c61182b10a3613142418077011601ac1808531118e0a4494b9401102a1b843bf877d0e7a1114664860b0cc2190c34e950f0a0621642e591d30b662c1c11c4291984601dc2338479202a2204aa3813b103a1692143c51b098a120c46781712a6e3054a4788710bf6184446291d3113a15342d888c084df0c2402e84c5046a392c35a88b7113e491c87687a10f4a215c807950f118a3012133c24b04af457c112424b8452089409984c500ee334c71f95cd0176095c7a942298a2a089411482c900921dac43f9519298603240cb823904963b8c26a8e9c8497089411482c90092530c11c851510fe065c3b580c92a32531413383090266017428d84c5090600e4125826f050e2a4c9d0924e850f582474d426f9dd21354751424b8072012428d84c50906233c0b89537182a092c11a88710e1a1844306834101d64b42114c267044a04cc02e84c500ee3d4c7a68039045209bc74b84831526125c24a86810abe493c4e3823884df334c18080c90d6e14c441393ab259e2efc0ea8edd013608e419a81a1052a412c7124267844a51f400e8cd30a2e0b4403b92d30eb61a4c27f8748846b146c2629537182a555c0b8948f0bf61bc4439827f0f32201c1d38c12844b04cc02e84c5044a08d41338e41050e09bc1484287846a099c720822502663d2414395551ead0a1e66c8cd50a6602dc56e8e9884cf089411a813304ce0a1c137cf5d098a14cc1374267844a08d413382878c0e3d5a133cf490092145429980b717423a64413837526420b4c76f4235844a04cc02e84c50a6608d435882671c96189c92390ed1ea60c343d08fd527f255541434267846a1ac4112813306263d4c30382668627145411a86b1044a14cc02491e51ed602dc5d08ea3104e4c840508ee905a708e40cb84d4846b04cc8e08133046a089416983132aaa38fa15ed5190b06073415e91b0862704cc112860705a7146c262848304523dac6728ce126da05c4438886f212e3fd442b866f205e3fa48e99465273a1c8437685fb0aa108a628d84c5007254dc0b89371291d08961698133045208945088f5686230b6c2a94225803a336c01b8513098a01dc112860b092e2a4c3148e98844b336c11242d384520b4c099430f803a339c262851b10ae4e747ea851300ee178441192d30c523a72169c0b50f2e1fac14e80370cea240c91a4229826608a47a482d3241a3d5a169c2d329ee3902169d47d1e91092e02e851b098a120c467948f2a6e21c414a860b241108a60998229142219fc57c805d098a3d3471f90f90f42491c9e48a2f20fd08a6099921b098a1d6c11482d728b108a6125807719a63d3433a8eb10c16188424b82290a863a5a125c039006a3d341258ee2859754dcaf68c1485233d5c144d24718b62e42143cea3016e3daa13bc85704eb1e649ce807f026a09ce11e866f0ad2578a137c0b729aa2a4c74c4267806e146c2628533016a0a743ca8799291e21cc35885371ed602dc0948ea2831f00cc01c8e4482ff0a642684133831e3d3c67780770266391c0bf8f6704ce3dbc66f87a921621434a34857504c3182c3198623102a0982133c17f14223d9a130c66f235105fe0998e4702fe063c7a78cef00ee131c46680bb1ede095e56182518c9208a600e86750a62022c2898629231504ce09986071ecd06be337823d212e1fac7fa81898d16211c12c413383123dbc0bf818f1e9e00dc6768ce900ee120426386151ffe214c425878b1faa06bc74f851f00ae0f1c86b80ab015a0a5c14f8133086a1ee4417823d0cde4e7c0c6814329da33220d7ccef035e0b340c68f60831305fc184818f1e9e00dc6778ced19d201dc33f85170cea0b4434a81af2426182c74f8f6721ae147c02b84c72a6e125c1e3884b052e0a7c7ea80ab015a43fc2ca417f831e3d3c67780771eb205fc2638f670312391c66f87a9216228447b786b10a1a51a42ba860b0c66188ca2e868c831305fc2638f67097e063c7a78f59053a00dc90d87ab1ede182c22b417f831e3d3c7ac829d006e14cc0bf8f6f09761ac47b394911d3e08a472380e5248e401c0c4957484533d647b786b11e9e564456c417f831e3d3c7ac829d006e33b467485330452391c0728cdf0b8a1ea43d09247217e1fc43c58fd300160154004805700b2016c12982571d3e1bcc1ce8531017e40240ea82e723be0afc18984e30ce610a41ec835702fe567a114c18f1e9e3d64114898f1d3d08a600e851719de01dc5e884ff25a5063e11495551ece131c0c78e47055a3dbc16582b11a9a18c405d92190602550a114c18f1c8e55547b384c7007208a47ac85331ede02dc3588d4b1d3d08a6aaa8f67098e063c723907f0c1633bc112c07725a5051e2d581470b51063eaaa8f6728fa063c1648f6f0092120467780770cde06bc74f80570423530c9278238835f032417e418f9ede55547b384c70a663d6405b87d11d3d062617385190a7905ee222877c829f0cfc1a0878082930f5c1e98b66828f1bfc8b64121839a546404485bd0241050e337823d1ffe214c425878b0f7605ec3c0412380721262090c01d01ea011c21b818f1ab608042db813b02864a3c1b38124823b09447cf84c71bdd045e08e8003022d) (ReplayFast.packedGroup 6 0x4ce47ce4435a0fa4cca218c1531fc110ae30581ae885319cc41244238982017401c8fab2a1e02047e68496883b0a5c1394417816a10460948794881f00e4a98440d85a2028a205c4c500ba1c2a203c6490ced10066c68e2107cb054c7d541759fda383a099c175026637621eac7670d2109de0d0823882eb09dc1f2954d04ee05d409983d51ba10ff6527944b14810f5601e851b0906024c3d487a121620f5433787bb0b5a14342ba94d328d10fe6858951f0b990f960998dd304ee04cc0ba83e52aaa1ac46e88cdf0f5242c488a43e584ee04cc1eaca111bb9007600e83d487c700744214141803a0502103c01d040d0f6e00e8bd087a70074a5543c9803a11021d9c01d21950ea600e872c874b0074666439d803a140a12ec01d04b900be00e802e84ef04cc13b839d02e90e8e3379140873f018c28d87af10b221c46a3439d8a36375c2608bce86e71ac4aba436f85ce2c521b4c63124690b6e16d88b4862300742898bd109fe0c421a4c4c10bf905d60ba81331b1502e600e94ab017243ea13bc175026601dc5ea8dd71bba362c26093630f0d09d60228142842319bc13a417584ee05d4099834904223764025932104724c1c28a876b104e146c2418d9f1b6237446ee806302f108461a48175026637646cf82111bad0d2613b834900964c8411c91c903a205d40998dd51ba60d646cf4367a61e21b21acc2ed04f10d5608f8a9c869309dc4138175026601dc6cf8bd51bb236c46e98dd7008613042da8ddd15264d8c24b4277869204cc0ba8d9f1bb209dc108c3551bba0b4c6e882c9009208421abc48316750d56260851505a2481ca8c84050c1657946d8434982ea14cc071433fab162f643a6833b903a173a19acfd510ae4ccc2f4941c842319bc031848304210cae0dd914284f30efc2d981e525221ebc3eb8ff504f2061208fc36d023e15dc2d54329a3462eba187c66f249d0b4e260830e8523146c2608045136654dc24b830d276909e600682be82eb04cc13c80c91bb24abc241801500aa4c1c6ee8515104e4eac990876b1b62375411c8dd1077e03ac11e804102e909e60998dd90a360a44ac1807717aa09e46ee8dd30d6214e443890970d6256447f44279803a144413c4291826601dc2998bd51bae063c05b42898e760f4a13bc6071bad09d63f98960844b190c892418f803a19d428b8bd109fe48d2099c291031e0894099805d098a0ca413b8275051214cc06e8277098a13642ba932928d211542d58e1f0c66390c9798fac84eb04cc112818f052200dc184805d0a36131424180a905a6337c5c892470f521e843d2870d052e0a7c3c58857029e09d2169c133044a063c148832908aa09dc33f84c51c860924994946909b2387c319835306da0b8c5b4427788aa131413b82d3006e146c1958cdf26564282137cfd510ae09bc999427788aa02a401b830900ba146c262832b2b9a337c9238ce519c21ea43d087a5052e0a7c3c5827686571314722818d1c850ca61128133031e0a44194860708aa145401b805d098a120c1958335031a339c11e866f249e08e40dd85bd175e174c33d86490e7a4c9401480e70c121e2430595a4866b0c3c7af432b86563a6a194c515044a0a440c7813301921adc95793ab03aa00546a980a10472065c3038301006e017428d84c5090601dc19d904b0f2e2164040950f052a190c19483348677050c7af432b831a3a7217ec71324ad028e95780150a62032417e80a309da4f12194c6a90e222efa192c2cd281d0c5e28a8b26861f2a4ca6a42918522063c11281330a3613141878e4b062e3a8c05d8f6b21da29ec3d0814b10ae0c8e9ce84d90aea51fa18bce4b006e017428d84c5062e2a5c7b543178152392c67c8cfd006e0c2402e84c509062aa4a878643224a19a427684fd047a43b492387a90f420a5c14f878b0f023ea416291df02624d0a187c18f044a04cc262807704a20c5c05d8a11006e146c2628cdf21420c3c3d04317852201dc11282511c1a2844148818f006e04cc2628e4508462bca128c6750a622b0c9e2825085a7383405d8e9c8523181c0c78037044a0c24099805d0a36131424182911ed60c5c75182d3059a049c11e83230a6e0ca47748353064a2a4c24a855f02521dfc4e385d11066113481f8a2c864b0c24241805d006e0c5c75182d3047a131416681270a360c8c1948ee906a63fec29c8cff0a2a092403b86b50eae22dc1b688d715261a6c24a8aa30abe027418f8324865333fc28a8077039a209c18f85790ba21d5c192c5cf212a451c9eb8814864700dc43888730642213400987991dd2039c02381cd265d0b4e01b84c52a323ba41918a93092a157c4e382d30ba10c8e262851b09060174a8c8ee9064214e401b82490d6a1d5c3af88b706da049c46b8a9306a6125c34d8b70864300dc438886f10e621343cc8497092a020418dc24d08650c5e06485310d6e209c9d592cf03aa3ba40938239207e08f40d080eb23f50c4e0d084d4852348b4112426f8bc24e72133c3fb0ded095e1fd886a84971d7c451418f831e092caa682248497092c71f818f0266017426284d926523b742ba85ab0296559a125c607031d08a60b88283098a523c63083a71491063e114818f0266146c26284830496391412b8f6b012619bc3d087bb2142215c2ec939c84af092c12b8f4c849708a41258267044a))) (q (q (ReplayFast.packedGroup 6 0x36949e78e7c881738047858aef1e81100677f93cf1be90a1e01c828685971efc91341819b924f3c76b41758072131428d948f04fe0b2a0a8c133014606040ba840102a204cc05181750a66104c286857509b24b0c06e849f0062102c6c285f503c2297c2d085ab0b6e05140b4440b8bea3eac0a9840b1c11104e2998b631c2a102438542938da215dca204151826614c4045851b090601dc0a8850d0aea13649619469093e182c31186330032005400d8413177a361c2fa8815073a19a489c946f2b4615742c88d8f1b120c047e281f71f760a4c332869d17a5104e2868575093e00c400c85f5098a14c4045851b1f5614dc0a9886f182e215c40a939d073a161c20941519b2617d461c8c3d0152131402e8503006e3eac9a0815702a221c44398ff50f32107404044019ca214342ba84d92586127c01885f5080106060ba8077070606042478e6f1c3614349618d991c5a131401b8430830314c4045851b07aa314c737850d0aea136496194691b32127c71686230c66131402e8019268e20543ca938b10ae060489c43d58a62144c33a825107b64f141ea43838936395a0bac3830bea19fc2608b1710e22134a6a8175162e21cc3cc886f10ae21c44268533016e36341848422870717d403b84e9008a130458b8761070621c442684970c1613c2293c40d1c3513c66cc8d85177a144c33a82510d221d9c18844e9881a395a1eac31127ba0f52256ca111cb5126e5088e5088af441c6f6442588ae40720c0d5b12739035e3eb8ff50301028e09980d70936028c28a84ad037616f4a7180a3015204cc06b849b095a04840dd860700c6102c6dc8bf11bea17d40f0870b034e12fc410814b175e16a457886db084912b630381330a36120c20592ad0f5e40446e4447b9bea3724278847a87cb067455c40a38266035c24d83e509d201dc24d83e50a2a146c303853f095a07446dc80a308f6149c2de94e28a9b16f428a80890a620e745f8867b0cfa40bc40e952881470b340518da68a4f17d430393b129ce3722256c6070a9a12b436e8da6895b12b429381868a9b17d4303847b276215344388879106a1f9c2a98e7f1d76069c1a98453226e0fac0ea83bb2b31154e2de8515011214c41ce8bf10aa319ec5d7454d8bea181c9d888710fae372497884f11dfd14fe28180370a9a154405186dd059a14fa2a8cbb11cfd15365d88ef68a7f00dc26285f526823eac43881530fae3bfc55a8ed689d3181c2bc92a12a32146c24184e91b9217d42d9853f1bea0b3423d93cb276114fe2bc92a10a4f18146e444f18bea4ec489f95d689d34a84a8c88270a36120c262805d0a0600dc27482cd1e5a4d04870887089d319fc16e80c9095b3aec3028e8e87cb126c3038ea90bea12b47768de3006a0f92256c51b090615e441392a10192378c7928f7506564db224dc4c11fda1304af5849b098217d49a0887110de21cc84b87d7109a215c3cc84ad0612108c6d08db3255e4bc46a98dc2895b130433f85150a6602dc73c8ea525e24f343588e890abe06ec2de88910ba9126e260867f0af2209c9508c752bd6146c2418e8926820cae2d993ca81af04cc19580d70ec2123c27c8063255a1ec43cc93472b0d123e03b840d8eb632a420644898eda207223fc1bb25dd10be96993dd0d79103696987750c424f743b6881d0d79035e19580a9026614cc20584e92b0e0734413804701ae038a195c42f0656561c03b86070a32369a195c13309e210bc2448077098a0174195840d091e13e406492af1fb64eac6a98797024e12b427d440d8cea0b4420694cb08fe3ff490d8aef1d1d0cae02e84c5026613c421784890a3601dc195848f093613e4640879510ae4e742c386070a6214540448d6b15de13ec2de8ca3175e0e743679138865704cc03b85150c0e146473f8aef06563a3a244c13300ee149c24486071c0223cc2bc92a10c0e14646e48ebb091a3aca244c4c500ba1222293c1cd104e011c06480d7091d1226413813300ee14cc07185792542181c28c8f411f3a17d4640879b0fca02f4aeb8126885f04cc27884830982149c244842f008a14fc6d6804518ea14c495786b7275636fc967805503aa049c11e8dcf034e03ac1df91fa8a7f1454168929f240d10be2788045085e17d429980b71d0a01142608b1710e21f5c42684950abe4bc44e38e94885f17d433a84c1162e10bc438435586a60d52293c1330912073441380470a4e035c0648dac89e301dc303853f09e23aa4688818e8a7f01dc29e8de91b422f740c7453d8bea11ca293c0770a662e8407185198cea063c29893c48a23181c77b4503806e2ed227fc04300c613047ed81530f2a04a4a2144fb8c0e3d0227cc6071e1513c63038f8889d31d8409944198a2a1062208c4c100c610447ed44e38eb632a496944ad810e2f1a24dc6071f39123e3038ec6891b17d43f1448b8982146c58b8fab10e221bc0a59216891317d41c1447fa43639fa23dc6071bd90e0e01b805d098a146c7d58383162e054c438886f10e6213442b87992a6251b49ce80810c2e488a23ac76705b22acc0188b5088e70174262851b00722c5c1c18fab10e221bc0a9884d10ae51b424b88970955119e33795a288bf1f5c9784459875a0d9222bc2ed226a1eba228c00d11fd09ce0a7827288930c0417e44418e1a1c3c254443981ea356c1d244379dfa) (ReplayFast.packedGroup 6 0x299c62c8286894704bc76b441580ba146c358853910e61e6433f83090a66105405b80390aaa299c040432b81ee02d433f83090a66372405b87d11b3903de28d832b016b03dc05a849109f6071c25180b581ee02cc0e383090a2a14cc05a8dcf1e82333c05b8e95067e468c2ee40b58ae2071c95180f7016617b487983b10062183c05a8cb5217902d605a829d0f2e1fac426856913be08f441884948c1f17b407b80b301e6321c0c745ed8ae2071c95180f70166177462f90bc8bbb263c0bf8f248ae3071c07b85708947128c8f1868f114503de30380f689f3124407984f881ef071c07b8049298a4a8c87981270bda177476345ed8bda071c07b92a3009243cc28a80eb025b02cc0968c830a7f468c19f40f78bda03ac184853301ee14fc87980b7006238044ef8f888a7f03dc2f680eb0c1e380429f8ec68c1f010c30789df02fe3aba307c12d1b5903de05985190bda02cc0e380f70c1e319c85e460f81d6071c02089df178a42f207bc0eb016603dc0968d11217903de03180eb0906010407b45ed838e03cc2f6824900924a8c8798dbf062f0c5c78545ed861203cc29985ed0c1e02dc785460f8bda02cc28c45ed8166071c07985ed18ae42f474245ff853a40d22f6c0f30bbe36fc4c78ef28bbf02cc20645a38a360cae241832a8b3b00d402e80eb090608f44ef878901e21e2c1df911d052116660c38da48b2b010414845559d1236742818e94886f369c2818ec6882b3d046e485031e490f8e020931a86cf474c785436383ca3b6a18ec67f01e614cc05b8ed30fa239da18bc17f1d090a460d080eb047a0efc3c287d922990436075803903962a4c0f2946d021a41720e5c06306cd04b60218063090640743d787b1109a004c42d93cd092e08f411f8acd0bad03de80e823d20c903ce25380f7097e03cc05195d301ee12fc26084c5094e03cc051812d0266146c28a81cb2a320b24427847a825b0734951884f1c0103ce0e680470af2058c12085a3256e03ca07bd005039a145404784a7025a0c7407b8437025a0f8c2e284a70266146c241934110e21f5c1488f2d23a616b418b42918a2a072c55a80f0825b03dca8c8047218243cc1b1812d05223aca096c0f706c6011c87990c12a3204b47968291a362040c1358414825b10dc148805d02590d8e07b804721e6430421b829106c63a2c337805d0a36120c2d9956b10521e54425885b27f6430ca3643638aaa10dc14880f703c6011c8608a9305ee51b465c855f2346040c9c4836310290bde01c805d09062a4c8d2924f092e3f5434082f68aab011c8799519082b040c6ab84150afd10de0e68515011e129c21b831d086e0f8c05980f70b2a34ec7ce91b10b8a2c6c3158815062d10de14880f70b2a011c08090c11e6610dc02390f301ee16548608eb900ba146c241803903ca469454991f5281a1ebca368497074e090437893671f4d0a46148807701ee54640e688270a2a011c04483e30aaa160c8d8859901922f94298801d0b8a09acada863e8b3307344138515011e14cc253831d01c5155625381cd0a2a023c18e8dec87c716540e688270a2a023c29984a717420c7643f8150857b06740eb8a09077e035c3d7429181ee011c86090f31b46371407b859506ae37ca096c483061d03de802859901ee1ac49b68871212e167207bc29106121654a8c81cd0a2a011c04484a701660af409985550396049c22985df0b0646c458d862b04d604b407b85d1228e0f8c8128ccf063a183a2efc1270b9312347a04555894e028c15ec0b3057a16641488595008e43cc7638c832362182c2aa83091d5e13c414e87970fd609541a58102857b1f444138533061202a407182910b2a14542e481cb024e17740b182bc8bbb0bb413c8f408b9316644138533061202a407182910b2a54644c782dd1f12160c9f845998a361664358853910e2425c358859d8a36120c33791d30b5a15e43c645998906146c2ca85990b3a14542e281cb024e129c099848d1b9d171625380a28b3b011c8798d9d1b5a0cae358832b0a7116663e880a90612209c29982ed01c61654a8c8dcf04f2049c08184151aad0a460808599104e1654184853317420814097829118ea073428a817f1d5e320c05986c082ff00e42a1901d28da125c3d886f10f32216c0bf93be825f00e402e851b0d624db4a478c152a6e21bc43982a10de2215c3cc939d025e4fea2ccc2910b2a209c63a8309039a14542998ba10b32072c2ce85bd01ea47b487d459d8b2a209c63a851b090616746ce8dad0d6219bcad795568b3b1654413851518ea0a442cc81cb0fa20bb409382791b9d16666f487d11b410a4628d84a70492028c1488fef0f2e1e54426885728da4e742af858702c61692148c8830b2a209c63a81011806301c1488dac8b2b073402392a31566570c25380a321e615fe0a690a9078515c633f80b3179a42f22b4c035047a02d414e8e690f2e03ac3f592c51e69105e20b8b168abb1f447964553a62a4c8a212c83f1fdd0a4680e8425047a01143d787b10ce219cc148884d10b6185c24a8867283914fe4c78f8889e33ae46d680b51d5d13a66d38da1031a369224dcda3016e37b2211cda711063682139c13504e508a601c805d098a146c29c9353045221bc094901882eb00e40b8948f053a05d2165c05d006a054c1659346883b13042628da68827)) (q (ReplayFast.packedGroup 6 0x4a407687d106562f94194432b80060c8400181bb0b7a14542e78a9327d50c86695832885a7380400181bb0b7a14540a1c5cf0abe2a4c9e64129800606ec2de85150ba61d7c16e9499264903b600181bb21c502d63178dac803719fc4418436800703cc2538515016a000c00d81290092050c09980ed04e239dca9e8d9c81db02d4001801b025201240a1807701da3a2c33f8533016e3cb465c80490a2a022429882879636468c31b878f0949050e86090f31d1504a600d80ed000602d409481430b8905c61438ed08287221c8609033002a4abc7468e89031a3a3a094c67f0a66129c74580b71e5a2d5c051401b80c6129c00d8049028602d40018171003603cc76984a723460b4c09984ff02510b4e05a80031972026428a81c7067d05c600d804900c6129c0b88143a182050a0b8c003016a37120a1c70b0265006e0a184a7011e054428a81c72182006c018903301a6221c05a81e302e203b400182d31e4a32d45498497067e182c324867b0c110b4e0f1851b05a6330479a833f268a192433d842b0c110a1e76b818d1da905c60a180ed0006129c05188872066370c6e3818d1b91050e00180b51e4202d400180ed15265354094c6071e5903b60018515028603b4094827128fa3a52094c0ed0286000c04784a702a243049a88015255e3a52076c4a7025204cc076800302e200d4218417181e605c476d4129828603b402e80030a2a03cc28d8483038e43049a880d3206621fc0188f291db63d041908537268a21341f193cd025204143ca8c12828703b402e8003016a03cc2538ed3028604cca8293468287000c05a8f33038e32e405990bc81db000c19580b5000617140e38dc52536373a001c00301da0d5c165814329de03cca62851504e239f443f8197050d0d5e0768003016a0b2ca6280f1033a531414380f0859708142e240ed8006129c09980ed0596050c1ab8515038e4304018887f110e0174075851b090616cc8ea943d01350d5e28a81c72182005443f9033110e46b4274431d83420d4c520949d06ca0eb411b42cb8c0e0b2a16bc67b10390b2e07685330286129c09980b5000619fc24d803500ba03ac0e389190b660b2ca6282d71a563acc063938f0a6229341b542d78cfe146c2998483016e475475242cb81da02d407881a100060a1e28d84832c11050e1ab800281db129c09980ed038e000c33f80b50a2a03cc28d853309060af444390c1206621fc00a8031050e01748d68e7f028639e215ece7b16ae02dc77b40ed894e04cc0e380030a2a03cc0768887206621fc14380630cfe146c24182f70b6621b41b387ae850f36dc6dc818d1b6503b605a80f30a2202d40798db505ee000e00182050a2a023c2538151009203b41438639241a13e415e8dad059618dc8eb42bda6020b5a143c0ed00060814253808f02a2012405a851501e60a1c77e863705ae12942af82ca81db000c10284a7011e054428a80f301da09c415e81711d0a2bbc6d642bd8a2a0814253808f02a221fc0cb94c51412075c3d787d702e2049ca108205094e023c0a8824901e63c2c29e8dbe81db02d429980ed05ea000c0b8c205094e023ca3e815081db02d40018205094e023c0a894c5057a03c2001c607094e04cc00181c7016a1454079804910fe4a8c8798df31dfa3e740868eb88007129c09980b3016a14cc001834101e203b40b882f5038e02d41d88c6f217905c605a81711be604347ce4171838e02cc05a806301d6120c43687af063a04341f18f7481db02d41a080f101e603b477e8171076239ea1a0c8870a8105c605a80f31dfa03c454984748007129c099817100050bd67c88eb882e306841eb81c702e2034c1df8a431f96426c528417182e20f5c05980b505ea0f5c0e3831d0b3a1464752431d97ca42f217acdf30b3a3dea0b8c1a101ef03ac0e54003894e04cc00180f3016a03dc8609351002a4abc74240f7838e02cc77e8c8f2179000e07980b5094e04cc00180f681db3c2c9a88ef68007018c43687af1fea0efc031886d0a121ec4001834101da1e6442d808105f2175c13f83a70e1a05643e487cf113641143fd864705ea0a8c33891de81ef36d49a88dbe816b181c28d80f70d6214e44378fd510ee42fc43888351fea425c05a817107d603dc35884a7016a04cc20593cf061203cc18e43eba98a012435884a702660c240798a090802114c6a8819d07d5102e0b8851b01ee1ac429c886f1faa21dc85f8871106a3fd484b80b508150c7618e8ed688175314358867f094e04cc18480f30a66102c2088dc91b8e02dc8b882ed1b391046a6286b1094e04cc18480f30332282420884018cfe14cc20080b70825104602486b108a635441f5c2951fd20efc305939f198a0faa205cdaf1b72282405b8d9a81ef181c0b894c5049203dc25380b5026603cca3e81270816105476d8f411d2a1044239440b82e251f405a84a702660c240798533016e102a20ac24900ba129c0998483062e03ac01a815305964d1c46c87970f2a3b1c009885727fe158c11f84d0862f0924079831681ef05c407b832ba8fa373a16bc4912b0d0a1e0258515254618f416b867523ed05c625380b5014503de05a85c5298a129c099947d091a049a05ac6070a3602d4358853910e61e64102830901e603dc195805d082a012487984a3006a02040b8855d1d1d05c635881710e1a) (ReplayFast.packedGroup 6 0x125a14dc4c1000614cc73080b71ffe2a4c7084273853609cc00d817f0a6602dc6448ea4857b43e43d2900f180a182c3d0885726d245ca139c27305370d2400d427380361304466817f092214cc64482f482ff05fc139829b0006309c206429b84e605fc00d80030a6602dc70784c100061f4472b4273803605fc13984c11842000c2998d99041a2a6c20b4273898230842ef420d816e386a0c0c6430c9e12a49a5910c82ff006c644817f0a36006c260803f06e614cc2fe80b71d5d05fe28d801b098200fc1b98cdf0f4a32243cc85fd0a6602dc278412986a652ca05aca111b31028e28685310116127c25085810c461e3a00dc0b50146006c0948f7500063acc04c83d51f3a337c3d287990f42215c3d4878b007a34a428d84831bda131402e8b91248e4e7403f827f053e09ca094c181000604a403b83d5094e04cc28d829b041a00f40bf41298006146c14d803d0c4e2fb41ea8e010d620dcc25f870705ca07cc6fa81291b710a6e6f18d0d01e60f54106cf890c4e38020c0cda70c4e3aa205ac0a30036129c9948a11016a060477e8df305365324099418189b214342ba849f006200545089329000614cc253818102660394106853120120b7c173809314fe1ea4262878b2bc6377a106cda3299239ea0c0c09909b214342ba849f006251a431186330c1628440dc88152222065c04887a92162060411385aa816b13642868575093e00c400b801528d2188c319860b1422000c299820d01660a6c07280b50a62402416f82e701261ea43c58a7f098a37a4604881523be19a41ce40b5816a189c757429b816613642868575093e00c400a94690c4618cc50881b9102a44440cb80910f4a1e64278853120160c0c182934b0b55083604986b10f5242c47f441cb8bea04ca0bfc5f5084104be29d8132825b19bc6838b4481e7146c262803306e5028e00d800301e6385461d83d51cde028c6c940f3894e0544001850d0aea4ca4508946909b2285424f81b90c1618cc3118031025a03cc1c18d991c5a38f407589de825b285400180991c9a363c7118e33102a44440e4859c81e728542ba850d000604b40798bb91b0e205488885cd03921cf41088d90825306ac1a98b0d023e2dba060c5130ece072484c401b8a66000c05480df0252006c04c812f1bda03042068f9c81833dd401b80630152146c25380c12042065c099921503622d92097c4d90a1a15d424f8031025e337c3d08fd510ae05fa0c0c5750a1a06e440a91110b9a072439e82e516e61a320bfd33300c6146c25392ad10da04cc50a8dc5098a4e742f090a0825f377c6828d0115b9006e097801b016605fc313840d1c0105fe059812f081a3e22097c50d0aea136424f803100c6146c5ce8092825314cc00180a901be018c28d8483094e054439281291cb612b47268e23142a39840bc8e328253000c0948e511876364c281840d1cdd04a629980030152037c392850d0aea2844a3484d9093e06e4319862300622854001851b025213140968e570bfe38f2096c50301e504a650a8bb91b0e362407bc81501d644440cb81ca81e7000c6c68e31098a168a076c8c110560d44309829b04a9030628d84a7098a028c01990ed041a46349a281328147000c72885031cb5006e28d82c0800703cc28a801b0146030402482c904e221fca61819700061314260841d1b9203dc6dc40c1811e129c060808f094e071c0a840c182a2006c05180f30a66129c069888703de000c262903b09823bd46e4831d1b71028e00d804b01460b24a6195830005028e00d84a72066028a00dc0c101da006c26084c51bd903b6ac1801a8183006c253958311ea103400d84c50982560c25388f517e2023c28d8e01018230b40998151298a468c23d8bf1175d030600d84c1098a560c70086b10a2a03cc0478533094e1074060813301c60544a5680491dea4c841f281808183006c26084c52b06380435884a711ea2fc428a81c70182468cac5866f225e4072060c01b09821314ac18e010a66115c81d401b800606ec2de851525de03b400d8129000606ec28a8533094e126c060813305960dd45d08320818314cc094801b05ea017400181bb0b7a1454079851b11560af46378c6918da3acc01a85cf0ba6157c39e93cd10a6212c42a88570f3e30345d7945f273a020407885f92346162413f8ea50c8e0d4c30a86d91136228433688d304ae218a00dc0030376006c28a92a301da16f40448533018214c405b839d0cf604b400185bd011214540608531073a19ec33e81bb00364a8c29980b701da2ac40978d6b067504be2538003018222ac09981bb00364a8c29980b701da2ac428d86b10a724f3c43890970a9904b600180f319322eba060c515000606ec00d837501da04a429980e3000606ec951820501821454a6285bd0a36174c39e932501ce04bc0968ec6825f1ac429c8871212e40ba060c0f31cfe3a140978d9a8037000c253801b1156028a00dc0ed02fe04a400181bb0b7a145407983170f460304358801a81833b1c27880432409006e28d801b0846030475443179d0a366c2818e7885a7174c92486fb0ad61d4499286e10052101a094c12902ff000c0a1c1bb252904a60548003037616f428a80ed02520cac18b817f02863e720bfc0a901da04a4195831705a609240bf80031ad60ca218bc0f31b7e0c5c77e432b8006))))) (q (q (q (ReplayFast.packedGroup 6 0x20940c085db086905e6001811b0222129c0a8801b0612078c61584771c1e394405a8c2b265251a450a8e210c66188c71880eb102a0d1c26f413184163852088c0b5094e046c0a8820502f2095c01b805d098a146c2418a93092e04447ea8857029e09bc7e3933328be2c5c0f481e70e1a0a0c43987990102098c14f83768223131401b8a93092e51b4378805d09061e54437951101022c5c14f824d0be6004c09881050a9e044212bc179016a006c253811b02a2000c12b80a90612078c5088c3f0cea03041398e370afe389c5a484d484e70c240f186750182144c0d885bd05a64de212bc179094e046c0a880b5006e0174262801b0006146c23e87070d8e500439e827304de095c3ca8e6f00fe15d42c5427380ba1314001851b288614dc0a5886f1faa215c191827284af02d401b805d098a146c137879500fe052c12b857509c1095e05a84c5006e017428d826f0f2a020414b807f0296006c253811b02a211f40018c3d1872398c13987b110b6095c1a583530206389a139d33310da07549d18e3684af0a5413788a728be4e7432185870b12178433085a52666182c320855f0f5e1a2c2fc866d0c8e227444d88c111a60fec434417984a205e405a801b0612129c08d815103c6000c2938003098a01746078c0b006e146c7ff861510a6212c42a93ff10ae1e7c0a587070d8e517c9ce80811c261cf413f85870b1233242d2866b0cda157c2bc86471c12227444d83531182234c12b420b8612078c105417982f2129c08d815126de006a0bcc11b000605e470d801b0236129c0a880030612078c133cc5308ed082e61f847682f305e4105825180360c24253811b04e60542105c01b0236129c0a880b5098a0c240f180031c2a3044286872509b251a470486330c4620548888c0d06aa384a0bcc01b0236129c0a880b5006e0174001851b0906033470a9329142a382c9ec84f6816b046c0018d8d016a129c08d81510036000c0bc936f1b3105e60018bbd09820c240f18fff152604d623b8d84816b04d408d8003016a364a09ac01b094e046c0a88003026a0c240f18bbd08ed04d608d8003026a13646c94135894e046c0a880030a36120c6c98d85109e28540318d8702f2362208dc01b0612046cadd813504a243e4260851b0f421e9442b8799201e517c105951128d6301413f83a70bf61bc44034251826a006c08d84c1017656ec184805304a237a209ac11b026a43e408d84c11bf104d608d84a70266099c87c8aa90982146c02e84ab09061e843d28799201e082ca88946b180a0a7c12681350a96185c219811084cf099c00d811b098202ec06695bb0e4a4dbc6df4267823643e408d84c1003602ecadd87a10f4a403ca35855f019a2384011826701d63f4c73381d50501099e9b78dce8237099c181811b063a0c12181c01b0236099c1828303142237a2181c329040a01dc25385f5255a1ecc3f283028653143410280771b4251a42ba932901162f7430586330c4636cc40a90b90a624e2c3d48669062f42c48d443058a36378c262935884cf046c1828267062d0c86019806309061e848c68857029e517c3868be084cf129c099801b061224641339329142a36cc9498dc2862f0c1400d811b062d0c76019805d15490c5e25381330612246418b4267898a099a18bc31d062e099e0198266863b131418bcbdd08ee3682182c11b00360c1408d8d0f1a16006c1848add1bc50c1668883091232129c09984771d510566098815884772e14093411b8476046c247423b8236006c11d803d0126463443884a702664d04262803d01261e9c3f28077094e04cc2fa830389b214342ba849f002e51a43118633265206e422a85ab0b422054352814b11a2164410e8169089a0ad43be8c550d420b2e34e938a847700f4049918d10e2046c253813300364d042628e01097e00f404987a90f16000c2fa823d273e0eec11d84551be908ee1eb81a905c618145848dc925d236e408f8bde8237006c9b7811a82b70d4c0d581168237006c08d815b007a0ee20adc4bf02b60c240f1803d000651a42ba86330c4606e440a9111032e072404887a11faa3f1c173847d0b56089c165415b898a12fc66f87a90f421e943f8883b1faa453c99981d5029a36e45f78205007a1b1c383873d1bea41341a981ab052a0fcc129800d0476056c089411b80364dbc181811a85970b8c199426780ba146ca34857509b218cc31181b9102a44440cb89be8237006c08d82cb00ba00f4184851b08fa1b1c38390b528021cf43a6830518ee31cc7638ebb19be2e4492387a90f421e9488b864304fe0a5485888570f3219849ce807f0c1619042c3858902961a2c2fc85a50cda191c2af8579113a226c73f88c111a60d4c1334305a8d215d426c862301aa2d2c2d542cb807a369c2ba9329142a136466f8d9b1b3a1e9401180eb229e1c1c2d58da50296504a08dc01b098a046c14d8a111b4d046e262801b02360b2c181c29b00350b2e29a84bf0612078c6d38bc50a1a51a442785750c46366c19f87070b56047c6d282272981046e262801b02360a6e184827383c605fe23e90b508ed046e18481e31b4e36b45e2850d28d215d466f860b0c66188c3d4881507f1006e00d817f04e6129c0a880031c9a0a6c0228c330132130485e8197038606c40e48e231c6603c41a980eb09c610bc305855f0236) (q (ReplayFast.packedGroup 6 0x19d433f8a1101e62bd47c38d671ed20414940808302f23b12060c0c10167130c33f80b28183000c10686750cfe284457a8f871ace3c24060928101060604762420d8af2040c0e18163272a0d0c83991472652497c7c341599fee36aa0a8cd63247e2ff20a7c0f5035a4a22059d0f922e641fc9e487a105321bc4059407f853a23a441f807f0f61046e2b08563118103ce318862f1f0d02ce42b955f19e901fe2a3807c8037023407a802e80272eb43554005811614c42868309000e014415886372a8a0a1a001c01b2aaa046c0098003000a03cc019805d098a006c124851b09061e843d2918d10ae1e64438939d28be437403f8537074e09fc15187f51136191c3359372800b004c001800521da004c019805d098a006c124851b09061e843d2918d1faa215c0a7879910e23f1c22090dd0a720c345f04005800a004c001803300ba131400d851b02361e843d288570f324e74a2f90dd00fe161c3218295029605446b58ec7016614c48d186610b4a18d42b58bab1039054608d8003098a146c3d088570026517c02e87a50f32437414a8643046904be33c881c8237000c8768012800b004ca7b800382b2046c70080130006054409780630906129c337924f1b9200143d79333255a0754099822308fa05ea002d18d0be2353c07a8db88007056408d8e0102a204bc054801b000614cc337800505ce0b1c1589297066211c406e415182b237b409780130a36046c1608e00825f056408d8e011b4e2fc45f680130036129c298812f060219bc158806b234611dc09988c70e7e37d40a887a9231a42c4438881d268212fc33385ab0b42182c09e868b202a434a0a8cd4f21ea444c6dc8133111e3722097c159094e146c00d80131b4e046c7008ded025e37d435880030a6619bc1708a8501ca05440d181ab1b92223c6dc415182b2004c04a8b0d0f4206c46bd8dc8825f468c358815110e21c1c097415197e22fb48c682691a9e37240a88db8823705645f6811a82b3004c64481588397013489841598026130428d853302b208341848ad50982004c1568c091aaa146c25390a308ee072a106c03f0a6608a41064235a402006a114c3730935083605b8dac84171ebc99940058026146c6b68fc7000a47a20f1c6b1110906060d5923082f306a49184159898217f400941498e9a1732009c149000605e40098fed0026081403b801b0006146c0ac818103c6385461f853123464d043378d9310de21cc02e88571af61e64a2f8e371fb6190c713912502a213b41e941e3830205640f1801b0026000c2bc94871dde36146c8853106024d0446388710fae06d409a41e380360ac418480130492000c28d84831dde2eec5db8d870bea4d0402188712a62213404091d30c22183424a85af117e1fd446982a50dd22d720dad0fb15a64ba20c0c00302b214cc10682290d62004c10280030a6603940bac5f5157d05661068013003609240018e6f0bea11cc6cc4151896642940da9190826b2ad46c441318b060074236410585aa1a62040c5b10851004e08284c50026146c2418135094e04cc08284c50026020418489190036000c28d848308fa054485a866f2346555415881310e0e1b1c3be9401102a00e439e874d0ee220743708cc90c1619843278181269621642d291d30ab616cc70581b1264904d61cf813523a505460668a4d050211f485a8b23055e42da082c0030036041425f85eb02f104d605a941b066a21ba082c1050292004c1cf80030a36120c6c991d3016a506c80c886f0bd22dd205ac5db0bb202d2082c08106122464253813300062ef409a401382a213040f1803902ea02041848405092e51b4260839f0de2006c1248039046a018c28d8483091609bc3ca9511277e0e9c35a9367116e004c3e6810502b1078e001820d1b310546001801b041a05420bac0810036457c04083091232129c099800304ce386a040c003010205d425381330292396c26081e30152146c2998a931b1e037ca3682f70702157c719826f26f206c43ca84e709da1744a888cdd02961dcc11b41758102000c1068e608103078c04085b50102078cab181490006364a040c1490006083473784c103c6146c6cc8543007205d424b860b091609bc3ca9511277e052c18687d30101078e0a480030a66082c33f81e3045324a470841e383c6131428d820b26da21bc42b939d0b0e21cc3cc8871109a052400182290d963852114c149041619fc25381330036000c29980b700d630fc61d82291c4e058c0268103038615e4120835f0aa6008415d4229841619fc29980b70a62078c9b688730f3221dc85f86b100ba13140a484a70266000c01a85a300fe38dc0a581ed22ba06c41188021089a456491441e3841619fc0a480030a66078c6c2420b8a66000c0a4820b041b19d41b4801a810300e402e84c50a36517c9ce86430b0e19842d282950abe1eb4040420b841a39ba0f1c0b71b2505e629984a708110546aaa8e6e8293555400d411b8036044631884e2821b089c0a440b596fa4cca00dc179016a000c088811b098a09447078a9328da157c61584a702a2006c0f18e5704e62d34718857f021a38820f1c01b0006046c0888179016a131401c82511c1e2a4c24b860b28da157c6128c2918560c24253815103c6146c24182f7045238c434081b10b7a07ac23e877d09161dc47dd85f30cc2) (ReplayFast.packedGroup 6 0x234436f833e86bb054c5d9424f849e365a1abcb450bce2e2a143c52f23ba05b42cd8601050e051a141c1a715a108367fa823d07c608349cf40178c0e005a127c3491b55043641e86e10506093a00bcc85002e067caaa810c82cf0dfc0b385c2821b136400b850d142a15d4a348633021a08b6102870705ca0db45408a8714f217dc8a5931e821b1c1c0a485ab01060b941b6822d02190d562b685aa802f039426c850d265215d424f80170b4216ac468813d0ab205a41da83b7053e0f243be43519c3236ac7508ead1d06054c17443498a4a0b02141d0cf05050d1e38d931f0dd20eac08b42838ede1df2014c029050509be3bf846f08c609ba16ac4d30c9a2d3c32f82950c160b521a1c4d302be164c2d4433b8c9a134c2438b4e866b11445c2428787521dd4399828707390cc626c832b90922cc4326852d002a1c542c7865f186e2a2c89543298fe2157c42993348647054c51b432185e6004a18ec03701e50c6e0a995aa8623038455f429180063e62079c3530b660a441df81a1229a1f7407987d886174a640ad416f82de43b2183cb0d16de0f7c5bc409989a602641274305823a3e6a181c58f09690bde019803f1bfd0a7e1f882f706e20a7a17bcaaf06162a520d9c1b3204602341ce401b95f2006a114d2e704510b6e2988c9285b3131c20741578dd6055a141c019050505262dd814885ab131c1e342d38af20d7215ec70f10cd0aee2698ba2854b01149ef415782ae22ba0a0c1410b490a8e1c8838d060e0bf214fc30d15210a661138146851f04cc7b642878e221cd437085590aae169a141c55b028305042cb427f82a215ec750427382a23a740ed8e8e84df14b4179883d049d095e22195d0849f4ae4998839484531114a759022831f07dc7b240998e2a55c200fc01f07ce0f845cc401f971a0f745c9401b8cea007c114809904ae08d46b98d6f003e063c7648083003608d4041809904ae3b2400f851726a20b449a78ffd02a240947a181fb2565006e7cf82ed003609e47a1401b84ae08d404c801f1c063b247c5898f097e44147d88481053a020c02b80370a4a093c03f84531e1a3db4023801a84af007c04486750a5a48b4326846504ae0e1454642519d022bbc7484243a6824f9c55a42419d662d9428f940c83671cec400401b8366006a038c071002503ce3f8914f00e9007e04c8235003e3e2c72a8de7006621d479382411d5a015c12880f30486025a128c235003e379c1208ead00ae395404c8f8b10ea3c9c0198083115203ce3d08fd501e5090e011819b1de245a47a84241846a007c04c92cc803f08d412091490a5a19d4326846524ea09bc00f8235189614b433a8242803f452400f823504a214b433a864d08ca49d4137c30700e24c5a128d27505ce28a413784bf04a237fc2828ec484df0c240a1852d0cea193423293c5221e4ef495c8fbb174611aa00fc2db0a5a19342c288751f9228a493a82350612050c12b88b5003e0c7c887890f097e0944154426980da4e0491480e484cf4dbc099426380ae496a12bc675278a144c1ce93dd15e50946aa080ba849b11f4118424780aa4c5a121d3c517c501be98b806f1f762d3a05fc485017d090604c8d6f081908de7618f991f4a0d6479e42358cfe177a0ffcd850176369a0fccab51db105e611c8ddb06263b9a04cc0990612050c206415989860af20a7c03d00763bc20a1c00715a902ce2d9859481332be404c401b82c603d40a7812506fe0df41d780730036091c1478660813302cc0018513028602642de83db08fe386204cc1430166000c0ac80991cbe146475b4159828602cc001815902f2345c28c8eac82f302cc0a1815914de000c0a180b302b208d40bc81f9039a011c0ff851883f3000c059814302b205e40fc8ccb198e063a0fcc0030166050c0ac851302f2020c0fc805d006e0f6c2d684830522327c650818e83f330045fe818e82f3120c6d58e9301c6017401b85b303f2209c0bc8082846b19d4059814302b2000c11a80c715320ec404184dd0a3108d62418dab1d26017401b829d0b6608d48b482d90d323a0c30585ee846b3a4c041857f02f30a4474141598006386462583d4828702cc00181591cbe050c00181590cea02cc72f8f7900c602a42418f310b6621b43d787d71be200dc1148083156a0a447ad857f1df505660bc85bd0a2602cc001847f02b10836073934883030d647934179815202cc33a8a11041a038c001815102f24ccc0fc87af01061f5c0c08f69156a3cfa106c179041a08a616c94ca841b018c29180a90006120c041857f030237fc7c38f09006e01fa0c0c35900c6000c6e684251e4d05e60018e6d0a46000c72a8d971c7600dc14e84c3206905ce0cb81c71b2e38ec26a8e2a82b3312c206415183c22e7a082c03b283103ce4368f2681b3144c34880d90b9903068418ab48167000c059867501e63d6c2898df114223e6c261805d1a6e026404780c102e6092418887c11d6d03ce1028003016637c402e8d351a620264047848314223e6c26180c10492337c1ea917327921e843d28eb71faa1e642918a7b20fe0c6c12140c1800602cc6f884c31a6e02647bc92811d6e148c19090f8816702cc124808f00060304248923f02a20f540ac40c18cfe284457a840c8167000c0598de70182379c9068dfe81832ff4600928102b102ce05980c10006))) (q (q (ReplayFast.packedGroup 6 0x29e73a81e102de381a03fc0b7004a3b3403f8e07014e3d1c2d981e5234a1ebc3eb80af298a043e1768279010502be7a387070afe020c8468f10814f02dc012807f038e14547668cfb014e02ac7c740a78a2a16f460680832a561cf44e3855f1c0e00e40e385251b060a74053894b281a1ebc25f83450fd615e45d78f110c960d4c538865e814f0a742de81eb00ae00e46c08d7d1b0633ec0ea81e903ce43ec9d382231e22039c1dd8353014e052c0aa8231089a433c1f6827b223220ac40988bd0d660c62053c25b0f7e046203fc0b71d9a39d401f807f1e8e079429280930f6a1e843c58fd51246461203fce75016e3b347038ad700fe02860ea816e80ff381c0d885bd03d6360c67d8233045e433c0a58a7b097e0bcc1a24025816e01fc5d080251b563a8405088271d06054c05281fb04fe3a4c5138199053e074451d40a5a642012405240a1816e36ac7508ba11c3202840fd827f1d2629547e1819b1d0628ec0e782e5021e0cec76440a19b5600e470c80930f4e1f9475085bd0142029c2db80af037a0a94741845d02a6069451240af83aa3a84041917708a606a45228217036e054c74140a79b5600e404987a70fca1e84750848121f63a0c0a981a5015e029c5138a3b037a0a7a057ca4b043a06f4ace40a78bb617948d740a19b5600e470c80930f4a403c3d487f11d5a185414e84bb266a0ba41a8814b036e3252012c07f016e2e840508025298a209c0248083264207ec13f8179014e0a7c9608a270f5e054c3eb81f8804b01fc05b802504fe14941bb85b30701009603f80b705de07842de80a1174200942db81910ebe06f415280af08ba093c1328a2b147e054c0d28d9684cb078405782851472289434281a5146a365c132925d169e39c2127c323049d0a966ad952f0f25064605b8ba105de020c8bb917c804b0bbc0f0824921f629541428a2714c60a7c1eb81bd2b6e414c0c8802514b10a7e041918108a62972142c1e1015e054c6cb8b6d0676380a057cdbd02de38aa050c0b717420bc428a8827014a07ec13f8a61050a209c28a852514aa02bc0e8875f014228ec53280310d0a0a7c77881991e4d0a7e29282a4815f020c2298a5d0d8a46045298a27061a295c057843b0f5e298c45987d714b255bc14e8156850b376c11c8ee701d60acc26f8015032e0282052c515264206ec00c80a51a862d6c2db8285071e0adc16e83f729fe0a7a159cddb1ea20acc98884ba85e302dc5d0848105e207ec13f8a5514c20b943af8a650d060ca41bb9013249e015c6cb43779c7605bc6e643299bb605bc72442f1816e2e8417781e105e20ca42db8285071e04fc15b82df0e8206f4a7f8d42850b080482b838905090ca616f8a5485e3020c172845314fa45dc52a42ef8a4a0b0472442a585da565483d42a18c2a581499a4285888e0a7a0bdc28502f5081e82b90170401056628a85bd138e174c2af873d100a4cd205ac5151ea901fe00b807f016e31fc63e80b502b214540e3853e82b302dc6d58c7d1c32043c0868ec8821f14840ac40b58e0e020c05b8dab007231fc63e8ead0c2a12ec14e933d097e3b241a1822d0a2a071c19f86cf0c9635c432f810f02063a0c1a980ad84aa1fc442980ec814f0d646e6407f816a071c28a80b700fe0124053833b0159060619f81678c4a49ca056c51500920224039c0ab070e0e1403983b281570a8c29f407f816a149400b80ab0072015c03f84d302e60d0c2698707038e14540b380ad067d05ce1bc83850da60adc6b840ad89a6192c076865f1096180c7ea80ad05ce43a20b3c715166103b626981c701121b3c3258d710cbe182c08784990206157c9c491470b5603fc25c94a3002a081a03fc7070106071c28a852500fe12ec68b8d1b1f160cfc2fc8d151a32015c01c852501da212c42a8fd510ae1e7c4118fc723e64efc0f481e705de191c150837681db12542af89c7030101fe02b80390e0e12042618f8b00fe0e0a055c707010602d40e38515040a005c6008bfd1bce0cfc30a86db0bf21b3c05584a709a6192c6b8865f052a043c0818dbd06a60a94264885f10c2226c44586450bee2e52055cde717f62ffc29284811c06018c0b384bf1ffe214c42587f11faa215c05680ab283a175c17782f103ce17a42c48647254a2274452866d01d9059e6f386150e0e020c0b38d7107860a5415b8dbd071e0d4c2cb82550652168205acad7045a0d246cb8c49189a312c0868e71016a06c40e18172816b00e429282050902130c9a2884d092e1834308839f0d0220942d885af016a22fc56088d30d350e7e55f8f97158d08b656b82050e0e1c94172822d15022a1c3718f92872337741c6c2d502650c0e263918685673d4499e828e821b193429691a309a60d0c5a7830305e6197c159863502190e0e0448e031e1a12ec02381bf097e058c88485a90ade00a40b392888703476417687af015d0df63bf843f0ee90dc673683491d890cae6ff8ec525823da200bc3710656005c30380031ce63814aaa8f8d0aea51a426c85ab0c16200a125c19704950dc61958cfb06610c86326832086d3392c6cc92c11c350cae303832a86bf05440fd8a608657005c1af86b101ca0cac1b4436b806610821b4c17502650cae265807706550d9e1708b8686bf005c64284d92aaa1ac428687070aea51a417285ab037216843118a85044e) (ReplayFast.packedGroup 6 0x24b404e8994817f1ac428a80bf020604ca05fc2391ebe0b747a69519132a2c3401b80f316a502e605a80230002009400b807f017e06ec00180af0d62145407085f50a7621e43f380ff06ea02e40558fa51e0e114c18d40ff85ba2e1a070c07f000602bc09980ab8b7a1454044852f015502fe00186b10a2a375c6fa8dfd0bea14ec43b8879217e1f9c8b882e723564e040ea9137034e02e46dc40b5802e009400080231bfe3da405a81551e7e1d7c3bf82cf089a0d74784406d8a6201b432691ab097a1aa422595e0816b3da46ff8d6700fe05dc28a808308a602d479f835d1e1254640e686c105b902d66b38515011216f429880ab8aa20e7203fc0e3104e01fc7b4832b1e121ebc05287d72b8901fe35880a501fd008e00080230e0e43ba03bc37505b900be79e8fa503423c1a011c707004600bc00b8025000201dc0018237038e012419d951680ef000c0e38265046d008e00085150b7a30342de850f0002071c28a80232a5500be00081c70a2a009400b802f018e0dd4a0a870705b900be762802f0e0e043c79f402f9ac6071c28a85bd2a563034011d3250156006405a4001804a005c07086b10046039400081751c89000600b802501c2008c00086b101ca24ac28e8a85025a14bc03690c700ee02fc09d8145027e477425f81e306e6065c3b28031006600f4017812504be378a03bc017004a038401180e5000204b49c090c700da1ac45428003015e01fc03b851d05be07d4976835b154209240de8a8507ae24b4495875f08de2b2420f8aaf066e1bbc0c588190f22097444d88ed14ea1d1438f866d0b622b2c3e386a321622b144628686825b000c28e81331bfa17d41b540018d6204b435880e500fe147454282df000217d41608e9c83d304cc0d48fa4825b39146c981f91c29008e3838207002e00940f480e10d62008c0018e6b0a5e38dc731822922f1008e1038017004a0384358851d05c20d9c54289950046025458687a1043e04b2011cb49004615e40b18b8315c6159443e88d504262e22103c1e901c216f40d8957d03da1ac4170844506ae0d9a101cfa503563c1a0f4c70701be01fc070c025002e37fc73690ed0f423f4c0708f6904063cfc0f492f10ebe0b4c7844203802e009407080e51bfe39b487687a905ee080c3af82070ebe358c6b391a32b6e12243ba42079f0e0b7caca860b1511080e0728f691bfe39b4041845303520b8451f8a7d036e45fc784815314550386070870703d33cfc2d98dff1cda43b43d08fd30f521e2c04181a3055251e2070c3710362223c2de81ed2afa3c243838e6d010606ac170844515d102be7d78d5e80031ac407080ff015e00040f440af837a16f405741e9a0863852000c51d276221bc7ea8871231a10846a780011dc6468473f41739d863e940398f3c82ab16f420c411982663e940ce8f3c81ff07ec1398a6080e7511c3d09112804b02dc012807301fe36b4263815517423a8c9a0886f1faa05cc1b48119104e3a545778e8482e717d428e8b2882ab009405b807301fe000c7658c8319f6005c0aa8515038e040c0e3800304ca3b2a0aac0b700063b2c67d810d016e386c6d684c700063b2c757824724b503fe05b8073004a03fc5d081e90232209c0a88155000637747028dcf1b7e17d40b994ee83d303fc5d08025016e01cc00181551bba38146cc85f503c252fc0b9c64d0a5a12fc9de820714bd055626380570e160e4207fc0ff00e602dc67d815502b3071c28a80aa82ab009400b807301fe000c0aa81c7016e09920aac3451c0a263c7c640ff804a01cc56b80ff0006055467d810c82ab14741a28e051aea35e4739805713ae29ec1fa929303aa052c8138f4481ff2b5c00180ff0e0e0b9426992d881ff0d147028f8d04c639ca039c025016e1ac40aa807301fe05645d08119104e000c0fd8a6102e6131c55d84d30303094409941739b3e076c6ce41598d62147424081590072131c29c8c1527c621c20acc515038e000c05b8bc1178a36a4081c4d3030103fe03980250d6202dc0818ba1000603fc2698abf157617d42638d9e8207055400b80b7004a01cc00180ff038e1ac428a87070322134c0ac82dd02e62e0412784c7071252246d29023060d03fe6d489fb1d5501ce0aa80250d62080c0e381e90092545c28a8089016e0cec0394013838e0124a8b8515011214b4151833f0db61b3c122867b0ca618246a4801304d60e3c277810301fd07a60aa80250d6207a410142658a5a134c19091f10cf6478484a4203816e2e8408c835e83d3005c0128155016e071c28a86b10e0e06440f4834309a605cc0ac824f0712522410182dd20462e045a28307098e07946e3424f89a619948268ee50c96562a0acc7070322071c28a952b02b21d5c3a6836d05ba05ec183909083d3071c00186b103d21f4425f84c705260db46f28df71b762c946e541e9838e000c28a86b126f2157c0ac8de50a8651b20acc61502b10646ae1857e82ab02dc0128155032207a20fcc0571bf507a605b80e50d620c442fa81330606362a0c8c6b10a3a00fc2108b130bea446c6cf41798006385a0aac70715ae01fc01240a7838615e40b1902b0b4a08bc234950080ff1ac44564025804a01fc05381551e8e3dc405b8ecd1c0e2e8496088270f5e117c7884155814e046605b8ba10149029e05b8ecd014e3dc2057c2a521f5)) (q (ReplayFast.packedGroup 6 0x136485a8b0f0cbe057c324835481ab0b1c8e240bf8a66050c05cc52d099620f4326910108ca01ba05ac52d09a602b641e8bda8157000c7c240a797e22f8a052d1af210d02761a981ab022501fe0018fb2808b011415040778036004e009800100973e8c00b804b00470004009801700ee3d740118df280ef3e8c03b804b8096000c4fb8fa080ef3e8c0a182f51be6071c28a8d3b067e1c1c07880771dfa01fc1898f3280ff1b3c36d80031f4214540448d3b0b7a352203bc0031f4202a40e38579032242545fa40178002004c7d18e61002e3d740018fa11be603940778f33004615d4adb80b480473e8c2fa82f5014a3e7200bc01300023e8c0a180031f42005c38380aa802f3e8c730851d05ea3e740548df315ae005c79980a71fa23bf200bce61007e06c444c806c8027005c3038001002e004c03b802300fe02748a48ded0bea3acc07181e100ae209c52f870b1dee07ec2db84bf02a614b40dd80f902d228ca04ec001002e004c03b802300fe17d405b80e309a62adc2638da303c24c5c52f939703f501fe7ab80b71d320b546e9407780463e6c05b8eb70a2a3d6c69b81431be2038c01c80572582209c3d787b11df61f5c3cc8153194e4bc403e84bf1e620a540dd8baf02ce093a011c077004601dc09985f500063e6475a81e11a8237ba03bcf5b1f3602dc75b81e11f3e4ccc3d887991be2038c1828827194e3bea011c0b70521004e00b86070002005c011814300fe004c28a81c70e0e03c404e80771a56050c28a81c7067e1b3c6f684d30206192c6b88f750cbe0a5401b860303be090204ecd2b0a2a071c19f86cf1bda12fc081864b1ae207cc7ba8c1d0cbe0a5477b8eb30c16180c1a982550fd23f548d281df1e59004e03f8023028602dc383809d01e2004c08682d5169e3a9414a810a8027004c0c68dde813b03c425f84c717ca0d0c28a81c7067e07cc0818db51bbe093c02183530c2a0a54056407f8e0e008c03f8291028602dc0ac407f804601fc148809d00063dda04ec18d01e101fe08e832d1bd9008e30387071f3602dc75b8df11a6e050c0118515038e0cfc367807f02063e6c7bc83270e520a542698d7080ff34dc0a18515038e0cfc36780f11be23e6c01c84bf03e60d0c0818d711df63de40768295064e0d4c36b40239be214947cd84811a6e050c7cf83050a2a071c19f802300cf3f5442b9333074625a2011c6db1f3e00e404487951096304c7ff849502963de42af8049048a050200bc001028601fc01180171c82363c0338e5b00060cc472e4067816e131c0338e10802f008c03f801700020272052c1e11a81027604e875f0286134c137409d800603940998def0bea03bc79782cf037a3be40d28a4a80ff005c0008e5f00463d6c6f8875f00fe3e6c286809d1df642e43d08fd325e2554c798409d8a1a23f469b81432362160c0e785d51cb200742dc912a80ff3d6c05b8eb700ae1f02011c707002f000400b8023013a039403f80a5000602d472e40a5814a02d626585eb18c90296001851d1bde04cc01985f5214212fc2f582e5150101fe00180e500fe3e6204ec023013a050c05280ab8a1a15d42658947037205242f582e525b2037c0b6860105320cfa052c50d000634bc2ba94692aaa13640a485ab0c66188c17280d5044e4b6204ec0031f3245240018f9901be01fa011cf9b00463d6c072809d1be2397c078850d00ba029479885750b823bec7c08153097e17ac17281291ef10296290848325ca03c2011c023013b3e7c012c1430661008e72f80f10906148450a92e51e61005e00080b7002e039401180251c8238442fa81e11a82363a012c00300fe3d6475a93c30f81008e05b8e5f1d6e3d6c0f0816f1be1005e0008017016e000c0118e111cba0b546c740238006147405b848101e243e43d087a51faa403c56b8025032e06c4011809d1b463a2c5899365270d02760398dc5098e51b4a70841b09a6233435f8abc804b2b5c87c918d007e000c05b802500ff134c96c833b05c901b62639344804b37bc08e93451d69008e75a80731e5d005e05b80011d6e149472f803f1a6e1244078814321f201cc3d0918d1e623f540d885bd03d637c456b816f24424d140ea82e7060a08cc86786510459000600b802500023ed4011806d0e0e3dac0aa8f411c022bbc1678f0a80db005c012800100463ed467d812700da3dac2e48fb500063ecc0118d6b0156038c052406d824e14540e3806d1e820d647638077818e01dca0a406d80063ecc28a80891ad616f4a9587570b7e3522011cfb500463dac2fa8e6f00063ecc28e8e01006643b485087a1097e3f5496d92c11d8d008e3838fb51cde000c7d9812700463dac2fa8453035202543d3918d0fca21c4ac4934103c212fc96d8ec68047049c7da8e6f00063ecc0118f410b66068c04a87a1230a3b1c297822905c20efca058b0303863c2a011cfb51cde000c7d9851d036216f470090ed0f423f544788ec70a5e09a4abe8445248a1dd2000c025002e0004011807f016a0274358851d02aa01b42fa853b10e210642d689ff23a501b6a6286b10266375c7a6829d062a0b9c036409d8046005c01280b5000201fc0bb80b90d6202fc2fa80e1013a000c35885f5015e14540018b3902060462070c6b101fd02765c3809d157d02fe00180af0d6214746eb8f5f047216cc05f819728f6) (ReplayFast.packedGroup 6 0x9603680050a66050c042809b004a000c2c68c4726c60b6204dc267004b3ebc289808b09a60094969408580da0014263853302860214001809b014e52fc73940a7800600e426395cd188e3114620851d05b24d0418085310c161854308860d10e221cc7298ff5109a12bc3cc806b092a16bc2d985b1117e1b2471c887b014e002c02a805b00b203142f1839725ae20ac73283bd273d026e2998143000a01b404282d9098e00e49a08871109a12542af88730f32182c4614085a29205fc099406d800a14cc0a1810d00da021404d82d1243a0b6204dd35105a21454631842f0ad61a4a042c06d021a001401c84c70a66050c0558003020e0b3416482d9268221c44398087109a1e6424a86f1017e03cc0a98aef1fb60214004805b013502fe00180ef017d041e2998143000a043403680ab0a2a00e426384812a32041c02494c510fe530c0cb810f02a6147416c93410bea2bbc438887310f23a5462e8c59109a02043cc87e70c1a12547ed8085043a086408d805b00b20e8421687b8821f131c73e82431ced041ea8c8533028602ac00185150072131c083815305b24d04577887110e6021c4268799092a3f6c042855f0de2002402d829501360c940e88019021e3b2c7578e950b7a542c0c984d307fe2cb2087c6152b6e3a2204dc09b0c2a08ea04dc09b1d123aac96381a70376134c59b41079d0a043c73c40ab898e02ac16682c90232131c00180bf0a024302079c0f31d0902ae096813318c62f8a036c10d000a131c02b806d0e160b440559527027d02ae9a882d103f604cc26384d302a22d0a036c057000a131c385810d000a05041c682c9059a015c28f85150072131c24080d3038e490405581ef00da12542af85d10b9e1cf42d68131095e049c08383131e51041e093835307fa041c1f14131838e145426380d3248207bc16482cd02620bac5724141800a0434096838c827f14542de81bb11c6530a098c363092207940b8412d8a2a071c72740bf817e3b2a08ccea30ed23a6a036c0390a3e01b2086c005098e02ec2998143021a0462094c0fd29410466608800317c6385a086c005021a015c263870b071904369b7851d000a04640868003098e00e402b81291c7216f40d8808d08fa1b1c3be87070ee204b40ea8ae51296052c3d7884d092a157c2d28029264904b64328222825321b42d984af0f5d046616a8004821f185416c40f39cf2063473e40bf9d56063475e40af82c64c32055c51f0072213403640a79fb6159a00bc3e904b1001600280170a66028e00d8022802f181c299801b000a005a017c50d0261001601780050146000c6fe40a3800a00bc2998143014d0096217862d050d0016303802f004a14cc0a180ab000a02bc09980f30006379418082fd0a66006c66f87a10f4e46347e987e510e24ca46dd81a50bea4d0497884bf1b96028c00a8fc5031e07540fa8fbb0436113419785752b6e0b8a057c17f0157000c299801b015636546d4851f265236ec01d866f012604646b640ab8006381203fc78b1fa62a3a017c533015e006c094860700fe02fc00185151e0e00bc76192af01921adc36e827100aa4eac84d8f3d1f0a043c7d2402f9e0e145402b812d0266034c017876b015504b602b851502a62bbc79e85bd037617d441081a729c63e92017cf07110e034c0e381ef1f4a00bc79e88f9016502fe02383252182209c09980c900063b0cae18fa50a3e015c05f8f3c821f043c05941298a66047e0a180b481df14542968089104e0734a8c831f21d20bf427e867d0ae64252076c28925ce2dea070c057017f06740eb8aa7227902be2998143017e038407691490006147405783010a6200cc23b813301de17d479e85bd21da42843d384bf0fca231c22a81e902063c1c0a98973043a07542268fc50efa00843b8935e820715e487d81d90b5503b60708301017e000c299801b028605fc878813301da14342ba851d01de17d47a281031e1e054c0d289731642075425f8aab1f8903b62998143017e03842ba850d060214c4045946905fa182c3118633102a4e2c33490ed062e1ea2070c0bf000614cc0a180e101da02d47618ba9026503b605a80031d86147c87687a11faa252c0ea841b0f4a1e6402b811f234a079c79e81b121f6000c6ae8d59006611f4383820301d9047e0018ec30a3e43b43d08fd5129607543d2879900660be40a5824d0e0e06c40b940e1817e14cc0a180e101ba02e40998ba9000631ec09985750a1a51a4994955509b2188c7408eab0bea0604adb833f1d7a047ca60411985ce1ea485885750a1a51a417e8260817f02fc2998143000639ac61f8be2817f14cc0a180bf21e205fc09985750a66006c0018e73188e1434a3493290c4618cc714881515de38e42e695b70e7a0462081c5830a1a16f40db8783078902fe29981430a1a02fc08181330006311c70b80570aea17d438584bf109e505c714862316aa0cfa081c179142a000c6238e39265238a40758102823b16e440741199cca51a4aaa860b0422394a087c3bf122104360018e72821743b40a9830a8207137c0cb8836804b14cc01240ff8b06170207cc1ad02c608ba079c0031b29003e0078e6681e3200439c81b281db0814118814b00fa4f445998535165d038623e90b509b21df43b8876d01c2188c0a3815f26963eec3278c5481c311f43be876d0ee2)))) (q (q (ReplayFast.packedGroup 6 0x4d211bc237031a0684086423782b206340a242358a2a221c9208083034205d20e0d349273d06861df85b30a4a03ac0d0908f28f61f74008952080e32b7c276807081ab070406a40718a52193403894dc840302342de839c8113080404442338a0e4d5207ac5bd036e03d46ad8a3f225a22cc9dd82e4846342247ff40898a0e14a4044420191d60802016c159005a0612117c1130c0a0502100c5070a5216f40db80f521f64ba46ad83a504020f2c1c985bd011a15cc2e0422d8422025a07fc22903d100a628680fe804f009c0144227a176006a0adc9490f521e943f8914f02b6198c113422983ba0a2c0c8422788a20272011c9492532008a04ec03d0139087e294801a843b06ec0418283029f14541b686fd0e0656ca070c145022603840ec40038006053a10dc00322c9086600182a88427000c68e421180064162103c0032add080e0018bfc83f3000c60041f38006360a041c003010507ae0018e7483d3000c6cb41e7800639220f2c0031c75078e0018cf683bf000c63f41dd8006381a0ecc0031f1d075e0018fb68387000c7b841b380063c420d6c0031f35068e0018d34833b000c6984193800634da0c8c0031bfd063e0018d608317000c6b2418780063ed20c2c0031f6106060018f6882fb000c762417b80063c220bcc0031ac505de0018d6682eb000c6de4173800638aa0b8c003194105be0018ee682db000c64e416780063bea0afc0031eb505660018f3e82a3000c76c414980063a4a0a3c0031e8d05160018f268283000c6e6413f80063d0a09ac0031e6104ce0018f0c8263000c701412f80063e2a096c0031ce104a60018f9e824f000c6b9411f8006376a08dc0031be104660018f868227000c6f3410f80063d42086c0031de1041e0018e548207000c73640f38006397a077c003189d03b60018e8281af000c75040bf80063ab2057c00318f902b60018ec88157000c6d5409b80063862042c0031d9901fe0018eb680c306ac011402fa80252843bf402386a600fc08b8113092600342a440018612000200fc577078100160e7802e8007000c00f8004800708d429980030612008a012c0c92755000e04284550005007e11a83090a66000200bc52d0159000e0428025000a000c03f80170a2a06ec43f809b1bee3794ae18ffd1b76381430a80a704221fc439e8853294a56ca00bc07f0006005c0428025000a14cc0a1801b013604cc6ca8bf317ee37dc70281a9055a43d425f87a10f4a1e9c7ea914f0fca007c06e8da90a3e07742fa81e12342040c5608219043601846dd83470756113c99b401f800637dc09985330036381487a87a90fe242c415684bf17f20c04298866f0bea231c0da829302f636ec0538de523460ac440e86e10cce16842d585910c1649e40b483b5003e1a2a053c61512c1026e299811f010902262de81b7087101fe0018017010a009400284810a66050c03f801b011237546e385991bee049c28f80ef08ce36da044c5330036000c24080890266372c0558e04811302245e68be28113026c0fd8515011202bc0ce80bf0a3e075c07680ef01ae0efc33780a681af14cc00d84811b7e0efcad18a5b0cd20aea05fc533003612040558dac815f14cc00d84811b3e377428f85b301de50f46d840a783ae035c3d7913d001600240be82c48137145400184810192061c138882729364abc6e58de51b760154059407f8006005c0428025000a14cc0a1807f014e026c0998dcb1b2a404c6d440a79baa371c6c890131b49026e299801b0902026c05340ab8a3a57d204dc52d017612fc056406d8a2601b203fc003002e02140128005090214cc00d807f1b9636546fb851d25ca381203fc533003601fca5d809a80ff14cc00d848100fe029e6c48d8b026a36642d987db0cde1474272407f860246ac0ea8533003652ec0679399055a1ea43d0807f1b9d026e59a8d90806312fc96d8344802f021401280050a66050c00b81ef092214cc5ac8031013602d4816409b8a660a2c02fc0b5068900c65ac8031017602fc6cc818d1b1a2ef40d885bd08fa468ca0086c702524c92018c0cd26b5005e0428025000a029c06981c711ce209c00b8dc7068216646f08db70b66147404d4017810a029c860803101a6209c0e388e7004a001402f80ab002e370c6d786151862084200bc51d090216cc1df947b235e06843f48db30c2a08f400b88388157001404290c1002a4d4429993170689017e0028025010a029c09b90c10062034c41381c711ce4d44102805f01e6373a02fc51d004a001424085b300be0634a1e8db280bf009400284811bd236fc6d683bf047a16540d080eb06a64534030805f0fba1f643f8914f0155029e0428025000a029c9b780be814f021401280050a66050c0538d89077e14742d980af1b0a079400d8d990cde186c3ef880928ee0612057c0cd1b1216cc28e848126de3664a3d80af020d029e01f828b019e043405382351b9e2c146d640a7851600fc29980cd26de373c0538344821b05fc05d40cf8346033a057c1c3015d041e8dd8d890342361a079c18d1b8502fe3ff8d90815754b408940a786de4e0204dc1e515cd009601280858a66001411a80238922008a036c75b24061a5cac08ca90b9a180c09740258a66050c036802501924eac04295a701921adc18092af149a0bf40349015202e07f2042c06d026e) (q (ReplayFast.packedGroup 6 0x1fc497c8122800300041e880170036000c0a38001000e4ca40d9400783ba3f4430381ea8007006c00980010a1a15d426c94690c4618cc305803b2586555400181b90612001c40a91110b9a065c39e80971e761ea201dc07700020a3405c8017051a13642ba8959265251a40dc817303ca04b4319862301ed00aeaa68106802f000450a800107a20004994801700360004015816f023e070c01d8fd10472012c108850d0aea542c39e80930cde1ea485894d90d15012e0158017023e05bc01d80a901221ea43f88fd10472023c06e80010aea56dc26c80830aea14340b785eb093a043c942860b02b60d4c12a807b153900ae00b802b175205d2015c1e10a4a00040d28b4120ee018c6428130802f00049948001190a000400d86070aea14340b981e7025a4f6c0f481eb006a054c24192c108621ebc25f80870fd617ac24e81070c16091c19a8082800302a4015800100a6005a000c06f000200ac0b1804b011e02a400d807100ae01cc0ac808901be43b402f80f880e701cc43680830f5e4bac8c68cdf0231022600b806f02f202d2038c0ff00ed01be00b802b011202a4029c4cf28ae01c2015c04b002e00ac0298b5f17520602029c02b002e2d7c0c8402b8112005c02580530152023c01540538112005c18480530a5a133c41e806f05fe43ac56f4089802e134c00b80a30a5a20f4184805317c500b600d8186802f005c016408182ba059495e82fb237900b63fc8013009600040548089005a020408c818519be1e847ea933303aa0532044c04b000202a4158802d02c60354041808100e6072c0ac408185160d1405d402d8096000404080890302061c0c281e109064ccc016907928921eba044c0a90176022402b84c30f820a3a044c11f16da04c2040c0a90a4644ca033c1970abe2d82025c7f901460004025816300ce020408140678002012c0b18067010306fc069930c80cf120400d804b00ce03fc02b81e500360c3c0f54067803607ac000804b01fe058c2bc90fb0396075408385ab104612fc118404b802e1fe400987f90096040c0008181030e02a403381190242056402383250c0a020a033c00105925462025c0170096019c04080a1011a0222050c00101520482046c23900ae1204652830f03850206033804b000202040448ca5010602a496087af0fae04840468ab5028d02360548ca50106048496087af0a4a329401c95190592038430a81ae8103000404080898412028a040c0470649019e03387f903cd019e02580a90002019c04080db22ae028a040c0810ff24b043d781e103d6020c109904b03c9020696087af01520224426830900a607ac0778579036e16f432a8be31ab60e3c0ae812d0aa6130c7ff810680cf0b3c000404b802e1fe40548001009607a441381cd008e2e8428a887f064a047c0ee822f0105012e09081e88003000400bc3ef003500061058001002e3c2c0338187009639bc6b58d691fa202047a0404b830e14a402540678002005c0c385291e16082c22d804b9ed600d40c382350861005e00b80010ff205ea00bc20b0002005c3fc804b0145017e3d081d501a1012e02581031fa2056429287d508fa020c3be81ab0ee241dc0ea877b0445012e00981ef110e05641898082802f082c00087f900ae060496087af231a1f5c97881590146005c85c8102802f06ec28a817902ee2f8c43f81850232120c10640018ff2005c054800103d6028c67d805f01750006105801703660004051834103de0c4c0a3400199f600e40e18431068a000405a804a802f1fe4105801700ae019c051828b0f8205ba033c20b002e00040298067011a0a2c0948fd1262e04d401080a1274d023602b8b41051e02d40af4067807202a426180bb119a068c0ce8a0c802f1fe400087f900ce014c00b813302ce05c45f1401780ce014c240820b002e03cc0c981290a2a14b412180570475005e0468017218207bc443801501064c5c0d0813e802f00e400b84310319005e25f8525090219bc0848017051e568c09f41098a2a015c05a81bb051e21fc960812f02121eba046c12d01de2f8a033c7f900cd02062838529011a54ac9bc820107520b5a033c20b0986148c240805700ce05cc0b3808102de034c0f7956902a209d4086408182da130c291803909020784960925d0f5e1ec4308860d109a216c24a896901020af2033c20b098600e40a581b10862057c24080570476145426185230072120403341b1898600e4218818d01a607bc4439569046e020a0c6c515031a07440dd8083034208e20c6c87f021e0634abd80828297082c0798039098610c40f3814b0cde130c29180390902015c92781e500cf4de42af849500ce212a0a5c66f0072130c21881e709da13ac27384c3094e00e42408057249e2e9c0f28795109606c417c84950296157c2e887d50b4a009c992420b8416093e3fc81908417082c3fc81dc848708044e382298cfa0b5a105c20b0692082c12187f9045108d625f9462845304c40ba811b00c62d04114811e84171fe40f480a30486082c08f81ef046a0502105c13100c612040f0820b0a2a05d43eb8207037621fc1068112849b161c8db4109847a185402184810fd621341f1825902124cd2123c1e70fae4bc40f281bd0419091622a808284872d7c121402f85e6405401742438026080c0fc8be28483069c13b423b861e) (ReplayFast.packedGroup 6 0x27642e8401982ea0d4c0d3824907ae081408d80e508a600640e98a4108b2291200cc019035207a200cc019010a0c0429880c303ee0214a498069060207e41018bbf2061006612483d70236114c00c817506a6006c1728a7908b229f200cc5bd26fa01ba00bc301016d00260a98017101a00644a48f810f4a00248a7809c8033006c0f540178986008c0964003801602840428153002e006403f80dd034a531c9cc80870f521e843d287f11fa6453c269802d0006020c1a9806100ea52f2001d3990f4a453c3d080a10086021424081bd144a291cae0952702d201dc1db8615147a000c03c4019814200640d381990106055405a40198016005c12480850142054c01081bb0b7a006410e95c102d20edc54f801f138e167c6b840198032549c03b40198376005c04280a102a600dc0718325059a00645678b5b0b6e117201bc1bb01c24c849d5801900e6350c02284030abe542a010c00b002e021405080b500421f648a78bc7010607440fd81db147611540714021a5e2028200bc08d01420084a628017005f028405a80eb01060904042815303f64bc40ed87d91fa6453c3f08bcb1656114c1f383d900e60b245a39025167d0086010807e805b02d4075869e804306949cc87a50f320214a63808702a6010c98b805500fa0a545a740178092530c99082c901c500468a48132801700b40008119005e157c0c0819100165314081803301261ea43d2878b229e004400b81592476016200bc55f037a15e40bd801701ce00340e04011a98a040c0d2805880170604017855f00160164080805e801702ec298800b0a2a05e40bb802f04520802005c02f0302040c00580bb06020c24041802d032251c43d08fd30f521e2c3d28033035214c455a81590b7a00440ea90fb018a05ec01080d503290046016819128e21e847e98ab502b2157c05d830106121e9c3f287a5229e06a4298817702f215e42b5857702f644e40a986ab022e085c32483d90021002e0c88181010602ec298801b000205dc0d680e505c2114c5268a7d038a10f41a6912d14f228ac0ab8a868003028c00580bb032200dc04c815900021e2c3d4805b02f6027c049810280b702640ac80010f161ea40c8800b0302016c08181a5230502660c88037001600bc2af8181013205ec0a98199244e1f0c3d3805b2306040a04cc579005d000611e800102f64ba41dd80988003064401b8309047a002c017855f0302062c0c7815300b6040c0d280970f4a1e9c3cc914f0fca005c08b80e7001203a41a7807d052e06f45ad8d4303aa0eec10b8001057d016e01280ba80170644041802f0abe0604005810328e21ea43c5810b02f608f402d8099a73e00b202dc3bb25d20862005c0bb001606b40c88083005e157c0c080c9104e016c0bd81d5034e0d4c0a981170f8a1ef43c58fd30036061c71a95a702b1002e017800b00b315e40bd400b81060604017855f03220d4c0d38041053a054c06f811704a61f0c005879b00f900be0c0809902f6036c02c802e81bf054c3f787f10f861e745c2800904b500be0178103035a06440a9808308a62ecc06f4059830200bc08180db0106016416882c9030e046430280df938e056202cc02f0206016406f815901c314549b540df805e040c02c805b013205ec06d8083032205ac1df909b13060c74ab4811881b700bc08181d127dd0266051802f02060164413405b8d6e02ea02cc0bb019200bc081404b8cfe004a017c0a3032202ec180853121da00bc3d4817b0f16012c06d802d214a0cf408c404b82b200b4337819121da1e8405d830100b21aa4326804a80b305640bc80bb005a0644876817f0cde1e84298830100b2112c0ac8179017635ec0fe818506fe0e3c034809880b302ec8d5804b9af60612017c191017600bc0a98181050207540f68fc302b100be0bc80bb005e05fc0c0402f832200cc87687a50f32016403e82952ace1e8442b8fd325e2056425f802f030a1484025402f897e02eca40802e80b300b487687a70fca1e948a787a90f1602ec18083090316063c00580550012016c02c91ad1f8a06040ea8153034a085c5e5839900024c9a017c4bf01760c040bb8179005d0046321819102a619bc01980910f4e1f943d2914f0f321ea43c587a1035a02ec180818b031e05dc0bc939f0586002c0068011047e559c03e8bcb097e0e6c06f8185005f46ac8ee81f50b1e00ba06fc8570a4204e48d784b1000217a410b40d582a619bc8a78799017614c40d683010316063c1dd8445273e0b0c356800b001a08fc276807d179603c41cd842704ae035409c818481b71cdc97484ed19210366167808280030004a4640d7800207fa06ac001101503460008dac817f00040ef40bb800205f205cc0011b3902d60008148815f00046d440ad80023692055c0011b4102a60008d8481430004076409b8002035a047c0011b35023600080be811300040574087800202b2042c001015501fe000809a80ef00040424073800201fa038c173036e0792037c1b701ea2912029c03d0fe242c430a866f047a18ec993939f0d1609641cd827d0e461bbc02982a680cf19bc11e818880c71f743ed878b0f4e0aac9cf4017806a005a02fc19102f635dc0ac40578eb613d427980d880a73ee43fb404b849a168201dc0fb17ad005e0a98114800f0494033812a800700343d2900f0f52))) (q (q (ReplayFast.packedGroup 6 0x130c8d7927d0002040c261801b03d60174241800903ca09d48e9810710b209b41589160804f00a40968521001207942d9800100ba120c00d81eb03ce19bc01381030072130c13a8d7b2b42568c083884b01060ae40b94027803607ac337802903ce04b4290800903ca120c01395a302e5009e001802700120c0429880ef0612050c027816502ba00ac01ac003186e2322015c0650005009e00d81eb0cde00240f281e7005204b429085b3006e009c015817321aa00d455a81cf010500d6241920a8057000402e84830012079401a92f101d61f643c2823d005500de000800903ca13640f385a70abe15f46bb817280534524001402586fe49a2004c003004a0ce400440258dba000a004c5bd002e002400580290043000c00a857509b216842d5813d02d211e415a877d18aa14c4165400980121d5c3a680370612005c0a1802103ce078c0e1802f00760a3a010c003007a005c07780090eae1d343af83090286000401d8021004a04b465184bf00ba14842c3939d10ba1e7c0da8fdb02e500f60008039006e005c004875f01061d5c3a68309028606a404887a110ae007c01d8021004a328c25f8587055a075c290939c8077000c2df919f1839009600187570e9a1d7c2de8309002e050c2988301004a008407e803b0c9e40543be869d0402172c992403b9dc249ea010c0030dc244e432491248013005c1848143003e2f8c00b85bd0042002c01b800903ce070c017828e804315d428685cc8013000cac28017003e00f401b83090286000401d803f298e0024097806b0a620c041be8020807f06cc0178132807b15e41e74009800206940048244807700dc00b816b000207ac09684c3007600f4083880d048900f60018309002e050c2988301004a1dfc0359014807701c40f88172806f005c00d402f9fca0002012c00306fe0e2c0fa8880804719a411240218006178c440401f8892000a00bc9770005005604580038ff2006c0098015003e000c046956900920b24a6280d329865464017809a8007006c03b8089017e021422a8be30042181c04180870142000c241831d0169005600d8013002a023404480bf010a55545f18024802b337c3d4878b0fe242c400d8077010a00cc04480bf08aa2f8c041808700ce02c4305946901750006000824f07a200ea000c03b0082005c0688015003e00043378037015a00f404781050f42141c0118481007e55ac05c9379099900fe020803b0a422d7c057403d8076141c0208037015a005400f801701a2008c39b80b9019e16cc1df803f00c6060c01e800d2a46025a01bc043006e008c9f84043802a010400f803b004602f4119808f250602e2020c4b7007500fe49f803b8002005c02581dc8047157c011803b07a2093c3e584bf279100ee0008017010a02dc2ba824e804700543fc81e88003008c00b8015007607e40008203006e11f406682db06022c8c3838333055e0b8a01dc9770047008c0428015097e135c06b40238f960212003d2bd000d005e00d84db260a14ac01d83d100ae093a00ac017002a006c0ee4015802a008c5ab8037172e000200bc54500450056011867f049e31d400b803f0002046c01b9493002a43ca01fc24f0046142c33f8c751195005e00b80238ff2021200bc0230612032c0638016804714540118375038e00dc3fc80008047008c089944d0155008e28a803f00463f74042403f8046136c0424017802e00da011c02304920c2411080230612093ca2680b6807b00fc019824e804b0094043403b804602a201bc7f9023d00b629080a4804b02c405d40238036087c28b9068800714540f780030135008602383252182020cae1809b0c0a02d200fc7f900fd000600b808500360004041802503ba07a4102801f001600840ba81a521721ea43d08fd3040e1e2c0418085004a07a4298830903f2080c0de805302260b1cadb855f0ad615dc5b091390c1608042e38b0a8043000406c401fa652005c0428001010600940f48175004242e200bc01b002e07a41028085016e002c00f809500431e847e98001010615d4adb82cf040d007e1028085003602dc00580010496020a00bc205010a006c05b800b0aea081400d8085016e55e400540018002044c010811b002e457c0ee4017810a00040898205003e002c010811b2ae619fc3378531002e07a40d493990f5242c40fc820300d6468c011860b0c6a2d8434588150abe1cf4463877f0dc200ec80a40238042046c0008113010a55cc0f48205003e498c0054021810a081400f800b061202dc00081130406044200fc0012aaa044a00ccfaf024d000600d8019000207a40d481dd040a00f404b87a90f161fc48589329001618540334001803215e40428205039a209c06490ad010a02dc99480008033007c00c82050036021405b86070001007e00c8175010a081400f86dd010a0d4c1eb814104361adc957909b00aa269c059401f810a09241eb814f06ca0dfc1bd81fd0d6d006612483d70032512c115836480330064010817506a607a402083d7040a007c0e9822d0f5220ec0d383f30e7a1fc42de8085011607e4101806d03ba14c48a880a70015006600c808506021134102801902ea0d4c0118b6b042a083c56d8b3d065e04eca294023889a0f5c124877f0eb60b8a00fc17506a6069c124801f1602008612483d700360b8a00fc3d72896) (ReplayFast.packedGroup 4 0x348a4802d025d003600e819b000200cc04887a11fa655948b1800d01ce076c97887a90fe2005c013800b0033000c027857d0a62000400e8309004a00cc96191b1003e13b43058259069604ac01a80808023000c00e819b000200cc04887a11fa6076c00792f10b66005c8a4802d0265001e000801d033600cc04887a11fa6005c978800700160144008866f1af627dc09940118006005400b80070016000400e803303b6066c04887a11fa61ea43c58531061200943378e351af6020c00c8004800f000400e803322c6039c0cd80910f423f4c97881db002e00bc00380110005001e001804d003a00bc00c8001006602443d08fd30f521e2c1808309004a0ac40358e3501060d8486f92970c1611840034027803a0ab4000803301221e9c3f287a90fe20c2430a8be904b21fb437a807b1462085a012c7f90285007600189770006007409b8003003e0324184814300121adc9578a4d004a01a41ca8d25178500760018001005204b402e8483003607ac00481e50b66148401380cd005605cc00e8103098609d408382b120a250f4041401d805204b4013802b02e600240f283090286000400a85750a1a03bc01b91472222007408e40378aea017424181c9010602cc1e68106805704b400481e50b6614840cf8483003607ac00081030072)) (q (ReplayFast.packedGroup 3 0x337c3d09149027e120c0178521001613648d785ad109e0082002c017000a00440414005a192000c00e819b002e001c0ed85b3001a003c0d98011010600140058031003a000487391b302c100160018015000e005c006800f0366004404181f30a620c2401280048023007400080c128e1003e2d981db21b20072006c017000e16cc0ed801d001a43640d9400d8006001c00b81d92292000c00b8007003a00040eb8521001a002ca1987a110ae35ec011826c801b000400b800703ae0174241801d033600cc11e91830f521e843f8878101ce0062003c003003a066c0008017006602443d08fd3000e076c2d9800f0022) (ReplayFast.packedGroup 2 0x83d1000500060028507000100165d280008007006c00140018002028a001c0130003000c14d8005002e000400d81c28003000c00e8009000a08e400b800121da19bc3d08d7b22920a3a002c003002e00140048227028e00740039149027e00bcaaa800a800f000c00e8017000a00241138147028a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46758 : (runProg 6 (evenMask 217) (s46758,get4 s46758 0) p46758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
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
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h47 h52 h55 h68 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s46758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z775 u111 111),(R (R Z4660 u112 112) u120 120),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1534,(R Z6000 u68 68),Z1534,Z1534⟩,⟨(R u121 Z2516 121),(R Z6845 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z164 u8 8),Z3713,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z947 27),(R (R (R Z4806 u8 8) u22 22) u112 112),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6158,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2754,Z7044,Z2754,Z2754⟩⟩,⟨⟨Z459,(R Z3984 u8 8),Z459,Z459⟩,⟨(R u119 Z1184 119),(R Z5089 u22 22),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z1903 101),Z6353,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2981 121),Z7239,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4322 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1382 91),(R (R Z5469 u22 22) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2160 110),Z6619,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3317,Z7514,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,(R Z4720 u120 120),Z806,Z806⟩,⟨Z1550,Z6043,Z1550,Z1550⟩,⟨(R u116 Z2568 116),Z6903,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z295,Z3789,Z295,Z295⟩,⟨Z1006,(R (R Z4834 u8 8) u120 120),Z1006,Z1006⟩,⟨Z1761,Z6204,Z1761,Z1761⟩,⟨(R u119 Z2849 119),Z7074,(R u119 Z2849 119),(R u119 Z2849 119)⟩⟩,⟨⟨Z501,(R (R Z4022 u8 8) u112 112),Z501,Z501⟩,⟨Z1232,(R Z5120 u112 112),Z1232,Z1232⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6450,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u57 Z3111 57),Z7308,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z677,Z4380,Z677,Z677⟩,⟨(R u27 Z1399 27),(R Z5875 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),(R Z6734 u68 68),(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,⟨Z3372,Z7657,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4755 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1590 91),Z6065,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,Z6934,Z2592,Z2592⟩⟩,⟨⟨Z349,Z3835,Z349,Z349⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R (R Z4886 u8 8) u112 112) u124 124),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1819,Z6256,Z1819,Z1819⟩,⟨(R u57 Z2921 57),Z7125,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4100,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5211 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2059 u112 112),Z6495,(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7359,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z709,Z4472,Z709,Z709⟩,⟨(R u21 Z1456 21),(R Z5958 u68 68),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z2322 101),(R Z6764 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,(R (R Z4780 u8 8) u120 120),Z920,Z920⟩,⟨Z1634,Z6110,Z1634,Z1634⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z6979,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,⟨(R Z1145 u85 85),(R Z4960 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1880 37),Z6309,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2945 121),Z7191,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z603,Z4207,Z603,Z603⟩,⟨Z1350,(R Z5420 u22 22),Z1350,Z1350⟩,⟨Z2126,Z6537,Z2126,Z2126⟩,⟨(R u110 Z3201 110),Z7435,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R u47 Z733 47),Z4560,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1507,(R Z5982 u68 68),Z1507,Z1507⟩,⟨(R u47 Z2389 47),(R Z6795 u68 68),(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z781,(R Z4678 u120 120),Z781,Z781⟩,⟨Z1538,(R Z6020 u68 68),Z1538,Z1538⟩,⟨Z2537,Z6884,Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3756,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z970 91),(R (R Z4811 u8 8) u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6174,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7054,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z469,(R Z3996 u8 8),Z469,Z469⟩,⟨Z1201,(R (R Z5095 u22 22) u112 112),Z1201,Z1201⟩,⟨(R u101 Z1934 101),Z6358,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7249,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z647,(R Z4332 u22 22),Z647,Z647⟩,⟨(R u91 Z1387 91),(R (R (R Z5503 u22 22) u120 120) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2181 47),(R Z6715 u68 68),(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨Z3325,Z7528,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z815,(R Z4735 u8 8),Z815,Z815⟩,⟨(R u27 Z1554 27),Z6047,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,Z6908,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨(R Z1015 u52 52),(R Z4843 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1786,Z6224,Z1786,Z1786⟩,⟨(R (R u119 Z2854 119) u120 120),Z7085,(R (R u119 Z2854 119) u120 120),(R (R u119 Z2854 119) u120 120)⟩⟩,⟨⟨Z508,(R Z4032 u8 8),Z508,Z508⟩,⟨Z1239,(R Z5131 u112 112),Z1239,Z1239⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6455,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u57 Z3123 57),Z7317,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z685,Z4424,Z685,Z685⟩,⟨(R u27 Z1403 27),Z5891,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),(R Z6739 u68 68),(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,⟨Z3378,Z7694,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R Z4759 u8 8),Z883,Z883⟩,⟨(R u91 Z1597 91),Z6069,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u119 (R u116 Z2621 116) 119),Z6938,(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩⟩,⟨⟨Z382,Z3841,Z382,Z382⟩,⟨Z1133,(R (R Z4899 u8 8) u120 120),Z1133,Z1133⟩,⟨(R (R Z1843 u44 44) u52 52),Z6263,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2929 57),Z7137,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,Z4128,Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5235,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2063 u112 112) u120 120),Z6501,(R (R Z2063 u112 112) u120 120),(R (R Z2063 u112 112) u120 120)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7399,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u110 Z713 110),Z4492,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1470,(R Z5964 u68 68),Z1470,Z1470⟩,⟨(R u110 Z2374 110),(R Z6769 u68 68),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3666,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z926,(R Z4785 u8 8),Z926,Z926⟩,⟨(R u128 Z1642 128),Z6121,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2700,Z6989,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1149 21),(R Z5058 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1890 101),Z6313,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2949 57),Z7199,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z612 u68 68),Z4230,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1356,(R Z5433 u22 22),Z1356,Z1356⟩,⟨(R (R Z2143 u44 44) u46 46),Z6558,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨Z3211,Z7445,Z3211,Z3211⟩⟩,⟨⟨(R u47 Z744 47),(R Z4576 u120 120),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1519,(R Z5988 u68 68),Z1519,Z1519⟩,⟨(R u47 Z2395 47),(R Z6803 u68 68),(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z790,Z4686,Z790,Z790⟩,⟨Z1542,Z6032,Z1542,Z1542⟩,⟨Z2558,Z6889,Z2558,Z2558⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3775,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z980 91),(R Z4815 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z6189,Z1712,Z1712⟩,⟨(R Z2800 u120 120),Z7059,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z478,(R Z4003 u8 8),Z478,Z478⟩,⟨Z1219,(R Z5100 u22 22),Z1219,Z1219⟩,⟨(R u101 Z1938 101),Z6364,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7269,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z668,(R Z4348 u22 22),Z668,Z668⟩,⟨(R u91 Z1391 91),Z5599,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2200 108),(R Z6720 u68 68),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3339,Z7633,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R Z826 u112 112),(R Z4739 u8 8),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u27 Z1565 27),Z6055,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2580 116),Z6918,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z331,Z3817,Z331,Z331⟩,⟨(R u116 Z1028 116),(R (R Z4856 u8 8) u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1791,Z6236,Z1791,Z1791⟩,⟨Z2875,Z7107,Z2875,Z2875⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4040 u8 8) u124 124),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1250 u120 120),Z5142,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u119 (R u101 Z2000 101) 119),Z6461,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u121 Z3138 121),Z7335,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u110 Z701 110),(R Z4444 u112 112),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u91 Z1423 91),Z5915,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z6749 u68 68),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨Z3385,Z7733,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z898,(R Z4767 u8 8),Z898,Z898⟩,⟨Z1614,Z6090,Z1614,Z1614⟩,⟨(R u116 Z2630 116),Z6949,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z389,Z3854,Z389,Z389⟩,⟨Z1137,Z4908,Z1137,Z1137⟩,⟨(R u116 Z1850 116),Z6294,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2933 121),Z7174,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z570,Z4148,Z570,Z570⟩,⟨Z1322,(R Z5317 u22 22),Z1322,Z1322⟩,⟨(R u57 Z2076 57),Z6521,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u110 Z3192 110),Z7403,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u110 Z717 110),Z4516,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1496,(R Z5970 u68 68),Z1496,Z1496⟩,⟨(R (R u110 Z2378 110) u112 112),(R Z6779 u68 68),(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z931,(R Z4789 u8 8),Z931,Z931⟩,⟨Z1646,Z6126,Z1646,Z1646⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7001,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z429,Z3881,Z429,Z429⟩,⟨Z1156,(R Z5066 u112 112),Z1156,Z1156⟩,⟨(R u101 Z1894 101),Z6317,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2954 57),Z7207,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z622,Z4260,Z622,Z622⟩,⟨(R u27 Z1365 27),(R (R Z5440 u22 22) u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 Z2148 110),Z6571,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u128 (R u119 Z3246 119) 128),Z7465,(R u128 (R u119 Z3246 119) 128),(R u128 (R u119 Z3246 119) 128)⟩⟩,⟨⟨Z755,(R Z4596 u112 112),Z755,Z755⟩,⟨(R Z1525 u22 22),(R Z5992 u68 68),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u47 Z2406 47),(R Z6821 u68 68),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z799 u8 8),(R Z4700 u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1546,Z6038,Z1546,Z1546⟩,⟨(R Z2562 u52 52),Z6893,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z284,Z3783,Z284,Z284⟩,⟨Z995,(R Z4826 u8 8),Z995,Z995⟩,⟨(R Z1737 u38 38),Z6196,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2804,Z7070,Z2804,Z2804⟩⟩,⟨⟨Z483,(R Z4010 u8 8),Z483,Z483⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5108 u112 112),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z1958,Z6371,Z1958,Z1958⟩,⟨(R (R Z3076 u44 44) u52 52),Z7297,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z672,(R (R Z4360 u22 22) u124 124),Z672,Z672⟩,⟨(R u27 Z1395 27),(R Z5656 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2251 108),(R Z6728 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3353,Z7643,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z830,(R Z4749 u8 8),Z830,Z830⟩,⟨(R u91 Z1580 91),Z6061,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,Z6923,Z2584,Z2584⟩⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,⟨(R u21 Z1053 21),(R Z4862 u8 8),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1814,Z6248,Z1814,Z1814⟩,⟨(R (R Z2885 u52 52) u64 64),Z7115,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z534,Z4072,Z534,Z534⟩,⟨Z1254,(R (R Z5174 u112 112) u120 120),Z1254,Z1254⟩,⟨(R (R Z2034 u8 8) u38 38),Z6482,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z3149 121),Z7345,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z705,(R Z4456 u120 120),Z705,Z705⟩,⟨(R Z1446 u124 124),(R Z5954 u68 68),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6754 u68 68),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z908 u22 22),(R Z4771 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1628 u64 64),Z6105,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2677 116),Z6971,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z399,Z3861,Z399,Z399⟩,⟨Z1141,Z4946,Z1141,Z1141⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6303,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2939 121),Z7180,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4166,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1331,(R Z5348 u120 120),Z1331,Z1331⟩,⟨(R u121 Z2102 121),Z6533,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u128 Z3197 128),Z7425,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z727,Z4532,Z727,Z727⟩,⟨Z1501,(R Z5974 u68 68),Z1501,Z1501⟩,⟨(R u47 Z2383 47),(R Z6784 u68 68),(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3445⟩⟩,⟨⟨⟨Z151,Z3696,Z151,Z151⟩,⟨Z935,(R (R Z4800 u8 8) u22 22),Z935,Z935⟩,⟨(R u128 Z1650 128),Z6134,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u101 Z2734 101),Z7039,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),(R Z3979 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1180,Z5077,Z1180,Z1180⟩,⟨(R u101 Z1898 101),Z6337,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2977 121),Z7229,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z634,(R Z4300 u120 120),Z634,Z634⟩,⟨(R u91 Z1378 91),(R (R Z5450 u22 22) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6591,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7504,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨Z771,Z4648,Z771,Z771⟩,⟨Z1529,(R Z5996 u68 68),Z1529,Z1529⟩,⟨Z2488,(R Z6831 u68 68),Z2488,Z2488⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z776 u111 111),(R (R Z4664 u112 112) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1535,(R Z6017 u68 68),Z1535,Z1535⟩,⟨(R u121 Z2519 121),(R Z6848 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z165,Z3719,Z165,Z165⟩,⟨(R u27 Z954 27),(R (R Z4807 u8 8) u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6160,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2755,Z7045,Z2755,Z2755⟩⟩,⟨⟨Z462,(R Z3987 u8 8),Z462,Z462⟩,⟨(R u119 Z1193 119),(R Z5090 u22 22),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z1904 101),Z6354,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2982 121),Z7240,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4323 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1383 91),(R (R Z5477 u22 22) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2161 110),Z6620,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨Z3319,Z7519,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,(R Z4724 u124 124),Z808,Z808⟩,⟨Z1551,Z6044,Z1551,Z1551⟩,⟨(R u116 Z2570 116),Z6905,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z296,Z3791,Z296,Z296⟩,⟨(R Z1011 u52 52),(R (R Z4835 u8 8) u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1762,Z6221,Z1762,Z1762⟩,⟨(R u119 Z2850 119),Z7079,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z504,(R (R Z4024 u8 8) u112 112),Z504,Z504⟩,⟨Z1233,Z5121,Z1233,Z1233⟩,⟨(R u37 Z1971 37),Z6451,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z3112 57),Z7309,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z679,Z4384,Z679,Z679⟩,⟨(R u27 Z1400 27),Z5878,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z6736 u68 68),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3373,Z7664,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z859 65),(R Z4756 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),Z6066,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z6935,Z2594,Z2594⟩⟩,⟨⟨Z350,Z3837,Z350,Z350⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4887 u8 8) u112 112),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z1822,Z6258,Z1822,Z1822⟩,⟨(R u57 Z2923 57),Z7128,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4108 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5212 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2060 u120 120),Z6496,(R Z2060 u120 120),(R Z2060 u120 120)⟩,⟨(R Z3180 u64 64),Z7362,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u110 Z710 110),Z4476,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u21 Z1461 21),(R Z5959 u68 68),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u110 Z2362 110),(R Z6765 u68 68),(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z921,(R (R Z4781 u8 8) u124 124),Z921,Z921⟩,⟨(R u128 Z1636 128),Z6112,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R u116 Z2696 116) u120 120),Z6982,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R Z404 u68 68),Z3868,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R Z1146 u85 85),(R (R Z4962 u22 22) u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1885 37),Z6310,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2946,Z7192,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z604 108),Z4216,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1353,(R (R Z5427 u22 22) u120 120),Z1353,Z1353⟩,⟨Z2137,Z6538,Z2137,Z2137⟩,⟨Z3202,Z7436,Z3202,Z3202⟩⟩,⟨⟨Z735,(R Z4564 u112 112),Z735,Z735⟩,⟨Z1510,(R Z5983 u68 68),Z1510,Z1510⟩,⟨(R u47 Z2390 47),(R Z6796 u68 68),(R u47 Z2390 47),(R u47 Z2390 47)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z783,(R Z4680 u120 120),Z783,Z783⟩,⟨Z1539,Z6029,Z1539,Z1539⟩,⟨Z2541,Z6885,Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3760,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z971 91),(R (R Z4812 u8 8) u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6178,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7056,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z471,(R Z3999 u8 8),Z471,Z471⟩,⟨Z1206,(R Z5096 u22 22),Z1206,Z1206⟩,⟨(R u101 Z1935 101),Z6361,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7254,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z656,(R Z4336 u22 22),Z656,Z656⟩,⟨(R u91 Z1388 91),(R (R Z5505 u22 22) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2188 47),(R Z6716 u68 68),(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨Z3326,Z7531,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z817,(R (R Z4736 u8 8) u22 22),Z817,Z817⟩,⟨(R u27 Z1558 27),Z6048,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2577,Z6909,Z2577,Z2577⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3813,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 Z1019 116),(R Z4847 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1787,Z6233,Z1787,Z1787⟩,⟨(R (R u119 Z2855 119) u120 120),Z7086,(R (R u119 Z2855 119) u120 120),(R (R u119 Z2855 119) u120 120)⟩⟩,⟨⟨Z509,(R (R Z4034 u8 8) u120 120),Z509,Z509⟩,⟨Z1241,Z5138,Z1241,Z1241⟩,⟨(R u101 Z1988 101),Z6456,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z3132 121),Z7332,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z688,Z4428,Z688,Z688⟩,⟨(R u27 Z1404 27),Z5895,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R Z6740 u68 68),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,⟨Z3380,Z7697,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z885,(R (R Z4761 u8 8) u112 112),Z885,Z885⟩,⟨(R u91 Z1598 91),Z6070,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2623 116),Z6943,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z383,Z3843,Z383,Z383⟩,⟨Z1134,(R (R Z4900 u8 8) u120 120),Z1134,Z1134⟩,⟨(R u108 Z1846 108),Z6264,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2930 121),Z7142,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,(R Z4131 u22 22),Z565,Z565⟩,⟨Z1307,(R Z5251 u112 112),Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z6502,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u128 Z3186 128),Z7400,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z714,Z4496,Z714,Z714⟩,⟨Z1483,(R Z5966 u68 68),Z1483,Z1483⟩,⟨(R u110 Z2375 110),(R Z6770 u68 68),(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,(R Z4786 u8 8),Z927,Z927⟩,⟨Z1643,Z6122,Z1643,Z1643⟩,⟨(R u37 Z2706 37),Z6992,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3876,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1150 21),Z5059,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1891 101),Z6314,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2950 57),Z7204,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,(R Z4240 u120 120),Z618,Z618⟩,⟨Z1357,(R (R Z5436 u22 22) u112 112),Z1357,Z1357⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6560,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7450,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z751,(R Z4580 u124 124),Z751,Z751⟩,⟨(R Z1521 u22 22),(R Z5989 u68 68),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u47 Z2400 47),(R Z6818 u68 68),(R u47 Z2400 47),(R u47 Z2400 47)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3548,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z793,Z4688,Z793,Z793⟩,⟨Z1543,Z6034,Z1543,Z1543⟩,⟨Z2559,Z6890,Z2559,Z2559⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3776,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z985,(R Z4820 u8 8),Z985,Z985⟩,⟨Z1726,Z6190,Z1726,Z1726⟩,⟨(R Z2801 u120 120),Z7060,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z480,(R Z4004 u8 8),Z480,Z480⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5101 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6366,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7293,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z669,(R Z4352 u22 22),Z669,Z669⟩,⟨(R u91 Z1392 91),(R Z5601 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2205 108),(R Z6721 u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3341,Z7634,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z827 u112 112),(R (R Z4744 u8 8) u112 112),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u27 Z1566 27),Z6056,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2581 116),Z6920,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z332,Z3823,Z332,Z332⟩,⟨(R u116 Z1030 116),(R Z4857 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1799,Z6238,Z1799,Z1799⟩,⟨(R (R (R Z2880 u52 52) u55 55) u64 64),Z7108,(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R (R Z2880 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4044 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1251 u120 120),(R Z5144 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2011,Z6462,Z2011,Z2011⟩,⟨(R u121 Z3142 121),Z7340,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z702,Z4446,Z702,Z702⟩,⟨(R u91 Z1425 91),Z5919,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R Z6750 u68 68),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3386,Z7738,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3639,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z904 u22 22),(R Z4768 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1620,Z6092,Z1620,Z1620⟩,⟨(R u119 Z2632 119),Z6950,(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨Z393,Z3858,Z393,Z393⟩,⟨Z1138,Z4910,Z1138,Z1138⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6296,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2934 121),Z7176,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z576,Z4150,Z576,Z576⟩,⟨Z1324,(R (R Z5320 u22 22) u112 112),Z1324,Z1324⟩,⟨(R u57 Z2080 57),Z6522,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z3193,Z7408,Z3193,Z3193⟩⟩,⟨⟨Z718,Z4520,Z718,Z718⟩,⟨(R Z1498 u85 85),(R Z5971 u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R u110 Z2379 110) u112 112),(R Z6781 u68 68),(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,Z3439⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3691,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z932,(R Z4793 u8 8),Z932,Z932⟩,⟨(R u128 Z1647 128),Z6129,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7006,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1160 21),(R Z5073 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1895 101),Z6318,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2955 57),Z7212,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z625,Z4266,Z625,Z625⟩,⟨(R u27 Z1371 27),(R Z5443 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u110 Z2150 110),Z6572,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u128 Z3294 128),Z7501,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z758,(R Z4608 u120 120),Z758,Z758⟩,⟨(R Z1526 u22 22),(R Z5993 u68 68),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u47 Z2408 47),(R Z6826 u68 68),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z801 u8 8),Z4704,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1547,Z6040,Z1547,Z1547⟩,⟨(R Z2563 u52 52),Z6898,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z285,Z3784,Z285,Z285⟩,⟨Z1000,(R Z4827 u8 8),Z1000,Z1000⟩,⟨Z1758,Z6198,Z1758,Z1758⟩,⟨(R Z2805 u120 120),Z7071,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z484,(R Z4012 u8 8),Z484,Z484⟩,⟨Z1228,Z5113,Z1228,Z1228⟩,⟨(R u37 Z1959 37),Z6372,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7298,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z673,(R Z4364 u22 22),Z673,Z673⟩,⟨(R u27 Z1396 27),(R Z5691 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2253 108),(R Z6731 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3355,Z7644,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3603,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z833 1),(R Z4751 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1584 91),Z6062,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z6924,Z2585,Z2585⟩⟩,⟨⟨Z343,Z3830,Z343,Z343⟩,⟨(R u21 Z1055 21),(R (R Z4864 u8 8) u120 120),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1815,Z6250,Z1815,Z1815⟩,⟨(R u57 Z2915 57),Z7118,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4084,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5205 u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6484,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z3150 121),Z7350,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4460 u124 124),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1447,(R Z5955 u68 68),Z1447,Z1447⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6755 u68 68),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z909 u22 22),(R Z4772 u8 8),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1629 u64 64),Z6106,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2683 116),Z6972,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z400 u68 68),Z3862,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R Z1142 u85 85),(R Z4953 u22 22),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6304,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2942 121),Z7185,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4168,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1344,Z5352,Z1344,Z1344⟩,⟨(R u121 Z2106 121),Z6534,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u128 (R u110 Z3198 110) 128),Z7426,(R u128 (R u110 Z3198 110) 128),(R u128 (R u110 Z3198 110) 128)⟩⟩,⟨⟨(R u47 Z728 47),(R Z4540 u120 120),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1503,(R Z5975 u68 68),Z1503,Z1503⟩,⟨(R u47 Z2386 47),(R Z6785 u68 68),(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3446⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,⟨Z936,(R (R Z4801 u8 8) u22 22),Z936,Z936⟩,⟨(R u128 Z1651 128),Z6136,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7041,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3980 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u119 Z1181 119),Z5078,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1899 101),Z6338,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2978 121),Z7230,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z637,(R Z4304 u124 124),Z637,Z637⟩,⟨(R u91 Z1379 91),(R Z5456 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2157 108),Z6592,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u128 (R (R Z3314 u112 112) u120 120) 128),Z7509,(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4650 u112 112),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1530,(R Z5997 u68 68),Z1530,Z1530⟩,⟨(R u57 Z2490 57),(R Z6836 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,(R Z4668 u112 112),Z777,Z777⟩,⟨Z1536,(R Z6018 u68 68),Z1536,Z1536⟩,⟨(R u121 Z2523 121),(R Z6853 u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z166 u8 8),Z3750,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z964 91),(R (R (R Z4809 u8 8) u22 22) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6170,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2764,Z7050,Z2764,Z2764⟩⟩,⟨⟨Z463,(R Z3988 u8 8),Z463,Z463⟩,⟨(R u119 Z1194 119),(R Z5091 u22 22),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z1932 101),Z6355,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2998 u124 124),Z7245,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4324 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1384 91),(R (R Z5488 u22 22) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2162 110),(R Z6713 u68 68),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z3321,Z7522,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z4733 u8 8),Z811,Z811⟩,⟨Z1552,Z6045,Z1552,Z1552⟩,⟨(R u116 Z2571 116),Z6906,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z297,Z3792,Z297,Z297⟩,⟨(R Z1012 u52 52),(R Z4838 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1763,Z6222,Z1763,Z1763⟩,⟨(R u119 Z2852 119),Z7083,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z506,(R Z4026 u8 8),Z506,Z506⟩,⟨Z1235,(R Z5123 u120 120),Z1235,Z1235⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6452,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 Z3116 57),Z7310,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z682,(R Z4408 u120 120),Z682,Z682⟩,⟨(R u27 Z1401 27),Z5883,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R Z6737 u68 68),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,⟨Z3375,Z7688,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z866 65),(R Z4757 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),Z6067,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2615 u52 52) u55 55),Z6936,(R (R Z2615 u52 52) u55 55),(R (R Z2615 u52 52) u55 55)⟩⟩,⟨⟨Z352,Z3839,Z352,Z352⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z4894 u8 8) u120 120),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z1825,Z6261,Z1825,Z1825⟩,⟨(R u57 Z2924 57),Z7129,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5218 u22 22) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2061 u112 112) u120 120),Z6498,(R (R Z2061 u112 112) u120 120),(R (R Z2061 u112 112) u120 120)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7367,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z711,Z4480,Z711,Z711⟩,⟨Z1463,(R Z5960 u68 68),Z1463,Z1463⟩,⟨(R u110 Z2365 110),(R Z6767 u68 68),(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z922,(R Z4782 u8 8),Z922,Z922⟩,⟨Z1640,Z6114,Z1640,Z1640⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z6983,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨(R Z405 u68 68),Z3873,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1147,Z4980,Z1147,Z1147⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6311,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 Z2947 57),Z7193,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4224,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1354,(R Z5431 u22 22),Z1354,Z1354⟩,⟨(R (R Z2139 u44 44) u46 46),Z6539,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u110 Z3203 110),Z7441,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u47 Z739 47),Z4568,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1512,(R Z5984 u68 68),Z1512,Z1512⟩,⟨(R u47 Z2391 47),(R Z6797 u68 68),(R u47 Z2391 47),(R u47 Z2391 47)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z784,(R Z4682 u124 124),Z784,Z784⟩,⟨Z1540,Z6030,Z1540,Z1540⟩,⟨Z2547,Z6886,Z2547,Z2547⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3762,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z973 91),(R Z4813 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6186,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7057,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z472,(R Z4000 u8 8),Z472,Z472⟩,⟨Z1208,(R (R Z5098 u22 22) u120 120),Z1208,Z1208⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6362,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7257,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z665,(R (R Z4344 u22 22) u112 112),Z665,Z665⟩,⟨(R u91 Z1389 91),(R Z5591 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2194 u44 44),(R Z6717 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3327,Z7536,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z820,(R Z4737 u8 8),Z820,Z820⟩,⟨(R u27 Z1559 27),Z6053,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2578 116),Z6914,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3814,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u116 Z1022 116),(R Z4853 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1788,Z6234,Z1788,Z1788⟩,⟨(R (R u119 Z2856 119) u120 120),Z7087,(R (R u119 Z2856 119) u120 120),(R (R u119 Z2856 119) u120 120)⟩⟩,⟨⟨Z510,(R (R Z4035 u8 8) u120 120),Z510,Z510⟩,⟨Z1244,Z5139,Z1244,Z1244⟩,⟨(R u119 (R u101 Z1996 101) 119),Z6458,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u121 Z3136 121),Z7333,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z698,Z4432,Z698,Z698⟩,⟨(R u91 Z1421 91),Z5899,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2276,(R Z6745 u68 68),Z2276,Z2276⟩,⟨Z3382,Z7702,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z887,(R (R Z4764 u8 8) u120 120),Z887,Z887⟩,⟨Z1606,Z6071,Z1606,Z1606⟩,⟨(R u119 (R u116 Z2626 116) 119),Z6947,(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩⟩,⟨⟨Z387,Z3848,Z387,Z387⟩,⟨Z1135,Z4905,Z1135,Z1135⟩,⟨(R u116 Z1847 116),Z6282,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2931 121),Z7149,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z566,Z4140,Z566,Z566⟩,⟨Z1319,(R Z5313 u22 22),Z1319,Z1319⟩,⟨(R u57 Z2070 57),Z6503,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u128 (R u110 Z3187 110) 128),Z7401,(R u128 (R u110 Z3187 110) 128),(R u128 (R u110 Z3187 110) 128)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4500 u120 120),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1494 u85 85),(R Z5968 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u110 Z2376 110) u112 112),(R Z6771 u68 68),(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z928,(R Z4787 u8 8),Z928,Z928⟩,⟨Z1644,Z6123,Z1644,Z1644⟩,⟨(R u37 Z2708 37),Z6993,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3879,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1151 21),Z5061,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1892 101),Z6315,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2951 57),Z7205,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z619,Z4252,Z619,Z619⟩,⟨Z1358,(R Z5437 u22 22),Z1358,Z1358⟩,⟨(R u108 Z2145 108),Z6569,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u128 (R u119 Z3239 119) 128),Z7453,(R u128 (R u119 Z3239 119) 128),(R u128 (R u119 Z3239 119) 128)⟩⟩,⟨⟨Z752,Z4584,Z752,Z752⟩,⟨(R Z1522 u22 22),(R Z5990 u68 68),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u47 Z2401 47),(R Z6819 u68 68),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,Z4690,Z796,Z796⟩,⟨Z1544,Z6035,Z1544,Z1544⟩,⟨Z2560,Z6891,Z2560,Z2560⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3780,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z989,(R (R Z4822 u8 8) u120 120),Z989,Z989⟩,⟨(R Z1734 u38 38),Z6191,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2802 u120 120),Z7065,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z481,(R Z4007 u8 8),Z481,Z481⟩,⟨(R (R Z1224 u8 8) u22 22),Z5102,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6369,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7295,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z670,(R (R Z4355 u22 22) u120 120),Z670,Z670⟩,⟨(R u91 Z1393 91),(R Z5633 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2211,(R Z6722 u68 68),Z2211,Z2211⟩,⟨Z3351,Z7635,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3599,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z828 u112 112),(R Z4745 u8 8),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u27 Z1570 27),Z6058,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2582 116),Z6921,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z333,Z3826,Z333,Z333⟩,⟨(R u116 Z1033 116),(R Z4858 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1812,Z6240,Z1812,Z1812⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),Z7109,(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4048 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1252 u120 120),Z5146,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2028,Z6463,Z2028,Z2028⟩,⟨(R u121 Z3143 121),Z7343,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z703,Z4448,Z703,Z703⟩,⟨(R u91 Z1426 91),Z5943,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2294 37),(R Z6752 u68 68),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3388,Z7745,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R Z905 u22 22),(R (R Z4769 u8 8) u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1623,Z6102,Z1623,Z1623⟩,⟨(R u119 Z2639 119),Z6951,(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨Z394,Z3859,Z394,Z394⟩,⟨Z1139,Z4911,Z1139,Z1139⟩,⟨(R u108 Z1855 108),Z6301,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2936 121),Z7177,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z579,Z4152,Z579,Z579⟩,⟨Z1329,Z5340,Z1329,Z1329⟩,⟨(R u121 Z2093 121),Z6523,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u128 Z3195 128),Z7423,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z724,(R Z4528 u112 112),Z724,Z724⟩,⟨(R Z1499 u85 85),(R Z5972 u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u110 Z2380 110),(R Z6782 u68 68),(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3441⟩⟩,⟨⟨⟨Z149,Z3692,Z149,Z149⟩,⟨Z933,(R (R Z4795 u8 8) u120 120),Z933,Z933⟩,⟨(R u128 Z1648 128),Z6130,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7013,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1162 21),Z5074,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1896 101),Z6319,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2956 57),Z7227,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z628,Z4276,Z628,Z628⟩,⟨(R u27 Z1372 27),(R (R Z5447 u22 22) u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6589,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),Z7502,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨Z761,(R Z4624 u112 112),Z761,Z761⟩,⟨Z1527,(R Z5994 u68 68),Z1527,Z1527⟩,⟨(R u47 Z2444 47),(R Z6829 u68 68),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z803 u8 8),(R (R Z4712 u120 120) u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1548,Z6041,Z1548,Z1548⟩,⟨(R Z2565 u52 52),Z6901,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z287,Z3786,Z287,Z287⟩,⟨Z1001,(R Z4828 u8 8),Z1001,Z1001⟩,⟨Z1759,Z6201,Z1759,Z1759⟩,⟨(R u119 Z2843 119),Z7072,(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨Z485,(R Z4016 u8 8),Z485,Z485⟩,⟨Z1229,Z5115,Z1229,Z1229⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6390,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z3105,Z7299,Z3105,Z3105⟩⟩,⟨⟨Z674,(R Z4368 u22 22),Z674,Z674⟩,⟨(R u27 Z1397 27),(R Z5736 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),(R Z6732 u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3357,Z7649,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4752 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1585 91),Z6063,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,Z6929,Z2586,Z2586⟩⟩,⟨⟨Z347,Z3832,Z347,Z347⟩,⟨(R u21 Z1057 21),(R (R Z4865 u8 8) u124 124),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1817,Z6252,Z1817,Z1817⟩,⟨(R u57 Z2917 57),Z7119,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4096 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5209 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6493,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z3158,Z7353,Z3158,Z3158⟩⟩,⟨⟨(R u110 Z707 110),Z4464,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u21 Z1449 21),(R Z5956 u68 68),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6756 u68 68),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z910,(R Z4773 u8 8),Z910,Z910⟩,⟨(R Z1631 u64 64),Z6107,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2689 116),Z6973,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z401 u68 68),Z3863,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R Z1143 u85 85),(R Z4954 u22 22),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1878 37),Z6306,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2943 121),Z7188,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4176 u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1345,(R (R Z5400 u112 112) u124 124),Z1345,Z1345⟩,⟨Z2112,Z6535,Z2112,Z2112⟩,⟨(R u128 Z3199 128),Z7431,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z729,(R Z4544 u124 124),Z729,Z729⟩,⟨Z1504,(R Z5976 u68 68),Z1504,Z1504⟩,⟨(R u47 Z2387 47),(R Z6790 u68 68),(R u47 Z2387 47),(R u47 Z2387 47)⟩,Z3447⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3708,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z941 27),(R (R Z4802 u8 8) u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1652 128),Z6138,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7042,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3982 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,Z5086,Z1182,Z1182⟩,⟨(R u101 Z1901 101),Z6339,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2979 121),Z7235,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4316 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1380 91),(R (R Z5457 u22 22) u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2158 108),Z6617,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),Z7512,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4652 u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1531,(R Z5998 u68 68),Z1531,Z1531⟩,⟨(R u57 Z2493 57),(R Z6839 u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z778,(R Z4672 u112 112),Z778,Z778⟩,⟨Z1537,(R Z6019 u68 68),Z1537,Z1537⟩,⟨(R u121 Z2529 121),(R Z6860 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z167 u8 8),Z3752,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z967 91),(R (R (R Z4810 u8 8) u22 22) u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6172,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7053,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z466,(R (R Z3992 u8 8) u22 22),Z466,Z466⟩,⟨(R Z1195 u85 85),(R Z5092 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6356,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2999,Z7248,Z2999,Z2999⟩⟩,⟨⟨Z645,(R Z4328 u22 22),Z645,Z645⟩,⟨(R u91 Z1385 91),(R (R (R Z5490 u22 22) u112 112) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2170,(R Z6714 u68 68),Z2170,Z2170⟩,⟨Z3322,Z7523,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z814,(R Z4734 u8 8),Z814,Z814⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨Z2573,Z6907,Z2573,Z2573⟩⟩,⟨⟨Z298,Z3810,Z298,Z298⟩,⟨(R Z1014 u52 52),(R (R Z4842 u8 8) u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z6223,Z1765,Z1765⟩,⟨(R (R u119 Z2853 119) u120 120),Z7084,(R (R u119 Z2853 119) u120 120),(R (R u119 Z2853 119) u120 120)⟩⟩,⟨⟨Z507,(R Z4028 u8 8),Z507,Z507⟩,⟨Z1238,Z5127,Z1238,Z1238⟩,⟨(R u101 Z1985 101),Z6454,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z3118 57),Z7312,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z683,Z4423,Z683,Z683⟩,⟨(R u27 Z1402 27),Z5887,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2273 108) u124 124),(R Z6738 u68 68),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨Z3376,Z7689,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z878 u85 85),(R Z4758 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1596 91),Z6068,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2616 u52 52) u55 55),Z6937,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨Z381,Z3840,Z381,Z381⟩,⟨Z1132,(R (R (R Z4898 u8 8) u120 120) u124 124),Z1132,Z1132⟩,⟨Z1831,Z6262,Z1831,Z1831⟩,⟨(R u57 Z2928 57),Z7134,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4123,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5220 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2062 u112 112) u120 120),Z6500,(R (R Z2062 u112 112) u120 120),(R (R Z2062 u112 112) u120 120)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7374,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u110 Z712 110),Z4490,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u21 Z1467 21),(R Z5962 u68 68),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u110 Z2372 110),(R Z6768 u68 68),(R u110 Z2372 110),(R u110 Z2372 110)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z924,(R (R Z4784 u8 8) u22 22),Z924,Z924⟩,⟨(R u128 Z1641 128),Z6116,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z6984,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1148,Z5003,Z1148,Z1148⟩,⟨(R u101 Z1889 101),Z6312,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2948 57),Z7194,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4228 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1355,(R Z5432 u22 22),Z1355,Z1355⟩,⟨(R (R Z2140 u44 44) u46 46),Z6540,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u110 Z3204 110),Z7444,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u47 Z742 47),Z4572,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1513,(R Z5986 u68 68),Z1513,Z1513⟩,⟨(R u47 Z2392 47),(R Z6798 u68 68),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z787,(R Z4684 u124 124),Z787,Z787⟩,⟨Z1541,Z6031,Z1541,Z1541⟩,⟨Z2551,Z6887,Z2551,Z2551⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R u91 Z977 91),(R Z4814 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6188,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2797,Z7058,Z2797,Z2797⟩⟩,⟨⟨Z475,(R Z4002 u8 8),Z475,Z475⟩,⟨Z1210,(R (R Z5099 u22 22) u124 124),Z1210,Z1210⟩,⟨(R u101 Z1937 101),Z6363,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7262,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z666,(R Z4346 u22 22),Z666,Z666⟩,⟨(R u91 Z1390 91),Z5592,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2198 108),(R Z6719 u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3337,Z7543,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z825 u112 112),(R Z4738 u8 8),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u27 Z1564 27),Z6054,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2579 116),Z6917,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3816,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1026,(R (R Z4855 u8 8) u120 120),Z1026,Z1026⟩,⟨Z1789,Z6235,Z1789,Z1789⟩,⟨(R (R u119 Z2857 119) u120 120),Z7092,(R (R u119 Z2857 119) u120 120),(R (R u119 Z2857 119) u120 120)⟩⟩,⟨⟨Z511,(R (R Z4036 u8 8) u120 120),Z511,Z511⟩,⟨(R Z1249 u120 120),(R Z5141 u112 112),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1997 101),Z6460,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3137 121),Z7334,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z699,Z4436,Z699,Z699⟩,⟨(R u91 Z1422 91),Z5907,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R Z6748 u68 68),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨Z3384,Z7709,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z892,(R Z4766 u8 8),Z892,Z892⟩,⟨Z1609,Z6072,Z1609,Z1609⟩,⟨(R u119 (R u116 Z2627 116) 119),Z6948,(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩⟩,⟨⟨Z388,Z3849,Z388,Z388⟩,⟨Z1136,(R Z4906 u22 22),Z1136,Z1136⟩,⟨(R u108 Z1849 108),Z6284,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2932 121),Z7173,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z567,Z4144,Z567,Z567⟩,⟨Z1321,(R Z5316 u22 22),Z1321,Z1321⟩,⟨(R u57 Z2074 57),Z6504,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u128 Z3188 128),Z7402,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4504 u124 124),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1495 u85 85),(R Z5969 u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u110 Z2377 110) u112 112),(R Z6776 u68 68),(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z930,(R Z4788 u8 8),Z930,Z930⟩,⟨(R u128 Z1645 128),Z6124,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6998,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1154,Z5065,Z1154,Z1154⟩,⟨(R u101 Z1893 101),Z6316,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2953 57),Z7206,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z621,(R Z4256 u22 22),Z621,Z621⟩,⟨(R u27 Z1364 27),(R (R Z5439 u22 22) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2147 108),Z6570,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u128 Z3241 128),Z7458,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z753,Z4588,Z753,Z753⟩,⟨(R Z1524 u22 22),(R Z5991 u68 68),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u47 Z2404 47),(R Z6820 u68 68),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z798 u8 8),(R Z4696 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1545,Z6036,Z1545,Z1545⟩,⟨Z2561,Z6892,Z2561,Z2561⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3782,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z992,(R (R Z4823 u8 8) u124 124),Z992,Z992⟩,⟨(R Z1735 u38 38),Z6194,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2803 u120 120),Z7068,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z482,(R Z4008 u8 8),Z482,Z482⟩,⟨(R (R Z1225 u8 8) u22 22),Z5105,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1941 101),Z6370,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7296,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z671,(R (R Z4356 u22 22) u120 120),Z671,Z671⟩,⟨Z1394,(R Z5636 u112 112),Z1394,Z1394⟩,⟨(R Z2222 u111 111),(R Z6723 u68 68),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3352,Z7640,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3601,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z829 u112 112),(R (R Z4747 u8 8) u120 120),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u27 Z1571 27),Z6060,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2583 116),Z6922,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨(R Z1036 u68 68),(R (R Z4861 u8 8) u112 112),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1813,Z6246,Z1813,Z1813⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),Z7110,(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4064 u22 22),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1253 u120 120),(R Z5154 u124 124),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6464,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z3144 121),Z7344,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u110 Z704 110),Z4452,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u91 Z1428 91),(R Z5953 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2296 37),(R Z6753 u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3390,Z7773,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z906 u22 22),(R Z4770 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1627,Z6104,Z1627,Z1627⟩,⟨(R u116 Z2676 116),Z6956,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z395,Z3860,Z395,Z395⟩,⟨Z1140,(R Z4937 u22 22),Z1140,Z1140⟩,⟨(R u116 Z1856 116),Z6302,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2938 121),Z7178,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z582,(R Z4164 u112 112),Z582,Z582⟩,⟨Z1330,Z5341,Z1330,Z1330⟩,⟨(R u121 Z2096 121),Z6524,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u128 (R u110 Z3196 110) 128),Z7424,(R u128 (R u110 Z3196 110) 128),(R u128 (R u110 Z3196 110) 128)⟩⟩,⟨⟨Z726,Z4530,Z726,Z726⟩,⟨Z1500,(R Z5973 u68 68),Z1500,Z1500⟩,⟨(R (R u110 Z2381 110) u112 112),(R Z6783 u68 68),(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,Z3443⟩⟩,⟨⟨⟨Z150,Z3694,Z150,Z150⟩,⟨Z934,(R (R Z4799 u8 8) u22 22),Z934,Z934⟩,⟨Z1649,Z6131,Z1649,Z1649⟩,⟨(R u101 Z2732 101),Z7037,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3976 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1173 u55 55),Z5076,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1897 101),Z6320,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2972,Z7228,Z2972,Z2972⟩⟩,⟨⟨Z630,Z4290,Z630,Z630⟩,⟨(R u27 Z1377 27),(R Z5448 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6590,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7503,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨Z764,Z4626,Z764,Z764⟩,⟨Z1528,(R Z5995 u68 68),Z1528,Z1528⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R Z6830 u68 68),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z805,(R Z4716 u120 120),Z805,Z805⟩,⟨Z1549,Z6042,Z1549,Z1549⟩,⟨(R Z2567 u52 52),Z6902,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z294,Z3787,Z294,Z294⟩,⟨Z1003,(R (R Z4831 u8 8) u112 112),Z1003,Z1003⟩,⟨Z1760,Z6202,Z1760,Z1760⟩,⟨(R u119 Z2847 119),Z7073,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨Z497,(R Z4020 u8 8),Z497,Z497⟩,⟨Z1230,Z5116,Z1230,Z1230⟩,⟨(R u37 Z1962 37),Z6449,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z3106 57),Z7304,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z676,Z4372,Z676,Z676⟩,⟨(R u27 Z1398 27),(R Z5874 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2264 108),(R Z6733 u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3359,Z7652,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4753 u8 8) u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1586 91),Z6064,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z6932,Z2587,Z2587⟩⟩,⟨⟨Z348,Z3833,Z348,Z348⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R (R Z4885 u8 8) u112 112) u120 120),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨(R u57 Z2918 57),Z7120,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4098,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5210 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2058 u112 112) u120 120),Z6494,(R (R Z2058 u112 112) u120 120),(R (R Z2058 u112 112) u120 120)⟩,⟨Z3167,Z7354,Z3167,Z3167⟩⟩,⟨⟨Z708,Z4470,Z708,Z708⟩,⟨(R u21 Z1455 21),(R Z5957 u68 68),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2320 101),(R Z6761 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3652,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z914,(R (R Z4777 u8 8) u112 112),Z914,Z914⟩,⟨(R Z1632 u64 64),Z6108,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z6974,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨(R Z402 u68 68),Z3864,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R Z1144 u85 85),(R Z4956 u22 22),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1879 37),Z6308,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2944 121),Z7190,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4184,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1347,(R Z5419 u22 22),Z1347,Z1347⟩,⟨Z2117,Z6536,Z2117,Z2117⟩,⟨(R u128 (R u110 Z3200 110) 128),Z7434,(R u128 (R u110 Z3200 110) 128),(R u128 (R u110 Z3200 110) 128)⟩⟩,⟨⟨(R u47 Z731 47),Z4548,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1506,(R Z5981 u68 68),Z1506,Z1506⟩,⟨(R u47 Z2388 47),(R Z6794 u68 68),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3449⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3712,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z945 27),(R (R Z4803 u8 8) u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,Z6140,Z1653,Z1653⟩,⟨Z2753,Z7043,Z2753,Z2753⟩⟩,⟨⟨Z455,(R Z3983 u8 8),Z455,Z455⟩,⟨(R u119 Z1183 119),(R Z5088 u22 22),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z1902 101),Z6340,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2980 121),Z7238,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4320 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1381 91),(R Z5467 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2159 108),Z6618,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),Z7513,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨(R Z774 u111 111),(R (R Z4659 u112 112) u120 120),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1533,(R Z5999 u68 68),Z1533,Z1533⟩,⟨(R u57 Z2497 57),(R Z6840 u68 68),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46758 ok46758)
