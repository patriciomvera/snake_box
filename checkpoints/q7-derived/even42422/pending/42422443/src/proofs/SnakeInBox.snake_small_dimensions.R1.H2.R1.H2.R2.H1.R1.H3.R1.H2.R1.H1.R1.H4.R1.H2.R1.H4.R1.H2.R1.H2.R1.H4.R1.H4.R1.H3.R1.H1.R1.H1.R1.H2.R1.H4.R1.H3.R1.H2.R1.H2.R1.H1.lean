import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s35553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002353) (lf 8781641067768174051376) (lf 57349)) (node (lf 96768366002312) (lf 837768496066019380) (lf 96768366002312) (lf 96768366002312)) (node (lf 1035945575462789254) (lf 6862999537914772619308) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 6912794663) (lf 6936642379230459625480) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155211) (lf 3195179) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795126824) (lf 1080987063388209219) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16040845519) (lf 8855473093253559795784) (lf 16040845519) (lf 16040845519)) (node (lf 9298226494919463764140) (lf 936830095749414932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 125356405981236) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 108863664783430) (lf 16711868617) (lf 16711868617)) (node (lf 2007219) (lf 6936768483318561112078) (lf 2007219) (lf 2007219))) (node (node (lf 10551960982613777399830) (lf 864774700667502616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 8264916056523206393896) (lf 4362592303) (lf 4362592303)) (node (lf 69825364451359) (lf 891816092325429308) (lf 69825364451359) (lf 69825364451359)) (node (lf 68726792364093) (lf 8781587009179482718228) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335443) (lf 3227907) (lf 8707800054874742849596) (lf 1335443)) (node (lf 499757) (lf 1008908580441292858) (lf 499757) (lf 499757)) (node (lf 1646729) (lf 9150620983040286703660) (lf 1646729) (lf 1646729)) (node (lf 8121016361) (lf 7305703361494888349704) (lf 8121016361) (lf 8121016361))) (node (node (lf 9961593105864873598982) (lf 3408183) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1080969475564880040) (lf 1135039056821846128) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1008921229322191048) (lf 8855473108646722584676) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9372026984762366017742) (lf 891809492638416944) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253513) (lf 3309935) (lf 1253513) (lf 1253513)) (node (lf 105016045559963) (lf 123158724870216) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867253129368) (lf 135805659086958) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980582645) (lf 8117459183229922230286) (lf 16980582645) (lf 16980582645))) (node (node (lf 12953313437) (lf 1080949679992627228) (lf 12953313437) (lf 12953313437)) (node (lf 17114325167) (lf 9371729708147047514152) (lf 17114325167) (lf 17114325167)) (node (lf 9371950412022486253726) (lf 1112510067527876678) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131228) (lf 8707655920994969059354) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 8781587036667273412678) (lf 4764803079)) (node (lf 1062952877965025420) (lf 1144019867797536832) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 7084387492795500675124) (lf 1925339) (lf 1925339)) (node (lf 1925227) (lf 8191246156226359771144) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3293511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 98967321215016) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879316) (lf 806225706286743560) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856716849) (lf 999907978323411014) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043618172539944263818) (lf 3408255) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064438813) (lf 139654889193596) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 1153019920428040206) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 8781713106670514438158) (lf 2023655) (lf 2023655))) (node (node (lf 6778429481) (lf 864783496760524840) (lf 6778429481) (lf 6778429481)) (node (lf 141300197728433) (lf 9150449844055423057960) (lf 141300197728433) (lf 141300197728433)) (node (lf 17248821471) (lf 1062970470351863900) (lf 17248821471) (lf 17248821471)) (node (lf 141304358756543) (lf 8117504225823265783834) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 22541666164743) (lf 3162395) (lf 8781650092559614853200) (lf 22541666164743)) (node (lf 105015240155279) (lf 1026937272601968724) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376005711) (lf 8855446067257749012544) (lf 6376005711) (lf 6376005711)) (node (lf 13429734148749317144620) (lf 8781713103371979554824) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466519) (lf 123156845821996) (lf 1466519) (lf 1466519)) (node (lf 52232641470535) (lf 78074721230862) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507191877809) (lf 1071986463082397804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684861589) (lf 12885450816) (lf 12684861589) (lf 12684861589)) (node (lf 106115557138589) (lf 7084324429206577840156) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218709) (lf 999897533902471194) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599019) (lf 7305757411287486660628) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745419399) (lf 1035922481624170540) (lf 11745419399) (lf 11745419399)) (node (lf 125358017413252) (lf 8855464068462118993960) (lf 125358017413252) (lf 125358017413252)) (node (lf 1053968771944571042) (lf 999876092217769992) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023808577) (lf 8707709976285125509168) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 548871) (lf 141304224751857) (lf 9445732861622180626480) (lf 548871)) (node (lf 3959808045) (lf 1008905281906409524) (lf 3959808045) (lf 3959808045)) (node (lf 44535120453641) (lf 9297969755648862617644) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 8191020976244990836744) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918820095354028164) (lf 3326251) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132503030849709) (lf 1144037459983581280) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 9372026963314640552008) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 1071938084570775572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261021641035644936) (lf 3228009) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711622837) (lf 109963645616186) (lf 16711622837) (lf 16711622837)) (node (lf 16711950549) (lf 114361222922320) (lf 16711950549) (lf 16711950549)) (node (lf 2056419) (lf 8191147080333092323342) (lf 2056419) (lf 2056419))) (node (node (lf 12819095707) (lf 1008889888743620632) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 9297933724652820332584) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424395685918) (lf 936852084572684348) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139105067180253) (lf 8781641052375011262484) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 73733) (lf 3326211) (lf 8707854098070271393852) (lf 73733)) (node (lf 7315267629) (lf 1135009370007896122) (lf 7315267629) (lf 7315267629)) (node (lf 876623) (lf 9372026947921477763116) (lf 876623) (lf 876623)) (node (lf 7584129065) (lf 8707655911099364409352) (lf 7584129065) (lf 7584129065))) (node (node (lf 927837191354310794) (lf 3178813) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 483379) (lf 1135043454868357240) (lf 483379) (lf 483379)) (node (lf 1080987069898653896) (lf 9372026979807314968678) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762097385646) (lf 1062946278478807088) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437539397651) (lf 3424627) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004373065261234) (lf 126458870415456) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869851) (lf 806225706689396750) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 9445624756539425865742) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953297049) (lf 774706006654812190) (lf 12953297049) (lf 12953297049)) (node (lf 35738222010417) (lf 8264952085320225423400) (lf 35738222010417) (lf 35738222010417)) (node (lf 70925010329681) (lf 1112519963132674118) (lf 70925010329681) (lf 70925010329681)) (node (lf 9335178535360133824700) (lf 7674692296060883664922) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764917767) (lf 3326223) (lf 8781641079862801956934) (lf 4764917767)) (node (lf 3288719375) (lf 1008916277022687304) (lf 3288719375) (lf 3288719375)) (node (lf 1712333) (lf 8265006135112823734324) (lf 1712333) (lf 1712333)) (node (lf 909419) (lf 8117504215927661133832) (lf 909419) (lf 909419))) (node (node (lf 29139004465171) (lf 3539273) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098979476296319124) (lf 116559507521576) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832804051) (lf 1112485874110955528) (lf 14832804051) (lf 14832804051)) (node (lf 70926084186193) (lf 990906276626792528) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 33537051025429) (lf 10201686040) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311925) (lf 8855220865286147522584) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555767837) (lf 891811142442729492) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034745) (lf 7674539170375017906196) (lf 8658034745) (lf 8658034745))) (node (node (lf 1315106069726691332) (lf 1026913083346157608) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 17248559289) (lf 8412616109902717845544) (lf 17248559289) (lf 17248559289)) (node (lf 15101305041) (lf 1071986465699643500) (lf 15101305041) (lf 15101305041)) (node (lf 9445881521099734106334) (lf 9445669799132769419290) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205152082650513412) (lf 3293467) (lf 8707863122861712195676) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 1135023663659057236) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 8855473088855513284672) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091627) (lf 846754804666957838) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230218758660702340) (lf 3178845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1368215) (lf 139649520484396) (lf 1368215) (lf 1368215)) (node (lf 14430134471) (lf 98416223944724) (lf 14430134471) (lf 14430134471)) (node (lf 141303419117745) (lf 6493920524759159963662) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14832607389) (lf 15033524320) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472861) (lf 7084360458003596869660) (lf 139101174472861) (lf 139101174472861)) (node (lf 8265136760400524181660) (lf 846775148047990832) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816731) (lf 8707709960891962720276) (lf 17114816731) (lf 17114816731))) (node (node (lf 1384489) (lf 810743599766863918) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 9150620980841263448104) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693667) (lf 5460875831733246869512) (lf 7315693667) (lf 7315693667)) (node (lf 70926889590897) (lf 8117459201921619902512) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1138821) (lf 141303419248833) (lf 7674737350748855124028) (lf 1138821)) (node (lf 163834346455084) (lf 1116991672963498036) (lf 163834346455084) (lf 163834346455084)) (node (lf 14027399367) (lf 8486403088396713525292) (lf 14027399367) (lf 14027399367)) (node (lf 7584145509) (lf 6936669400828223897608) (lf 7584145509) (lf 7584145509))) (node (node (lf 1171471) (lf 3244337) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 1117018061242564708) (lf 106114751766697) (lf 106114751766697)) (node (lf 12396716473473078771784) (lf 8855464099248444571744) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 110621361578709332299202606) (lf 891797398010511386) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1261038683667202056) (lf 3244397) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416524441) (lf 109964048269376) (lf 12416524441) (lf 12416524441)) (node (lf 16711950537) (lf 120958292688988) (lf 16711950537) (lf 16711950537)) (node (lf 1728691) (lf 7305757407988951777294) (lf 1728691) (lf 1728691))) (node (node (lf 12819095695) (lf 1116976279800709144) (lf 12819095695) (lf 12819095695)) (node (lf 12953575611) (lf 7084333443002902364200) (lf 12953575611) (lf 12953575611)) (node (lf 140202699612319) (lf 999902483382517820) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719069) (lf 9445732846229017837588) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1122437) (lf 3547567) (lf 8781650081564498575420) (lf 1122437)) (node (lf 130304812916909) (lf 954868683447631936) (lf 130304812916909) (lf 130304812916909)) (node (lf 1486246157188972610) (lf 8855301942174068244526) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8121098313) (lf 7674692286165279014920) (lf 8121098313) (lf 8121098313))) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 109961363914776) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 9372081032898448162936) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202605) (lf 936852085981970492) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10404369013426501156891) (lf 3506553) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (node (lf 16846135515) (lf 846775145766289422) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 8781587005880947834894) (lf 16443547829) (lf 16443547829))) (node (node (lf 123155906789528) (lf 1008893184392585246) (lf 123155906789528) (lf 123155906789528)) (node (lf 11806492703664705601592) (lf 9371756729744811786280) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123710025212113) (lf 999913478498795600) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634747966) (lf 8781496940485470027802) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 9445732873716808532038) (lf 13355786375)) (node (lf 61026184060943) (lf 1080973871060746312) (lf 61026184060943) (lf 61026184060943)) (node (lf 1810637) (lf 8855473082258443518004) (lf 1810637) (lf 1810637)) (node (lf 15906726115) (lf 9445669789237164769288) (lf 15906726115) (lf 15906726115))) (node (node (lf 46731190542357) (lf 3260747) (lf 46731190542357) (lf 46731190542357)) (node (lf 516119) (lf 131952670539816) (lf 516119) (lf 516119)) (node (lf 14832803989) (lf 891811141637423112) (lf 14832803989) (lf 14832803989)) (node (lf 8657969201) (lf 1153035863212425296) (lf 8657969201) (lf 8657969201))) (node (node (lf 10537361557) (lf 11274838056) (lf 10537361557) (lf 10537361557)) (node (lf 95507501207548606221221916) (lf 7822176177757792567324) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12839366271999406669852) (lf 990873289868673044) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018041) (lf 6936768486617095995412) (lf 17249018041) (lf 17249018041))) (node (node (lf 3154452519) (lf 1134999474403246120) (lf 3154452519) (lf 3154452519)) (node (lf 680003) (lf 8265096200508301541416) (lf 680003) (lf 680003)) (node (lf 2105569) (lf 639588122027474952) (lf 2105569) (lf 2105569)) (node (lf 9408965512754617893054) (lf 8781650062872800903194) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 92919001325703) (lf 3490079) (lf 9445804943405474496604) (lf 92919001325703)) (node (lf 1071961176731410574) (lf 1035945571368353878) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 9298276011418640646208) (lf 7449731087) (lf 7449731087)) (node (lf 132507057823917) (lf 999877191997833230) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 3293533) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 126455514972206) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 98418102992944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445818464107209818288) (lf 8707529813608332689422) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 121508719730829) (lf 16107266160) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 8855193846986918133790) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976408625308) (lf 936847140595564592) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9372081034554964132026) (lf 8117459186528457113620) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3825541129) (lf 1008901983371526190) (lf 3825541129) (lf 3825541129)) (node (lf 98531217785703672605851654) (lf 9298239969427482083368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 7305550239107557474312) (lf 7852630117) (lf 7852630117)) (node (lf 70926889525313) (lf 9445624775231123537968) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 8781541995173441486908) (lf 1204359)) (node (lf 1417261) (lf 1144013269854871604) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 8855446056262632734764) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121098343) (lf 8191047997842755108872) (lf 8121098343) (lf 8121098343))) (node (node (lf 1215997190170861574) (lf 3391797) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 864788446912544936) (lf 1117019160754192486) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12396716473473078771784) (lf 9372026976508780085344) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735727) (lf 1062934183850901530) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416393365) (lf 3162479) (lf 12416393365) (lf 12416393365)) (node (lf 4094124059) (lf 136352327729216) (lf 4094124059) (lf 4094124059)) (node (lf 1117015867253227720) (lf 135804585345118) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389566565) (lf 8707709957593427836942) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592731) (lf 774704907143184412) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 8412499016312405999656) (lf 12819325103) (lf 12819325103)) (node (lf 8265145767599913156766) (lf 1153024870713393212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224522429) (lf 7305703371390492999706) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1105927) (lf 3227913) (lf 9445804925813288452156) (lf 1105927)) (node (lf 129754989985965) (lf 1035933476740448320) (lf 129754989985965) (lf 129754989985965)) (node (lf 1679499) (lf 8855446057362144362542) (lf 1679499) (lf 1679499)) (node (lf 13282196226605658701896) (lf 8781496930589865377800) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 4094074901) (lf 109961632350236) (lf 4094074901) (lf 4094074901)) (node (lf 14698569875) (lf 76974941724680) (lf 14698569875) (lf 14698569875)) (node (lf 7584211025) (lf 1071960074803331132) (lf 7584211025) (lf 7584211025))) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 138554572243056) (lf 68723839311931) (lf 68723839311931)) (node (lf 14967070875) (lf 1112503466699915278) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 8781641049076476379150) (lf 974951) (lf 974951))) (node (node (lf 123158188490904) (lf 774711504212951080) (lf 123158188490904) (lf 123158188490904)) (node (lf 141300197744817) (lf 9297996775047603634216) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821471) (lf 1071971072536854608) (lf 17248821471) (lf 17248821471)) (node (lf 141304358985951) (lf 8191246166121964421146) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 8707854109065387671632) (lf 13355901063)) (node (lf 7449468943) (lf 1144024265844047944) (lf 7449468943) (lf 7449468943)) (node (lf 14832738445) (lf 8855301948771138011194) (lf 14832738445) (lf 14832738445)) (node (lf 1126030764565946594) (lf 9445723832432693313544) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 83418980732527781374738436) (lf 3211601) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515687) (lf 98967589650476) (lf 1515687) (lf 1515687)) (node (lf 16443482325) (lf 1062947927477813256) (lf 16443482325) (lf 16443482325)) (node (lf 132507192107217) (lf 1153042460282191964) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86322065875085) (lf 12080734260) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472891) (lf 9297915703657241051164) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492374438441811996) (lf 846775146571595802) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615675) (lf 8191147083631627206676) (lf 8389615675) (lf 8389615675))) (node (node (lf 11342766215) (lf 864785695783780396) (lf 11342766215) (lf 11342766215)) (node (lf 15369674953) (lf 9150593959243499175976) (lf 15369674953) (lf 15369674953)) (node (lf 15369789603) (lf 846753704886894600) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841377) (lf 7305757426680649449520) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 900812293645844612) (lf 3260709) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622121) (lf 1144031962425442390) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448463) (lf 8855446071655795523656) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007368016167116) (lf 693635715870965780) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429642899) (lf 3277151) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 102266661453876) (lf 4362543145) (lf 4362543145)) (node (lf 14430150809) (lf 103366106644540) (lf 14430150809) (lf 14430150809)) (node (lf 111830139851395718072385586) (lf 7305604285601620901902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52231030431771) (lf 16912449603) (lf 52231030431771) (lf 52231030431771)) (node (lf 9298023808194401632412) (lf 6641602578033813061672) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825498701911) (lf 1062947930162167856) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 9445624759837960749076) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 97318121824393) (lf 1116988374428614702) (lf 97318121824393) (lf 97318121824393)) (node (lf 127007083520135) (lf 7379481350381815316524) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892455) (lf 8707502788712033533960) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 8781587024572645507120) (lf 70926620958785) (lf 70926620958785)))))) (node (node (node (node (node (lf 155653) (lf 141304359002337) (lf 9445723854422925869104) (lf 155653)) (node (lf 101166412513416) (lf 864790093830291508) (lf 101166412513416) (lf 101166412513416)) (node (lf 1035945575865442438) (lf 7084360466799689891884) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526599) (lf 7305577260705321746440) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171595) (lf 3244331) (lf 1171595) (lf 1171595)) (node (lf 11216124835161333678124) (lf 1117015862219309152) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966972559) (lf 9150620998433449492552) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007367613317292) (lf 990873291277959188) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 131953475846196) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 108861047365702) (lf 14430052505) (lf 14430052505)) (node (lf 2056439) (lf 7305703364793423233038) (lf 2056439) (lf 2056439))) (node (node (lf 10551960982613777367054) (lf 900803497686532120) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592287) (lf 8486276985408123666472) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664186958) (lf 1112497972228702268) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419772) (lf 9445669795834234535956) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 729663413244969092) (lf 3260675) (lf 8781587031169715273788) (lf 729663413244969092)) (node (lf 892973) (lf 1035930178205564986) (lf 892973) (lf 892973)) (node (lf 14027399305) (lf 9371981911925203976236) (lf 14027399305) (lf 14027399305)) (node (lf 6912811049) (lf 7674638242969750470664) (lf 6912811049) (lf 6912811049))) (node (node (lf 783713206178758790) (lf 3424567) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564863656) (lf 1135039055815114819) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080978823360118984) (lf 9150621013826612281444) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762366017710) (lf 936845488912203824) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1515673) (lf 3342703) (lf 1515673) (lf 1515673)) (node (lf 138001528627387) (lf 126457259802696) (lf 138001528627387) (lf 138001528627387)) (node (lf 1117015867118911640) (lf 140746884644915) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114405) (lf 8191246159524894654478) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100797085) (lf 1116978478823964700) (lf 15100797085) (lf 15100797085)) (node (lf 17114325151) (lf 6862999535715749363752) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1062958375723958342) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 8781442897289941483546) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 9445669823322025230406) (lf 1543626759)) (node (lf 1433647) (lf 1144019866924638272) (lf 1433647) (lf 1433647)) (node (lf 1794187) (lf 8264979113515059462196) (lf 1794187) (lf 1794187)) (node (lf 7449976939) (lf 8707754990291166740488) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (node (lf 846777897163571348) (lf 102265856147496) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832804051) (lf 666607519627640840) (lf 14832804051) (lf 14832804051)) (node (lf 8657969261) (lf 1062958373106712646) (lf 8657969261) (lf 8657969261))) (node (node (lf 8043618171440365453450) (lf 3441023) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 6346436649659320827928) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 806229005626982420) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023639) (lf 9445795893325266255886) (lf 2023639) (lf 2023639))) (node (node (lf 6778429485) (lf 900812289283219496) (lf 6778429485) (lf 6778429485)) (node (lf 17248559293) (lf 9371810772940340330536) (lf 17248559293) (lf 17248559293)) (node (lf 15101305041) (lf 1071977669606621276) (lf 15101305041) (lf 15101305041)) (node (lf 140204578824415) (lf 8191291202118238208026) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40134926082057) (lf 3195163) (lf 8781713142954398154832) (lf 40134926082057)) (node (lf 131404458762415) (lf 1035944471856726100) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 9150593972437638709312) (lf 7449747535) (lf 7449747535)) (node (lf 13429788193594314407980) (lf 666610819571810318) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564839) (lf 125355869110316) (lf 1564839) (lf 1564839)) (node (lf 12618104422856248672278) (lf 98415821291534) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347153) (lf 1153051256375214188) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832345237) (lf 13422911560) (lf 14832345237) (lf 14832345237)) (node (lf 139101174472885) (lf 9297933718055750565916) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053717661) (lf 1062947928685772826) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 7674692292762348781588) (lf 16980599003) (lf 16980599003))) (node (node (lf 15503581351) (lf 1080958477897957420) (lf 15503581351) (lf 15503581351)) (node (lf 125358554284164) (lf 9150611973642008690728) (lf 125358554284164) (lf 125358554284164)) (node (lf 1876069) (lf 1062926487001071624) (lf 1876069) (lf 1876069)) (node (lf 70927023743073) (lf 8781496952580097933360) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 548883) (lf 141304224751809) (lf 8781713125362212110384) (lf 548883)) (node (lf 7181033517) (lf 1026919680415924276) (lf 7181033517) (lf 7181033517)) (node (lf 4899528713) (lf 7084387488397454164012) (lf 4899528713) (lf 4899528713)) (node (lf 1108012517094375590) (lf 8707529810309797806088) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 918828891447050372) (lf 3440943) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751783081) (lf 1144037459110920259) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750412361) (lf 9372026969911710318676) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567834702) (lf 1153002877863591956) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1261038683667218452) (lf 3309929) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953526441) (lf 123157785346106) (lf 12953526441) (lf 12953526441)) (node (lf 15101239449) (lf 114358605504592) (lf 15101239449) (lf 15101239449)) (node (lf 2056371) (lf 8707655914397899292686) (lf 2056371) (lf 2056371))) (node (node (lf 14966579355) (lf 1026904287253135384) (lf 14966579355) (lf 14966579355)) (node (lf 8523341883) (lf 9371720700947792756776) (lf 8523341883) (lf 8523341883)) (node (lf 105785658223678075989245982) (lf 1112503469786923068) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 139105067180221) (lf 9445723839029763080212) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 172037) (lf 3416479) (lf 8781641074365243818044) (lf 172037)) (node (lf 59927477755949) (lf 1144016569262653498) (lf 59927477755949) (lf 59927477755949)) (node (lf 745539) (lf 9298276000423524368428) (lf 745539) (lf 745539)) (node (lf 8121000009) (lf 8781442887394336833544) (lf 8121000009) (lf 8121000009))) (node (node (lf 7600842271574514024582) (lf 3195197) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 1144050654123114616) (lf 1482931) (lf 1482931)) (node (lf 5839167571) (lf 9298276037806919712880) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 1071953477733564464) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 131956428636256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087579) (lf 1112470481350590478) (lf 6376087579) (lf 6376087579)) (node (lf 16980549845) (lf 8117504219226196017166) (lf 16980549845) (lf 16980549845))) (node (node (lf 15101075613) (lf 900806796221415454) (lf 15101075613) (lf 15101075613)) (node (lf 70922862567473) (lf 8412526037910170271784) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010313297) (lf 1153030368271532102) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872510601273245884) (lf 8117414153830718210074) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9597689991) (lf 3178773) (lf 9445723866517553774662) (lf 9597689991)) (node (lf 7449485359) (lf 1008916274136809539) (lf 7449485359) (lf 7449485359)) (node (lf 14832771277) (lf 8855301945472603127860) (lf 14832771277) (lf 14832771277)) (node (lf 876643) (lf 8191291192222633558024) (lf 876643) (lf 876643))) (node (node (lf 46731190509587) (lf 3162443) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098981675319574676) (lf 123156577386536) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14295916693) (lf 846751500763291656) (lf 14295916693) (lf 14295916693)) (node (lf 70926084186161) (lf 999913475881549904) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51129237069845) (lf 10470121500) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221912093) (lf 9372026936926361485336) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725987057693) (lf 936847138716516372) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710259515448) (lf 8117261028144852451348) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1315106070263562244) (lf 1035920282600914984) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 17248559281) (lf 8486403086197690269736) (lf 17248559281) (lf 17248559281)) (node (lf 17248821469) (lf 1112519965682810988) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106302) (lf 8707854079378573721626) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 79791760605869319544422404) (lf 3326235) (lf 8781650099156684619868) (lf 79791760605869319544422404)) (node (lf 855780697969049742) (lf 1144030862913814612) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 9150666030031676768320) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639781) (lf 891790800940744718) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957683957892) (lf 3195229) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023591) (lf 98967723868206) (lf 2023591) (lf 2023591)) (node (lf 14967038151) (lf 98416626597914) (lf 14967038151) (lf 14967038151)) (node (lf 1153054011731837136) (lf 7305577264003856629774) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 103914386137229) (lf 15033172035) (lf 103914386137229) (lf 103914386137229)) (node (lf 103915996946589) (lf 7084387479601361141788) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298167940976811344028) (lf 1112492473865175088) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816699) (lf 8781496937186935144468) (lf 17114816699) (lf 17114816699))) (node (node (lf 2751782921) (lf 900815592314437678) (lf 2751782921) (lf 2751782921)) (node (lf 56630687883271) (lf 9298194933431208296488) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 5682236760618164142088) (lf 7852630117) (lf 7852630117)) (node (lf 70926889590881) (lf 8191246178216592326704) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700960) (lf 8117459208518689669180) (lf 1204357)) (node (lf 1342130966965370924) (lf 1135006071473012788) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1646791) (lf 8855337969871575646252) (lf 1646791) (lf 1646791)) (node (lf 8121016421) (lf 7305604282303086018568) (lf 8121016421) (lf 8121016421))) (node (node (lf 25840603750407) (lf 3309873) (lf 25840603750407) (lf 25840603750407)) (node (lf 132503030833321) (lf 1135032459752079460) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513262256791076936) (lf 8855473106447699329120) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192090799) (lf 936833394284298266) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268893321) (lf 3260781) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 123158187999296) (lf 16711622825) (lf 16711622825)) (node (lf 15101141145) (lf 120955675271260) (lf 15101141145) (lf 15101141145)) (node (lf 9224480056518695862450) (lf 7674692289463813898254) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966579343) (lf 1134990678310223896) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 7379481348182792060968) (lf 12953575599) (lf 12953575599)) (node (lf 122609976598687) (lf 1112511166368432188) (lf 122609976598687) (lf 122609976598687)) (node (lf 141304224719037) (lf 8781713109969049321492) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 9445732868219250393148) (lf 10000375941)) (node (lf 130304007577741) (lf 963875882702389312) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695949) (lf 8412616113201252728878) (lf 1695949) (lf 1695949)) (node (lf 8121098281) (lf 8117414143935113560072) (lf 8121098281) (lf 8121098281))) (node (node (lf 5570207763) (lf 3408193) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 12013633655) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 990895281510514748) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10404369013426366930962) (lf 3187075) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 136354743648356) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853147) (lf 891811142040076302) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 9445669792535699652622) (lf 16443416757) (lf 16443416757))) (node (node (lf 1008911880251736216) (lf 1035914785042776094) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11806492703664705568816) (lf 7084387486198430908456) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 141302345490653) (lf 1112511167710609488) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 9445579727140221845530) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134610055) (lf 3326229) (lf 8781713137456840015942) (lf 10134610055)) (node (lf 3154436111) (lf 1080973869248479299) (lf 3154436111) (lf 3154436111)) (node (lf 1941709) (lf 9298239976024551850036) (lf 1941709) (lf 1941709)) (node (lf 16846266603) (lf 8191345235418162102280) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 3293515) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123072213014) (lf 136350717116456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 2007253) (lf 1112497968739041288) (lf 2007253) (lf 2007253)) (node (lf 7583965233) (lf 999920072951316572) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537361549) (lf 11543863340) (lf 10537361549) (lf 10537361549)) (node (lf 95509714830349899919622172) (lf 8264898035527627112476) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105181121531399715726983196) (lf 1062947928283119636) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153058410315284664) (lf 7305703368091958116372) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6912548903) (lf 1144006673658003496) (lf 6912548903) (lf 6912548903)) (node (lf 811075) (lf 9298113868637915480104) (lf 811075) (lf 811075)) (node (lf 17248821457) (lf 666609719791747080) (lf 17248821457) (lf 17248821457)) (node (lf 2105473) (lf 9445732849527552720922) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001325701) (lf 3178789) (lf 8781713150650979549278) (lf 92919001325701)) (node (lf 8781505959783715618958) (lf 1080981567642140758) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448519) (lf 9372062987713613070400) (lf 14027448519) (lf 14027448519)) (node (lf 139104396091597) (lf 1062927586781134862) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5838675991) (lf 3342685) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 131953073193006) (lf 3825639465) (lf 3825639465)) (node (lf 15101255893) (lf 96766419460144) (lf 15101255893) (lf 15101255893)) (node (lf 1153054011731607728) (lf 8781316789903305113614) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 8117414155484147122316) (lf 16107044931) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7084401006900703232156) (lf 8855211861385427648542) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1826911) (lf 936845487502917680) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 8191246162823429537812) (lf 2072701) (lf 2072701))) (node (node (lf 466985) (lf 1035923581135798318) (lf 466985) (lf 466985)) (node (lf 98531217821735768159698950) (lf 9372026945722454507560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676963) (lf 7674485120582419595272) (lf 15906676963) (lf 15906676963)) (node (lf 70926889394241) (lf 8117504237917893689392) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 9445624781828193304636) (lf 1335431)) (node (lf 401453) (lf 900822189384204346) (lf 401453) (lf 401453)) (node (lf 13490512009) (lf 9298167914032467279916) (lf 13490512009) (lf 13490512009)) (node (lf 7584145481) (lf 8707556831907562078216) (lf 7584145481) (lf 7584145481))) (node (node (lf 1216014782356905990) (lf 3424565) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8855301943827497320616) (lf 1135033559263707238) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513271053890756680) (lf 9298276029010826690656) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 131407411994799) (lf 1071941383105658906) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1253525) (lf 3211631) (lf 1253525) (lf 1253525)) (node (lf 4228341787) (lf 138551351017536) (lf 4228341787) (lf 4228341787)) (node (lf 1008923978503880856) (lf 129754385711212) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389566549) (lf 8781496933888400261134) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592719) (lf 900805696709787676) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 8486285992607378423848) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194654) (lf 1153057306910392380) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664527069) (lf 7674638252865355120666) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 8117504250012521594950) (lf 1006706695)) (node (lf 129754184654988) (lf 1080969473014235200) (lf 129754184654988) (lf 129754184654988)) (node (lf 1794255) (lf 8486529190285791756334) (lf 1794255) (lf 1794255)) (node (lf 13282160192310947151912) (lf 9445579717244617195528) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (node (lf 7852236853) (lf 138548935098396) (lf 7852236853) (lf 7852236853)) (node (lf 981902380739747986) (lf 135799082385416) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7584210993) (lf 1153024868096147516) (lf 7584210993) (lf 7584210993))) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504365) (lf 139654083887216) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698569883) (lf 990890333842407438) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 8707863079980758712334) (lf 974935) (lf 974935))) (node (node (lf 124256760676515) (lf 783718703467708456) (lf 124256760676515) (lf 124256760676515)) (node (lf 17248559295) (lf 8265006128515753967656) (lf 17248559295) (lf 17248559295)) (node (lf 1843423) (lf 1112519963803762768) (lf 1843423) (lf 1843423)) (node (lf 141304358985919) (lf 8707755000186771390490) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13356032135) (lf 3473689) (lf 8781641085360360095824) (lf 13356032135)) (node (lf 61027123585039) (lf 1144024264971190339) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906480269) (lf 9298167921729048674362) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 8707863076682223829000) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371454885892) (lf 3244369) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515671) (lf 102266124582956) (lf 1515671) (lf 1515671)) (node (lf 14832803989) (lf 1112518859460280328) (lf 14832803989) (lf 14832803989)) (node (lf 132507192107185) (lf 1062971567246245982) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506572230805) (lf 12080144436) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021037) (lf 6420241642551826022428) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890978005) (lf 891811142845382682) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523833435) (lf 8707655917696434176020) (lf 8523833435) (lf 8523833435))) (node (node (lf 15503532199) (lf 954857688331354156) (lf 15503532199) (lf 15503532199)) (node (lf 15369576581) (lf 9298167911833444024360) (lf 15369576581) (lf 15369576581)) (node (lf 15772475619) (lf 891789701160681480) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841345) (lf 7674692308155511570480) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7379454317793297612932) (lf 3309861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446959) (lf 1026943869671735392) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 8486529204579442917448) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368016167084) (lf 792714907673296916) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546503) (lf 3318163) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 105565196386356) (lf 4362543129) (lf 4362543129)) (node (lf 15101255881) (lf 103363489226812) (lf 15101255881) (lf 15101255881)) (node (lf 2056437) (lf 7674539167076483022862) (lf 2056437) (lf 2056437))) (node (node (lf 52228882882575) (lf 17046790270) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808193998979228) (lf 6862963506918730334248) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690001951) (lf 1071955129416925232) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 8117504222524730900500) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 101716705222793) (lf 1135002772938129454) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035945575865450695) (lf 8486285994806401679404) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 6913024071) (lf 8781289765007005958152) (lf 6913024071) (lf 6913024071)) (node (lf 70926084087873) (lf 9445669811227397324848) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 548869) (lf 141304358904001) (lf 8707863098672456384560) (lf 548869)) (node (lf 828759099802173576) (lf 900818890849321012) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646665) (lf 8486313016404165951532) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 7674512142180183867400) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 3260715) (lf 1269899) (lf 1269899)) (node (lf 11216124835161333661736) (lf 1135030260728823904) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16040714383) (lf 9298194951023394340936) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 999880490532716564) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 3539297) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622761) (lf 138550545711156) (lf 12416622761) (lf 12416622761)) (node (lf 16711868569) (lf 135802974732358) (lf 16711868569) (lf 16711868569)) (node (lf 2023651) (lf 7674638246268285353998) (lf 2023651) (lf 2023651))) (node (node (lf 10671579287) (lf 954846693215076376) (lf 10671579287) (lf 10671579287)) (node (lf 8523358271) (lf 8855211866882985787432) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 936852081955274803) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768237) (lf 8191345242015231868948) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1089541) (lf 3293443) (lf 9445669817824467091516) (lf 1089541)) (node (lf 7315365933) (lf 1080966174479351866) (lf 7315365933) (lf 7315365933)) (node (lf 647235) (lf 9150666019036560490540) (lf 647235) (lf 647235)) (node (lf 8121098341) (lf 8117360100739585015816) (lf 8121098341) (lf 8121098341))) (node (node (lf 927828394254614662) (lf 3522871) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 1144046256076603504) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670284) (lf 9150666049822886068324) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8855513644349823500462) (lf 990888684440748080) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 131954818023496) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 140749501988992) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 8707754993589701623822) (lf 16712114389) (lf 16712114389))) (node (node (lf 12953313433) (lf 1144000076588236828) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 7084360464600666636328) (lf 1581121) (lf 1581121)) (node (lf 53332690051153) (lf 1112518863621029958) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345000124) (lf 9445525683944693301274) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3260687) (lf 8191345269503022563398) (lf 2617368583)) (node (lf 3288719399) (lf 954873081494143048) (lf 3288719399) (lf 3288719399)) (node (lf 1925259) (lf 8855274923874838855732) (lf 1925259) (lf 1925259)) (node (lf 8255283307) (lf 8781541966586139164680) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944596496403) (lf 3457353) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098981675520925874) (lf 105564391079976) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1745107) (lf 806229004821676040) (lf 1745107) (lf 1745107)) (node (lf 7584194641) (lf 1071965572361470022) (lf 7584194641) (lf 7584194641))) (node (node (lf 8043618172539877081226) (lf 3178881) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977645) (lf 6420223625954293252120) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605853) (lf 806241100255068180) (lf 68725718605853) (lf 68725718605853)) (node (lf 2039929) (lf 9445804900524521013262) (lf 2039929) (lf 2039929))) (node (node (lf 1315079681447624708) (lf 954855489308098600) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 12953526449) (lf 7822320299542938452008) (lf 12953526449) (lf 12953526449)) (node (lf 17248821469) (lf 1153042462899437660) (lf 17248821469) (lf 17248821469)) (node (lf 140204578824383) (lf 8707800036183045177370) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740061028098481635332) (lf 3244315) (lf 9445795929609149972560) (lf 9740061028098481635332)) (node (lf 131403519221903) (lf 1080980468130512980) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 9298167925027583557696) (lf 5436465167) (lf 5436465167)) (node (lf 13429788191944845590572) (lf 693632417336082446) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564823) (lf 131952938975276) (lf 1564823) (lf 1564823)) (node (lf 12618104419007622332438) (lf 78074721787918) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303419347121) (lf 1153052355886841966) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12684861581) (lf 13422362691) (lf 12684861581) (lf 12684861581)) (node (lf 106115557073053) (lf 6641611578635998052380) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053652125) (lf 1071955127940530202) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980598971) (lf 8117414150532183326740) (lf 16980598971) (lf 16980598971))) (node (node (lf 15503515783) (lf 1116987274916986924) (lf 15503515783) (lf 15503515783)) (node (lf 125358554316932) (lf 9371972902526925963304) (lf 125358554316932) (lf 125358554316932)) (node (lf 7315693667) (lf 1071933686255829000) (lf 7315693667) (lf 7315693667)) (node (lf 70927023743041) (lf 9445579739234849751088) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1161964988953313284) (lf 141304224686273) (lf 9445795912016963928112) (lf 1161964988953313284)) (node (lf 7181131823) (lf 1035926879670681652) (lf 7181131823) (lf 7181131823)) (node (lf 5436416009) (lf 9297996777246626889772) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365720617126) (lf 8781316786604770230280) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 918828892453707914) (lf 3178801) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132503030849705) (lf 1035953267949748324) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192783) (lf 9372026971011221946454) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 792718206208180250) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330428896601853558792) (lf 3178861) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 125356808634426) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 135803645821008) (lf 16711852233) (lf 16711852233)) (node (lf 1859795) (lf 8781442890692871716878) (lf 1859795) (lf 1859795))) (node (node (lf 10671546511) (lf 1035911486507892760) (lf 10671546511) (lf 10671546511)) (node (lf 4228243487) (lf 6641611585233067819048) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862815) (lf 990895284127760444) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067049149) (lf 8707863083279293595668) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9445723861019995635772) (lf 9463472261)) (node (lf 7315365933) (lf 900825487919087680) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 9372062976718496792620) (lf 876611) (lf 876611)) (node (lf 8120999977) (lf 9445525674049088651272) (lf 8120999977) (lf 8120999977))) (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 1144052853146370172) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 9372063014101892137072) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 1153018271026380848) (lf 1974385) (lf 1974385))) (node (node (lf 50031738707987) (lf 3424633) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450842) (lf 138553498501216) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967087323) (lf 806229005224329230) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 8191291195521168441358) (lf 16980549813) (lf 16980549813))) (node (node (lf 15101075609) (lf 963857191004717086) (lf 15101075609) (lf 15101075609)) (node (lf 11806208975238779568176) (lf 8855247895680004816936) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585337444088922192) (lf 990906279244038224) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 2089087) (lf 8191201130125690634266) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3195157) (lf 8707863110767084290118) (lf 10134560903)) (node (lf 26941189316623) (lf 1026930675532202056) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906513101) (lf 8265042163909842763828) (lf 15906513101) (lf 15906513101)) (node (lf 1007723) (lf 8707800026287440527368) (lf 1007723) (lf 1007723))) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (node (lf 466967) (lf 125355600674856) (lf 466967) (lf 466967)) (node (lf 1810645) (lf 846775145363636232) (lf 1810645) (lf 1810645)) (node (lf 62129722499121) (lf 1062963870664851536) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 51131384569883) (lf 10604339230) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661785629) (lf 6420223628153316507676) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718556701) (lf 990873288056397844) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018101) (lf 8707556838504631844884) (lf 17249018101) (lf 17249018101))) (node (node (lf 1315106070263595012) (lf 1080956278874701864) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 9445602264933595545776) (lf 8855337967672552390696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821457) (lf 1153051258992459884) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099733975230) (lf 8781641055673546145818) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740205152083657170950) (lf 3359007) (lf 9445732885811436437596) (lf 9740205152083657170950)) (node (lf 1071961176731410598) (lf 1008923973604081750) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449862223) (lf 9298239982621621616704) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639725) (lf 936826797214531598) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309060) (lf 3244381) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361316282518) (lf 109962840309806) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967038103) (lf 135800021942298) (lf 14967038103) (lf 14967038103)) (node (lf 1153054011731837104) (lf 7674512145478718750734) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121506572181645) (lf 15301959780) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905971885) (lf 6346436652957855711262) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811278492) (lf 891811144321777712) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16846250171) (lf 9445579723841686962196) (lf 16846250171) (lf 16846250171))) (node (node (lf 3288670217) (lf 954858787842981934) (lf 3288670217) (lf 3288670217)) (node (lf 98531217821735768226848834) (lf 9371981909726180720680) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 893029) (lf 6493893499862860808200) (lf 893029) (lf 893029)) (node (lf 70926889590849) (lf 8707755012281399296048) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1335429) (lf 9482770506747171569856) (lf 8191246184813662093372) (lf 1335429)) (node (lf 163834346553388) (lf 1135006070465912884) (lf 163834346553388) (lf 163834346553388)) (node (lf 13490512009) (lf 8855401020266358947884) (lf 13490512009) (lf 13490512009)) (node (lf 6913040457) (lf 7674539163777948139528) (lf 6913040457) (lf 6913040457))) (node (node (lf 43432789794823) (lf 3326257) (lf 43432789794823) (lf 43432789794823)) (node (lf 132504104607917) (lf 1144039659006836836) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271052884099144) (lf 9150666047623862812768) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140203907735783) (lf 990876589812842522) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253527) (lf 3309933) (lf 1253527) (lf 1253527)) (node (lf 16711622809) (lf 125357211287616) (lf 16711622809) (lf 16711622809)) (node (lf 16711950489) (lf 135804451127388) (lf 16711950489) (lf 16711950489)) (node (lf 8389599349) (lf 8117414147233648443406) (lf 8389599349) (lf 8389599349))) (node (node (lf 14966841503) (lf 1143997877564981272) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 7822203205952626606120) (lf 12953575583) (lf 12953575583)) (node (lf 140202699579551) (lf 1062952878165819452) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 9445795896623801139220) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1155205) (lf 3178761) (lf 8781713131959281877052) (lf 1155205)) (node (lf 130304812884109) (lf 1008911878976176192) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794253) (lf 8486403089496225153070) (lf 1794253) (lf 1794253)) (node (lf 7583899689) (lf 8191201120230085984264) (lf 7583899689) (lf 7583899689))) (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (node (lf 4094107701) (lf 102265050841116) (lf 4094107701) (lf 4094107701)) (node (lf 14698602707) (lf 76974941167624) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946225) (lf 999902480765272124) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10404369013426501148690) (lf 3219847) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026797) (lf 138553766936676) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967070931) (lf 1112497969141694478) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 8191345238716696985614) (lf 991351) (lf 991351))) (node (node (lf 123158188507292) (lf 1116979578335592478) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575613) (lf 8412553059507934543912) (lf 12953575613) (lf 12953575613)) (node (lf 15101321437) (lf 1062963873282097232) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711701987074490430) (lf 7674737332057157451802) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 9445795924111591833670) (lf 11208351879)) (node (lf 4228243471) (lf 1117002668079775816) (lf 4228243471) (lf 4228243471)) (node (lf 1679501) (lf 9372026952319524274228) (lf 1679501) (lf 1679501)) (node (lf 16040943843) (lf 8707854069482969071624) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801187861) (lf 3342667) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515699) (lf 138549740404776) (lf 1515699) (lf 1515699)) (node (lf 1745045) (lf 936847137911209992) (lf 1745045) (lf 1745045)) (node (lf 70926083956785) (lf 1062970467734618204) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12684861595) (lf 11678081070) (lf 12684861595) (lf 12684861595)) (node (lf 95509714816837451367415836) (lf 8412471988117571960860) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12839492374438441861148) (lf 1112518860265586708) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523849851) (lf 7674638249566820237332) (lf 8523849851) (lf 8523849851))) (node (node (lf 11342766243) (lf 810742500255236140) (lf 11342766243) (lf 11342766243)) (node (lf 14295867593) (lf 8412724196293774934056) (lf 14295867593) (lf 14295867593)) (node (lf 15504023779) (lf 693631317556019208) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 8781713113267584204826) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 756688309476966532) (lf 3195173) (lf 9445795937305731367006) (lf 756688309476966532)) (node (lf 1071961176664227982) (lf 1117010364661170262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966989007) (lf 9372081002112122585152) (lf 14966989007) (lf 14966989007)) (node (lf 139104396091565) (lf 1071934786035892238) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838725143) (lf 3162463) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 136351119769646) (lf 3825639449) (lf 3825639449)) (node (lf 14430150857) (lf 135801498337328) (lf 14430150857) (lf 14430150857)) (node (lf 1153054011597390000) (lf 6493947546356924235790) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1302559) (lf 16644137080) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 9372026940224896368670) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825498701915) (lf 1112503468981616688) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926889607261) (lf 8707754996888236507156) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 335881) (lf 1080959577409585198) (lf 335881) (lf 335881)) (node (lf 127007486189767) (lf 9298275998224501112872) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443613413) (lf 8117206978352254140424) (lf 16443613413) (lf 16443613413)) (node (lf 70926621089889) (lf 8191291214212866113584) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 8117504244514963456060) (lf 1204363)) (node (lf 4094042157) (lf 954865384912748602) (lf 4094042157) (lf 4094042157)) (node (lf 1712329) (lf 8855464070661142249516) (lf 1712329) (lf 1712329)) (node (lf 7584145449) (lf 8781343808202534502408) (lf 7584145449) (lf 7584145449))) (node (node (lf 1216014783430647814) (lf 3506485) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1080961229026328744) (lf 1144040758518464614) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132506252353737) (lf 9372063005305799114848) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485231) (lf 1153006176398475290) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268876937) (lf 3260783) (lf 10268876937) (lf 10268876937)) (node (lf 8254873627) (lf 139650862661696) (lf 8254873627) (lf 8254873627)) (node (lf 1117015867253227672) (lf 135805524869228) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 7852564533) (lf 9445579720543152078862) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140077751713934) (lf 1008892087766876188) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 9150368779262130241576) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161129118) (lf 936857586157355078) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664395965) (lf 8117360110635189665818) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1543577607) (lf 3326217) (lf 8191291226307494019142) (lf 1543577607)) (node (lf 1062952877965025420) (lf 1116998270033264704) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925327) (lf 9150611976940543574062) (lf 1925327) (lf 1925327)) (node (lf 13282196226605658472488) (lf 7674737322161552801800) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 94569274638376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 806222407751811080) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 936857583540109382) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6862900449933387776138) (lf 3359103) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504349) (lf 138555109113976) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846119067) (lf 1062947927880466446) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 8781650056275731136526) (lf 2040055) (lf 2040055))) (node (node (lf 3557138473) (lf 810740301231980584) (lf 3557138473) (lf 3557138473)) (node (lf 12953559225) (lf 8412580081105698816040) (lf 12953559225) (lf 12953559225)) (node (lf 141302345490641) (lf 1153035865829670992) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887647) (lf 8781541976481743814682) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7305658333200028598407) (lf 3490073) (lf 9445723872015111913552) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 963886877818667092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 9298239979323086733370) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 8781650052977196253192) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108525670547) (lf 3260753) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 105564659515436) (lf 1564851) (lf 1564851)) (node (lf 16443416725) (lf 1071955126732570632) (lf 16443416725) (lf 16443416725)) (node (lf 141303419363537) (lf 1071978766501003358) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 121508719730843) (lf 12483387450) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 6641602571436743295004) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766869) (lf 936847139119169562) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523833403) (lf 8781442893991406600212) (lf 8523833403) (lf 8523833403))) (node (node (lf 11745419427) (lf 1008900883859898412) (lf 11745419427) (lf 11745419427)) (node (lf 125358554317000) (lf 9371954888128416448552) (lf 125358554317000) (lf 125358554317000)) (node (lf 15504007331) (lf 936825697434468360) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808625) (lf 8117414165925346115632) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 900812294652502150) (lf 3326245) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11215908654132681343016) (lf 1035951068926492768) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714439) (lf 8855464086054305038408) (lf 16040714439) (lf 16040714439)) (node (lf 8855504637150434525356) (lf 846758103201841172) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429708439) (lf 3342687) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 109963242962996) (lf 8120705081) (lf 8120705081)) (node (lf 16711950551) (lf 135802303643708) (lf 16711950551) (lf 16711950551)) (node (lf 2007267) (lf 8117261024846317568014) (lf 2007267) (lf 2007267))) (node (node (lf 52231030431759) (lf 17046683715) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564735) (lf 7084324435803647606824) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1153019922709741616) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 8191291198819703324692) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 828759099802173576) (lf 1144009972192886830) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 963883583378350214) (lf 8855220876281263800364) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7449927751) (lf 5682263782215928414216) (lf 7449927751) (lf 7449927751)) (node (lf 116061638510497148122693696) (lf 8191345257408394657840) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))))) (node (node (node (node (node (lf 155655) (lf 141304358772929) (lf 8781650074967428808752) (lf 155655)) (node (lf 101166882300040) (lf 963869285632622644) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436416071) (lf 8855247897879028072492) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720846534) (lf 8117233999950018412552) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 774704907278172292) (lf 3309867) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524526761) (lf 1135030259721961539) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781650092566125265038) (lf 9150666034429723279432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856897071) (lf 1062930885316018196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 31337759285257) (lf 3211625) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 105565599039546) (lf 12416622745) (lf 12416622745)) (node (lf 15101239497) (lf 114358605185075) (lf 15101239497) (lf 15101239497)) (node (lf 2023603) (lf 8117360104038119899150) (lf 2023603) (lf 2023603))) (node (node (lf 10671579279) (lf 963853892469833752) (lf 10671579279) (lf 10671579279)) (node (lf 4228341807) (lf 9150359772062875484200) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664121374) (lf 936852088599216188) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768189) (lf 8707854076080038838292) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 8191345264005464424508) (lf 1409359877)) (node (lf 4094042157) (lf 1116994971498381370) (lf 4094042157) (lf 4094042157)) (node (lf 745551) (lf 9298239971626505338924) (lf 745551) (lf 745551)) (node (lf 7584129097) (lf 8191147077034557440008) (lf 7584129097) (lf 7584129097))) (node (node (lf 927837190347636870) (lf 3506491) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 434227) (lf 1144046255204073539) (lf 434227) (lf 434227)) (node (lf 1080987069898670280) (lf 9150666050922397696102) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762365821102) (lf 999895883695505456) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 32437673631771) (lf 3391859) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 136352864600136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6376104027) (lf 140746884644983) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 8781541969884674048014) (lf 16712114357) (lf 16712114357))) (node (node (lf 15101075615) (lf 756691608145297438) (lf 15101075615) (lf 15101075615)) (node (lf 35738356260913) (lf 7379508369780556333096) (lf 35738356260913) (lf 35738356260913)) (node (lf 70925010329693) (lf 1071965574978715718) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513899808129212) (lf 7305757414586021543962) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 8707854103567829532742) (lf 4764852231)) (node (lf 4228259887) (lf 963880280748900424) (lf 4228259887) (lf 4228259887)) (node (lf 1053962173398220938) (lf 9297996781644673400884) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 893035) (lf 9445624753240890982408) (lf 893035) (lf 893035))) (node (node (lf 29138736029715) (lf 3490121) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424759956) (lf 109962437656616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916693) (lf 806241099449761800) (lf 14295916693) (lf 14295916693)) (node (lf 7584194609) (lf 1153030365654286406) (lf 7584194609) (lf 7584194609))) (node (node (lf 1286173) (lf 3211649) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 8855211858086892765208) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057749) (lf 846775146168942612) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034805) (lf 6493947549655459119124) (lf 8658034805) (lf 8658034805))) (node (node (lf 1315106070263595048) (lf 1008898684836642856) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 141300197695665) (lf 8265042157312772997160) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843421) (lf 1062971569863491678) (lf 1843421) (lf 1843421)) (node (lf 140203773386943) (lf 8781587012478017601562) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205143286557491204) (lf 3277083) (lf 9445804936808404729936) (lf 9740205143286557491204)) (node (lf 131403384938639) (lf 1117009265149542484) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 9371954901322555981888) (lf 6375989319) (lf 6375989319)) (node (lf 13429788193594314358828) (lf 792711609138413582) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7822230220957885309074) (lf 3539287) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023615) (lf 138550008840236) (lf 2023615) (lf 2023615)) (node (lf 14967038163) (lf 135799216635918) (lf 14967038163) (lf 14967038163)) (node (lf 132507057660081) (lf 5682263785514463297550) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832345229) (lf 14228217940) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472877) (lf 6862999529118679597084) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976811344076) (lf 1153019921233346586) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816747) (lf 8191201126827155750932) (lf 17114816747) (lf 17114816747))) (node (node (lf 8486285992611741450374) (lf 1144008872681259052) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 8855473075661373751336) (lf 1630279) (lf 1630279)) (node (lf 827491) (lf 1152998479548645384) (lf 827491) (lf 827491)) (node (lf 70927023611969) (lf 7674737344151785357360) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1106053) (lf 141303956250817) (lf 9445804919216218685488) (lf 1106053)) (node (lf 163831125229612) (lf 1080962875944468532) (lf 163831125229612) (lf 163831125229612)) (node (lf 1477224663142154248) (lf 9298023798844391161900) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9076870067985174806694) (lf 6493947543058389352456) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980775231620) (lf 3211569) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 1080989264223535204) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 8486529217773582450784) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567638062) (lf 846761401736724506) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1261038683667218440) (lf 3195245) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711688377) (lf 138550948364346) (lf 16711688377) (lf 16711688377)) (node (lf 16711852185) (lf 120955675050035) (lf 16711852185) (lf 16711852185)) (node (lf 1859763) (lf 9445525677347623534606) (lf 1859763) (lf 1859763))) (node (node (lf 14966579351) (lf 1080947482781679640) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 6862972514117985091624) (lf 8523341855) (lf 8523341855)) (node (lf 122610245099679) (lf 1112510066856788028) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719085) (lf 8781650059574266019860) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 8707863105269526151228) (lf 10000343173)) (node (lf 103915728511117) (lf 900825483422752832) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 9372080991117006307372) (lf 876635) (lf 876635)) (node (lf 6778593321) (lf 7305757404690416893960) (lf 6778593321) (lf 6778593321))) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 92369177608216) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 9372081028500401651824) (lf 14430150867) (lf 14430150867)) (node (lf 7584211053) (lf 891816089708183612) (lf 7584211053) (lf 7584211053))) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 139653010145376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853203) (lf 806241099852414990) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 8707800029585975410702) (lf 16443547861) (lf 16443547861))) (node (node (lf 105563720745112) (lf 1008893187278503966) (lf 105563720745112) (lf 105563720745112)) (node (lf 96718788228421268288241712) (lf 9297969753449839362088) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321437) (lf 1112510068198965328) (lf 15101321437) (lf 15101321437)) (node (lf 70927023726687) (lf 8707709964190497603610) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208302727) (lf 3227925) (lf 8781650087062056714310) (lf 11208302727)) (node (lf 34637904994319) (lf 1035937874786959432) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432077) (lf 9298167918430513791028) (lf 14027432077) (lf 14027432077)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 3244363) (lf 29139004497941) (lf 29139004497941)) (node (lf 417815) (lf 126455112319016) (lf 417815) (lf 417815)) (node (lf 16443482325) (lf 846751504722788360) (lf 16443482325) (lf 16443482325)) (node (lf 8657969233) (lf 1071971069919608912) (lf 8657969233) (lf 8657969233))) (node (node (lf 51131384569877) (lf 11275427880) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 7379454319987958022172) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839492374438441861204) (lf 990890334245060628) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114361) (lf 8781343814799604269076) (lf 16712114361) (lf 16712114361))) (node (node (lf 10773348927599370633220) (lf 1080956277062393896) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 581699) (lf 9150485872852442087464) (lf 581699) (lf 581699)) (node (lf 1843409) (lf 1153052358504087662) (lf 1843409) (lf 1843409)) (node (lf 9445881518900173848766) (lf 8707863086577828479002) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205152083657170948) (lf 3440927) (lf 8781713149551467921500) (lf 9740205152083657170948)) (node (lf 1071953480082833550) (lf 1026938372113596502) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6375989263) (lf 9372026958916594040896) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091621) (lf 990869992743075854) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677910035) (lf 3277149) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 123156980039726) (lf 1515577) (lf 1515577)) (node (lf 14430036119) (lf 96766418903088) (lf 14430036119) (lf 14430036119)) (node (lf 1085498367919390896) (lf 8117234003248553295886) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121508719730837) (lf 15436177510) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905971869) (lf 6641584558137745408030) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298154428528259072156) (lf 936845484885434416) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16846119099) (lf 7674737328758622568468) (lf 16846119099) (lf 16846119099))) (node (node (lf 401449) (lf 963865987097739310) (lf 401449) (lf 401449)) (node (lf 98530627489893313900199942) (lf 9150666016837537234984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958565) (lf 6936615357632695353352) (lf 958565) (lf 958565)) (node (lf 70926889525345) (lf 8781541988576371720240) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1138823) (lf 9482770506746634698944) (lf 8707755018878469062716) (lf 1138823)) (node (lf 163834346553390) (lf 1144013270727770164) (lf 163834346553390) (lf 163834346553390)) (node (lf 14027399367) (lf 8486511174787770613804) (lf 14027399367) (lf 14027399367)) (node (lf 6913040425) (lf 8117261021547782684680) (lf 6913040425) (lf 6913040425))) (node (node (lf 43433863667727) (lf 3375413) (lf 43433863667727) (lf 43433863667727)) (node (lf 132504104607913) (lf 1080990363735162982) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271053890756686) (lf 9298240000213807661152) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192058031) (lf 999883789067599898) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268876937) (lf 3342701) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 131954281152576) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 122057804316766) (lf 16711753881) (lf 16711753881)) (node (lf 8121131061) (lf 8191201123528620867598) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 756690503801831452) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 8264925063722461151272) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194702) (lf 1112518862949941308) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653501) (lf 6936768489915630878746) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1220741) (lf 3211529) (lf 9445795918614033694780) (lf 1220741)) (node (lf 103365905588364) (lf 1026926277485690944) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925325) (lf 9150485876150976970798) (lf 1925325) (lf 1925325)) (node (lf 8120770601) (lf 8707709954294892953608) (lf 8120770601) (lf 8120770601))) (node (node (lf 5570256915) (lf 3522881) (lf 5570256915) (lf 5570256915)) (node (lf 3825639445) (lf 105563585773596) (lf 3825639445) (lf 3825639445)) (node (lf 14430134419) (lf 98415687041032) (lf 14430134419) (lf 14430134419)) (node (lf 8657969263) (lf 1062952875548573756) (lf 8657969263) (lf 8657969263))) (node (node (lf 87421711769747) (lf 3391869) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026781) (lf 136355548954736) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846151899) (lf 936847138313863182) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 8707854072781503954958) (lf 1040503) (lf 1040503))) (node (node (lf 123158188507288) (lf 1144001176099864606) (lf 123158188507288) (lf 123158188507288)) (node (lf 12953575601) (lf 8855274917277769089064) (lf 12953575601) (lf 12953575601)) (node (lf 15101321425) (lf 1112518864292118608) (lf 15101321425) (lf 15101321425)) (node (lf 141304358985967) (lf 8117459189826991996954) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 8191345275000580702288) (lf 13355835527)) (node (lf 7449600047) (lf 1135017066589290568) (lf 7449600047) (lf 7449600047)) (node (lf 15906611405) (lf 8265006138411358617658) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 8781641045777941495816) (lf 16846282987) (lf 16846282987))) (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564857) (lf 95669054717996) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 990890333439754248) (lf 16443416725) (lf 16443416725)) (node (lf 141303419363565) (lf 1071977666989375580) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14832345243) (lf 11677491246) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187765) (lf 8855193845887406506012) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839492372788973043740) (lf 806241100657721370) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615707) (lf 8117360107336654782484) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745435815) (lf 837764098019508268) (lf 11745435815) (lf 11745435815)) (node (lf 13758963845) (lf 8855446054063609479208) (lf 13758963845) (lf 13758963845)) (node (lf 15772459235) (lf 792710509358350344) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841393) (lf 9445795899922336022554) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 900803497552822404) (lf 3227941) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 1135024763170685014) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 8486511190180933402696) (lf 16040730831) (lf 16040730831)) (node (lf 139104127590573) (lf 1152999579328708622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546515) (lf 3211615) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 139649654702126) (lf 8120639541) (lf 8120639541)) (node (lf 16711868629) (lf 103363488743475) (lf 16711868629) (lf 16711868629)) (node (lf 679987) (lf 6936669404126758780942) (lf 679987) (lf 679987))) (node (node (lf 52228882915343) (lf 16912572540) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697948) (lf 6420241649148895789096) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690034719) (lf 990890336124108848) (lf 53332690034719) (lf 53332690034719)) (node (lf 68727732019293) (lf 8781541973183208931348) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3288670217) (lf 1080959575597277230) (lf 3288670217) (lf 3288670217)) (node (lf 127008023060679) (lf 9372080988917983051816) (lf 127008023060679) (lf 127008023060679)) (node (lf 134156258156770) (lf 8190993954647226564616) (lf 134156258156770) (lf 134156258156770)) (node (lf 70926621089857) (lf 8707800048277673082928) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 8191291220809935880252) (lf 1335435)) (node (lf 7315267629) (lf 963872584167505978) (lf 7315267629) (lf 7315267629)) (node (lf 14027399305) (lf 8855473077860397006892) (lf 14027399305) (lf 14027399305)) (node (lf 8121016393) (lf 6936768480020026228744) (lf 8121016393) (lf 8121016393))) (node (node (lf 1216014783430770703) (lf 3359031) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080969475564880044) (lf 1117024658312331376) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8855446076609906966728) (lf 9372081019704308629600) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773452463) (lf 846773496364630064) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393353) (lf 3285391) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 117661166649416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117010369560772760) (lf 130853897338990) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 7852433461) (lf 7674737325460087685134) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671595673) (lf 1080949681804935196) (lf 10671595673) (lf 10671595673)) (node (lf 12819226783) (lf 9297942731852075089960) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918370892693662) (lf 990900781685899334) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104127525053) (lf 8191147086930162090010) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 8707800060372300988486) (lf 2617319431)) (node (lf 129754989961356) (lf 1135012668542779456) (lf 129754989961356) (lf 129754989961356)) (node (lf 1695883) (lf 9150620984139798331438) (lf 1695883) (lf 1695883)) (node (lf 13282196226605524254760) (lf 8117459179931387346952) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 14161240211) (lf 3227975) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 95668786282536) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995624981) (lf 1112467182413004808) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926084202545) (lf 990900779068653638) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 8043492070650799079562) (lf 3383707) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860085) (lf 139654620758136) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 1071955127135223822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 9445732842930482954254) (lf 2089207) (lf 2089207))) (node (node (lf 6778363945) (lf 837761898996252712) (lf 6778363945) (lf 6778363945)) (node (lf 12953559217) (lf 8855301938875533361192) (lf 12953559217) (lf 12953559217)) (node (lf 15101321425) (lf 999920075568562268) (lf 15101321425) (lf 15101321425)) (node (lf 141304358887615) (lf 9445624763136495632410) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3522841) (lf 8707863116264642429008) (lf 1122313)) (node (lf 97318524477583) (lf 1008922874092453972) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465223) (lf 8265042170506912530496) (lf 5436465223) (lf 5436465223)) (node (lf 13429788193594314408036) (lf 9445732839631948070920) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117110136316053) (lf 3293521) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466535) (lf 109962706092076) (lf 1466535) (lf 1466535)) (node (lf 1761367) (lf 1153019920025387016) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 1153043559793819742) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537312397) (lf 12886040640) (lf 10537312397) (lf 10537312397)) (node (lf 106115557138605) (lf 6862963500321660567580) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103053766813) (lf 990890334647713818) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114833147) (lf 9445525680646158417940) (lf 17114833147) (lf 17114833147))) (node (node (lf 15503515811) (lf 1026915282369413164) (lf 15503515811) (lf 15503515811)) (node (lf 116561924391044) (lf 8486529186987256873000) (lf 116561924391044) (lf 116561924391044)) (node (lf 15772442787) (lf 990868892963012616) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808609) (lf 8191201142220318539824) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 900812294652502148) (lf 3162411) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 91882494649641645491191848) (lf 1080987065200279648) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 13893165199) (lf 9150611991234194735176) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368015970476) (lf 891794099475628052) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429642887) (lf 3375457) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 123157382692916) (lf 3825541145) (lf 3825541145)) (node (lf 15101255833) (lf 108861046964275) (lf 15101255833) (lf 15101255833)) (node (lf 2007251) (lf 8707556835206096961550) (lf 2007251) (lf 2007251))) (node (node (lf 10551960965571011592206) (lf 810731505138958360) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592315) (lf 7379472340983537303592) (lf 4362592315) (lf 4362592315)) (node (lf 52232909938719) (lf 1153057306105086000) (lf 52232909938719) (lf 52232909938719)) (node (lf 68727329366109) (lf 8707800032884510294036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101166882300070) (lf 1144009971319988270) (lf 101166882300070) (lf 101166882300070)) (node (lf 1035941177416278150) (lf 9150368781461153497132) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449927719) (lf 6493920521460625080328) (lf 7449927719) (lf 7449927719)) (node (lf 141304359002361) (lf 8707854091473201627184) (lf 141304359002361) (lf 141304359002361)))))))
set_option maxRecDepth 524288 in
private def p35553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a724f5c5d50c1527a63178a950fce29ea4d9c635152e182c2ea862f151d263616c82d705aa0bcc1538085130e29f43f9810f153621543af8833065e1f2c44f8a230d320dfc4f981d105a5261e34a860c91630bcc1538085145a29243f987fb0fce295c5288a590ebe0cbc3e58a1b0d2a1a641bf8333149e27ac0e9827905a622c41d649839302440c4c489830ff61f9c4c789950ebe1f2c34a86231319227649c8898905f1dac3e6482d83a6074453189ed0c1a44a434f8a650fca29aa168c833113e0b4a167c43900220b3c284851107bd0b3e39e882f0ea620b416882cf06120c5418782ef05ae253c4d9850d0a0229745038a33130e29b438f80d3143e1fcc3fd87e7066629dc5398a79057a1d7c44c87cb10561a64459889c93671cf44178753061e0b5c4a7898b09ee28cc5368a470fe61fec3f38a7714e629e43af87cb0d2a188c538498b887200441ef498594d21fcc518489794261fcc501482f929e1c8c393882f140e282c280862f140920be39380110e461c94390894f088610e400e8017105e140427e850500f6159c0749117112e29843178a44912f07044c58a93149a034c2a380631c0d216600f80170f961f3434c869509da443a417c94f0e460704537482d8e7a253c16b82ef061e0c5444b882f0a1a13dc2848a471466261c50f8a6d00c60dfc19987fb0fe61f9c5398a7714f2043c3af88590f9620b434c88b5113b22744f7482f929e225c18a830f05de0b5c16a873d010a20bc4c28a5d1462140427e8a4514be018c3fd87f30fce29945348a6b021e1d7c42c832f0f9620b450e8699116a0dfc19989ed113b09e41d6489786120c5418782ef05ae0b5439e808512fe280c503850109fa281450480630ff61fcc3f38a0f1426285c087875f10aa0cbc3e5883314021a6434a889f05520dfc4f48a0d03a21ce4169482f803a0044184831501d20c3c4a780170e3e225c39c913301a620bc280807b21f6330a417c2a705de28cc4178a1e8217226441588570215225e18782d905ae253c041889d136628cc50f889703a227bc13a86970d3e29cc3f28a789367004421c912a913b44b400e801106120c5407482db05ae02140419131033a26ca42ec2a70fce28ac417c10b0666217415e882f113944ce18a830f05ae1cf44c0898d130e13f4897c98922061fec3f3898f132a1d7c34a87caa25b074c8968897225e287e16b82d5010a287c197876b0eca29e43ed8a769367005c008898d14e226cc069850100f6293c0319118a263004421c9131225629c2898c1d3225a225c89782d705aa110c21f8085143e0cbc3b585bb0b2d44be16b82d5010a140427e86231492286c3f3832f0ed62962896c30f146614043118a2c912f1c7c153831505de10e4008837f06660b4c44f8833112e0af40698987225714041ef512983c61a5c306512790b224bc45a51258e421d4a891c3970ebe44743e649fd93fa279c1048a2aa243259c4a4801d0022252c07280d10b76069c88c894ca23f1d7c389511d888610fc0d28598a2371cc41645119810a020c6f48e0902ee37f288bca7b0382282288ad1150ff61fbc51f5115946a1fc454251138ebe1e8411887a4a22328f43fd8a82a21f079c176510d8fe629fa885caa921ea289a2cac595033944261b8817293bf277c0df81bd1415277e4ef81c113a9441e51b81bf13b1441615582c485930aac16451039312264c3f98980a203047403d50ff84463aa287ec7f3155143ee0318962a1f324fc47242718ebe1f2a137c26f05c609c287bc5c70236058c0dc4851923e2142161c2ab05851eae3d586fb0f4d43d61568765065943ce39487a921e31c242fb50ef855a0c9a876c72b0f5143ae1c083b38766426616988b1a13222c25e1c74103be17743044bc197862eec3ef8bc0a1d3319c64c87f71939439e16b82e3040532ae6358cab0fb632b2872c4db0ad1438e0b390e1806a0222403c807072e1f3286fc15f010200cc04443c7878e0ee4176490b89d60ff2413c82712154376185820521b70b8c1e6507b88b200cc0b68088911700d483d425d84ba0b4c44590d9925e228a86bc081006a115404550d595562a0c3f38a3ca1a70c2c18881b6840f076c306420184020b6410350d18106029a867c5bf0b3d43360f185d50c11432e4f086211371432604180a5014e01e403b80fd073e0c4484050c7881642a2843c081210d4316499887ea18707dc14050c1923e23ba85fc1f5039142f601481f500d142ee4138886a173193c22350b78dce129243dc8fb10f542d636c864f0cf9220649a8880a167094404e50b1907e21ca857c09d2113422444050ad88f2128a855c539088d42a60208068a14f19241258210a14b0c440ff50a39272249a45dc9331175428643a909f926a20da84ec6b50cc1426e3238660a13324fc44f5097808e027284ac44d0db2424e23b84a28b1b0e8c3af858ca12302742148210907f24cc41f508f82260bb2846c93310c1422e4319089926a2102843c44f011521de4958876a10b11e405344a98bda1982253c4a7086612a2841c2cd05a20ec2401c4ab09c5163639f858d10061f32840c74103b60bb283fc39d0ed60caa83ec485015541ee22a83e0a0f341e4653862917d141e6308861717dd41de3088615190d32460ed8608991f41dc6478619192141de312861319250ebe1788333075d) (ReplayFast.packedGroup 6 0x33c88c84fb21f51e9e18183cc83830704167459581e603c44d641c1838213064bb87e912e107060408295046d06fe4b481bf09820b3c3fa87eb0fbe1e9c2ca81c111c627a44f38367130116564e889b9139a0d9c33a87aa83830b3c3f589770f4e0b3c3fa81bf09821d7c2ca89e306ce1eac3d286770e5a2a3c0e08a0e8b2b1e9c1cb873f0ebe1f2c0df84c1059e1d1434a85950a3a1cac3d28367219516563d383970e7e1d7c3e58695037e13041678595133222dc39587a506ce254a4ccc3970e7e0aac1818858916f007400880e9116e1eac33a90ca916f021445b835906ce276c4cc89d7135227544c7c0d50a92049c7a547a7859e1fe43ef87f5037e13043a2889913b228ec52086750ebe1e9c3d083710e5614742ca81b2837f0b3c0df89bb131e27ce52087f91511263e16781bf0e8a263c4e38a350fee29fc31b862d13e6292453d83d90a3922d645a892d925e24b24c7c2cf11321d7c3fa87f91476261e4e0889f8e7e18843168a39146e0d5e34a85d50c120b8c3e541bf89820b3c0df898713e2227c1ab898e93e71cfc31b86210c5a292453e8a7b0d2a17541fb860693e327a454487d5150927a63f587df1559263e458898f0fd628a44d7820913f526be041828f135d263e0418a21077e08244d789f083cf007c00b86950d32079a458c8b114fe1fac55048b18fd21fd4542489f916206f444f4987859e13040df8363131e27a44f987df130d27ce0de8a1693df26743ef89a493d31cfc1cb875f0f9606f450487f5141e1a543108a0c931f0b3c26081bf06b2271c3fa87df13a60e5c3af898e837f08644b487f50fd61f7c4c681bf13a2274c3d5875f0cde1e944e4872d038626f20dfc21912d21fd43f587df131a06fc1cb89770e7e1eac3af866f0f961a54310862d151906fe55687ab0cde06fc54a498d888a10e45528aa10f561d7c33e89898e521e924c2ca7f0fba2a224c1c20913e113062218439099a15a40b184c091c71fd43ef8aa5052a279a260c2cf0e8a133428e84390886159c2b484c1116e238c4b487f512a626144c148e39376238c5448595036d238e04087f9112e27643cd823e916f0da41b888b689830b3c26684c10fbe25a2260c4390886159c26089690fea1fe44c486fb0ebe274c4718a40931326243cd898d147619bc4f442cb85560b2a4c6c8e511c626f44c689cc93131e8c396872913da26244de49ed8c5a25b24f4c219220e27024ddc7df0fc228d24d7c69904dd263e4df89cd13a61cfc3e58699041226ea4c6c66f1313070c4e4460d810a0ab430648e391ca08640de89df141e238c50b4987837a28224c2c29512e1260e040823693030204552898113cd23961558303058d225e4728896930319d411e48e58fea1f7c3fc8a4113b228ec3af86750f45238e3af866f0f4522de4ec87f913b922c64e387eb13a1227e50487eb1425226644b8a850fda28d244bc7eb0ff228fa42ec73f224516561d1859490af268c508808510ae0d3c19e910a90af268c5088081003a00444c880e3019e39f2419c72d0f4920c647383ad105b20c445b482b875a449c087460d87220c9a2cac085010603f42ca42f386061ccc15582f2859f0b3c4ba42f386c60b12167c94f087e005c39e82cf09be0bcc401882b0a1a1c9428483fd140a1d4c50482d9061e188c5018a0d0ff61f9c3068a0f0d2a285a415c80305e60b3c39e894f1056282441687230ea60c3c50188970ff61f9c5078a170cde1d7c3d084c10f4520b64018a0909be007422184bb0e7a111400f8a0b105a1d4c16a82d7061e280c44b87fb0fce283c50b875f0e261f2c34a85e0905b1cf437d8721112e284c3f787d9141e285c1cb87cb0d2a185c506482b9006137c21f80170a220ff45028623141a20ac3178a0a90571cf439189eb05b21d4a401c73d0e4e0c243a942f38e7a10e400882f30ea61c8c39283e485e7253c0fa82f28e9f43e442a44c1888610e440142f3859e137c00e84431162143425d8511062a1d3c18782d5129e0bcc39e8445087e10e400f801710ba100c4c084c1220626243fd87e7131e26543af87130bc219bc3d087a3100705a42b444c185b20b5c16a82f3054e1cec04280f30982297c41689850fce043c53588550ebe20cc197889f143a0dfc16944c181e60a9c39d808509561c7c069810d10aa215c419882b11ca22644718803057a130419883330b4e43bc51049818e7628c451a898109561c7c06980f3021a215442b88331056239447188030b4e130242ec8b10a1a144418a874f061e0b6416b82d5129e0b3c39e8085135e263420d860b0e120cbc4c182f3225e03cc4f4898713da1f9c535871f01a621724f6c1c114f527a64f48a7f0c5229ea4f4c7fb03822a3a4d7c41313d5263626f801d088612ec00882b301d20b6c16b82d51306263489789af1366180c34a87130ebe44548868aa093670b6416b87cb0e1218224d7c443087e02140418597033a27a43f38a5f136626ba4f4ca6b136e26ce0699118931b17e416c82d705aa02143058709065e26344c487fb0fce263c4c38994931b0bcc39d80f30382298453d871f01a61fec42e898d151d260e0e08a3691630c5418782d905ae0b54167873b09be1cf44a7843f002e0ff44c58509130603cc4588623136628e44f5862f146d26ce031843f002e0ff416c89b3131a27a44f58a7d0fce)) (q (ReplayFast.packedGroup 6 0x1d7c15e8291144e0dfc0f385070a2613ec533899114ea12ec17d80f30e7612ac2dd87cd02160b8c1d089f9130609ec37e872d0c1628441f38333106213924c1c73f0ebe111421c87cd02160b5c104c2dd05c61c4c2ea85c70ebe26143d041e78e7e0a443af84450872079c0ed85c70b761f3416b82dd04121e844c189858cfa444c0ff4983887e005c2ea89eb0e2613a41fe420994aa1ca43138a9083cf295430d8a9882171d7c39f8445087e0822067c0cf02160a9a0e1c7e50fee06fc1678aaa824f06fc09381c3059e079a4c0c1d7051609aa0e1c127038606fa4acc6d50d961afc8314897802e00441abc12100ed070e185897103860b1639e912483870d5c4ba4127824e225c1b18367037e0a5c18582c5130219bc0ff81db12b225b40e1861313c1260644b81bf052e1bd4100897b887e10e44bbc423094125be275859892d304840d94897912e0b12471c4c30e250b160df82cf12e9049e0df812705560c1439682c4824f06fc09382cf8e7a0a46189912484131f3426081c187421a92093c975037e07040f3830b11c60e5c1e68291024d079e0f38a7f153e1fe451d41e7a22225a43fa8a34824f0704093808521ea06fc0f382cf12ea1ca40df8445088610fc21c88e312d21fd439f875f146a08243d242cf8ee606fc2228443087e10e453f8a9f0fbe1fe4471898d14761cfc3af82098ad20c2c1cb87cb079a0a2c0d486a50a4614740ed83f713d5079e16781e70fea1fe41048a3b06160f341cb88e283cf079c5084209859e25a43fa8a251476278c145820913e90b3e1678a0892d31fdc3fc8a7e8ea70b8c16b8204838307040df875312ea225e4b487f912bd1d4e1858397052e0f320e0c1bf03820c2c4b741c183824352093c1bf0e56049c2b187a50f561c0c3af8753112e070418588e312df0a5c1e6894b85c607fa471c9850fea1f7c55247538ea606fa44bca8314222aac3f18a9f0cde19d40f3ca9103862792093c72b010a43d40df81e7024e25d439f8752824f06fc09390d510bb1cf43a9c3130ea5049e0df830b024e0bce39e8752824f0c2c221843f010a2a0c5138a1113462aac19e87e3153e0a5c1e68395136a16742be81271f59079e39581e7037e21743d287ab0ebe0bca42ec1bf0e56079c185808521ea020442e875f0f12225c5108a890fba29fc14b83cd047a0e4c4c189dc912f0c2c04087f50fbe2a9414b83cd047a0e4c4fe485d8e56079c04290f5037e1e8c42e82f385e628243ef8a1685e70bcc3fa87df154a0a5c337898103862a52179ca890fba0bca42ec1bf06161cfc1cb87cb079a0a2c36d829111c60d5e3fa896883cf079c50487f91405079e0e0875f0f46079c51a87f705e729fc3378675059f29ec0e189dc83cf1fd43fc8897147619bc0e18a36837f079c17982cf037e07043af885d138e28d43fb8a7f0e7e18843168a7d06ae29ea437c72d0591217616787f9037e0bcc0f381c10fea28ec3af89868c1b060416990d910dd07064dd89f2837f06fc08d81e705e60b3c16381a9034a18341ac894b038225ba42cca1701aa29aa0e0c11b088610e427c85030ad207044bb460d837e06940d4812303ce0bcc1678443087218344ce89ef0fea21741cb875f133e13e442c85690f4918360df81e705e60b3c306896f90ba25a43ef897a8c1b18340df81a50352079c08d82c705e60b3c221843909f215a43d5897712de25a43fa897092ef02144e389c5137a269c4c789be92df19bc33a89de9163053c74a41e785e606fc1678899116227c41cb873f061a04544b7911d0f9a1f3c38581e705d925be21c8011116f13e428183de90b31cfc221843f0df61c043e688590b310af61ce88b6854f0a9c15e42f3837e144c17982ce89831cfc3af87c885e7253c0e0c63712c506fe16781bf03820bcc4c984c10faa25da260c96f13a62ab43f68a41098229ac4ca80d1035626924cac1ab14d62ab42218439010a020c2b789a50a9a3d2c77785bb034e3e140bb89b693270b3c0e082f3037e0074008899313a62ab43f68a41098226524c9c2cf05e606fc3f087d5147e00740088993132b06ac072499393a2141c31b8a5692df264c3ea899485e7252417981f5129d0bce4b781bf002e004417984bd035601d489042c785560d8c181872d058d0bce4a781bf12de0bcc16749678fba25ea179c017002201d40d381ab0b76007431b89670a0e0bcc50289ab1336038c067911892df0704167895f12bb1f844bd494d8e8227aa260c5070c6e29620e0c1bf0b8e0b3c0df81c1098216ec3af873f100e1f341ce83a1129a27043fb89cc929b253439487a10cee25743fb88e3944a238c4fa495d8c6628ea4a6c6330c5a2a3a260c75f0e7e16ec3e687c905ba1a542e384c10e5225344e586131391253639489ec898313042228443003e00743d0866f0bc21c4c25d84fb12c6253c317896c8983141c4b1894f0c4625ba0e0c1c10981238e10489e289830b3c260889f913e1fb43f48a3a913f2a843fb8a3e898325dc0df82cf0fda270439f889f0c421c2451c86950c120b8c4a641c18382254c16784c111c626bc4aa494d8b761f3a471c397116e08244ae48b7810a0d7e156876b065d07064a481c1037e0b3c1af89710c66253a1afc35f06ca253c008801d01c60e5c39f8017077a16ec0d387cd0f9e01d438581e705da252c4ac894d0202) (ReplayFast.packedGroup 6 0x3c947888663121a24cc430846508c23c8c0c58ef91cd602044cc814d02923c8483d8eea933311942308f2303163be40ba8427133127ae266856893d3122c0ba84610326061c80a89af1f72243449988611d82020c2138319026205340a4904520f63dca475c8eb0cc5279649a8243111e0a0a4e5c87f126622324cdce91084e23ae4cd890c912724d4475448b88ca118c4e0846108ba10a4213889313963c9c7928f231e523c444e387bd0cc63c844878913126a247c447890711de17042ce859b086a110429c8ef9029a15542ab848b097a13b469a8d3308ba39ac4f28df1005a04840db83a512fe0a1402789e783d201d24f2d0c304861aac2fc81f70c7600d44ecc5e307c9272e23189c11126118422e80831396405480d90191b0636044db89c70b82276a4e5c08308c62704449846108ba27144ec8e411c8a33446698e47139617043de89db8b3a166c29b80a501520154029826912fe277a4ecc0831382118422e89d913b626bc4878935111e02a44eec2432185276623184611382224c4ec848904ee1eac37a8b3893b7118c23089c111262764041845d0b82276c05280a900aa014c12189dd0f7a09a42ce859b0a6e14e43a190ef13be25fc3808d5b0f52278618c8b0e93bf1d0c0db85050246205417687010f51277621484271b52414c6d3897f0cc606dc0da890d121e2444081814702be054c499893512563ddc7de8861111e213c058802701ae0a0c199813293b7118c22e8ec50f7a16742cd8435088214e43a18ec30106117421484270cc624344898ebf1d2224cc48f814d10fe23bc2ab84bd13a602ac355800f00aa27ac1f249d988ba275c7628ec7138e3b024ebc083136a003c05249d5922643042aa49d38852090c4e8c31904252736296859c939739047228e47138f14b43de85b30b39270610e821f202d224e4e08893138d27262da89c8938f11942308f2308c63c9c3e9845d0b76272479087ab138d272622c81670a5a16742b4856d0f861cac3d149bd810226f2449c9c1010210a44498663121e24d444787d308c2117405280a9001e090c4da82830f560eac80a90130b76271e2d58b2c93831194735845d1382376c4e2c0831379270621488930cc6243c49a888f1d5e0eac4dfc1ed0509224e232845d1e4a405c04183ab137e029400789b5208e16ac44949bf810611744d68935111e0a0c14282430156012c0f68e42937b012c052489388ca3c94041901708c241344498147029a053c7dd8f75137702e429c813e91271194792808308ba109c2aa88f111f6224c1418243015126de80d87bd203126be214904d135e40524dac4590106059c04449af8456198a4d6c90f085226ae3318ec293530a144d3c95d11bd16863a1873f0b4126963a1873f0b2d268e16f870f0c11267e0b481b8933b07b40344867923e219a4cdc93310c2266618c8130932b1ef42ce4993806201ea3c9c7870f261c4a4c8c051082a0ffa4c7c26b0d5526363a885209317046c4c3c4d501c9261608d84d5017200dc0724983887210cc05249818b3e23c24bfc3bb07920bb24bac2b1055e008a4b8c1f7158d259e08f807692bf206c34c881492bb23ec44949498792206a49ec1930b31245601b845109b60f7a46ac18d03220bb2459c03107c1167e47d89148b37167c21d859a913f10f42208598905f1cfc1ce882e8f9b1cfc3e6489b806210841f14327855a0c9a44cc6dd0949216644f8a3d15521fc454f43ad875a226487e8a8290af0b6c16b819c907316d42b6483191aa10c2415c5c70ad90c9e1cd8326900f24ac41c45959082158649a890e81a31f4c068431f8e4a2172154c2a9063d110e49f893c875b226451e42cf8a5605dc09742c7816204ba15ec8bb12190a460408eac85170f3c235804707e2026c0e1c8bf1256210a0dfc8f51266235a0d6c11d00ed069e497889a824f034c15340d1834e258c0df812701a2070c2dd85c7059e144c27d828b035a09dc39f875f0b1a13043e686db06fa1eac19890e700be25244af82fb0b2a20aa145c127037e16ec145873f0ebe1f3416b894a8517049c06881bf03860b3c0d6420983ae09ac16b81fe83cf0e7c13541c38b9e16ec222843f06160a5c37986f503fe0b8c17581d703b60f34355878b100d069e202898b024e173c0df80d1059e1cac2b0850709e610fc222801707fa069c4ba896d0c56258a0d6c95f12ba25d20d3c66f0f421bd437587030ebe0a340d386aa821722cc1d640d192e2049c0df8445087e10e4041801702160344284872b0ac2141c27983fd03ce1cfc3af83970f4a1e844c0827106ce19f435281a783b627aa068c10b024e034439f875f0b76201a068c1bf0216049c0d5801d00220b3c06882c7035a0392068c01d002206ac07581c3088a10fc04185bb035a069c1048a6710ae26d41da80d113021a9a104c1a7035a173c2dd801d002206ac0758445087e1f745358859136e1b3c36880d11eaa0a2c35341e792ce25d20e1c9a30fba2692068c08501a2173c0f381c31e921af47a741c382ee070a0f3cf8f0d7a3df2068c0d101aa25fa0e1c0830102398a085c1c3024e06fc1678a3d0fba290408587290c4a28da085c75f0e7e042c16b85bb0f99042e1678a3d021618c4516410b8b76141c00e844309f612ec3af873f088a10e43e682090215070e09381bf088600743fb81c30e7e))) (q (q (ReplayFast.packedGroup 6 0x28a48098779203616e44db4a458aa2276e44988d8936f0c54808846308c2405480b80031452404c3bc89b7203611947888083203236046c1845d0326276a519c90f126a2362514c3152022118480a85af062a404423090150a5a1194788808308c640646c08d8300061dcc22e889988a229122dec5bd11310c5618a8003149a28a45198a570f02173482a4a57946617348254a29862a11745148a4f889e27ca426c83700df24d4426406d80de00040364a29800629345144a45948a159a526c315135f117420e89ae948f00dc1f24a4589b2132451c4a41899a159a51ec92b109d28b60588132945716c4225852d0ace14b42d881930b3213d44d74a21855a0ca218ac00304ee288418a8a2d140b116450243159442000c22e846508c6118451e8a2b148228cc0408773032602a4052805500a629143c08da51b46414c18a9054948b064c6cf8da12092412c18ac97f04d217043de8815036e0c541764a41a08a1e048264a3f8096434251eca21142f020413b8459142d20e62968838947717142b64a39888e28de32b86550e2528860018a21145128d60c9895294671dec518c77d208d28b681f8781207528ae79287811e4128a676187811d7d28860018a211d7a11847604a2789a215c2510cebd08ca39ac2318a210ef63b0a510c45d032614b45104a2389ee2052510cec712a63b1250fc03108420f82245c099208211b481e409988c61184827400388ba122c00180991e22404423790151d5e28762278a1e9423087c3314099844e0262502c081142d26be22585c909410266001845d084e0264502844f21be28442378a1d144226bc8228f731226053c507c91f11de283a510ca050132113c22e85bf094a0264502800314222874227847108de288436e87ab15ce09dc11c4a2188ba413c50fc5bf13e52876227808104ee285e0b38a009427427c4874a11889e437c22e8429084e3c9477586631226247c4778a0d1e42053c507c5550b4627ca506c44f141702048714a058132000c2458429084e40fc78f8663121e244c49a891f106e23bc4ca903b08aa437c7b7814f0aae12f401a83df0842101471e803b004e26724cac08108b2438a4a9c5c113290266001848b08ba3af404c8e6b08de254a4d6c7c70b39254e13b823d12a62b9c3e987ab12ef112c2e4897692a709dc11e895315ca2b9c4d686dd20a21eac124852d08962b5c349c693088d26b613b826f04922b5a04cc003135a24d44478a0f0916000c75e8e6b08de3b042df84711d8a26b449a8841141a11741d283ab1d8e1b7450284a502ea10dc04c82431415283e14182491cd5283601d8dda94171b74504c7bd0d4d281e2af8446940b1b743de89c7102e167440c876314071c843d449fd8eca0ca2443c153110e02224fcc9d11336198a455c935115527d65dc8333175d27a618c89d106a621fc49988a893bb169c2aa49d389b603924e8c42913a127064bf81b69337431448640038106122c13b899b000640442278a050006266c2459011089e437c7b090170852274c0ba81871f4e27c44e0886b0cc622bc48b49d38106117421480a5001e421c10c8663121e24d444789dc8007266c041848b04ee117400181471406020c4e981871f6a05340a4903b20f63dba4e9c1470106275c052903b0032003c0a680891f6a221e21a813e8007122c4cd822708ba10a444381750326061c4e9844f21be000c4d7866308da3eec7ba905313e22184499888d13ca41544f3c5d31131000e4cd848b044e221c0ba8193030e274c22790df010611744878935111e2794001804b005a43440448243033e279c14049e5889e020c3e983ab0506090c842800f136a02243d581a11635000e486893310c21174001846d13ca27c44fe89e91f7d27c621382c693cb27947bc89e98ba612924f2cf770dba3de2001c90f126a20dc486893310c211742138fb91c8241444f4812f0ba6000c00389f093a710a4213903f11d63ed2443c48b1336089c041845d0852109c4eb80a50152003c12189e5089e02240af815313ea198c7dd8f750162274c443831911f621a409949f5884e243c4898935123e223c4778283075627d42d185d30aaa412a4fac45d13e7107425049e983ee39024f2c45d13ae26f41138429084e40fc4f28e3d2076198c1d2890d1222244c499892b123e218442788ef0aaa168c0da81b702be054c0818f6f1f6a26ae058802702660ccc06b499b9d5e122c4cd814713563af44f981871d8211b47628e9113d2020c22e8429029a3b0c75f866308961724486890f094a24cc49a86dd10fe223c76389d3075642144fa8284935727a4041845d032626b449a888f1d7a16fc05481b504860e94141499b93d210a44f98175030e266c4d549f3941227cc24589e91d7a09dc22e89f9140e0eac76085c908da129476286dd1d8d28264f9848b13d23af413b844b140f3b042368ec5047a2b9457386dd0f5527ce4f4808308ba064c4d680a9138a24d4121888f13e60a02502c1471401280e2278a01847202324fecfbd0dba3efa4f2c2270106117421489e5207d27ee121821093f327a4041845d135a24d44478283050a090c05589f5809627ce0f68dda93bb020c4de80a913ba38ba4f8c069080a12824f2c6630152279448749ef911e430a4f6c91f115927a61158ec293330c641a9448b885211944e0848b13d2) (ReplayFast.packedGroup 6 0x9dc22e88eb14560f3403a906910c2113c4cc822713ce054c83a8fcf07561df443f80a902ea0c5243fc24313d121862338eda80eb119c2348a2b079a09dc22e8429045627cc22790df1332054c4f389bb0cc624344878933126a218443f888f13a2012c4de802d147e05d40cf824313e201d41d589ae93a3117422789e704ee26640a990df01062744054817513ca27c2526c7690f9927c67e989f11f2127461218a4d075609fc0fb89d11c3129364e88fd2946b1e0433149f388ce11a451583cd0456119c22e8ed3120e168c349c44913e50f3613b8a051db611742e4844b094a1b7413b8a05079a05d40c3822b1dbe0eac3bd83151d2d0f3622e8277140a020c054869304d21a6411e830d0abe3b7c115827707561dec6078c2f18360f343ef830f185528ae22e9073045628ac83589070b46293c76e4a2b8896020c8718edc91d70d4c041827708ba064c052800f11d6280611c908693df2fd45ed87df17ed276628190ce937f0e8413648eb88ba0d4c13b89bf047a1e9c10e8ae48f4f16fc0418193015209a42de830d10020294007801911d61a6421a8539219e12840b984f5023606dc3d380e88b7b28d421a85bc93ab1eac11e8c26937f000c2348ee108ba0d4c4008083032602a4001846904563b5c3c084290cc62434499887f13f520060418193015216fc225852d145612942ce85a111d60e8440049bb8ef61e0483649ab809600bc03a469381061a4a4ccc44f01022802483c429084e1e044ea48ef8e12195c30586aa91d702a434c859c8d271a4c054432b855a0caa456c2b301d12006400827086a7000c234846b08ce117c13b845d06a6361c789901f2046020c0c988ad028e3ac450280a9109e09a42dd830c915b000c22f835308ba11ac7898467203e064c4e28e31010611a481190211b16361c13b8429084e3ac450280a50152407402a8053048609a4176821f109e40943bc8663121e244c49a891f111e23bc2aa85a3024606dc1d281f704fd213e0c985c114cd0d4e001846b08ce117c4838f2d1e5e0d4c0c58efb109e051c0a4814d1cda3bb479584590b6a14b4872484f88be11ac2338f2d03163bec0ba822b0852109c42788eb1e55213e22f846b08ce3cb4736808103163bec0ba822b085211640b388390ee6198c486893310c227c483d8eec86a7000c234846b08be241c79884671e5a11741a981471cda02044df8f2b029a053c77d89bb1dd90d4e001846b08be241c797822b08d23cc42338f2d08ba10a42138e6d137e3cac3c08663121a244448989331256247c430884f115a23bc2aa85a306a63bec4d58df313920e944cc49c9824206da4d5c45f08d611742338f2d08d23cc41a98efb0b462664235845f084e0e940da81b702be040c4d58eec86a702040a985390282254c18b8f3307560d4a4dfc9c71391241e001846708be09dc48389d9137e064c0c38fc3140a053482b49d9920e000c233845f04ee10a421389bf02ea064c0c3905f1f86281410e905711d71e0447549bf920e020c001846908ce117c22e842913ae271405280a90032003c121888713b208744df8a5f13de39344fc8e14937f10a482f9057137e3f0a4f7c00308be241c23489d913de2932533c083014a014c02a87bd13be166c3a1897e94c727a46ae4a5f810602a413480a500a6015452f8db51b6e4164176877d14c60f248324a4d8006117c10e8083120e1174052800f0032221c054824313ae10a4141888f126a243c5268a5f0cc5293610e8a4d14cb0c647e24a5f8106029402980550ef61e046d78dad20ba25fc4ef49ef8106241c22e80a5001e006444380a904d2000c22f821d074a0eac4f78a6293bf020c0548269014a014c02a85c10f7a28d42cd853713bd27be877824304ee10a452f89ef0cc5298e04180a904d2029402980551b6a36dc83282ed0b82298609181b693df243c49a89ee94bf0ce411c8ada93b3020c22e80a5001e006444380a90486275c214906320b63f1c11589bf8f0227e2483c00308ce117c48381931d95241e0018a5f0106119c22f845d138a241c4ec89bf1bb9276676581471d9205340a78e9313763a024dfc9d91d963b3422e89c71da20874214877b0cc6245c4df8895915e2252186c1b503620c341e649bf843a26fa4ecc3ab08ba3b2c5308ec91da2053451a85391d25241e22e89c50006117c6ee800308be3b34001890713b208742148a6308be1e0476449d988be119c765845f14be11742da852d138e1684766821d08522764531c663121e24d444789be93b3117c041845d0ee61dec6de8898920f11744e2800308be3774001845f08ce3b2c0018a5f08be087453183ab074a2994766800308be117421484270cc6243c4898935123e20dc48388ef1d92155c25e8ed10b821ef451a84350a6e27643d4872903ee431c01283e493b320543a281f70816431c31f802513b1299622f8a650f023b32532c45f1d91298e233845f1d960eac22f8a6188ba271c7684a5f88d2117c7674a5d895e1c4a4eac9d50cc529660fb90c694af1d4440a4927924e1be218ac319084e0c52526c42904860a0c4478881042528a60198159017203aa4dbc3191c2926be0f4827e91530c647e44871920621c218ac35302624234454400388ba000c18a9017136e26bc80987792036174c5278eae935f26bc4dbc315202e000c8088461202a)) (q (ReplayFast.packedGroup 6 0x29ee2fe83f094f30fc453bc68d14eb23ec4604a738ef217448124a71817204fa487c3b7121d29be228803709b60f92536c26521a129ae32388a094d300ec04d4a6788fa0ff2532c265090a02a2531c3cb0369297e01d82590139293e1258bfc944f114451349fd88fe015c05549e7817203924d9c76b073a28824d6c2511439254e0bb82cf000e026a49fc64304a21a3a49cc1f903f60bb249bc47f00ae029249ac64704920842499c83f125f092450e492b807624a6124809c924f117405480a504ca015c8118469202123be02590c88e071c0c477480188be200203fc45f00fd249623b89e68b7b12042de49198902254a485c4811359240e10d90fe91731cfc4d9473b88f6242a271c73b09c51d2e39a874a89cb1cec27247b38e6e1eca3dac7370f691ec639b87b087e70f3c1f943ed879e0fb21f8c3cf07e122be309907687df0f3c1f743af86fe0eba186c2ad13f90266186845f0131217e45c885e8df324bc37c42d3925e0b4a414c8af10512226457888890fb22bc43e486b915e21aa429c8af10a521264578848919724d4465481f926a207a43ac93510e9231e48188c6918b249446249099272249a47ac939126d21b649f886c904324ac41048d39256242245fc92b117d228649988a0903b24cc40e48d192662462467c93311e91be649486f88863234421848cd919e10c2465c8cd0861228e46984309143232c21842d391460b4a411c8a105a50036411800c903f207c006482990520032412c82500192086410800c903b20740064a2b82a6022421a813e943b11ac84b497b8b9e25ea138c73f04e1285e3a09128941f1d0486642078e82081a0a0c085028104f6042813c828702140a14145810a0512051c0830145282e041907c8157020c05547c98e7e1f22197c2ad065d0cb6156832c8fa31cfc3e847cb8e7e1f2a09fc085027d0236040808c811f020404740878102021a3e7c73f0f9d030615880c08c171d04305460f8e82183a303c7410c0d28163a08c908c131d0430441bb855e06ea054c0830151029604180a49347020c842408b8102022a044c081011113c63a184f0814f121405347078e0e268a501c47913892806040907a93f32654758491f8d1e161c48e88f9923e23e24f9c47d088d066e298819a93e3104c48a49eb83f607e40c4818505d927a62e389e588a227aa4efc52d0b6a25be23d896e93b310cc21d85689243097c17648fb91f624824e9c451099a0f924e8c7af0d1d24f6241852d0b6a24f24e3c48504ca1a924ddc121037126be0188451099a266621083de921f0f14443c04d110d22a61db82630541221e02782ec90ff1dcc430c5e30ccd18e62fe8638909f120429685b50b3120f6040845902ce00b40444805915e20f2400c407092901fe204849480fb07d4863407580fa003c03f400380ea000c40290208d3b16e440c456585a61be485188a08007000c22f86cd202d029e041805504ce029a245c7290f51066e297871280eb01d4001819b0916066c363903e8917119c363905e861b122c233846920c1066e22f84610d9a413203ac00308ba064c03a880108be11a4430819b0f56297c04180a904d20874052800f003209dc573823d110e43bc58788a90d9629920cdc00308ba064c03a880108be020c054846910c209a410e82770a5a28142da859d047a0c3434e84470aca2b9c00180751002117c13b8a05047a16d410e880510fe2b8203ac45d0106064c0548243000601d40cd890f12a6277c10e884f14be14e41d28d5d1b5a053453143158a6e23aa0cdc45d0326271c18a40758006117422f86cd033601d46d1884e921f000c18ac31500e9229685d8868891b0b4c45c88a4833716cc001845d08be1b342468075138e066c0cb90ef1f760c6458549078d8e4192475c81714062062431c93510c521fe3f7906490c3256483348058d8e000a400c801207e1b5482a48018d961b34821431588d21b1c831407580ea40fc231905280eb1ad4366904080071174001846708d60d4c03a83151e2e287473447a788920f7a18ac07506a6000c23382770f4e051c18a89991d691e9e03a8353000611a4233845d0852109c18a902f20621e9c22782291002409c4f390330ef2198c50789129003285c3d3c4671d690c56041835304ee117418a8193014a003c50046939b1a363c176431580ea0d4c001827708ba0c5434985bd0f4e1eac11e8eb31d6e3aec10f8779184d1a4e2348eb8862b0d4c22e880080eb0d4c001846b08ce09dc03a83151e761a4c0a389991ce11a4e115846708d611743498f35120e168c5278e708d27119c235844b141639c21e6c3cd029a053c77343cd9dde052477e4329855a41fa18ac3530b7e1174349407586a6000c234846704ee117403a8147062a0f34430899906523b6c0c38805028e020c43f90850032003c02a8d171a323a5c46a81491d0a04644e9487f8456061c12184291dbe3a5c3bd89f88653051c04180a9014a09a400c830d0b92201409e813f055a14f41944861828e020c76e844f21be02247c7800f029202940c38fd0879b051c041827708ba0f344cc89e7086a112c4028187027e006405248059da6053474b43cd828e020c76e844f21c10c5604185bf032602a40d881b507260c3418a84a5094220144ec43158b7e10d42ce8599100a140c253407586a6020c001846908ce) (q (ReplayFast.packedGroup 6 0x194c223501f88a6111a80ec649119540464a686a49fb713a425d4987806e261a287c50f03710b1e23782c69f5308045634933926620d2076c3f103862872073c0ed0026039a7c7c12303713d8e0c380aa9e27114c2f985f507b2066c2b7866b088d362e29d8712975f115c33c879b0336111a4c5c03713150b1e0bb809a81270b1c758802d01260c6c80840939d620b1c01680931e26012c5d783569b0f12144de4baf88420b1a049c3cf1d62024c163845b005a022c1198fdb02be3d8c01581531f5202c40408baf028e361c6c58047049220844328883059e429c108901f2046190424084211c630f841ef84470be617d425885370e25362618981fe924f00c44934d85884201da47ac881214d12fe3c78712884b1e5433c431d80620c6e0908926858f3ac404984251c62057c7b1802702ce40740a98fa90a5202c45d781470cb6361c6c28d891b163e3c808847f00ae24dc86881750326090c163901f10d22194846887b217623a4107821106360c7421686490c962084811803d007e029c53688d51fb60bbc0f688230392071447a871d121212fc2ab85510b4e1e0a7c7ceb1084a38c40af8f63004e059c80e81531f5214a40588baf079e010440e8821111a20d4439886511060b1c0ba8093004e116c6c38d8b006a438c8558fdb11160f940f690a7080a01ac8118103090a029c05480a50a0e090c02981b7074a25fc870827e884b3c4c7188eb102a63ea40af8f630162024c22d8baf006a438c7ed81ed007609247c78425085a4396828809ca1c708cc86b50e18da2409286cc81b103243563af87d0a19f0e743b587d0a19b175430450cb8ffe1e9252fc47114bd29ee2348a7aa193090c14050c3814a014c17650ab8bc642fa851c4d507c9427e32786db0cf92b6e2388adaa12f219c218508f8a5202b4099502189061672556c52b106221ac0974a938ca61944539c4c509a61c4a4fdc5290265047e08f908e93f300c426a8998884f1cac3d240939d62024c37c4095880a0ffa049ceb102a63ea40af8f630162024c22e8429084e02540ba819f058e21a443290bb21ae08644fc8f130326407c233901100ae27ea259c4b3018127e6212846b202200d44938e31004e00ec4104927882a014403b4095812602547898927126e000c7ed4095812611bc80f847120463ac40a389f9203a10a4213902121ae086404a82c710d242342cf88e914e608e45498aac812b3ac486b821902a63ea40af8f630162024c2148425012e0254015882521760842842c5e320ff104c445507d8f7a165a83dc59f10492a0e058814b025d024e75886f901262a0c7898193203e061c7d4852b1d6205d481082c710ce21a485d864708620f3c8089077a1ae015c23f821913f541d641f809aa0db219c585c84501350b1e0a3815302be3ea41638f6295073ac422a90210c8e2c2c049817521be1be486b8f63028e054c0d082191f5214a40588a83025e24344398867086200140049069048609247ed85ed0cc2072435681e9054141a60509051a11208427e9c7790d96199a530c01900ed0f4e01d89b08127408458583d31d62361c6c58455006a024c789848514ca029c49b80a501523f6c04490d72022014c134814702a608641e782ed1f52191c29488a1121a23a418a8a73204a25fc53040939d622fdc75880930df13e4624090aa9f1f00a440e883510e601a40e484050bc60f827a7c24301393cd61ef8ee78e5e17da6d7c02b039e036c2f184bd07c936960288022862b1de4365866281273ac418a8e3121ae08640a98fa902be3d8c0588b0b0a5240841e9802b0c8e36946c6883110d622240978093042136967588455006a0f3c808847d082a01441ef8077153b13e41fe4315a04200ec18a8fdb1363087c6d2491989d60fea18aceb102be3d8c013803b02a63ea40588b0b0a5200d422a902107a6435c10c86471b1a0f3c8088315203e05dc1678a8310d221cc47490bb14e608444d882430b4e409454c841303d20f842f181c8862b40842a08a9d062a1eac4bc43158dbe24641e585c10f7a0c526d2c2491b4a210404e4da5910224d26c7c0b11b1b191c41488309987191c4654c9181ca1cc41839104985f048403a43d39d620f4c37c4c27914224321e9cbaf07a63ac481089f9203a408c0a9815f1f523d8c29480b10c863c4c49b9011079e00ac41888891052084401c824301450f4e8118c2707a52ee65dc8210985723a42a84c278d5e408260dc853122d0f4e8118eb107a62fde0a386f887a72c2c7588baf0df23ac4810815302be3ea47b185290c8600ac12c83d317eb08440048bb9911220c237cc455006a02221e9c0b10c8636146c482590422220c44290c511022084433890d12360f4c1e88a7d059e198c347831b063a1de43bf87b30df2250a5d7ceb1165b086486b4b0b93f2407256dc03b21652b5e1e581b6955b17b43324aab82a229c2554c5bb0b312a9612c821093f727ec8684aa18d56166c2fc84df07e52a763bc8a930b82409254dc5290261132e265871295330f2c36f82a093cf05444f34a978a72246254ac7230baa17da549c7730ef240941e586df0f7a205a089c113127129ce2d18a730aa915162b088cb0a8a198a548c90d09512a3e47d868c951b00c4544c051082a01e2541d08d0a522a0c0974a85a11a14a40998a838016228253ec5291459) (ReplayFast.packedGroup 6 0x477e1258212a3bb114422351db8896172425247b180ae11fc868471b8eaa1ec2093c71b05f60d2409344ff80a20ff427f8076a3b3112445948b5916a2f3c5e58613179122d645a862d0c4231ea45acc830c2e31fa1d8c461092206fc2c142fd8fda0bf43a588b50761475e2328495234202728eac64f0cfd474e3af87cca3a3113424f49dd8a4e27728c6c1770a56463404d51cf8a5a120422351cd83361e242b351cb8db6121435251c988c61ae424a5199879e46628e3d1a1143947162d28490a38717f48df51c1808229ec35c91baa37f18ec8dec827118146ee89c807ea3730e8c3e851b78b561af42484cfd8b8a33f28dac6410ee619fa8d9c2591082287237bc193036d138e37b84e2a363055c2998568a35f090c50e51ad888215a226ec03302da023a265c4dd099529c60ac8a70a357137c83e51a9915a124a8d3c16722210456091811505d941f6240907ca0eb41d441a4431886243042a750fb8a7243ea8d2c483032602928d1c243015106d60c581b491c7194c32884d989b2238a7b0c0271cf9041e08390df1ec1468642488e0a32f02c42948d8c9ec3041c04991971c5e3f647b080272341467e111919ea343438c86b9017043207d48cf5197820e024c1e7845f232e387c4ca90e31c661be486b8e3702a6086436286470bda38443308529184d465e0838b2d03ea00a4020809308be10148cb519f8d8a191c2f6919d8cc2072443ec87d122d466e36289d2a33329ec32188cc93a700a44e948ad900a2382129c64704a50f6e3de859a84a71b14020845f1002236446b88db0ac222ec403866104a60fc2083c4050126041c01283db1d3e376475788ad03ea010422f919780fa449e8109126915b3abc020821904463adc84f8eb914f6230c402807c820f041c26a83e50bc637640fa80291d5e01041e784d5023622b441b807c915b21d440f81cb015a22b24e9c9d3100133f63ca8566820f024c67e8405020e39f47578dd9004e01048cb81f500fa408641b883510ea22ec0e4861107e133f62329020820f041c2028093043233f467c8e7d1d5e376475b845f004e01048cb86ad0d721b3c75c8ebb0c9e19fc33e878507b2457403e83cf106e20d440f88bb015a02c41f78e8f09be14ec25d51979bb2009c04991271d5d44e645f88daa023193c36d8265090a029c808867ca24f117c24a89d3a272236a083c4050126041c26a83e50bc6274a67bc5610cc1274e36282231d5e117c32386610b3e237c24a454591b2158484d42558a52232a083c1070c8e088c12a8e7d0126408436280391d3e39a47578055079e33dc24888d911ae158445d866114f6178c75c89d314ca15148934cf7879e33e467e85a319ee3ae453288d5224e0f140918147037133de1e785fd14f622f446088cb11f633dc345512782ea064c0c38eb51d1e2ab60588aaca043117c230846320323f64788901519f7064c5324cf78f5a14942d185751d6a15fe0c99020820f041c049425584aa024a2a2ceaf1d660f3c2a2425588ca191c73e86c5092a236446b88db0ac222ec40386611d5e376402083f1004e094e30b90c6820f1b1408386c50c8e3a7c7348eaf1bb229b41e7845f00823ae453d85fd117a230445d901d11f6235c346868b0922090c2ba90d109063ad2083c4650c8e33dc67d8e7d1d5e37641e78041004e125446c88d711b6232c41f88bb100e026c1f780670afe041c04e825504a6207c05980af224e138a8cac281013e464e41f888ca32316cc2b6518f8c9e1a9a8c6c849106128a601a8a28a3171cc4882518983ea4622547ca8f11451d9684b813286571d941955189805217b403e9187a14207228c2c4d501d1460e2f1888a935704744d5518188aa27e280ec469203945fe00c80e8a2fb1754389517b8a6e14d48ae51798c8e087c8bbcc270cc145d63638280a2e7011c235809a919b22fc466517189de0ff2648c8030a3928a605c8c911451454626a9150a2df26f41cf8a3ea2db11f451c516b84a2027a8b4c647043e0842477c41b08fe01441ff88ef07f9459e028841b0e7542ce23890b2a2cb096450e476b8162207a1cec76b073a1f2a8b1c259215e2a928b0c233011541a612c9068a2bf14f429d915d8be617d4389515b906a22ec53d51599082158484e5157954a422450e515591f6211a8a9c4cd22a3104c1ef400d90ce00328a7c1df0bba06ea8a6c46d0d1916be2d78566a13b190c84e513f8062114c45983df0be62a4c89f8a72a2972a4c7184c2ba11a30aa8a4c7290bed451e23688a09243029449090d0a28b12ec389485390a623ca8a1c52d228316bc2b44921873e248289fc53d088d44f612190d0a27714b42235139900e01f2036c1f500d944de2e28566a26b1924108513380a601541765131a206111a897c45313f144b601b912b88a613541ef5129946e3e42893c48d11cd449625e80eaa20300bc880512380b60bb2890c4e7097544763278f91810a3e421cdc56f02860e6c18651198076019a848c5a70a9d3ac612490908127024c37c8eb0a22f00b40445115a1762092063c21b038a031c41051138c9e27ca888c45b04660232887c30b03fd44362378177013d442e0c984831389441e24280a711aa2712536c48514d9440e32986510e2543f639882caa1f7062c09f50f587e2090c2fc86a4a1c31dcc2a74aa58c922a92811c19b0e26))))) (q (q (q (ReplayFast.packedGroup 6 0x1d743d942d3860a446a022c043008a0b4a98fc6d30929239623590f481c31ccc07088e4a63b1b943cb867ea63728cc3315319873243ba425c9531096035a98bc79f0cfd28ae004809c9307061c0a98a2b011200644c1520b873e482a0d6c02f03594c563e081950b394c4e391885ca62305dc167908b248104ce2948319026622948ef530f83b607fa986c249238d1ff61d5877d0ff9471e8e38800a6170a0417c8282a613086455253078f3a1c4a982c05700454c0e277860505d94bee56d825125f54c064949257907e495a601c46f18054bfe12492fd92524bee8c98280a5f328dc8e752f7907e235c97ac40d09294bce22790de826314a418c8130a5e3015413651df8c92477a961c04108124b0a977c47f00ae24dc1fe817509be1612961d2c300fd275e241819313ad4bb61248280a5d70c1c16152e98502223c4ae888111be08442148494a5cf1a3496782108d23015c46f869111f610bc345491988f6246296bd2d701394b960288078a5c7011c53d4a858632192454252e181624b7e2948132a5bb14a405888630265276e4ed8554a5b709943d852d984c2045296bc84711f61a3a96ac01b17860ffa969c02900f94b46234929c94ef11a453b929ca59f222449152cd88e61064965c05107fd4a7e2ea8606909b11cc94f406b80d6213406b52c9881a4b12963c2b916094b16232803b092a4b0e4568068a583012c4d15087805a421a8adc0410816456c863499f877e267a95fc189035d4af6215800b085a04cc18c92bb90d24ae685d8214830b0594117808682670c640a68132817b02f40c2813ea56f0c1416152b582c20f0c1bd52758c9249d248fc0a521a205d4121891e8d2311fc46f88d711f6233c2c3858302ea137c0558403048617e434852b3834624da958c5a508c2125a957c03107c51ed61c787b4a55b121402b92ab8c060ffa954c4630d66125a953c6d3093547ee23591faa54b118c24a52898c9e115c8e78a4d088d250e4a187b2a1eb011c41f88bb21ea0272930c647044a0c6445190bb23e1468e22d8235011916de2db926089ff108c016847309fe4a224ccc02d08aa2662098d08d218a04c4107817523454a8e10f86cd0c8e125c90cca330cc147ee45d883f008e47ec04d84df24314a8623985c3253f105c250529d80820fc22d8c5b109414a6e2f985f52533066c2b35297814a06dc029805512fd4a562e684a6a52711242505291941e0f72947c5cf09414a360c38936a517112420883dea513113c20c84a0a50f10d425040bf817e12ea942c4130e754a0e02b873aa5031e5c33d4cfd8a5a0b3622b8cfc8223064c49b410982220b3408442f785ee1d2a93fc44f222d448e02c9122a4fb039c93dc7270612441293cc45507bd49de239847509e149d63d7868aa4e7040c28e5271806a0f928d4c03b08ca46a4033526f823a148a936c8dd092549ae36a849aa4d322b424c526780ae11fc1fe52658d9e126a931c41307b9498623a84a0a48f118c3608494a47b4314107507588a20f927b0c175141530063c887290e561e6c6004c4180620f92605c46b23f530262328492980705dc5344c0188a20f9401a8ee296c311441ee4ae188f20292247c16701190d361d187ce86972b842478ade86830d2c1a6834118812d7e5af833716ba0ccc5b04bcf9ec2376219bcb5f066e0cf46014b63a47a2f3c30c8bca869f00ec83a806886870aac1a78b6318120d0c5ae4b5f96be30041a38c0a96c70d3c19f833d16c5303615c8d44869f0ab41558c0d18020d3c5af4377855a0aac1bb4c0fa48e303c60483331819491e9238c0b067e300a923c3390692300206fc0df248d03ae0b184db006e03aa92fc4650139497634b83fea4b700ec0208d32a4b305a43cc856a86ef05a41e1879906ed495e46b8494a4ab235c24b4953a11a20fc2378952839f07bc15c81cea4a71b5c8ea525190ee2192927c95d03de1b4c140524d8076011c6ed524b9cca02c4731524981f2008a923c7330591491622188fea1d709e40e890eaa487119404f5241808e11ac050522588ca12525e4d225179148fe22084350dae19e291ec6330c3a320a91dc61b0c6218d45f4523988be125291bc441087648d63a0873f0d4148ce023803b1c4148c6014922f807601a2916c40d0076475a915d10d2453422c16752279a7a28746d15225a44a489c31a862717c5489e9128bef0c5e3292912c6310c6e18ac5f04bc99792489463e862d190d4896314863318fd2f265e68bcf0c4a2f22911c6d310010406009800f0201488627883f70a45487e23b86dd093d487632184631141486e36684968b1305d426f8588a43305d42cc5217805a01da90ac52708c2232a909c3cb1375484627b83fc8ae3011c1f8456b8ad610d42b8520f873e09b2906c44f0111482e03b807903ae047a904c02d147d481e23c84a0a40b1ebc2c3520382e208bc0465201802602228ffc311040547f61df829ea3f7011c1f751f98a72062c2cc48ef806223ba8fbc0b10a5229f406d833f0aad2a0e2948a82a3eb17441e181b8a3e706540db51f18c8e08528f7c04107dd458632d823a947f116c8b04683890a28fa33dc67b086e1a0a8f6c69723d7078c30451e983ae07fa8f3c10f0b5a217c48251e58a7205020eec02312ea077417647638ec21d8c22351e38bee44ae01b84132255478613481910151) (ReplayFast.packedGroup 6 0x2a5a1b1c14b14f90d8622c84dc81c30d84070430386c60c0a93cc03524f149c622a927081bf0c1c06f53178c92085296bd08b02692d0659f8b1d0fda2d0295fc457262d0a8e1df82a2a543207441a8068a41711cc20c84a2a3b314cc0ab856c8b0b149c2c241bf837e161a81bc5a7240906b601781ad022e0544089890f257d4096017811713cd07060e086a0940b1754502499f8b8e04844cf501b8b56125a043c035010d3f9620a88b29f67107c8ec4f1d8a62457275dc45f08124a722d7c52d0b5d0c860aa8321031204f2089cebb00ee044c03c4ebb809e013408f893900e938ee11a808a9b37107c22485b695db112c95040bd817a0bb21fbcebb15da0fdc2108e3a9b3311cc1fe4aed9b32366c576902507ee38ec016927f14063c7427f90870242173c03a84a70526482a576d33b216e3ecc1fb8e3b005a366c6cc90371e3a406c0ba92d70b7604840db807500ee0c2c48788871fca0e4c1248aeca06f0fdc71d802d06af012c1ab501b87ee38ec016933b08ca4d4c80d8047263e026c7f2883f2412235c81b934b8d8a125298fc4652676011c04d883f11ae4c7a99dd33b2696024a9adc23921ad4d2e1fb8e3b080e0c7480d533b87ee38ec016844f24f2134c26281210b9e01d403b84a110ba4a2e02692770a4142de0a986f8a1472364440824922d104fe09f843b014940e643b8882a05b330c46c4a71889a42da1cdc4610b4a124a0b6c45902da02e4299839b14e1132690c807e87ef132404983f7206e123e014848e89933aec1fb903721ae08642648411205913268518ebb09923f9422a90d7229640e4945901b1eda0a243d881f51e3a096455f528b9d76435c10c83f7231240da851cebb09923f9422a90d704320fdc81b82931eda40b68c4901a9edb11cc20884a289933aec264855b883a222a264cebb08aa00d485185e31d763db478e90d7043200d49068147267611dc0fb855b08aa02041fb90371b36366425e83d90e5e481c2d184c9205a4d6444782810486068c0544f6da67611dc0fb855b1d76115401a808107ee40dc6cd8d9921ae1be410c81471eda406c208928b1116128425e872f0bc6168c264902d26b2223c9a55359912615842a8842f0cc13db60fb855b07ee40dc7b690c7107625749a54f6d9d76115401390df1ed94d2e10f92eca67707dc2ad83f7206e40e499d888d0496087c140533b84ee0fdc37690391d76115441f88bb15b63c7423c84a308224cec020901a9473092c0e4828110ee22422adc3f70d8e40da264c4c90ab628e2934c4630d6612528a5c6e1212543d61e7852708ce2282851c41d07bd40ce20591989527178c1ee448f83ea467a1fbc3f72036123c9694499806e428a247c3f72036126402088351176123c53d9038891f12641fb901b1526024c22f883511764a742fc880711b6193c247902d092601fc2d286ad2066120487a86a51e3a09943698fe4891f193c1fb901b0082126441a84531b3636648a58f1d010612148ee85310a5e4574266848ea29720fc8a5934b1f664536299815713d1452e29685b5090247ea549cebb21c6017c1008fe503ee1264335442787ca109c33c466b883a2b1a24cc3f70816406a1fbc3f7205a1264049866b08ba11ec81985a5229a19ac23f8f1d08fa40e446b883f15b63f948718eba8cd71264049840d1d7600d41fb902d0932024c335914b08a6366c6cc841307be12f45499269088e38c4292903324db154423090c124d949a65fb8ebaa297114c6cd8d990b4a40cc2099285001e452c1ef514d881a124a7edc00f2509126622984730822128c3738fe5043612643738fe50db240e42088473049607b402f82010d5a2ddc81c8fe504de1924853805711020ffc942891b0bf245348194499882211cc2298fdb09321044229847309453f6e37384a287ef13341fb44998ce2222c11b43f788a6498c0fa802907ee114c6cd8d990bea17cc8ae910303361e242b385a30932024c206866b2226111c81c845d08fe1ae478e803b24d201a2335c0811d751266239928b0022407a1fbc4c90a5e0fdc812928b00263f6a1fbc4c90a5e114c1fb8f1d010611fc223848f0cd615bc9598566891f49c475d43f7881a00ec232852f0992114c0fa802900d220d4403883f11b60274121848f0d5a1ae481c864f222611f4352801d002212ec1fb83de891f119429784c908a6126475d85a3091e49c433b8566a6af00c420a83dea6ab07d420680292589454e2289152a14342840e2535380a20d5a9a8c1ed043600ec014934500d14d3e01a84cd24f14d36275851aa697024481992d7269311bc04d448f88ae123a9a3c033011d4d1641a883f106e2204758534388ea1292836d06d15054d062e784a6a67f107c251533d8a4e451a99dc405082229ec80d5339880e29ea99bc40b14f54cd632186af0cc14cce3628800a6631b84988c41f0892424a905cfe5028e113c80d92f302a63db47d980b10b6e40cc12493109407012c501920b25811aa605893108d471aa421e86a2a65f116c0474765863219243b2532d817204f2995c4530bed4ca63e7882f072e0de2993c5d110294c962e784a486070c0c882c72d220941ee323907b0cc10bde38b82f6a633021498c47b387421f3a3aac7550f650e661cc832ea5af3c740bb9032a32f00ac8cb471588e24b5a17ec71505f94c8e2da81b2a643)) (q (ReplayFast.packedGroup 6 0x3c7299bc041266d51462f693e6a89f23ec1a0544d84420c6498b5033808211a4819544b80524ff60fa915aa5a31de49fe51bfa37e4b42a24c80725a5511e11180410c86102c2f686af14f60af4330472d8e5a0b2a1abc03108420d5aa22c4550bee287aa21c5fd25cd486611186470bda1b1490c8490a88300c44ba543f830e0294a1ec43b028950ee8e28a8511ad50e64528a2c8af315e4345541b8dca506aa1bc0310842044aa1ac2b9063231128cfc02b233d23f643588fc823f00c4210811ea5cf192497354338c52071231ac6270c6a0722501c031083e280a91cd239227229ea08fc11f00ed4f0e20393c2a86314ac0a483192577192411092bb145950be51993e6a85b088c0e44d559aaa354c1764ced99da33ac176542b84423abaa14c2210125509e1108cf8a5d7214443c4dcba5d601d26e4cdc91b960bb2a07c187281d2b5e09085d115ad50463a1851ca60f23ec3454ae584621b94a08415d8f3e05723c6c78d260d0d2e1a58ae4990f2d8c6438c810c422f326ccc42f04291066308857083c322fc44141dd80a210646cc40d783ba07841764061838a001c03080d684eb0b6413a542590ba148aa09c4732825508e18c942284eb0b5c13a4e5f9cbe394c2d48e58a84710a410a542190ea07128a0c52d02c64502a0fc161077e06e2a0ec77d13b94d362dd934ca8371e542e58816a50308c49404f3d88c63cf22acc77d0ab102e605c941982a2038a902c46b08de4052485c4710a5605dc90241998332242aa0bc3970d4d084e8448212a5cb10649725415884616daa09c417093d50461e0829e86e30dc411f540f82aa06baa06c659088d502e29f84468def235413085bb03264f248d280550906045414e83c50ded50263589314a80f062c4b7489d84b22742085c89d0215501623788a0a7e31de49f8401b8572073200ac01b002a01daa01d0c10aad50060288400a7ff1e343ce819b0e26130c27489d9097600641fe53fd8c861ac432f53fb8a4e153a9fcc49d0dd54fde2e393dca7eb10bc2a751058236058c268910506b14fce2938e34a7e31ac49cd53ef8e7a1cfc40c530388fa206c40b87510f7e448c1fe930307fd4fb6891873aa52b1ba494a53eb86922b629f4c6430d66198a9f3c6430d6619829f2c2630f7e1a8a39bc4d90acd15b639b87390d150576299815d0ad94de62e88816944f055c9bc4391878605540d943598b8e289a186c39106b20c329f1c11b0b8e058c2b581b30606039a9e0c11b09a24f029f0c1f722b50f6e2dc83da820313b408053d188c64f429efc611106a22ec75d53dd82d215aa9edc6b920154f6602b847f07fe1ec40f1920e93070afc073413f827e260a9ebc5b50a5a242a8efc31923bd4f560af80e2a7a7120c0c980aa951f190c54753d18c861a324c0c9810ccd4f3e0ba8936a79b137c0ba8584827f003c009818702a604fa4e0c5d113814f2e10d8280a77b11849de53c98e861cfc2cd53c784561e0433353c5849619245dc53c38bfa18ea9e0c16301c94efe3c0814d0aa94ef681691c4a777149c816839aa77340b424a51c588c247129dbca330ccd4ed639e8520a20b441407353b3872609b299ec64326794e6685389cb27314ec6321846911414e96321846911954be61cb87ce898f131c9d247918f224be2098c14d02614ebe3cc8238a75b1db419653ab8ace13dc40953a98c0a100a9d3c14914594e9605d8a96a7470ae40e253a192124e4a508c64714214e7e273907ca73b1df463651918a5a46429cdc6430cc51dc63e18770a733092c10e8282a72f14ac930537da6fa12421b5c30506d60b0a34ec7bd0d39269e24a89a705014e562d28550a6ef17f49bb5393848a091c4115391a6c2235a9c7d29f19014e36323822304214e2e2949260a713266c8b453778c924dda9c3c26913f94db623f936ca70b08ac51a53538906065c9a98144a707087c84d53818c8e07249bfc87d0cc905b6268816ca6fb487446b537b8ac2223a9bcc5330281483e49b920f0f614dde125868ca6eb4dcc2b4879d03354dce2b6856b099e066a1bdc3bf06f54dc621a84410cfd248602a8920a6df015c49b818d12414db63a0874300ae100a9b5c2610322028a9b4c5290a4e386272fc5a50b56397a9b3c45f08c2390207dc26511aa448432784850db61a9c07d829f0e160f2c3e652bf84624afa811c45720454d9622b86790882159a9b1c4630d7212429b0c4610a5622828a3c5270c92451a7e1c5290a4e3f0a9afc2b1055a050a9aec5a909254d4e00c80a4a397173c9034d8b8a7a362a340c43508821a02861c8d92561420623991da91ab120c0c980a8865f0dd40aa832e853b235486140fb84ca121432791cb14da1a9c14e829f015203ec1d1830b21014d163a180fd05d94cee81c81c4a6530a7414f830b04054c8640e88349073115c3cf81691071274623689d0995317f435b87af19514c7e35b93158f5e2cea93ad0f511ad2a160a68a84839f00ac0e750eb85f243aa8c6c46f2319496610d9344a47713049944133843a04ca1a0c46d24e90cde1a08336a38310348e04a29945249c28dbc463236d24fe35a893ea407170498a4b63a4762d8a8e5c265239538ee22d8e3a9edb11247b6457188d615c21c5c38b264147862e59258a2a31164901408d889e0232890c48523c12a5e29a912094fb00dc8a844dd8316) (q (ReplayFast.packedGroup 6 0xa6e3278457239d04f66c08d4926c2356a047c2ad055608bca40407185be0b841f7809100e2023c6a9813d1a36522c22a8a7d00b904f6038808f0536354a047c3ef00e2258c6bc8249012225f46e0808f19b2346c22a9117290a25540b292271ac6365496e884081b3218c96f408f80e225f46e083ef12c635e41248465012210a416f82e100be00ec013809d1082224c037886310ea346ca45845500ba104c1ef83e1097a178c06c8147011e0864a4f40d9855a0ac456c80d91ac604f49af818b0a4a4e546e340d9816214a4541836301b2036c2ab855102ea040c19f85a30b5636540d983c31b992b660a981651ac647dc6ca497d87de01c4048842905be0b844be915300ba522c68d497d80e220f468d496380e2258c6b1842905be0b7416a82e112fa355468d818526c236524bec429023646124b1c96300e2054c68d496380e21be468d495588aa0dfe0a99116853710a408b918480e310a41f7807108ca0dfc01d8ae9106a20fc04e8243106e21d40fa895521c600a4229809104b20a6c68f942719f2071432786db0572258c53e8ce892c71c3c16f82e100ba182c4ba843f0d4925561bf82df05aa07f44aa82df01220b741358cf1049252724aac2df05c20244a45805d06fe00a401d83af15d207d441b886310ea2554043816702a6057c0b28d771aae35149708d6892ab114c10c8235038a35a453e8c0c875f00ec92c8ae886ff0dfc8718cb686ff024416f82dd198e09ac124837f12aa25d21bfc2490436119401c8929249e211a038c421085225f4871845307be01c4203831d1a0101c66178cb304ee1c3c16f82a5055a0aac4b18b0915fa3694038860b1a022ac459182f50c0217f468f86db164a1b3c30c8d25164e0f2c27b8b11163e0dfc1d780f3213125f622988b305be0b540ff8ad903de1b4c666840712fa022c694c67115a125f64be8d00999b2f34338821b16fd2b6667891171c76437c0a994aa92fb0144090899287df10a4a5183ef1a7a25f465e8ce308a6445c71d90df02a634c469493611a5925f669782df05c2017c671948b00ba2b640f68029043620dc43a908503910fbe21483ef29491dae0f78cc687df0b5469f82df03fa114c15782b10106008c02b80390556333465b8d0119e2102401481ed079e117c0348ac1106e20d440388bb11b60fbc26f876b19d203ac688839b2586124c9238d170daa168c68f81930b361ef4692476b857233e44be876b19d5333616a82df03fa0ab4155813f1c76437ca558ccd03da52a45608ac3294e3602a54c3cf081252a2666cccd198152ae6b48d4526c2355aa54c029055a0aac5608ac300d220dca538d470ed63562a53c2b90632350aa52cd3f05be0b7416a82e1055633646bc81fd03da346c22a86f91582437c0b28d5505723652a51d4a30852529416f82dd05aa0b8468d8185027e11546ca8d6321be4d846aa54a5a1c60abc15880830046015c6808357196e1c3c16f860b289651d468f54a39a7a438c6714ad9997a00e45744429806a10a456c8ce2a93b07b455f5481877e0dca56cc46515b200c401a8d1b196e00ec14d809d10864bd64038ae885370b5416f824304b2092468f8cf10db608c41df820305352b6601a803719d233e415c8ad90852338c01d8025284e07d48508ae896f3062c0a24ae9881a42f2214c42915b300c401a8cb692fb0ab4158818702aa04f2214c037006a33a4a51800f006a25f401882df05aa2b6468f848514da07f467881ed15d244f42144ae9855608dc67c82b916f110a601a864f0da607b4229802515d2431410884290502257446f92f495d32234439828103921ab436a85e3293a349256cc97d15d22b62a37d0a7049650fe4e5828095d31a1416e82d505be2ba4675936119f208c40fe826d19e207b41258abea6c30ab4155947695d30ab4158943e95b34694385868505ba1f4468b82ad055651bc56c8ae919e20ae43d78cf91a4a0efca40497d8e160b7415682ab0432509c10d8cf114da0efc68f91a506e60dd43248d170fa2051c0b481550ee61e5c6888ceb1a4a27743d788e912fa4d82a51c0351a3551be13b82df05aa07b40fe8abc9a7f020ca374073849634fa038c2af056201cc0388022a943182c355549f83da07228c9d19304f934fe1248d3ea93b1e5c33c549b83da086c55e5499a1124e32a4bc6cd258552560138b078da607dc9614afb95f62c1c19f8b1a988b0d2419c8c44a9271b4c98654918842222aa47c33f23e1445688a91f0a90b0204a42548d8d8a1982a45c081006a25d2a44c4d524f1521e2fb888a803700ac00d5485805a3692a41c8d7255152063cb8374a8ff459c65b547d806a454a963c781258d51ee22b9112a8f31ef42dc8816a30b0aac1589184999b0ab41558cc5199a51de15c831915f151d613284850c9e1b6c3525473880e3342a38c40d196d369615782b11b494d4e29c9352a8df012ca20546d8a664d7aa35d08d25bd4fce9f98e32a8d3002490e5423844a508c54245db8bb61822a33c5e3020e222a264c6430d661322983d30711815196202912c82df114c0b7879f122a136c5378f13087615baa31c4530931518690a88d92389517e11790d6a8bb088456c545b897a49e2a2cc6e528a5515e5418dd4a8ab08846ec54538b8a1e5422b936511c619e20aec45702b93c7626685c50dca1e5416693650a5e) (ReplayFast.packedGroup 6 0x365475b808108aa104c942891911160f7c02d85d509a613145398537088e45b42ed4fe1886a14dc1ef8e8f07c13f6e7ed8b229fbf3adca3e8b239fbe26bc8148eb70842222c22a89f91ed2266426990171b2e365420390151fc20d5c78c90d70bee175459185fd206a0dfca1b8c2f1f5e098c149908b0d461f1c04b5015a02e101c7ef89af20523adc22a89f91ed2108422f848904ee1b4c24a88d910c6365c6ca837f0242485c5928faf00ea076402686f5150605d44e04fdfa02e38dc0208eb7079e35dc7b480270df2054c7d78ae901624c827d6c037023613544f34f8f8076096492f40ed808e1ef424086a70d42090c2fc80ec9ecf17b45714f17890a029c890829c9d6b0f247c74d878d664f424b8c3cf2761259e1e59378812f025c75a460d8096259c883409792e2025c1ab8f16812f025c7ef90d7043218340f78d90812f435c10c860d012e024c119902f154a43144869450823f012c24280a722de047a306d0310c1a40bc2f6809701261b144b890ab0c8e19842cf88df100240540288971153b04846c2460d92e248247ef81ef24623d9c04b809312e248247ef86d308b600b44aa883d01163eb481382190c1a3c5c232824925fa471c01c901526ae105423e8a9d124d18366c3860d02ea223c4318a82a46325c44cec45b13f1183601686830116090c10c828085ff00a44ce41378c0604da082c38d05fe0744082860ca30f34c40f6821b080a460c0e450f783da48c2808c495115a44624b8c97108aa3ad271aca6d00ae40424b8ceb512e23f7c8718e34a1c300a48c3922e9c6b38d481750ab8432435c75a4e359c6a025c247809292e33ad471a90df1ece009c85590150826025c0498e3504ee08042068970a157025c5838092a13b07b4a4b4d938c86309c84e4b6b8e1a17da501c2290391025e75a80810892025c970902726be086487b83f7140640bc37181ef16d6128c25285a31b2240c43278f6d083e407c80a8e350a4a4b4c0148837112621d485590e09b231aeca374b6b940640bc87b83f70dc6025c13b847908ee3c5c137903104b21aec5794a03a1ee0fdc9af82191d6a025c6c98d91006a4dbc7d98a030bc63c5c5b5901526b211dc818909d0b2a26b29acd0f707ee3ad401a936f16d6405420f9279097a364c6c88a031e2e3ecc2f186f9028e025c363935f0432112497090270946128436e85a320624d6442089ac96d7107c7d984731eda1b745b5536fa1ee0fdc2248e3526de1014205901508e61734250536f812e38d40fb8277083a3ea253bc5fd049629da87bc449012e09dc97090270fa61b449b7902f0f561de459c86ed08ee43da9b7c5cf26be3ad420e9361894e19c4445535f9d6a025c13b90871c6a0804a4d5349838209aa90fc4f324cd174e2e9921e92f3108c84a40979fbe4b848138eb525e63d9c9a48f170df2438c0a38153205e3eb4294935f07ee1eac3bc809724a6155a04bc6470a5223c447490bb211a4e34541809712f222829afceb521c640bc2279295124a104420f9031202a511c71a53499d6a4c1623c844f21ed4c063618b388ad300dc2b452e3889243da970c9951d6945ae238916aa5bb1a5c5074d8580623612530c01314c121be4378378835f045c0b081ae94eb4b8c53a868d8d5e17f432184690d191a6634c83a10f954a4e1c9839f036d4a3e4988cab196324c46584c7198e232ac498928e98e31f743f287d718e132c63f88cb092631fdc3f08930a51f1f743ea8c6c92631fb465748c7918e24c2146c1210846173c03a828d05b60c4c2918521095e49dc949428d8242108c03a85cf051a129a8f4c46b25f90a3614691e8a4bb116c1bf51938492464c4944569883a15a2929c41d28b543de20e928ea11705dc541908b22e515a626a87a682b714cc0ad85688d371a6c0f185da94771e5451d4303a1ee058c6a9830306b148462f19270a1c349c433c84bd21c10b3626694530bea17cc0cd82cca2fb099454c51418c063b9a89fc5d507fd424e01888b307be1cbc2eb85f6a0fb120435586a50f7a1bd2747c5d514e538c600780171c6139f6042913e96d701441ff8a0500f1136e26d914096d319c425145b18c861ad49c2447588ea16c23c8c5b30a5a41f43de84e70f224eaa5b3d285001e454a0cbc1970b392d7e20e914a8ff714d429b844109021ef436b92530cfa1a843c7917c8feb08d43cb92528bbb497484943459fca3b9c9ab433b8d82118c24b41df83be1774305433784364f1219acb5f066e0cec5b3833516d10cee1a2833b16d51f8e3fa87e318c61f9464e47e38fc61fec63947f58fee1fd43ee8c668bc33acc73e814b1d1d12ce3ea8b1a826f19442f040f78a1a484206ec0f7026e037425952a58d920fda927d0d1073e0292913c15f222d47de23f936ea37712dc07c80c0a30b00ec9a45099886a4c92842c88904293aee8dd8eba9b8f015c23f83fe9aa7058c08d8d529b83218c0974d55805e35526bbc45521bd358e410886525bd355615582b1022e5062006c319005602c495e800d06c534c60f68d3091eb23d446c4d5389a2039a6a4c15322212de629c82ad05622de26a2c481141134c601d9259245d33363cf93dc963f0aac158803327a92c4646f92a495b332dc9aa8ce28ed707d43b5497d88b6437a4b1c165234510a6232803b26010abe04182af05624c121f7c15728d9)))) (q (q (ReplayFast.packedGroup 6 0xd5c7808fe325024b8c1488092a503108409080751b0a013c6c4804d13321314937835725021484278859321a607fa940c5cf0b76121a937c12100a2106c90b52398ef22772916c03302be4cba083c455083a104c083522b8052476e0fa8f12a3a314b40b389e88bbb015c23985dd0f6142e623c91da8523011c20393390d720a4283dc47725c541de35b8eb68b1b193c053826528ea253405486a70b1a19e2538c47914e138c623290a32435333e12c8714999745cc605857b09252a4635c923883ab075401145d78ece1f22251c6e328250ede23d9285082638c402d85db12310e1e26a926e83e71b648e841d18106121485c418f831e438c591418f83a2191c049818f03e638bc1e79077070e0edc121899511aa4fca1c3d0c5121a48aa0f9c09300ae29b471c86b30f62090c32390d7076e08648628a9083a3074471784110946222a0e8d22d08f2435c10c84550c8e196c04181d12296222c93c8e390bc61cbc2fb86610bae2434223852512e1074691683cf25e6380401590d70432191c13b80911996333c20285ed0cc2243448890c5117621dc1db8215285a090c1c381d103e6268c01c8a7b20f602bc12e522d88f211543569324a0ef228448690772457438c591809304ee088c22a81071116178ca465077914642ec83b43b7a1ae0864108418f88c6117c71c92db1c5d04060908c2f03f607e40808195031e4d149da8938820330bc09093c9036e243c1db8077020224e2912c7c1073e16728d6c437235948760149421111d47060f781f51c4944c6844820ea0d3192483450f184b229d285fc6fb21e1313e627833318c940be38687090a7d403e01490be92273ab433245dfa806244a0ddc1bb0e1a1c242ef940aa013439c15050038c3a2f8a7fdc479088d18ce3198ffb17c2184c5f34ffb8c5a188465046338c6618643128bde9fe305ac9154fa58666083a7afc46f07a53c4e0bb834e94ef192453b4f0f805240ba756d085122d29de35d8a769c5b50b443e93829aff45ec8984d7d889e5052062c0c51d59358e3278481203d2076229935689434874a4140c5818a35dc7af4291a2724892062cead018a20f44aa90031f4a0a4480484a10242459c90b8ff100720f3c6b144a188420312148c0c50842031441e900305223fec2d289551f4a02c429486f902ca0fdc0a39279097a1544a3588e885230314129c41f245a3eca062cead018a400c129934e818b094c06285cf1d5a112401a808b0942129c9b084770dd903161298e2d004e3fec1488f131fe20f3c20480411afa402429385a51d5a49e409f84bd1e1e46a460488d911ae224c2a880c5103935f67fd82911e263fc475682531c5a35f46bf845524f2134c26291292382403a789c2911e264024836c5bb0a72501a789ce2d1e263c3c01d8ffb201b3f6c97a88da9e270a4409f8eac85230a4437c8eac85233e947fd825305223fc47898f0f2506499c80484df08c216949e78fe1950623f42c24f1384a638b401d846520da35f46bf817502ee40242dd873b12de24640078fe085233fec716840904a63ab4061927902ca134c1fb82cb05722bf2129ce2d1d5a101420e84131ff63fc478990032382403c9908253090240241cd944911b5094e22a80270522111c327900d04a608641129281010d4c867fd91c1201e10ec22093211e1e010485e9355106a1ab447253219ff6009c09f8fa5016207d48c3502da05a4cca789c4131fe210747fd8ead1afa0a446bf85c7099a059c93889d91e26466c80652e1889210742db52a9a85e4aa296ed1fb08822392950c22315494a2e95b8afca50305941fb44cf899e16ba918c047232d48b601887a7098a173c09092e300ea3614989928a84d309a4505522b88b608d49a34d638df246040b28f5f07ee2a6e01587398162358a34cca9b114a083a1d9c5990b3614dc34c42f98e720be40e983b2a1ab0e8486a4cab8fca327a498cc71195624c4637520784462c8a8fbc051082a00c4493807909f22814a0051998be6408a8c3c3cf00821024950516f80ae4f4a854c02903da42a2883c45109b542c6018841500a201ea251c44f09453ad62e88eb498e31eb46384a3b88ae28ea855c4d127c5429e9b691f6a06b1b149164a2982b228a280ec3cf203924fe238893ea053086c853408f82ca023a23ac44b08e91fd622d87f491df34fc47750278dca4a0280bc19527ad0d660b183589b6b01c46da491f88da247a550c481154128e610d8a388d2311b4348406b804e01aa129c40d04a540562349198919b192446693369d6f4cdc2fe944f11812c8e59180931d6e40542e78f18a02b2c8c20e80929f5f1d9c223428d851a4b0278cc449240d3ade5918093083a2c8c04984491e323ada7b4c5cf10993c6678c9015202e409c7b480968d5309643544f699646024c2b48f69141a40a401a908b1f5e40c60a9920ca05f24bc8589186a04f2c8c2db8092a02b2c8c049847309422c8c7efc5cf012538de058814b2455365e2ea90cd14e614dc8b644a388e61ec46e392dd0945365622a8a7c96473adc59190b71f5d2c8e80a8f191d6e11546cb8e371b2a025c7ef90291646300c0bb884110c62a0c53e8f68a02b3adc22a8fdf2052365404b85a50a4e1184591813f1f5e437c49b8f6902ea2a0c431841311ee4bba7edc40d0735365e18e8b229b2b3f6c591847b1b2e) (ReplayFast.packedGroup 6 0xb7c16a81fe808b118c321890d11a215b448b8895107e094449f90b3013e0a0c985838528d21604022875b1285049e2ee81ef024d1bc648690c52051177620b85dc824f105c09385dd8bba35c2093c417024e1776038865b0ddd09fe81489cb04fd049e20b81270ddd145e15682ab174a0cfc5d94127882e36e409385dc834f0ab415589f5055a0aac19c83491745049e20b87070cb61f4c16f82dd055a0aac125826d171a2e3c5bb8b9b0cea19c45cf8b990e320cfc3ac86150c261e0c5c98b9d1276203c28b850d034e2e445a281271729177620b870b05ba1f2c378865b00e236e46b88dbd0a8b105c35682df05ba092c814826d16ee2e848628675111a2e7c3ed827e882f1c3c38082df05aa151420b865b0db61b6436b80711e0208146b882f303de17743058d9d25a620dc43a900f0bc63f622eec41712ee39e423e84170db2196c03885450db635c40f786d705aa1c0417982df040a3c042ee805721a21a5c7ec45dd805235c416f82dd1a6e387c1358b00882f15144bb870105be0b545718db51e021b8436e8d79040a0bcc5988da30e021c3c2fb8db5089e2c3420b85dc961b00a46bc81f705be0b741358d3d04922c066988b990c562e72571c2d50e0234b436f82f312ee1c3c385808f0f4617dc2f682ad05562c045868ae3166a2ccc14a833f1b4a2c527f1d3830b2a24a2696c54505aa0b7c102870f0e0217dc3b58d2c9b4b1fb41fb4d258822222a598c70f05be0f9c30582d50e020bcc1028b3103de3f62598c7010e1e17da2a2cda51a4a25dc3568fe3200615146928fe31b6a1c3c16f8977290a182c38082d51ae21b7c17985f7166115166da93330bda1512598c5ed16622b8c59982930c423f62801cfe31b6a5214016870f0e161c046b686df1b5617dc41e81850bda367c3d08d810efa2cd2692c977290a1ab469280911b4a3ea432d80711b3a387c0f7804723d13ea63878701288934b62f68acc9a4b25dc3568d251a5a369636c8d3a9a5b00b40408d37009625d2692c0711a7e34b24bbc6ad1f5225dc69290031b494046844925ea007342467180710492471c68090a300be51fc4d78d17256234426d2cd2512ee3ea46848cb719c601c412490349a4b34944bb8fe31b6a34242478cb69a4b25dc7f18fa919e21b7c692434580620d12692cdb51a12338c2328da492ef1b8467890030dba1b6437081ef08ee346c4bb8d2505aa1c0438582df0f4234443bc81ff15a9400e36c8fa90d5a404468d85ed196e338c0fb824927064dec1404fa99f52400c808c6e119e1400e69f8fa91fc636d46849003091e331a801c4850d5a1c3c38582df05ba1b7c1328cfb14ca1ec43e681870c161aac3208cb71a02345c67583cf272201fa7f1c65b0db601c46b84fa99f52196c36c80711a113f7689e82809fb32b4c567861315993ea669f82d505be09dc10281ef04762af26d2c0311a4a0d146808407243216ac4d78d10868b1c3c1a284391b4934ee38787010bee3eca696d4851a66117ca428d33079e20f469d8955292234b42f1852922f13e5e1e7846b24613d4695e938a9e0301c466a86d919b13a7e0b286f89cf319c486b4e1f849234da587c16504712c165828333161d365e519921a9aff0924a4c892e825b2204661881f025a47c25e9c5f51afd2d665c18b7f0c3e2e1a03cc04f00f1293e10f8a4e96a3120c02a4811843e43fa2a6c8110de9152623290108a8f15242a6854b0a8e2d422a4cbd317b615245ac4c2d8fd61f646164b5384523b522a6c54d16a524861758920994f07d46eb475584363a92052c45307c9015602a80a4871f15f41c78754994b114c523438b88860e2a651cb23043a3aa2316cb35167a18b456a48af8c1622d230dc8af0c35328622d8678949f1ad45274c878b4a38c2641c093029e05347a44c7f829e39a25e8c107029a3a322a6cbd10a9a2f6a5f3c433086a1672458c05b08fa4ea22f0c8b10bc12d8e59192a501252b8663c861d178d18de5708c8716c6187c31b8be695c3321c5b18ca70c462fba457c8af15c2320c3128c80916322c473c814d1d0522c60a488b0916b22d4318c6310c2a18bc3158be88c6318c430f862317c518c65ef86371945186e63f861b194218c4651461b8c3e186c6524c7f98fe31ec30c8c7c95c3189c3158ca68c6718cc83c8ca52006328a55cc05515c123b602a825f0145163e02a80a283ab07640ea4107820e024c74f8d771ea21be40a98f9701622ae404b89951fba149c0a390d708aa107497191cb0b9e117423984771e024d847ec8fe3059e2c8c1e78643212d041e74f8d771ea21be40a98f970162163c70f80271572025c4ca8fdd0a4e051c23085a5020e49e425e8551185623a44768f01119e4bbc7ec83cf008220826b5c47325c52ae655c8d771d3d2ae67a88fa91fb22d9c7ee847b0b7613ac8fc8f9702964a1402d80170826246497080930b1e387c6b58d69081a2ae40b9845524f2222c26284d31b2d3ea674f858f1c3e4b840498409020e07d47d45283880e200489c8c0aa503048421080749fbf4cac1ef458f9d3e35ac6b4883d1fba1be44aa9181028e3e5c7a880b106ae3c04090926f084226646c28075097a134c262804d009e36249408a370b1e025c2788c2b1fbe14822c7cd8908aa02042dd84810a4207fc223858f21a530ae29482cf0b4a30aa940d26f1fb2)) (q (ReplayFast.packedGroup 6 0x1c2c20b87cb034a1b9c6e6870700e2027c1ab82a5024e1c3c20585fd06ee0a5414985f7116a07d424e8bc117da1f845f443779822308c610849d0fbe305a0d3c33100e60694038809f06ae0a9409384170e1e0b7c16a83850c1e0af42088377040607d42fe81a717062fac14a8516882301cc0d28071013e0d5c15281270d5a0b7c16a8db50dca080c6de81f51d6e17f46d88b83051223521c2c331034a027c04180730e161c0415682ab08fe1ec41478289181e0cd41bb8db50dca19a43398a070f490dde38587010dce1ba43d142bd834a01c40398d9d0dce368a102c4830b6a064c4e641a585ba1c2c20b8073034a1ba43e5809f06ee0a243d882930e0e049c1ab820519a2196c38787010bee17b40fa82bd17be1a245f2420580e60ddc144809f034a268c01c82d50e021ba41798293082e1c1c09386430cb61ab438785f70c6229ec45e85610951069604f807306ee0a243d88205034a3672102c65b082e1bac04f807306ee0a243d882950e0e0d5c093870b05ba23543e88385040a104420694728823196c380870f0bee17b468085fd18f5081632d8073013e0ddc14a82890f62105c375870b05ba23543e88385024e1ab420285d1040a20543a285ed27ce244446986391a01081620281270d5a1dcc10293e8870b1c3c3858701045e115401a89950bee0f841f287a90a1a4c9a1bbc417013e0ddc86b8357024e32dca238d0086ef1c1c1a1c4131b8d069604f835719aa511c09340ef879e11a4466409f80e603bc0d2809e857b0b5438082f3173230f43108c3a81df027c07781270d5a34dc2388d09290a367412c9442813f03bc15e8d0905be01cc16a82030dce1c0438785f70dd20bcc20b8707013d0af6039870f0e020b7c170948b00ba0af4208888b0dce17da15ec0ef1a6e049c238948b0072458a152ccd50dce3362102c59f1621074e038865b0e1e1c04202948728e103be10280710cb6049c356870f0e0203bc0e9825b8bee41fa0e9c6ad040a2b62077c07105be0a94170805d291632dc6718cb31a021324014925b00fe3aec1e792c3081217c42f488d903a607c48eb85490ac24e9440f825b01de4fa43ab84ad0ac90816038865b024e0d0c1a28ce31a0217b410282bd27cd0d0e038865b1f5108160239338824f01cc20b870f0e02049c6dc80710cb6081466e9281052617dc7b34205882e049c6dc848f00e1049e0398127034b1b9c69d4127882e01cc37482d50e020bcc37387070e1e049c9fc81a50bee22d20d2c2df05aa080a093c41719ba0b5416f820303ea105c03986e91b9e0b5438082f305ba1c2c3e586e7024e0a545c08b8b0fbe2e1a093cdcf05ba1c2c3e5870106861e8c3d091511a3d01ce20b812705ba01cc16f856d06ee105c32c8da7024e069437182d50e020bcc383838505be337410281f70816107445a867116fd0dde03983770f61196616e8127082e01cc16f856d05aa049c0d286e30e020bcc20b8707070a0b7c10281ef0e2219647ec4711870a049c0d282d505be08140f786e30e020bcc20b87070e2219c45ac47118e1e0b7c457465985aa0b7c09381a5040a127420287010dc60bcc16e870b082e1f2c1c286710cde2e045c48c2d1b5629dc66f437785be0b7420b826c86872f044f787db0fda1fcc64e41a58e22346c039841705be1c4490781a5068601cc09382dd082e0b7c13692c1196e347c6808d1108d20f3c29488cc8687105c0398711024e0b7416f826d08f202a416f82dd05aa0b840c38cec834b1c4403982dd082e0b7c136812708f202a4385870f0cb2020c2258ffb0eb6268c00792c1070a1ab415582b10f06069407186ed101a0ddc11e834303de2f3c2f68e2c8f071e0c1bb86ec8f070ab4155823d066a33e23adc2ad055605a42af81a1047a303c67c4711824e01cc04184170e1e1c2c16f82dd089e09b432c89a31ff6003c4da8073024e11e416e841705be09b405489a3001e483409d870b0e22064c29f438580e6049c20b82df05ba0e142b6c26d25810e166638385082e01cc09386ad0e0e1dac2a28d7b1ada177420591be8a8b10446e3438580e6049c20b870105be0b542f68d790dc61c1c1798d3f040a178c04fc41d116901ce0938073070a027c678870f0e020b7c170948b00ba17dc692409f882e15b420b8073070a34bc04f82df05ba09cc09386ad1af635e43218707259a35b42ee8a750d1a2e6c3178cf712350e16039841705be0b7413981270e161c0416a86e30e0e1f2c06282f30ada2252039c2df05ba105c13981270e161c0416a82e10eb601cc3c183851b921b8c3e582f3112a373a1c2c4170eb601cc16f82dd04e624ec3c181270eb60e14966809f05ba105c3858da30dc61f2c6d581ef0a8924ee2fe8af0870b1d6c04f82df05ba105c13981270e161c0416a8783127634f465e86e303ee1f2c1798d410ada2e841c28b9d093a1f7c5cb493b813e0b7c16e841704e624ec0fb856d157d24ee3c1875b05be0b7420b8273024e1c2c38082d519ba336412886e30f960bcc66f8895870a12745778af50fbe2bda3c1c417013e0b7c16e82730bda105c32d87010e1e17dc0f7807317311d6e20b87068bbb35ec2fe8d6c8adb01cc6bd82591a5d0e161c2856d17f230dc3388613186515b630a861f17fe19c461e4385986a2fec61f86710c5630ea141c25108e24bf2093c127013f) (q (ReplayFast.packedGroup 6 0x1214343858702ea02ac01c83f122720e6a343c8f90d0d22260f78b8490e3064c0d9485b992a325c3f68c6090671e7c406c4cd27ed1ea620d860325951e8634a88148f1b20fc32188a1001242ca3c1c7af08da1dae2fe9307266d130e9b9937509861e321fdc7430e820fea3adc47925c51d5e36d91d4854f0354153431186220c4c290474fa2f6358a3a2c22d057200ac9f38c1b01b51c9e32382230cc1127e293877921210e0610d849e80db103403642a991b2235c465883f0aee026a0c0c3890552060443888a685fb0e0417e471188920f72387c893119646d42aa470b8a4e5012383c779130248e2380c6ad02791a4e21081018b760402344c5a50a4e49b2343c8dd073519ce12c822322ad196625e8a928c73101c54846318da61b140839209164518861148106882f08a40f684168c1f45cc8d093328be305dc601852b25ad17769148c028ba707dc96445b5980605dc29580b11b8221022c6c5a517ad15b635d81f725f5154622690b48a8b1aec252451788d64bfa264c05b0c0a0ffa252c5fd093f092c973449da87e40a220bc6b525f51046323822514690fbe3629354870b193c36d92be86ef297c0e1c1c3266d0dbe23b86e7089a29c413287b10b190da62d5926486cf120436b8a08861f0c3c179435d8a6e165a1a2c36f10650cf642d88c5081d04e609c8326821b1c9c18482c881ff03fc92440d381e612ac06984e50e9e0432195c35d06550b862eb84c10cfd0af63c093e8856310348e442a588c61af480d4295897a48420b8c17123450a3e23284631ce9096e1e5947883fb0da43d241d38c9211a441841a58b7e4d0a094c7bd11d5023e224808e824f017409340eb890644ea047c41d21590176075805d1a121074075805d1a1201cc9a0405d88aa522c094808f0b9e01cc16f82e1094e129420f847900b904f62e7841d094d023e22a80350e161c0415682ab21c6023c4ca90df011236d40498dad0f52352c0a987810572357418c8c4682531154039870b0e020aac871808f132a437c7b68db50f5236b46a592c7012503ae387870100e2196c075812921ae00d422a808f132a022410c8153027a096c0388d331b3e36046ad84651ea104f601a84550112054c86f808f055e04f2094c0eb1a0206940948cb6834b01c432d8344825303ac680807102521b142098073164904a602f81d281d701c41e7845f01d600c401a8cb7081204a467583ef16f234449dd8d16825303ac01a812919c600c465b8041006e33a4012845f079e01c4058812b8446363409688211082220c04d812b23e104a60758031006a32dc007807114da511c68f40eb88be0f3c03882ad03fa020c1ab897500720a3c65b840901d634440948ceb26a6061c68b8a650b4a149c68f86b326f904a61ab8cb70052117c1e7807105560ac429482230c8e465c6c6883111422ee4674888911d2090c8f888d5063204a468b8cf90b4a0584892855081d707f4147808312ea00e416f82dd05aa0b8415582b108a203ac1f78ce919da02c41ab8cb70052117c1e78071034a3632147c08312ea00e41ab845f079e01c416f82dd05aa0b8486b813f136a35dc0478219051e0af415281e9050e235414a86931abe4e5c6df4295811e04fc014829500e235646a18d610572191c87a887303890af6385870100e2196c3d4807305560af414a8d591a860ae43c08c52857b01cc16f82dd05aa0b8415682ab0d26353ca1a8d5e854b01c435986c9054a0a546e2917d1b850a966b2917d1acd0a56294845f079e01c48cb92611a8d0a3e6608cc5232e335a0fec3e700e2196c039870f0e020b7c17081fd00ba17dc36284070bda108463e41fd80e225d432d870f0e0217b42fb896c834b020c038865b0e1e1c2c292852b1a2e33ec241940c824f06940fe8295024e1c1c9664127834a0a54a428127051e35c214ac295108207f46b681a51a7e35ec8b28d2e852b069414a8d3f1a5d0a5644081fd1af64c2409341fd834a01cc0fe93111ae107f60fe8127051f458403841fd834a049c03981fd1ae201c437c865b161d07f622a8477267d069e638928f18e9069638787010ed606942fb865b00e235c420e87010e1e17dc32d80711ae24cac16f82d503fa331c03981a708e6127c380870f0bee196c03885cf1ae1069e039870f0e020b7c16a860b1ada18dc20582f31796174c2ee41a585be0b540fe8cc700e61c040d285ed00e235e42298d71083a2f2417985cd0ba6128c6bd944b1ad906960d28d7900e235c4226876b00e60b7c16a81fd17c2331c0938219201e21cc86281a7046e0a3c33c86410c9e176c1088d7b0d0e2f7a147c07317c21c0416a879706ce0bcc0628bbd0fee2f8a0d3c2ab17560ab45da8127046a35a418c8c0d067a355c0ac8b54834b1dac03982df05aa07f45f081270cb61b146b8855b0475049e86b8cf0813f00d48184073824e027c039821b044235a2093c12712c6027c039821b19e1049e04f8073024e086c6bc4127844601ca04fc073013e1b9c09382231a35049e5968072813f01cc04f865b00e20884684808f0125027e03982231b6901ce14a81a500e201cc6da86e51b7a0b5438082f305ba1c2c20b87cb0e0e069c0498231013e0d5c152812705be080c0fa8b8317162e1c34487e116ee0a3c5be4295813e105c38382950a8a0af214ac07305aa1c0437482f305ba) (ReplayFast.packedGroup 6 0x42ac42b910498eb054c87d416b845e05ac0434c47a5a637e261fd337237a1cd261ec04115d230ee41b8875201d30de0208029186b2ba40fa9126986712140984c2d8bc6426a58ad3332336236446f8e330ac221d44ae8b14984f07d41a74c238da62b42610c4810a91306e93a839a982f120429b8657088d303e6f18dd101060a6a5fccbf9125d1096327842496130c645844c0da176431446f890d24d24f9c2029182981300a484e4c058fb62cea471c8e30acd2ffe96789d0915b22b417f44cf8f36133a5fdc83705725082096c22302592fe610d824920a10af611682bc97db120491b89a497d7116c1198e34915b22b4935460d805a18325f4ce570d82389255dc6db15752f260238bc897cb114c372938f11652aee118878b23a92ace55d872d15652f8e210811d14c2261a550c17504862a825f0c48313452f7e323938d133612a25e9d3f114660a925e7c45307c22b7c3388b24979716443e64bc984b2192415346178bf2185c86486a4978308845524bbda56e372a254c6c509512ed643d8bb3a866006a5acc64704422d6257ec2b915f92d563c08bb2839b00ac99985ed039a236257ec42113322d5457e4bb38d8a4ccc2f693b69757185c2b84ba5863244c4886442d885a46725d1c5e3147300ac0f78a3897371b4c5cd4ba18f02202a5cec95311ad2e6e22f9257125d03b632780ec97331df42d589db181103b636b80ec972b1e04210880a8d330c6434c4b158bda07bc58a4b93843e3d425c8c76f06592e1e29385a50aa922ae202880a84f30c6446c88d710ea22ac91e81c504f20d425c1c8d916ff22048144b7d8bfa30125acd37f00352d5626982ca968b19242948319210a074a03fc6c90ef64c6c03f4b35829216d23c8c221166102fe53980be8eb315ec8f747198442006a343c7990e4917a62fc87ad0d0d15263de88c4888b111421b8790895b0314166c6d7059907c61d5828483d700a458341cd8c8e158443a88810cca523c0e6409b8076119401492c50a9212548eb81eb03e2236446b8561110220fc04d80f1071a208c111864723e2198c33087590e3217a448483d1103e12b46614b338d724d52598c25920222a9258ac667038e0d2414249a98da60da41d589a896231b0424e44bf8f0a12fa587c52304a6148227ac4f50b352c3624a88d90ac2104224ec24b03da086c24e415182a24cb2164c733060a0b220edc1db1299297679a88b284a71cbc52e41dd83ba4b347d98253140a13e485848958f022252580c4bd255d2bde3ed87e116791f365268faf0f992bd620490a895e310349534abf88be2afc40047238e46134c9574aef8ea2221a571cbc9129a18da56cc44912491e863d0881a8c4308b431045198e86146255fd13907e12a7e29393bc952f3d1c083814d1ead2a4e93d816102192a461e1881a82170d1c085473d8e7a504253dc75f0e42432a53cc3191f3529de2a188ca94eb092c12c8f048e970c043a5427383ae1d4c1394a71843a477a12dc6df04b52956118931c83a70f3c0e9438788420e1a0c7c357031d128e22684a293eb1f944fa438f8fb20e3a3d4c47d0f5107ce23b81f28f4f1c843d34253883e094a264c47d099129469f79302818f21dc06340ed88d603b251ac43b2131018600080608ff710d43fd4a09a18a508a503c4211cf927d63568cb090ab4d8486b47358d724f0a271c3cf274906b66aa81ac839f089c0e742d18e6a0c04087885521f2138c168498f8c8e309c50843938726505a138c3a304e10bae16c90da85cf1d0417382eb0e7e263a483c6d3120d27be91e8872939b07b48c349cb84464e024d1c45317a5264e2429121014e02a446a8187149a40bca50498184b2490a4bdce931d02052c7644977886e424a4bac451099a498a4b6c0850a6651ea4a5c18b23c915662d585588c0f45fc88043f587ea181a4a1c46126b924ee72b8df514da3892469c6cf0189233623b88c58716253435044bb801e004c27484bb08760ff226cc4d9152d146639e85188fff1ffc16282d704e122d63a7845307c1182e4b6860b0c4e189452a460b94a218ac54f41e580a20794305480f88de26c2405d279111612f42f189810aad20262b088930b561de49fa8314854f11a453c410b82160a9a022c6b5008a4fa20cbc5390906065a1cac395072602a23d3c80b061d122e33b848a8ac7158c8764725899a15aa38bc42113250e5e392830e819f0bd406740aba26602aa067c717019d0e2e35081e30d4d0c7e22983de83bf077c01142e5883a3c6214bc3ab043a4e62146c38b11fd03f609085cf084622bc03a80fd21a6129c039828d05ca1672146c5cf0846129c090807501fa06dc14b90d3261e4b3207ec0fd084604842e78075063e4a541888a6112f600c40ea81fe84a700c43d340fd81fa173c21184a704a60e5c3a884f71012203c453828d089644da146c12108462984146802f24f603a2146c1210b9e06e421184a700e622bc14681890b3b221c6c2428d933205ca07ecd9b0242173c1298423094e0e5c40781b90ea24a5407e8075051a05544a5819c872f108c2e780fd0242148c257927725c50b962e788a705c60b7417382e5036e27041cb831f0b3a1bfc25794248b3b13c493b859c863f146c18f8520915f1d0c9da48a788764a1a450c5ab1b2e3f4a44ac529029a08b44c085548d0f1694293846104ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c3498eda841733e4210807f06ae39cc8e38071080e04046178b251db60a4c60d820b15bd2c9e617885d164d33e603f8ea906ae524c7394ced80fe33ac6764bab97563b5a67bc9af1d4933b676a89af1bc5332e22f8841117a2364665415b88ae13440ad8c7c99bb174490947c58f8a1a8a668c8d706d109a61d18268998f120496e4c37a04e3aca3acc83f11761d648b94c358a62111a5e7c5a9179d30ce13b81270ded30260a3814d029e37544c28dd297f309dc093943697d308c48fe4bcf8b8e2caa5e4cb2323c23b8a5dad21521852eae4d78de497370d5c6f249c582ea27125bec6d520352c5673883571bc1261e0b08986961b3d8c0ba9456960305d455543678c9e0d9a550c3c3046d2286023883f117602745509172901316ac90d88d9114220242f18b0095fb331c7534af5815a335a03fc40700fd28fe29385a513b64ac24e6c87b038d24ee8718f368c530ae4015862880ff42dc03f4825808e4d549ef8ae88c53236446b88751176006c5d581c4894b08840e242158c8e088c25441cda2a2469c591412d9a52435a095c22705722df203fc99500fd03662fe8bc880ff01fc37c816501b235dc10a84a5042a00ac096807f21ae086437c816501b2117c1e780b106ae073478a80470255085609690d704321be40b280d91aee3d2c7b286470632085485d88df2665091613b8a96825b04b403f86f902ca03646bb8245094b2bf47d54245825a00ac03f90d704321be40b280d9079e02c4122920906ae2c8c79b83190577011c15d4245825a01fc37c81651aee2ed45e7807e825b01fc86b821900be00d406c8d771f0e33447ab86d3094901fe01a82450c5209dc0c290d7043201fc06c919b00560f3c70b8e3301620c648f89115181a00e4023893a80ff18a486b8219006a061412280d91aee117c1e78f4b1c0e3d9402083190052191c930812d23e201fc292852b117a30347c58f8523de3e242e091aa8c5303646bb86291e963e74a4a8e168c53091406c8825139a3a7c31449cd9d3e188471286cd162920966bb8f571812381a122c03501b235dc1e78245030a28fc86b8b231f9639547c382190082009c325c0b106320aee4108279904a10bc95c4245806a03646bb82451e963e747e58e171c763eac10e802719b9091606c824504f23954a4a8ffe84f300d422a80d91aee117c1e78e3b057609e4314c027008202c41e789cd0c5109e67128e331bea052410e802b057209e43258be90929192e15c802b06320744890852521de208457c80390596469437f86fb0a7d0aee01a8e3b0576009c02380b1079e3c3c314c825020e42ec18c88210442366215dcb9b1c49091601a8d771a9a35447ab8e071f0e38ec7b28319043a00a40f68af5139a20dc41a80b5016e21d4440923d038a08541238245056a0aec326864b0ac904a601583cf008e2fe4217882081b300d467680d921ae061410c81290c522c34323933311b215842544b0d9aee3d3457e8b228c530364676812921ae086401a818508be18a4362919b161918a66bb845f1e9a386c0158041186904a601a818500ba117c1e78529186604a49c58cc311b20e6c3498096825330cc1ab86f9028e435c10c8035030a11546bb808108be0f3c5918319168a18a459185291f263bc43208b991f1a3e542e08c1707961b7c0944c338a52117c1e7902d0df2051c86b8219006a061422a8d7708be0f3c5918319186e18a60588363186621a443288d910f628f424a82b9003618a46d74c3788be30dc7054cf180562082676d0e301b12c367088b0d1c3530ce2948863198630ca5cec5d1090a029c89081eb822a4a5a06ccb9d01b207ac7d08ceb8d8a4ccc66fc5ed11b2158439341eb973a03640f5803519d6383c6bb8cde99d700ac22f804103ea4b4c9619021044238ec08340d981b22a5a674c6c527b503660f58b9d01b1337e71d8bb595fa041a06cc0350162117c71d8107176a125406c88d8976b00d471d8107057200ac05892df04422ed44344b9d973a2a5a106c21b04192e7636981eb173a525491188d910ea00d466f81ef19c638ec7084ce38056089c9d14cdfa44623644318363079e117c12a803511be257436981ef08b6022c10c820d841a0a0266ec1ed17f62bd266cc6cd2771335e015881e98674b7c591460f8262235a0f5c60f1aee07ac61983571dd130ce0f58bcf952e1b4c5cec02d08b6022c10c84a588422f3a0f5cd77152e12947a381eb1bf912966bb845b094a37fc774803528964b4c74f8f5d106a022c0838485043204c2252c45b1aee117c369922311ae236c4038035173a3a7c045821903d612947068c331c012e7657a8de896ab3a7c11c4a979d3e4d6a307c0911aee183c01694931e8e1be486b8e9f028e086408386411eb22d5454b4641973a0e6a307cd7719ba183c8cd8dfe8c1f4ccc46d8807008e1b1455f85f923ae090c46c860f0cb618e422f8489079e335c0bb825519b2190483e8c091c19337602386391aee117ca498f471bfe3d6c7ae802903ea4d5485e864f069e1ab441a817711ca12047ac4cd9a6aa382266bd0f71bf920860a480b1063220844328a2c99a33e1c9048e06952f14a46bb8f5b1dd2116c4b1808b020e2a5c10c8b4517323d74663c0ed0189331692881c49983191c8c64cb386c211646a9835906da31f2658cd5306da0d6263ec4db18f7) (ReplayFast.packedGroup 6 0x201c46d81f52336017c03f8201037a050c76a8e731d522bc4127893d1db5093e2668ea90b523b8c5e491e1044e090455e420ba54e2b2c75285c50189050e0de81450092466c038807f02861b4c3678ea519ea12b20dec1450092101c22f92d3106a22ec8f784df100e236c014807f06d20e6c58380c51d4e399c0c983da828b0124a25807f1cea01bc03f8049289634848cd8ee100e2050c0a286cf1dae3c74772414580de0124969880711b6466c038944b080e01fc1cd80d08287274c02440d18dee3b72037c049289601fc0148b071d550126068820b080e01fc03780491ba2011c31c8de50c9e050c36d81451bc2120407688e519a2379a0a2c20b00fe01bc06880491ba2011c31c8de502861b6c32784070ae60e6c66588d7107e22ec472845322e628741638571087605d41218dd50bf21a8c5558dd3028a20bc52a89b2828b45cc0ba8047079e2bd40a2414380fe01bc06880491ba2011c31c8de5196a32e410584071bae080436981ef24462b445639283238e2afc46b86d7049a093c2fc85fb107e379c8b985ab01ea2b2c28985110a0e2abc5698fd915920c043a3866f0956208c56a87751211012603f806f0416196c03880491bc21bdc037807f009237841058453010632ec068865b00e2117c1e78dd70da607bc91188d911be218c4ae8143223a1d3c6ea849904aa374c1068362828701fc0378d16809301bc068820b080e01240a1864f090a0994a3a86db0bd21a9a0a1c40707362364293807f02850126037807f037a1214105864f1bae07bc3698201080e03441cd88d7117616942b984530106117c1348de700920fc42fc82d105fa07043e686a085fb07bc46f8827080e1b4c2f1863f0416257406886710cde086c142828113520bf45c442d1880e03441cd88d71176117c037807f1bae06f410585a504021b4c0f782691bce01241f88453079e12646e982d1001e0f841f285070a1a2f543098bd885a300ac24288df12ba238410d8829050202c41218f631ba901260f786d3080e03441cd88d7119e237c4ae85a508be00e402483eb0b0a05d46758a0a809303442038c1b009207bc369839b11ae22ec46f882712ba01fc65a8cb908be0fb431e863b09c21d1c3a485e7043619349d0828084d31b5c2e88bd6837b01fc037840701a20e6c46c8527028740746f2406f81a2082c0a181bd00de193c2a0865b00e201fc68f86cf08a627e421081011a32340476f406f837a082c0a1806f04d20a46203807f0da61b3c57e42698416011c32d8071080e01fc9418801238e2afc46f88d70c02209c41f917301ea0e3450f85e308420484134863f03d207bc38b8cf51d4e005c3a7426985a22ac20dec20b028601bc06884070736235c41f88bb22e615c40ba81bd0db6108450f8ad7164a17d430c8b26837b01bc20380d10736235c41f917302ea011c16380310416114c32d807100fe10844fc8a1f063e17cc25e86892926051c67a8e8d1cf629cc29e814f02820c9408341438416034403780470c72196c038807f0842050c76e949302023aaa0a1c07f08a627e47448d210122196c038848907ce15cc8458487140e3a6a037c0d10416101c03f83e700de050c018865b00e210840de835719ce39c445a85bb149106f650f864f0b560d5c58a8e7709021b5c2a441438062114c32d807102860d5c673842113f2287c18f8e630be612f45398689157631fa0a1c39b11b221d40188421063e12f43448357028e287c2f985e30062108418f845313f2196c0388ce71cce398c53981cf029639a47328121064a14f4530814280df0a4401880d10416196c038840700fe0f9c2108a1f063e178c94f84c5037a17f435c91c900de237c1ab8be5104e39dc2d58268837b39d46908edd01062f82037c20b0062108418f84bd143e178c22989f901a2101c03f85fd0d7218e48e48c810002001c46c88df0ce219bc03788271822321439a8269037a152c0f780db1cf50a46068820b0062101c1cd88df104e169403f83e70842287c18f85e3253e09a45cd8e7484d3108420385fd0c721cd463b803903d2142c38b40d1841601fc6768ddf08ae32ec32d80710522379426682cd1bce09a46f0829b01a216ba134cced00fe082c32d80711976377c1488de504d2101c45c864f0db64afc6ec8221059a379c36780910b52126c2e3815b0c52374a45ccdd704021b4c0f7894f15a20a6c36b8de11bce16a42e38aca85230a44134c20b00fe33b46ef84571976196c0388dd1010622e4327848503a214c42978b2904ca1b6c35384cd22ba0b3483a9289001e09a2594cced00fe377c6e8820b1172196c6078de1197601c46eb820103de171c1668de70b522b2a45cc07f19da377c65d820b0cb601c46f285fd099a346c2e38ccd0dee0c0c6ec8de11ba60ae478e8de70b521ebc5948aff165e22e41614d1b80fe33b468bcde50d7217f422f83811bad33de22b8795084a172c68d4ced99da1b3c36986b9041601fc5d5864f135e33dc68a8ed908a627e4680cbf915ae337452a818902e533b6676820b1a02345c68fc6db080e10845924d1b8bea17cc1ec92989a2f01fc9868cf69a0333b4023807f0c722eaa67cc5e3014933b603f835715bd33ae12193ca943f114c50f4adf935e39ba105c07f19da33ac6f1807f04161b3c7718cf906ae39cc038840715ae05d48b9883f11ae)) (q (ReplayFast.packedGroup 6 0x1b64327847711ca20d456c86d9040207bc1b786d1083a2f321b7d2d31bcd07c60f88068856f40bc22341f181fa02ce23580491a1a3a8c684845303e2377420581f7016600dc24c820125a6253c56388350e9e0f6441f8ecb0eb2300c5658e930a26279a059c0491d4637740fb840b1d02009c05941f188a627e41f680491d023a8c01580c983de011c2358929049221044218875117e072497e8627083102ce499922e811f4d24352406980920f6c04780b31ce63cbc03492f326623bc462390d71bf200ac41b822f03ea21d49d18b2280d3012479785691e160124797844f1de203246fc8041081607dc01380691076257474f89251646047c7a140c9809203f479740b38192438c05941e786ce1ef41c581e6827700a441040b38192116c327808107b6023c09d84770166111a09dc04903e2116c4ce8df3093204ec96941f180923c1477681f11be6009c0fb8a59006a20dc43a8e3b19c6024a0f8c0491dda3cac0168e3b24ba024c77d80b1005607bc15c8cc525bd079e0f384f48193023c02482b71cd902be042915f088d023e057808f0ad201246bb8ecc811f02bc1ed80c903e21b8404741f186ae01247668f7f1c9a009c86b822f16460ae40fa90a125a5032605783db0191047e36881f081f707bc56840c98192121497140c9890a01247668f7f20b23fdc0648e4d004e296441a8e9f164604fc0988fc4819301246da8db7023d02be1ed80af01920d5c1b780fb04660f960248ddd03ea4b4c014883710ea07242f19462819325f4064804907ca3a8a05dc0bb22b90f960248453225e377424c804108160bfc09dc5e3187502be1ed80af17d60dbc1ab80491bba3a0401392d303ea20dc43a81c505720f941188092815f02bc09d82b7883a425209dc45b03a2012474f813b056e435c09f912121de08040498425095649c4445850d093512ae2fa86770596099a24dcad1159a1894569426784ce2b52212c1f503de388a1f5c45b24e2328439587630f490ade22d81d10276080402480930c9e0f9c36b90d70cea19c4938888b0a1a264c50b862d1fb247040fa877d1ca1099e560833f158504ee242808300961a0c4de802d222e099c09d910b031a03360dd802309720302057c3db015e032622681d101671b6451a40af8c9e121404180491d023a8c7648453203e14941f58ddd25a620d445d883b12ba20dc43a88930816010401581ef0092342c683864f079e403c66b81c50bce17bc05780b301620adc06480cd1d2644747658467253a408430b82810dae4e4c76889090b4e1dd42a943eb80923a8c0f78ec91d02287c01580830c9e121480f8d091a1a178c0e48873211a457c74989c515050f6e1f583db084a012424d92f302d650a224dc0490ad239b2212c21900920f921f8c1f7194d0fb6024821b1d450fae10c804907b60f941f58453213e1d5c86b86db0c9e114c02483cf07ce39b49988477119a37440e0804125a620dc1f68ad923a50fb6731911d2496335a1f2d0d706ae099407d8ecd0dc2029c99443db87b60f921f5d0d71ce50f9610c821b21ae399a1edc21921ae240c10c821b21ae049c22981d10c9e1214041804907ce3a8c67a86d90aa223340e0874f15b229320e0c2e3129a07021c6c5c50d0d0d7601c8a6c81af035c0554325898a0f7a08ec4d5023a039a180c4d90e250bf632786d70d410b463e1870285231dfc2f5865e84d31ae476b420b94e61f0c1ae41e588ae1b5c21241bda3f620d452c41518dae33da0a2c5a527f5050e4d9815080ff076c0f2871680df12145868a0a80d714a49df4049880e01fc22f80492336512c9698835107e22ec8f784df028645cc0ba8145037a01ac7708edb109e3b52035c1bd028a01bc02492d3106a20fc0a18a1d048620dc22f840711764a742fc8875005207d403f806b0c9e1b6c352843309023b4c95f8097044230f40e285e305721264742406b837a051402492d3106a20fc0a1917302ea101c22f88bb23de137c40388db03ea512c020807f1dae3b74229852d04163b94367849b0b4642ac41c89e902ae13342cd8e891d72051c74d85af01620ae403587ff24e5082e03f804925a6512c22981451dba06f476b806f106a20fc0a1917302ea101c22f88bb23de137c37285b30f2a227c33f86790bc6082a0dec14500de01249698835107e050c50e8243080e117c40388db005207d403f8369258a124c35685a304d2331c76f83cb053e01240a18825037909a6203804925a6201c46d81f5028600a496286ad104a0da40378835107e2874121944b00fe3b941e5829f041701240dec2191879051602492d3106a050c22f8407100e236c3ac849280df05140378143009200a40fa919b080e01fc9628b0705223aa20a2c04900be08040fa840700fe050c969880711b620d422f839b12861d6410541438092466c038807f028606f40a28e73049f1bdc76d4145837a050c0a2804925a6117c203883511764a742fc880711b600a40fa807f0c9e51d436d8e7108a6120488e86a10f7a39dc8c383692496441c73741bd8286051402492d3080e117c41a88bb23de137c94e85f9100e236c8cd8071005207d403f839b128606f468e8e731daa3b8c041848504ca133436f85c50d461a943db84410caa22648c38c01015a45120ded4751cde339c78e8e7682870124969840708be20d445d91ef09be) (q (ReplayFast.packedGroup 6 0x19e433e910916ad17be2d2807f00d2376c75081ed0da64034578803911be25742f4445d8486117414045e9890a11747ee435d80d23afc1ae8cfb1d810d761ae900c822701fc03481128bcf00ec80641139cd63afc6ed803b08ca2ba49aa900d106a044c760883f1e9e0d9a2b7c4610abb16947f0407f86ae01fa2acc9af1d7d152e20d8a6689b7299c26484ef019912fe00f81ba88bb086c75042d18442086c08341138d9e3b1a03fc4bf022649bc090845b005a022c10c9117028e38ec913883d24ba4824034864f1332287c9408d85097a178c2f9807f0ce207a41048039009e1a94168845d09b6024c7da903b001a3dba26dc4db1e423fa416a83da89b7136c2a585591e2218c41ed455980560ae40e3887910a2430406d855901623efa2a5cf7305aa16ca26dc1071f3200347a944bf822649bc09092090ba2136c1d6c121084213d49408d85009e01340ff84f106210dbe1b7853f096a22c208fc95d023d0b5636988d284a7152c5be41b388fa0fec26486d70ba225fc25f8a50833b11942d4895324a9044e4d7855d082a014439d81130aba15bc2299357082a01445338fe50be617d423e83fb09922644018864f09f242c46c481ff05b60b5416b830b09e602bc129819d23c606cc0b9878b0bce1e841d68ed08adf114c7f285f30bea4d5c25e847d082a0fec264805114ce2644018864f0cb601c4057825322ce478c07b812109de1c5c27981ff0616215c0d9814702e61e2c3d085e7075a15bc76c45e788fa193c2f3456f8ade1b4c3d0847d0c9e16cc76f83ad0bcf03344f945b38b4a149c52292b08adf399c7538e8d1cf602c4615455d80d23af40348ebf0cb601c408980310c9e157424081210842287c2dd831f0be601fc4578a73116a1f0c00b86ab04121c5a2aec069022639ac7608ea10aa707bc3698551a562152e46f895d0a93086c9764513882a249c54684c92149044e02e86db00d2193c2899235063a044a289c47d1a0a044a285c46108ca3c8a27ac0310842131418f44e1824247d226dc5c10902193c36b8d450f7a0bf40f1929304d5051646c88930289079e240864f0dae17040f344278c9e12043fd8446865f0cbc1bd42d18902114c32786a505a2253421344d984420ae40158bb2822700c422986db0842044a256c45305961ccc2fa8c40817f3d5c01580be87db3d540a08f9a87cb00ac15c81cf25d6036a15dc77d13b609e62d586cf092107c60a682ce828300ac18c8221104202c413c40bf8c963e72034c0bf0282469c0344141817e1b6c3278141257e01a20a0c069229a0124749806903e20504327845703e2473c041804901260f3c7408e6d054700ac058831904420aea0fcc6db04ca12148c7845703a2020c32784ad03ca19e43e6855d074602940078a0a83e3012405f83e703f23a4c22b8c7d009239b40248093079e011c0f841f98db6020c132848528ea029c890918f129a079494441f19d963a042958cf08283115c26d40bf80d2453405f40c788ae0b2c399879b0add02fe02480bf132a3a8a05fc9af132a01241e78ddd1d2601040148a59106e086c40f83e501623a0205ec02900cb07b449492591086031c03240b382ca024a034c0bd009201a47bd897d1d9101a602480bd017e3924013840b01663fcc36d864f0cb601a4764846b03ea4b4c1a7883511ca120482b81771a923f0205fc0bd009202cc7f992091d9102f605e80b3024e0fb41f380bf02821b6c0f881f908d60124a3290e31d2637749158eca84c700a461341f988a612643278481246a23143e184c722b907c636d864f0092438c6ee840b25a6136441a4141817a02fc22984990166049c1f6846b0cb601246ba81f11c461094040802908160d3c3a781751fea05dc7cd915f155502fe89780bd8166049c22983ed08d6193c02484e10db602f48718d0d1d023774015840b25a607d441b8835069e21d441f88bb11ca05d450e8c0b253a10ec240824309be17e476586a321163a4c0a08093057202fc10c81c4817f114c84f87570bea17cc3af80bf0e2505060aa8a55028102f636d845300920f9c90480311a1a3a040fc8e93017a1014089c8b3063e044c2fa85f3098a098c090871300fe1f120fcc02b008e01241e785290162208466b8093108246bc5f440bd809248247408d0d017a024c15c8421251630ba05ec6db08a608c4151815517d2427c0fc81fb04c6457c05e44e181660fb4023865b00920f3c7aa81f1006a38ec04984e11c46009c27a81530e723e6a27ac0491c46009c043842504322fec96944e18092011c01a8e3b01260f3c4aa8a9b1f35136641f88e522e610ec58044b982ca44420a0c82f028112b636d848504ca463c327923508a60744a3a80830e9e07040ed917d1499106653d863281db200c28f40b38166114c1f6804704ee012420c8ff113f2522426a8093084a1014514821d125e211c421895d100e047c85e8e511c2a03b41248ba51c951066059803507da012420c8e3b0126089c78780c90056381220cc04708d6012450f85e3165a07bc20c8093125e210443a8881038e09247d29192883307bc023846b00921fd41ed80c90da200ac7c140b387da09dc05943ed8cb601a21edc24904364bf21b7c53f037612e401141f18c9e01a405984770db207c41b78dd70816239441a92d286df07c403480b306de101484a436f8166) (ReplayFast.packedGroup 6 0x1a5c1a1406f88fa193c13b86db024e48d40378219002e0044327847d04ee049c36d923508a6427c0578e931d9201fc6ee8ecb25b6050c736406f88fa193c36d923504ee049c00b801100fe37747648ecb25b639b40fa806f1d26050e60181771082218c09bca8322563a02037c46f0076114c014847d0c9e1b6c91a8277024e02bc037909f080a08c4917834f012620dc41a817510ea20fc0e2809d0572090c7408143231d04d6209806f88a611f43279235010a02bc80f867907c20f74007872b07fe00fe3018d8a807b07dc611401180fe01a401e8ddb00fe00f465d847d00de196c038801100fe00f401f8dd703de0a1a050c29b046e26e201fc03d00fe32ec23e806f0cb601c401f8011880a004201fc03d00fe196c038806f25b6374423283851bb225b46ea8cbb04420c6400f8de102ee14ac01f8243041e221485d8867108e04d400380a0807f25b46ea83851bb2196c038847d06321b6c65d864f0d4a463c3018329007e289450d86cf02a2379a01fc47d08ae193c8898baf0bea066a00fc3850db6193c14d852d003e04dc00e93190bea17cc18087890ee100f601e802900de01fc034840d03ea00fc735922f100e236c0bc8ea104021b4c4a78ad105361b5c76089431d8d05e601e8069081a00fc73581f5005248bc41b887500de115c1c2942b1d5e403c0e285e30572126473f403f807a01a403781f5081a341422b865b00e2020c0e8829b0a6214bc76081f922ba3a840f286d31d8e250c2d488df115a257401c85e8807b103401e401192ea454c26685f50be6004425d9022807b01fc01e820107e2094a01ec367039201bc23e864f0db648d41c2827708c225b4014865b00e21a140fa82cd0926250c46c88db10c621d44408807245e2ba46728ce11cd23994003803d007e14ac18c813502f208840e2820f056a0972249ce771e263a72182c45706090726206836700de01fc0e4820107e2253c14d8ea726a239c20e4c0290cb601c436d838503ea0724232803b005248bc41b883510ea20fc04e8243026e025c11081c521c20ae42f18a6f1d0907264b68e711cd2399400f813704420c642f1824313de072220cc6d30ba50d9e03784570cb601c49b6830583a214c4297830486bb0b549aa4305a2ba25d209bc29b003a11f4327923508ae463c35287c30c06133c180401f8536007c00e847d0c9e48d422b86790f361e2409b8300837f08040fb8113881a094a067c461037e124a037c11300fe01bc6ef80cf1cde0d74769803b08ca00a468a847d0cb601c4327840d03ea2ba41a78835100e05dc41f88db1d2a02744a1808504863b6480f8453015e1b5c91f853d0a760c121aecd1506b9033e067811300ae01fc0378ddf081a07d41b385a91db229b436b82011d4a1b4c2098bcc86cf01fc0378ddf03ea103408992db04020d9a067c06f1da601fc6ef8113081a07d40678ea522de1b4c121875525d1033e769808308fa193c36d826513fa463c2c8901e80df01bc067811300fe10340fa92db040210642d2836688bb137c2c1436788262f1c1b385d105a91066067811300fe01bc96d820100ae4a140fa840d1d4e1b4c209836780ae11f46e38bcd0d2e43420e5c161130501be08980cf00ae01fc03792851bc101be08980cf00ae11f403f92db1bae08040f786d32562236422988630396104c53e92ad1b8e374c8f6806e83974ac446f895d11b222046eb89cf242a434410682430436083a067c11300fe033c0e5840d03ea0a1e100825388262b1a0e5c07f1ba211940678dd70da607bc1008ad10dae094c6f340cf850e044c23e864f0db648d432d8071019e10340e580171ce1072e0fa802908fa193c36d92350cb601c4232803b26aa48bc3678837106a21d441f809d0486072c00b8ede8397114c327836714aa025c53e84d91d09033e143840d050e0e6c46d880711be209c46c887510c6149c2d2846108a600a436d864f03ea4034036922f000e002401e810308320cc41188a55213e1c3c73b85e30d9e072c067863e883339a411081c50572398c01b92df044239940e282b301710da60a7941c850f044c03f82871bc211f432786db246a0d7632d8071002f4a14209800f002e22d217ec529029a0aea143c07f1ba201fc08984530cb601c4143840514fa0bf46e98dd90572053c1ae8de70d9e1df451f435d8cb601c417e845314fa169436d83cb0ba229443c782cb15fd0c163c787130c061a9217ec45308fa193c36d923504622aec84f915d0be617d426284bb1fbd0a1e03f811308a6119423e864f0db648d432d8071050e086484f80af1baa05dc17e8de704f223644318a8314fa374a17ec64f14aa5152143c07f0226119436d82871bce09e436788d91126104c60982311bb23024a0e428788a6169436d865b00e2193c52a83cb1bb20a1c6e982b908261744626872d14a10a1e229864f14aa376423e86db246a0c141218287015e37540bb814d0d310a1e229864f14aa11f436d9235213e19e465282870f0a132c301841905f90c1601b847d0c9e1b6c91a86a50d4e2a6430286030f6e080c8ff8305099603a405d80a4822701a40898ebf00fe376c1ae85ef1d8208040348ddb081a0d7475086d303da3afc68280830cb601c432784530e9e3e4424c8e911cfe052c2fd86d71d8e16ac1b488ad11b2237c01c886312ba2a0c22e8f608bf7)))) (q (q (ReplayFast.packedGroup 6 0x2d0457b84b3163104d626b80e6825b04b46278c5a825b04b41a4833f18ad04b662183391891047e58b8b190fba2c72070c38b04d61a9a050cc4518a60ccc62e407f95f62c1419c834915f101be1d1839f0d4d01a6395911e80b33b240a78e80807f1f8c8748c950fc2318201ecc71034e24c44fa87e918e50046008806f02e200f4034803f002201bc03f8e3d00b23c7c04791a726a23f9a047c405269d01be047803d00d200fc81d80591e3e01bc01f803d00d23ed403f8e3d1e3e00ec049903b04424af40a081431edd01be01e807f00d200fc71e803b012608840fa80290022116c3278f91207a11bc0378fe726a224a41ed884110ea18d2037c03d00d200fc008845b01260884119909f0eae047c3948f6f0596053c15c815316b9016601e809300d200fc03f8e3d03ea004422d81d117d6080403780591f6900fe0088995007e023e4b1801080b32e44050403f8022020422d911300b22e4401f912b20fe435c01e809300fe109410084aa80b300f403f803f084a08040378011026e0864040845b222614e401e809300b20aac15682dd05be049c70f948b1a6e36c4135803908de464c5c7833317190166327847d00220b9c040845b00b2444a01fc0110972004413b81270102116c23e82330eae1d8c88980e1007e3524008403d8022265401e40658ede288202cd15f20fd007e25e801e807b00444b1806500b2196c038801108b6020403f80690c9e00f471f8df119a638bc0478481223a03842238e130a4a053401a874f116a49c42028b9903ce391a047c06900fe37c40088e4121c6154c710403d80ca016432d80710022116c04080690c9e00f42408c17088e14d4070808f1b423fa4790915d02b2222a047c0110cb601c401e80e108b6020460b911d0052019402c807f00d204b4047801100d20164032845b007a020460b865b00e2038401a8029025a193c24084470a6a34d478188b522ba07b4113840d135249c40f38f28811f00a41968419011d04b67888419020d038622d864f010212042238c170db608cc91a8134807b019402c801100fe01a4070812d007905662029350828b05141cd403d807a3fa41d78f20807b435c100845b02b2066c2f38671007a3c0a0cdc50b1e463fac0fa803b0da60f6a0acc029093249c444584bd080a05641cd868911b607d40a78807245e3baa0accf2326a23faa096d0e3002103868098f110bce025a032c01108b60744032911d172201a402c8beb00fe04b47178e1306320384710412d825a004422d81d100ca44745c8806900b22fac168807f0402023c0f6897d11aa435c8d28ac3048612ac01c819b04fa222c4488405100e0bfa096c011006a019432d807117d60164040807f00d2360c083874f116a07b4938810704021b4c28688d515a2285c7ec406580222fac22d81d100b201fc03480651c4238bc09f8b911c260c64070c20103de2b0a032c01100b201fc034806f00c9028618c8ac280cb116c0e8806517222fac242808f03da2e4422d8081040225f437c90d7158612ac0cd9271158a12c4070853f0ec6099a047cf99063208040fa8ac280cb116c0e88b9117d6404c04b8fa7020e07b42d2846104022bc4369900d11b2237c004825512ba08345614059811e016403281c8811f044402cc1e5011e0194008807f0142020422d91130cb601c4817841324f212c4445912b006a08040ac80590366067416a81ef0259067671281071bfe383c0628ded1c4e0b540a7819c82f3015c0bc41e58022015c040845b222601bc01a8413225605620bccdc709f6100a047c06502f2023c0e4c47d0cb601c432782e7002d06ee0ca87c70b3504d6213813480c321ec51e8060811f00440dd808e82b311f426d40cd820e0ae4774408f80fe004422d8065014205e401a912b0c9e196c0388081222640bc23e8201019a016402d808f07f249e425881b303ea103416a8bcc819b11f40ac876908261a841c58a67229e03fc0664179822200448958179037739e483f41798022020422d91130142015c01a815908fa1da4327838b0376033407f816f8826499a0acc47d06dd050e4be8010826b19f44c49370814302840088135026f054c04341358ce241fa08fc03302b24cba050c65b00e204d2037c13f00210196008911102a6020422d91130cb601c423e864f0db648d411993710ec619f439487a5084e00fe29f84b1003f104c93c4011802201a475e801100fe00fc6848ddd1a1a00a40fa801f070a0804751806f1cda00ec4a78951053605bc7658e8108de0192037c01100dd007e00880930442004403f8ddd026e07d4014803f002239b4049896d1d26343403f8ddd1a12007c1008ea301423b2c60182cd108e047c768401f92da3a4c6868ddd1a12007c765831902ee11bc2f8834f0162101448a8e80826f004401f806f9a1a3424182403f802201fc0378425040234246ee8ec91a1a3a8c09b8e6d007600fc7498143002e3b2a01fc64f08fa253c80f84531a1a342488e80af1d9600fc23781518d5a0f6a09bc7b102a201fc0378201002210940e48ea3043624dc0ba81791d26114c7648ddd0c9e2b443688ed10f2e19e42f1900f10e6423409b41799a1205e20e4c0111d46024c11381c8807f2b343278ad1093619e43088721007e2b3a0e4c2371579066e199833915821cb456a4179826a015c23e8f6302a3) (ReplayFast.packedGroup 6 0xf60b881590fa6114c008806325f20edc01e40638d6e018c12e417182b202ec008817104a63b3a0b8c7d3002202ec82d81711ff207bc0e880110fa602140ac85a30176024c3be8bf105d608020b8c0bb0022438c767415981761f4c00882e1010a05640b887af039213044d78267840210945f941c980221f4c04284b708a610643e48769148105c60ac80110fa60b8404280bb1b7236ec7fc8171135e13347278ccd093207dc100809309822fcc1d587df177e1e9c5f7417180223fe43e980850a161e7c04983ab18c226bc72790dd03ee2f5a0acc0110fa60b8404281590f5e11b425b87d304ce0044042849282b300443e982e1010a02ec82d83db14fe056476790d70cda19dc11a83eb24e2222c19483f50a1a323c64a415980221f4c04284b70f5a3fe464b815902e2109c0e4877d1c9e0e5c04981f704020d942a342e1a1c60fe20acc67b0bea114c3e982e102b205c418781c882b319ec2fa84530fa60b8426c8159061e135a20cc7d3195e1fcc3f58c6f099632b21fcc3f90f5e004420c86b707f1136622987d305c219ec0ac8c9f0bea1fa41878c9c8933114c94d936487f302ec069c0111d9d018e3d787d300c612641f3929f195102ee06983f90176094e129867721ad094e01a80a50a0e222a05dc0110fa6034c26084d9262a02ec1fc84d904a502ee00887d301a6130426c80bb0f164c54024865b00e2004427d820115a207bc75544fb834e10843a18741280236a21fcc4d90b522caa0d3c4f522ba287a069c049002216a426c80d30f5e069c25b42eb8fa60fe494082eb221d109e3e984b702e21eb421381c881a716a426c8b2b09f61f4c008851101a60972288c5090a2249e227dc5a909b213ec1298b2a89f713ec26d450b8fa6325c25b81710faa132c64a44fb89b22f3a26dc7d303a1136605d87d30022021226bc7d70fba326a265c397061e17d49b240bb81761ebc2d484ca896f1f4c25b44cb8d7a1f4c00884cb09822cea265c6bd00222cac02481a788a61f4c0318b3b01a74be40d34063876e200c28a85090a22126427e8c551696322c6449313191a2fcc03180d2896b00a425544998a1214441ee403d88a61f4c0088859007a1f3c3d984cb05c60b5c150820306ae12620b8c7d302e1126618e848681771b3c2d48b2b0d9e438c05d82538b8e004476b8eb90efa12620b8c17104a512660248ed71d723b1451f814f03f344ac744415982b232ac63240bb8d9e004405d84530fa608c4170931481771b3c05d80110cb601c402490e31a423b1425a831d1cea4d546f240bb8092438c00884990d9e1f4c32d807103f21dcc3c580bb09ae28fc76b40bb88a600dc26a912b02c2046c0728a471b5202ea26bce891dae052c74d44cf88ae1e7c11892bf26e2238a265c5d70f921da422344b988fe015c3d784610b52235c22e8691119e090c2fc89fd0b12100a25bcc9925f213040b8c3b702e112d60c383bf17d223b496c940e8927092c24944b39f8614ac7e0445d88fe015c35e85a908da1ebc46f88d70d2223ec46785f913a2100c217845c8963012471044ab85720884295882106320524516886900c22192249c649092640a2251c64904b22ffc5e0449b80761e420adc5c702b5126622b879f02d208c49b8882a89274b3c347441996761f4c97c87c909821ecc37d81a710ba0a82191c4710c9209641108bb883a300440e892f903f20214191841904ba109e1b3830e883308042128ad08647004497c808500920974008808508a60c3c1cb85f507ba1444209832316550fe60188011010a0fe401e87cf05c60b5c0ff928087f300441db83f883a300440fc81a7002202141db81d087f3094c2848511063d07e62298231077e19ec170867f0bea00f432982f310060b5c0fc42d5982630743158c24807f1f8c01f82d50ff21f9c65642d5807e1f8c63787df18d5021616a808487e3325430f8c92850f0a1c76543dba0b6169c83040858d6e1b447fc406580ca43bc042844686930d2459c43b78f9e1f2416b86fb05e50d2658b834916050ebe2dc939e856b139c15a4323864640ec2d3903c874710ec5e5439f8d764dda1c9c4690ed50c1610d8544856b120c182401380260ad20acc7f102b101a639f806885d3088c5ef42df85be0ba20bcc47f02f10e2e36f93e4870b117c285436f88ae133a1b3c4210e450d3e2e684a2855311bc1544017802e0eda19fc65b10210cd6008907c852f1afc14b40d385ea034a174c2e912410cbe238906883bf142c81e846f1e3d03e630585210c3603e40ef43298dfa1c243d243238b5616a4822430583262aa2180c1210a410b9e75f8e7f02963a420cec3ab03390b3639f87690e2612d4258851e856b12dc07fc0ff09e10ab61c980e085571e2c1918374839332540e48c96834f069c15587f10fee2cf2155cb190fd22c6a14dc47d0992079e1fd81e6850f3a4c7648e811c6e39b2135c5a51dbd099e13385a70b563fd2133cffd0b523fca12ecb3716761f5459c42539932325c3ed8c60841b2c4c59587e5165d07e61df832e83cf448c8b882ec83cb0cd404941d1962e301459c41c98faa326208fc11f03921fdc3f28b3e83932cdc3f08b3a83672b749f58ae6834f2ce459b87ed162d067662c8c4b067e31b20cdd1bb004505c642d817119361fdc63241718fe21fbc3f48c6282b31f5c3f78c668287)) (q (ReplayFast.packedGroup 6 0x3fdc0248fed082617442068b2086e7012418e8fec86cb08947a8434b80a2152a194c34b00d2031419480a0828b0e6c46c8561112616942938555028a051c25e808724e208644304329806a115420c8461010217441fa83730652454c2098e25111649e426981711e0e00ec362840d06ca1254529864705510ca623080491fd213349a792710d8a0ca21b9c4190b4a0e441b983658d8a10341b24439a05e45b21b9c3f5082649e425e888b0b4a149c2e883731c56124c1b28a4b0871124e1008ee70d8a2f5c301862319250e4620c85a50a4e0fd409383911d3e35dc09f81070df2435c3c081470432155447888e92182167c84688dd27d23f6c6648dff1c1e38ac541817517390e4620c83f509620124781840d0736235c41f8c031f3204dc1cd88d7107e46140ba804918063e642d285d1005246a40818391047110e61cd814511b2197490a44199d3e041c4ca86f91aee3fcc0a381531eaa149c7cd841908263f9c1e7846724c110ce2f684278572273443444199f361e042939279097a155c474908d14f228b21fac19d005a02042e88121250210846c28015009e362407f43e982ca13821b9c6b307d10d2e05083f5069601a406281d11d4a17441b943f98826058453e8037023613544c5843307c6148c00c8a9507fd0dce2d286c5165506be1e181af030e26ac0258161014e121411d81ff21a20afc95a83730f0e0e621fac0691d450d2e03480c501420fd47518107044a012475082418b96104c120834a87eb3a8c23081071d4a149c3c085a50d8a125c51f88d911b62f440a78893100e39ec2a78037097a40944f38dd7020601b21f8c40b23dd0fae0248ea0838f071c33343e9950212821edc0491cd50f66363828487ab10148e240ff8a4603fc29043978bda45e207fc4af01fd043e0878e6c86230c443c64069952e01a207dc0491d8502ce024904680d301a44d780fb01650d9620985d118f101a61b280b300d21b4c77185d116550d9605980690142169476a433f87e231e2194c167010e086420283d9092a28cc1944069952e01a219ec00517690ca6938887f0ad50c4649f858122d50a6e12482e884a701242ac40f783de17b45014069814202cc129806906ae26bc0248ebf190e39aa034c069045223bc366823b183217447188e7680d300c45448121135e105436684610b4616945a98d111db203dc16b83c906221d4427485231036206486c87a900d103de4778adf135e34440188a8903d203dc76b8643050609440048281232a223c2bb88ca81ef048421085a3115e01444d7847d0f52299c14d84e907761efc07b8a5111d608f43b08c2900de15f45b9430f804a454a129c0b304a6379c0f686cd0603080456842f5a4ce4f344fe42b787aa176c15b91ea84a702cc05082530402174436682f5099a4784120822911110bd602486cd04023afc0f7858c85c305844c54253814202cc20985d104a613348f0824104520d2a129c4130d9a174410081ef179a2f5c2d2840d1bbd02ce54b80b283a3172c0b483c304a6143c8f040b381663b320b8d36d055e05c207bc79314a102ce36380f703a202cc100842516aa2e1216ac2b91ef5074607b8425040208a40e840f78d8e03da129c5cb0f322a420f2c6ff16d503e60c3858e81ef00c421089af024203dc04086f912aa49bc4cc888b242e05949408015098a178c027809301fe362429085a30ba2417444a8fc881ef03e40f2805104a6108411482e11fca10cc07b823b05a90b8611484210baa500427b823b1826307c30f8c2483cb087c01880f900a20f9c210812104a6135402f8ee71fca10cc07b807b0476301c60e8c13168e309438e840f118e1d2a087c04705c103e612981e5098a048421080310452043c11d8c1d182603e43178615170a307c188930e81f313dc278804d01f1043e11482eb04a6043c77342eb8476278a087c5d50bb213540f284c502421084018805f01fe0c04086823b182a304c5a38c07183e03cc17a83e9067a043a129c0310636094a170c80f1cd9094e44d842100620f7c21c812103ca146c29183670bee1c342ec80fe83cb1744768417188fe015c9338dc701ee13cc27c85d502e22c3a0cec45526ae3f9428991f680f325340ed807881bf0dcc0f240b3843208ac059808680f7037c164807a804308ec60940138042004a050c0a1033a40141298e27081a1b140248feb08262c92129d0050d8a3a9c37c8955132a3a7c0a38f9f21ae3ff404b852904322e52104c24305d106760ce80a101f71b4c07d41d184762e120cec0a1009208240e886cd1d3e025c8c0926f08422ef40ce420981423b6c366803106ae39c41298a8904760cfc104824917f903ee10080fa859b104c44592791b8e1754773426788261ec412ec975141e371a129c0491d810746937904c83934f1c0e3c87d038d06760248b0305723dca0b8c76309e6204c3b382cd088d032606d88530aad0286050905f1fea08a42f686f1266902868308ecb20be17b47fa81ef0d8e028472580291c59028601a845520be08a46d98db1084227e43068a5d1efa3cb43d4802b019240f2031c1ef1c5900f63e9803d0022130498f8170807b02ec22987d3002200f404284db0126018c3e790cf0bae4be416b867923160674050939d1fe5018e00887d3007a02140b887af02b202ec2298267006210841ef850904b9) (q (ReplayFast.packedGroup 6 0x108409085d1115e26bc0188a9d112e0054017804f009a25fc4e081b902e6062c0c48aef01fd047610487b081db118c78640e18042011404c40d388c20dca05fc77312bd02ee2d5826a808b01cc022407784560ae40f785ed039101d603b8075009e07fa04cc6f500221bca022c0510836299c3a184ef099225fc2e884e908fa0ffc3d481210f261e843a881ff00e900864d780bf004202642298fe50bea004402287d3010a105440e819d0062459c54480bb10ba2814a0084f31da616ac19f40bf81320084022819d135e459c08e409986ae034c010809900220114076883d0df225548c08e9f21ae051c0838219017e3c0c7f78fe91f323d4c232852901624af43b240bf825202fc7838b451de902fe1e78047017e4ce420380e082530f3c7868fa305463d72076c0991d42012406940e1917e236c8db40d381323f9c1e783571e0a011c06980991d45034e010802d08b6497471d922707da041a04cc3570042026400880450fa602140764099935e0264010804501a60d5c070832881a70044798910b007a418204cc0910042004402280d312aa460474f809304de0262069c09101a603841828ebc823b00f476540ed809209bc579824904963c9a04cc09904a21afc5794099a0823f1c0948f8080430c740108391063a26bc02280ed0daa008408e8e9f01310476076802101f503b654b8ecd00432a5c18e80ed00420faa076cea3004326bc21083570242008402286cb045203b4858916703d204244048ed30b52486c46c88df11ae15844ae88cf050a16a402f85ed25522eac1a584a90cce137c21787db0b05042623284611ce103b6022842106ae008412980491012119473540e58bda3f4a010c229008a1b2c2108021135e3b240908229008a1b2c02f80e507ce103c08480c301d9039602287d30d9608a44d7877913aa0bac07241099192217c02f810904762d1a072c7d301ca03b63658e810056018e2f6806281cb1084090803109aa058407280e7023a004c07640998fa61eac591804914622ce2037c5a92435011604c806f008a075474f819d230220f404081210b76266421092811b0a1314164888b115e07646c48521047a196c03881ff1346164c869423d87ee1eac024904b1ef24b1c82a41d5813201142e081d5152d03a60248f20808b01bc04c80450092459c763404580de011432d807101321084229803107c217cc18f85c1024222bc53987b90f0a204c40b875107761672022c0e900de0264022804904790116037809900921b34885916704a633fc7358ec708ca0bec762864304a209bc10f8e3113ee01142a18bb885f7442c8b38e6b09ba3a44294821f0c8e09245fa89b081d3026417d806e805f045c017842109aa0e1c5f18a61152603a217dc04922ce3a82143c3bd076a0bb208ec5bb070e200c08e423da2ce3b0a037c09900de00b441e82871fe608f4008845b24ba38ec7fc92271f36320c0498a79289a3d5405888a513f508f674f883d1fe63fdc8858f05012625540ce90d71f363f9c10c823c850f01bc41e802d01320a1c008845b24ba38ec913809305f641748338fc908023e0a17dc5c103ab00b422d808b0102048450f84212502298433b81d51b1225240ff419b87fa4b540cd42ad879e11ac9c54287952e01ba11ec46b1ea101be75180991da217040378d0d1a120a1c3cb83c304790a1e0088ecf0d76114c04980111d9e459c50f89f91d7a12b494f83ad1d0108f640b87b9034d038623884691e3d01be751809922163b44037826f0b7604842b9805f01c20cc41e18ecd1cda3b3c35a8251187230c45a485ad05f624148f3882d210503860378099221609bc11e8ecd149e3b3a037c0990b76442c2408bed00de3b4468487bd1d92405c22280e080df02642dd8bed0902459c8858ed10f7a0a1c1e1869d0e9a342415680e1184201bc0dd8be70a0222ca160c46b11410ab622083af146d0a1e04c8ed109ba0a1c061854102e6026476885bb17da120488587bd055a195c32a8437006210841ef8d0914e50ab607082ad00de25a2143ce81013200bc2dd9167024210844fc84d5070e0f8c21b828706ce30841794287805e0c241898606826b0b0409a4099850e49bc143809907ea0312249c31928710eb615c85fd18a10266050828708b6489c88b8165095a0264016808b07ea287c1d686d307ee19dc0d58348887f14a42938fb888330124824409981420a1c22d911702ca051c41e922724ba0044049841924de026220ccff91fea3e6c7aa8a7909664aea04cc0a101320a1a200c0b102650266008809907ea419c182904287370124762437388ca3cf2143c0a10022114c50f89f90bc60a1c0628ed11dca3a2c3698a38850f108422989f906ae26bc09080110cb617444578373090e0a1c0388049140e3afc7508e6b1cfe3b047628e9104a238da143c45313f226bc0088e6d1a123a8c7678251140e0a1a1b9c421024217444578031063e287c2fa85f309ea114c8588051140a100496584f7087a10fca2087130f0a19fc550881a86530c1478f417190924902050c0a100d2031419481d11fee05c401a80490483454c7f641719fee3ffc1fa8e2900923fb401a84550102104c44592790e5e05c42f38f0a83a30ca403480c506e63fdc0248fed03a2328c12043919fee01247f64373814201a406283291fee3ffc2d283731c52) (ReplayFast.packedGroup 6 0x1f3c3d78a5a81eb39cc23192f71f1d00f60938109091e00f205dd1351336115435986430912198415e9466807b00f405d90e31d3e42dc59186f70812118c01785a502dd02ee01e80f50dee010420483cf0c921ae401785fd01de0e4ca3085a301760a9c29487ad07961b941218e97103203e41508751040503d6204802f0b4a093a01ec463007a435c1178138807b3b0c20686f701ea3abc35c8ec1238a236444988d70a4e169423185410912451c542803d1d221b9476382bb06d2051c4c28e7e81eb1bdc11883bf0d723b048e288d7119e237c47d85270b4a340c67f84630a821224324914707a200f43728ec706821ebc4e885ff0762161c121825701ea13940ba829911ce23b424682ef040500f6760803d15021744763416f80da3f3a09cd0e3216e04b6591806d1f75028e3248211262e090c18b80a301520064a1e4109891e012408490e3166639aa08cc83f1f1d04267928ec30076435c85b8e9f1aee0864068cfbb164600347ba40afa20602ba022c045021100566e380570106115401a92790112453c00a8936808b1504093812d0346011408890a701ba034476e40dd8f62097c9468937022211fc02b808308aa00d46bb86f9097e008c8dd80dd0806433493840d188c224dc0ba87b104be4a34088847f00ae020c2a08e9b02de0d947448eb902320afc0b0941f01ce13cc93382b70805011602280d11d3e35dc85b8139079e117c02081f90dee3f42022c461035e435c74f8d77216e1be410c814703ca0f3c020804503f30d948cb8f6a808b149c2308fb114d61e0402241e5833a3ef20d7cec50c8e10241e786c528c1068e0d18111035e3b748719072835f4a340d790d71d3e438c6bb821916463f547c992bd096906be49b8175251a3b8474d81f902df16942308fe109be05ba0d1c04903433b148719052827711842d2858482731bdc827412d824e123c20681af14ca061c536803919f64b6c24284890022020c2a090d71d3e35dc37c8b2302720764096904d1f1a3f3c1e78140825b29940d081a3028e10340c38a6d00724b6c244801108c2169429382bb025a04ec1b5917c83b311543b18563039343cc938413ba0aa3e547eb83cf027506be532818702ea29b400c8cfb2242029c96d8265091200447618e991a3a3b6c22f8f17022a16941e281af1dc61b7c2e887511d6a0a7c1b8881a835f09e417e88d91646218c4c38a831d0d04260d7810903920fbc0938ee10076114c0248ec51a42005c8068edc83ab11ec1fd8016838f12040e3841307f507262448011007606bc0e483ef201a3b6a0e4c489002201240d7812707de3b0c68e81c6821306bc0848e750912004473941099cea01240938e6b19ce104c20686c5038e042473884950a4e23644b28cc2838f104c264847d0b7613ac48c81bb0c060454105934c835f15040938455006a438c86b90b721be061410c86f9028e123c5918061007601240d7800d1eea04ac7c941af8a823f540958fba80c33bfc7788529004e02c496f92bd057221a44328061104106767a8901883130ae40e3412b88fa11540408413111649e41fd81e50e5e3b9c08784388253104c942888b1232016c866410f882649e444584550102246460b8e8e80f73c9c0088f2480eb169449b817515063f8443384df11ba0f54933406d8a521924a26822121764af445140518562236c403806c8097088c598404591d22e1a017d33722724d8a010c0491fd1001e4d7802f004202640038075005e459c003804b1d3e0fac00391672216012c74f80491cd60a6c761402f82521054028802f000e008404c83c300621744544804500221e5c40e8a1f00f619c4502810f06e901160108099000e0114377412982520044017804b004202640038e9f006201cc356812106ae10842e888af090e0c7c50384bd00923b0475f82e70b6504a602580071d3e0fac1ab804b000e3a7c12980491d8239ac6438ec2805f0084017809881c340a476e40758b821e5c1e1803100e6048421088af034e1ee440a875100e9012e01080071d3e1ab40258ea31d7a03843778ecf08a644ac7f28ba31d0103860038e9f0096038475e410fa19e288ca00404b800e3a7c0258ecf08d20c14751404b800e3a7c751802101320044766810f0096121410f90d1035e191c1218e8103de17b40158211207250b2087c9af000e3a7c736810f1d96001c74f8ec90042026426e8e930a520044766846b1d460f3c3568396821f001c74f8ea30022043c766404f829229c42958492800f0d5c003401581ba008a003c31d002a0084377800721ae19c450f4007800e041c1f58f051fce011c1e78ea312aa46041f64015935e001c0108099002200c409084210ba2013c26e87bd090200541f5888b00ea01e44bb90f307921d444af86aa802b00bc210810700421ab47f98ff7002a3e6c3c085291d4603fe86b80598432202a027c02101320fd41f58ea2805f17440174015828e1be402c400780620c6c010842100621ab402780150022287c18f912d0bc619c425e90d704a60a3c0248e6b1d8a3abc73f8251029e089c0f783e5000e4bf200ac021013217444d78421024200c437780150102115444583f500ea435c60b848b0f7a0f2452b401580e60052027c4210042024c0278011143e44b42568671253e435c75e8ecf02563a02027d35b1cda3af46bf8ecc802b))))) (q (q (q (ReplayFast.packedGroup 6 0x190c3e983cb0ba2103401d8d0f1a2612548eb88d7107e4614601817b1d2a3eb47418027258a43ac51782a918bd03b60b485c701d9019611883c115ca04c41cc8374803f019400f40ed8a32130c4ec913e80cb03b409c8169099a454c2098975101a171c0324139a0de2ccc79b40ed906603b2098c2d3223609d414c411fa19e48ec3cb837881db39bc5998ed681831e5c060401f803e2c8c739849b1dc1007e00f80cd899a454c20989750976171c2f985f5099a114c28c91cd22b9019628c89d9001e44fc9ff401f9d6639bc24d8ed6802f005c00f80cd01da12c40938cc9021e04e47138489002238a40328131023e383a09cc13f026304c466481270092043c71041319c4e169424480111c5201946f6846508aa012424b8e2111b2218c0988e0f02ee2a0c53e8dfe826312240088e2900ca37b42328e270b4a125c46c8561026e08640248e211c5201942098c2d1115033600b801f019a03b208fc049023e3882066c0cd009238840888e2b0092388435c80cd027e383c713811f9aee01d46ff40ed802e007c6eb40cd80923884066818f1c4d03366f68e2b04de096432489570d722ed200fc017003e033407683eb009212240088fed090a04fc74f90d71f32041c10c87810c8e04c448686c50cc503b600b801f019a0fac0248fef009204fc7cc84630562235c74f8a85020d033600f8017019a122400880491e060fbc7f640cd803e005c0248f0300d72ccc7f7401f802e007c02884130992499c6e381110912004449b8a970912049c9b6818702ea13bc26f801100d60a1c24480110f621a5c34f80a10b56033203ac46100e9033608f84fd041901ae03588f702763a9a035c10711263a9c7468ea90b4a01aa057c0af111502ee209819a80a3104c9ec401f802e007c244801100a2123c7854051891200441f7805080cb122435686c90141014609385e700b6401200fc0170176049c0328f0d003e016c7848f0d1e161acc32184890dde028420687d30ef21ebca308aa709822a8a00fc01f024e014477a8139006a38ec08386b9081a50ea028c0351c7604dc10c802903ea0144158810311b221d40e282b301720332032c017003e0194093805b21ae086424486ef01da1224802900717a60282076c4890dde33a42b980a1081a2ccc80587790289019600f8035024e38ec083806501da053402d816e829b0534206864080cb007c01a8e3b08aa054c2f3816f08f614e44a5806524060d720b7cb33200d03b65998fa2803f007c0b780ec831f049c02d416f8a4e16942308573091200447338ea9007605bc95888d911ae20fc04e918502f6191c661833d12d625cc6798cef091202642a6840d0fa6258487592c482df122435686c903a104e602d8f0881db049c02d8ea681771194076401f9cce2ccc7554017824e005c00f80bb004601248718e4321ae08bc0c78219216e384c7a886f726cd030637289668177008c05d80491be242dc70980c11d3e38ba060c465091200441b28e42817701240118e451be2438c86b8e43043208bc12c80ba8113101c9b140238092376a00fc017003e005400b801f25b6049c00b801f0a820444853928d0f6224dc16d81750112030401184df0272383472e856f1c3904e6088928d126e05d42a090a7011203043d882db0046137c231813902de090c2098dc70bf2361c48e88f9027637820b7ce5b1c36157470541398a820426088816f068502266f2928d078a04449b48541011217840b981091bc61acc0d78dd90f0204e42aa41af8a823ad472f413991e2167c20841098a821ec416d80230f62104c0918dc7037213cc0ca40898f62104c09c8dc6803f049c00f8089021212240088541034742dc09541099bf6119408481a31d3e38e20d1d0b706ca3872084d0e31cc1022600f80890212049c00f80891bc6068c02d8de08347337c95841098d8a378a02dc1c700b5022624480111bc9007e0848e9f0212438c00f86850251007e85b801f1bde37dc6f58df90f0205343598a3e803f42dc01a845508c6435c10c8089028e068c2d2801f0d662c8c0368e1a8347025c72d8f511c31007e231849711b222040d1801f0b65068e5e080968213049c6e881a31bc61acc0848de10d0a016a0d1c6b9021203d46f0410988c6018695888d7008b20fc12c8a2b228d00f61fd80ae802f011401e801700c20056209801480c3011400b803d024e0184060841324ce137c6e385f902221a142a087b1048605bc08481a30b4a3b6a0d1c93702ea4a3423181a282df1ec4946847f010647ac34d816e8183135485381230395008e23f80570106499c20191eb17861a6c386902f088e03041eb802283473b6c74c8fe11d0d065622992908213361c47d810882df40bc80f40af88a617d4057406594421db4032406180ae1a142a08111214e4a349b587b1078a43bc12184131b8e04e42f081731d6a01841fb809708ba0a9209cc413006e135450783e280c32adc55a833306722aca00bc0171d3e2ccc00b803508aa42dc86b90e321be08640448147091e0184591410991be0ac207cc4130649005e247801680b7104c23d928509d616ec48c83fb001e016c866860907c21c2421a896f0b2e06543e593ed022a263200bc03d024e005a07ac4530826075200bc4130d0a192435c80f508a62ccc673801703ea1034738946114a6270c37290e71cee) (ReplayFast.packedGroup 6 0x5c13b803d0cb6122437780611bc901ee01e80170d9a11947f14075891e00f2035c06b007901be10c819c80c3028423186cd097201ba01ec03d00c2040c0248017007a01840f7848900220534722406180ea265400b8049007a0184244904701ba414c03a86d3081a0254214807a812b121402484891d3e04fc59180031f760874307849480eb0124030803d1d85018600b8049007a1224008807500c209dc01481ed04021b4c9aa807b1d3e35dc09f809520323ddc4a88fbd0956413a04ace9f1aee04fc8d290191eee25440368fbc80eb018400b81f70d82118c13b840d0496269c4b182d080c312240088049007a0374762403d807a51f4066403d80ea04ec01e8df9002e01840848e551cb64ac446f895d03de1522030c0750276018473080cd19b601c4087406180ea04ec72a803d1bf2119400b86c1012a018472d4095807a04ec03a8df9002e11ec04a40cd80ea04ec6f1407580e2033403a8489002200f409d8071002e03d40a28489002204c400b816f1bf607bc2a88e5c82df04c401a8e3b082644ac44585e3002e086c81488f511064ac443b8097039e38220a2c16f1cad0256360846504360e0459888f50bf200e404a924680eb01c409d803d01ea377c03a85a51bc101d624480111bca1224008801702622e0c00b8497067611946fd403d828a00d48a9803d0276044472d8017028a1b4c72a8d77027e382c03a8e1a807b05140388489002200f20b7c2772382053610d8d90828b04ec6f184890022005c13b80508287089c6ec413b802e09dc0df403d806a104c93384e92256114c02b847f010600f41f041318da6005a08ec28104860bd2089c27703ee0c02084c27709121ab436a806881bb2c4400b40ab83ae02aa067c46508c237da036c0390281008e0ba80ce8043054c0da401b80da3aba00bc01b0042008c01a80171c4a01248a98e208047006c6eb80218046037401a89b50036005c010801b002e008c06e840d1d3e04fc49b8107064e104c5848f9c807b00f40cd406b8cb60b32011c01b01ba00d40118049021212240358011009200d41f7824080d7012401a806b0213454c781406b809251f403540238036005c2448f07004600441f78ffe81bb012400d8ea1194e0804089409b82d2450a011c01700363c1c59990008037006c00b809b01ba265400d809b0045040e0248e4281bb012471f409b8036005c04d803522a6037424480111caa365470385ed1d3e38cc10a887d0e31037672b80dd21c637d40178e548137006c00b812701364b6c6e88ddf08fa12240088451082629f48a984cd12ea2d9c2e3914d1ba6003c01284bb01da37846ea8a6707fe376405884ef152a488415c81490206212a04dc127002e006c6ef809b19763744041847f023a04246f1409b824e006c00b8ddf013604c209cc649113904c60668de2816702c40bb812f11fa242a04dc01b1bca00be12c82e88037005c00d802f01361224008848f132a02ca08cc729217e1e8a04dc02f0036049c01a9153091200440d1402f8036005c017809b132a438c86b822f1646411c1e78041216e35dc7e581411f0d026e4ca90d7045e086485b80492092404c7db8c0d289900be0178015003500be00d801701362654074803b0092412401780491d3e435c8098219181a2f0204dc01b002e049c01a9153023224ec01a9153007600be017809a8233104c44585e308aa00d41ef84bd22a629f408c8f391dde42dc74f8efd1e2a02c41e687448233104c44585e3006a454c22a8a7d216e435c02d82190df2051c08c8f891f9a16d48354119a7ce0464486409ba1c641ba017d0d704322cc200dc01b002e00bc04d92db09120044536800f014e114426685c720ea253409884410caa45242b34131a24229942288265090a020c8ee89c70d561b7c1d1409b891200442478ed4805f026c244801101f600bc098838507b6453426680491d823a44601883f11ae04e473f80b10bba052475791e11d8e10344a14139922a10149a54131899a122400880fb08a216bc8a1877302d20f6c23280491d5e191c112840d0d8a4c6c24a409b8912049c23e802f0022454c20989750b8e003c26483fb07fe42fc3018a9522922c3c39281a9022a47fc3d088a90d5a1a540a18e771dc6349c691840d013500be737848900220fbc76a401f8dca1714267401b802e006c00f8127005e04c432d8127027206841e780290dee171c2668303229a3b746668e891d3612ac75c4139809200a40fa85c7099a0c0c8a68ccd1cfe3a4475782b928564ceca2641318736049c0178303229a123c7618e871d324cdc1e780410162335c45e40a39cfe1c64757402f9d7e3b5c134802f1d7e4cdc45e888103ea30fc2f186f71da641dc0518c371db100be99b88c111f6102476a802f0c861a341c9824311aa3b4c2ba80ee81470884a268e95030e028a00fc01b002e007a084d153082625d426684bb0bea466200fc267003d034e209825c803f123c0848ed48037007c0c7801a8097062c513401b8036007e1ed804916663b1200dc017024e007c09380d3009639d420989f11cc625d42f19153001e133422880ed1cd208b49f3891110ee006a025c03b0262012c76e4131a2a6003c4ba841313e21334228914d01da2ccc75c8e89166a3a6a069c41301a639bc76b8ed30076190c35981311db21ebc66741318d66)) (q (ReplayFast.packedGroup 6 0x43a16fc5b10f02177a16dc5ed005207d44e541d981020762066c4710199044e02f811280ef1b1c03b42d9a2560fe2085c2f1021501a613b806882b315cc0ac42d588d20e7a0b6cff102d90ad629a82b4803b0b6416f4013803a004a0f9c1f300210b4e36c801082170e0c08542d186ca024a166c4c10f921da42b342ab88e20aaa164c6bb03de11c411485ed1b26001421642bf9032435440d42bd848e476c0d442bb82d22d3a15bc47700210ac623483048557096485792a0809309444d691550d1900060f786bb045201240008282809307bc12886bb04520122154c221065d0a5e5bf8840823b42bc5e040df852e047203ac0750b31005e00b80de854f005c16a42a5802e29e2151c01708490a8600b8fc2853f005c4db429b802e29d214cc01712f50a4600b8c82851f005c66a4287802e418a049c01701250a1600b8d088503005c6834279802e3b3a138c0171a1509ae00b8ecc84d3005c6ce4267802e36e2132c0171bb9097e00b8e9284bb005c7684257802e34e2129c0170b59093e00b8e4c849b005c81f4247802e417a120c01720c908f600b8f7e8463005c7fb422d802e3fe210ac0171fe5084e00b8d728423005c6b7420d802e3b22105c01720b1082600b8dac8407005c82e41ff802e415a0fcc0171d95079600b8e4a83c3005c7c041db802e3dea0ebc0171c09075600b8e8083a3005c7aa41cf802e41820e5c0171c9d071e00b905a837f005c83341b5802e3fd20d7c0171e9106b600b8efa8353005c7e241a7802e3f1a0d1c0171ab9068600b8fc0833b005c7e4419b802e38520c7c0171f69062600b8f9a8303005c820417b802e3dba0b7c0171c79053600b8ebc828b005c81d413b802e3f9a098c017208504b600b8e48823b005c728410f802e388a084c0171d45040e00b8d0c81f7005c77640f7802e3cc207ac0171e5503a600b8d3681a3005c6f940cf802e39b2051c0171e5d025600b8f328113005c782407b8c8611c412c82250632084c04e404985020124447402d889e00b4843920b05264b9203ac2710b2d01be0f08bc080d716ec8f94065805a0612026c22d0311012643a80f6807b0e845f34031849a159200dc22d240d005e00b8489000e005c18e848900360044018945f01f600f403280170062517c2108c2f03d2048453082e100920174080804d00d6005c018945f084230bc0f4812114c20b848cf8e7e80d71b141e78407153d01368cf8e848093467c7414031802e00c418d801700360194244805d002200c4024806b2302115486b837f222e08640a38421153a30bc080888b14ba00e402681db0e0a24e41c5806f01a2411a037c88b0bc6122400d80110d8a01d421f8ba100dd01d68098f710bda1c64038c87d0e4d01ae032848900360044024805d1d7e3b0c0358eaf0f021b1400b83571cd61194682822d0bda22543338e911222167c43b88df092210140d680a280df0fdc5b18707012d01964d780168037005c4d7801a808740a4750402f80862f0200dc01b06ae005a00dc03d0036106401e801b005e03a2021d0390e3100be01e801b0092005c24480071d7e438c0179046803701bc00d8049007a122400b80070cb6068200dc03d00de122400b8007003601248718e6a8037005c244800700de010c01e80650092005c87184630cb601c42448d0500d6006c9b18e91080a281c080848680cb012400b8489000e438c46c888117823aba021c0170912001c037865b00e2114c021806500ea34ac0224065807a01bc021807b0912005c00380c3012a0efc00b865b00e2114c35c8407011246dc8e280cf00ca1a4c79f406594aa409c3cb8064819f168c00b8155137501963298064812b235c45d803d00de010c03d8017267200e454e407b802e114c03d89f91dd501ee00b8489000e34d432d80710186011611883bf0842287c0d38c2f008a2fe2021c0490085011616982aa80871ae4037803d0912005c003833121c6118c32d807100d6125c46b883f11be23ec46c888108c6192412c804513021a3c04e82170eba00240218255030101d64fc801680d7005c2d2842100d501be01e8017009201d4793905308ca3b144aa90d71d3e01bc7de4075809200f400b846300ea3b0c4aa8e9f025901d6024803d002e01d44aa90d71d3e08646068aa5262e3be418c8f1080eb012401e802f1cd501ae0808ec080c307bc0a6403d863a005a011c7af01b9005e01180750092376c024807500f601d4024803d002e1b3424480611be217b403540618cb63a7c1a9806080f7265471f40619d3e04fc7178b931c25008e03a803d002e1b34011806100f637440678ddf012a25d206ec6ef0141033e0308075004601ec6f08dd1002e321c01e407b806a454c03d40cd907e0c4203dc03d002e1b3403d8413111602562f1806a80f701d40678017007a37dc6fa85a50bda4a8a035c24927124e0a030c0750046018465b805a80c30184209873b111600e42f1807a80c304a403a8cbd197e043a011c07500d6008c6ef803d002e1b342f681ef061e38b2011c11100d6018434280751bc2118465a8cb9007a005c36685a52562236446f88d70ac22574467821f2706008c31784050239008e01e80170d9a4ac446c88810ac2149c2d28461043e191c9c18a1119b20c5414885e50eee0f448b489090486091c4a089fd0e36008a030c0751bc2) (q (ReplayFast.packedGroup 6 0x291c58f873d010e039c10082a304320acc39885f7146e175419a8243016a151c1b681c8816b0a8c10a812d243a45d203bc013006201e400382a300220e0c8e8807701da0dac05a8327004e17b418440b59f2e04ea03bc5bb0902001c0ed8209042a04b4013805b028a102c0de8a59088220d403b88e480f300c40098007050a0424132805b00760bac0a6407785821ef404c4031802600c46bb80070036004405a80b70126188403c82a105221e0403b812b03a2075c192803b11560c02095c781000e0a8c0958325101610142098135045200ec180412b816206d421981f080ef062403b81ae816f001c10082a3016a006c0088165010e086405b80ed025e1ab4039812b03be0dac0a58997026204d419f8228826b052c058908b0bba05ba098c1b524660c4a097c201054602841b38b570ef2052c1b940ed803600440d1818902560bc205bc01b0022082410a812b05e901e603c81a0816b00d400885c7099a059c8a9907513b2021c8d6856b275e02640e0407983b607fc59a812c8063004c003801b002209c4140825f03f204241328c03064a2104423856110c6257405681d502360c0c10681f70062024c0b091f500f100c6237817704560de40f893c7270a46541d383a9016e02d42f285eb0c8a00c2056c109000e0994601884110c605dc59a8a8301260834406879900f3026408940138036004402e8013090201e4040803508aa26540c286f90652024c0ec825b06221a4c4f0809b8636066a03cc05d0026016c00d825f029a0f3c235804700f2083429480ad0036097c009805d00b605340238079041a11ac16883bf0036097c0ea80b10026017402d814d008e01e414c820d0a5211ac1e785bb0c8e20c4435812f02ea27241ba826480f3017402d814d079e114488384cd03aa026c17d401380ba006c008801300f204ac03c80130036083412f81f908de03b416884d5082600dc1f1811b14fa11f40b082e1026a0064955932a81db01e418e826503f2006c12f801303aa0a642da407980f235dc03c81df0026006c106825f029a0a841e78047015b0b441708019015a2a7413280291b1901e6009805d003600440768035030a435c049821900f206640ce878103ea0c7c18d83730bda05dc2138a8280f300d40c2809321ae115400d801108424a0454e88b314ba07ec1498079217e43cc3828887065a0e2c09840ed82fa0832009c01b012211442e384cd01da00dc6a98a7d0236058c9e08c7b071a004c64840ed932a07e400d825f02ee26bc13284cd0b8e114402e801103aa06cc23e84130992454c4ba800f07fe03b40fa8603152a024c87e91490a460ae42b5819f23fe2dba0d9c01b132a097c0fc814d135e0994205802708de476a0ccc20d0342076c0ff812d028a00d40c283cf096a024a0bec1d504be07e4845814c819708340d081db03fe04b401a81850679006e8a68011003612042dd8b7920da47e427380cb000e05f422a8153026e0e044a582a3040208e4269835b0a8e0ce20bec0cb000e006c24085bb0a7241b47d681d5021205341bf82648197006c85b84810a72062c2d085bb03322fe4132914d216e0044135820d09ba09743bc82da8037004406590b70036001c0fc829f0211006e00d90b700ba053420981b30ba20f2c36f8a510ee642dc0be41b3a16e006c0a6825d229a08343bc817d863a0b6c132401b8022006c065d0b704d5006e00d90b7019503ce32391768197011c0fc880f0211019e94089eb1391006e1c290b703f2149c7d681d5050209dc23583cf0022006c132802701961f4c2e883cb0dbe06cc2028cc3008e11ac41b8841117a48bc033918507e215c4079817d0af60be430e8c6083670e1485b81f90196149c36f85d11f5a42dc0ea801100360994013846b079e330c4209185117a20dc235840b218e0fc42b881e90af62b82065cfad216e0754008801b04ca009c85b825d0ef2169c293804708d60f3c3238a6b106210c44749239019620a200dd0b7020601748a68fad024210849408a9d17f229844f581fb121e0c8456b82c30036024c3d5823f03650e168a690b704190e0e209891924f2450444541998a7206621c0c4810a722694894437f804e06f21bcc22b07b10dd60138d8e86e70b6c0eb4371829617721b5c17b1afe07421b3c6c301410d7607e8006851b0a3412941df812211ac0ef435383de329a1a5c5c709a211648d88cb2853f3d7c132419d83ca04b40cd819d049d089687a820c84070a7c3238225122504c61888203260204c2101c3110342080c361831918b90bf638582fc8687113c992434182ca024a0dec40b03790cfe01d81f725fd0cf659a8092820b45cc50e9119020a48ba17ec90d05f90cee3a8852286730bd410a432f889e3da2006d0d71d3e0864006809286534eb45c88446864f35fc0b743258d5a1b2c050431f862a07fa18dc1a1062b1e0416d431399820622188c77b0f02080a156d0b7033600d40c282d0833b11bc1b2413182620ab40ce430f800e043a114c00703c9039611480e4861308a4a16903912690c0636385ed05fe284c9e342fd8ef21b0c32f42fb8282024a0e0c8c50382474a17ac20b1afe0512178cd7f031d0bbe7b882eb8d8e07dc10f851685d317b4111900e819b234406642cba66e411a117d0fd05961ccc938408d82ca08bc04640698d5a256403442e7a1c6) (ReplayFast.packedGroup 6 0x38694a80e11dc502f605e80131bca0034009803b00123b74098880f1d5504c62e78edd083a4b8c94a84731dca3b14070c5a708162c8205ec00d0179036e20e9294817b00246b58471249a036c05e89b11d4102f606d924d017a149c2718841206642cc6eb40db817a190c004841d0892036c6ed929521ea379c474890d25a2196424f40db8a4e002420e9033002600242e792950bda3b1c3bc87af0b4e04c454584c1150d02f66f080bd033e3b0205ecd6b001102de8ac8ada802f004c00b80bd001a0d746f08017017a003475380b715b6210444080e081931ebc0cc40bd817a018405b40bd8012173c00b835d0ae602dc05e80c50f5e169c100835317ba0edc26092f917b22f6c3f68bba817b005c1ae8dd70012173c06480b708e202443e98797017a08041a9826f04b20f3c99b8b97173e192453b88bc8193036c00b8009019202f4293817b016d036e00b835d019202dc00480db07ee379c56d856910823a2c0148875057207b411381c481b7036c05b411f83862b6a06dc01706ba00241a7924d2166210c45f83530d76036c0a1828281b715b499b82271d5d032605b80c90d7e1ebc00b835d01b63764324819881b700242e786bf0b4e1ebc29384710efa1ff44a38945112620fc467855506d2153c56d8583028e374c25e84df023649f428e40c98b4e005c00480fd020e1df42e781070ad239ec15c820106a62ea43968bda817b03141a78ea0816f005c0068eab06ba37940f68edd08de00ec0a88009089a003476e80171d560d746f285691d1211bc01d85cf28263b141e780bc807303f4004401780121b9c09e80088017102c1454009816e036c00681f9002e05dc293800902e20532004c0db016e03241358643001a07e400b817708e2002401c8841108a218c12a88f9001604d40f8825d0126174416c403980720b1a004c0db016e09ac321800d03f2005c0bb812508e215040ea829915062ab443380091615042e0c58108819302dc064912b03a9032606d8259016e00340fc8e37002d030683b814c802f02dc00b825e810f0ae40434017816e00340fc852701b611c4009809104b21924064809302aa042c10c821b0446005c084826b077e047c060825d0f5e1adc09c891b123a220446588f9042e27fc50c8135062e09d40ba932d10dd042e324825908e22ee400481ae802f0acc06d864904b202dc00681f90a4e11c400982190436088c084826b077e0dec08f80170ee61e5c18b825d042e1ebc2d388852176430447c88a30a9e277409a8a430e3e042a01cc03900762a7413241af8c92096423890e48193036c5e090bb108e02dc12c800d03f2149c2388a2b064502de6bb80b721c6032406d823d001a091c74f90b7012650c40d440c981923a7c04940c9a16e032406d800d05420c8a064c0db08e23a7c85b8d7701260a44117800506ca06ba002c0930f0210ac00580050cb6150415c80c9142a12f40e4419da176211c56d418b84a22b6c88680070335060601d82aa816f036c00381810126062c004803b008e05bc05b83228317062c06d90b31082060404988811782036a0c5c1810126036c2388091061e00ec14d811c8303062c0c0800d054206720c5c18b0302001c0d98235026d06ce06d8013049e0034034849c833b036c238819d108242cc0048336833b2dfc06d418b8302000406d4181861e258c118803b0556036e00980db034e42dc13c40db802609e406d800d039e11bc0bb8455291227e420282630395036e00981e10162052c00681cf059e219c422817708de09e406d8287030248241ae4181802629a40e540db80260784058814b001a073c167908d11d2219451e827901b617740e540dba47206fc0158999097a036c15c83e901250466009827902122b6c4d6805b84ca459c0a640218316054c010894b03020e745f3400da5c2067408c800d050a016c0a6801304f2067e20590f08233003474f831501250416093805b288e04ea006c0130ae6003413c82870232438c1168f0f04f1021e048810904a207b4560827315d50036006828500b60ddc0a6400d806215cc01a8087024e016c00690e31c7625f409d81d10422084c04993370816009c45e88c310c62014424819f024a04120cfc189054a0d8a006cd77216e0032043c56d0432021c0b2821d01250676018801304ca072c147847100b605bc0ce824f060a0b9a0cec031051e016c0b78013039611c413282ad0092043a0ccc03b04a21c52010c3cb004106060a9920118e905f614b8ada82f740748d9417184b205c40e94161935a211c47d82d4826b149c81b41318c860bf2097c41d08e904ae1b79102823306040e7826700b503b632186af0f05039e373813c8167169c05940d78b92229c94a844b099a2794388856702d2046205bc5290a4e066c83681e4816b001c0e5400d849e06a411e824d0082003203cc1e1056205ea03bce9f04d5017604180d6802741ec009401b9da63d7c75240138022004c00d823d1aee09aa00dc011002609ac008801300ba00c4127803b003606a48e8800d0415017600d801100260174135824708de52248c08405049e00a415e405d8022004c11e826b0036004400981a90162091c03b824f132a017203bc83d153a082c01c800c80bb0dc41054031800e017434940138022004c00380310b7601e422a91d100ee1354263811b02be)))) (q (q (ReplayFast.packedGroup 6 0x3f419781ef1cae0804824840b0cd500fe01180db005a00fc0008023003e004c00481f50bda012c838808d0d86010c815404b803e17b40fa94470d5e0cbc00f80092096023480980438ef6013201fc02301fa008c00080db003e004c0048e571cb2023435884a31c65008e0008995004600fc000802d08de007c0098009042a071c0d0864302ee010c096806524de024c0a28149079e2ab2021c0090046085401f857300be032a011c573003e004c32d827706ba008c02180dc804709dc00f865b0ae6004c01f804b0046007c13b893f124621240c5404b802609dc01f8001016a069c01d8c031086201c04782fe8087007c32d8573002601a400481c7025a190c064403fa16e000201cc0130cb6037200dc01f08de004c115801b016a28442ca892a8037007c9cd80cd121900060008009041a00b48a68009041a171c00f801304f215cc32d809104be05dc26684510036024c0b4838d101a0974166879d0d621ebc37580ad16ea0efc42b82f3007d006e12f801b166a099200dc009135e0832000c00100720d74025801f00360964237835d249a0274420888102c2010a025c01f002611bc75583d31bc9006e3398ea0800300e41ae801b210200b42b9801f0026196c3768001099a45348f0804a8003007c009865b00364204376835d0002375c266914d23c23a3459a81068003000400f401b8ae6007c004835d0036377a01cc01f0026002401c8ed701fa377c6b58ebf01da036c76c4039803e196c01c402d810e01640164087932a00b600f801300123a0c7c481db005a3d5c0438e0709fe01247b840878012007c0168f5703b63a0c01d832f05dd00b6004801f00263e2401681811c0d00b60048e8303b6007c009802d1f11016600f80131d1226bc02c406f88462ef202dc5c3099a10740868b610a460c1c88d40598302374a016c02d0ce63dc2017c4410ca2194c3348736803f016401780e1003d0166004805b002601647ff906f00de05f472a406f81fa007a02dc013003e00bc00480fd065e0234591805920de395403782ca80b3007c506802f805e007c0048ed50b86112c02c884d1d85016601780131dc2007c07e944b1bc500e620e80d6805f00bc073801e805f00bc4198039003e03f400980091dae05f46ef404b9d7237947448e9b166a3b72017c0910072007c07e801306a608040258eb9044e0924017404b807209440be801f01fa08041a980910072004c6ec8227005d00e60048ea51066007c07e820106a600e47538dd700123a940098eab0b9e1134048815b020e39ec15c8b351d1a47643ca84c10e5a03143d78bb0805f09bc017403980123a940098eab003e03f4048883906a60804083825904de0884017c23716ed007e009803904f209ac00f8109005e0a5c08c402f802609e400f810903f200bc14b810a805f00241068533003e004c13c85c706ba0c0c0ab815d04ca075406380870125007e004820d00b2007c0fc8177229a097a00fc05902ea007c004820d0b8e115c009802f02ae47648d8804b073a0c342cd84f9264500be02c8175001208344ef814d079e42ac0ea8839012600bc0a0825e80b3007c004820d002609e402c883901260aa4017c03b008e016a00fc103002609e41428009041a1e54a2c801f06b2178c049802f03a901660fc825d001208342e381590d5a004c13c8471094604e40498923133e21245348264807300e4009800900b2071c871821506ba40a40ce812c80b301644b1809280b3469c009809100b208b405a8017044e00ec01481ed03c20ae40e28873107e43147584059a34e0244238829b00b20c3c01d811c80b320f40b391a708b601640be80de80b3171c3ca919123b22dfc4208adb0316079201cc0130012082c1438039108222048148bc1039a08c201cc039049e004c52f82868073002441e820a802f05b4659400d84362d6a004c03900b203fc04b80b7002e0024197800d006a107409e90d70df240c43568219028e15b4059840b01b102ce00b800925e641347ba8fbb087e02cc7f6929520a902de04b8059002e0024197800d089e190c35780351d3e10741f0813d21ae1be481885e30432051c05b8661121a22ec99b843f10161de43c083f70dd2041a04bc0171d3e016407f8097001a004c079831520e503ce00b8009065e4bcc00983151f26414c1e784b5216e3f5204bc01700120cbc0068013012e481459190190a4e17b409e90d7079e1ab410c80f281ff005c00480e18b9e038202cc0170012173c02c80e1883a215202cc0e10a4e005c00492f3002603fc7068e611d3e38e40a78781083a04f486b86ad00b103fe0708527002e002419780ff026204d474f8b22826b17f402383cf0a4e11bc00b80090c861abc80a84e3151e101448d82510d161ebc09a808d252a0fda09ace9f020d04c600b80091c8638bc04682c91c4103fe0708527002e002419792f30262390c70186af0f02053c20e80fe826311bc00b800925e6011c09a8e0b17ee04c209ac04708de005c004814f026200d481886a91c3504c62fe85270c861abc3c0897109c623a445e891b0aaa15e41f940e1802e00242e7800d006a3a7c20e813d21ae1be4818809710aa1ab410c814726d22e8472d40bd8d7e127200bc00901fa003400b80bd1bc63b6c00485cf002e15a4743802700263b8420e8449109a3b0c07093e11d51) (ReplayFast.packedGroup 6 0x1b402d831703de07144398879218a27b4107835106aa09ec1d5877306921b8c034406d802e00cc93f841f03562152031c0c300dd016e0198fb30cee01fa026c01712f200ca021c017006600fc9798084807f005c01982b705a60d0a019c01100c9005e070800d808600fc00b80050092011c022802903da003410c823501260a6c8148883110a431443b8867111a129415982b900f600cc08d815f04fa02e407183470666423c05b400d801a04dc05b400d808e0114021922d00f600fc00b8685029601340498165053609bc006404d808e0114021922d00f602c401f8133002d010e02390e30089005e02380450096469c0258047008a0014024803f02ce005c2998a3b017a010a00bc047008a059c00b829b0d0a02dc4b1807b007e001402481ed01260ae40a4826f169a4adc5b240478d5e17b4038800b008e0ba4024400b813e011c005804d00b6018c74f8107012e0b6c3bc80db07ed018e00587810c86435c10c80630e02198a031c00b1412243202dc0c70192023418a80ca809b002c023804d018e3a7c06585b1121a22ec99b832f0175013602680b10016011c02d8e9f0266025a02dc00b029614a48198e9f00b6494c16f405b865e018a026d2f3001614a4023804d20660cbc056400b941a002ca23832f0139011e07e80048003023c06884cd008e15a402d80fb012201b404481ed0002107407f80b30402102c5d38bc50572035415d80b4811f011c2e780fb012201b404481ed0ad20004015841d01fe02cca2590c7012a20dc0f9808f0ac20392036c047083a1124073806d0202452c04a40e781ce011a080c0ff0166011c07e944701210396072806c81ff35ac02340fb81fa011a047c08f008e1b742534007800e09aa075c08301d503de3238ead082103d6014800681e711fc02b891e8003000473140ed800237e2074c0011bf5037e000817e81b300040c140d7800237b2068c0011cdd033e0008ef0819b000478d40cb80023bda064c0011de9031e0008dea8177000477c40b7800206b205ac0011cd102ce0008e6a815b000477540a3800237c204ec0011e41025e0008dee812b000473a409180023742047c0011ced02260008e66810f000477f408580023bca03dc00101f501b60008e7280d70004786406980023d12033c0011e71019600080f680c70004788405980023cea028c0011e8101360008de88097000407a404980020342023c001019d011600080a28087000404a403f8002022201dc357000900e6084821f04d500c62fe8c68805b021400880218da21b0c11840078d8e018a002c007000a000401080a3000248240674021800202544d780310126000407a80010ef217b4067918116b203ea002c9af000200b407d80f50042028c01c8093029e033c11790b7000a06b4090806d1b0900e6000803180ca033a016c5d10002045c1e581b902be033a010c00101860f2c904825701d2174466e804500ce05ca00fc0290037456c13c4015803e043c00a824f0022072c00d8001003e0054127801100a2034200fc015049e438c132401b856205ba00ac12d0036099437c834100021be40a381e50a4e03443c080150aae12f409f92710bc6080a00ac1e511d2191c87a816f00020054068401b80020a3c06886f70002034400d811102de072c158810e8037099400080d1003633ec087401b800203440888011049e04b474f813f0126000c1b2819a8027015c23f80ba80170004005835701fa03d2005c001025a37d417285cf0259002623c8193034a16fc2db88d500aa0ecc13693b30a0601aa000c039003600c40058001003e004c00480211cae394c09480491c7d008601d80310002004c004802d004100ee01c80310016007c0098009038e105c09640398062002c000801f0026002401c81ff038e459c02481448073002c00d80310002007c00980091afa13fc83580492089006e00d80318062002c000801f002626bc01c8edd082e378201cc9af0062002c009812f16ce09e4132811f029900c68e88a0d001600c413b8001045100c60008013007200b60be800b805a2654005402d807600fc0a6800103f200b400f8031033e099201fc03b001600045b381f88077002c000803b007e2bb4760403f808e00b4155801e807704bc005402d801600b400980011dba04bc13c402d80160004009802d007328340e7402da3a2002e00080130012002c0e38021a5c241aa005c00b00370024106800125c23b4a005ce9f0002004c004800b042a07fc2dd8021003604b401d80090342024c03d801e803700240058215000207fc093801f0202459c20290f10289002e07e8001003e00249708e53065e511c8224001800200fc979803f001609dc0008573003e004c32d800900d200b40e3836119620d640498773003500b6016800b003e190c35a81990f5e09dc2b98038801700b4000801f0012002c021804b041a27c4a23814c809715a40004043802615a413c400b80024bcc00080090086085400581a109aa05ac514400b802600240e3802d000205dc22a8a7d028a17f4005404394020002016c001005a00fe000856900020024181820c805b13542b48009012226641a5812c8047191c5564001804626540004023807e008c000802d0086012c00f85ed0056002407e8e2523820c22025c01f0012105ca23832f1fd1010e00980092002)) (q (ReplayFast.packedGroup 6 0x256c25a40198002000c00b8357001606a4123820b04424af425a8d770479003e000801704be003c00181f90032075405883570016009c0a684670a5601041e7800d1b1a09aa00cc14d001a09ac3238303044a0004006826b06ae002c43982e8801f000400b825f001a4b6c00181f90a5609ac13c864308fe015c927801d126e003c2d185d104ba1ebc358891e801f0004006810304ee049c00181f9031a09e4135800f04ba0d34a04400d800209dc09380110026000c006801904ba0f2c2e8801b029a429c3d88751057d006e0008011002609e400b825f000607e4295835701de002a00cc00100260034008800303f209e41ab800b02b2030400087b1082605e400c8194801b0004009800d041a005c12f800303f214ac00882790d5a1b9412e87af0b4e192401280f302990036009800d029a0094000801f087a10ec1ab800b002600340a68041079e005c12f8003257e024c00d825d1476058c0a081d4803f0004009800d029a115c001801106ae002c00d825d0796506c01587bb003d006e0fc8011003500960008013000607e4008827906ae002c372907704b90036006800108ae005c13b801304be000c0fc852b002209e42368103024e11fc02b90a7126e1ec400e936b078a05d41218649003e506c12e87af004a1a3c48f891d0b4623e40ac858b051200bc09184df088e06e4201855f219a1a02012c00104ee004c09390a7078a0044001845708fe015c9b5801f2836097435b8278803f00343e887671869005e00b8000800b00141354017802e00541ab800b000604fc0c3928d03f209740a68a65003741dc13c40198002141c90f40178002005c2e2818702ae298a00bc019000209dc09381870796174447693ef036e005c08a4019800642dc00a86df041a005400c852703f10066000928d002a0d5c021800a802f00041ab82610772402200ac5cf05ca0002007c2ed078e1d4486c400d81060006007800120f60004006805f03ba0132007c015000203f4005944b001d005683d8000800b17b403882e8800300040028995009500160008e9f000a024a004c4130c0a079c08a833a800b00140068011008a0c54004400d80021be400b800f008e054c043800d25e6033c001803f02ca50c4591400f801e0004005801500ce00640b280cc8033005c18a8050802b1be4000400f80022834032400b80160054224800e8017002c225800f80b6003a005c00b04c9003e000800b932a002c98280148017003c00480d70016113c5af400f80260912004c0050091000e97080030002000c00680650902020422a90b71d3e35dc05b8329012601ec1179476800730cc00c88d50b7e003c0018193003600f400440198006064c2418019186601544df88d48033003c619809900060814619910b002a0064116801f020a08c200fc0191866004c0844019800608142dd81970032069c0c981c7001e06fc2bf853717ce30cc88580150ae607b413c801321be25640f0814b0402009200ccc3322160a8c0c985bb0b3613b42758039028e006400f82e300a6140c2828ae280a7051c0c985bb0361007e619801a8033064c2dd93c91866007c88584830ea60064091830b10e100e610281930b76166c276857f0a6e065c9e48c332216007c00784830ae600e4012875321a6006201cc6bf0d6a0904009825c804b2dc45eb8b5717e600945f88345175a00e4129828d12022edc496832b05ee0b5c1628bee80731f7c3f38bef177e1c840fe40258fb20e3c9228252801f003c00fc12704ee0b7400dc0030326120c02c401981560bb2007c00f186600e427580190006442c151801b08a2115400a801f0299006e00c8c3322160a8c029803909d60ad40c985c12792000c241808300ba004c67e89a3014a0054012801b0299017602e8503252d0176377820107ba4a7c31b40538072064c2e093c90906141494b4039832617049e48483252e064c2e0859b0f82120c9e48055022900660c985c12792120c46a9297007248941d080190b3500e62e0819327922ae424181ea8033140c453400f801e13e40c985c12792120c94b400f986646942e081930b361f0400192f111a9000e0018013001d000e3ad800319f6442c008803904760264151820100c62e1448380c48007469467d8685032615cc2de85c10022000c11d890300d1003e67d8a968007014c0078019002204440c985bb2792120c091806b00ba049c1348db516f2068c14283cf13ae3a7c104809300064e2a035c5bb0f8e06ec5f388b680d300ec151820116da2e045a180f100c6094c47f844310da1ed406c80df17160e240928b7b06fa0d7a031c7d3005a02645c2405b883a472a005c05b001603a202dc01701d901660548b5104d9013607e80a2808705340778278807f005c023805880670c6407b4013802e116c00984790ab610745b490d6802700d400b845b0102004401980f908fe4db42098a7d055e02bc009403392fa004400b835721c600cc198822f04020a8c560803f0572074201fc2b900f100ce4b1809321ae00cc00b809308f2116c99240338ce2156a015d1b90fa20e840544017807e005c02180c312c608ba00bc0170056258c066402b802e010c15c802b00d608cca2e402b802e00ac07481ed04ee010c15c8201158100ae02180170066421c93f9209043208d40a3804d00d6033401582b900c6) (q (ReplayFast.packedGroup 5 0x600c8015001e000401f8009001607dc01c800d0009002600080150012000c00b4009802a0004001808100020054001807700e6171c266801b00ba104c0338009005601c200dc015099a4784049914d0006003c005814d006a07e412f802700810006009800b003e0004169801d003601e4029401f803e009c00a8034803f0004169801504f24ff40a64001906601ac0008013000607e2000c5c700d6000422b80190022004c0498279006a4764027825e800301ac3ca801304ba171c0ac801300221e5422b8285020607e4000852d003e139c095404380da0f2402d404180fa14ac18c883710c64e9a01fcb2d00dd00f612581ed04fd00e602f8038801701fc005400980a2002200fc01f00e900ee0898018806f086c00c4007800e0a62016c7d3005900d600381d4804b07dc00cc015003200dc01f4019802a00640248003008201ec00380450a5600d4023814b004a01340218021010240cc2d387af247200f425b88e900ae268499e4025802a004c0124035802a00d200cc0150032011c01ac9950049006600a8025002a001c022803b007e052c008804d006a115474f808b0126086400c403b802a00de85b80248053104c03340218d5a008403b4007800e00a4135803b001603d401240078052001c895814c8053004c0038455005229f401e402988aa001c0148a7d049900a601d80f50015005e0258076800f00ec0058d770052009401b84d5002e09e40088006802f102c01294470d7609ac67c8016800303ac0004005800a018a010c0050041020600280dc80ff00141ae407b800a0c3a03cc0d3000101de00280a0805b00140164071a70e0002037c005120501b61ca800080d742e400040699e2e0002033cdc70001019600293d9000101769b6800080b70a7400040598f62000202bd2b300010156053800080a743440004051890a0002026c0050461012e0028098809300141164047800a0852022c00503a1010e00286ee808300140da403f800a062201ec005027500e60028200806702a4000402f830e0002015c191000100960028108803f120c000401d88fe000200dc05700010066294801c802f07dc8e19336801f00140098a96801b08ec002c0010eb600140068995001e006403b8092801f0014007801b132a0004356801721ae3a7c10c828901261ec40a28033031d006e000822306ae4624005400580020d5c005800f001a1ab4002400f80020034007801706ae00d44da81850126006404d8001001a003c01a89b5030a024c00c8003002e0d5c00586f921ae35dc0a38219045e006c150801d8f02191c18c9085122e23cc33282950aad006e0ff82a703b6) (ReplayFast.packedGroup 3 0xa80030016001c00680010022004c00c8279004a1aec0028bbf0012081c018814c800b0014009801104f209740818285001e512c0a6400f803a104c02c804303c6019a006c0070d5a00040088013003209e401b803c80030014040805500ee01440258073001e040c0218000800f0054003400988260192003c3a50002004c008827900c20062000c005000601dc04080210096003c002826b0206000c03b807300d2001c34b80290002000c0fc820d0a4e00640a683cf08ce263c2e88751017d001e000800304d607e401a805100b200cc0a68175005e0f3c23380070046097a002c01500161f4c016804b0075)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35553 : (runProg 6 (evenMask 217) (s35553,get4 s35553 0) p35553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h21 h34 h38 h52 h72 h80 h82 h85 h98 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3292,Z7676,(R u1 Z3 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4422,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1815 u97 97),Z5431,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u52 Z2604 52),Z6753,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3519,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1224 u8 8),Z4659,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1998 101),Z5779,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2804,(R Z6909 u6 6),Z2804,Z2804⟩⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,⟨(R u27 Z1404 27),(R (R Z4832 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2257 108),(R Z6066 u6 6),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2934 121),Z7107,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4078,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1558 27),Z5320,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2398,Z6498,Z2398,Z2398⟩,⟨Z3178,Z7270,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z7709,(R u65 Z31 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4486,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u108 (R u98 Z1859 98) 108),Z5500,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨(R u52 Z2656 52),Z6820,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3574,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1252 u72 72),Z4714,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2059 u72 72),Z5853,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2853,(R Z6973 u6 6),Z2853,Z2853⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3824,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1476,(R (R Z4861 u8 8) u72 72),Z1476,Z1476⟩,⟨(R u108 Z2274 108),(R Z6096 u6 6),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2973 121),Z7139,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4175,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1597 91),Z5339,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2434,Z6580,Z2434,Z2434⟩,⟨Z3205,Z7340,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,Z7774,(R u1 Z92 1)⟩,⟨(R Z1147 u82 82),Z4550,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1901 101),Z5587,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2700,Z6851,Z2700,Z2700⟩⟩,⟨⟨Z455,Z3649,Z455,Z455⟩,⟨Z1352,(R (R Z4786 u8 8) u72 72),Z1352,Z1352⟩,⟨(R Z2140 u44 44),Z5962,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2869,(R Z7004 u6 6),Z2869,Z2869⟩⟩,⟨⟨Z668,Z3882,Z668,Z668⟩,⟨Z1508,(R (R Z4903 u8 8) u72 72),Z1508,Z1508⟩,⟨Z2329,Z6166,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7170,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u18 Z898 18),Z4270,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1647,Z5370,Z1647,Z1647⟩,⟨(R u80 Z2471 80),Z6662,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3247,Z7371,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z149,Z3441,Z7810,Z149⟩,⟨Z1182,Z4598,Z1182,Z1182⟩,⟨(R u37 Z1960 37),Z5734,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2776 u38 38),Z6881,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z504,Z3696,Z504,Z504⟩,⟨(R u91 Z1385 91),(R (R Z4806 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2181,(R Z6029 u6 6),Z2181,Z2181⟩,⟨Z2895,(R Z7034 u6 6),Z2895,Z2895⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4007 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1538,Z5091,Z1538,Z1538⟩,⟨Z2367,Z6274,Z2367,Z2367⟩,⟨(R u121 Z3136 121),Z7239,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4350,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5404,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2537 u97 97),(R Z6726 u6 6),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3271,Z7640,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3301,Z7681,(R u1 Z11 1)⟩,⟨(R u21 Z1044 21),Z4442,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1825,Z5441,Z1825,Z1825⟩,⟨(R Z2642 u116 116),Z6759,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z295 u72 72),Z3525,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1231,Z4670,Z1231,Z1231⟩,⟨Z2011,Z5785,Z2011,Z2011⟩,⟨Z2824,(R Z6915 u6 6),Z2824,Z2824⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3795,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),(R (R Z4839 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2261 108),(R Z6070 u6 6),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2939 121),Z7113,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4094,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1565 27),Z5325,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2407,Z6503,Z2407,Z2407⟩,⟨Z3192,Z7281,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3327,Z7720,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1108 18),Z4506,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1880 37),Z5505,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2660 52),Z6826,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R Z350 u72 72),Z3598,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4722,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2063 u72 72),Z5865,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2857,(R Z6979 u6 6),Z2857,Z2857⟩⟩,⟨⟨Z624,Z3837,Z624,Z624⟩,⟨(R Z1495 u85 85),(R (R Z4884 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2285 37),Z6102,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),Z7144,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4194,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1617,Z5345,Z1617,Z1617⟩,⟨Z2443,Z6596,Z2443,Z2443⟩,⟨Z3209,Z7345,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3390,Z7785,(R u1 Z103 1)⟩,⟨(R u21 Z1151 21),Z4562,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z5601,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6857,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z465,Z3660,Z465,Z465⟩,⟨(R Z1357 u82 82),(R (R Z4790 u8 8) u72 72),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u98 Z2148 98),Z5984,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2873,(R Z7010 u6 6),Z2873,Z2873⟩⟩,⟨⟨Z677,(R (R Z3974 u8 8) u72 72),Z677,Z677⟩,⟨Z1513,Z4975,Z1513,Z1513⟩,⟨Z2342,Z6198,Z2342,Z2342⟩,⟨(R u52 Z3070 52),Z7180,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z4290,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u80 Z1651 80),Z5376,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2476 80),Z6702,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3258,Z7376,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3447,Z7834,(R Z164 u8 8)⟩,⟨Z1194,Z4614,Z1194,Z1194⟩,⟨(R u37 Z1970 37),Z5743,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2781,(R Z6890 u6 6),Z2781,Z2781⟩⟩,⟨⟨Z509,Z3742,Z509,Z509⟩,⟨(R u91 Z1390 91),(R (R Z4812 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2198 108),(R Z6034 u6 6),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2905,Z7041,Z2905,Z2905⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4022 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1542,Z5116,Z1542,Z1542⟩,⟨Z2377,Z6450,Z2377,Z2377⟩,⟨(R u121 Z3143 121),Z7245,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z989,Z4370,Z989,Z989⟩,⟨Z1773,Z5409,Z1773,Z1773⟩,⟨(R u18 Z2548 18),Z6731,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3275,Z7654,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3310,Z7697,(R u65 Z20 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4458,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u98 Z1845 98),Z5468,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u52 Z2648 52),Z6768,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z300,Z3547,Z300,Z300⟩,⟨Z1238,Z4682,Z1238,Z1238⟩,⟨(R Z2032 u38 38),Z5839,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2831,(R Z6923 u6 6),Z2831,Z2831⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3813,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2266 108),(R Z6078 u6 6),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2944 121),Z7119,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4110,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1580 91),Z5329,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2424,Z6514,Z2424,Z2424⟩,⟨Z3196,Z7286,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3339,Z7725,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1136,Z4518,Z1136,Z1136⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5538,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u52 Z2664 52),Z6831,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3614,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4741 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),Z5872,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2861,(R Z6984 u6 6),Z2861,Z2861⟩⟩,⟨⟨(R Z642 u5 5),Z3863,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,(R (R Z4889 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u101 Z2310 101),Z6126,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),Z7150,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4227,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R Z1629 u16 16),Z5351,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2463,Z6610,Z2463,Z2463⟩,⟨Z3233,Z7351,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,Z7790,(R u65 Z118 65)⟩,⟨Z1158,Z4574,Z1158,Z1158⟩,⟨(R u101 (R u98 Z1936 98) 101),Z5643,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u101 Z2732 101),Z6862,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z472,Z3666,Z472,Z472⟩,⟨(R u27 Z1372 27),(R (R Z4795 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2156 108),Z5994,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u52 Z2877 52),(R Z7015 u6 6),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u80 Z698 80),(R (R Z3987 u8 8) u72 72),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1521,Z5079,Z1521,Z1521⟩,⟨(R Z2351 u38 38),Z6211,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u108 Z3097 108),Z7227,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u27 Z941 27),Z4306,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5383,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6713 u6 6),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3263,Z7390,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z175,Z3465,Z7842,Z175⟩,⟨(R Z1198 u85 85),Z4630,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),Z5750,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2792,(R Z6896 u6 6),Z2792,Z2792⟩⟩,⟨⟨(R u27 Z518 27),Z3747,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),(R (R Z4821 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2222,(R Z6054 u6 6),Z2222,Z2222⟩,⟨Z2909,Z7050,Z2909,Z2909⟩⟩,⟨⟨Z717,(R (R Z4034 u8 8) u72 72),Z717,Z717⟩,⟨Z1546,Z5204,Z1546,Z1546⟩,⟨Z2381,Z6462,Z2381,Z2381⟩,⟨Z3155,Z7259,Z3155,Z3155⟩⟩,⟨⟨(R u18 Z1003 18),Z4394,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1788,Z5413,Z1788,Z1788⟩,⟨(R u18 Z2559 18),Z6739,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3279,Z7659,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3315,Z7703,(R u65 Z25 65)⟩,⟨Z1095,Z4467,Z1095,Z1095⟩,⟨Z1851,Z5490,Z1851,Z1851⟩,⟨(R u52 Z2652 52),Z6774,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3564,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1248 u72 72),Z4698,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2036 u8 8),Z5849,(R Z2036 u8 8),(R Z2036 u8 8)⟩,⟨Z2841,(R Z6929 u6 6),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z603 80),Z3818,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u21 Z1455 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2270 108),(R Z6084 u6 6),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2951 57),Z7125,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z766,Z4130,Z766,Z766⟩,⟨(R u91 Z1590 91),Z5334,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2430,Z6530,Z2430,Z2430⟩,⟨Z3200,Z7334,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3353,Z7732,Z88⟩,⟨(R (R Z1143 u82 82) u85 85),Z4534,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1893 101),Z5568,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u52 Z2668 52),Z6837,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3620,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1324 18),(R (R Z4758 u8 8) u72 72),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u121 Z2109 121),(R Z5955 u6 6),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u52 Z2865 52),(R Z6990 u6 6),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z647,Z3875,Z647,Z647⟩,⟨Z1504,(R (R Z4899 u8 8) u72 72),Z1504,Z1504⟩,⟨(R u101 Z2317 101),Z6140,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7161,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4254,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1641,Z5361,Z1641,Z1641⟩,⟨(R u108 Z2467 108),Z6622,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3240,Z7365,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,Z7805,(R u65 Z129 65)⟩,⟨(R u21 Z1164 21),Z4586,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1940 101),Z5659,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2748 u85 85),Z6873,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,⟨(R u91 Z1380 91),(R (R Z4800 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u98 Z2160 98),Z6018,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2888,(R Z7026 u6 6),Z2888,Z2888⟩⟩,⟨⟨Z702,(R (R Z3998 u8 8) u72 72),Z702,Z702⟩,⟨Z1530,Z5086,Z1530,Z1530⟩,⟨(R Z2355 u38 38),Z6250,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3112 57),Z7233,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z970 91),Z4326,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1752 98),Z5400,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u121 Z2523 121),(R Z6720 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3267,Z7634,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3493,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1206,Z4646,Z1206,Z1206⟩,⟨(R u101 Z1988 101),Z5770,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2800,(R Z6901 u6 6),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z554 91),Z3754,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R (R Z4826 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2253 108),(R Z6058 u6 6),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2929 57),Z7059,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z740,(R (R Z4043 u8 8) u72 72),Z740,Z740⟩,⟨Z1550,Z5314,Z1550,Z1550⟩,⟨Z2388,Z6482,Z2388,Z2388⟩,⟨Z3172,Z7264,Z3172,Z3172⟩⟩,⟨⟨Z1021,Z4410,Z1021,Z1021⟩,⟨Z1801,Z5421,Z1801,Z1801⟩,⟨Z2594,Z6745,Z2594,Z2594⟩,⟨Z3283,Z7665,Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3293,Z7677,(R u1 Z5 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4426,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1817 u97 97),Z5432,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2632,Z6755,Z2632,Z2632⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3521,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1225 u8 8),Z4662,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1999 101),Z5780,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2805,(R Z6911 u6 6),Z2805,Z2805⟩⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,⟨(R u91 Z1421 91),(R (R Z4834 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),(R Z6067 u6 6),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2935 121),Z7109,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4082,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1559 27),Z5322,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2403,Z6500,Z2403,Z2403⟩,⟨Z3180,Z7271,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3323,Z7710,(R (R u65 Z34 65) u97 97)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4494,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u108 Z1862 108),Z5502,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2657 52),Z6821,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z347 u72 72),Z3575,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1253 u72 72),Z4715,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2060 u72 72),Z5854,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2854,(R Z6974 u6 6),Z2854,Z2854⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3825,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1477,(R (R Z4863 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u108 Z2275 108),(R Z6097 u6 6),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2974 121),Z7140,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4178,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1598 91),Z5340,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,Z6590,Z2435,Z2435⟩,⟨Z3206,Z7341,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,Z7775,(R u1 Z99 1)⟩,⟨Z1148,Z4551,Z1148,Z1148⟩,⟨(R u101 Z1902 101),Z5591,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2703 37),Z6853,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z459,Z3651,Z459,Z459⟩,⟨(R Z1354 u82 82),(R (R Z4787 u8 8) u72 72),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2144 108),Z5963,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u52 Z2870 52),(R Z7006 u6 6),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z669,Z3883,Z669,Z669⟩,⟨Z1510,Z4937,Z1510,Z1510⟩,⟨Z2332,Z6170,Z2332,Z2332⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7171,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u18 Z901 18),Z4275,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u80 Z1648 80),Z5372,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u108 Z2472 108),Z6666,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3251,Z7372,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z161,Z3443,Z7815,Z161⟩,⟨Z1183,Z4602,Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z5735,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2777 u38 38),(R Z6884 u6 6),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z506,Z3708,Z506,Z506⟩,⟨(R u91 Z1387 91),(R (R Z4807 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2193 u44 44),(R Z6030 u6 6),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2899,(R Z7035 u6 6),Z2899,Z2899⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4010 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1539,Z5100,Z1539,Z1539⟩,⟨Z2374,Z6282,Z2374,Z2374⟩,⟨(R u121 Z3137 121),Z7240,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4354,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5405,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2541,(R Z6728 u6 6),Z2541,Z2541⟩,⟨Z3272,Z7641,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3303,Z7685,(R u1 Z16 1)⟩,⟨(R u21 Z1046 21),Z4446,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u52 Z1828 52),Z5443,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2644 u116 116),Z6761,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z296 u72 72),Z3539,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1232,Z4671,Z1232,Z1232⟩,⟨Z2016,Z5813,Z2016,Z2016⟩,⟨Z2827,(R Z6916 u6 6),Z2827,Z2827⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3799,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z4842 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2262 108),(R Z6071 u6 6),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2941 121),Z7115,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4098,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1566 27),Z5326,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2408,Z6504,Z2408,Z2408⟩,⟨Z3193,Z7282,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3331,Z7721,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1110,Z4510,Z1110,Z1110⟩,⟨(R u37 Z1882 37),Z5506,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u52 Z2661 52),Z6827,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z352,Z3599,Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4726,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2067 57),Z5869,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,(R Z6980 u6 6),Z2858,Z2858⟩⟩,⟨⟨Z634,Z3854,Z634,Z634⟩,⟨Z1496,(R (R Z4885 u8 8) u72 72),Z1496,Z1496⟩,⟨(R u37 Z2291 37),Z6104,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2978 121),Z7146,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4214,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1621,Z5346,Z1621,Z1621⟩,⟨Z2449,Z6598,Z2449,Z2449⟩,⟨Z3210,Z7347,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3412,Z7786,(R u65 Z115 65)⟩,⟨(R u21 Z1152 21),Z4563,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1933 101),Z5604,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6858,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z466,Z3661,Z466,Z466⟩,⟨(R Z1358 u82 82),(R (R Z4792 u8 8) u72 72),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u98 Z2152 98),Z5985,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2874,(R Z7011 u6 6),Z2874,Z2874⟩⟩,⟨⟨Z678,(R (R Z3978 u8 8) u72 72),Z678,Z678⟩,⟨Z1514,Z5053,Z1514,Z1514⟩,⟨Z2345,Z6202,Z2345,Z2345⟩,⟨(R Z3075 u44 44),Z7182,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u18 (R Z907 u17 17) 18),Z4294,(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨(R u80 Z1652 80),Z5377,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2477 80),Z6704,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3259,Z7385,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z165,Z3449,Z7835,Z165⟩,⟨(R Z1195 u85 85),Z4618,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1971 37),Z5747,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2784,(R Z6892 u6 6),Z2784,Z2784⟩⟩,⟨⟨Z510,Z3743,Z510,Z510⟩,⟨(R u91 Z1391 91),(R (R Z4813 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2201 108),(R Z6038 u6 6),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z2906 u116 116),Z7044,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z714,(R (R Z4023 u8 8) u72 72),Z714,Z714⟩,⟨Z1543,Z5127,Z1543,Z1543⟩,⟨Z2378,Z6452,Z2378,Z2378⟩,⟨(R u121 Z3144 121),Z7246,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u18 Z992 18),Z4382,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1785,Z5410,Z1785,Z1785⟩,⟨(R u52 Z2552 52),Z6732,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3276,Z7655,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3311,Z7699,(R u65 Z21 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4462,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 (R u98 Z1846 98) 108),Z5469,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u52 Z2649 52),Z6770,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z317,Z3550,Z317,Z317⟩,⟨Z1240,Z4686,Z1240,Z1240⟩,⟨(R (R Z2033 u8 8) u38 38),Z5843,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2836,(R Z6924 u6 6),Z2836,Z2836⟩⟩,⟨⟨(R u80 Z596 80),Z3814,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1429 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2267 108),(R Z6079 u6 6),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2945 121),Z7120,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4114,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1584 91),Z5330,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2426,Z6516,Z2426,Z2426⟩,⟨Z3197,Z7290,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,Z7726,(R u65 Z66 65)⟩,⟨Z1137,Z4522,Z1137,Z1137⟩,⟨(R u101 Z1889 101),Z5545,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2665 52),Z6833,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3615,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,(R (R Z4755 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u121 Z2100 121),(R Z5879 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2862,(R Z6986 u6 6),Z2862,Z2862⟩⟩,⟨⟨(R Z643 u5 5),Z3866,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,(R (R Z4891 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u101 Z2311 101),Z6134,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),Z7151,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4234,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1631 u16 16),Z5352,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2464,Z6612,Z2464,Z2464⟩,⟨Z3234,Z7352,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3420,Z7794,(R u65 Z125 65)⟩,⟨(R u21 Z1160 21),Z4575,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z5648,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R u101 Z2734 101),Z6869,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z475,Z3668,Z475,Z475⟩,⟨(R u27 Z1377 27),(R (R Z4796 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z5996,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u52 Z2878 52),(R Z7022 u6 6),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u80 Z699 80),(R (R Z3990 u8 8) u72 72),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1524,Z5081,Z1524,Z1524⟩,⟨Z2352,Z6222,Z2352,Z2352⟩,⟨(R Z3100 u116 116),Z7229,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u27 Z945 27),Z4310,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5388,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u80 Z2481 80),(R Z6714 u6 6),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3264,Z7391,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z181,Z3488,Z7846,Z181⟩,⟨Z1199,Z4634,Z1199,Z1199⟩,⟨(R u101 Z1985 101),Z5751,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2793,(R Z6898 u6 6),Z2793,Z2793⟩⟩,⟨⟨(R u27 Z522 27),Z3749,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),(R (R Z4822 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2250 108),(R Z6055 u6 6),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z2910 u116 116),Z7051,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z722,(R (R Z4035 u8 8) u72 72),Z722,Z722⟩,⟨Z1547,Z5218,Z1547,Z1547⟩,⟨Z2382,Z6463,Z2382,Z2382⟩,⟨Z3158,Z7260,Z3158,Z3158⟩⟩,⟨⟨(R u52 (R u18 Z1004 18) 52),Z4402,(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨Z1791,Z5414,Z1791,Z1791⟩,⟨(R u98 Z2573 98),Z6740,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3280,Z7661,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3316,Z7704,(R u65 Z26 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4474,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u108 Z1853 108),Z5492,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2653 52),Z6776,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3566,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1249,Z4702,Z1249,Z1249⟩,⟨(R (R Z2037 u8 8) u38 38),Z5850,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2845,(R Z6930 u6 6),Z2845,Z2845⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3820,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u21 Z1461 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2271 108),(R Z6090 u6 6),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2952 57),Z7126,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z770,Z4150,Z770,Z770⟩,⟨(R u91 Z1591 91),Z5335,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2431,Z6532,Z2431,Z2431⟩,⟨Z3201,Z7335,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,Z7770,(R u1 Z89 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4538,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1895 101),Z5572,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2670 52),Z6838,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3642,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u18 Z1325 18),(R (R Z4766 u8 8) u72 72),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R Z2112 u97 97),(R Z5956 u6 6),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u52 Z2866 52),(R Z6991 u6 6),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z648,Z3876,Z648,Z648⟩,⟨Z1505,(R (R Z4900 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u101 Z2320 101),Z6146,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7164,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4258,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u80 Z1642 80),Z5366,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6624,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3241,Z7367,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3436,Z7806,(R u65 Z130 65)⟩,⟨Z1168,Z4587,Z1168,Z1168⟩,⟨(R u101 Z1941 101),Z5691,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,Z6875,Z2753,Z2753⟩⟩,⟨⟨Z484,Z3691,Z484,Z484⟩,⟨(R u91 Z1381 91),(R (R Z4801 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u98 Z2161 98),Z6020,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2889,(R Z7028 u6 6),Z2889,Z2889⟩⟩,⟨⟨Z704,(R (R Z3999 u8 8) u72 72),Z704,Z704⟩,⟨Z1535,Z5088,Z1535,Z1535⟩,⟨Z2356,Z6258,Z2356,Z2356⟩,⟨(R u57 Z3117 57),Z7235,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z971 91),Z4334,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1754 98),Z5401,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u121 Z2525 121),(R Z6722 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3268,Z7635,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z191,Z3495,Z191,Z191⟩,⟨Z1210,Z4650,Z1210,Z1210⟩,⟨(R u101 Z1995 101),Z5774,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2801,(R Z6905 u6 6),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z555 91),Z3756,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R (R Z4827 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2254 108),(R Z6059 u6 6),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2931 121),Z7060,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z742,(R (R Z4046 u8 8) u72 72),Z742,Z742⟩,⟨Z1552,Z5315,Z1552,Z1552⟩,⟨Z2389,Z6486,Z2389,Z2389⟩,⟨Z3173,Z7266,Z3173,Z3173⟩⟩,⟨⟨Z1032,Z4414,Z1032,Z1032⟩,⟨(R Z1812 u97 97),Z5426,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2597 52),Z6746,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3284,Z7666,Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3299,Z7679,(R u1 Z7 1)⟩,⟨(R Z1040 u116 116),Z4430,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1818,Z5438,Z1818,Z1818⟩,⟨Z2639,Z6756,Z2639,Z2639⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3522,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1227 u8 8),Z4666,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2000 101),Z5781,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2806,(R Z6912 u6 6),Z2806,Z2806⟩⟩,⟨⟨Z567,Z3764,Z567,Z567⟩,⟨(R u91 Z1422 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2259 108),(R Z6068 u6 6),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2936 121),Z7110,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4086,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1560 27),Z5323,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,Z6501,Z2404,Z2404⟩,⟨Z3186,Z7278,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z7711,Z35⟩,⟨(R u21 Z1104 21),Z4498,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1878 37),Z5503,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u52 Z2658 52),Z6823,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3579,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1254,Z4718,Z1254,Z1254⟩,⟨(R Z2061 u72 72),Z5857,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2855,(R Z6976 u6 6),Z2855,Z2855⟩⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,⟨Z1483,(R (R Z4864 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2276,(R Z6098 u6 6),Z2276,Z2276⟩,⟨(R u121 Z2975 121),Z7142,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4186,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,Z5341,Z1606,Z1606⟩,⟨Z2437,Z6592,Z2437,Z2437⟩,⟨Z3207,Z7342,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3386,Z7782,(R u1 Z100 1)⟩,⟨(R u21 Z1149 21),Z4554,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1903 101),Z5594,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2708 37),Z6854,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z460,Z3656,Z460,Z460⟩,⟨(R Z1355 u82 82),(R (R Z4788 u8 8) u72 72),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 (R u98 Z2145 98) 108),Z5966,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨(R u52 Z2871 52),(R Z7007 u6 6),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z670,Z3887,Z670,Z670⟩,⟨Z1511,Z4938,Z1511,Z1511⟩,⟨Z2339,Z6186,Z2339,Z2339⟩,⟨Z3052,Z7172,Z3052,Z3052⟩⟩,⟨⟨(R u18 (R Z904 u17 17) 18),Z4278,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u80 Z1649 80),Z5373,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 Z2473 108),Z6670,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3252,Z7374,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3445,Z7816,(R Z162 u8 8)⟩,⟨Z1184,Z4606,Z1184,Z1184⟩,⟨(R u37 Z1962 37),Z5736,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2778 u38 38),(R Z6885 u6 6),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z507,Z3716,Z507,Z507⟩,⟨(R u91 Z1388 91),(R (R Z4809 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2194 u44 44),(R Z6031 u6 6),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2900,(R Z7036 u6 6),Z2900,Z2900⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4011 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1540,Z5102,Z1540,Z1540⟩,⟨Z2375,Z6286,Z2375,Z2375⟩,⟨(R u121 Z3138 121),Z7242,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z982 91),Z4358,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5407,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u52 Z2542 52),(R Z6729 u6 6),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3273,Z7642,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3305,Z7686,(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u21 Z1057 21),Z4450,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u52 Z1837 52),Z5452,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2645 u116 116),Z6762,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z297 u72 72),Z3545,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1234,Z4674,Z1234,Z1234⟩,⟨Z2019,Z5834,Z2019,Z2019⟩,⟨Z2829,(R Z6920 u6 6),Z2829,Z2829⟩⟩,⟨⟨(R Z589 u44 44),Z3810,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1426 91),(R (R Z4843 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),(R Z6072 u6 6),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2942 121),Z7116,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4102,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1570 27),Z5327,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2418,Z6510,Z2418,Z2418⟩,⟨Z3194,Z7284,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z7722,(R u65 Z62 65)⟩,⟨(R u18 Z1113 18),Z4514,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z1883 37),Z5507,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u52 Z2662 52),Z6828,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z406,Z3602,Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4730,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2083 57),Z5870,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2859,(R Z6981 u6 6),Z2859,Z2859⟩⟩,⟨⟨Z637,Z3860,Z637,Z637⟩,⟨(R Z1498 u85 85),(R (R Z4887 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2304 101),Z6106,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),Z7147,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4222,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1627 u16 16),Z5348,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6606,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3211,Z7348,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,Z7788,(R u65 Z116 65)⟩,⟨Z1154,Z4566,Z1154,Z1154⟩,⟨(R u101 Z1934 101),Z5610,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6860,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,⟨(R u27 Z1365 27),(R (R Z4793 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R u98 Z2154 98) 108),Z5986,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,⟨Z2875,(R Z7013 u6 6),Z2875,Z2875⟩⟩,⟨⟨Z681,(R (R Z3982 u8 8) u72 72),Z681,Z681⟩,⟨Z1517,Z5074,Z1517,Z1517⟩,⟨Z2348,Z6209,Z2348,Z2348⟩,⟨(R u108 Z3090 108),Z7185,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u18 (R Z908 u17 17) 18),Z4298,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1654,Z5378,Z1654,Z1654⟩,⟨(R u108 Z2478 108),Z6706,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3260,Z7386,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3460,Z7836,(R Z166 u8 8)⟩,⟨(R Z1196 u85 85),Z4622,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),Z5748,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2788,(R Z6893 u6 6),Z2788,Z2788⟩⟩,⟨⟨Z511,Z3745,Z511,Z511⟩,⟨(R u91 Z1393 91),(R (R Z4816 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2203 108),(R Z6040 u6 6),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z2907 u116 116),Z7045,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z715,(R (R Z4026 u8 8) u72 72),Z715,Z715⟩,⟨Z1544,Z5193,Z1544,Z1544⟩,⟨Z2379,Z6458,Z2379,Z2379⟩,⟨(R u121 Z3149 121),Z7247,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u18 Z1001 18),Z4386,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1786,Z5411,Z1786,Z1786⟩,⟨(R u52 (R u18 Z2554 18) 52),Z6736,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,⟨Z3277,Z7657,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3313,Z7700,(R u65 Z22 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4463,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u98 Z1848 98),Z5484,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u52 Z2650 52),Z6771,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z318,Z3551,Z318,Z318⟩,⟨Z1242,Z4690,Z1242,Z1242⟩,⟨(R (R Z2034 u8 8) u38 38),Z5847,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2837,(R Z6926 u6 6),Z2837,Z2837⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3816,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1430 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2268 108),(R Z6080 u6 6),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2947 57),Z7122,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4118,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1585 91),Z5331,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2427,Z6522,Z2427,Z2427⟩,⟨Z3198,Z7291,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3351,Z7730,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1141,Z4526,Z1141,Z1141⟩,⟨(R u101 Z1891 101),Z5546,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2666 52),Z6834,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3616,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u18 Z1318 18),(R (R Z4756 u8 8) u72 72),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u121 Z2102 121),(R Z5953 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2863,(R Z6987 u6 6),Z2863,Z2863⟩⟩,⟨⟨(R Z644 u5 5),Z3868,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1502,(R (R Z4892 u8 8) u72 72),Z1502,Z1502⟩,⟨(R u101 Z2313 101),Z6136,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7158,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4242,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1635 80),Z5357,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2465 80),Z6618,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3236,Z7362,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z7795,(R u65 Z126 65)⟩,⟨(R u21 Z1162 21),Z4578,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z5649,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R u101 Z2738 101),Z6871,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,⟨(R u91 Z1378 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u98 Z2158 98) 108),Z5998,(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,⟨Z2879,(R Z7024 u6 6),Z2879,Z2879⟩⟩,⟨⟨(R u80 Z700 80),(R (R Z3994 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1525,Z5082,Z1525,Z1525⟩,⟨(R Z2353 u38 38),Z6224,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3106 57),Z7230,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z964 91),Z4318,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1749 98),Z5397,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u121 Z2516 121),(R Z6715 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7395,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3489,Z7847,(R Z188 u72 72)⟩,⟨(R Z1200 u85 85),Z4638,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1986 101),Z5752,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2794,(R Z6899 u6 6),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z531 27),Z3750,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),(R (R Z4823 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2251 108),(R Z6056 u6 6),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z2911 u116 116),Z7056,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z724,(R (R Z4038 u8 8) u72 72),Z724,Z724⟩,⟨Z1548,Z5309,Z1548,Z1548⟩,⟨Z2385,Z6464,Z2385,Z2385⟩,⟨Z3161,Z7262,Z3161,Z3161⟩⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z4406,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1797,Z5415,Z1797,Z1797⟩,⟨(R u98 Z2584 98),Z6742,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3281,Z7662,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,Z7706,(R u65 Z28 65)⟩,⟨(R u21 Z1097 21),Z4478,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u108 (R u98 Z1855 98) 108),Z5495,(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨(R u52 Z2654 52),Z6777,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3569,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1250 u72 72),Z4706,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2054,Z5851,Z2054,Z2054⟩,⟨Z2847,(R Z6931 u6 6),Z2847,Z2847⟩⟩,⟨⟨(R u108 Z606 108),Z3822,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u21 Z1467 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2272 108),(R Z6092 u6 6),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2955 57),Z7127,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z776,Z4162,Z776,Z776⟩,⟨(R u91 Z1592 91),Z5337,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2432,Z6570,Z2432,Z2432⟩,⟨Z3203,Z7337,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3359,Z7771,(R u1 Z90 1)⟩,⟨(R Z1145 u85 85),Z4542,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1896 101),Z5574,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2672 52),Z6848,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3644,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1330,(R (R Z4784 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2117,Z5958,Z2117,Z2117⟩,⟨Z2867,(R Z7001 u6 6),Z2867,Z2867⟩⟩,⟨⟨Z665,Z3880,Z665,Z665⟩,⟨Z1506,(R (R Z4901 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u101 Z2322 101),Z6158,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7165,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u18 Z894 18),Z4262,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u80 Z1644 80),Z5367,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2469,Z6626,Z2469,Z2469⟩,⟨Z3245,Z7368,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z139,Z3437,Z7807,Z139⟩,⟨Z1173,Z4590,Z1173,Z1173⟩,⟨Z1958,Z5703,Z1958,Z1958⟩,⟨Z2755,Z6876,Z2755,Z2755⟩⟩,⟨⟨Z492,Z3692,Z492,Z492⟩,⟨(R u91 Z1383 91),(R (R Z4802 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u98 Z2163 98),Z6022,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2893,(R Z7029 u6 6),Z2893,Z2893⟩⟩,⟨⟨Z707,(R (R Z4002 u8 8) u72 72),Z707,Z707⟩,⟨Z1536,Z5089,Z1536,Z1536⟩,⟨Z2361,Z6262,Z2361,Z2361⟩,⟨(R u57 Z3118 57),Z7236,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z973 91),Z4342,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5402,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u121 Z2529 121),(R Z6723 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3269,Z7637,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3496,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1222 u8 8),Z4654,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1996 101),Z5775,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2802,(R Z6906 u6 6),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z557 91),Z3757,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R (R Z4828 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2255 108),(R Z6060 u6 6),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2932 121),Z7062,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z744,(R (R Z4047 u8 8) u72 72),Z744,Z744⟩,⟨Z1553,Z5316,Z1553,Z1553⟩,⟨Z2392,Z6490,Z2392,Z2392⟩,⟨Z3174,Z7267,Z3174,Z3174⟩⟩,⟨⟨(R Z1036 u82 82),Z4418,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1813 u97 97),Z5427,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 Z2600 52),Z6748,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3288,Z7673,Z3288,Z3288⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3300,Z7680,(R u1 Z9 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4438,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u52 Z1824 52),Z5439,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2641 u116 116),Z6758,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z294 u72 72),Z3524,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1228,Z4667,Z1228,Z1228⟩,⟨Z2009,Z5783,Z2009,Z2009⟩,⟨Z2813,(R Z6914 u6 6),Z2813,Z2813⟩⟩,⟨⟨Z579,Z3794,Z579,Z579⟩,⟨(R u91 Z1423 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2260 108),(R Z6069 u6 6),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2938 121),Z7112,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4090,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1564 27),Z5324,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,Z6502,Z2406,Z2406⟩,⟨Z3188,Z7280,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,Z7718,(R u1 Z37 1)⟩,⟨(R u18 Z1106 18),Z4502,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 Z1879 37),Z5504,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2659 52),Z6824,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3595,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4719,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2062 u72 72),Z5863,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2856,(R Z6977 u6 6),Z2856,Z2856⟩⟩,⟨⟨Z621,Z3835,Z621,Z621⟩,⟨(R Z1494 u85 85),(R (R Z4865 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2278 37),(R Z6099 u6 6),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),Z7143,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4190,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1608,Z5342,Z1608,Z1608⟩,⟨Z2438,Z6594,Z2438,Z2438⟩,⟨Z3208,Z7344,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,Z7784,(R u1 Z101 1)⟩,⟨(R u21 Z1150 21),Z4558,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z5596,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6855,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z462,Z3658,Z462,Z462⟩,⟨Z1356,(R (R Z4789 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u108 Z2147 108),Z5982,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u52 Z2872 52),(R Z7008 u6 6),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z671,Z3888,Z671,Z671⟩,⟨Z1512,Z4962,Z1512,Z1512⟩,⟨Z2341,Z6190,Z2341,Z2341⟩,⟨(R u52 Z3063 52),Z7176,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u18 (R Z905 u17 17) 18),Z4286,(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1650,Z5375,Z1650,Z1650⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6678,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3257,Z7375,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3446,Z7817,(R Z163 u8 8)⟩,⟨Z1193,Z4610,Z1193,Z1193⟩,⟨(R u37 Z1969 37),Z5737,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2779 u38 38),(R Z6889 u6 6),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z508,Z3724,Z508,Z508⟩,⟨(R u91 Z1389 91),(R (R Z4811 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2197 108),(R Z6032 u6 6),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2901,Z7037,Z2901,Z2901⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4014 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1541,Z5115,Z1541,Z1541⟩,⟨Z2376,Z6290,Z2376,Z2376⟩,⟨(R u121 Z3142 121),Z7243,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z985,Z4366,Z985,Z985⟩,⟨Z1765,Z5408,Z1765,Z1765⟩,⟨(R u52 (R u18 Z2545 18) 52),(R Z6730 u6 6),(R u52 (R u18 Z2545 18) 52),(R u52 (R u18 Z2545 18) 52)⟩,⟨Z3274,Z7652,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3308,Z7687,(R u65 Z19 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4454,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R Z1840 u34 34) u44 44),Z5462,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨Z2646,Z6767,Z2646,Z2646⟩⟩,⟨⟨Z298,Z3546,Z298,Z298⟩,⟨Z1236,Z4678,Z1236,Z1236⟩,⟨Z2028,Z5838,Z2028,Z2028⟩,⟨Z2830,(R Z6921 u6 6),Z2830,Z2830⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3811,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2265 108),(R Z6077 u6 6),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2943 121),Z7117,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4106,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1572 27),Z5328,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2421,Z6512,Z2421,Z2421⟩,⟨Z3195,Z7285,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,Z7724,(R u65 Z63 65)⟩,⟨Z1135,Z4515,Z1135,Z1135⟩,⟨(R u37 Z1885 37),Z5508,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2663 52),Z6830,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3613,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4735 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),Z5871,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2860 52),(R Z6983 u6 6),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R Z640 u5 5),Z3861,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),(R (R Z4888 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2307 101),Z6122,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),Z7149,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4226,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1628,Z5350,Z1628,Z1628⟩,⟨(R u108 Z2462 108),Z6608,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3219,Z7350,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,Z7789,(R u65 Z117 65)⟩,⟨Z1156,Z4570,Z1156,Z1156⟩,⟨(R u101 Z1935 101),Z5636,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u101 Z2729 101),Z6861,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z471,Z3665,Z471,Z471⟩,⟨(R u27 Z1369 27),(R (R Z4794 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2155 108),Z5987,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u52 Z2876 52),(R Z7014 u6 6),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z690,(R (R Z3986 u8 8) u72 72),Z690,Z690⟩,⟨Z1519,Z5078,Z1519,Z1519⟩,⟨(R Z2350 u38 38),Z6210,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u108 Z3094 108),Z7186,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u18 Z909 18),Z4299,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5379,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6710,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3262,Z7389,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3463,Z7840,(R Z167 u8 8)⟩,⟨(R Z1197 u85 85),Z4626,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1973 37),Z5749,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2790,(R Z6895 u6 6),Z2790,Z2790⟩⟩,⟨⟨(R u27 Z515 27),Z3746,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1394,(R (R Z4819 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2205 108),(R Z6053 u6 6),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z2908 u116 116),Z7047,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z716,(R (R Z4030 u8 8) u72 72),Z716,Z716⟩,⟨Z1545,Z5195,Z1545,Z1545⟩,⟨Z2380,Z6461,Z2380,Z2380⟩,⟨(R u121 Z3150 121),Z7257,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z4390,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1787,Z5412,Z1787,Z1787⟩,⟨(R u52 (R u18 Z2556 18) 52),Z6737,(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩,⟨Z3278,Z7658,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3314,Z7702,(R u65 Z24 65)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4466,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u108 Z1849 108),Z5489,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2651 52),Z6773,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z320,Z3563,Z320,Z320⟩,⟨Z1245,Z4694,Z1245,Z1245⟩,⟨(R (R Z2035 u8 8) u38 38),Z5848,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2839,(R Z6927 u6 6),Z2839,Z2839⟩⟩,⟨⟨(R u80 Z602 80),Z3817,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1447,(R (R Z4855 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u108 Z2269 108),(R Z6082 u6 6),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2950 57),Z7123,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,Z4127,Z765,Z765⟩,⟨(R u91 Z1586 91),Z5333,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2429,Z6524,Z2429,Z2429⟩,⟨Z3199,Z7332,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3352,Z7731,(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4530,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1892 101),Z5548,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2667 52),Z6836,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3619,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u18 Z1321 18),(R (R Z4757 u8 8) u72 72),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R u121 Z2106 121),(R Z5954 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 Z2864 52),(R Z6989 u6 6),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z645,Z3874,Z645,Z645⟩,⟨Z1503,(R (R Z4898 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u101 Z2316 101),Z6138,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7160,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4250,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1640 80),Z5359,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u108 Z2466 108),Z6620,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3239,Z7364,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z7803,(R u65 Z127 65)⟩,⟨(R u21 Z1163 21),Z4582,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1939 101),Z5656,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2740 101),Z6872,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z480,Z3689,Z480,Z480⟩,⟨(R u91 Z1379 91),(R (R Z4799 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2159 108),Z6006,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2887,(R Z7025 u6 6),Z2887,Z2887⟩⟩,⟨⟨(R u80 Z701 80),(R (R Z3995 u8 8) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1527,Z5084,Z1527,Z1527⟩,⟨(R Z2354 u38 38),Z6246,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3111 57),Z7232,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z967 91),Z4322,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1751 98),Z5399,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u121 Z2519 121),(R Z6719 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3266,Z7396,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3491,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1201,Z4642,Z1201,Z1201⟩,⟨(R u101 Z1987 101),Z5769,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2797,(R Z6900 u6 6),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z550 91),Z3752,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R (R Z4825 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2252 108),(R Z6057 u6 6),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2928 57),Z7057,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z739,(R (R Z4042 u8 8) u72 72),Z739,Z739⟩,⟨Z1549,Z5313,Z1549,Z1549⟩,⟨Z2386,Z6470,Z2386,Z2386⟩,⟨Z3166,Z7263,Z3166,Z3166⟩⟩,⟨⟨(R u52 Z1008 52),Z4407,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1799,Z5417,Z1799,Z1799⟩,⟨(R (R Z2589 u82 82) u116 116),Z6743,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3282,Z7664,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,Z7707,(R u65 Z29 65)⟩,⟨(R u21 Z1099 21),Z4482,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u98 Z1857 98),Z5499,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u52 Z2655 52),Z6818,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3572,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1251 u72 72),Z4710,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2058,Z5852,Z2058,Z2058⟩,⟨Z2850,(R Z6971 u6 6),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z608 80),Z3823,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1470,(R (R Z4860 u8 8) u72 72),Z1470,Z1470⟩,⟨(R u108 Z2273 108),(R Z6094 u6 6),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2956 57),Z7137,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4174,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1596 91),Z5338,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2433,Z6578,Z2433,Z2433⟩,⟨Z3204,Z7338,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,Z7773,(R u1 Z91 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4546,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1897 101),Z5578,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u52 Z2673 52),Z6850,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3645,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,(R (R Z4785 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2124,Z5960,Z2124,Z2124⟩,⟨Z2868,(R Z7003 u6 6),Z2868,Z2868⟩⟩,⟨⟨Z666,Z3881,Z666,Z666⟩,⟨Z1507,(R (R Z4902 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2325,Z6162,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7166,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u18 Z896 18),Z4266,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u80 Z1646 80),Z5369,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2470 80),Z6654,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3246,Z7369,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3439,Z7809,Z141⟩,⟨Z1180,Z4594,Z1180,Z1180⟩,⟨(R u37 Z1959 37),Z5710,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2774 u38 38),Z6877,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z501,Z3694,Z501,Z501⟩,⟨(R u91 Z1384 91),(R (R Z4803 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2170,Z6026,Z2170,Z2170⟩,⟨Z2894,(R Z7030 u6 6),Z2894,Z2894⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4006 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1537,Z5090,Z1537,Z1537⟩,⟨Z2365,Z6270,Z2365,Z2365⟩,⟨(R u121 Z3132 121),Z7237,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4346,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5403,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u121 Z2532 121),(R Z6725 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3270,Z7638,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3517,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1223,Z4658,Z1223,Z1223⟩,⟨(R u101 Z1997 101),Z5776,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2803,(R Z6908 u6 6),Z2803,Z2803⟩⟩,⟨⟨(R u91 Z558 91),Z3758,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),(R (R Z4831 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2256 108),(R Z6065 u6 6),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2933 121),Z7065,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z746 u16 16),Z4070,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1554 27),Z5317,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2395,Z6492,Z2395,Z2395⟩,⟨Z3175,Z7269,Z3175,Z3175⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4419,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1814 u97 97),Z5428,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u52 Z2601 52),Z6752,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3291,Z7675,Z3291,Z3291⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35553 ok35553)
