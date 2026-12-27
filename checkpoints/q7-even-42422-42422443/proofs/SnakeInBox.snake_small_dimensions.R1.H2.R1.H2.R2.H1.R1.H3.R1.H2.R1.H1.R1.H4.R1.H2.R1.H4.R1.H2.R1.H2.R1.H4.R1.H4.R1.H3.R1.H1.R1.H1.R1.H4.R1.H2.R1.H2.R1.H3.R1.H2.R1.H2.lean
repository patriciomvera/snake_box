import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s31914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (node (lf 15906349229) (lf 9297996781644673400884) (lf 15906349229) (lf 15906349229)) (node (lf 1646789) (lf 8117261023746805940236) (lf 1646789) (lf 1646789)) (lf 13503584176538450182222)) (node (node (lf 10403111059) (lf 131954280783936) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 1153057303689166860) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 999887084514967566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023639)) (node (node (lf 51131384569869) (lf 1144019868133081152) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 135800424103968) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 8781532969282489057306) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841401)) (node (node (lf 106113677910169) (lf 7379562406379015110684) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260913) (lf 107764152664132) (lf 35738356260913) (lf 35738356260913)) (node (lf 130307497681093) (lf 8781641067768174051376) (lf 130307497681093) (lf 130307497681093)) (lf 3162395))) (node (node (node (lf 122887) (lf 3342687) (lf 122887) (lf 122887)) (node (lf 61027123601455) (lf 1144046259633373248) (lf 61027123601455) (lf 61027123601455)) (node (lf 15906611405) (lf 8117360102938608271372) (lf 15906611405) (lf 15906611405)) (lf 132507192107185)) (node (node (lf 1677910023) (lf 837755302262030364) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123072213014) (lf 135802839924750) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 1062952873400696846) (lf 14430052505) (lf 14430052505)) (lf 17114816731)) (node (node (lf 121508719763613) (lf 1144037460319125600) (lf 121508719763613) (lf 121508719763613)) (node (lf 33538661785629) (lf 1153057305031344160) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 8781442900588476366880) (lf 69825364418591) (lf 69825364418591)) (lf 141304358969585)) (node (node (lf 8265006124671490523280) (lf 1080987066340999196) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197744817) (lf 122052099571763) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121016361) (lf 1071960072789819452) (lf 8121016361) (lf 8121016361)) (lf 3440943))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 1144050660901109880) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513262256791076936) (lf 8781532961585907662860) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2056439)) (node (node (lf 12416458905) (lf 1008893187614048286) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 130849870561294) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1071977664975962126) (lf 1794139) (lf 1794139)) (lf 139105067180221)) (node (node (lf 52228882915343) (lf 6346391615862070296604) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 999895880608145456) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329693) (lf 999887084515360800) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506746634698944)) (node (node (lf 15503581351) (lf 1080969474288910366) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 999920075568562268) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941739) (lf 1153029265336959044) (lf 1941739) (lf 1941739)) (lf 3359035))) (node (node (node (lf 9961593105863866925062) (lf 3309953) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132504104607917) (lf 882782500765073420) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531287651155091538) (lf 9445804899425009385484) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980582645)) (node (node (lf 120409073901723) (lf 864790094165835828) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 990890334647713818) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 7231916395095520575514) (lf 16846119067) (lf 16846119067)) (lf 2089087)) (node (node (lf 999903581619609750) (lf 1080956280014962716) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228341807) (lf 1112496872717058108) (lf 4228341807) (lf 4228341807)) (node (lf 15101304993) (lf 8707709976285125509168) (lf 15101304993) (lf 15101304993)) (lf 3326217)) (node (node (lf 15704998060) (lf 9150449846254446313516) (lf 15704998060) (lf 15704998060)) (node (lf 14430101705) (lf 693631310173945868) (lf 14430101705) (lf 14430101705)) (node (lf 139104396091627) (lf 1071986461069115472) (lf 139104396091627) (lf 139104396091627)) (lf 3227973)))) (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 15906250925) (lf 1080987067951611956) (lf 15906250925) (lf 15906250925)) (node (lf 876635) (lf 9445426597056309575692) (lf 876635) (lf 876635)) (lf 13503584176538181550126)) (node (node (lf 12147990675) (lf 131956428505099) (lf 12147990675) (lf 12147990675)) (node (lf 12685090997) (lf 98417028366350) (lf 12685090997) (lf 12685090997)) (node (lf 1761491) (lf 846773490995822606) (lf 1761491) (lf 1761491)) (lf 17249018041)) (node (node (lf 121506840682651) (lf 1135017066924834888) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311931) (lf 999887084515123232) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344076) (lf 1062934181703188506) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023808577)) (node (node (lf 106113677893777) (lf 8412616103305648078876) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738222010401) (lf 1112510067393658948) (lf 35738222010401) (lf 35738222010401)) (node (lf 16443613413) (lf 9445732861622180626480) (lf 16443613413) (lf 16443613413)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 11142112670088899641358) (lf 1080990367828721736) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 9445525676248111906828) (lf 1695823) (lf 1695823)) (lf 132507124990128)) (node (node (lf 10671562903) (lf 1026906486611935260) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 120952453488654) (lf 1515671) (lf 1515671)) (node (lf 14295834777) (lf 990899676335603726) (lf 14295834777) (lf 14295834777)) (lf 9372081034554964132026)) (node (node (lf 121508719730829) (lf 136355549151352) (lf 121508719730829) (lf 121508719730829)) (node (lf 95507501207548606221221916) (lf 1112492473865175088) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862875) (lf 8117414157129253093408) (lf 140202833862875) (lf 140202833862875)) (lf 141304224751857)) (node (node (lf 15369412777) (lf 1080989265364287516) (lf 15369412777) (lf 15369412777)) (node (lf 106115557105825) (lf 129749620490291) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778593321) (lf 8781641074365243818044) (lf 6778593321) (lf 6778593321)) (lf 3309873))) (node (node (node (lf 9887652997285959254020) (lf 3506553) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369129474381430828) (lf 98415686041612) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 1062926485121794060) (lf 5839167571) (lf 5839167571)) (lf 2056371)) (node (node (lf 1269787) (lf 1144001176435408926) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 140754065293326) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 1153043558988234766) (lf 6241869851) (lf 6241869851)) (lf 141304224653501)) (node (node (lf 86441664369572064459407374) (lf 1080950782456741916) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139101174472861) (lf 1062946276330856496) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329633) (lf 8191345248612301635616) (lf 70925010329633) (lf 70925010329633)) (lf 3195139)) (node (node (lf 3288670247) (lf 9297996775047603634216) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 1062970466325332060) (lf 1613893) (lf 1613893)) (node (lf 1925347) (lf 8707863109667572662340) (lf 1925347) (lf 1925347)) (lf 3195197))) (node (node (node (lf 96767761850508) (lf 98965710725172) (lf 96767761850508) (lf 96767761850508)) (node (lf 132504104607889) (lf 76973800554508) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804051) (lf 882790193923571726) (lf 14832804051) (lf 14832804051)) (lf 16980549845)) (node (node (lf 981886983818403986) (lf 1135006071808557108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 792721498770374688) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 51133398294557) (lf 8707655920994969059354) (lf 51133398294557) (lf 51133398294557)) (lf 141304358985967)) (node (node (lf 35736342749213) (lf 7379472334386467536924) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 135802303152188) (lf 8523341871) (lf 8523341871)) (node (lf 7181459491) (lf 8117450194722365145136) (lf 7181459491) (lf 7181459491)) (lf 3260685)) (node (node (lf 59927477755949) (lf 8265105209906579554348) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430052487) (lf 882782497342078988) (lf 14430052487) (lf 14430052487)) (node (lf 132507057823917) (lf 8781650099156684619868) (lf 132507057823917) (lf 132507057823917)) (lf 3162443)))) (node (node (node (node (lf 548883) (lf 3178845) (lf 548883) (lf 548883)) (node (lf 12684992653) (lf 1080987068354265146) (lf 12684992653) (lf 12684992653)) (node (lf 1925325) (lf 720652911562194956) (lf 1925325) (lf 1925325)) (lf 132507191861423)) (node (node (lf 14295670937) (lf 139654083887171) (lf 14295670937) (lf 14295670937)) (node (lf 1548469) (lf 135801497583630) (lf 1548469) (lf 1548469)) (node (lf 122609976631447) (lf 999895880608120846) (lf 122609976631447) (lf 122609976631447)) (lf 8389615675)) (node (node (lf 103914386186381) (lf 1008923973939626070) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 1062947929088426016) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298154428528259072156) (lf 9445723842328297963546) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926620958785)) (node (node (lf 123705863905425) (lf 9298059818845317169180) (lf 123705863905425) (lf 123705863905425)) (node (lf 35737953509409) (lf 1112518863486812228) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 8117450201319434911804) (lf 1892455) (lf 1892455)) (lf 3211553))) (node (node (node (lf 1188972293469028356) (lf 3342701) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 12819243183) (lf 1080987070233313366) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 8191201122429109239820) (lf 7449862223) (lf 7449862223)) (lf 1007733)) (node (node (lf 14429708439) (lf 1144000076923781148) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 122057803939854) (lf 1466519) (lf 1466519)) (node (lf 16711950489) (lf 1153029265336860686) (lf 16711950489) (lf 16711950489)) (lf 70926889492573)) (node (node (lf 18144022454287) (lf 1144050654458658936) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 96762392371248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194702) (lf 9445579730438756728864) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224555201)) (node (node (lf 15302295720) (lf 9150620974244193681436) (lf 15302295720) (lf 15302295720)) (node (lf 141300197695665) (lf 130849266335795) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925227) (lf 9445732868219250393148) (lf 1925227) (lf 1925227)) (lf 3424565))) (node (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524493969) (lf 806232303625043980) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698586323) (lf 8707854071681992327180) (lf 14698586323) (lf 14698586323)) (lf 8389599349)) (node (node (lf 85232590831888008332066826) (lf 810742500590780460) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825541145) (lf 806241100657721370) (lf 3825541145) (lf 3825541145)) (node (lf 14967087323) (lf 6493974574551758274586) (lf 14967087323) (lf 14967087323)) (lf 139104664395965)) (node (node (lf 122606352326807) (lf 6346436651858344083484) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697948) (lf 1071955129416925232) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010214945) (lf 8707863089876363362336) (lf 70925010214945) (lf 70925010214945)) (lf 3326211)) (node (node (lf 11879653543) (lf 1080990365681238056) (lf 11879653543) (lf 11879653543)) (node (lf 11953940559313576148996) (lf 1112518865231642718) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930565189677) (lf 9445795923012080205892) (lf 59930565189677) (lf 59930565189677)) (lf 3350935))) (node (node (node (lf 11812470929) (lf 16107307075) (lf 11812470929) (lf 11812470929)) (node (lf 8855301943827497320592) (lf 999897532962947084) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443416773) (lf 1062934181702746126) (lf 16443416773) (lf 16443416773)) (lf 16443416757)) (node (node (lf 33537319477275) (lf 131953878761530) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001528627387) (lf 846775146974248992) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725987057693) (lf 8117414153830718210074) (lf 68725987057693) (lf 68725987057693)) (lf 140204578824415)) (node (node (lf 53330676293663) (lf 9297933718055750565916) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 999902477677985843) (lf 17114341567) (lf 17114341567)) (node (lf 128658297356515) (lf 9445615768031868780592) (lf 128658297356515) (lf 128658297356515)) (lf 3211535)) (node (node (lf 1450157) (lf 1135039059036438572) (lf 1450157) (lf 1450157)) (node (lf 117661570236550) (lf 1062926485121253388) (lf 117661570236550) (lf 117661570236550)) (lf 9298240007368016167084) (lf 3293515)))) (node (node (node (node (lf 106501) (lf 3342685) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 9298167925027583557696) (lf 1433647) (lf 1433647)) (node (lf 128657491869900) (lf 8781370831999322030092) (lf 128657491869900) (lf 128657491869900)) (lf 8855513644349823500462)) (node (node (lf 116560313385106) (lf 711654512695427100) (lf 116560313385106) (lf 116560313385106)) (node (lf 516153) (lf 135802302988302) (lf 516153) (lf 516153)) (node (lf 16711868629) (lf 882808885621522446) (lf 16711868629) (lf 16711868629)) (lf 16980599019)) (node (node (lf 12684894365) (lf 1026943870007279712) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311925) (lf 1071955128343183392) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 792721500716531744) (lf 53332690001951) (lf 53332690001951)) (lf 14167680481138641207360)) (node (node (lf 8264866511433774596240) (lf 8412679153700431380508) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96718788228421268288176160) (lf 1153029268759904324) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8121016421) (lf 9445615774628938547260) (lf 8121016421) (lf 8121016421)) (lf 3457315))) (node (node (node (lf 1188989886728962052) (lf 3391859) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 16040452263) (lf 1080990369707769956) (lf 16040452263) (lf 16040452263)) (node (lf 1958095) (lf 882782498147827724) (lf 1958095) (lf 1958095)) (lf 2056437)) (node (node (lf 3825475609) (lf 810734804009386014) (lf 3825475609) (lf 3825475609)) (node (lf 1368215) (lf 129750358917134) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227672) (lf 130849266335758) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 68726792364093)) (node (node (lf 34636831121423) (lf 9297861658262689251352) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 990888681219186736) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 8707745996286051516448) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141303419248833)) (node (node (lf 6912548903) (lf 9298275991627431346204) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 140746078945331) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255299691) (lf 990899676335702084) (lf 8255299691) (lf 8255299691)) (lf 3424567))) (node (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030849681) (lf 846775145632071692) (lf 132503030849681) (lf 132503030849681)) (node (lf 981902380739747986) (lf 8781650055176219508748) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389566565)) (node (node (lf 102815008792731) (lf 131952939237420) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 1112496870435356698) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 8117288053041151606810) (lf 14967070931) (lf 14967070931)) (lf 9445872513900345000124)) (node (node (lf 855771900802187414) (lf 7895963154052764991516) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362592315) (lf 1153019922709741616) (lf 4362592315) (lf 4362592315)) (node (lf 17248821471) (lf 7231970450385677025328) (lf 17248821471) (lf 17248821471)) (lf 3383707)) (node (node (lf 15772115117) (lf 9297969755648862617644) (lf 15772115117) (lf 15772115117)) (node (lf 116561924391109) (lf 1071986465699643500) (lf 116561924391109) (lf 116561924391109)) (node (lf 1639370194860933164) (lf 1153042459476590672) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522881))) (node (node (node (lf 5570256915) (lf 1008892084880957468) (lf 5570256915) (lf 5570256915)) (node (lf 417827) (lf 1071933684510515212) (lf 417827) (lf 417827)) (node (lf 14832804037) (lf 846764694902669326) (lf 14832804037) (lf 14832804037)) (lf 974935)) (node (node (lf 51131384569883) (lf 1026926277821235264) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325083) (lf 1112496870838009888) (lf 12819325083) (lf 12819325083)) (node (lf 12839492374438441861148) (lf 882790194729222170) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881521099733975230)) (node (node (lf 10625756950164884652056) (lf 8486340029205837201436) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 1071960072789655603) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520133) (lf 1071953475720052784) (lf 59930162520133) (lf 59930162520133)) (lf 3326223)) (node (node (lf 1548461) (lf 1080969475362652206) (lf 1548461) (lf 1548461)) (node (lf 5436416069) (lf 6493947545257412608012) (lf 5436416069) (lf 5436416069)) (lf 9298240007367613317292) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 15906218125) (lf 8265006135112823734324) (lf 15906218125) (lf 15906218125)) (node (lf 745551) (lf 8191048000041778364428) (lf 745551) (lf 745551)) (lf 13503584176538450182190)) (node (node (lf 14161207443) (lf 1008916274136809539) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 84665818103822) (lf 1482805) (lf 1482805)) (node (lf 1540295949585891350) (lf 1062937480237678606) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2039929)) (node (node (lf 10805813403) (lf 1008916277358231624) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026805) (lf 990879885126164512) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 9445615755937240875034) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841377)) (node (node (lf 106113677910161) (lf 8265006121918684200988) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356162593) (lf 107760126132292) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676963) (lf 9445723854422925869104) (lf 15906676963) (lf 15906676963)) (lf 3195163))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 61026184060943) (lf 1080980472223924296) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738445) (lf 8191147079233580695564) (lf 14832738445) (lf 14832738445)) (lf 141303419363505)) (node (node (lf 5838675991) (lf 864776900026302492) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 5369126926) (lf 1515699) (lf 1515699)) (node (lf 16711868569) (lf 1071960072789655566) (lf 16711868569) (lf 16711868569)) (lf 17114816699)) (node (node (lf 12684861581) (lf 131956697333860) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810925) (lf 846773490995847216) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664186958) (lf 9445525687243228184608) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358969537)) (node (node (lf 1306097771362959395) (lf 9150593952646429409308) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 141300197744801) (lf 122057803939920) (lf 141300197744801) (lf 141300197744801)) (node (lf 6912811049) (lf 1153024867290447932) (lf 6912811049) (lf 6912811049)) (lf 3506479))) (node (node (node (lf 1206980094170578948) (lf 3408249) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737416622121) (lf 1144052859924365436) (lf 35737416622121) (lf 35737416622121)) (node (lf 184723389923400) (lf 9445615748240659480588) (lf 184723389923400) (lf 184723389923400)) (lf 2023651)) (node (node (lf 1319065) (lf 1026907586123563038) (lf 1319065) (lf 1319065)) (node (lf 4362543157) (lf 135805658841102) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 1153042459476590606) (lf 6376104027) (lf 6376104027)) (lf 139105067049149)) (node (node (lf 52228882882575) (lf 7895918118056491204636) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557138605) (lf 999897535378866224) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051105) (lf 1062937480238071840) (lf 53332690051105) (lf 53332690051105)) (lf 9482770504547611443392)) (node (node (lf 15503515783) (lf 1080987066475216926) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 1112511168515915868) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 8191345268403510935620) (lf 16040943843) (lf 16040943843)) (lf 3391803))) (node (node (node (lf 9961593105864873598986) (lf 85771571191836) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751733905) (lf 1112496869495832588) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804051) (lf 720660604922314766) (lf 14832804051) (lf 14832804051)) (lf 16712114405)) (node (node (lf 837756402579759250) (lf 900818891184865332) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 1062947928685772826) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 792718202181648410) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023726687)) (node (node (lf 999903581552459926) (lf 9150341751067296202780) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341791) (lf 103359462211635) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474209) (lf 8781496952580097933360) (lf 141302345474209) (lf 141302345474209)) (lf 3178765)) (node (node (lf 15704998062) (lf 9298023798844391161900) (lf 15704998062) (lf 15704998062)) (node (lf 15503843529) (lf 720652908340822028) (lf 15503843529) (lf 15503843529)) (node (lf 139104127639781) (lf 1153051255569743952) (lf 139104127639781) (lf 139104127639781)) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 103915728511117) (lf 9298167918430513791028) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328519692063621130) (lf 6493974566855176880140) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140203907735783)) (node (node (lf 14295474323) (lf 131956428505155) (lf 14295474323) (lf 14295474323)) (node (lf 12685090997) (lf 135800423710734) (lf 12685090997) (lf 12685090997)) (node (lf 1827031) (lf 882802288551657486) (lf 1827031) (lf 1827031)) (lf 1153058410315284664)) (node (node (lf 10537361549) (lf 1008922874427998292) (lf 10537361549) (lf 10537361549)) (node (lf 33539064504365) (lf 999897534305124384) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265136760400524181660) (lf 1071941381092147226) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023611969)) (node (node (lf 123705863938193) (lf 8486403079600620503068) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738221944865) (lf 999906881429028932) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676933) (lf 9445795912016963928112) (lf 15906676933) (lf 15906676933)) (lf 3440927))) (node (node (node (lf 1237127) (lf 3244397) (lf 1237127) (lf 1237127)) (node (lf 11142328850567662002214) (lf 1117024662405972040) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376005711) (lf 7231970430594467725324) (lf 6376005711) (lf 6376005711)) (lf 1153054011731837104)) (node (node (lf 10268893319) (lf 131951865495580) (lf 10268893319) (lf 10268893319)) (node (lf 2023609) (lf 120958292295694) (lf 2023609) (lf 2023609)) (node (lf 16711852185) (lf 999906875724562446) (lf 16711852185) (lf 16711852185)) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 138554572406908) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919687708) (lf 882802288551682096) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202833862863) (lf 8191201133424225517600) (lf 140202833862863) (lf 140202833862863)) (lf 141304224751809)) (node (node (lf 15369412781) (lf 9150611967044938924060) (lf 15369412781) (lf 15369412781)) (node (lf 141300197728433) (lf 129754385449040) (lf 141300197728433) (lf 141300197728433)) (node (lf 8120770601) (lf 9445723861019995635772) (lf 8120770601) (lf 8120770601)) (lf 3326257))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381430824) (lf 76973800013836) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5704933395) (lf 1071933684510752780) (lf 5704933395) (lf 5704933395)) (lf 1859795)) (node (node (lf 17044376608787) (lf 900812294115098664) (lf 17044376608787) (lf 17044376608787)) (node (lf 4362543145) (lf 806232304564568090) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 1071986461069115406) (lf 6376087579) (lf 6376087579)) (lf 141304224522429)) (node (node (lf 88521357615255) (lf 9150296715071022415900) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905906333) (lf 1062947930162167856) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313297) (lf 8707854082677108604960) (lf 70925010313297) (lf 70925010313297)) (lf 3227907)) (node (node (lf 335911) (lf 1080973873006575656) (lf 335911) (lf 335911)) (node (lf 55531042054213) (lf 1071977664975962163) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056427) (lf 8781650085962545086532) (lf 2056427) (lf 2056427)) (lf 3277117))) (node (node (node (lf 10738606220) (lf 105562780491840) (lf 10738606220) (lf 10738606220)) (node (lf 7084346957107568115856) (lf 135799081926668) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832804037) (lf 84667764260878) (lf 14832804037) (lf 14832804037)) (lf 16980549813)) (node (node (lf 981886983952621714) (lf 864793392700719162) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 806241101060374560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 9445525683944693301274) (lf 68725718605853) (lf 68725718605853)) (lf 141304358887647)) (node (node (lf 53328528793629) (lf 8486276978811053899804) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575611) (lf 990895278289027123) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 8191237171017337569328) (lf 15504023779) (lf 15504023779)) (lf 3293453)) (node (node (lf 59926672416781) (lf 9371909854331165917228) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503794311) (lf 76971182768140) (lf 15503794311) (lf 15503794311)) (node (lf 139104127590605) (lf 9445732885811436437596) (lf 139104127590605) (lf 139104127590605)) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195229) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906349229) (lf 9298167921729048674362) (lf 15906349229) (lf 15906349229)) (node (lf 1794255) (lf 8117288045344570212364) (lf 1794255) (lf 1794255)) (lf 140203773485287)) (node (node (lf 14295670941) (lf 1144052852273938499) (lf 14295670941) (lf 14295670941)) (node (lf 16443220149) (lf 103358119960590) (lf 16443220149) (lf 16443220149)) (node (lf 14967038103) (lf 1062946276330831886) (lf 14967038103) (lf 14967038103)) (lf 8523833403)) (node (node (lf 121506572230797) (lf 131955757809750) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 1062937480976498720) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976408625308) (lf 8781650062872800903194) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 14167680482238421467232)) (node (node (lf 123708011454617) (lf 8412670146501176623132) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862469153) (lf 1071964470836232243) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040911075) (lf 8191237177614407335996) (lf 16040911075) (lf 16040911075)) (lf 3277089))) (node (node (node (lf 1188989885655072772) (lf 3285391) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 16040468655) (lf 1117024664016584800) (lf 16040468655) (lf 16040468655)) (node (lf 6375989263) (lf 8707709956493916209164) (lf 6375989263) (lf 6375989263)) (lf 958547)) (node (node (lf 7895918115861830975622) (lf 756691608480841758) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 135804584968206) (lf 1564839) (lf 1564839)) (node (lf 16711753881) (lf 120952453726222) (lf 16711753881) (lf 16711753881)) (lf 70926889492541)) (node (node (lf 34636831121435) (lf 1144052853481914492) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557187765) (lf 98418102501424) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 882793493264105504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141303956250849)) (node (node (lf 15302295724) (lf 9298194926834138529820) (lf 15302295724) (lf 15302295724)) (node (lf 141300197695649) (lf 130853897093200) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976939) (lf 8781713131959281877052) (lf 7449976939) (lf 7449976939)) (lf 3522869))) (node (node (node (lf 94568470151309) (lf 3416479) (lf 94568470151309) (lf 94568470151309)) (node (lf 132503030849705) (lf 1112477078286237708) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 8781641047976964751372) (lf 14295916691) (lf 14295916691)) (lf 8121131109)) (node (node (lf 85232590957989897477251082) (lf 837764098355052588) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 1112485875318915098) (lf 12953526453) (lf 12953526453)) (node (lf 14832853203) (lf 6936696432321592819738) (lf 14832853203) (lf 14832853203)) (lf 139104127525053)) (node (node (lf 122608365609119) (lf 6862945485923151052828) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 1071953476324278320) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321437) (lf 8781650066171335786528) (lf 15101321437) (lf 15101321437)) (lf 3416479)) (node (node (lf 12416589993) (lf 1117024660258488360) (lf 12416589993) (lf 12416589993)) (node (lf 11953940565910645915652) (lf 1071978764487606323) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792478765) (lf 999920069864292432) (lf 68726792478765) (lf 68726792478765)) (lf 3375425))) (node (node (node (lf 96767761850508) (lf 711654507528044572) (lf 96767761850508) (lf 96767761850508)) (node (lf 1466419) (lf 1112511163147206668) (lf 1466419) (lf 1466419)) (node (lf 1745093) (lf 1071941381091704846) (lf 1745093) (lf 1745093)) (lf 991351)) (node (node (lf 51129505521691) (lf 1135009370343440442) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685107355) (lf 846764698862321696) (lf 12685107355) (lf 12685107355)) (node (lf 68725718556701) (lf 8191201130125690634266) (lf 68725718556701) (lf 68725718556701)) (lf 140203773386943)) (node (node (lf 53328528777241) (lf 7379481341585722294300) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 999902479355985980) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 990888681219424304) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 12685025453) (lf 9298276000423524368428) (lf 12685025453) (lf 12685025453)) (node (lf 126457663258758) (lf 1071933684510212108) (lf 126457663258758) (lf 126457663258758)) (lf 8855504637150434525356) (lf 3342667)))) (node (node (node (node (lf 565253) (lf 3162463) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 9371954901322555981888) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738501) (lf 6936768482219049484300) (lf 14832738501) (lf 14832738501)) (lf 9372026984762365821102)) (node (node (lf 116560313417874) (lf 756690508969213980) (lf 116560313417874) (lf 116560313417874)) (node (lf 974911) (lf 107756703342606) (lf 974911) (lf 974911)) (node (lf 14430150809) (lf 103359462211598) (lf 14430150809) (lf 14430150809)) (lf 16980599003)) (node (node (lf 14832378013) (lf 131956428898400) (lf 14832378013) (lf 14832378013)) (node (lf 35738221912093) (lf 1071944680231256096) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 8117360113933724549152) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002361)) (node (node (lf 8265006124671624773784) (lf 9150548916650155622428) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268019740704) (lf 1153057307447263300) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6913040457) (lf 990895278289190972) (lf 6913040457) (lf 6913040457)) (lf 3375405))) (node (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1117024664285020260) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 8117450174931155845132) (lf 16040845519) (lf 16040845519)) (lf 2007267)) (node (node (lf 1261038684137005078) (lf 837756401773658142) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023591) (lf 135805524606990) (lf 2023591) (lf 2023591)) (node (lf 1117010369560772760) (lf 140746078945294) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 114852675792889672658419772)) (node (node (lf 52229017165839) (lf 8265006119719660945432) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665325) (lf 990890336124108848) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371950412022486253726) (lf 8781532972581023940640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506747171700960)) (node (node (lf 11745435815) (lf 7895981169550786134046) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 140749501890640) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 999906875724660804) (lf 16040960235) (lf 16040960235)) (lf 3473719))) (node (node (node (lf 112161730035853) (lf 3383707) (lf 112161730035853) (lf 112161730035853)) (node (lf 106114751766697) (lf 1112492471449255948) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 9445732841830971326476) (lf 1744981) (lf 1744981)) (lf 8389566517)) (node (node (lf 102814874558611) (lf 1135001673762045996) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526441) (lf 84667764465690) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 8707583863400931000346) (lf 16846151899) (lf 16846151899)) (lf 9445872513899808129212)) (node (node (lf 999887088878043286) (lf 8264898035527627112476) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4362592303) (lf 1153018270221000752) (lf 4362592303) (lf 4362592303)) (node (lf 15101321377) (lf 846773492338098224) (lf 15101321377) (lf 15101321377)) (lf 3178761)) (node (node (lf 12483674284) (lf 7084387488397454164012) (lf 12483674284) (lf 12483674284)) (node (lf 125358017413317) (lf 1153051258992459884) (lf 125358017413317) (lf 125358017413317)) (node (lf 1639378441399517228) (lf 1062971565098647632) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3547567))) (node (node (node (lf 1237139) (lf 131951864864796) (lf 1237139) (lf 1237139)) (node (lf 417811) (lf 1071955127001006092) (lf 417811) (lf 417811)) (node (lf 16443482325) (lf 882793492458504206) (lf 16443482325) (lf 16443482325)) (lf 2040055)) (node (node (lf 33537319477261) (lf 131954281414720) (lf 33537319477261) (lf 33537319477261)) (node (lf 16845889723) (lf 87966299349024) (lf 16845889723) (lf 16845889723)) (node (lf 12839492372788973043740) (lf 8117450182627737239578) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881518900173848766)) (node (node (lf 10625756967207516225564) (lf 1080966175619760156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 1153024867290284083) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1153018270220681264) (lf 7852630117) (lf 7852630117)) (lf 3375385)) (node (node (lf 1417357) (lf 1080987067548958766) (lf 1417357) (lf 1417357)) (node (lf 5436416069) (lf 6936669403027247153164) (lf 5436416069) (lf 5436416069)) (lf 1957999) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 12685025453) (lf 9298023803242437673012) (lf 12685025453) (lf 12685025453)) (node (lf 876623) (lf 8707556834106585333772) (lf 876623) (lf 876623)) (lf 13503516619794991923246)) (node (node (lf 14161240211) (lf 131954817695811) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136882) (lf 98416625664014) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1540295950055694358) (lf 1071944679626637326) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 13872528070710259515448)) (node (node (lf 88521223397517) (lf 131954818285640) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026797) (lf 990890335050367008) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 990876586591518746) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841345)) (node (node (lf 123705863954577) (lf 9298023790048298139676) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862583841) (lf 135802840023108) (lf 70922862583841) (lf 70922862583841)) (node (lf 15369789637) (lf 8707863098672456384560) (lf 15369789637) (lf 15369789637)) (lf 3277083))) (node (node (node (lf 319495) (lf 3309929) (lf 319495) (lf 319495)) (node (lf 61026049777679) (lf 1080987069293789256) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 8707655913298387664908) (lf 15906480269) (lf 15906480269)) (lf 141303419347121)) (node (node (lf 5838725143) (lf 963856091828633628) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 12013142030) (lf 1564857) (lf 1564857)) (node (lf 15101239497) (lf 1153024867290284046) (lf 15101239497) (lf 15101239497)) (lf 16846250171)) (node (node (lf 14832345229) (lf 1135032460087623780) (lf 14832345229) (lf 14832345229)) (node (lf 68723570810909) (lf 846775148047990832) (lf 68723570810909) (lf 68723570810909)) (node (lf 105784551419033653416149022) (lf 7231970441589584003104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358904033)) (node (node (lf 12148121769) (lf 9371954881531346681884) (lf 12148121769) (lf 12148121769)) (node (lf 106115557171377) (lf 122053777408080) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121000009) (lf 8191345264005464424508) (lf 8121000009) (lf 8121000009)) (lf 3178801))) (node (node (node (lf 1206988890263601156) (lf 3424633) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416605737) (lf 16576307214) (lf 35737416605737) (lf 35737416605737)) (node (lf 184724396580942) (lf 990868890010124300) (lf 184724396580942) (lf 184724396580942)) (lf 2056419)) (node (node (lf 1515673) (lf 131951999713310) (lf 1515673) (lf 1515673)) (node (lf 3825639465) (lf 140746078707726) (lf 3825639465) (lf 3825639465)) (node (lf 6241869907) (lf 1062971565098647566) (lf 6241869907) (lf 6241869907)) (lf 141304224719069)) (node (node (lf 52231030431759) (lf 8264852999531353325596) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472885) (lf 999895882286219312) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329681) (lf 1071944679627030560) (lf 70925010329681) (lf 70925010329681)) (lf 9482761497348356702400)) (node (node (lf 1035923583082487942) (lf 9371954882630858309662) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 680003) (lf 1062970465587003443) (lf 680003) (lf 680003)) (node (lf 16846282987) (lf 8707854102468317904964) (lf 16846282987) (lf 16846282987)) (lf 3440955))) (node (node (node (lf 81605370723245044522893318) (lf 86871082819614) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132504104607913) (lf 76971183071244) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916741) (lf 792718200033984526) (lf 14295916741) (lf 14295916741)) (lf 16712114357)) (node (node (lf 981871590655615122) (lf 1008905282241953844) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 1071941381091909658) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 8117360110635189665818) (lf 1810525) (lf 1810525)) (lf 115457138711704186634747966)) (node (node (lf 1318945) (lf 9297915703657241051164) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 103366106153020) (lf 8523341883) (lf 8523341883)) (node (lf 17248821409) (lf 9445579739234849751088) (lf 17248821409) (lf 17248821409)) (lf 3195149)) (node (node (lf 1417261) (lf 9371810775139363586092) (lf 1417261) (lf 1417261)) (node (lf 13893181575) (lf 792710503452491788) (lf 13893181575) (lf 13893181575)) (node (lf 139104396091621) (lf 1153052355081388112) (lf 139104396091621) (lf 139104396091621)) (lf 3293509)))) (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 130304812916909) (lf 8265006138411358617658) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695949) (lf 6936696424625011425292) (lf 1695949) (lf 1695949)) (lf 132507192058031)) (node (node (lf 14295670931) (lf 1135030259721961539) (lf 14295670931) (lf 14295670931)) (node (lf 1515701) (lf 96760446189582) (lf 1515701) (lf 1515701)) (node (lf 1761431) (lf 96762392346638) (lf 1761431) (lf 1761431)) (lf 2056315)) (node (node (lf 12684861595) (lf 131955623592020) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860085) (lf 1112511164489383968) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344028) (lf 8191345245313766752282) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889590849)) (node (node (lf 123708011454621) (lf 1080973872201269276) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567473) (lf 1112511166905303108) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547845) (lf 9445804919216218685488) (lf 16443547845) (lf 16443547845)) (lf 3490079))) (node (node (node (lf 1368199) (lf 3260781) (lf 1368199) (lf 1368199)) (node (lf 11142328850567594819598) (lf 1135039060915486792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747535) (lf 846753701128798220) (lf 7449747535) (lf 7449747535)) (lf 140753663541424)) (node (node (lf 10671546515) (lf 1116978479159509020) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 135804450734094) (lf 1564851) (lf 1564851)) (node (lf 16711950537) (lf 1062957271447273486) (lf 16711950537) (lf 16711950537)) (lf 70926889607261)) (node (node (lf 1302559) (lf 139654084034686) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 882802291974373424) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862815) (lf 8707709967489032486944) (lf 140202833862815) (lf 140202833862815)) (lf 141304224686305)) (node (node (lf 12081004712) (lf 9298185919634883772444) (lf 12081004712) (lf 12081004712)) (node (lf 141300197728417) (lf 129750358917200) (lf 141300197728417) (lf 141300197728417)) (node (lf 1621351947657871400) (lf 8707863105269526151228) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3375413))) (node (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369129474381414440) (lf 135799081385996) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102157552558725185994768402) (lf 1152998479011381260) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1859763)) (node (node (lf 50029859676187) (lf 1008898685172187176) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362543129) (lf 1112477079225761818) (lf 4362543129) (lf 4362543129)) (node (lf 6107586587) (lf 1153051255569743886) (lf 6107586587) (lf 6107586587)) (lf 139104664527069)) (node (node (lf 105014166282395) (lf 9297870667660967264284) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 1062946277069520944) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332555735073) (lf 8781641058972081029152) (lf 53332555735073) (lf 53332555735073)) (lf 3252619)) (node (node (lf 401449) (lf 1080987067146305576) (lf 401449) (lf 401449)) (node (lf 11953940565910847266882) (lf 1071977669606621276) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941613) (lf 9445732872617296904260) (lf 1941613) (lf 1941613)) (lf 3309885))) (node (node (node (lf 11812348044) (lf 109960827043907) (lf 11812348044) (lf 11812348044)) (node (lf 8855301943827497320616) (lf 990890333708189708) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443482325) (lf 990876586591076366) (lf 16443482325) (lf 16443482325)) (lf 16443547861)) (node (node (lf 1286173) (lf 1008908580776837178) (lf 1286173) (lf 1286173)) (node (lf 12819341499) (lf 792721503333777440) (lf 12819341499) (lf 12819341499)) (node (lf 68725987057749) (lf 7231970438291049119770) (lf 68725987057749) (lf 68725987057749)) (lf 141304358887615)) (node (node (lf 35736342749209) (lf 1080958479038251036) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 990895284127760444) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 8707746005082144538672) (lf 15772459235) (lf 15772459235)) (lf 3326221)) (node (node (lf 59927477723149) (lf 9371954890327439704108) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503908999) (lf 990868890009583628) (lf 15503908999) (lf 15503908999)) (node (lf 139104127590573) (lf 8781713149551467921500) (lf 139104127590573) (lf 139104127590573)) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (node (lf 15906218125) (lf 9298059838636526469184) (lf 15906218125) (lf 15906218125)) (node (lf 1925327) (lf 8191075021639542636556) (lf 1925327) (lf 1925327)) (lf 140203773452463)) (node (node (lf 98966516727954) (lf 131951597060120) (lf 98966516727954) (lf 98966516727954)) (node (lf 16443220149) (lf 103366105989134) (lf 16443220149) (lf 16443220149)) (node (lf 15101255893) (lf 1071953475719790606) (lf 15101255893) (lf 15101255893)) (lf 8255266875)) (node (node (lf 121508719730843) (lf 1135024763506229334) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977645) (lf 1112518861070893088) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826911) (lf 6936768493214165762080) (lf 1826911) (lf 1826911)) (lf 14167680482238421270592)) (node (node (lf 123708011454609) (lf 9150539909450900865052) (lf 123708011454609) (lf 123708011454609)) (node (lf 96718788228421268288241712) (lf 1071964475467087940) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911015) (lf 8707746011679214305340) (lf 16040911015) (lf 16040911015)) (lf 3326241))) (node (node (node (lf 1188989886728814596) (lf 3309935) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 131403519221927) (lf 1135039062526099552) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731087) (lf 8781496932788888633356) (lf 7449731087) (lf 7449731087)) (lf 111830139851395718072385586)) (node (node (lf 1253401) (lf 774706006990356510) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 129749620252686) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227720) (lf 122052099571726) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889361469)) (node (node (lf 52229017165851) (lf 7084252369413516525592) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 96765009854512) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194654) (lf 8117450185926272122912) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303956250817)) (node (node (lf 125356406571176) (lf 1117024659453181980) (lf 125356406571176) (lf 125356406571176)) (node (lf 141300197630113) (lf 130849870561360) (lf 141300197630113) (lf 141300197630113)) (node (lf 8255283307) (lf 9445795918614033694780) (lf 8255283307) (lf 8255283307)) (lf 3359031))) (node (node (node (lf 112160656195725) (lf 3441021) (lf 112160656195725) (lf 112160656195725)) (node (lf 106114751783057) (lf 806241099718197260) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698602707) (lf 9445723834631716569100) (lf 14698602707) (lf 14698602707)) (lf 8121131093)) (node (node (lf 85232590957988797898440714) (lf 864785696119324716) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 846775146571595802) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 7231844337501482516506) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345131228)) (node (node (lf 122606218076311) (lf 7379454319987958022172) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298010295745849426076) (lf 1112519961656279088) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490653) (lf 9445732852826087604256) (lf 141302345490653) (lf 141302345490653)) (lf 3514795)) (node (node (lf 101166882300070) (lf 6862999537914772619308) (lf 101166882300070) (lf 101166882300070)) (node (lf 125907840344261) (lf 1153057309192093790) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792429613) (lf 1062970465587003472) (lf 68726792429613) (lf 68726792429613)) (lf 3408193))) (node (node (node (lf 1204243) (lf 810733699330375708) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 1062947927746248716) (lf 434227) (lf 434227)) (node (lf 2007253) (lf 1153006175592333326) (lf 2007253) (lf 2007253)) (lf 1040503)) (node (node (lf 33537051025421) (lf 900825488254632000) (lf 33537051025421) (lf 33537051025421)) (node (lf 16845873339) (lf 1112492472791433248) (lf 16845873339) (lf 16845873339)) (node (lf 12839492374438441861204) (lf 8707709964190497603610) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881521099734106334)) (node (node (lf 53330676293661) (lf 9297969746852769595420) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 1062952873400696883) (lf 12819325087) (lf 12819325087)) (node (lf 7315693667) (lf 999895880608383024) (lf 7315693667) (lf 7315693667)) (lf 3260687)) (node (node (lf 11879686285) (lf 9372062976718496792620) (lf 11879686285) (lf 11879686285)) (node (lf 126458200178822) (lf 1152998479010840588) (lf 126458200178822) (lf 126458200178822)) (lf 9298240007368015970476) (lf 3178833)))) (node (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 1117024661869101120) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480325) (lf 7231916387398939181068) (lf 15906480325) (lf 15906480325)) (lf 9372022478413690945710)) (node (node (lf 116560313417880) (lf 774704907478728732) (lf 116560313417880) (lf 116560313417880)) (node (lf 974887) (lf 107764152565774) (lf 974887) (lf 974887)) (node (lf 15101255881) (lf 990895278289027086) (lf 15101255881) (lf 15101255881)) (lf 16980598971)) (node (node (lf 103914654638221) (lf 1117015862554853472) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 1112519960582537248) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364451415) (lf 8191147090228696973344) (lf 69825364451415) (lf 69825364451415)) (lf 141304359002337)) (node (node (lf 8265006124671624773776) (lf 9371909845535072895004) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421857) (lf 120958292295760) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040425) (lf 999902477678149692) (lf 6913040425) (lf 6913040425)) (lf 3440941))) (node (node (node (lf 122891) (lf 3506547) (lf 122891) (lf 122891)) (node (lf 1071961176731410598) (lf 1117024664419237990) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53331750412361) (lf 8191237151226128269324) (lf 53331750412361) (lf 53331750412361)) (lf 2007251)) (node (node (lf 10805780631) (lf 900806796556959774) (lf 10805780631) (lf 10805780631)) (node (lf 2023575) (lf 130849266098190) (lf 2023575) (lf 2023575)) (node (lf 1117015867253129368) (lf 999920069864292366) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 114852675792889672658288700)) (node (node (lf 17044242358287) (lf 1080987066072563736) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665309) (lf 990888683031461936) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 9445615759235775758368) (lf 1843297) (lf 1843297)) (lf 9482770506747171700928)) (node (node (lf 15503532199) (lf 8264916051025648255006) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 140746079264848) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726115) (lf 1062957271447371844) (lf 15906726115) (lf 15906726115)) (lf 3506487))) (node (node (node (lf 9961448981879698046982) (lf 3441023) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132503030833321) (lf 882782497342382092) (lf 132503030833321) (lf 132503030833321)) (node (lf 51132995625029) (lf 8781713105571002810380) (lf 51132995625029) (lf 51132995625029)) (lf 7852564565)) (node (node (lf 120409073885339) (lf 131953073455150) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526425) (lf 98416626106394) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 8781370839695903424538) (lf 14967070875) (lf 14967070875)) (lf 9335178535360133824700)) (node (node (lf 8191210140627843104918) (lf 8412471988117571960860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 1153057306105086000) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 8117414165925346115632) (lf 141302345490593) (lf 141302345490593)) (lf 3211529)) (node (node (lf 15704899756) (lf 9297996777246626889772) (lf 15704899756) (lf 15704899756)) (node (lf 125358554284229) (lf 1153052355081388083) (lf 125358554284229) (lf 125358554284229)) (node (lf 13429788191944845590572) (lf 1071978764487606352) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178821))) (node (node (node (lf 1269907) (lf 1144000075715338268) (lf 1269907) (lf 1269907)) (node (lf 1482931) (lf 1071933685114978316) (lf 1482931) (lf 1482931)) (node (lf 16443416773) (lf 87966299193358) (lf 16443416773) (lf 16443416773)) (lf 2089207)) (node (node (lf 51129505521677) (lf 1116998270368809024) (lf 51129505521677) (lf 51129505521677)) (node (lf 16845856923) (lf 98417028759584) (lf 16845856923) (lf 16845856923)) (node (lf 12839492374438441811996) (lf 8191237158922709663770) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9408965512754617893054)) (node (node (lf 10625756967207516209176) (lf 9150422815860589019164) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325151) (lf 1153024867290767420) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 8191345257408394657840) (lf 7315693637) (lf 7315693637)) (lf 3408153)) (node (node (lf 1941677) (lf 7084387492795500675124) (lf 1941677) (lf 1941677)) (node (lf 598085) (lf 7231817308207136849932) (lf 598085) (lf 598085)) (lf 69826438324271) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 11879686285) (lf 8265105214304626065460) (lf 11879686285) (lf 11879686285)) (node (lf 647179) (lf 8781343810401557757964) (lf 647179) (lf 647179)) (lf 13503584176538449985582)) (node (node (lf 12147957907) (lf 1135024762163740739) (lf 12147957907) (lf 12147957907)) (node (lf 1387172460663054386) (lf 87964353036302) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14967038163) (lf 1153009474127265806) (lf 14967038163) (lf 14967038163)) (lf 17249018101)) (node (node (lf 103914654638235) (lf 1117002668415320136) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026781) (lf 1112510064977739808) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053652125) (lf 999883785980477466) (lf 139103053652125) (lf 139103053652125)) (lf 70927023808609)) (node (node (lf 123708011454623) (lf 7896107269240841109532) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222010417) (lf 990899682174271556) (lf 35738222010417) (lf 35738222010417)) (node (lf 134706081079493) (lf 8781650074967428808752) (lf 134706081079493) (lf 134706081079493)) (lf 3326235))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (node (lf 61027123585039) (lf 1080989268317077576) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472097415308) (lf 8781442889593360089100) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140753663541484)) (node (node (lf 10268893331) (lf 1008892088102420508) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 16576544782) (lf 1515687) (lf 1515687)) (node (lf 16711852233) (lf 107757508788238) (lf 16711852233) (lf 16711852233)) (lf 16846119099)) (node (node (lf 14832607389) (lf 131956831551590) (lf 14832607389) (lf 14832607389)) (node (lf 68723570745373) (lf 846773494955343920) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664121374) (lf 846764696245076000) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358904001)) (node (node (lf 15369347241) (lf 8486529180390187106332) (lf 15369347241) (lf 15369347241)) (node (lf 106115557171361) (lf 135804584968272) (lf 106115557171361) (lf 106115557171361)) (node (lf 8120999977) (lf 8707854098070271393852) (lf 8120999977) (lf 8120999977)) (lf 3211569))) (node (node (node (lf 1206988891270258698) (lf 3449251) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369121227842879528) (lf 135805658841139) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 184724396580936) (lf 999876089399083020) (lf 184724396580936) (lf 184724396580936)) (lf 2056403)) (node (node (lf 12416458905) (lf 1134993977180651550) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 140749501890574) (lf 3825639449) (lf 3825639449)) (node (lf 8255152219) (lf 1071978764487606286) (lf 8255152219) (lf 8255152219)) (lf 141304224653533)) (node (node (lf 86441664369572614550798358) (lf 8412426952121298173980) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557073053) (lf 1112511165563125808) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332689952801) (lf 1153009474127659040) (lf 53332689952801) (lf 53332689952801)) (lf 3162371)) (node (node (lf 1384489) (lf 1144046257351671838) (lf 1384489) (lf 1384489)) (node (lf 811075) (lf 1062970470351863900) (lf 811075) (lf 811075)) (node (lf 1958123) (lf 8781641078763290329156) (lf 1958123) (lf 1958123)) (lf 3522875))) (node (node (node (lf 97317584773261) (lf 95667175841838) (lf 97317584773261) (lf 97317584773261)) (node (lf 132503030800529) (lf 98415686582284) (lf 132503030800529) (lf 132503030800529)) (node (lf 1745107) (lf 846761396367736846) (lf 1745107) (lf 1745107)) (lf 16980549861)) (node (node (lf 981886983952629915) (lf 131953476108340) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 1071955127940530202) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 8191147086930162090010) (lf 53332555817045) (lf 53332555817045)) (lf 115457138711704186634616894)) (node (node (lf 18144022470681) (lf 7084324429206577840156) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228243487) (lf 103362079621180) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564941984) (lf 882802289357127728) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244301)) (node (node (lf 33538393350157) (lf 1080973873275011116) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503909065) (lf 846753699786244108) (lf 15503909065) (lf 15503909065)) (node (lf 132507057823949) (lf 8707863122861712195676) (lf 132507057823949) (lf 132507057823949)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3539287) (lf 155659) (lf 155659)) (node (lf 130304007577741) (lf 9298023806540972556346) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794253) (lf 7231844329804901122060) (lf 1794253) (lf 1794253)) (lf 140203907735727)) (node (node (lf 12147990681) (lf 138554572243011) (lf 12147990681) (lf 12147990681)) (node (lf 16443187381) (lf 98418102239246) (lf 16443187381) (lf 16443187381)) (node (lf 14967038163) (lf 990888681219162126) (lf 14967038163) (lf 14967038163)) (lf 8523849851)) (node (node (lf 14832345243) (lf 1135023663994601556) (lf 14832345243) (lf 14832345243)) (node (lf 33539064438813) (lf 1062937480237834272) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811278492) (lf 8707854079378573721626) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889394241)) (node (node (lf 106113677861009) (lf 9150485866255372320796) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862567457) (lf 1062957276212330564) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008066820260036) (lf 882808886426894396) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178785))) (node (node (node (lf 4899151879) (lf 3309933) (lf 4899151879) (lf 4899151879)) (node (lf 11879702695) (lf 1080987070099095636) (lf 11879702695) (lf 11879702695)) (node (lf 5436465167) (lf 8117414146134136815628) (lf 5436465167) (lf 5436465167)) (lf 140753663525040)) (node (node (lf 10671546503) (lf 1134992877669023772) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 122052099334158) (lf 1466535) (lf 1466535)) (node (lf 15101141145) (lf 1071964470836232206) (lf 15101141145) (lf 15101141145)) (lf 68727732019293)) (node (node (lf 18144022454295) (lf 1135043455203901560) (lf 18144022454295) (lf 18144022454295)) (node (lf 95509714816837451367415836) (lf 1112496871911751728) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699579551) (lf 8781496943784004911136) (lf 140202699579551) (lf 140202699579551)) (lf 141304224686273)) (node (node (lf 15302230184) (lf 1080990364875931676) (lf 15302230184) (lf 15302230184)) (node (lf 106115288670369) (lf 135805524607056) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843396739112) (lf 8781650081564498575420) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3391797))) (node (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783081) (lf 806229005090111500) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 8191345237617185357836) (lf 14430150867) (lf 14430150867)) (lf 9224480056518695862450)) (node (node (lf 85231410240267290920763402) (lf 131952670801960) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120705081) (lf 792718200235491354) (lf 8120705081) (lf 8120705081)) (node (lf 8255135771) (lf 1153052355081388046) (lf 8255135771) (lf 8255135771)) (lf 139104664527037)) (node (node (lf 122606352326811) (lf 9371657643955939688476) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697964) (lf 1071953475719815216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313249) (lf 9445723845626832846880) (lf 70925010313249) (lf 70925010313249)) (lf 3318163)) (node (node (lf 466985) (lf 1080989266169593896) (lf 466985) (lf 466985)) (node (lf 11953868501719538221060) (lf 1153057309057876060) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68726792478821) (lf 8781713136357328388164) (lf 68726792478821) (lf 68726792478821)) (lf 3326269))) (node (node (node (lf 96767761850508) (lf 16107307019) (lf 96767761850508) (lf 96767761850508)) (node (lf 8855234388183685070992) (lf 1112510063635562508) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1810645) (lf 999883785980035086) (lf 1810645) (lf 1810645)) (lf 16443547829)) (node (node (lf 18143888236557) (lf 1026922979286351930) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 846764694902824992) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555767837) (lf 846761397710192666) (lf 53332555767837) (lf 53332555767837)) (lf 141304358756543)) (node (node (lf 53328528793625) (lf 9150359765465805717532) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 1112510066856788028) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 8781532981377116962864) (lf 15772475619) (lf 15772475619)) (lf 3162383)) (node (node (lf 1351139265865973805) (lf 1080989266438029356) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 126458200178888) (lf 999876089398542348) (lf 126458200178888) (lf 126458200178888)) (lf 9298240007368016167116) (lf 3260747)))) (node (node (node (node (lf 1196166) (lf 3277149) (lf 1196166) (lf 1196166)) (node (lf 130304812884109) (lf 1080987068756918336) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925339) (lf 8707583855704349605900) (lf 1925339) (lf 1925339)) (lf 9372026984762366017742)) (node (node (lf 116558702772370) (lf 1134990678645768216) (lf 116558702772370) (lf 116558702772370)) (node (lf 2007221) (lf 103362079457294) (lf 2007221) (lf 2007221)) (node (lf 14430150857) (lf 1153018270220419086) (lf 14430150857) (lf 14430150857)) (lf 17114833147)) (node (node (lf 10805813389) (lf 1144031962760986710) (lf 10805813389) (lf 10805813389)) (node (lf 35738221977629) (lf 1071944679626792992) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 7231916398394055458848) (lf 69825498701911) (lf 69825498701911)) (lf 14167680482238152835136)) (node (node (lf 7084274890716363292816) (lf 8265105201110486532124) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96718788228421268288241696) (lf 1112519962998456388) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720846502) (lf 8781532987974186729532) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391779))) (node (node (node (lf 1188989886728962054) (lf 3482023) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 131404458762415) (lf 1144046261780856928) (lf 131404458762415) (lf 131404458762415)) (node (lf 1827023) (lf 9445579719443640451084) (lf 1827023) (lf 1827023)) (lf 2023669)) (node (node (lf 2214797335) (lf 783713206245113886) (lf 2214797335) (lf 2214797335)) (node (lf 2023615) (lf 129754385448974) (lf 2023615) (lf 2023615)) (node (lf 1008923978503880856) (lf 129749620490254) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 68727329366109)) (node (node (lf 18144022421519) (lf 8264843990133075312664) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 135801497845808) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 8191237162221244547104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141303956119745)) (node (node (lf 3154452519) (lf 1135039057962696732) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 135805658841168) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449960547) (lf 9445804925813288452156) (lf 7449960547) (lf 7449960547)) (lf 3408183))) (node (node (node (lf 112161729937549) (lf 3539325) (lf 112161729937549) (lf 112161729937549)) (node (lf 132504104607919) (lf 1112485874379390988) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569875) (lf 8707863078881247084556) (lf 14698569875) (lf 14698569875)) (lf 8121131061)) (node (node (lf 85232590957989897410068490) (lf 1008900884195442732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 882803943590625306) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 720660608143589402) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345131196)) (node (node (lf 122608365592731) (lf 7822176177757792567324) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808193998979228) (lf 1153018270220443696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212065) (lf 8781713116566119088160) (lf 123710025212065) (lf 123710025212065)) (lf 3547567)) (node (node (lf 12550791341) (lf 7084360466799689891884) (lf 12550791341) (lf 12550791341)) (node (lf 125908377247941) (lf 1071986461069115443) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399517284) (lf 1071977664975962192) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440961))) (node (node (node (lf 1812127763) (lf 864776894858919964) (lf 1812127763) (lf 1812127763)) (node (lf 483379) (lf 1112518859728715788) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 792721498568917006) (lf 134705007206597) (lf 134705007206597)) (lf 974951)) (node (node (lf 51129237069837) (lf 1008911879311720512) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393243) (lf 882803943993278496) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839366271999406669852) (lf 9445579727140221845530) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099734106302)) (node (node (lf 53330676293657) (lf 7379535384781250838556) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 1062952874139287612) (lf 17114325179) (lf 17114325179)) (node (lf 6778806341) (lf 1062946276331094064) (lf 6778806341) (lf 6778806341)) (lf 3293455)) (node (node (lf 15906250925) (lf 9372080991117006307372) (lf 15906250925) (lf 15906250925)) (node (lf 1646665) (lf 5903651734897633214476) (lf 1646665) (lf 1646665)) (lf 9298226494919463764140) (lf 3211601)))) (node (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 34637904994319) (lf 1135039060378615872) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758931085) (lf 792710505600253964) (lf 13758931085) (lf 13758931085)) (lf 141303419363565)) (node (node (lf 2080579607) (lf 810733704497758236) (lf 2080579607) (lf 2080579607)) (node (lf 974871) (lf 107760126033934) (lf 974871) (lf 974871)) (node (lf 16711950551) (lf 999902477677985806) (lf 16711950551) (lf 16711950551)) (lf 17114816747)) (node (node (lf 121506840682637) (lf 1135030261064368224) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311901) (lf 1153019921635999776) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451359) (lf 8707655924293503942688) (lf 69825364451359) (lf 69825364451359)) (lf 141304359002305)) (node (node (lf 8265006124671624741008) (lf 8412724189696705167388) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 135804450734160) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121016393) (lf 1062952873400860732) (lf 8121016393) (lf 8121016393)) (lf 3359023))) (node (node (node (lf 221195) (lf 3539315) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1135043461646352504) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076936) (lf 8707745985290935238668) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2007219)) (node (node (lf 1253527) (lf 963857191340261406) (lf 1253527) (lf 1253527)) (node (lf 9076653869361316282518) (lf 130853897093134) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867118911640) (lf 1062970465587003406) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139105067180253)) (node (node (lf 34636696870927) (lf 6198817663272125448220) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 1112510066051481648) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 990879885126402080) (lf 53332690051153) (lf 53332690051153)) (lf 9482770506747171569856)) (node (node (lf 11745419399) (lf 9371720695450234617886) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933327044768) (lf 140754065293392) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846266603) (lf 1071964470836330564) (lf 16846266603) (lf 16846266603)) (lf 3522871))) (node (node (node (lf 9961593097067773902854) (lf 3539327) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751766673) (lf 882803942651101196) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327672045637) (lf 9445795892225754628108) (lf 64327672045637) (lf 64327672045637)) (lf 7852433461)) (node (node (lf 102815008776339) (lf 837768496401563700) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 135800021450778) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 6936768489915630878746) (lf 14698569883) (lf 14698569883)) (lf 9445872510601273245884)) (node (node (lf 999903581619609754) (lf 8486258964412544385052) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523358271) (lf 882808893070671932) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 8191201142220318539824) (lf 17248821469) (lf 17248821469)) (lf 3227913)) (node (node (lf 128655344124076) (lf 1080969475228434476) (lf 128655344124076) (lf 128655344124076)) (node (lf 125358554316997) (lf 1153057310265835630) (lf 125358554316997) (lf 125358554316997)) (node (lf 1639378441399468076) (lf 1153043558988234832) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3195205))) (node (node (node (lf 1728659) (lf 131951999082526) (lf 1728659) (lf 1728659)) (node (lf 1532083) (lf 1112519959240359948) (lf 1532083) (lf 1532083)) (node (lf 1540295950055694418) (lf 990879885126008846) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 2023655)) (node (node (lf 51131384602653) (lf 1135012668878323776) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029082) (lf 87968916832288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 8707745992987516633114) (lf 139103053766869) (lf 139103053766869)) (lf 2105473)) (node (node (lf 88521357631633) (lf 9297996768450533867548) (lf 88521357631633) (lf 88521357631633)) (node (lf 1581121) (lf 107757508788275) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 8707854091473201627184) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 12684992653) (lf 8264979113515059462196) (lf 12684992653) (lf 12684992653)) (node (lf 663625) (lf 693631313797922828) (lf 663625) (lf 663625)) (lf 61029808201775) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p31914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc3c94ef7909e204a77ac5c70c353bce237850a9de3073401a4eef8b8e1062776c1fb03593bae26885369dd3134437585550a6d3b9e2e381dc9dcb19a436b4ee381fe13e2770c3ff088d3b7e03e86de9dbb00644174edb8b8e078a76cc07d1d9f13740724eb980320112759c24d18eb1ea43fe482f880a0f5a3c0c6810cfa14ea2d6c40f081a10f6340867d0a610bee2d683d082ff010c3b18765109a213c3c0875d01a2002c01a40c7885e0bec0bf843d0836031c2a88cc2818f20bc21e841b02fe10bc29e840f081a2aac63f8aad0916100463a8533005a00ac0a982bf018e11cc25b4c75881a31d2417c43d083605fc215842f197910f60bf8eb3085a10bc202843d0a7a104475c8041084e3b3c6568019105e07940f581dd0466322a417c40f008a1dac40f882f0bb61aac35986ef19313ae6654842317d1321e03f8458887b0bec2178cb082ff0bec215843d085a10bc2a5854d1d7214f40bf4c75880238e20bfc41f081e10345fa8ccf1992321c24584010a6614c41f7814f0c1631d448280f702fe263276bc01900693b5617980e68f0b20cc3c246ef88de049c28642fb8dde0bea769c48b0a610bee17d848b05f610b4217853d081e103429886eb1da6107c5f94ed3885a10bc6574ed18dd614da377c2fb1d6610b4217853d0dde103c206848b0a621bac767ccaf08363302377c041085a10bc29e840f081a13942a684270916100429883ef07e219f437586ef038600ac6428abf057e031c765c68909793aee0fc81ae9d6b08cc0ee4e89904e20bc426881f0f021dac74443d79d7a011217dceb3085610f4216842f080e10142018eb5083e106c75d82fb002a007c2008cc5197a2fbc66380191d82327c1eb8ecb01da030c766c473012d3b2e021876b0eda207c3e8882f1032175c27d8a238ae6116c1ee43d7883e2fbc00c841b197a13b427880430eca213c3ae8035038e07346488623040a288c1eb81ae9d831ae47604ec981863b1e2398ec580fa025a761c0c308e6046404b4ec183da04042ed8df9008d0bee23982fa9d7f0e8c1d982be9d7b37e42ed42fb8a7a0bec663472983d6388217dc40d08020fc424684890d020fcc20f85930b2a0bec374c281002d0bee208840d0dd23af43448687057e193c17d823b0c350bee208840f0e520bec3544ebd897e031c15f83a30e86188c71e806d1922073446546e98dd21bb432782bf0d0e031c25f4ebb885610bc75d854d19013aee20d8cbc9c4300640e68e208c1f1d14307873e9d6710ac217841d19563aec2458eb29d77108420e842f19523ae6217854b19611ea640f87a89d6f1bac39d4eb5885610bc6554eb3883a10b4217853d081e103429886eb195d3a0600e8e809d63109402d4e8588363a12709c4211c253abe2a684469d5b207c4174539883e016a29ac539082614d2755c415082e14ca3d6c67d06ee1eb237cc67d0df13aa617181d49d4f1dbc426875a9d4b302c07b8d1a9d47155c28747f38fe6102a750c7df0fed3a7e00e8e9d808a110474dc76d0fa21ffa74cc8410ebd3a5e22d85089053213c41447b58f6a0a12393c3710e4e0efa74ac0fd19c90bae13b82ea9d270aa4152815890b3216c42c468b8cf60b8c3454e91899605040684e8f856a0efa746c18d07793a2e73f80449d13010c00280d09d0f1dc43efc84f0fbd3a1623583d89d0737f43b14e8180860f3c73fc76d0fa21f9a73ec81b109a1fd23ecc7d90fb6215a3d8c8470f611f0642d87c09cf7030c04b4e79814a11242414e778cf61a2a72cc67b1cb139d624585329ce7118c3274e718cf60b8c72c47b386f618623abc7570f650a1613a82849cdf19f434b86f49007214c40147538ea61f0c1744e6d8fae211642388449cd7199c36c4e6986fa05620afc46f0135056e0ad82b502bd399e3b28e65909e1e42731c66b0d2e1b62730c7570fb1397e2b5858e9cbb19ec33282d90d15396e3bd80ba8fab1ebc3be47b58faa1ebe42987ae8f5b1a8c37c42c5858a09d40e587ad050d1d663ac87b50541380e05d82a11c061dea72cc6610d15395e32482be8eff19f41bd86f90df6192411a82be8eab1d543bf4e5584fe19f4351864e9ca71a44174c27705d1201e42d88069ca31a5c37b4e4f8b820772726c5610186046c0d046df89ae039236dc6df0c721b6a725c6690db90e6e1ad839b07830a8470187d2877b0f0415283bc947f287451f87051481392608d8e4788f2142a722c14f1c8701f40724e41823e015271fc66d0b1d38f617081d49c77045c02a43b187620e8415f4e3989160fc2412ce190afa16b63f285ad0e9f1d3c4124e37842a109402b4e35905638ce42087e09c630b6c0ea8e2f85660ee2242c679090938b6211812500a938ae3d088470f7138a620f80569c4f0b6c170819e9c4b081c02b4e23838215ac2cb4e21808a387e1238e1d8eca213c3d34e1b839a091a70cc3c30afa006c1e8474d808a1d9c3a687e107a1385e3b48e159066205a709c5c10831384610185f29c1f13643274e0d85de05340714e0b852e1b62704c22300c1381e26e8418808b00ec0224061807a0182702c85310711eb615087ad1c07216c3da4e018ec637fe426876e9bfb21343c04dfb8f06213c3b84df9905e207c3b541bd8cfe06f415f4df786ee1a8c17f4df5883e0f6a6f9ca3d0b3a274a6f8c1bd0b2d37be16183030729) (ReplayFast.packedGroup 6 0x3e4e6fe84c90f720f1c00883c501aa18d43e382e89c731d8c6ff8d9f1b4216cc3af8d9b00762d945b481e51cf20084030821903ba076c3528e391b3a130c0a087b919de0f0c06d82f91b1e1bf400b802b005a0afc1d781d3035e06b4136858d05b2189c36e873e9c73122c755483d8032010a3afcc9b107a1d7c202811b1b3e10cc6ce855709a239246c7801d008a1dac75685db0d563a8c20d8e389f2307ac75c4f3b83ca3ad2060c0bd01820afa78cc43907e13ba601080608ebf1d7c64d47d98fb21af23afc83d1d721d7c768c12d1d231d8c740cdff1cf3008402f4e398bb215f46c7475f8ac21d7a6f7c4790836392423b83df09a613542c2864e8ebf20f43af823f02360104036819d06fe3d7a430c0450002018228fc7631bfe1dac41a803b0b66088c427806100c6147c00687b890b7050440d88538016017a427c5b30446181a426ce191b1d211e01087631bfe018241fc437107d21066fb8536907f134473a483d9b3e07940f58d5b0ebe3ad46d0843519350bee1e182fa907700ec740474d803a1d3241cc3c31e7520961fe8824906f10ec768482388763c6240fc6791cf1206e01f8e908d0b10dc71c43cf87860f3a1e9c3c307a50f361e183cc87a30f0c1e8447f8cf211fa240c679090119ce3398684890719e424146e78cea1b9a372c6750dc9035e01f80d6819f00fc06740d5807e0352069c03f01a5034601f80d080c700f4031428784ea0a1a02ec03d00b9019601e806480bf00f402f47eb86b237ba021c03b0085011e01d8046809300ec02447db88763ba23e3c7db0f8d1f4642387ea8f33211c3cc47518fa21d423e7c7d10f9d1e1e3e887868ef31f443bc47bd909e1ef2009c84f00252036411880c900b208c40241a3906e068a400c85310711d2642987488f87214c3e1479f90b61e7a3c4c85b0f111fc640f88608f9b207c3e6474b90821d2a3dcc84d0f711d1e42687468fdf213440d4635907e18d23f6c83d0c691fae41d8634889b2004226440b8fde102a3f4c7ed08151ef63f5840a8f771fc420547b98fd2102a150c7bd05411ede3dd82a08f331ee415047978f6e0a820d1c79903451d263cb81a280271d2400947518ea2004a3a5c74b00251d1e3a380129ee30f0c1fe857d00363dc2728c67d1ca1388e33f8e229c330ff470c46f58cfa1bd237ec67d0df91bde33e86f68df719f437d4df18cfe37c22cbc67f0b2d39060fe8e4e8ebf356c3af8e409067116c285481d906620727c7c59503891dbe0f881dc8ebf326c3b780ed16d22d943af8f8d80fa1b7c0a6814b1f17005c0168f89857e030414680949f0f1f7c3ae4f7f83e206ba23bc41b08ee38ae2c683de8fc31584723475f9936356c3b78d9f0ebe33ba3c1c43908311d9626a8e2a8ebf1584061846f1f02363c1e18019004203b401d809700ea1d7c1fb84b7091636740a084cb00be1dc442787650f061fac02280d70816079417385b103c11d7e1e18f3b07860064010803b03ca3ad46d085b31efe21043af87e11dae0f447c2c1c71f0715cc0d74f8188023a127bfc7730fda017c066840a8edf046c3b74e478836391a3b7cf7f19de00ec010801900861d8c426876f00be04b476f4f7f8076008400c80430ec621343b7805f025a05046ce84d10aae3df621b8e749ef71034209850a906b207c41a4f3d88363cf27bcc6e30c0d3dde34e81e09eeb00f43ae87710066017c05a812d03313dce2d986069c8330b40338e408f430a843dc88470f4208aa7b8c3d11c6a17623b0c7d10ec13dbe08486de9edb08640ee4eb58b8e3ad27b5c6b909f1381615086351c0a1eda732c3b705a60b7404a4e2b89a6193a678ccf101f638aa678cc1101ea335a3dfc2a10fb61efa617c84f0f0530362e481e2902739944094bfb99e230345fd80f3185d33c67b580ef01fa33c27b5cd2901ee334a7b4c1cd006d3d9e3ae8f65909e1d927b1c3930d6223fa6fbc27f1bed205e40b88330fc534366868c4f01f2300a686c0f502023432350c6a10df13d8635c85da9ebf00640e680451c3a09320bfc01902fd3d7670e824885ff09fc1ba82fe9eb73d6c07d80f101fe30027adcf5b020203e45fb4f5b982603d466c4f59822605627abc54f09f13d5613f82fe99871acc35c8cc29ea70e2c1244f518b96193a7a7c0f71db233ba779c55709a23bca7a6c2191db53d2e0fd8e289e9308647874f4783f607823d5c7d10f553d160808dd49e87113c3274f418aa63bca344c6890e7d20e641c86348f1b208c3c64e2b81e22ffa116c2a11c5608b279fcf350c9d3cf623c83de9e7700742be874c9e7313dc01ccef70fed00de01c8001006d3cde05a819e9de30084778480b908e202a79ac5c908313cce2e58f318b92193a797c423024a3bea751c4d11d453cb63ff87958fa21e52795c4191e5317142e1864e9e4f0ffc7784f25871605ea791c46f0a113c860e381b09c83108c7204f1f816a025a78ec2e703c13b462ae8ed09e370b9c0ef4f198de614da78bc63b0c8a1b7278ac6eb0c35392620d8e489e2713447774f11816a00c2787c5c71e1b07ec0ee47c9909e1f22785c2dd076d3c262a084f89e0f0a3404c4f059d7e067a70dc2191c353c0e1418eec9e03116c27d4eff89ba03aa744c1fb03b51f2e41987ca8edb1f443b64407880e100c0778e889dfb03b477dc1fb00b53be6237809c8f27)) (q (ReplayFast.packedGroup 6 0x5c270802d00561d7c0a68f889fe3008400c80dd028a10842b08ff11ab607347c38f971dae116c3ad850b1bfe13440308ff3886636727f8c561028a1084010801901ba2d945b482091fce3f246d084351f2e3ba43b98e991fdf00d47f6c1c7035d3f9e21085890b063f9a7f5c4df0c9d3fa6366876508313f9e3b2850f0a161afc7394fc98b7608247e44fe58282017a7f1c41d0b163f327f0c58b1e793f5e1ed83d91fae10627efc4db0c9d3f7678e80d49fb71b1c2f74fd98b160f6a06ec11701b93f5e26d858108e103760a281fd01b93ee61bf819e9f43162c1ef40dd985a3f5c64d814500323e840768049087217043b18dff1eca00847dc84331b3a156c2458e410432078402e812d01b93f5e7eb8c2c8dfb1a5c37e4fd79b4205147d080ed003201243b18dff19363f5621a8fd39f2e3ba27e8c3770d461bf27e7c56b0b2d3f3623983de9f9318842f94fa1822e3e8273dc4351cf53e1e0e683fd006a3e1c1e74fa19f42326a238c46508e2193a7d0cc2d1f923e827e5c4c901a93f260a285bb03ca03b441e80210ec637fc720821903c23cdc02e8429086604b46ce855b09160376299853501ba37da7e3c4c309ed3f1624980b29f871db40214fb1891a02ca7d0c145185a03b46d084351e6e3e5e10c8e409e9f0dcc7aa4f37908e20f241bcf65008505166cf8145185a3ec42028f4f106e3eec7cb48379e9e3ec40a28c2d193610cc6ce84351b4200847d08d9b080a367c0f28f37081e104420f81dd1b1e08642be8fc30fca1f747568dff0bae0174358812d106d3f0e6cf8145185a3d3c79b841f10993f0637585309f7f1a9c17f4fbd857e02be05680af002d3eee20f8efa9f6b37fc02f4fb38f0a1dd402f4fb19936051461681fb1f6210447d98d9f1f6a3ee601087711eda01827dbc7711f6b1f7c70c4837906e368a75ac1f51d693ec60a28fb118593ece0a28c2d1b1e107c7d8cf4f1df53ebe21d8e069f5b11cc1ec4fab843201827d4cdfb00c93e9e35885da9f4b122c1f74fa3823e3bea7d0c145185a3e7e08f84231df53e767c383d09f3707ec0294f9983ea014a7cbcf711b1d3e5620f80549f1707d47144f4f828a045c6164f3783ca016a73dc0211c111d7e0818e42828b051464d451f85f23e220dcc4c30fe505163af8d9b1b3e05142018435086636846ce8659037204b40a78cef01ee011c3b183c79bfe37f406980d105ce002c7a6805c837310d46d084331b3a19640dc804701da3d3a0dcc405086a36842198d9d0372356c32c80410ed61d9c7568e990bb61ac46d1855d0a3d06e632c81b90bb620c43b68eb883731ac41e3855d1b4505166cf81450cb206e473d8eb89da308643b74e7b825a1d7c6cd87631bfe37f4031805f0432007c76d82e710be33bc07b88778992034a42fc07d002d06e66cf81450cb206e475c46a58f8e217a32cc1eb1e76356a0dcc75f1b36367c3b387691d3238540dc8d5b03d6196407680f71e9e33bc6ce807d098621dc352853d09ea39d622d8e7a8d4b1a946ad4e6188b6025a71cc5930ae119666cf81b91ab607ac3b48e150ed63ab43af8d9b0cb214f443b88818bb621fe20484f890ef19646cf875f1cea366a427c1031d891a96020851f80da006428f465983721d9c74c80190cb10f062c2858d0c9d0e5e1e083968cb3367c6ad81eb008201b428fc0211ebe07341bf8f37006106e60a2875f1b36367c01d8f3b037216c4119876e878f1aac3588da3076a188c1ccc6eb0e8106e611f876b1d5a1db40b28b6316ce17642ed86590d621abc6d183b50c4606e43f983c7078a21fc440863506ba39841cc41b98982130c41b8d9c828b1d7c6cd8145037203dc677814d029601f40768b6516d23e2a23ec02d002d06e6768883c828b367c6d085b30ebe366c01d8b6316ce05146ad81eb044606e402280470002001c07680611e9e1dc46ce84c30f7906e611181eb0b661dac3b1851f1d5a1ea441a8dff0bb6091c124884f0c0a018403186b10d5e06e41ae82cb0dce009c113c79910b905166cf8da10ebe366c11386a5028a20f407b8cef1d72390c20b807d01c62d945b481e505f2077400b822f01820254146802b057d051611f85b3007605945b28b6316ce2da43b587631d5a38e42ec85db0ae6196435886af1b460ed42ae8d9d09861ee41e183c7078a363c31a8e61028a03dc677807d1c86038c20784170d4e137c1ef83db08fa193c2b8887387d6005a0a2c87310ee05141cc4e398ed620d42d98f950432181c2ad8d9d0dc638e27cac1e50ec600ec0ee81db082e0b9c7218cef01ee3e4e6fe84c901aa00443dc46a581da20f46cf8da10b661d7c6cd876b1d5a1a942ed8e758d6238e62b28da28d4b07943b18dff031606340108061043209c42b28626844f1d7c6cd8d9f044e1a945b28b69107a03dc677807d01c6005c17c802b005a0afc06083af03351a966d085b30ed61d8c3b38ead1d321a942ec85db0d62368c1da819b016a006401080310b5200ca43ec5910dc21802352cdff03ca0084030821903ba105c35280f710f3390c67746a583ca00846ff80610432076c0ee86a5082e105473c8da10b6600ec73a8d9d098605043dc8cef10f20be428d86fd10f9089e076883d1b42367c2d9875f1b361dac3b18ead1c7217642ed86590d5e37fc0768d9b00762d8c5b3802100c2089c7c9810319dd) (ReplayFast.packedGroup 6 0x326c09890931b3613248328d8f086e0f0c01e8b6516d2122c05c847508ce356c1f787a1086e3ca42c98fdf0831356e22d84c900420374693801b07ee129425383cf0fc642647c38e15086a356c27b84fb1b42153c3558da30c463ada3d0cda1086a39e43b88c2f0f7a034c2d8907f1e3902e664d90651b1e03748498d9b0f421a14016848b09920ff484c8435017208fc0e68071119638f475484ba8f43132406e8d270262008400d83f7213210d405c81cd006a1d743ad87df1bfe423c02e40b99b42037469381310042006c6ad80b900ba1dc43ef8e1907a2367c2b98fc88173037469381310042006c5b18b67211e1f743f38dfd0ec203440698033006a01dc1b080b903961e8284dce5d0971423e70c908ea133132406e8d2702620f0c01e83e11cf21dc461787bd01a6425e2d8909585ce3d1a849c3e11e8313440928f40a12306ac29c50638216418a832c47320c93cae21c8f2aa11f3e5c6cf508d8446018a704c4351c113f1e40b8fc6a1171ac42a784fca0ff0f842d9907ea11315bc1fa50878a1e142c33486990c9d1a8e3a887e707a10dde35183770ded42160968e78a1070dd4074508180aa41a6834805aa0ff080c6cf507d841e015a83dc12d02f141e62e58470a0ef113c1f75075805a161e2cb83ee8b0316042c3864ea0e73f1c81c8779103141c62e58418a0df04b4031506d8c0a41ae41a8776a0d307d40385067826239e2832c40107b1418e20f906183ea016a82fc5530a11417621085f2a0b716cc2ec505989a2384a82bc4310f714156234901aa0a7154c285505188b63f1e2a18fc6a097043c783c07d01d130b67b2883c8923124422c43e187c2326a3e3ce191b3d18d63e38634909b04d426580d0900b03147834803891a0afa267c40f09c2137c266c3c107bd118626684cf08c220143f6444988921204230880310110f8606e8d27185a00841f08d9b01fa20f43b18dff207236743b38e331d3221345b28b692096414421b848b0d0a0fbc00a802d00563f646c783c320a6055c15f80c507fa20ec22d8f06a0a7122c21b84dd01d614cc29d855906ee1a8c37b86151c814146010801907ee00d40e384011b1e0f440e685731ab6413e10481aea09703746938c2d00420f846cd80fd107a1d8c6ff8dfd19de132409880d31cf20174173904aa06300cc01a80b9036e1efa426cc2d01ba349c1f08d9b01fa20f43b1904f0ece38cc6ff8c2d01ba349c1f08d9b01fa367c8188b6516d2008481c8d9d086e122c34283ef002a00b4015884d08e60f742b5905102ae0afc062809905b212ea828c4dd206e03ac29d83771caa0afc33780c50131413e6fe8dff185a037469383e11b3603f467784c90262034c06882e70016017c02e904b886a086476d8da0a07713240988fb301a13ebe7948fae9fff031405f82be87c3037481d842107c203b46168d2701de33bc26b807d0dbe03a41ba846f0a16154c0b080bf012d0f86616904b1b1e40ec1f0801d01ba349c02187631bfa37fc2108fff003e002c3428d9d086604ec40d806319de086426b90011b42088c7f98d5aa09b04b402f504b87c23a12824d039208f05e4821c7930ee940ee6168d9f208640ea822c10f1d89410e00e80dd1a4e2d945b4903f08de010c07680ef19de135c03e8e4301d2026c04b801706ea0a3405f9041805a0afa81fc767207b38cc70c5039886640e281dc3e11d0a363a81cc13b00bd40de2438458a06b017c700804287c330b401083e0a0671084366847b0a2119662dd8fae87c310046c7801d206a19646cf842107ee03746938b6516d240dc02180ef19de135c03e8e43025a40e402f87710fbe0f3c1e8845b0ae6144436686bf0b82384c1f083e308b240ca81cc429086a10642dd8da0a06f1d8c6ff8ffea06b19646cf80ed0802363c00e80430ec637fc0108ffea00b3e5c0314fff884240147ff50338ae2193a32cc0dd1a4e40c40778cef00fa196443cc01f002d196681880ed0802363c1fb801d0afa20e41e886590fba36846ff843510f140c61fb8401205a363a817c021006540b600e857d1cff39fc021487981ba349c802805f025a04c443c502b8b8e3eba814c1dd03c2409e0dd8e6186e608f20a2c54109e903760a280dd1cc2109402d814504063982812c4250406016a811c22f03b94086219814100c5407e04a8671012d40762b1850e9cff39fc1e8501b8b7e40662de864ea02f1db43f950158b7e16f423850138b4a258a808c57307a1403e20e8418a01b122422c500b89c20bf40744ff188663ba2730cc9b185a3fc4730500983ee17ca730c1451fb2363c1fe8e609fb310747ec500789560682802c4d109ae36746778fe588663f92801c489190d3ffe7ff8da1200316ec3c14fff886a3ff67cb80609ff707f40d74ff989aa135c7aa4ff79d723d9c76b4ff584323fce2e081f703b93fc61fb8c2d0802363c64d8e61803203740108ff11b36030c7fa8e611ab607347c38ed708b61d7404b8f651fee07940224e619cc236841e1801901ba05141048fc9081e3fdc04b845b10760f3c07b87dd19de37fc3af812d029e3fcc73c4ff7804201f40d78cef038e03dc76b8f379ece20f2730c021003203740a284351f2e3cdc03080f70ee233bc3ef807d1cc20f3a7fac0c301ba05145b28b690ae616242c183d10fce1db402180f719de01f404b84670c9e))) (q (q (ReplayFast.packedGroup 6 0x7f40f0518387f2215c894518185ce1aac1aa517f871609328bec4c901e603428bdc0ff0a86130c7b5517980360fec1e75177803a0f3a2f0c421082e1784288517583d60112419c0ed106520be0f5882ea2e70f3c40b84f4a2e303f47e1c4f91f8620628b7c4dd091e45b60428458a2d7100434251699d06010a8b3c1e500ad43d607e90f5008d45962108df8a2c70b1c05d5161859219ca8afd11b02c1457600c88aca08300ac820515b883e0f62854c1132151456615c81d4a2af216c3b1515589a210dc298515387f6008421787630ece37fc74c806100be00d489d809f06ce45460db914f85a2380a847c0f510b522b6010842f211e00ca3fdc7fb088122a6010842f1cf23a9c89d444981de201a052c0a508910b7616e83ba913722b445485a7113545361fd8440a29710bc8a4c3f90885451e2178440a28b050473c5143824e0272281c5030cd21b528a0c52d06fa1bea89fc4230252016a4eec209217d276e01090810069057e13e828102bd27560908352815702ac4f189d906062772055c0ab13b60c344eb40ab86120c644ea40a78156029c00b513d9d42110289dc3fb003600ca89cc01d008944de2178060a26b09f4140809a89ff030c27f5133847208ec15f5131824244be365850ca25b07f42c7485b9bfa37fc219885aa2573d943fb8442a25315f41fc83d0a24f187c85f44ff823613fa892c6810cf612e273fc01d1cfd448e2c983f4a243105c209911f8cfe19f430e405d8042017288dc37906ea3b6a236c46d0ec913fe26884d709fe11bc28686cb1f7e446c88ec0af02c5446e1bc8eda8737090c0db839a944f10bc22148579d42110a2d2c5a5144d1d5e3ab8856a23316844d75117803a3a2c1e75115882e104c889c67f0cfa185a888c0210069443e07a8046a21b0ffc885c0212181442603d80949f0f006c7c3474d87861d32861c3fb218513fe27f910788de143238fcdfb103513fe0cd8417082613fc395871f0e5e185c88184b8a20b027404b827d1b3916962d289d30b5228ea2d2c5ab0b4a273a513c9cb144e169c515510387ce12fa880c5b3085a1ee27dacfb50ec543fe0968532a1fb0b4405d50fb823243e61d6819aa1ef214c06850f59c2e13da879c40f21e3156487650ef898610ac3de50ed89163f02289c42f1cf11436286840f0a2543ae07781eb008d43767b28dff21ba010a874c01d2125439e37185269d7b3af402450e58b8207823e7c7cf1031438e2b283ad034143862128054a1bf3a6c22250dd8002017a86dc41121b30bcc0f050d78b9e13e286acea1079d434e07b8807803a010a0ecc01509ae044c20c80e903b2016a3bec07d0ef70bcc07445f99cba06b22f8c5f1082217e2319c1c10b2d120605182c701761dec3be88070f5e12043198284a1a31a6434d8418a19f179c1ea858ea19b0da437250cb8846047c28550c987860fec3a650c78b8e1dba862c36b1ea939f618c82848cab1a747aa83731c810e5632a8709072a19ca06cc0d905fd148e215843f1cfa148a861ce191ee238cc20287f90885430621784431fbe018285fc5bb0be91be634b86f89e13130c7844da1807a05042658da100bd42f6268843b083142ee21d8eeea173030c76250b7885a110a85ac53f087d42ce0f8841709ae13540ee81e104623d52858c54b087d37e62af8df8a15f3a6434a5083a106390a856c4170be542ae08490a989ae142a736c4170a150e567368394a14f15547e050a5824a016a851c46308da406a850c4dd213f042c721509da1323a6c78e50998032424e07e8042a11f3adc2204fc188763f02840cfb50eb539160818e44a03317e42f98699203141fe3a58766a0e30ed40d050699f6a1fd2818c54d026210bc74084409fbf1de43ff4e819d021fd278fc13100bd3c762a684409d6f1d843ff4e878dd614d26fcc6c70a11366e2218d8f9d36010a693c0190bb237e40224cef9d36011264dc4c90f791f1e12380630f4b37fc3d243e189ba058206ec1ab0139014602880ed01ba349c1f08eb70846366c20780f319de390c096807d082207ec0ee80170432007c64d805d1d0e0f8475b841f1b1e10943e34f1b8fbe0f3a75bc3e11dfa0142739c5bb0c3536863bc87f29b3f37fc8424d9d80f60afa062c0c5012d356e35585f696d31a747aa4b67816a02625b2c017011206ca4c3c1c704dd203e3b080348f43136c838458189b613642c040b9886a017a028c3e1017210946cf841f1b1e3edc0284753891a0fc234ac01b079e1d4c01940519936008406e869507c202e402e821900a233bc08587a100e23e6a3d0c3e108220d8610381dc80a3014464d80dd1a4e1a5473c8403004240e46ce805d07c202e420f8d8f003610946cf84231b362d8c5b383fd1c321f743f38dfd0ec20344069803300ea01dc1b080b52062122c04b880f1ab612144c3405187c202e40288c9b0d2a39e4010805d0432100c20f8d8f084a367c2088e190fba37f478d80d28d2b037469381310d2a33ba3a9c45b1e3d1a561f0810b01ba349c096813b1c8613746ce447b88f639ca05cc3e101ba1e8464d803d20ca363c06e8d27004202e46ce8433027640e43b887750f26132c61780d3103601dc03c881d07861ef434a8b651b36150c292817b09060d643a9880896cb03741f0812520d238b205cc3e101ba02e43d0ccef0216420205cc0dd1a4e) (ReplayFast.packedGroup 6 0x48667ba92190a722e4c5d88751885e0f0c01e827b04f200841fd801b08861d443ff5219a4322d3c13b80ed022e048c0858125162e2de45728bcb071646b40988dfd0f1e05ec2a68bb0a4332ec47ba921b0002486429c801b172548662179218a43700842178f75007a09ec13c921900b614e402984231726019c5e583c307f62c5c3a387f51e39486613d80ed022e04940858b171796485e81d8ae49dbf043c76f4f759eea07c45a74f7583f6079401e8a7900423dd43b58eb89eeb00640f287cd03f207f45bc8bd720be3dd45e583c3241f3e045c9505f84ee09d408086b9065d3b1613b827501f63b127bac27b04f241fc8ba4ec587160ca2706c4d120bd36d626b81150a2136c60838e0c9b570ce41a081969b33053c6cc4da383e60bb411881da9b33137408380e49acb170417681de9a63085c02b4ca5a3963a6c8f64c378fee289a5bdcdff0fea110a315c437083113ae315891a828732942758d9900a20fec0a18c371aca34c408b8b7a8d271a4c293414389d636641fe814299ef10cc10c8ee88287050c6d146d99c02451234dc0211ee9050e2758d990036483c3fb87df07a236d42758d990036483c3fb87df1eca010c8bc87f51bfe359469880c30d361b642ad8db10286329236cc45b01da14346d590d31d8a33da34dc4eb1b32483c3fb87df22f2116c00d8f65008603b46b28d3101860274335869b0ac2485a34dcdab0db2434c34d869d1e0e33da90bc4eb1b32483c3fb87df22f2116c00d8f65008603b4210850b082e135c32a9184a42b021c00b50b5885642d282ec5c120b935962758d990036359461b805107f648541e88e7f0fba03b407e80ef1bfe36ac67b84d71c8604b42898ca4a42b485c2758d9900a20fec6b28c37242a15cc00d87f70ff23d9474c8045006a07947f6521789d6366402883fb241d48560108ca4a41b10ac9064db58afa36d2909c0212071484626184f8a0c7043c34a4fa583d620e26dbc3fd1b6d3bc61fe8ef09b6f07344078e189acb368c6b28f2f1b5535962a68fa51aca03b42758d99229a1fdc3ef8e19204a36d26b2c4eb1b320fec00d84470fee1fd477b87df07a215cc6b28db69d8f042c03e86949b6f13ac6cc83c31c3236d42128215204a042c67b803f09921ee46adc4f90b62356a6b2c4eb1b320fec00d83d10ae6100c21684f91b6e1aac70c8db5084a16ec5bec2150bed13ae02883ff09d63b1c6b2921116fa418c67b4ec7a4222df467b8ec700a2110c3fc8e991ed13b1e27580b502163b1a908c0511f4b10bc6524b7d89d63e945be8d309f4b3e943fa8dff20ce32927d2c44300a128b61ff890489d73f8c6da8c37003201442758d651f4a45d2442c57320b513ae0288fe31b6a30dc00c803b2422010c6698db70c4e0ffc21685b3216e1fd42008e85110a36ac36d87b909d628b2908c0511f4b0ffc908487d886e122c7d2887d0a6948467b287f7241f289c652507988323cd483c49878432261a24ac49507dd454626e8e448fc3135c08487e0a153130c27d47fb89ee10ac70a87fa9f4310747d04e81885e3a0478e4b7d822e2df46524fbf884642a2070c0e11f7d2df602883ff16f73bec0fd841103ba014410c910a828710cc010805f028601841b3801b16f62df43fc8e99006a4544019520d8a8e1102905c48b096d415e2178f1ca09310cc02f480f901e1f9a372c4c320ad1a9609d90488d270d9434982e90d4a1b92863c07d01c53d6e0338e3699a708cc8634bfb99a6050469547d79eb62fea3e9c0b102c518c63e987c10fae1ec4142863105d148260548158a3ff04848ff52078e22458632b91608dcf0dec37d468f8e0a1a3c3735205885e3a46748883c8c0f10d430352038ae6480622d83d2a3ff1b2c28751fd8d261b9a79bc01900423cdc01a49dd8c4227728fdc5731cfd47de1b783ba814302848fb51f98f961da28fbc09f23be100c02f51f58da617d270ec24d1c3a011a8f9c1c1047947c6331868a90431de441051ef9e921e9603187a5049147b607e8046a3d736540f38c3ea3d3044c02d51e783ce040402351e5885e00840e691b08ef7135c3bd51e3892e0fca8f0c6d10c9d3b5626b81151da9477e03b809f01a11df6086877ca3bb071c8d151db804600c28ecc10b00a9475e73d822323a545162199144a3ab10bc8e651d38f4a091a8e8cf292179473e0948423238d47361ff8442a397153422251c98422015a8e3c21100b50cb61c6832ca38b06ec0ea51c38e5e06827a0c4231e81470622287f71eca30bc0218005109946fe21b8fa48c0f181c03051bd891645528ddc2f903b542c635a90b1237300e427c41379dd206dc010805f003200cc04f8367229d009e013813700bd42068408032a36f008400c84430fee1fd43fc8f651bfe3a6441e805f006603b409680b503350b961728e588c0f1ddc41a8606a36b0ffc8d9c42f0042110c75b8034a3630ffc8d7c4431d6e3b5a8d6c4c90262034a196c6b5065946ae00580d0a35302040a580e4a34f07fc08e8052a34b03fc79251a3852206b28d0c1e503b9467e0fc81dca33b04641d68356a337385c02351998426465e2e090d8a32b16242c1864ea327084c2fb833f0369464629f918f88561112063c443018e111a856c40f21590b261648286a31b1ae42d98ebca31704ec4ed4139827239e28c4c42d0889461e17981dea30b)) (q (ReplayFast.packedGroup 6 0x134406a84030b8217dc2b9844507a614f474b4ba189ae1df213ac275176203f48748a830ed61f345d08a93021a0a4444f4329809247e4194520f80fa0434148809a9fd713847f54f4f83c23d3c0ee51fd83660cfc2fb518f8a8e463a8fac42d2395465e1e78ea19d42111a8c2c40f082e17da562c7f7232129160f38ba123f2011241dc291036509ce2059197152609ec13c801d078600ec13986210e962a8c5ee87f71eca004c021801f01ea217c541427388162a8c20591971526291413983fb107615cc73f80ed01f6040407a8a8715523e34541483b881620ec82e8aa89077102c8cb8a930be2334c3a5842d158a2a1c1fd83c317620404541883b1ceb01f40818e74958b1aac1fd840b04ee09d400e909d01f62aa402186c70ed62b143e69184a32f465c72082532345465e20585c10ea22aa45d89197150545a686f8042819f09ec13b801d01de45a406751ad80fa03aa8c6c4630a21462e34080b1057d46161c7832a9ef310c47bc513187a2368675090b48c630c2c318439b83da4632165c2cb07350e562198da0859f0b3c1ca503b81e640ea7c9c03f1f2521862178860a24710cc8c541d988460762760c03b1d81443e07991ac9f8b07b488744ff8ac613fa6b2c02b1f89068e13c81a28e9309e43a4444d878a1132698c2011ac91a3e2128d308caf0d7c347436586ca47f2164c657059142960fc90d8a0bf10e489146558ac644c219fc33f0ca940de26c9036a043108c8524f6d8b82461255ec41f07bd20ce2e485708e97110455e46a3882a17d2205c40b106600742e082010e963db421086d30bee15cc1e1803d04f609e43514f6d878600f413d827920422ce2351c02107fa1a8a6fdc64f052606ca06bcdfb01ad24c649889010e1a24ca6ccc3f9162f2dac2214751884247d2205cf6d0e961d44205801d078600f413d82791c8208646cc8acf09ae00847098429162d408601083fd039a1d1c3ad80349edb1d2c3a88833003a0f0c01e827b04f22ce46ccc1e7008a417c3b1474b803a0f0c01e827b04f200843a587731b313bce26b878296d73a841e84b17807a09ec13c874b0ee601823a8c75100a12c0e0548160881700741e1803d04f609dc58b80f516062dc421981410996035c3c287690eea102c2d8804520422c260f28f6c960720cc58b80f516d610840768ef3160603bc07a8aee960720cc13d8277100e1d8c6fe885b019e04c45818b09232710dc82c514989ae116c2b0850aa0ff0db411e4ec58da636d2741c42f230539261fc83d11c8b3a8485b4df98b8217d26cccfd519a611025eec3f9216d2f5e7b287f723952f4e3be82f303e6105c0f04bcb8a82439a572c0f715c92e860f38ec496c7040c0a690c706d6066a53cc857079d20ce419842f003a0f0c01e827b04f200843a38a790fba1fd48bc84ef229920ce5d8801d078600f413d827915b601f45e5810101fa2d8c57d8d99174210cc26180210e8e1d2c3b187730fd2011403085b103ca20ca5e5cbb115b601f41e1803d10f229e25d8c0f721a63a0c5724b938466461a5bcc29101392c5e1e1803d004229e2572c27b04ee3f2a53cc27b04f2007483f88068f671ecc30b444188822ec2523c56b1be120ce10c9186888320cc5e58df9243229e421791930ec61fd42208ae5148e2c5c077883c948f291c1398561229237bc5c94441821e135c2208b171c8a2f4c2b08e49172645342a28bdd08de44c42858b79084207b45eb444189ae043c220853d0aa22f742378e470a1a2e4c365880701f62de2220c44107ee3a148a68b92a32720cc5e59193241d485e2ab850aa327486453c803d04f609e41e1801d20bf00843a34833a43229e44198b93003a0f0c01e827b04f2008400987470eba1d8c3ee880721a603b4572807d07f61a5243ac54b088920ce82f87711bf210bc90c8a791dd208644198b7903da39045eb4833885e417c3b8921914f220cc5a7802100be04b400c803d04f621d40768119021a485c58b4875852209ec13c82752326010c43a907ea3270a44523827301ee03f45728b1700fa390c8638db1012a1a9c26f80c10782074475d505fa43229e452382731eca20f484c80ed01ee040458b8ae516f201f46d88fad852211f406080949eeb162c0d74df9a43229e461bcc371eca3ae261bc3ff186d20ce217883321be3eb45eb921914f23dd4911823f148e09cc0f38b7923321704720918515ca0dcc17a823d0376417c5e584210da6464c2fa919509a6118c6fc862ca0bf434c7f18b9290673eb45eb921914f210bc7ba853d20be48745e988331796152c2a68bdd162e488491181e716f20eb414886c9244b04641ab5223a4323ae453c52219eca30da419c42109a2110c3fb8f650fbe20cc7f08b92906745dc4198806a43f0f0c41d521da0be14f47d68bd7243229e429f854517962f7461b8c2f0fbe487422d846b22ee2e4a90ec6c7084209ec13b8df90a1a130426b80ed01aa2b9290dc11b0a19417e1fb8fad17ae1d447ec8b929f5b486c7b287f7144e3eb41fc8b929f5b486c7b287f7144e0fdc82f8faca43748647c88a78a0bf486453c84112436289c1fb842f081e103411f905f0ee23dd40ee821903c201841b9801f23e60fca82fc1eb1eca1f248ba8047003a2e4c7428bcb20be03dc5bc877d15c9486e90c8a7903d610bc7ba87f70fea3d946ff8f6d10c1) (ReplayFast.packedGroup 6 0x9b2914ced100c10bb61fe82ec9b3b074c0e88d9c958703040d04aa38432493a249d04109260fd2176c83903da2a8c176801d0afa0f4471987f9144e0142176caa319a615f40f28291023248a4355801d07a21f94756932707520d34864827f052204645db82ed24c92a8e0f68aa3003a15f41e887e51d5a2b0c0a18cd319464c9c35586b1193a4ca608d9106958700740f6857d07a21f9475681e5075204641489229069a1aac9938cd315854c9e2d985d6958709fc148811925fe2b0c176c1d303a20bb40609109057d42060109080a64b130c27a532385160afa92ad255216d4c862b092e8a63f14f48a3531d80fa3e2298dc1f103c14c6603e92c4a62f0a3482053158ae63aea989c5731efd4c4675c8f67205d4c3e10c826aa61b116c427530b8fee20a4947530182320682915c42f19dd2a8e9158aa307fa00742be83d10fce1d843b680211d7200d40f681c7260102a605481a0a6134104342522b95460ff400e883903ca07b42be83d10fca3ab46698cb900a216cc2eb86ab245502a6054819c9ee316cc7b852ef840a48aa551c01d1d062a8a864c01d1d05391618c88d09547007472285631546334c86481ed225238cc3fc918317ba10ac65192ff198e1b2c12884d125dd2a8e72283f9076a007466990c903da44a43f38e330eda1d843fc8563107a42dc0768aa325fd39161fc8cd326121f9c719876d0ff24c1c72290d3216a31cc8a88cc6a61300748945307a16e3302864c57d21914c167f580eaa607053c073439b82020e6a980d26500a13c6e22d8f1aa5ff499465152fd825a066a97dc0fd1ead4966077813524b13d5e3588f56a5f319d433b8600a5ef135c08a850ea4970a449254f5183c630347a852f5885a33ba32bc5572435180e2ce86570c0548462a19210a5e706ec75452f181ea03bc696512f824e44ba883c561220d4bbe0fc812103ba104428752c5818611bc96252ed872605f2743c5591d0d4bae26b80ea9c3f387c8ba52d3885a4b4a5bcc0c316f14ba6090850ca5cf172c0ee52e585a60afa971c01d23054b862a88446a5bf09fc76d52dd88622ec296dc55709a2208a96cc11701294b5e3ee8e1881cf42941798107082e039a96ac475052e0262969c5b30c094b4622d9178a59f3afc0d04f058aca3c12966c28d01394b2e340867d0a694b260f486b90bbd4b1e2a58446a58b046c04b52c381864b0608c8b7886a31ae407c84f883af0d5c0eb8350a57f0db41dc52bd8222338a95dc07b002d4ae62d986e4a56f0e346a352b5825a3b7a959c57303654ac694583d09e073c0c19852af8522048c04e80b5006e071c92952ad8e720ef2955c1c724c94aa647d892d254f0dc437d52a588ce40da951c46f24c14a863fb8eaea3a31b148e8529f826a132c293529d8b2a0fd294dc42b230540de03f9036a533049428552898ae64a22949c59125254a5e2088f0ca52b07a48bf42fb87ea164417d4487890e3f0293bc03f24ed4a4e24583f4a52307a435c928f8b66176a946c5d90ae6498a945c573250d4a260e3928783f606ba942c1e90d72220607f88809e0f042c78352838036460a940c01b24ff10b48c1527d83f20a2614481b2a4f71f7c8bc4b6780ea2d9a93cd0a5082e1df293bc4c9220149d613e81b0a4e708449355271850209f404c526f8a9a35f2936c00522f931d62218c75048d49ae0918052924f1684493526984fa18fc326858f0361499e08680e89ea707a47a9526583f2468a92fc13524bd498e0fc883aa4c30a448a1525f81e23c927b0c1e91ec1497626480f309ed496e05480810dbd47a621191e8a4b30e4c2a4817aa4af00fc26491cb24ab44043fa52538422468a928c2890359493e17981f903b5149609a84cb0a49436e927824c822307fc08890db00b5493e41487a6a49b01f40858096a49701f40868094976300fc5d851ad89ba46b2924c2f306a5491e8438418a48b163c33781aca4870dbc1db52418216431a91fc393049948f607f854322f6204c7924ef388463bca91dc46d0a161b443b2446d8a1e11b4286523981f605ea825c4d7209548de2a79235871e05ea919c27d036548c60e9828d03693fbe00f8feea45f03ec0808d3e9c2f385c024522d899203dc27c522b85220464914c3a906ad489e20784170be9178621085f10bc217da911cd2f02023532551caa30341488610686d30be1487600e8cef99de110a804c5c1201114b6296852f0971355629f854b1aa9486633f83f4a3f308343a84e97884217bc20b85088d4710343514b6b96d648325d8c4cb0f712a8e05a81c7006d2a3626484c31a0d2a1e13e827f06a92a0e140827f01d1102e05680a9012909d62a385511bd509ce2b2819a819f07f4139840b151a09d454981e7019e09ec13b801d0b8201143b18dfd150e2aa42108aa3150603d406a84cb23262aba551ca8715522a340f3801d154601147b287f70ece38cc08484d722a22abc2159179229a106422d853d1ef52a1e54681e7008204045d88a83020601b444e427588162a8c20580cf04ea2aa4369842102423a8c557842b003a17042fb8a458ae6366213ac40b1762466454140cf84e6102c5468a87148a2a4c13a8aa9019e2a8a13ac40b04e62a34543804100de09d2522c01d1489033e210840b04f609dc00e86d317422a0c07780cf008604d43b187671eca2abc6fe8e330fee)))) (q (q (q (ReplayFast.packedGroup 6 0x435624490d4a6d7006497a5277a4ee1fd2209c4130a214cbe82d8ead265d435604290d4a6bf18949af4e978c4a157c36384211d2e428c2f7535f8d8e17c283ec42520f94d6e03e9266a69313240798f56a68b24b48a088c4a67b1ac499343898d7213f2113c389044d4c460858f94a5ef03bc021926b9eca1fdc8c751e18aa21112885c20b24d5441e2048526a013153429f8c149b6b1b4c2108db48bc300747b287df00860f441e780ed0bc136d66da84a52011418e2379164a0131b4c97b4f458d86478213ac54d04e9395e2a78dd29793190472b4bc5a1be01125bbc11905220d325bad37b18fe03ec64e4a2b88d201fc04b49cb945628a42d089ca8a3f1704804876e865f0cbc07a81011a1d0cbe67a80f71b4d02e605c9311267a20e4197801d008a1d9c71983d10ae63d1400e804516ea03ec080851f17922f148a94b75a4560142197c01d107201143b38e3307a215cc5ba832f1e8a48ac885432f803a20e402287671c660f442b9876b0f9a445c22d811b16ee03d488380c30d560274141832f06620b9c1bf8f7f03e2076c1288e4c96ef007402287671c663a649158d090042418a5bacb7516ee4dc4028533d907202e400e8cb7270a01127c6c11b1f194c4610280b9003a01143b38e3325e30f442b9883a81d30f8407451bb8462404286ac46308b1426e21a9080a023074c0e882be8173426c05c90d49e6308c48dd48538262214c8be40b983ca426c05c8f3110724044959d2b301f604046a552b39a5a03f46d35011907202e4978909b03ca4044885c05101f6350a808c021003a10bc9598cdb1dbe04b44ed805f038e4dac3b84f31852200749ad875d0fbe40426f6d1a30fce071c3b091108173079484d93111bda02e479890d59cfe15cc7a2d3411e6d3cc641c851f9e8a014205cd09b1bda079498880211e6220e400e851f221602e2798ce7f1f0a3cda05cc05101ea34246698edf1bc204b405c451f83ca48cc08d8051175e03d468490b31efe01f482591a903a2147a6f6c1e5262220e400e8f8301da3cc46f680f7020233d4061807d22a2025c6d6845b21aa42d26f6c839003a334c6f68e490ae64d048d94f83885e366e00e8d9a9e630794988801d08de046c061809d220e19ac2b0842f07924cf40d78f830b1e3cc432283b50dad4cf60e389db025a066c1318198a62300749a487e70ec24d6a808d011036544be237912ea56700749a2509b9072426c65f81e5003a4acc650810100863d9466987f719962f7465b52b390720a448d181c7256600741e88e7f0fce03dc3b08c71267a00da84dc8392136320c9888ca101f64e1c65b509b9072007465b8cd319962f743fb8f1b21354c4641c935f262239fa9afd35f19054e1e41c801d270d426e41c801d21364e1e02193859eca334c3fb8bdd1995426e41c909b194203d498c8c70a13720e400e865526220f4471987f90886111c215853d198a030c245909b22850cde19b80ea8bc315cc22d85e0a70702140745381802e06fc15f53598432071c0ca4f3180421f743f38e331bfe1d843fc93588da3135c09082f313aa03a436186d1010a3cc40f04f779eee3d3a9bfc2d100423ba402f81b71c050656136819504dd4df60fb85f4a42f134408d9216a6f703f40808c78a6f308bc1374e17803a040470b8f098d6a3c22905c55b24154dde09a8c6aa6eb105c2885373885a331a9b8ceb9003a49fc8a94e03813e0d9c701535f81f64d7c6505009884206bc1299008a6df1ad427e536d80fa040c04a536b8fbe3e0a9b4c13122f94d9e1188d30a6cb13743be53638ee237fc3ef87f5079e13bc8a34ea19d420f429b0c42f003a4cfc8a6817382d605cc840535f81de03f46388ba1197d4d762109008a6b700748d181c722214d66817842f228e017c05a853d25f94d5e36984210bed261e88889871dd10d4e27c82e70d560d4a9aacdff1dd14d4e952864ea1cf10d4265814121cd4d361b8861a86eb0dd40b04f839f060f4211ac23526994d460868e42a69f09f40d6534d846e0afa9a5d0571d3643a29a4c3d1262315cc988477b822a1dea8c3c1f3230d4d1e6d1926503a249940e982bf20824aea9a0c1c71efd418e03e9062a5cb09f4972423384663b6a885d3410ee120e670c87e70ec2442c00e902d107207940f68051268e03bc8d181c7006a007c010885f18d54d1e0f680511c321f7417683c319a635142d98c7d1bfe00ec01084350f723ba402f8219019a493c66b5311840a20ea983c5591f81442e88588389deb1bac77a527f808a3d943fb87631bfe10bc9888e7902de451a77ac2331de9442e66981e503da442c93f801d0afa40b4724934501de328c8c38c72a4ff0bb400e8cd30ede16c420884170afa38648168e490fca38cc0768ead0ff2175c22386ab09e214f42878d4ca2170bb400e821922164d1c10c910b003a334c983927f19454c1e669821922160074931829124ca15cc12783d11cfe38cc07680fd0ff20d5c98390b725c21b2c667534799a649fc6425345a67e289a8c3c77d082e461a9a1c20523454d063ef9010a67f10bc3fb87f50ff23d946ff8e99107a39e40b3902ea67b02d4925533b89ba15647be533984d60ed43134f05816a3c1299bc27f03c54cd608080f51a094c76081931ca6671acc9475331820642e2997c7fd216d10fe2a2843ea65b10cc3dc532b83e6) (ReplayFast.packedGroup 6 0x23840f287a505322a241ff87a68f831fdc3fa8f651bfe21823d3d0c1000248aa14cc7a502be08fc47081e502ea1f648c78ab10f4e14f42a8854d05322b1c555842d09a243b455f47a78fb2057c11f88e103ca1e940ba8447108a1e9c7b291ed21d61f045554845847e23847a981f915291f660af823f11c207943d287f70ffa3d943d480471ea6091c955897e8533057c11f88e103ca1e940ba87eb00de15442a68547158e2aac558829904921e9c3d48f650ffa43ac3e08442853308fc15782ad05620e2c0b88a950532056445b87db047905d6217817510c2018c3b58f650f521fdc1248171088905d63b887771bfe3d943d487f5008e09240ba84448f4b057c11f88e103ca1fac15682b114a2292421787d90f4a018c1c58dff14b21fd48e5844514da286442247d9949204c43ec4a19853205624ffcf2d02f5260e13f8f6c92ff09fc07e80ef16da412c56a493b840224d613f90e492030fec9b848ed80ae10447a348e1855e0ab413f81db03c2171c11e416791c205bc0b3898291c324ec0b58934861b2384475830d11fd1fae0af823f0f630ab4157827f0f62171c11e8e888f6309fc7a344fd80e23d2a1a5c40909f50a16326863f04fa081c7c5858f0365057e14284fd0fd6057c55b87b114920ab415883ff11da2a7400d8e190afa38cc5b58e490ff22ac455f92e11d5e2b1c55587db06960562476c7b1149209fc13e841f03ea076c02b825103591ec6476842d0f6123b637488e580320ffc67747b184662afa374c27d03ca08cc0d68abf0dd2071c216801f2361057e0af87b1026203bc90247218fee43743fa46bd885e0f8407680470ec63d946ff87f700be40e4096872123961af245cc10d07c11ec60af842f0f622b8c41c8ad708023a145eb8ae08f63057c1f087b10ec637fc45c801907fe49fa45cc1e5085e09fc774821903b51ec6076883c8e4309fc14092ea82bf23b46ff815f11ca10bc39080210f6239e2390c8e51172057c480810b11ca22e4390891d15ad25d6239915a923b107c832490187c22b844808ad70e430fec390490195c22b8c324863f04fe09f47ca85390416097c36e8ad50d7203fc4bf897506062612476c15f117223943fa890107c223b4570490191da042c570415f82be22e6472827f149e1f64825842f14da22e428948ed885e472a472c131085e39e445dcdff0fea473245ccdff0fea472a42cc3ff206121560fa902090a31fd48c4423384fe08ca422c53d0a8e20fc53847eb8dde0a12283c1270a0d1f66096827f05022924527813b01d6137453843e1855a0ac413f828101c60f8454147c184fe412c1fb8e8507f62b5a3dac27d0b1606ca3d8d039025a1af2390c54d00362a1482b88ad0fee02d43ef92d124e11af613f828115c23bfc5e044fd8d7a0a143908a89085e13f49418af689fb1ba400f8a8904fe10047c0915b1bea2c1422d857303ea14e40f087b101da16c42eb842f104e20b46ff8e1500be13f427d812d0a7a14fc2608f7d16151ec613f827d0d561ae43588af1163e0eac1a7472196221bbe13f81f721c91af61ff8a511512006435e81c723651af69a781e5245518c623992708a0f1b4c5434501884240021b2c0ef24d620f21a5c11314150a163748aeb06962d0c142853d003e2a3c81c8dff0fea0ffc8a3434b95d60d2c59d8a8f07fe10bc13f909d1d022954096813124822b421a5c5530509057e092815e85330454505428595d60ab4151807113fe0d2c1db83bf050a15342a3850716750a1615682a3077e1bfc1db830114aa2bac13f827d11da23941b2891f0d22196c31883470a02173435d885510a21ec43e0828505320ba2318c8a701fa03bc59d8a0b15a1140613f891b03c2171c31443658d960d2459d80fd114d0d2e57589ff14aa01c413f827d0a022c941b286bd1676153407e88ed11ca229c1ac82c30dde247c1a588d70e421ed431887ea8f6b192431f827f0dfe1b542f181e08e432bac35e8b3b0a9a01c44ff8a5501fa229c2808b2506ca1bbc48f834b24651bbe13e88e5058609fc476863f05461bbc39087ea8ddf196c3da46bd95d601c42808365164a09fc13e84e50d7a23b447286ef0d22196c42287d90fd5211631f82a30e431bfc3868e7712391bbe48f86cb0da618bc48d46bd964a15442a38b590a0f2d0c36584d10ddd0d96592827f04fa23ac47088f70aa215342a38b5916761b2c47f86910cb61af442a8851108a21648b0836511fa240439088fa8a032bac4ff8a5500e209fc13e80fb143222e447588e111ee0c2c18685510a9a151c02388ff16b22cec5a1876b0d8e141c2808ead16964a3c85d8b5091732bac03893890a9a2cec0b882ad056209fc08788b902b222ea45ccaeb00e24e240b882ad056209f4181815911714e2613f827d11da0c0c47249ff80e22bac324863f055a0a8c50983b7164a38b459d854d13fe38dc36e4a1984fe09f4450889f0606228a509c07124e5283610b8eb09417135c5414a0382521b4c10b8a8693ff09fc13e8a0313fe284c1818a0a93ff09fc13e8309063227fa501c27f04fa280c506830d1431406621090190d9a17c2933c0ef24cd4b76004800d220120e61fd8838a4cf37f496e801110990bde03e82f724cd0e2607f8388948f0a448d18a4703654e1e0f685dc97af2f5c84c456f8ade165a9c2cdd90a86377a9bdc3fd1071)) (q (ReplayFast.packedGroup 6 0x30ce48e8c3299eb357c6d38d93002636b467a8da59b4a21fa6d6cb05193e36526d2cf651589364e5828d951ac3100406184732415357e5828f811b29037620f80c3022e11cc7e680dd0a71327e0618473109d2c161fd8b05193e02e46194cf389a2432a64fcb05193e2c246964c9f993e33d46af8ca102622dc264fcc9f1a5a33cc6afc5470a9a004c7a08da699e7042c1fd8cf3228e3282679cc9f1a5a32843fa8dff00422dc481c812d1db2004a64fcb051863019c0828f9896e704b484f4b71885e0084834914c9613019c8464b059ac2014465083fb0036452c01087f70fea1fe47b28dff1d3244dc73d8035043209046d980450b8e3c346194987886600f46ff87b9001a40e23dbc15705f246b22b4c47307b9068e3fb8b050fe9004e0098c9e819b164c56340cb9eca4a82009c98719e601ac0b28051186200645848dad004210bc01e8b7116e641246af87f70fea1fe47b28dff1d3220f4774805f1dae00cc1b381b7013e0b443cc87b70f16051c0658a9d019a369400983c31fc2364a009c1b700261ee42b481a29a5718946954d5f80a241245134d2b8d8e489c5a54cf39abe261c0338d2b161236b4107904900a23ac4085902119e640c46d24d5f930e01c40368b09161636b2584c05107fe01445848c31193e00846af8daf1e9243026afcc9f00a22c24618898700423b2469580671abe088c82490c0a1cb071c3ef92b09d930084028842d161230c4824844321821fd410c8dff00be419c786812d19e6105c84f4eb788863adc8174b0980a22c240f58d5f1072334c6c98daf085a0ffc85b87f71eca3b227fec07f07813b26028883d01da3e046d28bd701ee34ac7648cf29613014400c83ff2456327a4c3c9871ffa364c20f8c310032327c010805108220ffc028922b161243027fecc9f1ffa36b402890dd885e4a0a846c1171f31407610c8f0c9ffb0084028842f081e2dc45b98421084a10746d28c311b2600641fd909d22a620f486980ed19e6390c096936300bd3e9e7b287f717b9261e4c3904900a2327c217802116f63ff2712c01924fd261e0288fa71abe40746d7842d209242dc3fa87f91bfe3a647128c3100324dac0f28c9f2366443499f8987038e086499c8d2aa0930ffc028501d9f4e334c6af4fa79f4e364c00d805107f607348d98c9e9f4f01447d38c3123ca327a7d3c1cd1c5201441ff84011bea069c4654f958c2e1ecc3504f8b8726050a7b4c46507b13d2e1738f6c9e5b038476d4f21886a423278ac3fd1ed11b7e015808107e202c436f4b9383e62e4a77fc42f230600048604ef583f20782757c1ed03ce362a744c12d01da06625edcce11ad605046454bd986e6078250fca3f1486287a5e6c3790479290e3848a42943f1c0450f4a438e1a290a1afc24f05b64afa167c35f059d2f1e3228f4e9783474c0304b6d806a4dfc817450b89ae043c2854b5183fe14e217bc4e105ed2d2e363901c8bdb2af429c85ed0a212d0e913850e967713442359052963f10ec30e86190dd618ba58cc56b08e118ae26e862a9623085c89f4b0b822e4092582cc2f1bfe214a578c479242d2bae00c8f6515392b9e21d8ef4873315741cc4ae38186482a570c6c9224d2b560f591ed0ed61da47568e151f4e102497d487f81ee20f22eec17b06124842163c0470ed61da47568e1510fe1772143c2c7050d2b4638088fe958f16f42b84abf9bfe3eaa55bc41b217914ae7048fdf088d14a6295852908312ac621086c7224d2aae08b8070953b03dc0214a9581ea079c0244a898a9e4bb2542c021209129d60af8b8094a309fc1d4820516ed1ba61ff823314a22afc374936a94a32944538c21914db09fc52cc1f103b5294651387f51bfe10bc140887900c1293e08d80c31df1286615782a303aa1faa505c11d204925fe2178ee881d7137413f828101d522de21d8f1490c31b4c974484584fa0a0496c47eb84fa08540d64175842605d23ecc3fb216e3f7c73d46318212282a14cc5bb084242f20a7c9830c622e3c1fd814f14ea02e45a587d9156e1d8c217829926a9053e55b815f0fd62d2c0338631171e10bc01088450fba1f9c7198dff0ec21fe402f913b229a04b405a853d033e06641da811f029d21160af8631171e45e422d811722691fae3188b8f00360fec13e8ab7085e008414c80610ee21dcc3ef8e9907a244442b98f208fb329d475c87b583ca238214cc21904460a62318c15f018618c23d3c2af05461ed43d3820903a91e9e13e858b03611e9620f8e3a829f2f6c2a58bc681d7053c07546bd84324b7a0bac27f04fa1b4c090835482bf1fac0af827f02ea086435e8a4904463b6c53d46bd9306057c35e8a89156e07ac3d287f71eca011c87580ed07c22a123d2c7a50d7a2a248c78ab107fe111c75787a709a22aaa3d3c53d0aa243b456347a582be260c35e8ab703d62a240ba8219157e4cdc2168411082e1e943b58f651d5a1fdc94791cb088611143558aab0a7a142423583fb15391e960af823f11c2260c35e8ab703d62a243d280468d7b05d410c898302be09fc111829903d63b6c99b8b190b62104420b87a7008a43ac00086bd15cd1e9e217876b1eca3ab43fb85db144e472c22286ab179a14f4284846b07f62e5214cc27f1db62f620bac9830fd6057c11f88e103ca0a6453a8b1102ea2ada3d2c0fb03f225fa14cc15f047e) (ReplayFast.packedGroup 6 0x2404009842b1cd92c8e02883fb1202004c215801b10a634545918cdf09ae04245a581430a8a33bc8d98eaf1d412c8e02889010026214c68a814116e2403c76b490180a230cc6ac801b10a634548a88cdf09ee2c9c5918c89085e24046ae915321a6306c7368e3b084a2c12480c4f710a634546198d59191210bc1fd801b22a22ca45938b251646155c716811b18361a6c48087df03ca45dc22d8657206e2fea619c8531ac2345209bc7671d321d8c6ff813690a7214c6ae8fad09ee214c6ae805107f6358c7168c1a90af006499f485390a60142065c3ff0195214e64488531ab210bc27b83ff2062427466f93111835214e217854d229a13dc3fb87f51eca30bc6ff90e910a6306c66f807d23b2103c84f812d10f2017a27bc06d00a213dc7eb8d5889ef01441ff88571aba41648ad845b083e30cc009853f098642d43fb8ef71dfa13da619d0591bea456c336841f16522c943428465186517161f783f10ad6070c3278fcf09c217143c15059880235640288fd79fae01c2829c5b10bed3f5e00d8c89085e460c5858b0490af215c7d6cf811ab13b667d68dac90af01447eb905318360fec76c8d151912158442b8cf31f7e004c66f8b7b2289215e02883fb1fae116c42b9178a0a7010403650499f023572807c6c726513f5e2178c889f9b007481f8a9c9f0b00f46ff87b900be130487f4f2b8ef2484a6b1c0511ac63574790c0cb21d1358e028801b1ac620f49b08c889ac71d9c7b28e330fee44a49068bdd160a004c14c8d629daf15140a14eaf83ca3e12736d28300a136de2e081fd1eda17cc2fa85890b063ddc34e864f09be10626d8c13b1e41362e6ff8e9926fe3b5a476c1fb11d91a7e34f86f49b1310dc8b584011fae00b42b791be9b0706ec11e4d7b83f637d497383c09ae31dbc0f892e708221724338c3c1099a193c33881b29a471b1c2864ceb8aa6134424586851efa45540158e68992f10447364bfb9eee10442e48cf496b717040ef4a398d4e3d3a4e7ca39139e16644e84a398b4e168451c4b5797f631e2506c123141927f6101902092eb008436fc01b1b6d17b62f683f713fa35ec1fd89748bdb35ec4fe86df1b122d5c6b8841f16b6325c6c1812508f213442f64c9796b627f41018b571ae227f429c81171a46153422389fd021633ac08b8d230a9a13240768b5b16ae35c43fb8ef709ee116c7d04b5b96ae35c44fe8d8b192e2d6c6c18db10a7203b4091810b022e050c6758d230d7213242a691b920ad36c60fd89fc96bb048c5a84b5796ae325a5adc9fd0dbe3d046c44b5793fa1b7c6c48b571e82360a5abcb5b16ae348a5adc42f13fa1b7c6c4854d20ae1fdc3fa8c2f1bfe214c67584dd213e04b45b84b5793fa045c217801b13fa460c79549fd96b62d5c61489fd1ae200746bd83fb1b62360c5ae883d192e4d2c8a94db1992e1b7c6c4843720b235ec2178c2913fa3f346b84d8d886e3c4a616c46f242d2d7636f8d8901fa348c07b915119d527f64fe8d230dbe35846c44b598b7610ec80749fd93fa30a46c190991eca1fdc6bd8ab78a9a3b824fec6df1b1211e4268841b13fa049c82949fd98523f846c586df1b122bc46918f3d0ae6050c07d8eaf008e1dac756905b1b1a26f62e38ab68dbf1b7c6c18d7b0a7e325c4fe89bd19d605045b89068937b01f44de8d2313fa045c64b86df1b0635ec29f842b16b2103c01090651ae245341fd87f70ff21f7c8574b59937a348c64b86df1b0635ec29f875f025a2d645b890651ae12d664de8d230ebe04b44fe8c970dbe360c6bd853f083e2dc46b849fd98522d644de8d230dbe360c4fe80f719d601f45ae8101028636c469649fda09230b43fb49bd992e1b7c6c18d7b027626f461480fd240926f636f8d831af614fc64b851502ca159c4de8ceb210603fc4fe50838dbe360c6bd853f192e14540b28567137a33ac0858071114d26f609d81650a2a0324079885b02b61e3c40888c1128a05ec908806f0096048c4de831d028541a648e8d70a0931b7c6c191911af5290e08d8a429f9b00748c18d8a9177046c0368a428dbf35ec64b842b00421b7c45d805e9e5740946c546df825a050479543759dbe412c08786df06e93d460778f509f5b00048c14851a20221427a8c85b0ec61122795cedf19d53b660b2807092eb25d46b84e539cba12fa521c0c3149e4ca42b08e4d03320d141698a3f86de0ee24fec111028527b62e08f4e93b32a7407b915693af042c7cd431f8216409218bc317063e0c9c1908a04863f0c5c4f1832513ad0c5e18d831f062e27624f5c27d05aa0afa37ec36f030e05821bdc37b0df90d8e1b18e5293d30c8c18889fc937f0bf47a849bb937627a44de852113d926ee4f589bb0a2e26fa4f5c5190a3627aa500c305063a0c545004a1f943e28fc5218a209d9348347ef90389b5f38dc6d790249b6738a46d7c11f00e136b681c8fdf231d369e22d84f495e3106c5784a1f8dc2287a5a5c421169535562a68d5499e7155c67940cd8b0603326cac07d21050a1671b8284850f197c1434d9389be43526afc15325b52e4e2e38b9295fb057c57e4bab829e2eaa696c1191f5905fe01f817e99eb105c8434b05960a0142650c3fd017127ee4fd86e7146d30ce8df802d0ad63f3c23884db1e552c1665083ff085e33d46968b051b2a3e046d3909d186533d65828d9519ea))) (q (q (ReplayFast.packedGroup 6 0x25aa0c7c18f00e50c4e33781ab01d20994047805501220f642d58e5f1f9e449c1894731811e01544a980910e6219bc32147318b4a099449380e9095e1cec189426581d238f4048895309e60adc02a8087011e19ac398892701c209f4132856d981a15b2321c927035209942b585970c86397c21c861b242a10441f583d88e6303a439783128ca726dc188897a894325f44dc831112dd029605280e91c5a063c03840a5814a19ac04790250db61cbc3958f1701d21284043805509e60adc4a98927012209f4132856d928a165a250c2d703a9029607480a50627030c1de40a5812213cc047897700aa0dbc4a9892701d238f405286650966128c39a9025251626a40d58e5f00b610341f740a5812215b42b985a9082612bc25083131286194c4ca894b1372266c32e80a48ca7194c2d38957127e259405289588adb02444bb8297204a15b42d58e5f0ca316a420945ab929a25422b6c09112ee12bc250873b128616ac0d5858f1cbe016c2b6840d164d16ae4d58947132626b418989990ca2029627680a48b5316ac2d490128b5726ac2d5895c83bf023c0ef45198a8614fc68c419383264ab2209c83313110c4e4d1899f0b4e256a0efc0e109e60dbc863405589e60dbc07080ed218e01540748193077a1cc4076895301c2024418981df0822104c02d41df81c2254c0ef8413835603a402a8193077a1ce439b81a5095e1692189c0ed0fae11640f142c7881a104a02ac0ed09e60dbc4a980e10122030c86380550fae325c0f1405581c213cc1b780e90186249c48b805482d70c4c58280ff01f2336a02ac0ed218e02442868977119201c4163805521c2014c28c81ab062615f40b5891886272c146a580f11a1d05ae47788c3124a0c4c0b58b5692ef424455e48c992ee232469a80f119f525de6c88ced01e6349248bcf2f01da409433580e10dba1a647a348c981fe03e466a42c781da0b1c59448bf89ee040407c8bf88a3310342078536838b071428c88c90a2e22fa28dc1430026151402845198a32146c48b44f381d213ca4a9c0e905ae0db416e4921805a10e494e491196c204045c445a381e6319a258c7351cb911662089374876322744508311115d0e861d088f3061e236a1d0c3270626234a12fccf100a1071649089110a4223020e1c3ed08b103a6070809104fa097c33d8e5d096612c404783a1076a0ec439a872b0a1a021c80881c51f32070c07487d6838726344b081c30b4626ba0e2c2d704be19ec13e8e5d07620e840e18255202241040e24261932225dc188896884bf0384130825504be076a2cfc9531396167c2d589d08c8716542dd8439124e186a132c9b522322582130c0e10c86099413081da92c714d44a18012929b25342cf85ab12bd25364aa85a11315116622c86a90c9d249e33e837125c90996321826504de25340d589228c87190c132825712c6249c467496386da19fc0e092e48c87190c12b892892a7272c51e85a313a5190e070864303b525464c789630b4626c21eac5e707aa109a321c265035609842d2864307d64852132c1a904c60994491894d81c24c4c127825b03b5251621c861b082e4034794490b9216254c4b2831112a1242e29a8d0d13760c9c18789c8906725542d3898e8d4b26c42ce896281d303a40714643939e37cc51d44f385ae0b7606183b68387070c90a42c789e613c448541818b3a16a451440e185ae0dac06183b703e203845e4822f25cd03861b580c3011e0b1c0b0836b01860b740c0855901c1060616b836b01860edc14b808f058e09f4972822f03021dbc2e4935281c302441b580c305ae0edc04782c70cfa19ec13e82970d4a431416e80e10c4a170439d81610bd618aa070c09106d6030c16b808f058e0384419827d052e1a9432182dc90673dec21e81608c870244340867b096a19f432182970dba1cec86790650b1d1a961db81f105ba06bc132824f202239043b7867b0cfa1a9439d8c970db91a9616e855902c10b1e16382d706d6030c1db81f1045e4b9c41990c4858f0b5c1b580c3076e0b7404880b525ca2f24862808f1dbe390c0f8840f082e13740ee921520c2095c127801f1efe15cc4cb89450a7a1cc491382c70d4a294c5378a5b149a29dc09d86b912991a964ce8b070d4a2ab24cec9a50d4a2c544ce8af4934b2aec54c899d83da1ae44b842c7932e004c5398bc317a207b435c82c6928b41844cb867d0cf618dc340873b12861b747d08944932f265c5298a6f01fe296a4cbc99716de03ec583499781fa040457a4945961a29cc5e18ab3174e2e341fc934a90670aec14b827d1c861a9c26f8945242a193c0d581c31065251620b9215037e07724a1c943128a265c29089a4928b146c28c899c928725144a18517129d2ca6457890f09de247a593c61d0c512c8e2d98ec0920347ac0f481eb1855214e25083f283030dac0c081608f4b06ec5e644f789ee214c68a8b231ab21e945918d592092306c5918d591202004c4298d15018611cc42780511b4a337a591c90100262c8c6ae80510a7e0fec00d88531a2a2c9c60d8b29079e116c061924d19be32240a08b70965324040098b231aba01441fd8da0964f24040098b231aba014429f83fb0856006c4298d15229a030c3fb8f650fbe2a748bb930d19bd2c9600d84331e6e04dc0214b239646306c27b8e2c964732240288b23160a) (ReplayFast.packedGroup 6 0x489c2c4901b08c645924adc38b01f638724acc95b12b1266e4618e40933316cc1eb40e98da603a241bcf3d08d20f02288c4d521a21442074c751106e03a24cbc42f1789265614881f92339264e17a9194931f28cc51a870d142d263623593209317437c8ba418188b606024c4cdff0b661ee40068e08930711b491d84631e8925f610c897b83f23b9a4bcc5c112ef08043a849738eca491a4b7c6810cfe0fba4b5d03f22e925968ba8e011c11258e3fb81e50bc1258615482a502c1257e17082e3097925762f185eb0831256e4ad89e30e0227824adc7090e0a27ca4acc9f713ca1c344fa49578da603a22c0c58116b12556109883a92a7048c8e349518812175a0a2c4c30d6205124a6c4250216476449280709297434477242b385660a940ea494783ba09449324945819a400c327494389a247fa49fc42f00be3f7c82b49279c661fe45134925841e3ac248cc4c30cdd1fee29f84c30ff5245e0f5905b104e20c46ff876d1c1200048ba490b821e135c76f8d9502c123ce08b8efa91df3ddc2fa40d78282451426580d68e3f1c7c8a248c383761ec40ea489b878237ea43ac1cd236920ce0f5883310ea350a17ac5cb05ea3bd243ad1e5190520ce0f381e5108e162c43a88330b823db449a85731602014485282f508a6465444d83fd1cfd226e07b8d3f08d301fc2344833803a24d42b9823f07f20f4471987f9144e2a2c4198c7890eb34cc8f28c7a88d3049c1488469013521ce42d8810908f07942e0823f03ba06bc0d982d5238920de20b903320a920ce7b682f51c82498c8d182910ae646540dd8e7f00fe38f407680948fd7170420e8f6d0b1647f23eac1cd23ad1ed600d8f9d2221114e2298cd68f630a9411e473b805a16541f9473787f23e92229c73717ee114c66891e518c51cde48e8cd508a633441ff81cd003646cc63146a5804244447538e0888a7114c39b840119a9114e3528bf70e6e33546318cd7159a2b2c6fa915b221a08646698f0d08a635ec20a90768e6f318c00d8cd70e6e3a0c66d47378d4a16ac5fb46e987f62dea2d5c5c1041e109471b8efb1eda390411882590b5617d2352ccd700320ffc35280451eca1fdc37446a599ae334c66e86a519b6318c39ac3ff216e1fd46ff8fd48d4b335c02083ff19a6337485b87f71eca20f435288391f023352377c5bb0c4247e2229ce231f9e35c4229847c8d4b2fdc35286ef19aa1af43eb46a599b22b2c35246ef97ee00743eb83fb0dde1fdc7b287df1d721cc60f292f08ddf0fec374ca2718c51af62c592628d4b139466d86a503d63342352c041159a4d1c3eb46a1a27a3862337c03d2659199616f8e768ca70dc4350464d86f23ef2321c65b1cf90a1e14387d522c518fe26d85308b570d045b445a98d3e39bc2fa45a787fe42da2d0c42d10e915b610b81290da62d0a257c09701320a44095427d885e10b45f940eb84fa293c07543999dba33ba075c26114a20fa41428b87170215b45c782610466192431f8b5f0dba1ae4061884514be00640f68101095e011c5c5876b0ed203ac7568e1515ae4a3c9168b950a962e641da8398830315cc0c044b19bfe2a12142c285096209822b6c6ef04c115ae0b181988a3316cc21a87f2850b173414283e904c2193431f82070b1e48ca142c28504c24dec53344f380420e52142c26102be0bb41428a4900420fec53890c0850b057c142826089631bbc5d544af898614fc7e144a79c022a12250c40f07b50fa61f482608827156476943e984fe4c6c208906487ab129c2528744862709447764261855e0a8c13e81d51dda2ccc15182af03aa4d3c0f28260860703b441b4265855e0a8c0ea9268846709943da823284cb08cc0f2827f062509764238eb8846709741198a6704ca09fc13e81f114da1bbc98d8253175616c418181b486274d3c12981da846708cc13281f504ca09fc714825903b508ce12e8b81062609941ea823317550f5671b82670fd508ce11985cd0c4d0c4e18982650c4a3dc45d5425d8626053c13283ff04ba15cc997425da4ea0974919431384662ecc13283130dd229ea189c23304ca2ecc0af828580ce0a12181c5731a4d0b76111843517810b5e1fd91b284cb08cc4c18628846708cc3d8827f04ca299c5248f4d2219099613286bd1c4109961198b3304c32a3c61b8a5483bf23a418188f2826f008421780451c4a04dc7fb41c387f602420c9c54b0a9e34ca0c7cd1d0a32346a0c0c01d1d160f4a074c4590ea103861b68257077d029661486b1184902462178eb680ab0a4402a408787f6487202ac2d701d2015415982dc80ab03a4070809105ae09f4493895309e60adc1b78055010e023c05286651cba128c25887370e5612cc4b181810356194c4b6418183aa15b44d4818112c1029604380170122038449384f3056e0154043808f04ca03a471e818f081e10440c980a503be0fac20940a58122038449384f3056e015404380a5011e09940748e3d031e103c208819312a619bc0d581c3095e14341ea864283872554130897312d2090427b419384fa0fdc2d485ab0cde005c2b581c2831f0294047805501d2064c0c7889a83bf077c35289aa83bf077c4ae859912bd077e2d085a7134d064e0ef80a5011e099404880e90e62064c286808700aa13cc1b7892701c206ac1898873002e0fa44b184a1121616844bc89b30622)) (q (ReplayFast.packedGroup 6 0x17b240dc0f9103538962128e24a067152491a43e987d227d2784c1fd1eee17c23e7c0f917fd0cb678487cf0659409e7539144a027085c3a8433382760cca806c1e503ce40320c0c4210da63b140c085eea01b1d4402846ad8a9e1ab427c4e538ac24ca452780c308de1b1c729428f88ea0a3c04c482382a6208a804c3930a9e05ea7feca9d2126114a7fbc14110ed3f7e2b989548d1f282c038868e8c2318445c784189fb701fc03e84e29faf014464492b71a31203e00d880f07a1144608d80c3083611e45158561224a3dec28884cc9da7030c769458580fe005a17bc23f07d2081414882f70b0a06ca7eac1ed03d613da28fc5730a3d3ef6061924a9f6b0a4408c80949f67106c8154fb19c923eb62b98f9d9c823e367b681fd204e06ba7c5c57320b911c68528b0485ef0bdc238920e9b5303f407d8da8935b079c07d89ac9ed70864773c1e51dcd3d0e2b98f3fa4c62c12762c4211d8920de28888369e4b135c0878b271dbd3c4e0538fb09dfb0bd49318ffd002d19e635b857b0bad148e33a86790a453b9623886f10c7d3b8e7f28bf89a9f108430f8d4e9dbb14fc9924ed79fbe4642769c47325810d4626483509d6f15846f74eb39b0606ba26dc5bf09b51e3607a8012845708ac3c681468ff704043fd4eaf8aca41c2691c55f1a453a9695a8bfc9d3704844c14ac5a1de2b1274bc54d01fa45a274ac6b906963b02747ce9b21693a2e0808f08916f105c45b4e7d83d633ba736c4c30a7e46e48c84e5b8b8611ea72cc5c3130539462e0875111dd38ee21d8eef0b8e2e3a717c2e716b52d4608e8b5097332e6485a4cd58fbe3352712c20311dd388e10581230a71387e10c8f0f1b8d387610c81171b49383e9669104936308646d244bb936212ea5accb0b16b138068d4931c9bf707a407c897089b7136c20c4df388223bea6d2d2971df5368620f902a9b1f171c8524cdd89ba4c1a5b5c01b16d5254635c895119b93636212841f1b891e0615e82b702b21e026b1c41b1e2535762a8854718b5356610093569a9f16ec7ed4d2b8aa2246a693c4231b19345639787390a1d322664485ed071e13da686c2a7270133d615e82b702b24b2a678d0a30a11337e2ac85ec91031ae42a691cb0fee3bdc414888098c710ec3d08c6299bb1ae47714cdb8db61ad448f4cd988b6497266bc43b222a10f2668c0b519a133561e885731935334622d924c933f03fc4cf4c9b884a17047084c8987163e2a631c43b2226383c20c45a381fe168a61bc03f193530ce05a924c985310ec3d04c1b8c42083436090be97f7152c8b4433789ba0cdc7674bf79aaa353a5e8c219233d2b9e3118ae6979b49dc85b4bc9844643025e2c2f507812f0e7ef90b49733216c3fa4b958b421ad42a591b8971f28e40f048779f6621da5c6c4c30a7e13e2477c5c111dd2e2e8048c12970f083c8104b7d80e238b25bdc4d1214d2dbe0808f6a96d34b1c1c68eb296c346cc5afcdff26fd2d660388e3696af3d943fb85a686f718541bd427b8206431a13cc27904f61d1a49bc141086603dc81a4169906644e20b3c16702e205b40b48936969719b47a14b4380360f4a599c3f9258d205681e8814965301f40728b279b2a02bc0b047058e0a1c24497499d8b6626722d2c20b00e10c966c78a6e86430c9419088da8b3f167c71185a486bb0b341ae8e5a959b2b347bf4b15962a03bc74a4b159d4a114a583c2f303c50b0e18c82c2896712cc04c4af7875a1d1257ac09b09520252133c267035d2b5e34e8f4693c703ec0f68046933303f44f146d78d021b5a3abc25125e5070e00d81c285bf0dc416f8723077518660dd86188d770aac15b83b88cb707b44cc42c38cb60b0c3ab86ba959b09443b742a985524562565c3731ed90d660dd907e85d31a441ac830905d12af661586b91875124e1588492928715544a14a99884a2df24f4c31d13d12a3e00e83d08fd707f43f5483f8aa620fa4fac28513e91cee21c873a94f7006c8a946d189a64632318c6310da1124e154849294eb104467a4a71884234aa537c42d23c1147e0fe851e94bf18c47c64a5581fe48da199c14108a50b4e1b582d306660ee23d1ce5d01311e363c687a283ff07fc6fb4a4986d629241dc436d86da4d32528c09f050d0a4e14981ac949309543b74a3d86fa394251dca3b1ab20e4c6924a3b871a0e3c68b4a298d3a382a1afc35f1c8127de1538e2e8c87053c5c042c38586190a0c9c1931b72154469a49f581d629d24f9c0f719d9278e09d9034824b049483049e1839a1a924e9ce011d71199e333858e93a300740f38fb50089273e1548e8e9397135c28049c9840207824ddd0431e4926e607f8f08936f160c2c4858b225a37e2140d1f10bf102161408085232926d6261854122e510fe215843e926b136c8ca471b926a1d9236bc67b09691a5e38d8e59054a39422c0c581083a0f6a16ec1eb05ba088c0008e1e8cc31a5c330871b0dad210e075828507d22bda3d7c69d0db91d6616c81ac86bb027c1ae87588593458442187af059126ce05182869363159472e425b85b6096c1dc434385a60d0c1db49afa3e217c24d6d12b008d26ae82083f4854319e4150880d0909015605e805493533a4c92149a78c2e070430d49a5883a162c2f949a38f423cfa4cfc54f26dd267673d8223086a41b2231c6c7084218941048e970bea) (q (ReplayFast.packedGroup 6 0x8d61fe8d66832724b4381892a816741043a982be8117023c183808f0426022c2f5883a811710e42dd808f0426334c47082c3084a023c059811919a601cc10988e1083a022c1fb85f10b1215cc076840f0522033421c85bb069e0c2c159861905c608d422d830f07aa064c48d4235887216ec88982f51289064e11a81931cfe0f346ae8b8a846b09d41e68dc08117023c10984390b7602cc08c823511c2022c161cc552345022e04780b30232103c16182130be208d4470873b0b120a4406684390b760d3c18582b30c323aa471e8317002a01fc04583f107e63954881873d0acd0c5e2c48425019a10e42dd8017095e0c3c3a287ad0c2e0fb44af430f8ace1cf42338e54861749940474235887216ec8898425042608fc18583e9046a44248d140b3811e02cc183c5e724c502ce047821305220c1c1aa840f0586033421c85bb0be202cc2c489a708fa01fc72a4307811e0a4410985eb036502ce21c85bb2226023c1488213150e0d5c6db808f04260a441ab835506d62a1c4c88235074a056c05942c3852210e403e810d26a2365423e8af51506102c4b78a151f12258211bc45508a212e2047c5bb011e08542129001204a08dc0828a391e8d08de0478e3700e20b0c2c4808f084a033421c85bb047e18844ee83e9222643443278e6b00fe0c1c1468017046e4102183c589084a10e44ee90d1047e0fa406685bb0c42444c327807f002e10e42dd86212226085471b802b035a404412886ed1ce50b0e0478425042a10e42dd8a990be6434430f8e0b140103962c480cd0b76318a047c08f0c3e334c16186bb01c90b861d083b08587235c04785e50c3e334c49880e50cf619f438285ed177e2a048f28ac881cb235c04785e70bd208cc2c480cd0b76429c5c7900081272bd404a873b1c7a06b2047c0e503fa16ec21c8cd3011e238462a8093011302240d6409383fa334c470808f0b7610e41b6911321fe334c2dd8439011e07f44708db6811f24c40fe80e519a6238416180930112023c14684390b76444c46b8589019a005c82087b306f20c641f583ed025612ec0cf42c383fa334c47084390b76444c46b831703fa24c41618ad1181223ea161c1fd19a6238449888d70b1210e42dd8a331eda23c447080cd087216ec03e83191c8206b430c82e305c21d1439e80990c2a129424a4245848a0c84474832711a1091644f889d064622ba072c1fd087216ec8898cd311c20b0c14680e506da410400b8e4100f644ca072c8d7058606a40fe8cd311c203944988e45067e0914450830706360c3c475430791a60c1c46a48a19142227418288a29c8b235c16181a9051a07f466988e101ca24c421c85bb222639146fb8e41134e0dcc899864d208201ec7894e45848a0e8445088a3061222ba122c24509ed0b0e0fe8cd311c210e42dd82c31b6f06b462ac2b305b61862161c8d703fa334c47084390b76444c16183178bd636da18ac07f013611444ae42c391ae07f46698931058628cc18b8ad111460c5444f4a3389ee28cc8f8824591f6236412288ce8587334c0fe893111ae238407284390b76173437f82c311e337dc72081ad0c2e1cf41b982a905c606f2072c4390b76444c2c480cd1fd6039403e8d9508fa380480580af232a4a948af42c391f623c447382c312551c2638488fa98130c54473470992521c244964ad191aa391446d4a3f914622bc18e889c9467050c386c92b12521c3447d4a158e7643da4f4cd6902023072348c01d1f850b0e34882c29263334c03648fd87fe0ff46e0470592621c1456888fc92d3066451f81a0893b0fd424e83f292b325a44f48959064e0c6c50a452f8872182c2974a0f88ea0272502c07d08fa4c7247bc6812431235e500828d19a63fec0ea81bb1c8123362b38073119a23dc12288d681cb01f407248df871a285a18cc37922260be4982430d854e18640d841df861a077c184831911bd1f3e3e780508c330aa430c81d486f30df41bc861a940307f40d949e986e2050a12dd11304b60ecc75f8619837a18621b8c9e906e231524f4c10101ea34423e7d3350f9e31121e6ce7f079a31146238fc718210c2e21c830a81cb3fac0724803a0820fdc39d88031e31264611f83e9046a025457a873b0181260651b8a330e12285a1b8c0f9181108de31082371ce61bb47314235802a01ec80881ad051a0afc11a8f8e86170824035837081670afc820848d1ffe02ca055ca01015627a4502830b141d25a64c88969063a2602884c1d32082005a500c37f140202aa882cc151cfe34da87fd317002d0dc631082371ce60dc413850f7a316410478c4bf7a54a465213ac27517ed3a9e010843322223a9c03050ed803621d282bd05721692e360108ec8807300e45c650e182a61bcc29a4aab884a3ac45558056a1bf080c8c250d59c5214e40828070a19f3a8458b853f0a9610bc66450b182163ac2857c01f07e9429e7f59000a1231d942804b61a2ba2d843fa508d8186438a843c3b504e514be29783f482ff03dc264817e919b01cc2b388cc8b0310042c05083899203e4858507794f621fa838c021133141b60a0853f16e141a607981310866150c92f878f8f221e3c6178dff21ed3a3e7478806a0b725848fb4e1783ce385a717c2191c5d3ce629f84c31e72464282cc291023202f488450578fee3bdc76e5055820203dc6335049a1c6) (ReplayFast.packedGroup 6 0xae45028370831b39dc1e682a70f6102ae2f885890b061a8c1dd808b031a074c6f8868b0352024c15a83eb143e1dfc7e882710156146c4c7818b093a064400a809487d7050c05583731fe506361368231011617c42c1826d0c661b9c2c4858b244e1a8c1dd818d143e050c47e8193045e06b40608e01051a383c4ac84971355064e04490ff035906363ac8e76831306240c681928777282c1dd82bb056e022c977823d1c810eee10992270d46384c04582130d4617c41dd83ed073a0fac72043ed8776084c2f885890b061a8c04583ed15960acc1e68fd116ed0fb610985f10b12160c351808b0df60fac1e681a924490f36036830707990fae2c18633047a0bd41539195091226aa1e6c5ed143e0c2c73b891b054e127c256858687770ea49b382130be2160c351808b01264cac31982f5232a122492889aa8127074c6f8809320210ede2ac84868763246c494870712590e9626386ac8743132483443798b823c221b6c3fb16d50d660fe88ee86ab1084728434fa05638ea1a4c041162903a628380e88547191c15143459b52488a19fc43708250c9e3408b4a8647105c5c7432187f61ed218dc43709250c662118d8c862f093c1ac408389b2020a18ac583158d04de00c8136861f10847f442f1807a2622172c5811b110b8e171875881d3049c07442b183ce256a157c3fd0d410ab61fc8efe854719044df429981162c7a144c42d24ad09d60f98946846f00f428c423394da35c2041c083092107560808fc2837b119c643415d92aa05720bac2ab057607520aecf6d14522802070c4251c210336037891a8133397433280aa8117022c14c808b0b7605d404c815d019a0a8c156823312ee0eda066c08b0842033404581750132057421c85bb077a084c3a881bd0556038488f41bd8b7605741de81bd1ab1057621084390b76188410486ef1f92444c1b68ab10b1209d41dd409982ea022c4e585cd19a6026415882a3055a0abc50c87a7029e27d45d18add15fa05740ea8073039a04d445940998116108404c80cd8c3e353c36389b68133022c04c88d7139608dc0de409999a605d404580cd0b76356436991cf0b1201cc848843905560adc33d867d11ee0264382801f16422f545df8ec915910a0646388e9112e2944487417582ea235a11bc2b7046d09d606682a3212105d60fe8589011603340ba82b7055a42420bac1750b12022c4e580cd046e1c6c280808a846f19047aa8f6c837b1624066909082eb022c4e58421019a1bbc36991cf02ea06f41ce83a700da04842b080b32642260c25482bd0ad506f604581750242473c36986ef042616244e58421019a10e44ea81bd056e0bc43b2918d232906f62b081210da61084430850f0eca0af44b784a902c601b40cf41b584ea0c5c1878e571a810396199937718f9023e0478cab1a6e04c467e408f866631ec09a8c688117023c4aa81b519a6022c0478213087206f45708281046e0394172855b0e4e0efc15b836f0916071429d4237811e022c66981bd0d1e0a04036821315c216242c581b5019a16ec1728e7718c6179411b83f70ab6400429481c50e0a2c845408bbf17363c845e742378b76023c0458cd3037a0a0421c896f046d06f6669808f087216ec2f391130502022c9528992836b334c045808f042603342dd81b5037a17cc2fb82330d9e1b0414483150c9e0aec0ea8eba862b13643c141bd837a022c0da8659011e334c1408cf50b7608da0dec08f036a334c045828105ca03940de82bb03aa49920dec1c5104606f2172c5bb055608de3c181c589b224d20dec4392082122c299852f0a6106d60478955011e334c140808b0b5a103c21c81b50a621bc45fb41b58916022a059c4390e7625bc059409988720fdc4b78802812712344d5408b811e084c0458ae10126026414084390b7640043298291035a0b6c0de40998126023c04580cd087216ec11f862118363f244ee83e9222616241a48345062a193a049c093011e084c0458ae10ace0c640618b771f6a1a9c7ed40938116334c172808f04262b842dd81b519a6023c109808b15c20b9411b84390b760c640e286c10bca138c7ca845708a2165450685ed0522024c04c81191c7a233413ac275270a351a0e2ccd3011e1a3c04782130116334c172823706322b842c588fd0ae601b41488357069e03b408c86a70f5a056c2718455038a44146ef8deb18b63c846e6431981164002172c08f0b764292140c21305460abc0ea91a2846f334c047821301162b842dd8281036b17dc36786c1036a40042718455124208dc71e81ae8503334c047821301162b8421c85bb05ca179480082811f290c3e2a485411a7d0a062f282130d1e0a0403687090df2185415983070616246a172c2e519a6023c109808b15c24004506829106ae0d3c08c86a70f5a01cc2718fdb061e1c1422884b2861f2424481870f11e90b96669808f0426022c570843907ee25bc18c86c111c24654800845508a20fdc18782e5096d0c6621c83f712de1624669808f0426022c57090bf04664004506829106ae0d3c08c86a70f5a01cc8ca8fdb0e0a11444028e76862f15446aa85451a910c3e1fb84b4836b397434581b4837b0acc15481d5037a06ec30e430b861615042a58d74861735f42a28d72860f233c46c824111b9063e0c7854724dd064e0c9891a858724a449687011255)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263c4d7826c854b00748b840938156064c37f808b1a8a1b8c15d809312f20ef47eb82a51441024e0c980ab057625e40fb842116022bf482e80930b120d642c186bf0587364c32742bb8dfe159c0da808b1a8a1b8c0d48a370df63f4473786e7142228d41848d3100a103861de83068157038479780aa82bf0aec0b640ab8156057c070823f0a8a064c37f82178ace05a6506816c82bf05a4371819301c202ac2a2815f0dfe022c16182170ace2c441aa838d0fb231e21aac23f077a1094183ca21040616a210bc4250dfe06a451b89fb071a16a4111821718f10b0e11f81930dfe022c63d8af9044627ec2b38129077a28ec51086e713f105a60c980e10156022c58e8425047e15140af86ff02d204a41de8d2f071a285c15ac5c10406409428285f482d3022c11f86ff0ace28341de88df1a5d03860c980ab047e038404581690726151437f808b019a01bc47d89cf077a4a9c37e86d3058624b4462849f0a42244a0b4c23f0856151437f806f056a11143fb8f6502d230645f186e3044624b437388dc856b303c63d8d3b1066088c3e0918881c302ac11f854503261bfc2b380cc8157064c15a80ab060e27f437f808b184e302c37180e118162f94037835e860f02ac5c380ab056a064c18340e18a8a1bfc070430783ee1bfc0458355084216a4371830686ab10ac2a28c1917e611146d6813b0ffe007c3ca8355186a40cc078885f180d0d5653f80e88253404c09482172146255a1a2c2eb254e45044e042eb938e416c51042bb884215b2055c2b503261bfc0458567015505b61de8c89142d038651b81a90df63f4495386f51cde0e3c1c2837d14221a344c7816d138502ae2a286ff057602ac070416d826a05b4175893d0f8a128c255880b1462207c51740e18a8a222c44486ff01c215141a2835481c330646a6801b07f62b1486785b10ae6038215dc54502be1bfc15d86e3146e1bec37a86e706fa18e44e182a3011d0d562158545229a1fdc3fa8ef71bfe484c66089b919450d16215914d0fea37fc9098a0d17e50aee2158caf1882371c69d813b1cf21dd43c98a55141a365a074c20d01d10ad615a819305760d543718421008210ac2a286ff011611143fb8f65227207941a24321841a007422291690fee03b43ef832086ab064c15a82bb0dc601042a286ff01160d546458d1700de03341afc13b26890d56371842103261bfc020808b04120d162d4830780d624b215dc42b0a8a022c15d801d060e32545aa8d2122d2265c07d81e501d213da183c01d085615140458307088a45a43fb87f501da03ec7b287df1bfe44e40f283212426328a190d2212406255a183c01d190a265c0f283f91f162c5a15dc42b1a7632bc5cb84451b5a04ec390800101f6265c6cb81e501d10ad62a281930dfe022c2b382b501571b8c51b92a71cde02ac4c742b5832610ac2a2808b056a007415d834522d10aee1fc843f0fee1f7c7ef8a8e856b10ac69d8caf1b8e464409d80fd0e410a9e07b9168854b3f447b6421588420d620eac3fb1d3d064e37f821503262e8c02a4193961608541528193054e0ad437f82bb044625e4028838d03aa299c02a41d583ce0752170c6fb0dce34c215ac2a70326085437f82b500a201545ce8e1714cd0aee5528054856b24ec02a42a78dfe1734321805483271bfc0c942a5842a1bfc0458bb300a909c666a87f6848b109410185c1193617d45ad869d1cd5085637f85cd029e01520eacf5d227106a651b92a7142d064e07580548323129c75c418d8d6a07520aec4350282439c41080648133027c1ae405580aa10948128a0b020a0d62042c981010a1c443858a40810b260451087071439015604c808b00aa3db40fe8e410d3a0dcc6c1823d05720aec153815d20ba0d54042938082bb3db434e815d24ca39aa0c4c11b0ac2293c061828d12d1061e083938281bf0f0c27940998412026482e805501323f840c386d30842082404585730bc63db4720822f046242cc1ac818d083204248d480df075e0afc5cd8a81177e2f7c00e8e4881bf042485991a9046215cc06f81c7031240420c3c05501321b4c2108209011639bc7208359031a064412a83b1030e3b7a0c8c42106b242cc2e084191c823db4045870904a2037e2cf810907ca1584061801701be066a0c6ce710bf10266104805501323db434e8e0b1cd606ca04cc0551eda466472082310b82447413a80c31b55015602a8421012717040fe85f4811b2b2c6c1405580aa109410a8df880ab07f41dd8099031a1a8c046896f07ee024c1af805483132b245df832117350156320922701164a9c0d680551eda43143af884f030e116c1d88a81179e2efc5ea87fb0285024e15582b703220ee2046c5f10b061a8c04c83bb01160234718839f0125023604583bb01324a9c04689f700da41fc18385ed09ee062417082d30489023604c83af073e41042f885890b06489c04592a7077606b402a8017011a1614044901b0c9e383c3548a4926f1064612a8e40831b397433285890be2082471881b081330eec04c867b0cfa287c5648a81179e2efc5ea8143085e040429f91691e72007422d8fa1173502660fe809881571bec37a82a50c7239da04cc0ab0116266c2f883bb015601b451985890b061a8c04581910e1a02641bb818c832317c41dd80ab00da28cc04585ed060e2b2c0c9823d147e) (ReplayFast.packedGroup 6 0x9b41848b51002607a40fd83ff0802279a184c0ab05c301b415242b58202479c3b587691d5a38549648a231d2909b615a80ab04da2474156cdc9003621d4662426d856a02ac17082ad00e238b418383f90afa09b400d8ea0860f32ac886821904463c3c6e542ad9a6e3204156821904463c3c6a9426d8a9a370c65e82ad0432088c787826c85c3247415ac0ab05c2354462b82b51b920fe400e8cc5085e2c5c4d68f4285d7100448242e181560ad416ec2dd187a43745f742dd8e6e479465542b5815601cc152c401145909b66a9854d1bd1085e22d8655160906060f4801282d3157c897415f8b66088c21a891705ba167430240ab9aea376c05581811b7502ae0558ddb1bbe3cbc6ba8ba71746311c0af81691a8205b62b18dee82d3004c0f5838b1ebd057e0af86cb1319057e0b48d7481c307ac0af40ab815605b4070418192ea32d20b6c18102da376c6e980131646311c20f81a90d322b5a0b6cddb16ba05b20c0cdd31aea376c0c08b5d00261ae40f481fb13e1064e3bc82368303376c2d98dd3188e05b4760801282db311c6ba8cb505ba245c0e39314815735d405581811bba374c6ba8ddb02da374c5d38ba30326376c009821582023e443b587691d5a38549648e950ae6116c20083dc8327064c62341a98dba392c7154193883e3c5c2e38f4703f61ebc34e863d0ce105b66ba816d16a2311c0f585c703f23bd485283411a0e03dc4b6418181c2377c0c08dd31aea376c00981e90d7227c40fd8ddb00261ae4036892a830326546ed816d9aea13f40b4cc4703d601bc0afc1f911b104a62be92c901e340f441540e19aea02ae6dd8cb512ea376a049c6ff0326024c07880e901c202ac6a081b5042d038607080f10dfe064c07481290aa205b40af412981c203a407881930dfe159c2a886ff02d1038607480f1032604a4055c0ab01c238920b6c425056904a607881930126347437f81b50ace04a400983bd11bd04a650680e981e2024c0c986ff025235046238d75072603a42e08979201a0ef40fe89de825303c40c986ff025205b41de8c8900de23ea0b6c979032603c437f8567025215440664129832603c4049808b182a354c68e8d37106610b404340f182522e1c09484210126064c0788d41188e06a4009838f02da060429e846f0a1506060c08dba82db06a410a812882cf10d483340f18252024c04580f102da15440b38013071e09b4152935d0ae60aee21682ab80363662152c01318b2060600e80fb008606043b4426d871e154461e8dcb14de1ffc3ca826c82cf08fc1f486d3041a47e49108ec502ce1a8c2df85bd064e19fc6da83ee82db04a40498193011630546a98d37003a10b4522935c82cf08fc1f4820d02d903c6094823f07d2024c0c9808b02ce15440d48013071e0a9415582bb01f603c460142bb80260e3c15d8c0317de154409889ff14dd0aee00e83248557316468984490ed21e4c91c8131198d0a961c78551187a372c53787ff0f2a023c91c41a992f204a20b3cc151aa634dc5868453085a059c29e81a9002603d4122cfa7100d06a621086d3041a47e49138cf082cf0074190878d22d104a604981930dfe06d42b380e9041e04a437f8a0d002641f41c78a1704aa0912094c1930dfe06d4049808b1aa635046a48d37085a0fec50690b10026420c22940e983261bfc2b381b500d6246a071ccfd10b232aa049c0e313fa024a070c20302263ac2055c6d3140604a433d86ff05560adc33e83bf143d024e05581930126038c07480e102ce06a44bc86ff19120ef437184210116288434f86f51cde17bc31c8645225906a60b386e308421bfc04585a912f20ef46448a2082cf022c0b38c4a83031e4c1364167811635e40b38d0b07262edc5d985490352079489c87690f260604028826da56a48e20c0cec5214606020d4c3930dfe05b402883bd03ce277a0b6c4210da63b1408a87510be21b44336901a82cf4964733844881c303a40718421012602ac0c986ff011617343218dbf170a359c371839302ce04a407041679ace0e4c6df86ff0dc601cc95440e981c62e1c04580ab0126038c074819312f201440b386e3071e152437f81a902da07dc210808b0b524ad4175416d811625e402881670dc61bfc12f80e502b607dc21085a9129e14146fc4167871e152462580fb100e1da43c99239025a04d476f8d0a81d3024c05586ff0326038c0458dbf0dc603a4028838f02ce329c09d834482cf02ac04986ff0a92038c0458dbf0dc603a4028838f035103a65c280e881c7024c2a481930dfe159c071816d012602ac0718051071e064c37f85670a92022c1368425041e16a40b38dd70dc6286c659813b20b627120b3c6ff011601441c78549057603fc0458167197109b613680930156038c028838f03261bfc2b3854901160aec2a4808b1bae312c26180ff0d6a1a42136c0930156038c0288db901fe329c0b3c13b2426410c81940e38156024c0c986ff0ace09b4045830701c61b8c2a482e1146d038e2a4808b1bae35e42618a0d189603f415290e90d561da43c9925920122a24685812d016a043403e935102ce038c19a9226860f152437f8d671b7e0e4c15dc6e3035109b60c986ff0ace024c2a480ab0116083413686e31bae36fc15d8a0d18950aee371854901fa268465c8f51021a342a136c6ff035228dc1bf8e6f0dce)) (q (ReplayFast.packedGroup 6 0xe662b1811b265211bc0618e4d0e5612e40cc83a30fa5078e05980ab03c60e645be8cb71a8604ec6248f511a12045402881e70321045626b811506e23b7a1ccc1e3016602ac6f18f9f196e0f0c624801d073234241dc81e7160a0f3636589948773050421980450ec637fc8478bb100c62c142d88bd08733312465b8433175e008476f812d032227440f28b05075a18c20f1c0b303c601c44ba8e2d003625ac5f543719b2a2c0c92541e381660e644ba8f9f17d505f600e903f008902ce0b680ab016605f46e881e3195909ce22d92ae83c736f401081e31b5a34e20f1cdbd1b8a14fc5d585651722073477089cd0fea0aa41598dff140a451467f417d816605f465f90ed1ba905f605980ab03c610ac29f827300e243b464183fb229a42743fb87ff17e21f7c3ca917908b649cc58280ff0716497c0be8c3318e10b8609d8b7085bb103c6ca42738156078c29f842b016609cc8768ccd07f645343fb87f90fbe3a642b2917908b6045c061924d255e31c458280f9134109ce055806d0a7e0b820f1c0b3015632dc21981e31a86150c09d82dd04e6018c3ba8793234a284c58242e3a0a2493216ec2dd1a85078e05580b3196e078c1398cb707fa0ee2139cf49044637820f1c0ab0166312400e8cb7086600f426183c3004224dc68481e31bc239ec3b88f650f7a44e42d881e708e1078e00e8021126e34240b28bad1752171c852805102020ff459240b382da078c059837104e632a401083ff221a2f2470f42738166078c055827300e20b8a139c0b306e2078c055816d23221fe474c8273000e00347934273a3221fe474c87f509860f3465883ff039a00dc1398caf0b664b74001803484e702d48c887fd0f523c3c11d8219048e092c0f4837f19320474088911d04e50f360fd91910fea37fc261866f0b62077410c897e877f369410c910c85c721c4171438d9a020d446cb4371816602ac186c42b25050bc600d82ab07f64a248d942e390de2b140fd8f9b11b203b42e98e6c81cb10ac76c40b382da0dc46dc81e3015602cc699807101c902ce055816d03c60dc46e08ca71b7210cc26181cd01660bc41718dbe85e300f42d98e7b0d4a1dc400387bc85c700840fd84331e1e171c10c8f471d4e2f04173800503d2035c02890d919f102ce01e8db917022e141fb8565016636fc2d987d51cf6267417881e90ee2166c41380510f7a175c08e888b09e221ea059c56503f63c3c2e384390e7602cc11d8f4701820ecc17184bf0c1e0c3434e8e4b07e600547da437182da0dc40f180ab071a01c44ba8c7d01cb3e6c091810b00a2039491e438d83c605b40fd86df0afa07341fe8e19104a007c1c687e70b2201443b0811d238e10341fa83f3092e4aba1ddc3c30327064c73d43b98042006c21980611d4e43943b8438d860207a435c89ef071a27c2059cf0f047602ca1d8c77100c50ebe2089028871b3c5c33341e383c602ac1c68737073e25d45f6439f8a7e10ac157438d83c605b4055806d071a310c61d8be90a7e008448d8dad0aca303a1c6c38d23ca32a21c6c42b0a7e00644c543778aca0dda0f1c16d0156078c1b8838d073e25d45f5439f871a0e661fe8fa4871b30e46538d33070b10cc1ad437b994e484c69941e382da078a1bbc1030331078e1b8837700da07ac00c91750ed61d9c3d48e3306f6014476081cd03c50dee03680c3023238648718dc086ef2fac4ba8c3886e336e44ba8cb286bf14fc2a38d4a86b70064838435587fe10042b28a24868b305c9098bf085c30b842b2891a85c3317c8f28ccc8007000c0038ac482db2474170816c8643365470041e391b216c412388cf043205d415982a9034e4cdc0f18a0512463d542e7869d125500e601c90b4861b1d141bd874282db05b427e80dd02d906962b18121075a0c84803865482db069462480ab02da350c18680191d0a0fdc0e69123196d0d069078b04861b0694055816d1a86375416ecc4921321d8c6ff9213196d05b60d28de305ba37545d78bab02d90b760d280ab039a312400c8bab175e32dc0368021126e233c68482b3055228120d2c2dd01ba0692156cf33205106967c080ab05ba3b4c02881e9039a0ab45338c4d188a1ae40368beb11b2233c495843300421f5415981a5034e2f0462582190872171c62a8edb061a186c30c869d1c7a1c7471380d903410ab605582dd039a3b4c02881e9007600647c887630ece37fc74c82151bb22e7c5ce806d1966236446782ad0866008473c82b3055206940d38dd7006204b421c85c7061a3c12193c101064d0cd63268196864f466c5b743218ac61b2c57b42dd89fa0b72184c13b24790b76039830908e60734467840107ba0f640d3840f11b2400c16e430988e601cc0f588d908020f740d38307839a233a16eca6b14ce07a45e28050855b37fc1568e7b19650ab62d988710dc909b610c8b06845b10cc4cc40ab815608b46c2826d1ad64374648426d815608b46c2891d07fe09b41568c2300323b4c0098fd50d720e62156c07305d509b67c08d7c845b02ac11682ad045a09b405582dd060e15f40e68e19218625d436f801b055620943f281e919922acc00f8e49080a10a42c88ead0026331c1fa83f30bae04744bd83ad0472214c355823b07aa383a16ec22d05ba02aa116c26d01ba02ac1848c5723ca3312011c023004a0d6c11643098156) (ReplayFast.packedGroup 6 0x20c43d58f5286f7259c02688d486d303fc2a1836886d70dac1b791ac86d304ec4dd8db086cb177c2ed857308123c041ee4355886e1e821a5c6b90ed61da47568e1506963d821a8d22b19de0d062168c9480c710ac031415f83ce07ac582404583d6057c022430d83ce4bd2170ce3525910b5e39691c2855f18bc045862c852b108461642018b820804814428185ea0a0431b86d4850307e447082f50daa18f431d889a84e710bc2158bee846b32641a88c68844f15f475041e3a26625ea0d2cacb23e505f61d3839d057d05a6217903482bf057c3b540ab876e3ca2047c295141d018e2179372808f011c6c880f519f5011e08089f2800302ac0478001008e018c68f891d00e5018e7978d7f123a35dc29f842b192635b483683fb229a006c67487f7115a1f7c05a930d22f1011e055808f0002011c68f80631f0201ce6bb854719260b846b64063811e00046bb8c25008e347c055842b1afe0d6c6494047811e17b4023806d0771011e055808f0bda00040238d7702d235fa023cd771afe14fc0b28c2516922d346498d6d0186159403683fb16e23a245924001808e24740004047811e0004023806300e62df46b440738156023c000804700c60c345be8d7280c702ac0478001008e018c039830d191605b609d80b387fe3a02039c53f08560abc68b40639a3232346b38b31166a00a40398050805310cc2a184c322f600a440885b3130d00a609d84c322f603fc40888191bfe1fbc4c387952072009c03185270b6a05ec01490cd06d2089a023c001011e17b405580b3008e0fa40b68f8108022cfc8ad8465191e443410c8d7a82db011c0b4c53f06a902ce055808f0002011c05981691ad2322c08f83be82d30c3402340b38156023c0008047016605a41ff90b50fea37fc6458a8502222f6a0b4c39f008d02ce27b839f07fe1ae429f84c3216a415c3fb845b1dee0d4427c8ce101da42e2023c0dd008e359c6468073846a008400d80730eb61f7413983ce80e737fc7f292bc808f3e7c6b38c8d09ee0084219801b1ae6045c11a80470eb61f744088695079e01d403e8ce306a213bc38f40479bfe26c40304001811e02ac02380b30002302c03980bd054a307205ec3fb00072e345f24001816602ac0238001011e17b40398169054a05b42158003017905b668b8d1b003a0fec072400381fa151c2158ca522d239b42e9800281cb15f489840b3811e17b42b28001075a02ca05ed2e31ad102ce03680a8808f000404785ed0156307c02380b30d9602f46b3841b166e0fa423c8127058e20da05ecd19191a3d4408a8ce28167011c055808f1ae6307c68c80bd2131011e04780010bda011c05540a981864c02023cc1f003201b46468021008e06946b94047926e338c083908c8003023c2f680ab0002011c0548f810856039460e40a9808e359c05980a8817b1d8c6ff9213191902ce60f84f70fc2338c0c48c8c808f011c0f180bd181613dc61080ff016613da05ec4f701c2346c93589e2808f011c1f4842b09ee05b452b8c21183a130c35c853f088a39b43fb80ed117e3bdc27a845b109e02f450284cf1b2905b621580e59faa2392023cd67183e13dc6b981010d723f5402387691c2a42a422d87631bfe1dac7568b3702ca0fa4646806d1fe22a1410c812d08020f742c683d90ae6103420893271af21cec30d8edb03ba1bb43d781ab01820a02000c08f01560004054816d181603945f240a9983e323468c8fd502760642000c0a9011e02ac0be816d17ca10ac1fc9183088600043fa82d71bfe3b8a16bca5714bd096e1fd869a82fb023c60f8fd502f902a604780ab0152078c27b816d1816308407f80b283c713dc6b98c1f1a32130c7ea8543064d05b621592e281c33f54261853f064d02a6055808f015203841cf8c2081c310ac7ea808680731ae4080803881671ae473640a9878613dc6b98c1f191a130c35c8101003a3f5421980490ec61da43b68dff1bfa385411b84fb1af2116c9988ce310360504069800b05ce3d34032408f815605b405980e1011e37447978dbd085630fc05481e31a72151c5d08cff01de47020f1c3cd015336f42158c3f120223946de408f81663cbc0b680b301c202a4039808e8153078c07080b302da02ac036825b05ae02a46218d031962058e36c8f90815304842b186cb075a0674054874106fa058a16bc06d085606946218cb11f221d8c6ff90851da9096e03680e102da02cc05593190732310c6818cb10312050a0afc83502bd078e07080b302da02ac6e08c3903d63ae43b18dff0ed620d45c08ca700da0dec219815f1cf245147f885631b7e04b467c82190b8e13fc76a8f6f021246a400a819d03c60772047cf25011d078e2e3843922260e8c1d98ebf04b644cc7c7408f82b6023c4624189a11e1d8c7e240e1816602ac0f180e105ae0fec0c48071190648343fa8dff06820d16716834486830fec90687f70fbe45e422d854708560d940ea8c7103ce0d020c4c1e301c20b5c66680ab01663e7c215818885af43b40f1421780360b5a0c4cbf1003a021c1fc81e7042e29e2070c0e11e5e02ca070c1e3015602cc070873712ea06245fa43d5804236b20c4cbe30a8e157c06640e183c602cc0708189079a1cdc5fa40e183c601b41ea818901c20fec3ec802118c225f4860418987aa01b40c480b287ab01b405983b9a632))) (q (q (ReplayFast.packedGroup 6 0x648c8839b007616cc22a81430aca0ffc1a943b387662f9c35c85b30bf60ffc20083db17de42d43fb8ef710523b7451185d687670f3452d83b2879b00842d9842d0d720f32238ca7307670ecc88643cd88024194239841107ba15cc2eb88271bfe48a2099c133091a0ee67f183b8851307dc2e0858b1c820a244d243b9804210b453b85a70fea37fc03083b384321dbc119841108023da2099c12f02650a261298f7e826710047ec83cd160904be1f48ed300d60ee4248847117c616cc2d387f7105219e43fc8e9914961fd42a683ff149a0bdc1488be109920a241d9812f25ba001c4348133058a00d2238c42d0042124c8e58dad0ffa1fd441a8dff00be04b424385b30b9a10b42fd840110fa11c4516448794e6121a249ca53090d124621680191d2e124454584868923008421685cd0bf610040f983ff221a28b48d782190c4e071c1d5826a890f368c0f98efd2346005488443b99da601ac1dc8487091b3f8c5f8448788023f6401085fb182e15341ff8dad120a240c62b84718ab2189a1dcced3003210b41dc8e971fc6320a1dcc019085a3a5c7f1801916262c3c1ff91cd077246ca232c10724910f6e200843722d6122c2ad91bf12de00b47e7859707b619142078f7d0a62054c37b930901823b2a22ac7f710523bdc0a28a2326790b9620e840105c90f9603e8ec2826f15940544039808e247409b803919a61d2c2388021085e10041ff84430fea37fc02f812d07ca31642ad916b237e11547be43e588e20ffc21784430fea37fc886821914fe451460381f103ba08cc20b846507c911c60b2845787fe08ac209853f0986148a22ac02d1f9e1282172c43712de0b92228c3a9033510fe07b8fc288530ffc00c842f0a962d8496343bf88760efc200896e84570064010842f07fe475488687f70fea02448d98f651bfe072c43f805f06ce027c11543ed8ebe13048908da7099d0f96244916c86a714fc85a888307d900e60238137123a0fa401c835301162fc41ff808b15760efc66290b50fee3d94061847310fe213c638403999a62fcc1ff8d61198e00e47698ca2864f07b419343bf88021cec21c855b091646fc870859301823b949054137923a01ac1df83e5085204dc7f18d56826f022c60b8b0f16260ffc79d8136885310a42178bd71fc63172214c42f17ae022c010843908020ffc8188e811d9230140968c5709ba122c8df853b0c1624121f2c08106a615340458bf121323d943fb808b08020ffc96390b5120633342ac8cc4877f24741df8cd30e960f9460c8b1b08270064010842f07fe47548d783b9877202421f2c42f17ae0f921fcc48b0ab212d21f2c859180e29fc2a6802107fe443455b8ec904321fdc62c8ef705ee30d41c4845b22de08ca1dfc91d19a62fcc0658c8486a73f8c6654235880245ac6fa816da37e00b47e740e38802456c6fa841f237e30a458c40a798e6022c63840819906022c6424047808e2c241f4804702da0204272823508a613241a988c91a4a2e5469e80a71a72083c212862511dd029e0408453099213941a988c91a4a2e5469e8c7b014e1ae410c8e6d1e1a038c52c84171bee0cfa1a9c08106a6283469c435398f6114c2d980a7043210b452c8da505ce03b47c983e4846b0fa4023816d01020d4c27288c907d208d41df88590e6a33fa1dfccad18d2326421284c9172a32c4312835886a7020411a854d085a082c5068123195a33fc0108167099204c407987710f1e05ec43b8ef706fe0d4a11ac54d23121fdc77b83bf046a2164676838908b620a44a885730b661fd41c680e315b2029c10c8f0d040e06cc81b82971e650fce1288da4877f082c2a691890fea1fdc77b85b3085a048c02d8411077e407405343bf98d213240798f930522460427c408181020efc4a68d38877f0204085842d23961fd46ff83bf004226c489b43bfa04a32b2040c111085a020408583be814f00841f94081954231ec64c82070a9a472c07f86b90fee39b477b8829195625442b98f311efe40440aa8081014e35921f9c42d218244dc1fb87771bfe20d43fa92d3239646442c891bf1a6d0f660e3930e871b130c4c3416d808e2c240b68cd31a760f6426e8caf07fe2dcc740416d871a2c240b6808b195a37241ea8d38871b0e34669816c87db43bc3fb416d9b9634ec0b68cae81c7038c69b43d99a7632bc42c8d00871b334c0338dcb195e469c7cc8c310a7e0e3407688731a010e9e7e881f716b5011e1d383e9008e2fa401083d9181e334c62083ed1f2e44dc6ff87f523e90fb66698c410a9a00842178c2b14c6139461f8abd0b6621648c488811b5a2ff43fb81e5187a1edc41485d710be15cc918904087b300846698c4107b230fc7cb913707d737fc1f2c7f50b4d0f6661585b3004210bc2d3910d0fea08646ff81f103b61dbc02f82e7082e04b43af8bfd01f23e4a1cecff500c1011e065804707390f3608083b687732d7c3fa4047885a13942d388e50fee07947b2883d0202011c4888d2510be3cc40158a04873b334c6cb8101107a3d943fb8cd307390ede5ab883c874f0fa41d340cb819642621d9c7ff0f2a1fdc6178ef701e649748be817908b62d9a1d3ccd324ca368c0e383b324f20edc53183a6876f00641ff85a723661fdc5758c6887672e5c1d3cd9d22110e8e7c98762873b4754657437186e24d421ccd2910446) (ReplayFast.packedGroup 6 0x419a059c11320c1017e669805e808f1b1c312804680bf02cc01c83e900be09a403583ab04d632a463d85a70fee3d9441e80fb01de32645d08c6884d70c941d5842d003234d41ff85a7236623943fb87f5038e07947b28dff107a25fc07682191c821dbc137826b0822105c68a86268757371c6578d3b0756481407d80ef1b2e2e8468043ab825a04ec41f8dca86a7154c8de432f825a20fa134c3e9007202cc02f832f04d22e5c18783ff195e10bc00c8dcf11ca07940f691b323ba365a134c3e9007202cc197805f06a609a4550830e84d310842b0820916ae20f40768a71185a01541ff8021085a006485b8091236e1fd405a82691bfe41340cc435387fe0d4a1afcf9712fd0d4e216801919de0d4c5508cad03da32646d18d2d1b3a49921a9d0b70fea37fc00c91b3038e25fc10c842d19de07943b785c9067749147bf432f80be32a46e3842f00420ffc47285a7235e1fd40e38dff12fe08647208dc503da49946c8405f98762fa413e8c41065e303c1ff90b700421fd46ff805f02ce3a92197cbe904fa0cba187c56108de394c08d9329149e030c64b8f7b1a46397425c830f1fce0f9c2b8432f804231045318561221a169c10c87f503e21dbc6ff92e70822172402f847b025a325c855883f01da2ff442d8c3c81670d4c059432587fe0bde42b8a26832b3dfc8dd876e8267100409983dc820f464c5f840b38072041c05940ad9daa1dec11880ac820f3e04083412f8e3e00441ca4107832a04bc00c8107197a0bdc7698c7e85ef2ab497b82f718d9041e0ca812f0b9a018c192832f020e07941d485cd0c4e0ffc0108019236643049ac91b6820f0ea400c8eb9132e1dac3b18ead1bfe25fc10c81071bd237ac94787030e1e07cc4f2869f03b9041e2e68545228a041c6884325832a04bc00c806307560c940f2833b00d60ffc88683d923650cee1d5856507fe46da192c06311c90656200812f00320c940ca8c9d1982330c32d4195825e17340318195065f01ac0da85670c4e246a0cac5cd0c4e0ffc0108019218246bc6778219038e07940f681950a362892192c12f064a327466081ed07fe4daa192c12f00c60ffc00c8443012233bc3fb87f510ae02d40f68f651bfe34a4009883d150a0ed42b280ed25f904be0318bed025e313a169c6010b321c4a097c3ff004236b460984430fea37fc8a28c9f180102ce0598fe31da63e0409740ad815a0582097ccbf1bce0f546a540cb86662a12059c0b301960a247c08019197e379c1978d0f004205040b440cb9fc63e0462840b3993e02cc065853d1fc60b4c20d812e85a70d7c6f3412f88f2142a065c01900c645a41448f81256502ce1448c1717e20f5462b4039819600e40598c8b025e068e7a4910c825f10bc5968b2b183a0ffc84e84128167032c01c8c8b1ade0b4c0978d1700e20c940d1812d0165068e2a68d6f085e42846708131034623042d08cde864b345c645802103ff36b46b5412f819600e46b78c8b004210bc097812d07d6017a097c039019635bc169812f0ab63df4207848b0a6a3aac8a8811700b607fc7a3412f8072322c6b5812f025a0fac542412f807235ac29f8c8b085e030c192812f19c10c9608b80392482427c9b6840f00b6079419d84f7204a35b48c486b926150b4e0658039191610bc60e806d00320b4c68b835b01fa481409883251ad604b4670933b0bd90b4e60e801905a635ac8a88ce116ae2a72169cc1d0042006449b8ce1085e1394061810304f604b454290351bfe27a43fa84f70b42412213dc103018609ec0cc81970aca0b4c9b640a58bda1ac405280f719d10b2e07f80f908a50a9e5e19144819700e448e80ca854b2244737888e825f45146ff87f50889032e09783db054a0a9c0658c76854f10bc5eb85fb15d2115a152cbe518160a940458c25004236b461184dd085e0ffc886893f043204b49a884f71dce2202152cbe517f22164605412f87d205941e6812f0bf60a941538455077d0a9e0b285fb07720a96215853f07da006415383ed0032008449b8acf08ad04be1e6806d07d20a941db83bf08e20a941a083e902da008400c803b02ca36145a08d87168a339c1cd84c910fe03dc27b87630ece05a45fd812f1bfe440474c812d027a17b429e8061075a21ac0cf82cb1e2111c61dc82a5854a0fb41a08470854f0a9c63244718a7e00648b486bd117d0fb65f28bf91dae45121e6c3db07da0ee41e684558bf6059411543ed87da130c29f808b08aa11c464944558b8e1152238c3271b1e13da22ac0190a7e10ac1ff90b51d3a1fd40f28dff19ee07721f6cbe50b8e022c612853f07d20ffc88690b504321fdc3fa919f1dee37fc27b8a850d7204b41f643db80da3f8c152c62905490f361f483bf82da32421dcc3e902da308a1a0c42f06810ede720858b1f190ece7b28c2f24da424a0b6c3bf07b5050e00f916a820f041c1d481f305e611941a6866b0daa172c0f0412f807610b4428800722d1011e2e0937c8073011c0978038826710040b6916a825f24740a1812f076613940998b75076d04ce097814307660064216813307363a5c5798aef08250ece2fd83b317c62f9c07f8fe317e21ae4736835317dd0ece03583b90b6610041d985fb06a611c21d9c03d158a0ffc4364353880245ac8df802d1f9e15a20a1c12f07d204cc1d98019073617ec20083db0026)) (q (ReplayFast.packedGroup 6 0x324c5a68b4920ee33a2089c0390012059427b92810792109c089834f03ca430a089cc95169e2d4c6138a7b03da44e2083ce4104b20d62065cdff0195002608381f50012408408340ab8846047c7518cf30cd2155c268843b217a10f4055894a820f002401c83fb07d2041c08980b90116018c0b481c30316089c642920d0a8e1fdc74f8f6503ca201c2f080fb0da6328a113c3fb0172006c28f8e488317022c03183fb1902331c5ee87f7010e3d940f288070bc203ec369801282d30fec05c808b00c6006c53c845b0ac2030c892830e8227041c004803900360fec1f4827302262fbc0b48be306da48342a385730fee1ff43fa87df106a1fc43f783cf08b6062c5f8808b08422fcc104935f17ea1b8c94f8be11d8a2f9c1c787170e2a166435590530c0105a6526818b061e2fc2089c107007205a401082730225011e210804682d300e4083801b04e605a4669822684df09cc8c14227a3063172083c00900720fec08391930171041e113800904de041a138ca3d1c1909be0048039085e1ba41978e7884b749ec3fb42519abe20fc245852d12420302113c251007220e41138cd317e509469408038844f437401c400999a600220f7d29b197906be217801b07f6428409688a91cf202d43b88f1b24990246217801b07f638cc3ef87f9263e096a004c1ef012200e400d83fb04de089c0318009198e14fc89885732506332c212820f1eb628344a68c85014e168c14f400980c6002400d83fb1eb641f40d7827104b239020d7d0b51e3a3202004c0631612006c1fd8207001233146419131216a15cc3fb87f9107606bc6178e99160a071c7f780ff006a217c005884d18e1002600d83fb07862f3485b8a790fee1fe422d8ef71d324abc0048c6f08a645ec633400987f642dc3ff87950ff23a643fb87df08b61fd42d983c302163b1c926906100124b7405a840f0dca139c2748e4320f63202113c29d086e089c6658425041e136c83e825112490a7e1e1914d053e1fda113c01b07f62c24642854d044d0a7e77b84c91ab630da14ec01b07f60aec2b9820717ba1fe474c8fef16ca06bc1f9805284d309a401c426f807209a404842519c823db42e08251035a0cf43158f4e84d310bc17841ef807202440f7801b04d209bc1788cc11c9215cc13e8e36853707440d7427d8b822b32137c1ef05e232fa134d28303df10bc2168cc083b3006c1fd8226831709cc941409199a60242092c48b0a750246048803907f604940c581ef03b209a4135cf21010109a61fd80b9041208a4031915118e603dc43f921f1cfe3d9422d85730fee030c2ad848b166612e466786250be242b434b833e8453030c00d83fb08862c5c53c87f70ae6116c7b28955109e415440341d987f6076405c41ef87f602e466081d9885e070e0108112832b085c9bf81c283170494048803900360fec13e8c5317e63174104818b1832249c78e903107a21fe460385731d3201f47f78016831709f45f9874b02ca008453e821703861ba416881cb1cf2380c89b41478ae6071c7fd4125885a024401c801b07f60f0c092803b0172033c5ee8e490aee15fc3fb87fd010e29e47b28835100e062c84e90d30202117427784e90f7a16e40f7879d0f361f443c4879f0cea19dc14d829d053e148c0a3860916e208a20c5c3fb17ba1fdc7b28807085a006c04381e50ff23a643fa8dff1c9215cc05c818b1fde255464e80f510be31b20c5cff512fd049621680910072006c1fd83e9024a062c0ec8a4d17e22f8c78e87f70ff21f7c74c83d10ae608247f785c1257606520ffc3f5035e217c4aa81d11be215bc5e341d982d200e20c5c01b07f6062c0b48a4d17e22fbc1049131216a15cc3fb87f90fbe3a641e78fef08b639040618b65046208bc707418b803645440b48bf11c9215cc4aa8e411ff6094c1bc41698036392410b8573268104965f68c51004210b4089cf970dd20182048c039107209f4941405f88ee10e420d85c71dde13540b440398226017c01c80910346322a090c423217a170c21c811f19e6155c7518a751296123c5bd40398122017c01c81131ad2108c1f481211f46036a090cc8b0042108c0ff8fa31a2d024602f81130122322c60e842f02490246089805f1ade00e46b48c8b00da024439a8d6c8123322c6b7842d183a006459783e9064a443447280911a2e08640f28fd5016a15840ee81db0242068420885c9067211b2089c05f0226062c20f8efb03f636ca0c5c11300be00e464781a300be00e46c08c8f085e044c20f85a7221a1fd410c8dff1df607ec78681db1cf243547148415082e04b46728071031645145a888411af905a62698765078238e2089cf8100be00e46478c21085e044c092c8e51ed64432089c05f007230846478113024a0edc6bf4125885e23948868aa31fa9044e610801900420fa4672811302da35f40a0816901ea3b4c27b411399ca0d2468d81312409036e089826a80bf334c02f409187fe024202fc05f00720fa406d8319024a036c48e8ca91b8e37147ad894d085e3d6c1348d3481b7247442a80da8227044c26b8d93084610dc24585530c56076421e908914e909ae2118437091613443c0883f06a61064749837d1356056415c856e81b717345c48ca91b8e2c24103826b221a086478681db1b4a172406d82f922120cea135cca91a6a10bc134ccfb07d6) (ReplayFast.packedGroup 6 0x12642e191d10e7e29d41b78f58817b027c048800301570fa406d4083813e134400184230aaa1424362809107d210dc041843d1345000e00480390152024403886ff013e006c1fd83c901560914000800314f2110c155808708b61fdc7b2880701da02f418086cb0a1a1ccc392873900e6175447f8933059e24ba039cd1f00e63612055c09f032a024400480390152006c1fd834101d202ac22d9179243e38cc3fc914d031e05cc69092811a3d02f627b8fd501f6347a055c09f0aaa00e400480a901d2024400d83fb017a143436580ab06a20bdc7ea8d1e810710dc268848f22de020c8aa8e690a6502f601c8009015203a41a083fb01da366a055c0e501c1024637f8009007202a404f801b07f60fa42b18091023e02ac122800114f2110c155845b0fea15cc7df90cb192e14346ff86c5017a1d9471c8628817b2a445a3914515a502ae211801b07f60fa4679894308b602ac05e4091813e158c37f8009007202a400d83fb00da0244122800114f2116c90d872f1c9a027a048c03901520024036809f02d2116c048819589162dea048d1791c661fe41fd80e9243e03b4048818fa16e32520b4c09f001201b40b4818f0236030c16b418f8cae027a0b4c009013e01b41f481690fb605442b18cd70dd6357c21d9217023610444d380c1259d05a601c8009013e02a432a84d10ac6006c1fd834101d2110c1a887f51efa367c07240e9984e4a0461240e597ca3f5464940e197ca4dac64a40a981c202a4045800900720f242f6862d0125038601c8009011602a4070809f01ca0aac2b983fb003629e422d86c721be4592072c009011602a4070809f00720fec1e480e9000605a407240039846000c60541698d8e022c00d83fb0886258c1a840e981160f2480780e581d217b205ec34114f102a68c9809e814b13442108353107e418c2378270813f027c0528009007202a403880bd1afe437464740bd817a063c122914d0fee062c1fd801b0fbe0f4412283c301ca31dc0b48c648317042c8ec840f165102f600d80bd0a9a062c0d78194831715340c5842f032b0764649418b80360fec1e18f1d0fee1f7c1e88169250633a20b4cef70a9a132481880f3186e435c64940bd98ee3a0c68f409f813e00240528269191d027e04f80a5001200e4054801b017a039612282f0817b09148c18c92813f02940048039015202f42ad851502ca006c1fd83c307d2122c49090e101ca00f4217802102d217b4157854b19ae45344568b710fee1fd43fc809f0fbe37fc13c8e99079e44dc888845b036e0d9c16882870542030425c8e5d140d05a62178e87025a1ba473c40e58ab6122c870892100360fa46498a9103b2460c70c857d0a9610143f285ed1d5a1bac74385d702a21aac15f8ebf0d1102f61fd9151017a122c1a0855b00360fec08b80c3088629e43fa845b1bfe027425c8e791cba04b429a8723033502f61e18c93192a2f3463240a9814a00245ac40a5801200e405280a901ca308c05e8c0a81cb002405280a9031e00e400d83fb01ca346c6be842b241a07543fb81e51eca1f7c40380fb25e213da072c01b07f605a40458245213a347c0728d1c82d30fec01d818f00360f0c070909d03aa453468e81e50fee3d948778ffd100e16c408090d909ed02a600480a5007202a46108c0b0a9a05a40ec8c2482d3002401c83fb0116309c2168f1d0fea37fc1af8be4815302a468d8325191d044e1a488068153044c05483fb02d24d2c07e902d192505a62fd8515045631da054c3fb068202a484e8ae88227022c06780a987f602a41a0909d229a2bb463b87f50ff200846c5915c81530fec00d854d1a422bb42168c7714f6201c2778a78814b002401c80a90bda029418581691842308c03683ed17ca044c5b84169801202a42f680a5061600e400d83fb032a35f4215914d0fee1f7c1e88169031617b20cac009015217b4052830b02ca00e40ca8245229a089c12d4245885e10ac64842278076006c1fd83c303aa45343fb8f650fbe201c1e884e90f7a17446498b4d169210a20cac039001202a42f680a503170f2404580e98c5a03a20b4c57d1afd029600480a90072006c1fd80a5184217b42a5855b02ca122c06182af127a28c48cb80a308b60a1c25c8e5d141102960048039014a05a46c0808b1afe43246474169967a2ce40b283fb085a42dc3fa8dff032a323a052c55b001202a42f680390792152c0b4842700da13ac614855b031645440618119011e229c36a80a5123d062e2f68cdb09ed05a62a5803907f6002400d808b068245343fb8f650fbe201c1e881010ae6255427b413780ee120a070c42d0856361a054c0e1001200e403681370152022c1a083fb09ee05a46478be519220404747416989ee05941fd8169019e062c08088071eca29ec3fb90b51689062e010856509ee006c1f48b3f1afa062c67280c304f62d8c0e1c14b1409062e0a080f5206905a61fd8c21184614fc1538b7117f2044e096827a81531574054808b22a2044c6478be5192a41541224113a2a213dc1fd8113117e3e0c045801b1f62309a089cc2119ca03d47c140e1801200e4036811302ca038409bc3ad026d03861fd84f701c235fc6128c93169a2d246c281011649038600d8e8309ee323c5f280e11921044e004806d0aba044c054c3ad0151044e004803902ca45440898d7f184a)))) (q (q (q (ReplayFast.packedGroup 6 0x2241ff823f0802122c8df8905055e1834305833f1d0e25ec796409187fe000c01c8087047e18a403682eb0113021c0018039187e47946564087800600e411f808b010e0edc0018039047e01b4010808b01223104704822307fe07343ea87770ee614ac0f287a91d3214f406d824b006e3904046801706fe05dc05a80890342303a048c00323ca00e2043cfe300062fa4001808b003200e411f83ff00c632641868cae810300640af8cee807f473c21c84230b8e3bbc0fd8ef30645009622d8e0e8007006c0018875000608fc0438071004a00fc040801b07f6047c21191672185020600180a3004900fe0018025010e028c01f81d90a9a151c65e403f99020e7c63f4025800608fc012808700e20fec01f8081199602440538cc5085648343fb87f50fbe37fc0708344814f08fc245855316f633341578d2a8123020465f83fb0a9a006c0e68ee11e421fdc3fe87f917e23bdc61787df0f523a64939818f1e4e2c14053816b001645fc26484f906223f2a043c0911f3e0fec00d8003010e028c08fd1831f4a09ca074c5610236393423780c3033241141b7911c8123021c00d80e903de000c11f808701d2024400d83fb0186045c09082911f7a494c04e82b308b644748cb853d21f2047a090c1d9218614fc0c0411f8a7e152c66440918036000c04380e9012209ba074c0870006028e21b83fb0036122c36f857d039a007c17d409180360fec7c88e7d03d63d9441791170fee13b42234087804a000c01f8091197e028c662842b010e3e7c5f8408787f6110c3fb87df0036021a051c025000600fc0488cbf199610e455d8bab09a2155c05181210846047c72c841881470094001823f007e332c0488cbf0aae357c28a8abb175601b441f848b02a22dec49082af01820afc0e6891b1226225446780a3090a0b5475482db101a239c49488fb1092481a048c3fb0122454466290b50fee1f7c73a91788123332c55d8bab07f6029c0488cc5216a1fdc7b287df10fe45e40618bf108b6045c04e809700f60a348998f0e812308fc55d8bab02ca14540488bf10ab6122c49090e10182073408b80e9160a471c2078fc11efa333415781510a96273415f8a31127a0b542408a0881d32aec5d580f9254a383c22d847522f23e1c79487dd001637f40b440918872006c1fd887f01ee1dac3b3921f0e9e3a6422d855b0916030c25c8683039a3c9c04885ae807f03a4001823f004a05cc03881371c5a0fec85b87f91d321fdc3ef818f07f642dc3fe8835085a16cc97c82ab0af2006c53c865d0fb20f0c0bf8aa918da00fc230925482ff0fec00d842d14f2116c85b87f91d321fdc41487d9078605fa09bc17307f642dc3fc8e990fea1fbc3fb823f0fb204dc7168cbe826f320c21682ab07f6006c53c865d0fbe0f0c2a6845d026e31c40c7cec700fa21e209bcab9156a30bc2fd8c3701e616dc2dc88011012063c662884d026e14920c7c515091611fc314891282e70fec00d842d14f242dc3fb82ab0fb24a040b9417f979a4a449578c6682e705cc7cf8cbe82e7116c61785730786030c08b924d012e31c403a8c370b623cfc07c8169a12a3f2a074c42d004a0fec00187d9216e1fdc3ef80e125062fc2072c4d7021e01f46ca847d018a411492d82be81c3006c1fd8087810e1cc40af808681b7170401681e11cc2393a067c23f16b103367b68e411c260dcc7fc4025819a033c00181e5004a08fc55580da819f000c21682ab0ae6211a066c0cd000608fc07080710116009471b801b019d038658580250006036e00d808b019f21d45f940cd80060fec85b87fd0f52386c720406384024992012c003047e022c01280cf019a022c8c98063010d033e11f801b07f6022c21692f5055607942b985c103ba2b2c7594025800608fc04580db004a03360f281e7019a0fec2178a27042e1fd41209354819b4bfc2e09028804b006c1fd808b2456330406683fb003648ac2e6826b02ca0fec75c8f650fee42d43b38e990ec637f4067801b0b9a022c6518ac1198e04048a880a7099207347af8f271e2a477c01240db80360fec21690b70fb24bd415587f703ce15cc7b2883d24c632741148b74819b0fec7ef874c804b05fc012835c817b079c71040ab81ee47ec93140a9a0d63dca04fd0171f8902462c890ae80e7042c830840f164e427a004c1f5084a41f47f9825911dd000e004803900360f240548091048a01cc01c80090152024412280030bda027c00d80ab2306047c211801b07f6324c6c28545228e2dc43fb81410fbe33a48a483ce815700e400480a901220914001801b230609142f68c251b0a15140ea824503ca0aac2b98c931fda085a048c09f09a2024405e8423217602aa05ec09f0aa600e400480a9000617b404880bd055e03342a88c772192302a05ec3fb184a324c68f842f10ae15448a64091813e13441f48557012210ec21e80bd084633cc6148e5b083102f604f846f001201b404f84d10aae024421d843d1abe059400183e909160d4c15789211226094448680c11cba22544d988e68123027c2ab84d10012000c01c80a900360fec1a08a790886116c3fb8cf31eca03a440380ed0a1a3df451e83528007002401c80a900360f240488003048a01ce8c18072810718a40004003813e0244001842307d213442aa8083017a10ec3ed8b7b0dd642f421e80b1089e) (ReplayFast.packedGroup 6 0xa1a232c05122f611b20dec1bd182e25d46698c0a837b334c0de846518ad06f6669801b24261dc43b987df1d3206f215ece190675032e70c80cb0fb906e61e181b8837b3bc470c8c2482c304341f0841726a236540b08b03057a02c404781bd1e5111b6028843305fe0a9c1c581e923dd06d62b381b51181017e48c805e87b308241ec40898112008a234c763025a12c2232c975184511869bd81ae80bf209c217400180be000217fc1d305fd115e190802d10bd11564ba8198889f006c1088ded25e1111e35986b904e511161228975036d0a06358892b05021b6a221c1f900a100d622187e70036008401a875d1eca3ae40f292f102bd110e00d876d0ec23ae488881e523ba057a0f1d27d03c510f600c8f91039a3d9c888442f8d62175a216ccd309f910ae0e6802100361b7c88890271aa10cce229801901160aec135818908660ccc028908108f202d49304429867e06040f78f5103c10dae03e836b021639921a1c4d7021e01f46ca889d1e160d0c04a412b8b8e40ac85e812b0fae228a209c0f32692204c80443ff83f63ddc46d43fb92ce26a44a043f588d23d121f9c12d02624d4417b43ed82160fae6d282b980fa1edc11e82b91a190f9e07980fd05ed074e09881d287b706bc111883304b902b6056918687b3137c2709195215907c68238e78835b07c40d6885f1e624c5a1e9c81707a50f56088805086ff37f48d5837e879b30dc3b88f1e879307a43ea43bf8b821e8470383b885031af41404371821a0dc21dcc1fd13d90a8e32482a2830f137c0c343ad92de17121d5c4331fed0c860818320858f03347bb82c684a7094c9324007800e014215bc2b7046208ca1d1c0f707462a721cfc39b00a101161538045050d0dfe6ff8dfd00ca38bc069431b825a3b7c19942ff866609aa024c1ed0091074e09d817483a3006c1fe89e0810f134421e81f10f42021c79a81d303a237c418d8da304621edc0ed82ff1bee3baa18dc31b057d021e0f880868007000c3e7436f80063f5a1b6c0031519097e001825e86cf000c917435f80062b6a1aec00317690d660018de086a3000c56f434f80062eba1a4c003173d01460018050868b000c53343418006299219fc00318950cf60018a688677000c624433980062e8a197c00317490c960018d448633000c5dd431180062eca187c00315f50c360018afe8617000c5dc430780062ef217dc00318210bde0018bfe85e3000c62642eb80062efa16dc003176d0b5e0018ba685ab000c58042d180062a9a167c0031bb50b260018de28577000c6a142b3800635da155c0031acd0aa60018d78854f000c6b9429f80062cda14ec00318890a1e0018dd484f3000c5ce427380063762138c0031ba509be0018c4684d7000c6a0426980062dfa12dc003170509460018dbc8497000c6dc4245800636ea120c0031b8108ae0018d328453000c653422780062e0210bc003170907be0018dbe83c3000c6ee41d98006375a0eac0031bc906de0018d74835f000c68c41a38006351a0cfc0031a7d06660018cf8832f000c635418f800634220c0c0031a1505fe0018adc82eb000c6834173800634120b5c00319c505a60018c38829f000c60f4137800629aa090c0031971047e0018c7c81c3000c65a40db800632ca067c0031549031e0018bea814f000c65b40a3800632ea04cc0031919021e79a833a80bf473c21181fb1e1e171c8f486108073086c702402383f60d3a003c3a903e61192001c087000600e402f800703d600647c887671eca3a643fb81cd07fe3d7c8f28e211e4e169c01b82cd153e2a6c0114007810e001c001803900be17345308a5d039a0ffc5f4842f221a086c1118443043231043fe87f50ff225ec3d48dff1d3230ac4808513006e4a5404c824c810f001c0018039047e017c2e681cd07fe01b42008a2d119618a415782b3055205d439d86ff13d63aa447182c9120d00fe33587ae800f021c01f8006810f001c0d1891d000e000c01c805f195207341ff8087193207a47878219048e31d43d5840510623d82043c087123a000c1ff8039039a001c02f85cd023a08448e380c70ff23a6401b80b508722de47da808f002a20ec2c78e5f23c6417a043c91d000600e402f823f00e231ec55b854d010e1fda048c41f16a2020603891c8800f017c2e68003007208fc3148007084602447d18070800f000c01c891d0102001c65482232219001e001803900be169c3fb87f50ff220a46ff8e99252239ec0038c99022231a2048c23f03f6015c2089029060d02060018caf0102387488640818006371c69d800307fe00e40e6805f0a9a2adc3fb87f91dee20a474c9285006e365c05a924b0101001e216805f0b66000c01c84c9186e4b740038f26811304748e340879dee20a49399285193102066808cd9255d017e02f891d0102017c0018039195a0ffc010842f1792110c6e787f5157e3c3a040c05f0006033c01c405f800600e40a7823f010e02240408a77039a01b45f8809100be18a462e88cf0446230c46e4091804210bc0e683ff18a2110c5e487fd0fea1fe462e87a91bfe3a642e38e79226e00dc0968219016a25ec58291a122fe2da41268c1718be0dfc0cf81970aba03b40818c5717323012040c3ff010e000c01c8091011247940a78abb198a10ac0e68081235e007c77e40918122000c01c823f00da)) (q (ReplayFast.packedGroup 6 0x103c83240cb803a11cc014808b01960b3c08982ff02ea03bc7488405080e10041ee85730bb207ac66981b68227032c04582cf065e00a400e8473017e09c4907811300a1032e014801d0276032c1c2808901de055e7c08172819711cc03e80bf0196053607683670137026c1488050819704ec044c4331d2100a600e891d0051020620f8e23010100a601a808b0bf60bec137833b067a0d0414e84330276130c2a1808905ee056c1f3806b0042484c0da88770eea1bfc40e80290d250226045833b05f6007423992130ee23bdc8bd920f00a100d67c0801c804700f42198f2b0371007604480350ab6122c8708921003a008c04582170532334c155843d07ee053201ac01d0112030c0118041048a0a640108019006a066466982ab00da3e44234827a806b062449b80512546092a00ec023011600d40118089003a454402082ed00da032c0c1897502950536132848b0ab6030c57191bf097a4c2423a8e5f1d520b640d8414b9f9a05aa065c19514850076011801d01120104045802102ae01b4074814b069e2eac1678287126e032c0c7414b82ae111401181570112010403680e902960534010801d126e0daa0a6c271054e058c0b9414b808201b413d812d029a052c0ac819105ae0ce450241599f7a3f520abc02301cb022c65040cb84f605340e140898046010406580e5091624840ac80690116085c113822b05320aac0ab81eb039a3d7c21382b1072601441208089015f02bc743415981960394245892100460104045821704b6089c115829900d6055c213824b2132044c3b1876900a237fc70a8089033204c49a4805d0482086431188b7260d022626e935b01120bbc7ff41578116122c490846f0aa606541a9883f0de21bcc7ff84b91cba450c77c805105be198406c81de81cb008c06580e4822742643b48e150ece3a643b18dff0ed61f3407e8019004207b435c8ec1080a10247488139004e0c9c27d817102de0cc4018865f058903961158245027610cc748835b01f603bc125805117420662065c0230196022c01ac3fd017200d415940cb8046022c07280cb07ee02e4089819b091611bc2a9819506a620fc379920902b212e403d87a2822702e40898453085606ba089cfa5205a03bc0b540cb81ca008c020806b0116007421c896f0e7605842138157254a46fc3428593002a007c614937b02261d9c1328e990c9e11d496a8297035602d471e809b01960abc01981b123460d1c47e86670cc61c320d5c68707f1055e072815700450586072802319d6055e17f804100d6056c1fe88bc81cb008c04580e502ae0fdc05c819a82af022c011804101ca109c21c896f0e76058426e848b0c5646fc3428cdd0c2600ac29d815703560c64142827915aa2bf20d5d2a500fa3ebc15f8fff051d058601180e5003a0584028836700921dac756937b04da0c34187819f04d606bc59281ab259109b600e836700921da470a818322f611120b0c02302c20ca41358433069606bc0f5826d04b90d2e11f84608653022c011804101ca109c21c81610832137c08688b90e764dec0c1920f249603f423a84ab1c7a126c1d6865081cb01f4045801d08de043c82583e105ce0d2c1fb80b9241e039404d80511faa0b5414f828301f60e2c194434b821e135c6ca83e11dbe11bc21c896f0e760dd450a8fff06a614b416c8ef88533022c128425f9eae102421741ab87960d2a0cdc1831f4a06bc07e902c817f411405f890a825703ec7484035839a00d2089c01d22ea044a065c3bd06de04aa044d2a5021a023c7d7404f80820bfc12f90348047008c0658cd3009e066c0618845022e156c8a8843b0116171c04481fb1e1e3d1c20785ad047608e47a78df70a6214dc7078645231638fc14681b28337030c08b808f108a3d042ad808b238e0a4482c821124a64b0c20784110b5a20ec71f8e5f0c8a0a640dd817d03ae43c436a4185847e03ac08c83a920b24d0c0cd81532021032e01180c319a6013c0c282450356092c2e380cb03320dee0108f4705ce035c1d5807501f23ed402841858186032c0c281ab00a20f0c045837b059e0a1c0c7802101f20e5484b83aa86f7014408b81830d72171c0fd8f0f1eee086411c823b1e9e1904707845b06f605d46fd81b686f700841b686b9086601843b88ef709f603e41b5c45502d506ae0618845022e293c2b0846f2042108c51582971ef6449464b81ab1c7225ca0c2c3fd089d060e4ba82a681970444061811700fa407c96288450116171c8058f0f1df63e6c36e8239081a103c190875f0cf6444c0c281830c1e0aba027ccd3011611940b440238116334c0658251045605a4155846d1e82092c509805103d20e2c07f86b9009e066409885c703f6008c1ff804d07f5013e815836b08fe013c1bd446d855608ac12882450276284c028923d1e5e092a065c08b0196334c23680711e8249cc028847d05660a1c15d80ff071611fc0c7813108e2443c3c2877508f511fe085836b114511f603889d712ea06bc0b58e1902621f746ff847b9e92017223cc87708ef425c1e6447185ce23b2236ccd308cb0cec4ba814e815f446c057815887433a4c32641bd8fba4bc20c5c8152691032e04581bd0742062c13580cb0575062e0c5807300e10e860de8cd300e249cc1d08445059d0e860288071031638b490987711dee11940c782b30742) (ReplayFast.packedGroup 6 0xdcc77487711eca010c00191a320b240441004103803210d43f58473020605cc0c78385073600ac2294103808205044ec8e91000603bc961819e81373e040658095009e10d42fd846f0206044c8a287711eca30bc04d82e70232014414881f924ca049c1a6831703b504667e280f5100e0942089c095003200840278199031e25949bd816a820711bc2e08e411eda07f410c837304fe0b9c77487711eca30bc04d83510332201c07682c701af4a8c93281bb1ffd026e0a084cb01ae034c03a80ed01ea026a065c1030ee23d940658271012a05d400c8021009e17ec08981b712ca2a54167806380c60142089c46f05ae0ce4089822f04623ffc9518e0f00a203b47e28807059e0a24122411385ae0ce43b78e410b920b3c7e2804300a203b41fa84588207032c138846f012a013c21a8ee91cf639e410c81b705fe1dbc08d8561192d032e04a81750032013c21a8a9d0ec637fc7748e7b043206dc3b78a590b620b9c1d14095809e10d404a8051021a1df41798417218e436409681e513a639e204ac095019609c400c804f086a040402187631bfe3ba410c8e4107360b3a04ac09501974c6479240958032013c2fd80cb04f20d2403e81130186327c081824b20160254427828d08ce046414382ed008904668ca8e4103fa3e747fd829b04fa093c19a411381960064010804f086a067c909813b0ee21dcc7b28e990256014475c81e5249602d48ee80308197006402784350bf601042618385022601440808e91008604b43b187690eda37fc70a8ff11cf63a2c10c8119019601ac0d1814d046e050c1d382ba829b0f0c1158fe307360aea0a1c435007a08dc3f982bb0bfa189449640cb870a040400c80430ed2385474580cb06160c1c64f824111fa2c92065c041070a013c21a81011d2204b400c80430ec637fc73d87691c2a3a2c08c8103086a3a4409680ca823301b40d785ed01860dda089c385009e10d45e98fbd07b5032e0619086811f130c5e5407f88e6030c76181f30232023c03f807b013a3ccc6d1828b019502fe14483b6809f001405f81d9000a013c02081e103de10cc0898325063610a47488ba101f60142089c46f0082158408d80e926523dec03682ed06b21b4c06640bf809e00142208019004207841ae81ef086626644ec832503020ff459281011f7a0142027c0050032008405f804f126e0782027c005017e032400c802108e6078418881d90866050474283f7210202d42889261009d02fe0c0811308e6327c05f81d8822700640108c9f03c208b419240e3a0ea0fc2065d023057d02be756938681433284128401d803a07ba044c3c3046d00d631c82a280534a4435c838b005220b40e387cb1e0500a6948838b21b5005621980f91fed0016002801d011600a45d5816d002a022c014818f17560d3c002801d059e037419d8021003224dc75b8286805300740148d61000900a60028089005201440f68015008200d400180c3014209c41b683271d8214f42028cd31d2201b40db812d1f723d7a050c029011201440c4801d011200a402881ed002a010401a800302e61ae475c876b0ed23ab470a815881130014769801c8053001400e80dd000a00a400e8039868a05b2014c005003a03740028cd3002a007419e834105ee09bc0a7806d228a1dc43bb8829185e1ea4074829d039a00a4015ced300a100a6219814103d2053440d92c91ec21f1c1c0838700f201dc2ba857b0b6a00e200ac005193e0072002c08919a600740458015000a0aec186830f035e114c419802100323e443b587630ece1da47568dff1bfa3a6470a84011f02067c0e680f71c423d7c1b282b50062086c10f82cd0d6202841cb4005802a334c044808b00520074002818f056604c4077848b1f020a1c1d9879120ca402420793070591001600a8089005200140658ad50056122c05740cb8112001400a8029003a055c0a1813121d60064089876308060f1a002c089002a334c014801d02d63e04153800520ca43cc2f6401581120104669806f011600a400e8015057606bc7d988330802122c0cf8cdd055e0ad422188d8802b02240208cd300de022c014801d01c60acc065916b09160064143801519ba424c07e82c9055e1da42a7839311561e4c48d88fb02f63a34096833681c700a46698089003a038c0b08ad50056122c66e402b811207ac0208cd300de00a400e831905d610048b5802b055e073446c82b5119e069c0f1805082c303f484c840109161dac3b48cdd1d5a38542f6908b1446097a071c089005200740718f9103d61dac3d4848b1f0233740e6923f04e5032e065802881c7334c01480cb054d0226669801d011213f417d408982c2038c669808b011200a400e833b029e0bdc245813108260bc4832840f260d0586216801c81c700a400e8da119a601c4045808909ca00a400e833b0916337417882af05010226014801d01120a741a4827901c505360f4824c800b132407e854f0d624bec7e18811000a37f49b4414381da03bc0b9841b1675044e0a1903481973ecc00e4089805210ec6b1801c8053007401480cb0226114c04480f7033e3a141fb83328113044c17f80cb04d60224014411380520074239807d017e053401480cb003a022c15d8473017e067c00c826b08663a44021812d0ed61da47568e150226014435c81ed02b310041b24113a6a2))) (q (q (ReplayFast.packedGroup 6 0x1bc1de822311f21c642cc860480ef009417880510d6a000c17d838f01fe009c00e833b03ee295409691ad05ce0cac14181b2806700cc0028025067e39ec0a74033804a007419d8005067e10d40504027804a0bc4001801d06763f8c0b48005067e10d417d85730036009c22d8b4300661f740288dff02ce39e417b84dd07e5009e00180250ae60bec00e833b1fc605a4002833f004e006c01283fd07a21f749078dff00eb059c17b4027804a000c00e833b1fc605a4178801b004201ac24584370ae6001419f8435026e0d141a082fb0a2a014435a83fd07a2203c3ee81cf039607146ff8139004e2574150891480670f4c4cf401d803a00940b48473000a04ca00ec005004a0cfc2d985cd086a0f0c01082bd0afa1f943ee843709163ab47c2933d0ab20bc2001c005004a00f400e83c300720cfc21a8003067616cc01984c90f7201863ee82bc8067009401c8032800700e401280030067454417b4003815200e4012801d004213241fe801b000a0cfc21a8341067a059427280b90b7216dc068807900ee000c09f80610fbe0f3c22f87ed0eaa00cc3ad8dff073900ce010911121fa00ca001c4e5003a00e426480a9004a156c1fe80d100ee01e4002833f017216dc2dc80c303ee006c064843506820cf40b2807500060dfc3ee83cf08be1fb43aa843513b643f484d407589ca007401c84c9015200941fe80d100ee01e403a8005067e02e42db85b903ee1704811801b086a04dc1a28341067a05940a98151057e0b04075837f0eb61f741e7845f0fda1d5405d902e81d7009409b834501da3e22068c025018607dc2e083fd003600840648005067e10d409b855b020603ac0ee80d104323ea2081c02501860324002833f06820cf42ad8165025a04fc09e800300c230bc7ee400381da114400140b9804a00e400e80a9004207dc002833f086a0f0c61b87711f56393a030c7710eba008421a8061222200cc112914e815300140128039067e007404dc1d1029d013e012814f067e39ec3b887df00363eb41e840399616026c0278b09056616cc00e8435078600f48a8803902d5016602c819d034210440a990230181026e002804f16120aa2027c01d000a0ff40274063847e3e72027c01b0042278408b86df204a0d6201cc4c9005b40f43f4401d803a009406e8038803b0074016802502d2109412885b30822103c206855b00423df4096848b0a621b8402282ab009e08641b0404f886a02a403240458042088c303402d804a23cc0b44025805a040c2fd804f014a0094031802d020610d42fd8045054d0096031804f005a040c2fd80a51fc6092c1a4823f07d2006421a83fd03ee17048118e41043208c47748fff0ee23d943ef804322ee03b40124063805a040c21a8063013602e2043c4370249018e031802d020610d40508063010e013c8a883510186156c00c84e500821dc47b2804301d7061400140b9810e114c0318019005a040c21a8bd300a2040402187631bfe02867fa8ee8810f040c21a8019153a1d8c6ff8ee90432018c7f9802c80c7018c00c802d020610d4050816b010e2a72050c063005a040c21a804f22a206bc04dd099010f1d8c6ff8fd280c700b408184350bf608fc022c22304ba079c031402d810e026c022804f056602845d580b907ee00b2043c10301d6013c02285b3003202bc04d82ab0042154c1f485fb086e0d4c04386e108223b4430340af8aa611bc268841b1e7a391c706857301da049c355804300a202bc3b540eb809e01142a980ea805b154c23786d709a2122c3428f7d06a612dc016837d1ffd03ae1e18021020616cc21a804f086e122c071cf8525ad026e04d8103086a088c0f5825c8137011404d80a19f02094204dc1031cf61dc43ef8f6500323ae40f2815f00ff0ff497840458206013c03f8021003201141118e7b12ca1dc47b280190bf60104143806d17560d3c3148a9d11ba0ae40c74045809e4a9400c807f020609841598045053e0e6c028936524c60bd40a583c1055501fe03f82870032013c9528349047e0fa4081843526f6092c2398233056e08641178ee91ffe1dc41818e0e80ff040c21a804f00fe4a941a7809b057642643b18dff1dd20864650823304a1026e1a78019020610d40279151031e2a743b18dff1dd2086405092a5046501fe08982ed009e156c08180190186026c2399125047e03ac03f839e8137013c8a88165020616cc00c84350bf60664134825b153a0e8c3b18f6505ce37fc04d8ee907ee086421b848b181a038a089c019020610d402792a51942044c7fe87631bfe3ba410c811902ce0b54119822a82330d44119819882270064081804f26ca0e7a081c04f000a044c0ec8103003a02941ac811912ea0aa208cd37b06b1044e0028103003a044c87487671c66046470c83588233044c07e8005020600741fe8f371cfe071c0e68573209e0aa2089c103003a001400c804f064a45440c08a9d01ee1d9c71983fd1c323cdc73f814706b1040e00284730266013a073cf330edd032e073924f05e607e485287a5030e0a4c799409b803200843ae877116d9025600b81bf0479013e06580950032013c21a80410136040c0899145028227643b88e9104961f7c00180ef24c6067c2b992012585044e020809b009e02540658103003210d42fd817302fe0d4408983851c823db40fe84530432) (ReplayFast.packedGroup 6 0x1c3dd8ead249e1dbc02884150822105c35c9327009615cc0b4907907bd001e0018025067600540a78027076a159400e84e5005a1aac35c8006805b00941e1816904de00b401986e1004a04dc1a2888d0e7e145c34388870912039a016c005006a00b44494035804a0f0c0b48033a49e1dbc01a8411035100b67e88a58804f00fc001802506760074137800505e2189c37186b1054a0094001833b0d6200741378541007e1b8c2d984c3086a00f43dd805f106a1fc41694015804a000c00e826f098600fc11f822300da219c0c94003802a2c240014017812e027403d93228007000c0288123002a082c02d841104ea442a001c03f004e000c07f82bb059603b400a8435040e418429c840f0456427c0968fb71cf1000e0138015007e10d401e8003057616cc00b84530992247411583c30059005e16a823f07d201d40394003802e00fc00185b3001a02840198175060200540fa90610822408c20792a506a208fc1f48da500f20e8401c4033802e00fc00a843500fa01cc8308ecf025a39e43ba879314aa00cc2d6855905d500ce00a8033007d000e0138003059e150c09d8017007e10d490981f10ee202d477b82e300060b3c09d854324261dd43c9817b0042005401f8435031e056c43b830503ea2502025c57d264d005e0858301004e005411f83e9007e012c00b8351031e07d42d98057014210440ba90230ede0e840fa8057081e23b401ccdf7010d005e0138015007e10d4264800d02621e3c00181f5059e056c2a1885b116a05ec4088016801b02a400680388097042c013803f086a0084025818f000613240988167059e1e3c43b87710a863bdc2ee404b8042042c180803f0b66028401c817502164a941a8804b009a005411f83e900f20c8c6fb808706aa036201cc43500a602a2013c01520fa083c8588a0d084a041a00bc31d2421005600b801500ba04440378050802f0054013810b00fa0c7c5d5834f0186213c9b6901f08ce07ec6d2828d1e66005c5ec9040804f0054001805d007e044418f8051059e0da415d401580ba009c028806f000600545ac82ce804f0054506807716ba005401f805d044610d42d9808f004e02e41228039045502e602e803f09920eea047d27302ea00e4038401580ba00fc21a803d1cf61dc43bc8829002a023c0c785b3252206e40288b5d0331023e00280150a2a00fc02e8e7b0eea207421a8141011e020a00acf4b00ba00fc506805106d2008400a8b0b08a5017601f843500ba28340888b5d056605ac15585b3078630dc0548771035e00e48a281b680bb014402e8b590565017602e829f07d200fc00285b3017205ac08580bb035e02841f581b68177042c03e803f0b660a7c1f48435007a45440618c9f036e213c80f80210556119c79981b90ef23eac78640b9807e16cc07c80710072008409781b680bb00fc21a8e3705663e6c085811702d606bc02e80a9899216cc21a83cd046e002c3c39368814345ec1c6881080ef000c167406f807e4a444138dff1cf5009e013805d801a014e008903a807f001402e8181007e10cc029403f800a01740c0803f00a7014c0f0403f800a01740c08025067e145401f80ed00de30c48308325081e03fc1b8805080df03b40028025067e01740c081fb1df636942088bd9047a06fc42f403f80de01dc01f800500ba0604012833f02163e6203bc06f000a01740c08025067e00fc03383250276150c01081f119a241ca01fc5cd000a01740c082db0622009419f84e5055201dc1928105019607ec77d805108221ae40f48f47205225c401f8eec80ef001402e8181004a0cfc18483d480df0014012833f00ba060418f835880bb0014037832500ee10cc0f092a5000604c416d8311004a0cfc0fd807905ce443c3c28dfd0eea204402e9349043207547868da525ce156420b812301b23df203cc1fb1e8e23b40ed8f3300e20a5c1894077800a01bc192813101e6009419f8021207621dc008847680df0014012833f0072030c08b81e11be60dea029c01d000a0b6c1888075003a001416d831107d900ce00e81f5000601bc028839907d203fc35c843509ba173427290a11e0e01f40858d9500ee055417e8053043208bc12a938100663ffc062877108b6392c77b8985127205dc1c4407783ea1374952807d0216365483080770822407c8118ffe80ef3ccc0ee406f82220072019d06f2141000e019801d000a000c11a82508007000c01982bb000a0d6400e8435004201bc0c7834f175607441598075a1421edc03a406f878603cc0988478806700742128003141a38dc038831f020d009e0988c37076100760128003003a0cec01380330ab200947f18169026e0d1421b806f04121704720902304620efc2078f7d074201d60aa9011035901be002802501360cfa019c02500664d9417b4033804a007419d80031fc605a41e18005067e10d417d80330ee230bc61b910f0b620b9c4e44033800a00940b3833e804f0094002833f00060bec178802700664d9403a40338006009400e833b1fc605a4002833f05f61dd43c98771185e3bdc2a783c3086a00941a0833d26ca0bdc1f384c9026249748878c37074a05ec27c845f08ba16dc31a82e8804f0094013800305f60bc42a78005067e10d402880ff071e1ad401987710eee1dd477b87c9106a1fc43c984f90812132417b8077029e)) (q (ReplayFast.packedGroup 6 0xff4004802d0032007401e84370916426407e87671cfe3a642b98063004a08247f781fe803f013401982e4803b019402881f9003a007c0168d6100324c0c02580f700861d9c719807f00990196032802b0602156c7b69151077237dc21b848b0c7d019600f802d003a040400c80490ece38cc6b08066803f007c06e804c803f0074004802b003e014458480618252009200fc007008a2d440268eb5004a001c022843b001200ac0e686df104a007c9494029899200b400c843e803b00a400e802c805301840028065004a3284014406180ca0094002804700c10196032802b00e70014037cf910ece38cc70c8f810099019e70c804c80cb464c0024061800a0074016829500562bc402682ed117500a6578804c803b00140088d270089001e003802b040600740038aab00550076003802b1eb6001c015894d0b550046003802b000a2e1c00280071b5e00aa003c007001b3cbc0024007800e014435c800d123a0132003c007040e49cc1488e23024601349298263003a0d5a003c5fb000e08444a983af24a5001e2fd80110186045c012803300a6014400380f9009601f464f884f203e013422d846700c215cc94381fb0559001e02886b9004a07a400881170bf63bec0fd8da5082225c47a38f7700fa001a008c02500e200f4939805103d203fc014400f8022003c95c406185c22d0a02fc08b1c3200aa02ec56521f5016601d804310c6405a001c003152d015e0018aae80a7000c168404f80060522026c0030451012e0018196808b000c090403f800631e201ec003023d00e600180e0806b000c54940338006033a016c003018d00ae00180a6804f000c051402580060262010c10f0686228a00ac15b01de04d40938898800b036c001c025004200ac11f8015000a000c0ec818304960f240488050804b00840018025053900860138015005a00ac0028025067e00842d982230c0e1b841a94027805a009c012826e805b3d040158027002a473c00983c9004e00140f0402b805600cc01381b6805700b42378033005a00e42118035086a009c015856104d600f473c80b303a500f6019802d004e00543b887df1c320112015c033007200d401680271f7e00f42608175007e019c13581670ef200ac022cf81048900fe01c8e2d005900f601c802d08464a62019c03300730094016802704de3e040b483c3002a122c21b8553004200d42d984350b9a3e140304035800a009419f8027000a0784019cf41005b001400181d90006009414e802d0006009c1388005006608d412540338006009c1388021091610dc00a85b3086a0f0c019855901c500ce00a8051088e0032016c02d1086009c00182a704e20d240cf820b0ab6019c08e83a900b100b6088800302e6005400181670ee21f7c4a9841f1c32092a013c02d000a000c0138f2f03b100b601a8027805a00542d980450dc608fc28a8026805b000c0128033005a0a747c08168806b0014012833e805b00cc0028025067e00541e180210b660e5401680330a2a000c012829d1e4a0bda016c03300060094016829d26320bda016c02d002900ce0018f2f054e00cc0b98c31000600cc0b9851500e500ce0018033123a092a019c015000a000c0ec802d8b66037a015c0890029009e00285cd01050076355800c802b00540018287004a3cbc19d401580120094001829d002a00141a28137004e007401a9328803b15847208f6d06e607f432583150b06007480c81a50382042412c825715850056001802500120a740028027019a014472081fd1fc205a409b834505f6005432583150b0640640d2935f04b2095c17883fd071e0f8c47a40158012009417d8003053a001419f80271c82086409b8345005a0bc401a80330aa609bc00a802a806b07f42e086cd0d7e0b0c7bb40339eda39041b98ff908423c8a016cf6d1c820dcc7fc906280570094004826f0276001419f84352009009e7208f6d06e604dc1a280d68047158474d4009801228340284009a04a0c0408b8e3700e22534004401d8c8a17247a740158eea20743bb8835086a1b8c2a4813b220e3de2006c0f10095001e17c8094800700fc0128003002a0cec2d9801d04de001c21a803d001a0bec8a287710ef230bc61b81b9002205a440d802a802b000c012803f1fc605a404d80150006009400e826f000e050406484e50046056c0da86251189008e00a8003004a008400e826f000e050401f84350186008c3b88f9700c9008e01080250006007413780070282130c01f802305e215047cb815c804730bc2e08eaf01da034c173931a802b000c012801b0b820074137800700da45143b887df07fa0f442b98acc800f000c0128007002a0cec00e8fe302d209bc17d801b05ee04dc1a2800507fa013c89181c70359005601f85b3004a000c00e826f000e0bec09d82f7098610d401e806b2426008c050807d0ee205a402887bd021a2194766906505ba2c0a003c003004a0bdc01f80250006001c19d85b3003a09bc01e8c9f02d20f0c3728060800f00541448003004a0d1400e8007002a09bc09b8169004e0bc48cc8231045e014406086b500360ff498689b4804f000c0128345000e005409b862507b204dc1a2822f064100560038025000600fc002814f011a07f47ba81d102d1001e7208003004a007413784c3026e0d1401f8435007a0cec2d98015029e) (q (ReplayFast.packedGroup 6 0x1584000803300a6046c0748463041201547f382668003000c002800f00020114003806d01d1002e0008045000e00b4015800b009a003c176802503d63dc2005c001008a00ac2d9800f000e00b400c8003000a004402881ed0026005401386b31d7a03d4005401580020114003802d03da000c002841b001e00642b190ab009603d4024876b1d5a221479e4013800611ac002401180060014007841b0066014c4c6846b00461b0c32584cc801f000c002800f004a004c0288011015a012a008c01300a20324008401380020114003806b007a00b401c843100060014009804b02b6132c09a8865002a00ac00b8fe10099005e0008045007210c4003802d0026012c265815b00d600f409a8865002a00ac07d800f004a000c00284490ed21e4c8198047004d005601d85b3013d004e01e8001008a001c01680fb00d6006401c843100060014009802b0b66242c76f904b021e02c47e88059114a147445840138006001426b803d00020114003802d01f601ac01c904b021e3f4445886e320c6009a007c001008a001c035803d005a000c002823f002601440f3838b01f60084000803d008a001c016801300a200e40f3800f005601ac025815b026a07f445a4013801e00ac8cc801180020114003806b007a00b401c8003000a0054025400f8002011401e85b30072001c016801922ea1d8c933804b0ed63ab40f585cd047e003c02893330105003e001811500090006000802d001b000c00640018002022c0158003000a0104669802500da3e440f587671c660abc70c81cd11b2013446781a71e79002e3f0804a80030004669802480030004016808b0056000c03940018dfe022c00180050002000c42a80048007002c012800f005a000c045802b03d6388410c897b0021003e0018eb500260074008800f004e000c045802b004a07342e3811116a2013470c83fd0fce1d8477a897b06e6447401b80b500b9004e0088013081e1df40088013081e048c01e800f004e000c02580f3002e00e40ad8135003e188c4a4401f80e2226200bc00f004e43c40014013824647242d2805a8023000c6698025002e013402881cd002200f415884fd005900460098051022e004200bc0510006022c0158061002e00f40098003011600ac17681170059005e00980ed0006022c01580510d72003c01380170006022c015806100a1005e70c87e31c2a4844573803880270144001808b0056334c0128129009a3eec008c0250006022c0158129009a0854016400f80260044025800f007a007401c86ff0006022c015803300a6007c01285c71e1e3d1c17387ad005e3e6c014805105ea08e411d86ff01164994060905905220abc3ab801702fa075c2818084805303e4014402f81da0474028802983d20cb200fc0131d6a000a009c0110096003c01e801d00721504001808b00561ac40144011801e00f40088c9f00990046007803d003a00e4001808b005600443f187e71c2a1db40a2845b018649340168f9105da0092008c05f0005003e0b28011001e020402681230006022c015803300a6254c939840f00e2004c0c5804a80270a449a88d95081640449a14011801e153c001808b00561ac401680fd15aa00647e1802509922e4c025400f8016000c04586ff09ca1b6c0b2802b004a01c41de8f628017334c0014009800601140028011005a002401585b3003201bc012937b015e0132004c003014a0012001c00f0072004c00f802d0012003c001800b008a00641cd8051009a122c10284370802291c1f7401380060092005ce1926f61f9c0db876d003a42640d740038012011400f802d03d616cc7c8876b1d5a17642b98ec1000615d40054003a4c6000a005c01f005a00240f58f5f003e00b40048f910ec601142d98043078a00ec26287b9001e08fc0f58ec10ed637f401a87a900ae1da43c987671d321d3c00c83d70d621adc3b6801301fa0e0c1c887290bfe090c01f874900c61efc3cc884b0f1600c4005802f0f860d8c06a804e805f002c07e84c50ce60a8422684ed02f200bc2d74031898a0f1400c803b00621d1c0bb844b21e9015e10e81c9048d010e022801f001e08fc016800903d616cc7608f910ed61d8c6fe80351d5a17643b38e99106a1ea400c83d70d5e1adc3e8880110ba015c110821d002600647af803f84860192009c01f005a002402285b31d82003c0218013003a00fa032c3910f2e018e05b91da80af16cc1248603048d010e0048045003e00b40f585b31f221dac756928c806b00b413b8ae500ae00d41af801d03f20bcc03488d2801f011400f802d0012010c0079099009a00f441e810101ee01441f2804a801f00b400c87631bfa003c1cf802d0086013421884c30b660064031816501fa2134035804b021a0162031ced30079010e01d83c325724b5a004c0090986007c01680190086009c2a08063031a0142031c043001200ac00f802d008a1af40138515009a024c1fe82af041a0f0c01d80630dca16c412981dc80c700640de40438056007c0218063009a0ff401691990156012a031c02b00861b240198053083a084c2c58fa1202a17da021c0090056007c02180bf0099010e016805102020ff48fd8051020207f42e081dd043202f401286250be20de485686ab100e00cc02987691c2a484422b803c801300ac0048038803f001c0224009803e) (ReplayFast.packedGroup 1 0x800900060134045802b00360034016800712d60092001c0010012000c4de8004800f000407280088003002c0078003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31914 : (runProg 6 (evenMask 217) (s31914,get4 s31914 0) p31914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h4 h8 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s31914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1130 85),Z5596,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6926,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u65 Z443 65),(R Z4539 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6100,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),(R Z7077 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z691,(R Z4858 u8 8),Z691,Z691⟩,⟨Z1500,(R Z6320 u104 104),Z1500,Z1500⟩,⟨Z2365,Z7360,Z2365,Z2365⟩,Z3265⟩,⟨⟨Z809,Z5138,Z809,Z809⟩,⟨Z1608,(R Z6538 u104 104),Z1608,Z1608⟩,⟨Z2573,Z7676,Z2573,Z2573⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3757,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1157,(R Z5749 u56 56),Z1157,Z1157⟩,⟨(R u101 Z1939 101),Z6976,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2889⟩,⟨⟨(R u27 Z520 27),(R Z4756 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1377 27),(R Z6132 u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),(R Z7125 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z713,(R Z4888 u8 8),Z713,Z713⟩,⟨Z1517,Z6348,Z1517,Z1517⟩,⟨Z2401,Z7432,Z2401,Z2401⟩,Z3295⟩,⟨⟨Z829,(R Z5174 u56 56),Z829,Z829⟩,⟨Z1641,(R Z6609 u104 104),Z1641,Z1641⟩,⟨(R u52 Z2656 52),(R Z7710 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3539⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1202,(R Z5870 u56 56),Z1202,Z1202⟩,⟨(R (R Z2033 u8 8) u38 38),Z6999,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 Z603 74),(R Z4777 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1394,(R Z6163 u71 71),Z1394,Z1394⟩,⟨Z2276,(R Z7161 u71 71),Z2276,Z2276⟩,Z3193⟩,⟨⟨Z739,Z5058,Z739,Z739⟩,⟨Z1536,Z6473,Z1536,Z1536⟩,⟨Z2438,(R Z7463 u104 104),Z2438,Z2438⟩,Z3314⟩,⟨⟨(R u91 Z980 91),(R Z5264 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1658,Z6654,Z1658,Z1658⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7747 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3589⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3891,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1242,Z6063,Z1242,Z1242⟩,⟨(R (R Z2140 u10 10) u44 44),Z7036,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z660,(R Z4827 u8 8),Z660,Z660⟩,⟨(R u91 Z1428 91),Z6270,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),Z7333,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3211⟩,⟨⟨(R Z775 u71 71),(R Z5084 u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1564 27),Z6496,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2474 108),Z7640,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3359⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5461,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u99 Z1796 99),(R Z6885 u71 71),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2781,(R Z7815 u104 104),Z2781,Z2781⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1134 82),(R Z5634 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 Z1885 37),Z6931,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u74 Z491 74),(R Z4657 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u82 Z1344 82),(R Z6110 u71 71),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z7107 u71 71),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z701,(R Z4866 u8 8),Z701,Z701⟩,⟨Z1504,Z6329,Z1504,Z1504⟩,⟨Z2376,(R Z7374 u104 104),Z2376,Z2376⟩,Z3271⟩,⟨⟨Z817,Z5151,Z817,Z817⟩,⟨Z1618,Z6548,Z1618,Z1618⟩,⟨(R u82 Z2585 82),Z7681,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1169 u21 21),(R Z5779 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1958,Z6981,Z1958,Z1958⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u91 Z544 91),(R Z4762 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),(R Z6145 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2264 108),(R Z7131 u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3155⟩,⟨⟨Z717,(R (R Z4898 u8 8) u56 56),Z717,Z717⟩,⟨Z1521,Z6452,Z1521,Z1521⟩,⟨Z2411,Z7438,Z2411,Z2411⟩,Z3301⟩,⟨⟨(R u82 Z924 82),(R Z5179 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1646,(R Z6617 u104 104),Z1646,Z1646⟩,⟨(R u52 Z2663 52),Z7721,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3550⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3863,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6030 u71 71),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),(R Z7013 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2941 121)⟩,⟨⟨Z618,(R Z4783 u8 8),Z618,Z618⟩,⟨(R u27 Z1398 27),(R Z6168 u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),(R Z7166 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3199⟩,⟨⟨Z750,(R Z5069 u56 56),Z750,Z750⟩,⟨Z1542,Z6481,Z1542,Z1542⟩,⟨Z2445,Z7474,Z2445,Z2445⟩,Z3319⟩,⟨⟨(R u4 Z995 4),Z5361,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1712,Z6663,Z1712,Z1712⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7760,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),(R Z3999 u8 8),(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨Z1247,(R Z6071 u104 104),Z1247,Z1247⟩,⟨(R u74 Z2150 74),(R Z7058 u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z669 u69 69),(R Z4836 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),Z6301,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2336,Z7340,Z2336,Z2336⟩,Z3239⟩,⟨⟨Z780,Z5092,Z780,Z780⟩,⟨(R u27 Z1571 27),(R Z6504 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2506 57),Z7646,(R u57 Z2506 57),(R u57 Z2506 57)⟩,Z3376⟩,⟨⟨Z1110,Z5481,Z1110,Z1110⟩,⟨(R u99 Z1800 99),(R Z6891 u71 71),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2792,Z7835,Z2792,Z2792⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1138 82),(R Z5689 u56 56),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1892 101),(R Z6938 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2842⟩,⟨⟨(R u74 Z501 74),(R Z4719 u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z6124 u71 71),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2209,(R Z7113 u71 71),Z2209,Z2209⟩,(R u57 Z3112 57)⟩,⟨⟨Z705,(R Z4876 u8 8),Z705,Z705⟩,⟨Z1509,Z6338,Z1509,Z1509⟩,⟨Z2380,Z7387,Z2380,Z2380⟩,Z3283⟩,⟨⟨Z821,Z5155,Z821,Z821⟩,⟨Z1623,Z6560,Z1623,Z1623⟩,⟨Z2594,Z7691,Z2594,Z2594⟩,Z3470⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3817,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R u85 Z1176 85),(R Z5819 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1972 37),Z6987,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z557 91),(R Z4767 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R Z6150 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2268 108),(R Z7136 u71 71),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3172⟩,⟨⟨Z726,(R Z4902 u8 8),Z726,Z726⟩,⟨Z1526,(R Z6461 u104 104),Z1526,Z1526⟩,⟨Z2429,Z7443,Z2429,Z2429⟩,Z3306⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5184,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1650,(R Z6621 u104 104),Z1650,Z1650⟩,⟨Z2700,Z7726,Z2700,Z2700⟩,Z3566⟩⟩,⟨⟨⟨Z293,Z3873,Z293,Z293⟩,⟨Z1233,Z6042,Z1233,Z1233⟩,⟨(R u121 Z2096 121),Z7024,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z640,(R Z4800 u8 8),Z640,Z640⟩,⟨(R u27 Z1402 27),Z6246,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2304 101),Z7295,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3203⟩,⟨⟨Z757,Z5073,Z757,Z757⟩,⟨Z1549,Z6486,Z1549,Z1549⟩,⟨Z2455,Z7480,Z2455,Z2455⟩,Z3327⟩,⟨⟨(R u82 Z1016 82),(R Z5408 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1735 u38 38),Z6680,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2760,Z7767,Z2760,Z2760⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z404 u68 68) u71 71) u104 104),(R (R Z4035 u8 8) u56 56),(R (R (R Z404 u68 68) u71 71) u104 104),(R (R (R Z404 u68 68) u71 71) u104 104)⟩,⟨Z1251,Z6082,Z1251,Z1251⟩,⟨(R u108 Z2157 108),(R Z7065 u71 71),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z674,(R (R Z4845 u8 8) u56 56),Z674,Z674⟩,⟨Z1477,Z6306,Z1477,Z1477⟩,⟨Z2345,Z7347,Z2345,Z2345⟩,Z3251⟩,⟨⟨Z787,Z5100,Z787,Z787⟩,⟨(R u91 Z1586 91),Z6513,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2537 u81 81) u97 97),Z7651,(R (R Z2537 u81 81) u97 97),(R (R Z2537 u81 81) u97 97)⟩,Z3384⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R Z5504 u56 56),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6898 u71 71),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,Z2801,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3749,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1148,Z5736,Z1148,Z1148⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6944,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2855⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4751 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1363 27),(R Z6128 u71 71),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2252 108),(R Z7118 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z709 74),(R Z4883 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1513,Z6342,Z1513,Z1513⟩,⟨Z2389,(R Z7426 u104 104),Z2389,Z2389⟩,(R Z3290 u56 56)⟩,⟨⟨Z825,Z5166,Z825,Z825⟩,⟨Z1630,Z6566,Z1630,Z1630⟩,⟨(R u52 Z2649 52),Z7696,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3483⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u8 8),Z3835,(R (R u4 Z167 4) u8 8),(R (R u4 Z167 4) u8 8)⟩,⟨(R u85 Z1187 85),(R Z5853 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z6993 u104 104),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z582 4),(R Z4771 u8 8),(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u91 Z1390 91),(R Z6159 u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2272 108),(R (R Z7150 u71 71) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3178⟩,⟨⟨Z732,Z4919,Z732,Z732⟩,⟨Z1530,Z6469,Z1530,Z1530⟩,⟨Z2433,Z7450,Z2433,Z2433⟩,Z3310⟩,⟨⟨(R u27 Z945 27),Z5190,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,(R Z6625 u104 104),Z1654,Z1654⟩,⟨(R u37 Z2714 37),(R Z7742 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3575⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3880,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1237,Z6058,Z1237,Z1237⟩,⟨(R Z2112 u97 97),Z7029,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2951 57)⟩,⟨⟨Z647,(R (R Z4809 u8 8) u56 56),Z647,Z647⟩,⟨(R u91 Z1424 91),Z6256,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),Z7301,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3207⟩,⟨⟨(R Z771 u71 71),Z5080,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1554 27),Z6490,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2467 108),Z7633,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3341⟩,⟨⟨(R u85 Z1077 85),Z5441,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6702,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7807 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6093,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2161 74),(R Z7071 u71 71),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z681,(R Z4853 u8 8),Z681,Z681⟩,⟨(R u85 Z1487 85),Z6312,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2353 u38 38),(R Z7354 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3260⟩,⟨⟨(R Z799 u8 8),Z5133,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z6525,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2547,(R Z7665 u104 104),Z2547,Z2547⟩,Z3390⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),(R Z5538 u56 56),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u52 Z1830 52),Z6920,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2805,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1131 85),Z5601,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1879 37),Z6927,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2828 u56 56)⟩,⟨⟨(R u65 Z447 65),Z4563,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,(R Z6105 u71 71),Z1307,Z1307⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z7079 u71 71),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3052⟩,⟨⟨(R u74 Z698 74),(R Z4861 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1501,Z6325,Z1501,Z1501⟩,⟨Z2367,Z7361,Z2367,Z2367⟩,Z3267⟩,⟨⟨Z811,Z5141,Z811,Z811⟩,⟨Z1614,(R Z6539 u104 104),Z1614,Z1614⟩,⟨(R u82 Z2574 82),Z7677,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R Z5757 u56 56),Z1158,Z1158⟩,⟨(R u101 Z1940 101),Z6977,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2894⟩,⟨⟨(R u27 Z522 27),(R Z4757 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),(R (R Z6137 u71 71) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2259 108),(R Z7126 u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z714 74),(R (R Z4890 u8 8) u56 56),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1518,Z6449,Z1518,Z1518⟩,⟨Z2403,Z7433,Z2403,Z2403⟩,Z3297⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z5175,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1642,(R Z6610 u104 104),Z1642,Z1642⟩,⟨(R u52 Z2657 52),(R Z7711 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3542⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3859,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1206,(R Z5871 u56 56),Z1206,Z1206⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7000,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4778 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1395 27),(R Z6164 u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),(R Z7162 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3194⟩,⟨⟨Z742,Z5065,Z742,Z742⟩,⟨Z1537,Z6474,Z1537,Z1537⟩,⟨Z2439,(R Z7465 u104 104),Z2439,Z2439⟩,Z3315⟩,⟨⟨(R u91 Z982 91),(R Z5294 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6656,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),Z7754,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3591⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z3979 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1244,Z6064,Z1244,Z1244⟩,⟨(R u108 Z2144 108),(R Z7053 u71 71),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z665 u69 69),(R Z4828 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1429 91),Z6282,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2325,(R Z7335 u104 104),Z2325,Z2325⟩,Z3219⟩,⟨⟨(R Z776 u71 71),Z5085,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1565 27),(R Z6501 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2477,Z7641,Z2477,Z2477⟩,Z3372⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5462,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u99 Z1797 99),(R Z6886 u71 71),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2784,(R Z7816 u104 104),Z2784,Z2784⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1135,Z5636,Z1135,Z1135⟩,⟨(R (R u37 Z1888 37) u38 38),Z6934,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2837⟩,⟨⟨(R u74 Z492 74),(R Z4659 u56 56),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1345 74),(R Z6112 u71 71),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 (R u99 Z2201 99) 108),(R Z7108 u71 71),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u74 Z702 74),(R Z4869 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1505,Z6330,Z1505,Z1505⟩,⟨Z2377,(R Z7375 u104 104),Z2377,Z2377⟩,Z3274⟩,⟨⟨Z818,Z5152,Z818,Z818⟩,⟨Z1620,Z6550,Z1620,Z1620⟩,⟨(R u82 Z2586 82),Z7686,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3463⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3813,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1170 u21 21),(R Z5783 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1960 37),Z6982,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u91 Z546 91),(R (R Z4764 u8 8) u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1382 91),(R Z6146 u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2265 108),(R Z7132 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3158⟩,⟨⟨Z721,(R (R Z4899 u8 8) u56 56),Z721,Z721⟩,⟨Z1523,Z6453,Z1523,Z1523⟩,⟨Z2416,Z7439,Z2416,Z2416⟩,Z3303⟩,⟨⟨(R u82 Z927 82),Z5180,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1647,(R Z6618 u104 104),Z1647,Z1647⟩,⟨(R u52 Z2667 52),Z7722,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3551⟩⟩,⟨⟨⟨Z287,Z3864,Z287,Z287⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6031 u71 71),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u57 Z2074 57),(R Z7014 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2942 121)⟩,⟨⟨Z619,(R Z4789 u8 8),Z619,Z619⟩,⟨(R u27 Z1399 27),Z6234,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),(R Z7170 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3200⟩,⟨⟨Z751,Z5070,Z751,Z751⟩,⟨Z1546,Z6482,Z1546,Z1546⟩,⟨Z2449,Z7476,Z2449,Z2449⟩,Z3321⟩,⟨⟨(R u52 (R u4 Z999 4) 52),(R Z5378 u56 56),(R u52 (R u4 Z999 4) 52),(R u52 (R u4 Z999 4) 52)⟩,⟨Z1726,Z6665,Z1726,Z1726⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7761,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3602⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u71 71) u104 104),(R Z4007 u8 8),(R (R (R Z401 u68 68) u71 71) u104 104),(R (R (R Z401 u68 68) u71 71) u104 104)⟩,⟨Z1248,(R Z6072 u104 104),Z1248,Z1248⟩,⟨(R u108 Z2154 108),(R (R Z7060 u71 71) u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z670 u69 69),(R Z4838 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1470,Z6302,Z1470,Z1470⟩,⟨Z2339,Z7342,Z2339,Z2339⟩,Z3245⟩,⟨⟨Z781,Z5097,Z781,Z781⟩,⟨(R u91 Z1580 91),Z6509,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z7647,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3378⟩,⟨⟨Z1111,Z5487,Z1111,Z1111⟩,⟨(R u99 Z1801 99),(R (R Z6893 u71 71) u104 104),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2796,Z7836,Z2796,Z2796⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3743,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1139 82),Z5691,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1895 101),Z6940,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2843⟩,⟨⟨(R u74 Z504 74),Z4731,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u82 Z1351 82),(R Z6125 u71 71),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u99 Z2214 99),(R Z7115 u71 71),(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u57 Z3118 57)⟩,⟨⟨Z706,(R (R Z4879 u8 8) u56 56),Z706,Z706⟩,⟨Z1510,Z6339,Z1510,Z1510⟩,⟨Z2381,Z7390,Z2381,Z2381⟩,(R Z3285 u56 56)⟩,⟨⟨Z822,Z5159,Z822,Z822⟩,⟨Z1626,Z6561,Z1626,Z1626⟩,⟨(R u99 Z2632 99),Z7692,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3472⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3823,(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨(R u85 Z1178 85),(R Z5847 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1973 37),Z6989,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2917 57)⟩,⟨⟨Z560,(R Z4768 u8 8),Z560,Z560⟩,⟨(R u91 Z1387 91),(R Z6152 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2269 108),(R (R Z7146 u71 71) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3173⟩,⟨⟨Z727,(R Z4903 u8 8),Z727,Z727⟩,⟨Z1527,(R Z6462 u104 104),Z1527,Z1527⟩,⟨Z2430,(R Z7445 u104 104),Z2430,Z2430⟩,Z3307⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5185,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1651,(R Z6622 u104 104),Z1651,Z1651⟩,⟨(R u37 Z2703 37),Z7730,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3875,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1234,Z6044,Z1234,Z1234⟩,⟨(R u121 Z2100 121),Z7025,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z642,(R Z4801 u8 8),Z642,Z642⟩,⟨(R u91 Z1421 91),Z6248,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2307 101),Z7296,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3204⟩,⟨⟨Z760,Z5076,Z760,Z760⟩,⟨Z1550,Z6487,Z1550,Z1550⟩,⟨(R u108 Z2462 108),Z7481,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3331⟩,⟨⟨(R u82 Z1026 82),(R Z5412 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1737 u38 38),Z6681,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2762,(R Z7803 u104 104),Z2762,Z2762⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u104 104),Z4123,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1254,Z6084,Z1254,Z1254⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z7066 u71 71),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z675,(R Z4847 u8 8),Z675,Z675⟩,⟨(R u85 Z1481 85),Z6307,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2348,Z7348,Z2348,Z2348⟩,Z3257⟩,⟨⟨Z790,Z5105,Z790,Z790⟩,⟨(R u91 Z1590 91),Z6515,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,(R Z7661 u104 104),Z2541,Z2541⟩,Z3385⟩,⟨⟨(R u85 Z1123 85),Z5506,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6899 u71 71),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,Z2802,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3750,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1154,Z5737,Z1154,Z1154⟩,⟨(R u101 Z1936 101),Z6971,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2856⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z4752 u8 8),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1373 27),(R Z6129 u71 71),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u108 Z2253 108),(R (R Z7120 u71 71) u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z710 74),(R (R Z4885 u8 8) u56 56),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1514,Z6343,Z1514,Z1514⟩,⟨Z2392,Z7428,Z2392,Z2392⟩,Z3291⟩,⟨⟨Z826,Z5169,Z826,Z826⟩,⟨Z1631,Z6568,Z1631,Z1631⟩,⟨(R u52 Z2650 52),(R Z7706 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3527⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3837,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1189 85),(R Z5857 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1998 101),Z6995,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4772 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1391 91),(R Z6160 u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2273 108),(R (R Z7151 u71 71) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3180⟩,⟨⟨Z733,Z5005,Z733,Z733⟩,⟨Z1531,Z6470,Z1531,Z1531⟩,⟨Z2434,Z7451,Z2434,Z2434⟩,Z3311⟩,⟨⟨(R u91 Z967 91),Z5214,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,(R Z6626 u104 104),Z1655,Z1655⟩,⟨(R u101 Z2729 101),(R Z7743 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3881,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1238,Z6060,Z1238,Z1238⟩,⟨Z2117,Z7030,Z2117,Z2117⟩,(R u57 Z2953 57)⟩,⟨⟨Z650,(R Z4811 u8 8),Z650,Z650⟩,⟨(R u91 Z1425 91),(R Z6261 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),Z7304,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3208⟩,⟨⟨(R Z772 u71 71),Z5081,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1558 27),Z6491,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2468 108),(R Z7635 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3351⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5443,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6706,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7809 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4175 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6094,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2162 74),(R Z7072 u71 71),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z685,(R (R Z4855 u8 8) u56 56),Z685,Z685⟩,⟨(R u85 Z1488 85),(R Z6317 u104 104),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2354 u38 38),Z7356,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3262⟩,⟨⟨(R Z801 u8 8),(R Z5134 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),Z6529,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2552 52),(R Z7666 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3432⟩,⟨⟨(R u85 (R u82 Z1127 82) 85),(R Z5568 u56 56),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u4 Z1831 4),Z6921,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2806,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1132 82),Z5606,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1880 37),Z6929,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z450 65),(R Z4575 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1330 u10 10),(R Z6106 u71 71),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2195 u35 35) u44 44),(R Z7080 u71 71),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R Z3075 u44 44)⟩,⟨⟨Z699,(R (R Z4864 u8 8) u56 56),Z699,Z699⟩,⟨Z1502,Z6326,Z1502,Z1502⟩,⟨Z2371,(R Z7371 u104 104),Z2371,Z2371⟩,Z3268⟩,⟨⟨Z812,Z5146,Z812,Z812⟩,⟨Z1616,(R Z6540 u104 104),Z1616,Z1616⟩,⟨(R u82 Z2577 82),Z7679,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3799,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,(R Z5770 u56 56),Z1167,Z1167⟩,⟨(R u101 Z1941 101),Z6979,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2900⟩,⟨⟨(R u27 Z531 27),(R Z4760 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),(R (R Z6138 u71 71) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2260 108),(R Z7127 u71 71),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z715 74),(R Z4892 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1519,Z6450,Z1519,Z1519⟩,⟨Z2404,Z7434,Z2404,Z2404⟩,Z3298⟩,⟨⟨(R u82 Z920 82),Z5177,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1643,(R Z6611 u104 104),Z1643,Z1643⟩,⟨(R u52 Z2661 52),Z7718,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3860,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1212,(R Z5882 u71 71),Z1212,Z1212⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7010 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z4780 u8 8) u56 56),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1396 27),(R Z6165 u71 71),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2281 37),(R Z7164 u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3196⟩,⟨⟨Z744,Z5066,Z744,Z744⟩,⟨Z1539,Z6475,Z1539,Z1539⟩,⟨Z2443,(R Z7466 u104 104),Z2443,Z2443⟩,Z3316⟩,⟨⟨(R Z985 u81 81),Z5297,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6661,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2740 101),Z7756,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3593⟩⟩,⟨⟨⟨Z326,(R Z3983 u8 8),Z326,Z326⟩,⟨Z1245,(R Z6069 u104 104),Z1245,Z1245⟩,⟨(R u108 Z2145 108),(R Z7056 u71 71),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z666 u69 69),(R Z4831 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1430 91),Z6285,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2329,Z7337,Z2329,Z2329⟩,Z3233⟩,⟨⟨Z777,Z5086,Z777,Z777⟩,⟨(R u27 Z1566 27),(R Z6502 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2480 108),Z7642,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3373⟩,⟨⟨Z1095,Z5463,Z1095,Z1095⟩,⟨(R u99 Z1798 99),(R Z6889 u71 71),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨Z2790,(R Z7817 u104 104),Z2790,Z2790⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1136,Z5656,Z1136,Z1136⟩,⟨(R u101 Z1889 101),Z6935,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2839⟩,⟨⟨(R u74 Z495 74),Z4667,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z6121 u71 71),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z7110 u71 71) u104 104),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3105⟩,⟨⟨(R u74 Z703 74),(R (R Z4872 u8 8) u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1507,Z6332,Z1507,Z1507⟩,⟨Z2378,Z7383,Z2378,Z2378⟩,Z3277⟩,⟨⟨Z819,(R Z5153 u56 56),Z819,Z819⟩,⟨Z1621,Z6552,Z1621,Z1621⟩,⟨(R u82 Z2587 82),Z7687,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3465⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3814,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1174 u21 21),(R Z5784 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1961 37),(R Z6984 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u91 Z550 91),(R Z4765 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R Z6148 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2266 108),(R Z7134 u71 71),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3161⟩,⟨⟨Z724,(R (R Z4900 u8 8) u56 56),Z724,Z724⟩,⟨Z1524,Z6455,Z1524,Z1524⟩,⟨Z2418,Z7441,Z2418,Z2418⟩,Z3304⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5181,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1648,(R Z6619 u104 104),Z1648,Z1648⟩,⟨(R (R u52 Z2670 52) u56 56),Z7724,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3563⟩⟩,⟨⟨⟨Z288,Z3866,Z288,Z288⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z6032 u71 71),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2086,(R Z7015 u104 104),Z2086,Z2086⟩,(R u121 Z2943 121)⟩,⟨⟨Z622,(R Z4792 u8 8),Z622,Z622⟩,⟨(R u27 Z1400 27),Z6236,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2294 37),(R Z7171 u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3201⟩,⟨⟨Z753,Z5071,Z753,Z753⟩,⟨Z1547,Z6483,Z1547,Z1547⟩,⟨Z2450,Z7477,Z2450,Z2450⟩,Z3322⟩,⟨⟨(R u52 (R u4 Z1008 4) 52),(R Z5399 u56 56),(R u52 (R u4 Z1008 4) 52),(R u52 (R u4 Z1008 4) 52)⟩,⟨(R Z1733 u38 38),Z6666,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2753,Z7762,Z2753,Z2753⟩,Z3603⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u71 71) u104 104),(R Z4011 u8 8),(R (R (R Z402 u68 68) u71 71) u104 104),(R (R (R Z402 u68 68) u71 71) u104 104)⟩,⟨Z1249,Z6078,Z1249,Z1249⟩,⟨(R u108 Z2155 108),(R Z7062 u71 71),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z671,(R Z4842 u8 8),Z671,Z671⟩,⟨(R u85 Z1475 85),Z6303,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2341,Z7343,Z2341,Z2341⟩,Z3246⟩,⟨⟨Z783,(R Z5098 u56 56),Z783,Z783⟩,⟨(R u91 Z1584 91),Z6510,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2519 121),Z7649,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3380⟩,⟨⟨Z1115,Z5493,Z1115,Z1115⟩,⟨(R u99 Z1811 99),(R Z6895 u71 71),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2797,Z7840,Z2797,Z2797⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1140 82),Z5715,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1896 101),Z6941,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2850⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z4747 u8 8) u56 56),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u74 Z1352 74),(R Z6126 u71 71),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2250 108),(R Z7116 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z707,(R Z4881 u8 8),Z707,Z707⟩,⟨Z1511,Z6340,Z1511,Z1511⟩,⟨Z2382,Z7423,Z2382,Z2382⟩,(R Z3288 u56 56)⟩,⟨⟨Z823,Z5162,Z823,Z823⟩,⟨Z1628,Z6562,Z1628,Z1628⟩,⟨(R u99 Z2639 99),Z7694,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3475⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z3824,(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨Z1181,(R Z5848 u56 56),Z1181,Z1181⟩,⟨(R u37 Z1974 37),Z6990,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z565,(R Z4769 u8 8),Z565,Z565⟩,⟨(R u91 Z1388 91),(R Z6157 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2270 108),(R (R Z7147 u71 71) u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3174⟩,⟨⟨Z728,Z4910,Z728,Z728⟩,⟨Z1528,(R Z6463 u104 104),Z1528,Z1528⟩,⟨Z2431,Z7447,Z2431,Z2431⟩,Z3308⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z5187 u56 56),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1652,(R Z6623 u104 104),Z1652,Z1652⟩,⟨(R u37 Z2708 37),Z7731,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3876,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1235,Z6054,Z1235,Z1235⟩,⟨(R u121 Z2102 121),Z7026,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z643,(R Z4802 u8 8),Z643,Z643⟩,⟨(R u91 Z1422 91),Z6250,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2310 101),Z7297,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3205⟩,⟨⟨Z763,Z5078,Z763,Z763⟩,⟨Z1551,Z6488,Z1551,Z1551⟩,⟨Z2464,Z7482,Z2464,Z2464⟩,Z3337⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5431,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1750,Z6688,Z1750,Z1750⟩,⟨Z2771,(R Z7805 u104 104),Z2771,Z2771⟩,Z3615⟩⟩,⟨⟨⟨Z406,Z4139,Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6090,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7067 u71 71),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z679,(R Z4849 u8 8),Z679,Z679⟩,⟨(R u85 Z1482 85),Z6308,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2350 u38 38),Z7350,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3258⟩,⟨⟨Z793,Z5125,Z793,Z793⟩,⟨(R u91 Z1591 91),Z6521,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2542 52),(R Z7662 u104 104),(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3386⟩,⟨⟨(R u85 Z1124 85),Z5507,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6900 u71 71),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2803,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R Z5747 u56 56),Z1155,Z1155⟩,⟨(R u101 Z1937 101),Z6972,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2858⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4753 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1375 27),(R Z6130 u71 71),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2254 108),(R Z7122 u71 71),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z711,(R Z4886 u8 8),Z711,Z711⟩,⟨Z1515,Z6344,Z1515,Z1515⟩,⟨Z2394,Z7429,Z2394,Z2394⟩,Z3293⟩,⟨⟨Z827,Z5171,Z827,Z827⟩,⟨Z1635,(R Z6606 u104 104),Z1635,Z1635⟩,⟨(R u52 Z2651 52),(R Z7707 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3530⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3840,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1199 u71 71),(R Z5863 u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2016,Z6996,Z2016,Z2016⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z592 74),(R Z4774 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1392 91),(R Z6161 u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2274 108),(R Z7158 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3181⟩,⟨⟨Z735,(R Z5038 u56 56),Z735,Z735⟩,⟨Z1532,Z6471,Z1532,Z1532⟩,⟨Z2435,Z7452,Z2435,Z2435⟩,Z3312⟩,⟨⟨(R u91 Z971 91),Z5215,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,(R Z6627 u104 104),Z1656,Z1656⟩,⟨(R u101 Z2732 101),(R Z7745 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3578⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3883,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1240,Z6061,Z1240,Z1240⟩,⟨Z2122,Z7034,Z2122,Z2122⟩,(R u57 Z2954 57)⟩,⟨⟨Z654,(R (R Z4822 u8 8) u56 56),Z654,Z654⟩,⟨(R u91 Z1426 91),(R Z6262 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),Z7305,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3209⟩,⟨⟨Z773,Z5082,Z773,Z773⟩,⟨(R u27 Z1559 27),Z6492,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,Z7637,Z2471,Z2471⟩,Z3352⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5452,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6709,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z2778 u38 38),(R Z7810 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4187,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6095,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2163 74),(R (R Z7074 u71 71) u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z686,(R Z4856 u8 8),Z686,Z686⟩,⟨(R u85 Z1493 85),(R Z6318 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2355 u38 38),Z7357,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3263⟩,⟨⟨(R Z803 u8 8),Z5135,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1598 91),Z6531,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2553 52),Z7673,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3433⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),Z5587,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6922,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,Z2821,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1133 82),Z5625,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u37 Z1881 37),Z6930,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2830 u56 56)⟩,⟨⟨(R u74 Z488 74),Z4643,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z6109 u71 71),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 Z2197 108),(R Z7081 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z700,(R Z4865 u8 8),Z700,Z700⟩,⟨Z1503,Z6328,Z1503,Z1503⟩,⟨Z2375,(R Z7372 u104 104),Z2375,Z2375⟩,Z3270⟩,⟨⟨Z813,Z5149,Z813,Z813⟩,⟨Z1617,Z6546,Z1617,Z1617⟩,⟨Z2584,Z7680,Z2584,Z2584⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1168,(R Z5775 u56 56),Z1168,Z1168⟩,⟨(R Z1957 u104 104),Z6980,(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u91 Z541 91),(R Z4761 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),(R (R Z6140 u71 71) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2263 108),(R (R Z7129 u71 71) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z716 74),(R (R Z4894 u8 8) u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1520,Z6451,Z1520,Z1520⟩,⟨Z2406,(R Z7436 u104 104),Z2406,Z2406⟩,Z3299⟩,⟨⟨(R u82 Z922 82),Z5178,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1644,(R Z6612 u104 104),Z1644,Z1644⟩,⟨(R u52 Z2662 52),Z7720,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3861,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5946,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7011 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u108 Z610 108),(R Z4782 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1397 27),(R Z6166 u71 71),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2284 37),(R Z7165 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3198⟩,⟨⟨Z747,Z5067,Z747,Z747⟩,⟨Z1540,Z6476,Z1540,Z1540⟩,⟨Z2444,(R Z7467 u104 104),Z2444,Z2444⟩,Z3317⟩,⟨⟨Z989,(R Z5309 u56 56),Z989,Z989⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6662,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7757,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3596⟩⟩,⟨⟨⟨Z393,(R Z3995 u8 8),Z393,Z393⟩,⟨Z1246,(R Z6070 u104 104),Z1246,Z1246⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z7057 u71 71),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z668 u69 69),(R (R Z4834 u8 8) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1447,Z6286,Z1447,Z1447⟩,⟨Z2330,Z7338,Z2330,Z2330⟩,Z3234⟩,⟨⟨Z778,Z5091,Z778,Z778⟩,⟨(R u27 Z1570 27),(R Z6503 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2485 u104 104),(R Z7644 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3375⟩,⟨⟨Z1109,(R Z5469 u56 56),Z1109,Z1109⟩,⟨(R u99 Z1799 99),(R Z6890 u71 71),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2791,Z7834,Z2791,Z2791⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3724,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1137,Z5661,Z1137,Z1137⟩,⟨(R u101 Z1891 101),Z6936,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2841⟩,⟨⟨(R u74 Z497 74),(R Z4715 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1349 74),(R Z6122 u71 71),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u99 Z2207 99),(R Z7112 u71 71),(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z704 74),(R Z4874 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1508,Z6337,Z1508,Z1508⟩,⟨Z2379,Z7385,Z2379,Z2379⟩,Z3280⟩,⟨⟨Z820,Z5154,Z820,Z820⟩,⟨Z1622,Z6558,Z1622,Z1622⟩,⟨(R Z2588 u116 116),(R Z7689 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3816,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u85 Z1175 85),(R Z5798 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1962 37),Z6986,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u91 Z555 91),(R Z4766 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R Z6149 u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2267 108),(R Z7135 u71 71),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3166⟩,⟨⟨Z725,(R Z4901 u8 8),Z725,Z725⟩,⟨Z1525,Z6456,Z1525,Z1525⟩,⟨Z2427,Z7442,Z2427,Z2427⟩,Z3305⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R Z5183 u56 56),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1649,(R Z6620 u104 104),Z1649,Z1649⟩,⟨(R (R u52 Z2672 52) u56 56),Z7725,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨Z289,Z3868,Z289,Z289⟩,⟨Z1232,Z6038,Z1232,Z1232⟩,⟨(R u121 Z2093 121),Z7022,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2945 121)⟩,⟨⟨Z639,(R (R Z4795 u8 8) u56 56),Z639,Z639⟩,⟨(R u27 Z1401 27),Z6245,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2296 37),(R Z7172 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3202⟩,⟨⟨Z754,Z5072,Z754,Z754⟩,⟨Z1548,Z6485,Z1548,Z1548⟩,⟨Z2451,Z7478,Z2451,Z2451⟩,Z3326⟩,⟨⟨(R u52 (R u4 Z1009 4) 52),(R Z5404 u56 56),(R u52 (R u4 Z1009 4) 52),(R u52 (R u4 Z1009 4) 52)⟩,⟨(R Z1734 u38 38),Z6672,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2758,Z7766,Z2758,Z2758⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),(R (R Z4033 u8 8) u56 56),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1250,Z6080,Z1250,Z1250⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z7063 u71 71),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z673,(R Z4843 u8 8),Z673,Z673⟩,⟨Z1476,Z6305,Z1476,Z1476⟩,⟨Z2342,(R Z7345 u104 104),Z2342,Z2342⟩,Z3247⟩,⟨⟨Z784,Z5099,Z784,Z784⟩,⟨(R u91 Z1585 91),Z6512,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z7650,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3382⟩,⟨⟨(R (R Z1117 u18 18) u21 21),(R Z5495 u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6896 u71 71),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2800,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3746,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1141,(R Z5734 u56 56),Z1141,Z1141⟩,⟨(R u101 Z1901 101),Z6943,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2853⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4749 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z6127 u71 71),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u108 Z2251 108),(R Z7117 u71 71),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z708 74),(R Z4882 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1512,Z6341,Z1512,Z1512⟩,⟨Z2388,Z7424,Z2388,Z2388⟩,(R Z3289 u56 56)⟩,⟨⟨Z824,Z5165,Z824,Z824⟩,⟨Z1629,Z6564,Z1629,Z1629⟩,⟨(R Z2642 u116 116),Z7695,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3479⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),Z3830,(R (R u4 Z166 4) u8 8),(R (R u4 Z166 4) u8 8)⟩,⟨Z1183,(R Z5849 u56 56),Z1183,Z1183⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6991,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z570 4),(R Z4770 u8 8),(R u4 Z570 4),(R u4 Z570 4)⟩,⟨(R u91 Z1389 91),(R Z6158 u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2271 108),(R (R Z7149 u71 71) u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3175⟩,⟨⟨Z729,Z4914,Z729,Z729⟩,⟨Z1529,(R Z6464 u104 104),Z1529,Z1529⟩,⟨Z2432,Z7448,Z2432,Z2432⟩,Z3309⟩,⟨⟨(R u27 Z941 27),(R Z5188 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,(R Z6624 u104 104),Z1653,Z1653⟩,⟨(R u37 Z2712 37),Z7732,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3879,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1236,Z6056,Z1236,Z1236⟩,⟨(R u121 Z2109 121),Z7028,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z644,(R Z4806 u8 8),Z644,Z644⟩,⟨(R u91 Z1423 91),Z6254,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),(R Z7299 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3206⟩,⟨⟨Z766,Z5079,Z766,Z766⟩,⟨Z1552,Z6489,Z1552,Z1552⟩,⟨Z2465,Z7486,Z2465,Z2465⟩,Z3339⟩,⟨⟨(R u85 Z1070 85),Z5432,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1755,Z6701,Z1755,Z1755⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7806 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4147,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6092,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,(R Z7070 u71 71),Z2160,Z2160⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z680,(R Z4852 u8 8),Z680,Z680⟩,⟨Z1483,Z6310,Z1483,Z1483⟩,⟨(R Z2351 u38 38),Z7352,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3259⟩,⟨⟨Z796,Z5128,Z796,Z796⟩,⟨(R u91 Z1592 91),Z6523,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2544 52),(R Z7664 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3388⟩,⟨⟨(R u85 Z1125 85),Z5508,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1818,Z6917,Z1818,Z1818⟩,Z2804,Z3690⟩⟩⟩,⟨⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z1156,(R Z5748 u56 56),Z1156,Z1156⟩,⟨(R u101 Z1938 101),(R Z6974 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2887⟩,⟨⟨(R u27 Z518 27),(R Z4755 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1376 27),(R Z6131 u71 71),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2255 108),(R Z7123 u71 71),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z712,(R Z4887 u8 8),Z712,Z712⟩,⟨Z1516,Z6346,Z1516,Z1516⟩,⟨Z2398,Z7431,Z2398,Z2398⟩,Z3294⟩,⟨⟨Z828,Z5172,Z828,Z828⟩,⟨Z1640,(R Z6608 u104 104),Z1640,Z1640⟩,⟨(R u52 Z2655 52),(R Z7709 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3536⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3841,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1201,(R Z5869 u56 56),Z1201,Z1201⟩,⟨(R (R Z2032 u38 38) u56 56),Z6998,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4776 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1393 91),(R Z6162 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2275 108),(R Z7160 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3192⟩,⟨⟨Z738,Z5057,Z738,Z738⟩,⟨Z1533,Z6472,Z1533,Z1533⟩,⟨Z2437,(R Z7462 u104 104),Z2437,Z2437⟩,Z3313⟩,⟨⟨(R u91 Z979 91),Z5221,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1657,(R Z6628 u104 104),Z1657,Z1657⟩,⟨(R u101 Z2734 101),(R Z7746 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3579⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3886,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1241,Z6062,Z1241,Z1241⟩,⟨Z2134,Z7035,Z2134,Z2134⟩,(R u57 Z2956 57)⟩,⟨⟨Z656,(R Z4826 u8 8),Z656,Z656⟩,⟨(R u91 Z1427 91),(R Z6264 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),Z7332,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3210⟩,⟨⟨(R Z774 u71 71),Z5083,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1560 27),Z6494,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2473 108),Z7638,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3353⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z5460 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6712,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7811 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3633⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4239 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6096,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2191 u35 35) u44 44),(R Z7076 u71 71),(R (R Z2191 u35 35) u44 44),(R (R Z2191 u35 35) u44 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z687,(R Z4857 u8 8),Z687,Z687⟩,⟨Z1496,(R Z6319 u104 104),Z1496,Z1496⟩,⟨Z2361,Z7359,Z2361,Z2361⟩,Z3264⟩,⟨⟨Z805,Z5136,Z805,Z805⟩,⟨Z1606,(R Z6537 u104 104),Z1606,Z1606⟩,⟨(R u52 Z2555 52),Z7675,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3437⟩,⟨⟨(R u85 Z1129 85),Z5591,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z6924 u104 104),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,Z2825,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31914 ok31914)
