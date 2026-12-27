import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s32659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 57349) (lf 57349)) (node (lf 15369412741) (lf 116559507521576) (lf 15369412741) (lf 15369412741)) (node (lf 141300197744801) (lf 5460875831733246869512) (lf 141300197744801) (lf 141300197744801)) (lf 62129722662957)) (node (node (lf 900812294652502150) (lf 3342701) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719375) (lf 136354475212896) (lf 3288719375) (lf 3288719375)) (node (lf 13490495625) (lf 107761535320076) (lf 13490495625) (lf 13490495625)) (lf 141303419363537)) (node (node (lf 14429659287) (lf 954870333855924252) (lf 14429659287) (lf 14429659287)) (node (lf 516135) (lf 9298113862040845713436) (lf 516135) (lf 516135)) (node (lf 14430134419) (lf 8707655917696434176020) (lf 14430134419) (lf 14430134419)) (lf 16980599003)) (node (node (lf 103914654638221) (lf 1135024766928781398) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187757) (lf 9298276000423524368428) (lf 106115557187757) (lf 106115557187757)) (node (lf 1567305452923551772) (lf 140749300564016) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 141304359002305))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 131952938975276) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 96766150443016) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 132507057627309)) (node (node (lf 1216014783430647814) (lf 3449251) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131404458745999) (lf 7084324427007554584600) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925339) (lf 129751768203276) (lf 1925339) (lf 1925339)) (lf 811091)) (node (node (lf 84122774184073) (lf 900827139401121836) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 6420241649148895789096) (lf 3825541145) (lf 3825541145)) (node (lf 1540278906820018198) (lf 8781587009179482718228) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 141304224768237)) (node (node (lf 53328528793629) (lf 1117024662070427760) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 9150539925943575281722) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 9445624786226239815748) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171700960))) (node (node (node (lf 1220741) (lf 3162443) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 139650057355316) (lf 12416589993) (lf 12416589993)) (node (lf 125908377247941) (lf 130851011411976) (lf 125908377247941) (lf 125908377247941)) (lf 69826438291503)) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 7084324429206577840156) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 8707655914397899292686) (lf 16040730831) (lf 16040730831)) (lf 8389566517)) (node (node (lf 10671595667) (lf 1135014320561684532) (lf 10671595667) (lf 10671595667)) (node (lf 8254890043) (lf 9150539916047970631720) (lf 8254890043) (lf 8254890043)) (node (lf 15101239497) (lf 107762877497376) (lf 15101239497) (lf 15101239497)) (lf 141304358985967)) (node (node (lf 123705863954585) (lf 138548666662936) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341871) (lf 9372062987713613070400) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 8707800060372300988486) (lf 16443613413) (lf 16443613413)) (lf 3195149))) (node (node (node (lf 13355901063) (lf 3342685) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350157) (lf 131954818023496) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 6493974566855176880140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974385)) (node (node (lf 117110136316053) (lf 16107724912) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564880044) (lf 8855274910680699322396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178579145) (lf 1163278) (lf 132505178579145) (lf 132505178579145)) (lf 206716776947828)) (node (node (lf 18143888187405) (lf 1026930679290298440) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 7379562415175108132908) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794139) (lf 103365904662576) (lf 1794139) (lf 1794139)) (lf 70927023743073)) (node (node (lf 1859747) (lf 136349911810076) (lf 1859747) (lf 1859747)) (node (lf 70922862567473) (lf 9298276029010826690656) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925227) (lf 2097280) (lf 1925227) (lf 1925227)) (lf 3408153)))) (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 1026919682362589316) (lf 126455112319016) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 106115557105825) (lf 78074452492296) (lf 106115557105825) (lf 106115557105825)) (lf 13429734148749317144620)) (node (node (lf 147337511018500) (lf 3309935) (lf 147337511018500) (lf 147337511018500)) (node (lf 3154436111) (lf 138553766936676) (lf 3154436111) (lf 3154436111)) (node (lf 876623) (lf 108861046964236) (lf 876623) (lf 876623)) (lf 141303419347121)) (node (node (lf 14429708439) (lf 900827138461597726) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 9298167905236374257692) (lf 1515671) (lf 1515671)) (node (lf 5704933445) (lf 7674728321559367811092) (lf 5704933445) (lf 5704933445)) (lf 17114816699)) (node (node (lf 18144022421519) (lf 1080987068958376032) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399665309) (lf 9150539919346505515054) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 108864268189756) (lf 1843297) (lf 1843297)) (lf 141304358904033))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 105564793733166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 811075) (lf 7305793433487435923464) (lf 811075) (lf 811075)) (lf 139104127393965)) (node (node (lf 113260302033030) (lf 3187075) (lf 113260302033030) (lf 113260302033030)) (node (lf 1071961176731410574) (lf 6346436651858344083484) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432077) (lf 6493920524759159963662) (lf 14027432077) (lf 14027432077)) (lf 2007251)) (node (node (lf 10268893321) (lf 954870335063883822) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 8264916056523206393896) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 130851816718356) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719037)) (node (node (lf 35736342732825) (lf 1144050657881211000) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401632412) (lf 9298276008120105762874) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8634112179769926238370) (lf 8781587035567761784900) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482770504547611443392))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802173576) (lf 125356808634426) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670170696942895236) (lf 78074720927756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132507192090855)) (node (node (lf 83417800140907063963435012) (lf 13087604776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333661736) (lf 9297933718055750565916) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16040714383) (lf 103363622961166) (lf 16040714383) (lf 16040714383)) (lf 16980582645)) (node (node (lf 14698127507) (lf 1144021520219095098) (lf 14698127507) (lf 14698127507)) (node (lf 16845873339) (lf 9298167911833444024360) (lf 16845873339) (lf 16845873339)) (node (lf 14295834777) (lf 108862389141536) (lf 14295834777) (lf 14295834777)) (lf 1153061709118554302)) (node (node (lf 123708011454621) (lf 94568469331996) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575583) (lf 8855464092651374805076) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 140750776959046) (lf 1892455) (lf 1892455)) (lf 3326221))) (node (node (node (lf 9740061028098481635332) (lf 3391845) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685025453) (lf 123159530176596) (lf 12685025453) (lf 12685025453)) (node (lf 44535120453701) (lf 87970325725196) (lf 44535120453701) (lf 44535120453701)) (lf 70926084202577)) (node (node (lf 7822122132367603810436) (lf 878287699444989976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387141674337476628) (lf 8265006121918684200988) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1008921229322191048) (lf 130851414065166) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17249018101)) (node (node (lf 4093911069) (lf 1135017070347386952) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311925) (lf 9298023798844391161900) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056411) (lf 107763951239216) (lf 2056411) (lf 2056411)) (lf 70926889590881)) (node (node (lf 12148121763) (lf 105563719991326) (lf 12148121763) (lf 12148121763)) (node (lf 70922862469153) (lf 9372081021903331885156) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449960547) (lf 130857722298476) (lf 7449960547) (lf 7449960547)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 139649252048936) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 81372987424776) (lf 141300197695665) (lf 141300197695665)) (lf 132507057873069)) (node (node (lf 94568470126724) (lf 3391859) (lf 94568470126724) (lf 94568470126724)) (node (lf 61026049777679) (lf 136355548954736) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679555) (lf 114358605185036) (lf 1679555) (lf 1679555)) (lf 1085498367919390896)) (node (node (lf 13745439023113) (lf 1080971123556745246) (lf 13745439023113) (lf 13745439023113)) (node (lf 104465954029718) (lf 9150620974244193681436) (lf 104465954029718) (lf 104465954029718)) (node (lf 14295916693) (lf 7674737328758622568468) (lf 14295916693) (lf 14295916693)) (lf 8389615725)) (node (node (lf 12819112095) (lf 1035953271707844708) (lf 12819112095) (lf 12819112095)) (node (lf 106115557138589) (lf 7084387492795500675124) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010214945) (lf 130854501072956) (lf 70925010214945) (lf 70925010214945)) (lf 141304224751841))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 10920724719606218145800) (lf 125356003328046) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1859779) (lf 108860778528776) (lf 1859779) (lf 1859779)) (lf 9298240007368015970476)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 8264898035527627112476) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 81373390077966) (lf 1695823) (lf 1695823)) (lf 137455329886418)) (node (node (lf 101715094446217) (lf 1080971124630487086) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 8855220874082240544808) (lf 12953526425) (lf 12953526425)) (node (lf 16711868629) (lf 140747421515796) (lf 16711868629) (lf 16711868629)) (lf 1153060609606975676)) (node (node (lf 10625612834976808796184) (lf 94568200896536) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592315) (lf 9150593972437638709312) (lf 4362592315) (lf 4362592315)) (node (lf 1603345246266892386) (lf 130855037943876) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 3408215) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966965354530) (lf 109964048269376) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 98530627489893313900199942) (lf 6936642381429482881036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203907735727)) (node (node (lf 86321931657363) (lf 13087752250) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849705) (lf 8264925057125391384604) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192783) (lf 8707745986390446866446) (lf 62128917192783) (lf 62128917192783)) (lf 16980549861)) (node (node (lf 14698373279) (lf 1026927930309902400) (lf 14698373279) (lf 14698373279)) (node (lf 35738222026805) (lf 8855220876281263800364) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711950489) (lf 9445669802431304302624) (lf 16711950489) (lf 16711950489)) (lf 2105473)) (node (node (lf 8265006124671624773784) (lf 105563585773596) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325179) (lf 9298239993616737894484) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 1704016) (lf 131407143526599) (lf 131407143526599)) (lf 3260687))) (node (node (node (lf 9740205152083657170948) (lf 3359079) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812916909) (lf 139652204838996) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614661) (lf 7305703363693911605260) (lf 114912455614661) (lf 114912455614661)) (lf 70926084186161)) (node (node (lf 7822230220957885309060) (lf 900827138058944536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685090997) (lf 9371810766343270563868) (lf 12685090997) (lf 12685090997)) (node (lf 1080987069898653896) (lf 7674566191972782178324) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2056315)) (node (node (lf 10805813397) (lf 1026937276360065108) (lf 10805813397) (lf 10805813397)) (node (lf 33538661785629) (lf 9298059827641410191404) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389353557) (lf 108863462883376) (lf 8389353557) (lf 8389353557)) (lf 70926889394241)) (node (node (lf 11611218053) (lf 126454441230366) (lf 11611218053) (lf 11611218053)) (node (lf 96718788228421268288176160) (lf 9372081028500401651824) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16040960235) (lf 3375401)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 105564659515436) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 7231844327605877866504) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507057823949)) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015240155279) (lf 139654620758136) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794255) (lf 1146892) (lf 1794255) (lf 1794255)) (lf 958563)) (node (node (lf 10330428900450345598996) (lf 1026927928699289640) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639541) (lf 9372026939125384740892) (lf 8120639541) (lf 8120639541)) (node (lf 16443416725) (lf 9445624759837960749076) (lf 16443416725) (lf 16443416725)) (lf 8658067517)) (node (node (lf 12819095695) (lf 1144039662764933220) (lf 12819095695) (lf 12819095695)) (node (lf 139101174472861) (lf 8855301948771138011194) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345375905) (lf 7674737355146901635140) (lf 141302345375905) (lf 141302345375905)) (lf 141304224555201))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 1333096279248805896) (lf 109963242962996) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 11953868501719538221060) (lf 129751499767816) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 62129856929895)) (node (node (lf 1237139) (lf 3359103) (lf 1237139) (lf 1237139)) (node (lf 62125695688745) (lf 9371702679952213475356) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449731143) (lf 7231916388498450808846) (lf 7449731143) (lf 7449731143)) (lf 8121131093)) (node (node (lf 10805780617) (lf 1008913530995081268) (lf 10805780617) (lf 10805780617)) (node (lf 16711622809) (lf 8265006128515753967656) (lf 16711622809) (lf 16711622809)) (node (lf 15101255833) (lf 8707655924293503942688) (lf 15101255833) (lf 15101255833)) (lf 2089087)) (node (node (lf 88521357631641) (lf 125354526933016) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341807) (lf 9150666030031676768320) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681093) (lf 140750642741316) (lf 130307497681093) (lf 130307497681093)) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3539287) (lf 13355786375) (lf 13355786375)) (node (lf 7315267629) (lf 136352327729216) (lf 7315267629) (lf 7315267629)) (node (lf 127007083520135) (lf 81373255860236) (lf 127007083520135) (lf 127007083520135)) (lf 8855513644349823500462)) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607913) (lf 6862999529118679597084) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271052884099144) (lf 8707754993589701623822) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16443547829)) (node (node (lf 119859250970780) (lf 1144021520621748288) (lf 119859250970780) (lf 119859250970780)) (node (lf 33539064504365) (lf 9297969755648862617644) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867253227672) (lf 140748226822176) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023841345)) (node (node (lf 1335331) (lf 123155772080156) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751483038) (lf 9372081013107238862932) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130857387704486) (lf 130855843250256) (lf 130857387704486) (lf 130857387704486)) (lf 3227925))) (node (node (node (lf 756688309476966532) (lf 3178861) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218125) (lf 138552827412566) (lf 15906218125) (lf 15906218125)) (node (lf 114912455614601) (lf 7305757406889440149516) (lf 114912455614601) (lf 114912455614601)) (lf 13577380161132323012656)) (node (node (lf 5838725143) (lf 1080971123154092056) (lf 5838725143) (lf 5838725143)) (node (lf 16443154581) (lf 9371846795140289593372) (lf 16443154581) (lf 16443154581)) (node (lf 14430150867) (lf 7231916391796985692180) (lf 14430150867) (lf 14430150867)) (lf 8523833435)) (node (node (lf 12684861589) (lf 1144030866671910996) (lf 12684861589) (lf 12684861589)) (node (lf 95509714830349899919622172) (lf 9298167914032467279916) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510256157) (lf 129754184122416) (lf 6510256157) (lf 6510256157)) (lf 70926084087873)) (node (node (lf 15369314437) (lf 95668786282536) (lf 15369314437) (lf 15369314437)) (node (lf 106115691421857) (lf 7305541231908302716936) (lf 106115691421857) (lf 106115691421857)) (lf 16846282987) (lf 3195179))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 810742502202294404) (lf 117659019165736) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 106115557171377) (lf 6493893499862860808200) (lf 106115557171377) (lf 106115557171377)) (lf 68727060930605)) (node (node (lf 900812294652502148) (lf 3162479) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (node (lf 14027399305) (lf 107761535320076) (lf 14027399305) (lf 14027399305)) (lf 141303419363505)) (node (node (lf 10671546515) (lf 963877533110681628) (lf 10671546515) (lf 10671546515)) (node (lf 1396149973103722518) (lf 8412724189696705167388) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14698569875) (lf 7231970434992514236436) (lf 14698569875) (lf 14698569875)) (lf 16980598971)) (node (node (lf 103914386137229) (lf 1144031966183538774) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187741) (lf 9372062976718496792620) (lf 106115557187741) (lf 106115557187741)) (node (lf 1567320846489042972) (lf 7305793462074738245692) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 141304358969585))) (node (node (node (lf 873787397950718084) (lf 3309885) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419399) (lf 136350985551916) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 96766150443016) (lf 565315) (lf 565315)) (lf 139104127590605)) (node (node (lf 9961593105864873598982) (lf 3473785) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 855780697969049742) (lf 8855211858086892765208) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1053962173398220994) (lf 130851279847436) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1666398940121808978)) (node (node (lf 10268893333) (lf 963877534184423468) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 7084324435803647606824) (lf 8120639529) (lf 8120639529)) (node (lf 188022327394326) (lf 9445669795834234535956) (lf 188022327394326) (lf 188022327394326)) (lf 141304224768189)) (node (node (lf 35736342749209) (lf 1135039060579942512) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 9298113878533520130106) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772459235) (lf 114362363281476) (lf 15772459235) (lf 15772459235)) (lf 9482770506747171700928))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (node (lf 11879653513) (lf 105565599039546) (lf 11879653513) (lf 11879653513)) (node (lf 8412670172896167502018) (lf 140746616209416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 110621361578709332567834702)) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446953) (lf 8486276978811053899804) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448463) (lf 8781442890692871716878) (lf 14027448463) (lf 14027448463)) (lf 7852564565)) (node (node (lf 12550660253) (lf 1144021519816441908) (lf 12550660253) (lf 12550660253)) (node (lf 1414197357364871227) (lf 9298113868637915480104) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16711950549) (lf 107762877497376) (lf 16711950549) (lf 16711950549)) (lf 141304358887615)) (node (node (lf 123708011454623) (lf 139648178307096) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 9372081002112122585152) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 1622086) (lf 15906676933) (lf 15906676933)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 59927477755949) (lf 136352864600136) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466154191170060422) (lf 6936696424625011425292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 70926084202605)) (node (node (lf 117108525670533) (lf 16644595832) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564880040) (lf 9150422815860589019164) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 132506252353741) (lf 129751902421006) (lf 132506252353741) (lf 132506252353741)) (lf 1693423836756607032)) (node (node (lf 2214830101) (lf 1035937878545055816) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860061) (lf 8265006130714777223212) (lf 68723570860061) (lf 68723570860061)) (node (lf 745555) (lf 7305793455477668479024) (lf 745555) (lf 745555)) (lf 70927023743041)) (node (node (lf 11611218083) (lf 138548935098396) (lf 11611218083) (lf 11611218083)) (node (lf 70922862567457) (lf 9372063005305799114848) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449976939) (lf 130857722298476) (lf 7449976939) (lf 7449976939)) (lf 3490073)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 1026919682631024772) (lf 131952670539816) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 141300197728433) (lf 6493920521460625080328) (lf 141300197728433) (lf 141300197728433)) (lf 13429788193594314407980)) (node (node (lf 147337511141389) (lf 3441009) (lf 147337511141389) (lf 147337511141389)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (node (lf 876635) (lf 108861046964236) (lf 876635) (lf 876635)) (lf 132507057660081)) (node (node (lf 14429642887) (lf 954870333990141982) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 9371954881531346681884) (lf 1564839) (lf 1564839)) (node (lf 7852433477) (lf 107762072190996) (lf 7852433477) (lf 7852433477)) (lf 16846250171)) (node (node (lf 1288063580436160534) (lf 1117015865977405536) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 103916399599773) (lf 8855446057362144362542) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838161) (lf 8781541995173441486908) (lf 8657838161) (lf 8657838161)) (lf 141304358904001))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 109962840309806) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 107761266884616) (lf 1614019) (lf 1614019)) (lf 9298240007368016167116)) (node (node (lf 113261375774854) (lf 3219847) (lf 113261375774854) (lf 113261375774854)) (node (lf 8781505959783715618958) (lf 6420223628153316507676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480325) (lf 6936642382528994508814) (lf 15906480325) (lf 15906480325)) (lf 2056419)) (node (node (lf 88520954912905) (lf 1008913530592428078) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 8855211866882985787432) (lf 12416622745) (lf 12416622745)) (node (lf 118211594469526) (lf 140747421515796) (lf 118211594469526) (lf 118211594469526)) (lf 141304224653501)) (node (node (lf 53328528777241) (lf 1144052856904466556) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298010295745849426076) (lf 9372080998813587701818) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 9445669822222513602628) (lf 1876069) (lf 1876069)) (lf 9482761497348356702400))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (node (lf 3959808045) (lf 131953878499386) (lf 3959808045) (lf 3959808045)) (node (lf 8412670172895966150788) (lf 78074720927756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192090799)) (node (node (lf 83418980732527781374738436) (lf 13087637548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 9371720694350722990108) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071971074416623758) (lf 103363622961166) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16712114405)) (node (node (lf 14698373277) (lf 900827140743299136) (lf 14698373277) (lf 14698373277)) (node (lf 16845889723) (lf 9298275998224501112872) (lf 16845889723) (lf 16845889723)) (node (lf 16711852185) (lf 108862389141536) (lf 16711852185) (lf 16711852185)) (lf 140754603163838)) (node (node (lf 123708011454617) (lf 95667980976156) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 9298185950421209350228) (lf 17114341567) (lf 17114341567)) (node (lf 1612349146651181094) (lf 129755660517446) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3162383))) (node (node (node (lf 9740205143286557491204) (lf 3424613) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879686285) (lf 126458065109076) (lf 11879686285) (lf 11879686285)) (node (lf 40136939708425) (lf 8781370831999322030092) (lf 40136939708425) (lf 40136939708425)) (lf 70926084202545)) (node (node (lf 7822230220957885309074) (lf 878296495538143256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1387172460931514421) (lf 8855301932278463594524) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1080978823360118984) (lf 140747018862606) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16712114361)) (node (node (lf 1946329101) (lf 1144024269602144328) (lf 1946329101) (lf 1946329101)) (node (lf 35738221912093) (lf 9371810775139363586092) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510305365) (lf 8707746005082144538672) (lf 6510305365) (lf 6510305365)) (lf 70926889590849)) (node (node (lf 15369347235) (lf 109961766567966) (lf 15369347235) (lf 15369347235)) (node (lf 96716463925156082222497824) (lf 9298276032309361573990) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8255299691) (lf 140753327095916) (lf 8255299691) (lf 8255299691)) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 95669054717996) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 81372987424776) (lf 141300197695649) (lf 141300197695649)) (lf 139104127639781)) (node (node (lf 112160656171140) (lf 3424627) (lf 112160656171140) (lf 112160656171140)) (node (lf 61027123585039) (lf 138554572243056) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794253) (lf 114358605185036) (lf 1794253) (lf 1794253)) (lf 1153054011731607728)) (node (node (lf 18143619768329) (lf 1144021518340046878) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362543157) (lf 9298194926834138529820) (lf 4362543157) (lf 4362543157)) (node (lf 117112149942421) (lf 108861583835156) (lf 117112149942421) (lf 117112149942421)) (lf 68727732019261)) (node (node (lf 88521357582479) (lf 1080989267981631588) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 9297996781644673400884) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821457) (lf 129754989428796) (lf 17248821457) (lf 17248821457)) (lf 141304224751809))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 1333096279248805926) (lf 131953073193006) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1613893) (lf 108860778528776) (lf 1613893) (lf 1613893)) (lf 9298226494919463764140)) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 8486258964412544385052) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 8707529813608332689422) (lf 5436465223) (lf 5436465223)) (lf 2007157)) (node (node (lf 10268876937) (lf 1144021519413788718) (lf 10268876937) (lf 10268876937)) (node (lf 16711688377) (lf 9297942731852075089960) (lf 16711688377) (lf 16711688377)) (node (lf 14430150809) (lf 9445795896623801139220) (lf 14430150809) (lf 14430150809)) (lf 1153060609606910140)) (node (node (lf 10625756950164884652056) (lf 98966247473176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592303) (lf 9298167925027583557696) (lf 4362592303) (lf 4362592303)) (node (lf 1603340847750594628) (lf 140750642741316) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 7231790286609372577804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773452463)) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 8855220867485170778140) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 8781532962685419290638) (lf 62128917192777) (lf 62128917192777)) (lf 16980549845)) (node (node (lf 14698373267) (lf 1080971125838446656) (lf 14698373267) (lf 14698373267)) (node (lf 35738222026797) (lf 9297942734051098345516) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711753881) (lf 1310752) (lf 16711753881) (lf 16711753881)) (lf 70927023841401)) (node (node (lf 1008911880453079196) (lf 109961632350236) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819226783) (lf 9372026969911710318676) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526567) (lf 129756331606096) (lf 131407143526567) (lf 131407143526567)) (lf 3293455))) (node (node (node (lf 92919001325703) (lf 3408231) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304007577741) (lf 123159664394326) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 96766418878476) (lf 13490512069) (lf 13490512069)) (lf 62129722499121)) (node (node (lf 1237015) (lf 954870333587488792) (lf 1237015) (lf 1237015)) (node (lf 12416622741) (lf 8855337961075482624028) (lf 12416622741) (lf 12416622741)) (node (lf 5839167571) (lf 87970862596116) (lf 5839167571) (lf 5839167571)) (lf 8523849851)) (node (node (lf 10805813389) (lf 1035944475614822484) (lf 10805813389) (lf 10805813389)) (node (lf 68723570810925) (lf 9150539918246993887276) (lf 68723570810925) (lf 68723570810925)) (node (lf 6107602973) (lf 114361021104176) (lf 6107602973) (lf 6107602973)) (lf 70926621089889)) (node (node (lf 15369347241) (lf 131951999451166) (lf 15369347241) (lf 15369347241)) (node (lf 96718788228421268019740704) (lf 9372081032898448162936) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15906726115) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 11342766215) (lf 109962706092076) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545760) (lf 87970057289736) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507057823917)) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 139654889193596) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925327) (lf 129751768203276) (lf 1925327) (lf 1925327)) (lf 958547)) (node (node (lf 10330428896601853558792) (lf 1080971124227833896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 9298275991627431346204) (lf 4362543145) (lf 4362543145)) (node (lf 134704470204565) (lf 114359142055956) (lf 134704470204565) (lf 134704470204565)) (lf 8389566573)) (node (node (lf 855771900802154638) (lf 1080990367493259366) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103915996946589) (lf 9298023806540972556346) (lf 103915996946589) (lf 103915996946589)) (node (lf 140752589553824) (lf 108864805060676) (lf 140752589553824) (lf 140752589553824)) (lf 141303956250849))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 11879653543) (lf 123157382692916) (lf 11879653543) (lf 11879653543)) (node (lf 11953940559313576148996) (lf 130851011411976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 69826572574823)) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 6420241642551826022428) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302181903) (lf 7305703364793423233038) (lf 5302181903) (lf 5302181903)) (lf 8121131061)) (node (node (lf 12416458905) (lf 1026927929504596020) (lf 12416458905) (lf 12416458905)) (node (lf 9150449853405299277976) (lf 9150449844055423057960) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711868617) (lf 103364830920736) (lf 16711868617) (lf 16711868617)) (lf 14093889002893577404478)) (node (node (lf 106113677910173) (lf 126454038577176) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341791) (lf 9298239982621621616704) (lf 4228341791) (lf 4228341791)) (node (lf 15906676963) (lf 8781713136357328388164) (lf 15906676963) (lf 15906676963)) (lf 3227913))) (node (node (node (lf 10134610055) (lf 3195229) (lf 10134610055) (lf 10134610055)) (node (lf 4094009357) (lf 138551351017536) (lf 4094009357) (lf 4094009357)) (node (lf 127008023044231) (lf 8707529812508821061644) (lf 127008023044231) (lf 127008023044231)) (lf 9372026984762365821102)) (node (node (lf 99516339658901) (lf 15033983072) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446912544936) (lf 7084360458003596869660) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513271053890756686) (lf 114358739402766) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443416757)) (node (node (lf 119859250954386) (lf 954873085252239432) (lf 119859250954386) (lf 119859250954386)) (node (lf 33539064504349) (lf 7084387488397454164012) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117010369560772760) (lf 129753110380576) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023808625)) (node (node (lf 319523) (lf 125354795368476) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 9298185957018279116896) (lf 1581121) (lf 1581121)) (node (lf 127008761233574) (lf 140751448047696) (lf 127008761233574) (lf 127008761233574)) (lf 3277077))) (node (node (node (lf 900803497552822404) (lf 3195245) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884109) (lf 125359358771296) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490512009) (lf 103363488743436) (lf 13490512009) (lf 13490512009)) (lf 141303419363565)) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675520925844) (lf 8265096193911231774748) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14698586323) (lf 7305703368091958116372) (lf 14698586323) (lf 14698586323)) (lf 8523833403)) (node (node (lf 12684861581) (lf 1008923977362178134) (lf 12684861581) (lf 12684861581)) (node (lf 95509714816837451367415836) (lf 9371954890327439704108) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8389402653) (lf 130853695766576) (lf 8389402653) (lf 8389402653)) (lf 141304359002361)) (node (node (lf 12148121733) (lf 102265856147496) (lf 12148121733) (lf 12148121733)) (node (lf 141300197744829) (lf 76974940848136) (lf 141300197744829) (lf 141300197744829)) (lf 1941613) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (node (lf 1026919682631073954) (lf 123156577386536) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 106115557171361) (lf 7231763262812585050120) (lf 106115557171361) (lf 106115557171361)) (lf 68726792429613)) (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 139653010145376) (lf 26941189316623) (lf 26941189316623)) (node (lf 936859236700815496) (lf 8707745985290935238668) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507191877809)) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 8855446047466539712540) (lf 1564857) (lf 1564857)) (node (lf 8043744303020015894674) (lf 103364025614356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816747)) (node (node (lf 846764701413179532) (lf 1026943873429831776) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139101174472891) (lf 9372080991117006307372) (lf 139101174472891) (lf 139101174472891)) (node (lf 1567320846086340636) (lf 107764756545596) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 141304358969569))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 138550008840236) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 8707655911099364409352) (lf 581699) (lf 581699)) (lf 139104127590573)) (node (node (lf 96217938911367) (lf 3506553) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176731410598) (lf 8264952076524132401176) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432133) (lf 140746884644876) (lf 14027432133) (lf 14027432133)) (lf 2056437)) (node (node (lf 88520954929289) (lf 878300895061114926) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 7379472340983537303592) (lf 8120639513) (lf 8120639513)) (node (lf 14430134471) (lf 1212436) (lf 14430134471) (lf 14430134471)) (lf 139105067180221)) (node (node (lf 53328528793625) (lf 1144046259834699888) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 9298194943326812946490) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772475619) (lf 114362363281476) (lf 15772475619) (lf 15772475619)) (lf 9482770506747171569856))) (node (node (node (lf 1613957) (lf 3178833) (lf 1613957) (lf 1613957)) (node (lf 12416524425) (lf 109963645616186) (lf 12416524425) (lf 12416524425)) (node (lf 7822338331541218279556) (lf 5903597691702104670220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 110620845065368920025317422)) (node (node (lf 46732801155093) (lf 13087506460) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126824) (lf 8855211860285916020764) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16040714439) (lf 7231970431693979353102) (lf 16040714439) (lf 16040714439)) (lf 7852564533)) (node (node (lf 14698143901) (lf 900827140340645946) (lf 14698143901) (lf 14698143901)) (node (lf 12819341499) (lf 9371900844932887904296) (lf 12819341499) (lf 12819341499)) (node (lf 15101239449) (lf 8707745996286051516448) (lf 15101239449) (lf 15101239449)) (lf 140204578824383)) (node (node (lf 106113677893785) (lf 86871887822876) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575611) (lf 9298276015816687157320) (lf 12953575611) (lf 12953575611)) (node (lf 16443547845) (lf 129755660517446) (lf 16443547845) (lf 16443547845)) (lf 3260685))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 138551887888456) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466157489704943750) (lf 7231844329804901122060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856946257)) (node (node (lf 117110136348821) (lf 16913031292) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564863656) (lf 9297996768450533867548) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132506252353737) (lf 130851414065166) (lf 132506252353737) (lf 132506252353737)) (lf 206716307144760)) (node (node (lf 33537319477261) (lf 1080973874818842696) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977645) (lf 8855301941074556616748) (lf 35738221977645) (lf 35738221977645)) (node (lf 1007707) (lf 7674728336952530599984) (lf 1007707) (lf 1007707)) (lf 70927023611969)) (node (node (lf 12148088995) (lf 139648446742556) (lf 12148088995) (lf 12148088995)) (node (lf 35737953509409) (lf 9372081019704308629600) (lf 35737953509409) (lf 35737953509409)) (node (lf 8255283307) (lf 140753327095916) (lf 8255283307) (lf 8255283307)) (lf 3522841)))) (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (node (lf 1026919682631073924) (lf 136350717116456) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 141300197728417) (lf 7231790284410349322248) (lf 141300197728417) (lf 141300197728417)) (lf 13429788191944845590572)) (node (node (lf 1206988891270258692) (lf 3457393) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4228243471) (lf 136354877866086) (lf 4228243471) (lf 4228243471)) (node (lf 1486246157188972610) (lf 8707754992490189996044) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 141303419117745)) (node (node (lf 7895918115861830975622) (lf 1008913529518686238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 8855464061865049227292) (lf 1564823) (lf 1564823)) (node (lf 5704818709) (lf 107762072190996) (lf 5704818709) (lf 5704818709)) (lf 9372081034554964132026)) (node (node (lf 10805829783) (lf 1135030264486920288) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021037) (lf 9298276001523035996206) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 114361826410556) (lf 6510223393) (lf 6510223393)) (lf 141304358772929))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 116559910174766) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 107761266884616) (lf 1630403) (lf 1630403)) (lf 9298240007368016167084)) (node (node (lf 113261375897743) (lf 3375485) (lf 113261375897743) (lf 113261375897743)) (node (lf 1071961176664227982) (lf 7084306414808068325404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758931085) (lf 7231790287708884205582) (lf 13758931085) (lf 13758931085)) (lf 2056403)) (node (node (lf 101715631349909) (lf 1026927929101942830) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 7822203205952626606120) (lf 16711622837) (lf 16711622837)) (node (lf 15101255893) (lf 129752305074196) (lf 15101255893) (lf 15101255893)) (lf 139104664527037)) (node (node (lf 53330676293661) (lf 85772107743256) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 9298059838636526469184) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520133) (lf 1605700) (lf 59930162520133) (lf 59930162520133)) (lf 3252619))) (node (node (node (lf 1543626759) (lf 3342673) (lf 1543626759) (lf 1543626759)) (node (lf 1342130966160048162) (lf 136351925076026) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1630279) (lf 5903624713299868942348) (lf 1630279) (lf 1630279)) (lf 140203907735783)) (node (node (lf 83418980840616371454885892) (lf 13087653934) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030849709) (lf 7084333436405832597532) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 107761669537806) (lf 1712209) (lf 1712209)) (lf 16712114389)) (node (node (lf 12550660243) (lf 954870336271843392) (lf 12550660243) (lf 12550660243)) (node (lf 137451705696443) (lf 9372080988917983051816) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711950537) (lf 114359947362336) (lf 16711950537) (lf 16711950537)) (lf 140754603065534)) (node (node (lf 864779649745649816) (lf 98966515908636) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819325103) (lf 9150621005030519259220) (lf 12819325103) (lf 12819325103)) (node (lf 1612345298024710182) (lf 130855172161606) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3211535))) (node (node (node (lf 9740205152082650513412) (lf 3457381) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906250925) (lf 131955623329876) (lf 15906250925) (lf 15906250925)) (node (lf 44535120453641) (lf 9445453618654073847820) (lf 44535120453641) (lf 44535120453641)) (lf 62129856716849)) (node (node (lf 7822230218758660702340) (lf 878297595049787416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716799950966136852) (lf 9150449837458353291292) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1080987069898670284) (lf 6493974571253223391252) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17249018041)) (node (node (lf 4093878293) (lf 963886881576763476) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311917) (lf 8855337969871575646252) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389402715) (lf 8781532981377116962864) (lf 8389402715) (lf 8389402715)) (lf 70926889525345)) (node (node (lf 15369412771) (lf 123155906297886) (lf 15369412771) (lf 15369412771)) (node (lf 96718788228421268288241712) (lf 9298276037806919712880) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 909419) (lf 140753461313646) (lf 909419) (lf 909419)) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 98967589650476) (lf 6912598055) (lf 6912598055)) (node (lf 141300197630113) (lf 8707529810309797806088) (lf 141300197630113) (lf 141300197630113)) (lf 130307900350637)) (node (node (lf 112161729912964) (lf 3473779) (lf 112161729912964) (lf 112161729912964)) (node (lf 97318524477583) (lf 139654083887216) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925325) (lf 8707800028486463782924) (lf 1925325) (lf 1925325)) (lf 1153054011597390000)) (node (node (lf 18143619751945) (lf 900827139132686376) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639465) (lf 9150666010240467468316) (lf 3825639465) (lf 3825639465)) (node (lf 16443416773) (lf 108861583835156) (lf 16443416773) (lf 16443416773)) (lf 8658067565)) (node (node (lf 105014166282383) (lf 1117018065000661092) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557073053) (lf 8855301945472603127860) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101206689) (lf 130854501072956) (lf 15101206689) (lf 15101206689)) (lf 141304224686305))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 1333096278779019272) (lf 102266661453876) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 55531042054213) (lf 114358336749576) (lf 55531042054213) (lf 55531042054213)) (lf 9298240007367613317292)) (node (node (lf 1220755) (lf 3473789) (lf 1220755) (lf 1220755)) (node (lf 62125695688749) (lf 8855193845887406506012) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449747535) (lf 87970459942926) (lf 7449747535) (lf 7449747535)) (lf 8389599349)) (node (node (lf 12416393365) (lf 900827139937992756) (lf 12416393365) (lf 12416393365)) (node (lf 12416524441) (lf 7822257249148155150376) (lf 12416524441) (lf 12416524441)) (node (lf 15101255881) (lf 7674638256163890004000) (lf 15101255881) (lf 15101255881)) (lf 1139548161054703804)) (node (node (lf 10625756967207516225564) (lf 105563317338136) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 9371954901322555981888) (lf 4362592287) (lf 4362592287)) (node (lf 1603345245797105732) (lf 129755526299716) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 3473751) (lf 10134560903) (lf 10134560903)) (node (lf 4094042157) (lf 125357211287616) (lf 4094042157) (lf 4094042157)) (node (lf 113812943986823) (lf 7674512144379207122956) (lf 113812943986823) (lf 113812943986823)) (lf 9372026984762366017742)) (node (node (lf 99516339626131) (lf 13423370312) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 9150368772665060474908) (lf 106114751766697) (lf 106114751766697)) (node (lf 12396716473473078771784) (lf 108861181181966) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980549813)) (node (node (lf 102265185861778) (lf 1116999922857476160) (lf 102265185861778) (lf 102265185861778)) (node (lf 35738222026781) (lf 6862999537914772619308) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117015867253227720) (lf 129753110380576) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023841393)) (node (node (lf 1008911880453079192) (lf 116558702215196) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325167) (lf 9298276022413756923988) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 130855843250256) (lf 131407143297191) (lf 131407143297191)) (lf 3326223))) (node (node (node (lf 110512261111941) (lf 3424615) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992653) (lf 131955757547606) (lf 12684992653) (lf 12684992653)) (node (lf 110514274869385) (lf 96766418878476) (lf 110514274869385) (lf 110514274869385)) (lf 70926083956785)) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 12685058197) (lf 9150485866255372320796) (lf 12685058197) (lf 12685058197)) (node (lf 6107603027) (lf 87970862596116) (lf 6107603027) (lf 6107603027)) (lf 8389615707)) (node (node (lf 12684894365) (lf 1080980471888609364) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810909) (lf 9371900847131911159852) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389353501) (lf 114361021104176) (lf 8389353501) (lf 8389353501)) (lf 70926621089857)) (node (node (lf 12148088965) (lf 138549069316126) (lf 12148088965) (lf 12148088965)) (node (lf 96718788228420168508112928) (lf 5460866824533992112136) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 16846266603) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 116559775957036) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 87970057289736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139104396091597)) (node (node (lf 1215997190170861574) (lf 3408249) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403519221903) (lf 6198808653873847435288) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794243) (lf 130851279847436) (lf 1794243) (lf 1794243)) (lf 1007715)) (node (node (lf 10330428900450345598984) (lf 1135014319756378152) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543129) (lf 9372062967922403770396) (lf 4362543129) (lf 4362543129)) (node (lf 1098995421161226388) (lf 114359142055956) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389500989)) (node (node (lf 1318945) (lf 1135033563021803622) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 9298059835337991585850) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 108864805060676) (lf 6913040483) (lf 6913040483)) (lf 141303956250817))) (node (node (node (lf 1155205) (lf 3211591) (lf 1155205) (lf 1155205)) (node (lf 11342766217) (lf 131953475846196) (lf 11342766217) (lf 11342766217)) (node (lf 11953940565910645915652) (lf 140746616209416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129856897071)) (node (node (lf 1728659) (lf 3408255) (lf 1728659) (lf 1728659)) (node (lf 35737416605737) (lf 6641602571436743295004) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731087) (lf 96766553096206) (lf 7449731087) (lf 7449731087)) (lf 8389566565)) (node (node (lf 12416393353) (lf 1080971125033140276) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 9371810772940340330536) (lf 1531963) (lf 1531963)) (node (lf 14430052505) (lf 103364830920736) (lf 14430052505) (lf 14430052505)) (lf 1720445434923532350)) (node (node (lf 123705863954589) (lf 131951596797976) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341883) (lf 9372026958916594040896) (lf 8523341883) (lf 8523341883)) (node (lf 15369789637) (lf 114362497499206) (lf 15369789637) (lf 15369789637)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 7315365933) (lf 139650862661696) (lf 7315365933) (lf 7315365933)) (node (lf 8486466157489772093634) (lf 8781316788803793485836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9372026984762097385646)) (node (node (lf 117108525703317) (lf 15302418532) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320616) (lf 7084387479601361141788) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513271053890756680) (lf 8707800029585975410702) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 9298276040562678857908)) (node (node (lf 119859250970770) (lf 963880284506996808) (lf 119859250970770) (lf 119859250970770)) (node (lf 68723570860085) (lf 7822257251347178405932) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867253129368) (lf 130852622024736) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023808609)) (node (node (lf 811043) (lf 126454307012636) (lf 811043) (lf 811043)) (node (lf 35738356162593) (lf 9150666047623862812768) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857387475110) (lf 1933420) (lf 130857387475110) (lf 130857387475110)) (lf 3326229))) (node (node (node (lf 900812293645844612) (lf 3244397) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877965025420) (lf 126458870415456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399365) (lf 8781496932788888633356) (lf 14027399365) (lf 14027399365)) (lf 132507192107217)) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 516153) (lf 8412670146501176623132) (lf 516153) (lf 516153)) (node (lf 14295916691) (lf 96766955749396) (lf 14295916691) (lf 14295916691)) (lf 17114833147)) (node (node (lf 88521223348365) (lf 1026938375871692886) (lf 88521223348365) (lf 88521223348365)) (node (lf 95509714830349899516968988) (lf 9150666019036560490540) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8389304349) (lf 129754184122416) (lf 8389304349) (lf 8389304349)) (lf 141304359002353)) (node (node (lf 15369412781) (lf 105564391079976) (lf 15369412781) (lf 15369412781)) (node (lf 106115691323553) (lf 76974940848136) (lf 106115691323553) (lf 106115691323553)) (lf 62129722712165) (lf 3309867))))) (node (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 1026915284316078212) (lf 125355600674856) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 141300197728441) (lf 78074452492296) (lf 141300197728441) (lf 141300197728441)) (lf 13429788193594314408036)) (node (node (lf 147336437276676) (lf 3285391) (lf 147336437276676) (lf 147336437276676)) (node (lf 61026184060943) (lf 136354743648356) (lf 61026184060943) (lf 61026184060943)) (node (lf 745551) (lf 8781532961585907662860) (lf 745551) (lf 745551)) (lf 141303419347153)) (node (node (lf 10671546503) (lf 1116999920441557020) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 9150593952646429409308) (lf 1515687) (lf 1515687)) (node (lf 1744981) (lf 8707709960891962720276) (lf 1744981) (lf 1744981)) (lf 17114816731)) (node (node (lf 1302559) (lf 1035951072684589152) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 9297996778346138517550) (lf 103916399665325) (lf 103916399665325)) (node (lf 1567320846488993820) (lf 9445615774628938547260) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 141304358969537))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 139649520484396) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 103363220307976) (lf 680003) (lf 680003)) (lf 130307497500845)) (node (node (lf 95668115988614) (lf 3539321) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071953480082833550) (lf 9150593950447406153752) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906513101) (lf 9445795892225754628108) (lf 15906513101) (lf 15906513101)) (lf 2007267)) (node (node (lf 10805780631) (lf 900827139535339566) (lf 10805780631) (lf 10805780631)) (node (lf 12953526453) (lf 7822194198753371848744) (lf 12953526453) (lf 12953526453)) (node (lf 14430036119) (lf 129752305074196) (lf 14430036119) (lf 14430036119)) (lf 141304224719085)) (node (node (lf 53330676293663) (lf 1135043458626453624) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 9298239979323086733370) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 8707800059272789360708) (lf 15504007331) (lf 15504007331)) (lf 9482770506746634698944))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 101716705222793) (lf 123157785346106) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412634141899923931268) (lf 6936615359831718608908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 110621361578709332567638062)) (node (node (lf 46732801187861) (lf 13087522846) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678124) (lf 9150359765465805717532) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 13893165199) (lf 7305757407988951777294) (lf 13893165199) (lf 13893165199)) (lf 7852433461)) (node (node (lf 12550643859) (lf 1080971125435793466) (lf 12550643859) (lf 12550643859)) (node (lf 138001528627387) (lf 8855446054063609479208) (lf 138001528627387) (lf 138001528627387)) (node (lf 16711852233) (lf 9445615759235775758368) (lf 16711852233) (lf 16711852233)) (lf 140754603163886)) (node (node (lf 123705863938201) (lf 92369446043676) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575599) (lf 8412724220483030745172) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260036) (lf 130855172161606) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723149) (lf 139651399532616) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 87970325725196) (lf 1646665) (lf 1646665)) (lf 62129856946225)) (node (node (lf 6641530511650192507012) (lf 17047249022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 9371783744745506291740) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 129751902421006) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 206716776947768)) (node (node (lf 2214830093) (lf 1117002671837872200) (lf 2214830093) (lf 2214830093)) (node (lf 35738221977629) (lf 9150449846254446313516) (lf 35738221977629) (lf 35738221977629)) (node (lf 1794259) (lf 107763951239216) (lf 1794259) (lf 1794259)) (lf 70926889590897)) (node (node (lf 15369314467) (lf 92369580261406) (lf 15369314467) (lf 15369314467)) (node (lf 70922862534705) (lf 9298276031209849946212) (lf 70922862534705) (lf 70922862534705)) (node (lf 893035) (lf 140753461313646) (lf 893035) (lf 893035)) (lf 3408159)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 138549740404776) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 7305577260705321746440) (lf 106115288670369) (lf 106115288670369)) (lf 13429788193594314358828)) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468943) (lf 138553901154406) (lf 7449468943) (lf 7449468943)) (node (lf 1695949) (lf 9445624755439914237964) (lf 1695949) (lf 1695949)) (lf 1153054011731837104)) (node (node (lf 1253401) (lf 1026927928028200990) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 9298185919634883772444) (lf 1368215) (lf 1368215)) (node (lf 14295916741) (lf 8707745989688981749780) (lf 14295916741) (lf 14295916741)) (lf 2072701)) (node (node (lf 10805829775) (lf 1144037463741677664) (lf 10805829775) (lf 10805829775)) (node (lf 106115557138605) (lf 9372080992216517935150) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838113) (lf 1540156) (lf 8657838113) (lf 8657838113)) (lf 141304224751857))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 123156980039726) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728707) (lf 8707745983091911983112) (lf 1728707) (lf 1728707)) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 3391869) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1450033) (lf 7379454319987958022172) (lf 1450033) (lf 1450033)) (node (lf 15906480269) (lf 81373390077966) (lf 15906480269) (lf 15906480269)) (lf 1859795)) (node (node (lf 10805780629) (lf 1035935128356700206) (lf 10805780629) (lf 10805780629)) (node (lf 12953526441) (lf 8264925063722461151272) (lf 12953526441) (lf 12953526441)) (node (lf 14430150857) (lf 130851816718356) (lf 14430150857) (lf 14430150857)) (lf 1153060609606975724)) (node (node (lf 53330676293657) (lf 92369177608216) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 8855446067257749012544) (lf 1564735) (lf 1564735)) (node (lf 64328745918533) (lf 129755526299716) (lf 64328745918533) (lf 64328745918533)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966965370924) (lf 138550948364346) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 56630687899719) (lf 6493920523659648335884) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058031)) (node (node (lf 83418980840616371656237060) (lf 13087703092) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783081) (lf 7379481341585722294300) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750412361) (lf 107761669537806) (lf 53331750412361) (lf 53331750412361)) (lf 16712114357)) (node (node (lf 14698143891) (lf 1008913531800387648) (lf 14698143891) (lf 14698143891)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 15101141145) (lf 114359947362336) (lf 15101141145) (lf 15101141145)) (lf 140204511707326)) (node (node (lf 1008894837821505688) (lf 102265050841116) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325087) (lf 9150666041026793046100) (lf 12819325087) (lf 12819325087)) (node (lf 1612349146650951718) (lf 140750776959046) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3244303))) (node (node (node (lf 9740205152083657170950) (lf 3539301) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915728511117) (lf 138552693194836) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 7231916387398939181068) (lf 44535120437257) (lf 44535120437257)) (lf 70926084186193)) (node (node (lf 7822230220957683957892) (lf 878300893584719896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387172460663054356) (lf 9298023790048298139676) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1080987069898670280) (lf 6936696429023057936404) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 140754200461496)) (node (node (lf 4093878285) (lf 1008922877850550356) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311901) (lf 9150485875051465343020) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510305309) (lf 108863462883376) (lf 6510305309) (lf 6510305309)) (lf 70926889525313)) (node (node (lf 12148121769) (lf 125354929586206) (lf 12148121769) (lf 12148121769)) (node (lf 96718788228421268288241696) (lf 9372063014101892137072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1007723) (lf 3326241)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 102266124582956) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 9445399573259522048008) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 139104396091621)) (node (node (lf 112161730035853) (lf 3539315) (lf 112161730035853) (lf 112161730035853)) (node (lf 131403519221927) (lf 138555109113976) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695939) (lf 9445669791436188024844) (lf 1695939) (lf 1695939)) (lf 1007733)) (node (node (lf 31338296188937) (lf 954870334661230632) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639449) (lf 9298239962830412316700) (lf 3825639449) (lf 3825639449)) (node (lf 14295802005) (lf 8707754996888236507156) (lf 14295802005) (lf 14295802005)) (lf 70926889492541)) (node (node (lf 10671546511) (lf 1135032463510175844) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472877) (lf 9298023803242437673012) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821409) (lf 140750105870396) (lf 17248821409) (lf 17248821409)) (lf 141304224686273))) (node (node (node (lf 1122437) (lf 3293509) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145800) (lf 105565196386356) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953940565910847266882) (lf 1114120) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1957999)) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 9297915703657241051164) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465167) (lf 87970459942926) (lf 5436465167) (lf 5436465167)) (lf 8121131109)) (node (node (lf 101715631349897) (lf 954870335466537012) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 9297996775047603634216) (lf 16711622825) (lf 16711622825)) (node (lf 16711950551) (lf 96767761055776) (lf 16711950551) (lf 16711950551)) (lf 1153060609204256956)) (node (node (lf 10625756967207516209176) (lf 109961363914776) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523358271) (lf 9298185939426093072448) (lf 8523358271) (lf 8523358271)) (node (lf 1603345246266892356) (lf 130855037943876) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 3288702989) (lf 131954281152576) (lf 3288702989) (lf 3288702989)) (node (lf 127008023060679) (lf 81373255860236) (lf 127008023060679) (lf 127008023060679)) (lf 9372026984762366017710)) (node (node (lf 117108525670547) (lf 14228676692) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 9297942725255005323292) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513262256791076936) (lf 108861181181966) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16443547861)) (node (node (lf 119857371906194) (lf 1135014321366990912) (lf 119857371906194) (lf 119857371906194)) (node (lf 68723839311931) (lf 7084360466799689891884) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008923978503880856) (lf 130852622024736) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023841377)) (node (node (lf 1008911880453062808) (lf 117658213859356) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325151) (lf 9372062998708729348180) (lf 17114325151) (lf 17114325151)) (node (lf 130857387704518) (lf 129756331606096) (lf 130857387704518) (lf 130857387704518)) (lf 3195157))) (node (node (node (lf 110512261243017) (lf 3457383) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 136353804124246) (lf 15906349229) (lf 15906349229)) (node (lf 14027399367) (lf 7231970430594467725324) (lf 14027399367) (lf 14027399367)) (lf 13577380161132323242032)) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 16443220149) (lf 9298059818845317169180) (lf 16443220149) (lf 16443220149)) (node (lf 6107619411) (lf 8707583860102396117012) (lf 6107619411) (lf 6107619411)) (lf 8389615675)) (node (node (lf 10537312397) (lf 1135023667417153620) (lf 10537312397) (lf 10537312397)) (node (lf 68723570745373) (lf 9150593961442522431532) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389402709) (lf 1441840) (lf 8389402709) (lf 8389402709)) (lf 70926620958785)) (node (node (lf 15369412777) (lf 94569274638376) (lf 15369412777) (lf 15369412777)) (node (lf 106115691421873) (lf 5903588682303826657288) (lf 106115691421873) (lf 106115691421873)) (lf 16040943843) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 123156845821996) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 7231916385199915925512) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104396091565)) (node (node (lf 1216014782356905990) (lf 3424633) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403384938639) (lf 6346436649659320827928) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 140746884644876) (lf 1925315) (lf 1925315)) (lf 1007699)) (node (node (lf 88520954929301) (lf 1144021519011135528) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 9372080982320913285148) (lf 8120705081) (lf 8120705081)) (node (lf 188022327492630) (lf 8707800032884510294036) (lf 188022327492630) (lf 188022327492630)) (lf 114852675792889672658419772)) (node (node (lf 18144022470681) (lf 1144040762276560998) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971869) (lf 8855392020763685584954) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181475939) (lf 8781541999571487998020) (lf 7181475939) (lf 7181475939)) (lf 141303419248833))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 138550545711156) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377215173) (lf 129751499767816) (lf 125908377215173) (lf 125908377215173)) (lf 69826572574767)) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 6862963500321660567580) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448519) (lf 96766553096206) (lf 14027448519) (lf 14027448519)) (lf 8389566549)) (node (node (lf 6789122479188201341064) (lf 1116999922052169780) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228358203) (lf 8486457129393218813992) (lf 4228358203) (lf 4228358203)) (node (lf 16711868569) (lf 7674728328156437577760) (lf 16711868569) (lf 16711868569)) (lf 1720445434923434046)) (node (node (lf 106113677910169) (lf 136349643374616) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243487) (lf 9298276011418640646208) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079493) (lf 114362497499206) (lf 134706081079493) (lf 134706081079493)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3293533) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 126457259802696) (lf 7315234829) (lf 7315234829)) (node (lf 7896134315035445444742) (lf 9445399575458545303564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9372022478413690945710)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080961229026328744) (lf 7822257242551085383708) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709085556937) (lf 9445669792535699652622) (lf 123709085556937) (lf 123709085556937)) (lf 2039929)) (node (node (lf 1286173) (lf 1008916280780783688) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 9297996777246626889772) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117015867118911640) (lf 140748226822176) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023808577)) (node (node (lf 1368227) (lf 131951865233436) (lf 1368227) (lf 1368227)) (node (lf 35738221944865) (lf 9298240000213807661152) (lf 35738221944865) (lf 35738221944865)) (node (lf 1071983720075411622) (lf 1949806) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375385))) (node (node (node (lf 7379454317793297612932) (lf 3309933) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 7305793435686459179020) (lf 114912455598217) (lf 114912455598217)) (lf 132507192107185)) (node (node (lf 10268893319) (lf 1144021517937393688) (lf 10268893319) (lf 10268893319)) (node (lf 466983) (lf 9150539909450900865052) (lf 466983) (lf 466983)) (node (lf 14698602707) (lf 96766955749396) (lf 14698602707) (lf 14698602707)) (lf 16980599019)) (node (node (lf 103914654638229) (lf 1080981571400237142) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187765) (lf 9372026947921477763116) (lf 106115557187765) (lf 106115557187765)) (node (lf 1567320846489043028) (lf 130853695766576) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 141304359002337)) (node (node (lf 15369347205) (lf 109962437656616) (lf 15369347205) (lf 15369347205)) (node (lf 141300197744817) (lf 8781280757807751200776) (lf 141300197744817) (lf 141300197744817)) (lf 68727060930661) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p32659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221c3f64f4390020b1a7a0c8ab10b53cfe0b485829e77014c0544f35804e0222739c489099d1186230858b1bc13526013806c99c7123c0544cc98e461ca435844d180b211d472b44cf9b220222230cf350966134426784b5096e122424384cd1b5a35242308dc300be33825b8c51701d111862308dc296db1c74133816f0c1638440454461895a1624248848f08e6117c23085250a4e2db428385310a2e14545b885d10baa1ac43a08de30f4a1ea438787231e761a0c6648e7319c632f413185850c163cf643f885e9e77123c79d4de38802104c1884d919c22182a5b8c491091e118464e8ce51bc634a4016816b010e1f2441288610b0a1c3c38e8d91081a1e943d58b710d22176405586ab05321d3a5b8c48f044a02aa5b6c5891bbe1244247847308be149c2928461095a17442ea8495091e3cfc7a086ed0dd23cf418886b119c631242008b710cb61e9c14d8723197a09f41328b6c96e33124671849509261a0c3c78cbd0e1a09941a38cc904fa1c745b84f418abe04ec18884010f52193c6708f2d1c113cfe3a087430d620c44374813b0abd352625984d1099e12d425b8491091e16346a48d57196a11cc02f8f3b08c13cf624a848f0dda0c443a182a11c12196c24a84930f1e1bb437483110d620f3c3864f3b8156193c5304f398dda1eaa79bc7ab0ca21e9279ac4ab1b59200e43188029e67213443084d7090e160277ac02f1de93cc625780989e5f00b40b080869e5b064c0ca83109e57084c6f84f298b1a137243fc86310fd3c9e25680989e4b0114224481187a220421c3c38705f601040f480b500453c8e01c848108913c8619b82489e3f1bcc3aa863f0e753c7606d8f1b86560bea78cc68109d93c5e3d185430f4d1f2e3e588a90f6d3c5609781d69e2720c44234f11805e3c3e0448f0d89ae3c2e3e4882510993c261e584189d8302243e1806d0f7722643dd48b99d8222e2783c60b1e0b1f34781c8ab10f53c063668eca9dff0f2c3c5841e917722ec45c4efd861a107a77dc1c908393be677980889def1f34418c8ab10613bd604384391de71f2441288389de320fc44c87ce905720ac41688b69ddf04cc03d480b9142202a776c0c505d9206e45d881a9dd70f4c1514ee99aea35c42348d689dcf08742ed4edf878e3b7a772c0f909e61482771cea705d93b863a5830d0a553a460608e9105d93b7e10c82cf05453b7609c807a9d531aec7544edb890613a276cc6d10c2e1cba754c3191d513b5e1ea865104320ab276ac6ad0e613b4e19b8e869da30f5432c4ecf86160c141244ecd865e0f2c16c84189d970cdc377484f9d82213a714c233060638a43f8480f82de34123d9c7b3101d3b2637e87469d8f3adc08d4ec587260c9c761c6d505f53b0645d889a9d6b0c8c75a4ebf9d6208da3fac88f0fe93af630f87329d7720a444fc8a1113d3ae636887309d6f1ec44524eb5846e3ace3728eb18fea223c4514eaf864e0bea756c61f04f93aae19186bb1d531b941758ea790122272752c1b30f823a8e45587ea9d431b4430b85c70d561cba74fc6d50e613a7636a86fd0e613a6e3d9882a9d33097c67b4e9780f2121242ac85510ef223c43b4e958d963a3c18386ee9d271b3c19686ee9d231f8408c47df97de1f7a3f0c8090fc13a3e2d085da901322c440448118e121d2a3dac7b510220c0a746c8290fe722843f94871917621c2745c06718253a2608c83031c521f7a743c6c90ddd2236447888c9d0b1bf435843eb904e0faa741c3d50e9a0a5c1884e81827201fa3f1c10d06211ec63d887e29cff1c243584e7d826601fa73dc87111761f7a73cc87111761fc273bc25f1ceb179c3054bef9176213a154c6fd0e910a9e153830b05512cf60ef82288fb7221c3ed47378322063418847338e6e1a943994b3b8da61cd2210c2210b4e176220ec421060a107259ccb3d16721d7459d4bb997722fb43ac8bee9ce731240b78cc89ce302d40ab4e6f807e024a736c6d70b8d39ae3c68e6987961d2a733c3350491399601e8e0e9cc705f4730c03b0125104620883ff0621397e13c84af007a025272ec87d106722644194e5b865e092472cc30b0831381601f8e049caf10b42304e55807e12b404a4e53865e0cd40ea4e5184d60252727c1031c15177610e85dc9c9b0894725c5a10bb139261628e478f8222ac4004e45815202ac03e807b02120f4c19a8e0a9c8712a425f842d00be008c049814101511fde45487f68f5b02243e187ad106610ea720c327083538fe2c18e3d8f8a1ff6443885c8f5f1ebc3fe4e3b8be2128a71cc68b09d938de33e85f10c5d1fe645587f89c6b0a1c0504e139c261fe2719c5ed05060932428c51f0d462144718c8b1112120ee454883a9c5f199c3044e2d8bce1822715c303100e38a645d88109c4f090c03e4e25822a06ca711c7f711521efa710c0510141387e253867d1c3b13042754e1b87ae036637e80d89c331efc70bc8a90f95385609283109c2722ac3e64e1190fe218c3e34e0f89520252278c4c3015513be277848f09e13836279851e81b31dfc3a540d181a203640114e0b843a0c42704c4c9015d381e0f381f90045381625684469c070ed40d383f29c03194c6ffc2250bbd37f610e85d89bf714ac080855e9bf316742d84df786260d941754df580c211926f9c31306a20fb26f8c59d0b9537be0f181f10045) (ReplayFast.packedGroup 6 0x1b25b8c04316e13f262558fc8a1171494844c0b70a09421e00e82069f93170c7cf4ef19f920bea078c4531de23882075c0f1002203aa842c05f098e228405582951e5a103c841c13b03ad42062b386b0a0ff167410985cb0d8621cc43185b0a0fb063c805507b8082081c00e80e8a0f30f347ac50779f46021a823c5f104da411a83ac16b0a1a3bd2839ce1720a941c62648f3aa0df3864710502d807240b2836c48100f541ae39386b0912b1f1c3df87af1c2e2252834c0070141419e25584750b863f82832c039027240b2831c50d08713f9e1368fe6a0c3415482fc7cd0f82022a82ec0450b86112a82dc7ab0f521bf43a7505987a21c243a750578b6221b4420505585023882829c4bd051e3e02828c48f093618ba827ce2304994136054805b0621412e28b844aa09317c4823c67f0c5d404625e9010a08b00dc0298243208704e403c50418bea40fe2f9903d8a1e14543584fe7806e19fc12182df1f860b9414b8fe71c2b04dc70a503b907240e63e48086a06f149c086503588f601f2819c6d30e6140c60878507019540be01e826b012140b623a902b80b201ea814c3110206041c01150279c2e027a812c66104560b8a811c6d70a39408638a86710c1d407e00b807aa03b1c54338860aa03714cc22f5019850240643e680a0a0331fe42f38281091a0034126501788d610e280ac1390101404e7e080789cdf12b47375011809238d221fc01700323f041798209087e03b2807c41503a940364488872a01705c47385009898e017c13f80aea00f077c01145138a261ac2802c4150d060b8a410c8211181400e0b5802d011940063058fff8916160a7fec1711c893fee2de85c50d613fe6286843c9fef3a6c3514ff5824a22a27f9cf03091a15d43054fd580823f527f8c03900b211d403e4fef806e090c03c4fcb87fa3f2a7f6c027010d3e460958f909fd70a740554fe98092027a7f3cfcb00f13f961328f349fc7047c09683109f7f131422f4fb7853a13240564f81809202827b0c4c700be02ba722c0b501d137ce140824e9b7b1c241e8834c91630a1c71048af803a039a455c5e3050e191a454c23f048e0c42450c4c700be02a244cc40f1f01225e02487bf1c2e028244ac0a1000e0932449c0271f7d223e0298e448f5b00bc3d6486b89663eda041c4b3010510e62118438887b108c21e4437884610da21dc4230875114e212845288a310942284865876237ca416cdbd09663d82410c82d10411f9641687e490872284421481591422052412c8a110d51f7641287dc8fab20943ea448d9156123242bc86510ad21b6447886c912322c44484869916222ba431c8b110d12076458881c9047218c411483f913220fa40bc8a9102d220e45488828d47225c351484391261a8a420c8950d451236421848c902f21042464303902e0c0a40ac8150605204e40983029c4312ec7104fe18072111a791c42b1e453c7e1e08f1e9e4b10ac7924ecd8f163b32232c42d08c91176216845c9beb10b46fa4505885e1412222c42b088937de3628df688c710b4231445f885a117a2d4c4310b51110e2158442889710ac225444988561122223c42b088d3ec62648fb09fbf130c79d4fdd8f1e3b4a702c42b1c093f6e2ea82289fb3016409580351faf11ec03d4fd5862204b417980e69fa720c43dc4fd1898a128a7e7c247047e1cda59ec29516793f3614a83109113218c4444fbd82563ef27e5c40f1f813f2602082069f8f014421287b90f9a20f4035806d013e028422880f7077e08447df4fc58f721f34035809f021e061c0e74fc180aa3f027e1c3fd05360b8a7e0c05706213ef67de80e89f7f35240358e29864238a27dec01700f139e673c82329f7739743044fb988d200bc7da84d89f6f009c7db47bd904a1ef27dbc0831f6b211c3e08086810711b426c40818102003c0414fb38e3a160a718c04b1a91083618186a31c62204a102c20d002608127d8c05d053e02aa7d7c6d10e693eb60cb83109b7b36f425c8dd49f573cf43064fa991361b8240cc303105a20627d3c01d01d93a8e44f86e090b73a8c42d4fa5885612942224fa38f721f0645587c09f430fa438a8a5a9f3f10ac02284469b0f0fa46cb49558e2a361a443c94f12b21d744aa485d90ba221c41a4f9d8ad20d327cdc18f01513e66383874a96971c743054b4996962d243ae8b4c9f2f34b42868db49c8f391c1634f958b5608227c9c0531f2300d403c4f8787923e1c0cd4f8f86623db67b6813e9f1b12a42764f8b94ba294c3ae8a589f13163c2c14f878612105a7c2c3df058d3e0e0be812f039d3e0609d81d490eb228443a4805904a20127bfc1d3039e0cc420c4f7d801e3dca7bdc4f90d61224644886a29ef3370c2598dd09eef005c0ae4f758032081a7b9c01904053dc6381815a9edf295c2728a5090f73d0442347d790f622ac423407191561f5a037c071000201ba7b6c30d082d3dae3e287ed036d1f6644c87d890a722844294f6986720c427b3c053006601f23f7c8250fdd3d962518f638bf217dc3584dbd9b7a3d8625a8dc69ebf043c0744f5d8d4e1aac39a4f5b816a056a7acc70306993d5e21886b09eab00cc0494f4d82e63d327a9c331082d3d4617980ec9e9f378c0ea4f4d8126124c0ab4f4b89523d260b980929e8f04ac03d4f4580a602aa3e4c8250f91335625b8cd48fdb)) (q (ReplayFast.packedGroup 6 0x55a91fc04101da48f600e8208a4770d4c51b52398976470291bc9ad139a03144ea5235896e135a919c9d313aa10d44ed5231898602a2917c6b90dc548b61eb874ca4573fec9135229947a295c1a88a4aa44f0114225522586d60dc41af8b9096ab2d549118abd06a22b02911cb5506aa0d6c5ab52218092453c0364b5b84be096c6c94b55957e2d541b38b5aa43f487c5b48b5906a22d7a90fd21f16b60d745ab521f86ae0da45aa521d81fe03ec011521b88de00ac0355219805e022290bc4b70141485642284d8a4271f0442384d8a4233bcc04650b3805e42ca907c105004548360818022813b012404e40a380a212ec051520b896e1362904cc131a1a11bc68e52078942124c33d862aa40b1aec88448b78f6622da901c02f1df210e2900c4b309b147fe024806ca3fb010407347ad88461eb28fdc2c70ffe38828fcce171c4144a6020912901d147de7e0807ea3eb1efc04451f38a56115c2af51f189821a0427351ef8a0e47a28f6c5e3096a205a8f5c67309b5409e02490270f7d47a626e860908ce16ac224437b86f60de418982eea3cf0994333860a8bfb17f440b51e5806601ea8f1c16b236a478671e8580a3bf46e423491dd908e20c483151d7a3ae211a298c53108bd476e05e8504a3b3014422951d78f82475612f8088a3a70f4c15251d18952024a8e7c4a909d5473608380fd00f5472e0179154a39301ec03e821921d5471e01990f6a38b130c2744d919b2202328e1c40905c147060288450a37f00e423a910c90bb10e442e85809fbf063c7ef51bd9e16136a8ddc02700923e0404f8d4900d60efc07a82b10422224a8dcc469226946de2f38250a36b00b40b58086a367012c22851b19e2610e28d7c02f010d46b603d807d01fa22a287bc4af21ed46ae23d807f0a7e117a8d4c213046918d674982028c5b18b424a8634a34f193c8d2c2250bb1468e0338eb49cd71bf473551a18046087c1884e8d9d1a0fca8cfc6ff0e02128a8cec3c10e75466e00780190415466615081950159465e141824ea32b11a426b5193884611bc3d651918d761b928c7c6fb068546360e483910835462e02f84c701554626379873aa30f1afc18e83691dd9461602c845f0a7201ea8c1cd5b0e2a357a75bc6b902323adc37151818eb20edc1f7517f894a3f828bec39f1e3945ee0628118a2f30ed48bbc76b063e1b8c75d83eea2eb19cc0415173896e13643ea80a0a2e317c4318516f8dfa1d2a8b6c4a709cd432e3e187c11066432c21d516b8cfe132432c5139a272020a8b4c3d70e9d459e2c5866909a9394601e8e50a2cb19dc445916390ea214c2e586a10a3d45860ed82150499432e02587b9107a01ac03684530642432a8afc7bb1ebd45768068f2aa237012c88d515b8fea203287dd0fb1ce142c62b584388a3712843174029805242c2289c51b0a2545660bb8e70a26f44dc8abc02722ab059c0435153a282135a8a8c13b024e0c428a7d0270f6d426631a862f0dfe42628a6cec50409452e70c9052a293105417247d58faa21328a3c817108945163dd88492269450e0b98e6ea2831ef4426513f809641de0139076a27b3d640ae513b8b8609b422590410c5d44e641f884890f721ec2c351378f82211c89ac58d09ad44ce43f884b09b144c678580888fff385c3ff512f800e44527b2c42d1ec944b600b807ea25717c432d4ef79dee10ea894c0b30621449e2d58e04a24b04cc7c951238046035410550938972424a890c8310875447e02884bb013d4476293845e9ebf00ac21c8f5f00d5446e2b28563005611ac228806b01ee446a7afc5071ebd446e21c843b08a2114c285859d10a144662f3848ca1e7145c87951179e760f4c7a24f65898a3d9288ac5e704b20932889c2812223179c12650b782b642dc0ab510f88f6443626380591cae223c22f4e35897a38d2885c7150b1e161a884c3190dc5441e1478e20a20b0c3c1525103906a20e43ed87bd2203440406550fd8062012c23590fca203001403543d18e120f443a450ff809200c487ed0b11fa6418a87dc3cf02b5418e0189062a1f321a438f50f784e6025287ac5d908b916e62b485670b7216fc35850f388e61112878c50721df20cc21c50ed830e39c2717c5e31c5d43ae09e8129062143a614c80a69f9b02a47e680aaa1cf427c04650e5803a02c410482e70191438e09990e180a63fba7e6c3d31f99437e01b80531c4d4376251815b0e160d3286dc7b90f823fb286cc1ed0045435e0ef8310a0ef058483b90b09ea304d47a850d58a4e0c42869c2a10159434626480a8a19f016c02e8310a08f12ac82350cd808a124c2b485671ff6112a7d6c1991f59432e1098e791e5543266de815ca18f006410450c58f6a1fc411b4123826a048c18850c38bce097c1288e23011542b621690ac9c8b04cc7224e7d806a39f2860c03700f542fe0908310a17b018c18850bb879e0d3285cc09f1c32021a85bc3cf1eb1411e2e19046a16b012403550b3a13e021a858c11500d542be2578279007a0262856c5f11fa13fe67798ff8a1571f6c3e2509da13a3882854c0b501ce429e0f28022a14b039c36d80e89fd713247f550a382723fba850c089213f3bcc21d509d8f9a1f04044509b8bea42662f986b0a12f1c3c2b08584a12b114c13f85c90cb1424e2f6848ca12310ac25584a2a11f1494282508d8456) (ReplayFast.packedGroup 6 0x3ade1928eb6a2f31ad48bc518588f646128b3c4b522cd22ae33388aaa38312ec8e04ea786323a9a990c6bd26414c5e3b39316a7231adc372518d864e46328b5c29d22d541d6211907484f712bc13d5079879241e2989c31926254a8e01b92a2a6130edc98451d98976476286dc3bd21b5464618c9190a31f0ef48c7519989924662879c04321e53eee7dd843aa5e70e449795263807e498a225c4ad089545f636a917ca71f1b2c765538d893618c29c5c5ed04a14e2654c8a5d0ed62a6a9c3d37f09b14e1620482e49de33bc410253839f96075a9c0c05908f2389a9bfcf1308754df607e819aa6f70fa41635379878e0aaa9bbc28f01414dd6283936ea6e71d2c32d537182e2064499783c503a14dbe01a812b1ff93b467688654a61f00dc98752c3885a02d49618022a6db16846fe536b88f639f2953c041254d3fe60178ff923694da62c584daa6cf3f8c8fe536588463bd29b1c4ad1ca13c9e01f8f26a6c311d47f0517f88fe45fa9afc04b243547768ee9134a6bb12cc2369276a6b705d41a2819102a93fd69ad807b1fea01f29adc05700aa3854454808084f709ec04a5359894e1a2c2754f47806a3d1a9abc12b1fdd389e01b8e26a6ab1a1499a53539de6400a9a8d0eb00fd4d3e132934da5ae3c2c9734edd80a63b729a5d2ab06214d2602c8fd6a68f12fc22f5345908a385c42387f9050244bc95052b382ae12640544e39894e38e27e2c0491f89440606980229eaf10bc7ab4e4389520254261847700be4acc72188a109d6395c10f83d3059a193c1524f5f816a3d7a3eec58d08de00ac286811502c63ccc3de87dd22014d0e7a08f030b02122c3045341896a199426c46578d0a38722fcc6590cae0f5c2fc874aa097010c825505d8956417299fc03908ea111299ec82f107220cc70b87bd1092028403682b909b14cee8318118a38311ac8e0533982ba02d40c25337896e44d299ac59509dd4cce342847f094a3872998c0531fd541e60df92488cbb0e3483c46578cba126c32b4ea7a6263a9c902532f816a0552803c42d00c6401a220c4410a394cb63a6881107960ea2176c6c505d94cae36d80e11e354ca610a863d1be14c9e1b686050e3d4c9635b932386461b8a990c37305d54c7e192922ea63b0c8c3734ea39d4622ca98dc59509d9388e7119110a633206c403510987da1aec88453178d6a1b8a98ac211046520ae36082ec87df0c7c35a83570dee0fbc415871ea6271aec175531190360d0a987c243040d4c3637b8342a6170f543a653098eb24c1e379873ca60b0e743995303879a196a884cebb2211409e8138feca60322ec39d52ff91761cf28bbc6b522ed4bf666487a4a5f70f548b750db8df61cf2027c0270092436c036404d809a013c40a52f98792106a746c31b1d1a08ca97bc32d05f5425625d9094a5eb452c7f652f38db6039475752f18fae182a977c8bb0fe1418612b90609edb236c0114f4d866207147b64ce3831e05cc7a68093002e338a976c47709dd3bbe01a8eeea5d70cd418852e9872a1072838c18f20e14b9e0b3808aa5cb00dc178824504054b8e162831b058d4b86130816f011549362c783e924994b7e29385d5062139860bb8e60a5bb4a8490ace1724291ffe14092a10ffe0b1296dc28105894b662548e62a5af163426d52d5807a09d404a52d3893e197a712c1631c49465e2f69196a5a3193c3485141809611b48a052cf8b2a13a28a0d14101054b36008815aa59707342a781d2a5930a748c55147a28e13520c4c04d0312027a963c1330101453e8a7806aa58b14742af4f75801e3dd2961c0190842395a960c7650c8d4afe25f8479257b016472b52bb8b42175a95cc59503ad49e625f9278a56f12dc02484d92283450403652b588da020c8a08e309c1f00cc70752b380be13c2958c2871c93392404552af84ae3212956c54101014aae05c818d02ad4aa60c08090a54f0bd410152a582fe10341d652a3847a077c1014e3d9c7a022a950c28101414a7e12182e4a53b17042dd86b0a53746f48da5299837a2282230c4d908c2137294bc40d08121a4a94ac4b51b61146e249851aa52700e422452918e3a178c6c8481987762062947c59d0b994a36264805f0ba2395a945c4b50cca136a7cfc4a51f3d4a2612b80888bd7178c2f59056a50f22fc39e509580a2385c41d909501414a16257827b012d4a0e2548e50a073120c01984bf230a40e2940c2590ce6179c26d87d70c1149fe015846f087147267a29117239149f601784388bcb16742f2900d1be149ee8b08df0a4f311dc27452778096114a93ac265011139ce1328e72a4e7164c27752718d4e1472937ce2b230d40e6254847909d121862c1903910c149b6395862ca4d7100c934c24105c947868f0808aa2f70c5c8bd526781f23832932c4a91ea942f603090bca4c712b42225261861e092292fc335027d497645386e4a4b7375c92cc4691b953a262378049096e1efc3e18e170f76028404f806d243603d41df821106423a22225c03f0895454e8a9806aa4af37ec2aa5255809611ac0355253803a004c0764fa780823e9c10552519d6608ca927c2ef101222748c84f0d9e1a021a7e8c42d1fa1493608a81b6841b1674106524b80be131c22f52498662106a923c8631139491623784d6a18f003c8635243896a19b426c52419d4e0bba85dc15b2176))) (q (q (ReplayFast.packedGroup 6 0x3c0c33991610e3a363a8bac27510921eec0158847106210ec2d5927f0a0e3e9c3ee8d24a2c3179c12c860a97ff0f7c5ff5001845608227fbc507247d060e0c18c1c9eb7098c38e8c6b8bc6182a0c1cc3f0ce63ca461f8c6b0912211c41887f91e0619cc12c8e2d0c1616ac3879063030610e400191b7067a30449ff8f5a8307141c60981831eb71c746134c6b98d6000c0188f5a9fe7098c38e816920013d6e42387f90846179c12c91b7091a0cf42b08891182131ae423883108723c0c33984230bce096424685710c15060e01e8275030510de2d5843697ff0a0c12a82c68307060c17a80ef17ef0074105489182ee3d6a37ac6f518e9204e43b88a28deb1bd44098c6b27da04a45fb8ca1084619cc25a9243108a211c78187f91096200c444883124fe00ac21d86c30b5a178c12c8283232e205c30582c725c6191c37b835709ea3fdc8c048138dea32849f68bff0056328c25a9243108e212c4248831100622243dd927f08761b0c2d685e3106249fc3fc8f030ce6108c12c8283222a093c9fa848d0c164b8c1639161000e1bdc1d884f524362244089881297ff1bd4650812927da2ffc921940510951bd66348129194219cc9f686f504fe2ff47f98f28a25f4c444564ff3908e21243fc87bb1fe60104897802918b13fce0158847106210ec2d586731096200c42487bb0ff2096488a82c5000e07641158029282e316237ac129099232849f6918b015602b402381870c6e10cc37a8ff3090a28aa7f9cc8b04b2179c0158673084645d42599141108e213415b858d1fe61fbc0da46f58ce6108c5fc84b3278a179c12c8847108a205c78187f9107638b4305845108a616bc2d686f52821504e36193f39bf237c44388866825304a46e852ef83be4fca447d41b283904c6098941282534fb444792ef02523772882c30d220950963fb9114a8470a0c51951c98d5e171a094c1291aa529d63fc91108bbb02e401143dd9d621b8a094cd770ce604a41f283dd00ee472453084c90d210f962598dc287bb19cc094822b00a600cc03d84d91096200ca11848f0992025434885dd04a626f454582c5059206bc10a83e507ba0fa453f85410a9a14d45368a9114ea4c7c07b87b51135508e33984d91096200c1158f4504fe507e12c82c482533d9c029803300f2153c339812909921a442c68a7e82533d9c029803300f204a433991171e8a014ca0e829f0d22507aa10c66d11c1507e032941b00f25074505854f0aa6083c53f8a910b220c8c11a8eb10dcd50768758078a5df4bbc650541b848a08f4188500d8b5a4032a0cc17902b5505e103820905ea09f2a0ac0fd0621504e17991fc9f0b098c7c252ef98ea223c64584b30ce64f14422883b1096211c9f6825900ca20c43fc8f030846179c716848d0c164bbc37a82590b5a16bc2b8843900021144229941189ee403493d510f8066443aa07c5e31f75223e23d84c7111d50363328d7ea81719b46f453f58bda4fd2869c4c700a611ec72b85d508be149c01b90d300fe09147058fad280550261639009830e4022a03c01d0405501625a92eea8070a847b0540184c62d2a716c2591c594bbe33385e31112200c43f82590506182c3238645058a0b1c971930925de46a242dc1b710b6161a9ffc27505ea060c1d553fd81720572869c13d21d63eb486953fb9e0620029fcc0b502ee03a29fbc0b502f247f28e9c8a123a6462a9fac2830c894fb69f684c727de37429f9c14100454fbe2348dc2a7db4fb423393ef192647249f8cdbf08d630d29f7c46708de11a46198c8b2393014c01991c8911f017c72b845f111e32629f6cdd108ce4fac886c03722194fae2378c36a7d3163c1f181b4a1b3080486c53e7840a3b1417250878022421a9f2c24105e60812846c047211a3dd29f1c2f502fe4f7a9f0c42d090a23529efc40907594f7624984a10c614f6e18793d980ba3f329ebc18f02b133be0b7816b19dd01d623d80749de70234779843880eb04e403a419585320654053407580ea02029eac58b18793e4e0958f92a2d719fc8b55353a6a6418a9e9c02f27a344c426c53cf8b163562906c16b19e901d68c582991142131c0298247241a01d472b845f0212382a906c24723160a6414a88a1098e10b49988053221a4e74232842124194e36247938ca79b108410382411c153e9e17a8fa7040a043c115806e81930454014800501914f2e12093a68b07160c2c38487086a135a9e4c4b51a5d4f1e08180fd23f93f4e2378041040a082c115801d23fa03bc087850700de3f4c93f53c588d213629e1c46924014f061228078a77f119c9dec59523894eee0bc90eca76f02d40bc93b6a77302d49dbc04105ea03ba840c56921013c4e21c8f1309b94ed6105801d025e47f29d9c02f25114ec624984a10c654ebe7859288a75b46f404353ab8a4a1ac29d4c18f11414e9e1788204a74b02d40ae53a3891e126c31953a1878a3d629cfd39d08c94136796904ca2d70a7426485f122d63fac32d82df05c202b408383d7065e382a9cec10906214e6e1d281430759483602988a900ea48329ccc40f05c94e562619394a6ff00bc234937f24014e5e0b390b2a72b120c9ac53938b561c3c316532d85ea0812948c2672521223e019888ea153010485453279d924cb2912c6bd264d0fbe3b583eea447489491151b9896646e28d5c0592355) (ReplayFast.packedGroup 6 0x3a4c1044ffd84a2119c77c846f1ffa51f46214ffd84be00bc33780890f8e21fc38a8e769e3709a416e47db906a1f6c0674f158032004c03d4d918db23c6a43ec7fd0b09118e02c846290171ab4397425184be09449a98d248ff7090c7ba90a285230a4404342519df2097c3fd825110fa3c543d68d970c6e02fc157802f0b5e16b42fe816f011a1f1c3e18823106610e41bdc5090e3a179c6c886791116202c1bd834110853c5638a8171005e21f40208f15186e090c9ab8fbd002e015c02a8507087220dc43f8e770cc23f0c7ea487d84a20abc017887d1bda4a44621812b04860204a3b84831bb521f638a8171005e522c43e8ffd18824d5c7e592b89ffb010478ac02f28b2480c0878ffc90fb01040178c6b1e2a21f412190f11f793c5601785e318d6198c4408d910f923cd4a4c47fb9df21fec0b88ceb19961c5c2fd873302de278a72ec5951e291fee12f8251805e1024134817f05ea4f7c1d1870f067a01042f38e5d0b56082c00e81d901de094428390ef0ff552762fd8b5aa377094c017920b108e211442488311c2e1eec21d91bb0b564c3c613549b808204ac1218f731fdd453e024914ea93305bc61352b99882376409592b8a92f198c2f187150c15523617a948ca92b007400980eea9271ee43e691baa923122c2bf548f816a3f52a46d427254d432e01790caa91719bca42548785e642f2635c66318d54d9e1e69366a81f198ca0750cb8976432aa2ccf351f4642d2948c2911e694286134932c9ffb141c7fe500f88124a427e7c5ab21413be6a2c8ef90272119c04085971f9e403aa3ec24320295166a2c8ef9090651aaa2cd47d0d06198477c945904be00bca4282431bb2178c7dd85ab290e3634134820505ea52269a98d1ca90f00bc77b5485896e4f42a2cc25f28fa336c34186611df200bc67494590b564d4c77b8cb1199604ac17a826923363fbaa3ecef9082a090c94f82e304a651f4a428415253e094c9a9920326ea3472a42c27f005e51a2a3eccdb082a3be412182e304fe4a7c1348253005e51f421d883710721ebc3e4808d1996179c12783631cb951f620a8ef9253e09a401785ab199651f467486651ded51f620a929f04a6090c17180371f860a5c70a8fef2026006410482f328c74d4c6584ef9a8fa3be4a31868d186a1a34341825f1bb2452c79a4291897a01243df87c31c2e1eec04f80a1052201aaa31d47d1df2518aa40c4c50f561e9c376874325bf42f422f92df1cad51eea4081d6a8c7097ca3d9462a9070cf40aa547b88ce51ac6e85463882a520c2cc946326a6304c2cc841528f5520e9a9802f186a347479a804900821f0c90187bb0a0e01ac0878ffca8c700bc79a80490f7e1f0c70b87bb00d601b4087822b28c5520607e81d2a8fb3be4a40825f28f952062338cdb28d71a34a35547d9df251f2a3fc26927c551f620a8cdb0b324d4c658947b825e05c40eb53eb908a212470b87bb23753be69f58ef8a8f30da450a5477851e51a29f5c25f27d617f601780890f82211c3df84b70846135c90187ad0ad617f277cc25f005e3be4604846f24fe4d4c2838cb1008204bc7fe54758bc6199430554738bc619943045471897a51be1478895912a0222a36d08102b951ae2cc84eea8d312dc834c0890f8e1efc3d78e1720d244428d8d1b109b1519e09788aea8cb0c1c156521182de4842948c26905c93bde0b792908bfb12dc2fe920a8c03012401784b722e63e043008ef6a8c70754171818704fe0272148c0f5077e0a44449543d805e50f2a30c15f03a5517e24b849109d951760b38f898e2a3e229fbc2f527ed516e2358c40a8b31994a075457805e10ec93e8ff78b563fdaa2ac665096a4f42a29c08d0b56427aa28c22b289f0b9c102544d878a512e1c28f58a89305ac38a8d90a88f11ac7185445872e07427a8c0411ea1439601785ab21ca3472a21c7c711124fd2872c16121c9510621881e100454dee338937aa873119c83a41299ba204a46bb54338ce63772a02c8b90e7504a6a1c812927d54fbe25a9432a1a711a42378c32825304a40178ddd24ea50e43e3846f21a650146ef50d3a1a64fbca1c543f896a4f4a898d13124013cb67968f60a87350e46bb543d8966432aa1dc32706214ebe01793af09b1443623d910ca87304a40178ddd0ce6099493a92030f82211c26c84dd0aee39ca954c03d2551474e02f84c71cae462c11291d2a86f00dc76e5435800e444228cc51905f203b2a19c5e30c8904a6094943199c63262959c54903ad338e671800f0022063c0b992b29e9f165c7a752a984ea4aa2307c2630e3a183aa17c12f267705fc17a80ea9cf73cac73d933aa85b1d2c32f518190b21f9499d45eb809600ac03691b308a64d7c07b91808bd317a42f542a98f020aa209bc037026e4f02a15c3c7083150a61e382a4825304a46e84e5d887639743064d5187c2354288dc4231076446c40b5427803a47f2a0bc5e309721232428c50b0a122142881c02b022a418c286816322054fb63cf841c8deb0f2c3a6418380d601b4087822b247d04a609493ed0dea060c6bb5411a232211a73ccf2b0426045c73c53ff9c1a215493d53c58baa119283fc04b096600ac4238845109220c441d87bb24fe10ec93b907f00d9060e0c18d52a623418c67a51819c1a2154795517583c216a20c1cddd030619cc7949175108e)) (q (ReplayFast.packedGroup 6 0x11ec2628b2523563ad45b7501586f6090c134825f200a00bca42948b0cc2378420582dd04fe51a2064c269005e10cc06490a102be514a802c25f06f6090c3d685ab2142518a7fec26906f6090c12f80750f5a16ac7ba8ffd1d1a353a7fec07504be0dec01b82430f5a16ac01780890f8e1ebc134820703b2444413f8ffd290a522c3308b7d1abd3ff603a8cb69fd305e47384fdf805e51c27e6c40b05c93eee23d90de9d1b120c7134e098d1a49ca6fac483258d31ae14d831098834cdc38bcf0b23950dee0378c3685a3388431e91d8831312ec8ec9239220e06249ff418382b602f4358406f80de00bc12f80890f8e1f0c3d788330e2e060c6fa8e8d18d5060e0378717005e097c04487c30f761f1c41187af2406141c3d685ad0b5e16ac05f82511f6e37d40c18c4105ce363c0b282d1099a0abc017837a9beb001c02384f104fe4442620c02f01121efc3e187bb106637d46208dc29beb130c01780890f861eec90185070f5a16ac3e387af231609fca1a918b05320a54216804100be3fac450806b0306043c17991291f9a4e7406a8df50842008a38bc02f04be022438b8e0928c60124746d0771a4938263e1883318d701d49884717805e097c04487c30f76480c28387ad0b5601bc26682af04a2382438b8c6b0ea23a347dd90cb1b853eee05f802f01121f1c41187ad0b5a16bc7f492029d1b00bc04487c310661eec3df8e1720a6310466b4c6b805e022438b87c30f76480c28387ad0b5609443e38823055e31ac7dd80492196060c6c48dcf05ce3a327ddcccb19d6335c0b2804b05a20b9c0c1471780ea0abc0178cb70e2e352a704c02f04be02243e187bb2406141c3d685ab04a21f1c411806f099a0abc7db8fbb1fbe1d4405f802f01121f1c41192030f5a16b42d78e091b1d3fa60178e0919953f7e23b82511fbe01240c182e71bc23a346c74fdf8bf61ccc665871d14c93eee037825f1f7631ac2c992ec98d718dc01780890f861eec90185070f5a16ac12887c710fe452c6354fbb80de097c01780890f861eec90185070f5a16ac12887c710fe1a143468c6b2296377a635cce9199631ac6754fb780ea354a7d3c5ab14424f9c2ff8a249d1b05941684e0982ca0dea5bfc47709cd17f601790a105ea4a9c2d5801d087647f441c810f0f7a42d2037c06f1ba109461348fa680df30dc12f82510bfa3b04746806f005e02243e088470f8a1ff41578b7f287a464c2c182691127462c6c4406f805e022474687c30f760abc5bf943d232616ac846806f1c1234949f28dc311263eb2760cb7f1bbd3a360178089055e2dfca1e80752316352a449c05f0476175459e45fd84be00bc19f81a519c1160e0b2858d0e3a160a19fc0750bfa32da128c25f005e464c2d58b7f00ea09fc128833f053a377a19fc0890f861eec3e387af055e32dc2f3824f049a001c0ed90771d8201ac658822b02264284449833f1995069604487c1108e1efc70b84b728b23fa40d292348193010417a90a1254e00740f08e6d01dd01be0178161022a3cbc85987c30b561eec3ec806f28a20322620c5e30972446a5bec40b05b91c5e94890ca8c031d4c753419f896e211c42288490f82385c3dd8fed1fd2067c85a42d18e2e0f8c1be4251805e12dc30088970111065639c8f8b0ebe1d94540407584a20b442338b7d00ea014c0ca80a7032622a480a407584a22df48c582d108ce01d486993f128d64ae25bec2d108ce094486f825105320a7414a82d108ce01d45be946b27524ae25bec4670bf63ff49f884c71142017c72b81930bb20c448a886a70d56103c120874f1bb6165c37690850f4a0cec1cf873485a30944822825105a23edc0c9829d23323ec45be900504820c425bec0751bc10b461288b7d098643bc1288b7d05a21a342cc946b082a0a6482d8553031e0752168c2d100ea37b25bec25f05a209441578dd9005e3104044943d16f90b461688e8d04a2130c87742d184be01d4128829505323a3426182d11f7610542cc905b0dda41327ddc02f209a4d4c1208d31201e04b41798d972422515a168c251098600bc2f18661059a0b447dd85ab1eea3e6a746c25f1ba22dfe332943e8f930edc746407580ea2dfc233935504a201d47ef825100ea130c877825116fe1f24a2d8b7da75237323e4c6630bc6094414c825f16fe119c03a84c30ea200bc2ca84ef059a0b4c3a68b7d0b56182444087c9031e518404653cb8906437a5bfc25100ea130c3a88b7f053a3ec48cc868523164f2c24a86590cb64f4e2ed86ab0e954f2e342931a96ff097c5bf825100ea130c877825100ea130c14a8299209a0c249a98d2f24a305c4a474b7f84be094403a84c316fe43be0c780ac96ff00bca0785ab0cc6094403a84c30ea20a643a68b7d04d23bdc6c74b7d8cc63e6c3a88f7523360b441678e9316ca2dfc3af8b7c87cb063c7db40759ba209441f284691ffa01d46e14ffd88de11a49d48c3287cb097c33782511ffa0a748c583e527a53ff66ef866f287d31ae38b8c6a9df309a49e5460b86464942128c25108ce3ff49aa825108ce51f47fe859509de1984877825f1df200bc2118c431bda33ac79a85e31dee12f43e387bf1b2e205c43f82690c1615b450f52b9988643c62358dcea1df0944233947d186e097c79a87c710fe1c547fe825108ce165427786611ced3ff67fe8dd0a147) (q (ReplayFast.packedGroup 6 0x438479d80fd222e014c019888e827b0694649813d05320a5401b80530486507209ec1a518ae014c01b80ab014e06940cc81971152125c03e80790a9e152409e8c6706223f3c0b1850d25de2bea7e7c58d18cd3f368e38c989f2b12d464e41a59f9e028c6ee9395034906860b581a0834b41140d24ed58d523b5259ec1d91f29069687081a505320a54875471784e23f32123c71723710696121918b034a094c02980a705b60f2499890e1006e03f41988247167a0c42123d2bb279908fe05a80ec834b40348928053014e0694123823f1f5906960d28fcf00a602ac25894890b1a3c420d2cfcf00a602ac0d2907f05be1a246a78661096242144238831262142169e784d4a0ff3f3c0d28271005e33bc04687c310664c4283bc18502b541260ae815702ea0d327e6c6891f99403611f824700a63eb40534ffd82ba055c1c1838b05c937d66fa8d8c9fbf0da45644fd3a37a02227e7c46721bd0e8e0bf82f507453ef64ef89d10ec62792746c0471d1939760bf8e5c8477090411d8310833f067c83a8d249f77016423c93469f4f12cc8ca4ec1a342088c1884e8985ba0c1c7444d0789664914259802f108e211442488310f7641fc21d843922361b0c28485e8834305bc683419f833e33840d083411d82374401780890f82211c99b8d529deb3b2c2af4ec1a6ea480a0d0c19f005e3f3c67081a5033e068461b8f350f7e385c1368ec096ff12fc5bf4ec1894e41248298dde834330dc05f819f19c206846e84e89860a0ab2722c0b502e2056a39bc73702ad37d66cb85911a753576138862d0e5a4262672c40903ad31063f281188bd74804259935d0bd618e488d4b6f84e249b242acb250cb117f625a8ce489ef00bc04487c3106610ec3df883b1c2e480c27b9484867f385c41d84f6852317b47ef41a5814637720d0cf35005e0694744419f84b6094c017819f03420cfc2fe868b094e332c1488c2702ce42cc04385ab0f7e41248288e171b2a4d6423c91071b110a4612984a7005e0abc0b390b30b5641241488d948bfb0cfc0518d92867f068421181671dea141c9db4251816a05c407341a19b1e067c05181a10486094c19f817f04a10cfe01a82531ab61a2c16f82e507ee100c80981210622087c9534251825610249c2808109ca075a0d0c1a102be05fc60e8251196d06860cf833f10aa129c129802f0bfa08ac0d08c1d23fe1ee43db88311c2e10ec2d5904920a635722fec68b04a64e142fe8c1c90ab1a2c1298cb708124e14170821905ea0e8c1e68fe327ed0cfe0cf80a31ab606862048e5c833f067c0d0833f10aa31046c6485582f200d421181671dea141c72247139eb218b22c1c13327ed0cfe0d0819f005e108c19f8d8d1a7a0dec0af8ef52166021c3df87c11c2e20ec4238fd92416362427bc2d110a90dee121812b006a01e49c1812b006a4ab47de433f82f2090c01a825305ea4a9c00e813301cd06860cf81a11996090c85085ab272d06860cf8253196e332c17a949a833f00bc19f81a11b1a309c66584b7033e021c3e0949283430cfc0d08c41186a059c128d0b3009e16ac11590a083430cfc01784231812059c85980871dea16ac3e185070f7609420cfc4b7005e067c92281a10356453a19fc253014600bc19f8d8d1b26309c69e8ccb096e524c3e08831010e10ec0af85ab09ee198428d837b045643b4910437b887616ac0208b6f040e077c1bd44f7805e12dca4987c1010e057c41880410092482c8dd8849003a457a1bdcfe307fa0b921bcc56f102d0cfe129802f05ea0cfc65b8d4f183a12dca4987c11062021c21d815f0b563f4a19fc2f504a6028c017817f27c610241d1833f0e560de43818c0919b63f4c30b929d05ca0b8405b823b26cd0de61bc8c3506f61ee441884390a0e4ee21bcc17f05ea00bc1bc85ab087620e441987bd109248d49ea837b805e17f411591fe86f301049da433f84a600bc61f8dd719ce3f4c25b85ab2242524a064c7b71c61028e1bd833f27963eec1bd833f019200bc051938106f213dc0b2808d0f8e1efc3e187af106610ec21c85830e2620ec70b8fa68e273eec9a98d148b073eec1bc946289ef4d4c682437986f60cfc1a0c2431be9028e7dd8075196e028c9a98cf4814701d41bd833f2702352c25d8243019234f47dd802f0846179c2c1808d0f8e1efc3e187af1046385c41d88171066476491c8561087213dc051827f051e357434282e307b60d0421d86c3201a49ea1a0c71306820de2051c24f01460cf40c393a48b0705bc69e433f81920dec03a802f1f760cfc99880530b0636346a78165011a1f0c3ec8833087600dc12190df21c2449408790e5288211ec09e85d7167a43ac7d690e88b070dec19f93311f763b0219fcdd1067e3eec01780890f5a1f143e087fd108e160c7fe50158486401602c936a9ffb00bc04487c1108e032499b8cca867f01d46a7833f1f770324a4e4855a3b248e488f8e21042a37c442a92669f4f179c0c44c6b8796196a5b7c43b087216ac283907a964b0a5c63540c996de17ec1bd8b2504be090c06490df090652225b7c5fb06f609a4592825f048603247dd9331005e1eb4a2a8fa71b9a19848984b2584be0dec1578037048609a47fe90050f5a16ac7ba820703b24054746802f01121efc41d8e170f8e1ebc3d685af240601942f38fdf222206246ec82891b7e) (ReplayFast.packedGroup 6 0x4ee228cc0410a31502e339940aa7e319cca0650d3a1a64fc29e7c58d279d49ae134926a87df0ec41f75093884a424a455c4bd115543ee2dd94848caf12a432b4b55816a43ea363c6c716a92dbe3448b6ea62f0c8c98b4fc789763f1a2f2c5af0bc9448e0209122a033096480c549b8e0a128a8f8c59323e14ffe25993ff1161526623d8eee81e3196c32a827f0b9203c2a49c081203e07bc073548f8992522e7d891992099420e2099082a3d347843e387c10a0e21fc42391e889ef11a427b5131805e11a4898501ba6c24a4c247901aa913397c91a5343a5ae4d0c423548583c217442d4547782fa40baa39c4731f91454e259846d22a53c662608f18a8e33b44151546f8caa3b447cc5469890651a28f3c5e323cd51ae24d862aa8d31a1c2c9916ca83316ac7ff404380865062967c4a5259d518e3278e4ca8c3097ca37506d807241b2a2ec7150e3a365a80fc011203d516e6da8d690ce236e2a2cc65107aa1d22a2bc011002e01f2009c019002601f2a2ad3830549514ea1e8bb928a350f4a28543fa8a62ee4a1e943ea8a71d6c3b18755177d51463b78bf2a87b1dd43af943ca87f1d6c3a98bbaa87b1dac5f8543587a64e72a0ec757176140ee3a9875d176510f6017903b0879506623e9418a59f11f496754198a2e3e92607c569181d167e2cf90569d4b05847528f2ea81f14ac2ac444b8b56112a834c265050241a29ffc66d1c2e211496b53ef90060b1a41ec7cd107a211c9f753fb801e018c7258446a7df0b4490553e78bc6199ca0053e3a1b622e48c853d5a68a13629e6c58d0ce64b5c4238f411e063fca9e5c26525ce1f1c3e2887f0ffa4074245945ca6f70964140901d27f64dea9dcc67d09d9497633684b509b5169e11085a70bb53ffe04587c70f8a21fc3fe8ff59ffe183221fc0351fea04ac9ab8243087d488e07a881924b94576175915b04692d5618b80c505dd2b762ce915c95b72c6458a875d16092b665aa922315ba2b641a98ada95bb0d941ac8adca76b4ed49dc8bb10ec62f8a9dcc7610ef22f029dac7750ee61d6c5da53a580820bd410540ff81fa03fc05453978ea6296a9cac195150916a62f985a88a63151c2984a7594ea1f329c2c25f05214e0e05583d301514dd69ba920da41a31a29bac16302ce31629b5c037040e0ca4a0d8fc10bb93d560be8f54a27f11b489f5367898613b29aaca0b13fa0aec4fc5139a2724d729a3c3cb078a1c32998c05f098e395a731c4ad1cc54c462e493f4a5df490c336884727a21fe496ec0031c654b1e25b8f80827b04f40cf52c3895e398a95cc7d5220d4a160c09284a55b095c148529180924b727a4c033095e3d2291ad00d025148865238a3b06ba2a0a908c1731ea9297e52f863b14cd21762c6803123ba1434243885ca3bf12cc8ef51ed8ce612dc9a292d6a3af00cc04a51bd95223aa451e402988da00a28ddca3714860d7452d51ad891616128cac51724c5464e234819ea2cf031451f515f84b60a42798c03b02ee3cc28a7ce17108a4cda8a2c46f033d44fe2599136a25322fc4298520a1430a7426485f10cfe1962786c02d1e192bbe577835d15b94216249815ca013291c51d835114a501be0378dd10972322c8069009186101be6e8806f193218dc5fc900d186e315c6d64009801247b262bc46f014511262d585070891303e05a834928312fee0b4908497f3131c239805f00864b0a037c4b9201a374425a866500de2fec607912917f12fee03784b91ba24024645406f80de37448068c11201a42845fd406f80de374462b9009804e16348eb928a80df01bc6e8811500be131c2398e570b9216340b186652516212c42687ef111206cc80493eea143199425a91288b4b16942ec406fa14236b46e8900d08de01bc3ee8c58a24b0bc4201833aa237104482d50ed8246494a25cc4b91aa513560bb80908973428426a84b91ba211b489b8c98a097170c255904aa1cb009c17a8041009638c4035822b021e22be45792a689ab1354871c177205d34ee1378e54983319942f184b90106211c422884910621eec88d44d59ba2438c8068e5f205e4d8c26a8d3b08d211b460c4d3b9ab6350c988883710fe05ec69d871d04ba51d226ad0e326c609ac8178e5f1ba2113480684d5182211b42428d2d143609740bd8d0489ab438c9b18e5f1ba2403487284d508d230b226ad0e5224a12e42c684d5108e20c48318c2a8fb71f6c21c50e39ba2438c89f8469097243b4634513fa1c6091c2349117a0ea33d2871d00d21c6445c5fe8c5921cb11b402584b921c944ee44f87e8a22f438c63450ef9092020a871c4b9201a43bc8718c2d222e449460991298b1a4a6a892c665187d445e13685c320ba3f24255850708ce059c88b9201108e41042c68f410c6644863878586a22f01142558661227543be8068c1d08da009c8778d5b04be5152877cd43008a12ac89d8661241a21aa876d1dd18b143a68b387d7292d43968a28028a1c711b425c9136a1c31f048ab45918b2219a426d50df88da3692865c46b227d42868068c36a13302d4a0c508d864608ca842c71d0b0d41fe01c84811db941162c884daa01b411483f8053201941fe02982950532223e01c8481111d403605380392019411609e8daca01b066424091ac911f43ac03d413da1c604f20d2c7d728e504f682293cb027a39442478f45052a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc67628ef0a0f305b40b48cf29de34cac759c15f29ba533a63ec3c7287531de15190d10549088e1e382232875316e0df94f29613018c26293c495eb36e409e8ca4959f1da458b42218ece2b3a0d0c1a11ce2088457a8077205e3c7406d86d904d63944a63908721092bd6110902f06c70caca724221834239c4995836301a6036c997815b20f206fca798499093a124c2b38569201a14f42a7822115ea48ac2424af58d1a13b2110c05f044211921b1caf5030a0d8a57cd00d189604f4667436386562bd40d0813f00ee4cac17d86d90d9e0d8c7388af9055e0b2c7594af586560bec36c86cf0d4a3b141b181a108ce39c499581cb07fa06fc0e28415047605643a58aaf219a094c16b8adb07ff327c69593531b650d8e738832b02be0ffc57a836305f6531c9ba86d907fa08ec5574af582be40ba449c1df040d0ffe73881a108ce0b2c16b889303960ff40df841504a6057c9958159265e126424984a11f3213b4056902f0cb607f4136922707fe2bd40b68d8d1b2e364c8748c7c95eb314462d8c5e87ff067c0b783fe9127057c1b1902f26e90d8e0af8b088443088420841a1912639c40d082d705a60cac57a8f1d05f60b6415783628c1708443054363a65631dc75983630f2e53d2759c9c713aa272c4f08211211a0c8c35c8eb298ef1e74749489398ee16ac1958af505f6034c73881a105a63c74330932b1de2363409988929de31a34a7a4d03897a178ca304893a05e31ec61394f11b0a11bc9bf8893297d31de1958af505f639c40d082d71e3a0b6477881df082253d257ac1a10db22bd406d8b0981a639c419594e728764cbc0ad81bf27b253ca57ac2d905ae39c41958af515f3531c557d08702a90ffe63b816b1a050d8e1b18a4f06be28921b1c37706c6285a0d0c3ff0db239c419582f915ea06840e58b0883430ffc36a86cf0db20be41958e7115ea40bc9958f250d4a0abc27790df07fa105411d94f7210e515c13682cb0e962abc0d08af9190648260b58d0c834306846504af980ea31eca658c58955f2abc56d92091b2e2be46dc54f7865639c41ff86d905f2437c0df8af502a9437e57a8b09827e4034121945729e6055257cd4cb1bd52bd60e2813f0486389c7ba826b03090ffe19582fb025e0ffa231c46308be131421043ff87fe53da4aac71912aa364a56dcadb159e1db43aa8b0a959f2c6c3b98b08955f2bcc5578acf15ea2be4108875b21bd53de738832b05f63c74a7ad079265d437e57a8aaf263a3ac484650d7a1a6435c86f8d9c87ff0cac20883ff05f6034c78e8e7102b6089c9ecc49927b153ce1e48226a9e343340ad54ef885653b630b85c6a9d70f2ca1d54c7a0f206fc20881df298d08c619183dd046153a61e382252875539e1e4932ea9cb0714a71c0db027d538609782faa9bf3c8c09f54d381b6061262ec7571b2d316e0b68c5d18aa43a462d422783360552110c221044d53162be857b12dd44060cf8cce844f089c88050d7a1a630b2738c3c50656534c738831121ae006ca6254dd8afa15ec53454dba11a1ad4a6e50dd8c824fca86bd4db06560f141a6831121ba105ca698e71029a1a9417d80df200e08ec38586ab1b7a492486b91010452537c16b868325763bc2a6fc4970cb6175aa6eceb10dc1536e19583c5069a0c4435282fb21ba105c11d870b0d563d6486b82cb04460b4c778910108561244a6cc6310b8d534ea698f1ca9ab099c38e8ffea1bb06fc0e28e71a9aa0f147388499093a4372a6bc3c5069948c602e9230a9ab0cac1e282fb29a71a941a654d1a99e27642bb89d4a99f278c53785791505533631e93f2a9971c740b6850d160131ce639826104ce35e2639cc7304c6326aa64c53d1cae14aaa63c32b05f604fc36c930ea98b0f1486b81bf0336053420b805d201a008c020813ea203037c88054bb843652ea87cc6f7077a462445e825921f1530e01e91d0a98304e424080809faf016409c8fd6a3cb04e402c847b23c9460632882a4a1bb124c86e46398c7249da8a9c4b3005611ac0258fa722a6211c4228849106220ec3dd8439236601b428480f70642460428f54bf833e31ea84fc02b213e3cd2850c5f11f620a748508e8f015a196c70d862a81e3014425d80f09c73130c71c4f6ba2ae059c7b55345896e4d148f554bd8ff24464141800d22294bae26480531f6201ec03e938301fe4baaa5dc217004552e637389e0a96f1adc37154b58c7e1d6c1e086e311721cfaa59c7050e8d52c63438b7ea95f14348f1516d8cfa45b2a56c3490e1952ae23480a29c77132471d54a988fa13aa43dc58d10f644d2a53c3990e65529624192729feb3d047818ff4a94722e490250dd869a02d42b490dc867f4d94859833f1f711f5688f87d51f4d5286255933ea93f0f2420c549d82d63c320d2c1a5251550d60259152a773129c9dc433f867e1efa5acc08100fa015c8754b5796b22d5c1bb8371172d2d5e5ac8b6906ea2d5a5acc36b06de0d9c5ac4e6d8dae14743578e6ca25f1bdc897871ea2770864a1a4b9181f2062c89d86e287eb0ca418843f18792070c0cd42fd87ea0bf41f8436186e60d845c854858d763b8e771920497270d4c1b68365172550f69da8bb9a81a2ee4a1e8bbca6db016423a8039205a01f4299936d08c550fe01c847500b201fa841c5972105503639c943ea0771d7c81d53b98982) (ReplayFast.packedGroup 6 0x3ac403984fd0a3a3f8424981590792107c3a8937513b627244f189e10d6e181463e407380e6079401b8f791eda23142bd88e4961b00dc83c4b03807a0242518c5e726f50d8e1b18a1d81be023c1c880d306fe22a6195932f2132316c7d68499093a2c3a1b1c08f07220e3c1c98a1d0656489c09f8c9b21a2023c1c88393161a0f2445483630c0a180c5818a3086c743441959227027e023c1c8838f21d2537c1b18393179122a6047839106fe22a4806801118b52c36868832b244e04fc0478391071e43a4a6f8c9b06c60e4c8558c4f055e2c345e4d08518a6278a586c6050c061c546368b0396062f242be8b0c98db0fec6368c5f02c6276a627c32b011e43441b18c9b244e04fca6f90ab245618143018715189e0fec1fb8d80989f023c1c8838f0656489c09f90e929be0d8c868923318de313c581850d179148ce1c790dea4570e441c790e9072648ac6378c61189e14340b18b00a4570e441bf88a900220552913d227011d326e0478c9b244f072c8554c9b86c62bf4047838f07220cac09f8c9b21d300cc0484cf78f3e1a52067c02d019d0d8e047832b21d2072c1b18ced85ea04fa1b1c08f07260e441c78a1d21d2072c8688afd2526489c0998ced13c6276c919836299db059c0b58ced04ca33da50eca25139215f450e52278396023c80683f707220dfc4548011044d029e1e483c7014d22a61fb88a916b1477623580a2a1d342ac04750df84863ac286ec40d1d25434604783910726153c6eb50cd825235aa855c391178f0e4c6eb4a31978e28c2853c49d004542165378a89086a29921f8c3c907e2403420f5079847a224a7bcc03700e6429a76dcedb13da0eec5234edb95062a045238a850d6a1d4c8974afd811e0e4c1c7837f07224ec457e8eb38792056257ecafd28753ac601b8f7500f939c62538eda95fb023c1c7832b15fa102417a81df261e04fa57ec08f07260e3c1c8832b15fa39c2587c05d161d39c6316830b1606375e75994d095fb375c047838f07220cac57e837f01c2421c09f81bf02a9375e047838f15fa00dc4494c7d93c6273c4f283bd225d2c3e1858b0e98a731940b18c529797124424f8632961f468405540cf82d646d485580ce95fb07d40478393071e18b4185832b05b22c0c57e86db01c208f409f85491f922c3c0d084fd0a392c3e9d1862d0c6613a42f8929695fb023c1c7839106560e4c316830b05b22c0c57e94d09607072c3cf841e95fb023c1c9838f0c5a0b64185832b15fa107c3cf8eb295fb023c1c981cb1d6528c65878afd0aee2c0a0d0c4912975023e19581a1011e0c2c20b8a31025e3b125c8c8e1119a0ae44644a31972228c42be8bca97b70eec1a14bcb86560684047830b082e072c5418a310af22e469958a6f06560684047830b082e072c9958a690af628c21e1c3c3260d28c619581a1011e0c2c20b81c52656275419581a1011e0c2c20b81c5039628c42bb89d894632e440d0808f1ce20cac1858417083207140e5932b13c61e044ec8adb14612e4619581a1011e0c2c20b86cf29c12d4e24b92d295f72bec35c8b0695b7275435c89e0814f014c0534a31939e27844f28a2d8eba375a500c9e313ca1d4c4f049ff8562271a2aac6b90d7e2c6a258c8bb21b508d67588323042208d21b1c6051b6909e6158860a81330c8c917408fa8760f240d08e71011e1254250815902ba071478e836300221b64a698a31210e09e4a2b848308f6363c6bb8dd11aa637747bc93cc811f50ec1e48c7d034239c404c849302b205740e2917d01b606142478017015e12bc0478a00813331f4a7581a1265602640e2917d1e3a0d8c20e86a90d4e1b3c01b89ff0f42534c5188555090611ec72f85db0d22197c6bb8d8f1ba2354c6ee84b12799155601b8554940335dc6c78ce11bba1c74131828116a527fe0d08c7d01320d8c06d81c51e3a1b649958f23006e10743cf854f29a628b45188dad140e280421a89fe946307bc04a4a2d84563d9c6d68d77145a0ae453682810a1a32c2516ca31145610d451645558aaa01f402c8dfa8133068456d8099155f072c9f64099972239c4a1d83c902b212640aa801706564cbc17d86d90d9e1a9c99580bd0ad248ac0088ec5179606846c78bdb299202645578ef120f2481c2ec5079a46627844ec89e30ed236ca778c09304f9375e3708c739172436a04cc1ef013218cc6394bdb86560bec367932b0aa92e4663e8e7128760f240ac832b265e0bec36c86cf0d4e1acc7628bcb29d6068429e8bdb0bf618cc0f78b91083a04fc903847b0bbe276c4e589e5138e277410890dc97230f241d7819d039627844ec89d7138a278c4e3876906462e425edce7128760f24195932f1d8a2f2c0d0932b1bae2f6c09f4dd786564cbc17d86d902aa004403b809304fa2aba5edc1cb29a12b6e63e8e7128760f240ac849902aa005c057832b265e0bec36c86cf265602f42b4922b00223b145e594eb0342196c3158bdb0396100456d80931b2e09f4639cc7313912f6e20e87a10a9e14e42c9845f1b5a2f6c4168ef11a5a356c6eb925b23b93bc6a658d24979750ec1e48c7d29d60684738815f1796072c20e879f265e05540ac8539002e1264250854f0b2602bc32d845f20f22f6e6b08d8d1b1234f46ca93ff19952f2e0af943b079239c49978ef0978f2f1c2bc857b17952f1e5e3857d17b5)) (q (ReplayFast.packedGroup 6 0x4fa508c4830cad280e2a385410f551f9e02487e693ff5034a298bc293db070c0544897912e3cd24e2cb3916921d643b5877117c522ce23b9330809b3cd47088e2e801321e44418881100a385c14388ab1c6a0b1c97183b70012013437c928690e716742dac87310c616d2456ce2d1e0a4a82454c8e7111b1d7c47148219c26485a40ec243298106060c08e6e902b09fc3f3ce17242d0eee25b90688687009c9e84279947e0d4452742318fae47aa070c3d702121d2c356852a814f0efc07a87b48133162c2c78d3e811f023c1c880a7065601cc09f80e101322f1a039c08f013201cc29990aa80e701cc0fb808f037e067404c8343071e0e441bf8393069e08c44f189e1139e271c4eb89c513921ad419180f907761b9413c889b13961ed4a74821313b908c61188a470af6293a118c23113da15ec4fa423187761f9c53c86f717b6207c44f823115022a0c50283230d6a1b92118c3bb0fce280c53b8a790646034e3b486e6814f04e40478391072602640698073014e08040fb807c844f096412f8c6e814f023c05383fb07220dfc00b8053044d034e2a48dd6814f023c1c8838f1606029c17a9374814f0cac04780d307220dfc1188549014e515c62d81548c7f272c4ff89c88b9f10bc215851c8443173c58382211609173e2e78b1b0eda2c52118c08f071e0e4487482308b9f1dcc56742318656023c039820101a602641a1839104620f1c11b841f16b2119c2408af513c227643b989de8463023c069806501320d0c1c78391072608c2053d00d014e107a118c9cb138e278c56d89e113b2272415882110ed208c22aac2371dfe1a3c34a84c10cbd0d8e3868f568133034c04c81cb011e0e441bf832b143a04fc2a7836287e3059c0b58e98877b1d4c508436387e2515c0aa40df9136037a11bc3c705a6107a06fc3230dc902660698555013215f4446878d011e0fec3a8854506860e3c1bf834f2876083c1b18065046e180c2e780df166a2e8498b83231d7d037e1de86b517ae037c8c78bcd103a53a445e8f1f17110ef637b871f225e22cc1de889f17ae4c5c5a245cf857e0ad45a08b45166a2cb435a94e921f218ec59f4237964e2dd45b98b5d262e0c8c37986b5077a226c451889d11761fd4434873b046e199c38f4363811e072c1958cec81bf0ef431d918f1042462204cc08f0a8a01cc1c9809901be07dc5a140df811e0d3c1c985450ea202641bf8ba30f1a2f6440a889b06864c745ea4099911a1e34047875106860e3c1bf839301322d7c5d48bab01a6173c59b40d383ee01ca04cc88d0f1a023c1fd81cb06860e4c04c8bf30d7250ec1a1808f07262fcc1c78b8500e60cac10780d303ee04fc5a68065057e3ad2069c08f072626ac1c78b850656037c069836314f90266446808f07f61d441a783bd0df622a444d80990e7622f440e918e81330d0c04783930c7e18ec4568099171a53a45f548ad811e0e4c1958a8f29d2382c59948a9903622a2446c5550f1a1e7c2a28343011e0dfc1c9834f115a223444d881b156615f45f888a9174d2ace5e9918f173d22b65f6857d179d2236047854507261e7c44687510dc1223635c86b517a11556047834f07221d443cf839306fe0e3c1a185450f1a2afc2aa8b1516322c5c40a889b15bd1556047834f07260dfc1c8838f068615143a8879f0f1a2afc2aa8ac715922b2c35a86f7077a223444d88bb0e763c7c31d8abb29d22b0a446c6e1158d1556446808f069e0e4c1bf8391071e0d0c2a287510f3e1e3455f88ad16362c0458f85551f521bec1de88bb04961cec56b863b29d22c4a456c6f70c061c7c2aa86b515fd2236047834f07260dfc1c8838f068615143a8879f0f1a2afc45988b5113e22344568ab315724c5c1258ad529d22ada55cc08f0ea215141a1839107262c6c04c8b00956f0afc98b860316222c7431d867695672b1c98b8ac8915b22b445d832b011e0d3c1c9837f07220e3c1a185450ea20fec3cf878d157e2adc5598acb15520ef48c48e0b0c762b0a55bcab7163e382c1de86fb0e7618ec5894ab3915a22ec047834f07260dfc1c8838f068615143a8879f0f1a2afc5708ab915fa0ef48c494e90c762aca570c8ad11760cac047834f07260dfc1c8838f068615143a883fb0f3e1e3455f8e0b15c22c4458e83bd0c764622570c8b3113e2b7e35a86e0957f2afc5708ae515ce2b7c57186030de61554751871e95fb092c55545cf857e0c8c04c889b114621c43fa888d15fa2e1ca748ba5042618ec2e782370cf211b42a78b9c95fb0afc108908c94fb092c5c748a9811e0d3c8c748159036463a1b1c3c7044646821a1c08f06fe0e441a180d301be22a21a1c0730aa6023c195834306c604fa1fbc3cb0f0e107a1b1c20103ee2d641fd8e9286874374047407386c6152c1b180e1011e0e3c1c8837f065601cc20483f7027e40341219087044d01ce1b180e10a0e2bf4047838f07220dfc1c9834f0656043c5818073027e1514299819d037e10341738b0d0686293c4fa8a7907761f9e07c818b0fd21f9c429881d0a3e1a7c5ed43438af629ec4f68a1f14e6291c54086b70c0a0eec07c86f71db60d0ca75881f041e209440a85b106461674502821d14f92c364ed89c913c627844ec86050ed234cc0678ca680e7023c1c8838f06c62c0c07086db06fe0e4c1a7832b161a53ac09c85450a92) (ReplayFast.packedGroup 6 0x27b28a7c6d30a3937fe218842d0c9e37fa897c2131d6944a689489ab0eca2632894c7710eb2263a880c3252721269e4d48759134d33b6676828f050632e231ad38f0c6943e63b588e2a1bf070c0ab50dda95a4a72868c64d0bad39661838e58a19f10c421689911dce246264dc49f0862125c2168c9aa1931bf47ab4ac386262b0a862c49f092e313c19782370cbd358e6b1825718fd42ee242854f00f118d601080150c6942ae2a98078a1434e3c101509d9b6e0a3c6675099885636b2845d0eb1fdd4216864865aa0f3127c24e8333268e106a7f0cfe111c126864d0898b131a1d9c4c449a19342268c3b989a693431db43b489a0a0d304bc0765029a0521d8c3b789aaa05326943ac89a29fc3238c3b388e49fbf095c017828121393f4e25d86989f5f0cbc5d34fa98042005400d801f1ed93de633693d085a3385c41d82d08bbf08742ef463b91be18ec4734f478daa0822782c491002a025404990f725d13c0640c88a69dfb234c4728369119d3bd623484bb005e10e490191b1105e0ad48fc433f88d212ec19f91ae906f127c2488271106d08e619182389dc708ac08780789db710ac2168ec7a1ae4f8275fc66d1bd93aee36885c689ab00d426a41fb83d207ec0114eb781ee0c9476386e295df0c2477e4ae595de0d441b48ae4957b2af47ef8ac09d631d043864ea39c6e42ea74cc01f216d384625386871c2122be02082f504ee05fc4574e9180b211ec8604e738e8a44aa71bc0bd2539384e0c693fc9c2316649b34bed806e30da1eecbed02d20f726b6cb831d1e1952699c041007a170c2d58d329a3b324c68e8ff91b4934ce64c8dad1ff23492677cbfd185a3fe46094ced9ada0a046694ca7a20232fa509ca2113ee0ae45094c9b8616176c7684c7d86161d0c2ec4c6f9e063d042c5871529224072636c61f0f1e1cca5a5c3351695316e2ce884298a70f240dd841698a303145d04c4f865e0b6477f48698c0a1af499288a3113a21b443485b10d3a4892626c2c304660c041f94bf187b61984161935497db33bc1ee816d18992fae381873497cb2c4c65b43dd87ba2e060b38b8087bb33bc631423987ba08e22eec0550bb92f761928ec717b92f8e1e483c701592f7635c86e497b703d41da87b4974f0f1c167841e85d71b04175915b174d2f6610a94cc97af1e4c5674bd581ee45ea5e9c7951d792f463128fae979f165c7494bcd806a524a5e4c32f05aa10625e3c1c51ea52ed619782d5082d2ebe193838f082d2eae08a924e97530c7c1f98ebb296d2e9e1589314974b484c0454ba38d761d747714857a17a1192291c6cd159d0c0e18188570a452e3e18b8b8e815f433c0574ba1862e20aa5cfc0c7018623ba5cec6c522b92c1658286a5159d029e10a80a6971f1aec748481981ea20625c6c327071e10622dbc7670bfe4c7c75b88a310da14342db4b89823e023a5c3c22506212e0e32a82250cb518be25585c30c5d2e060b1816918a1169e2d385db0862008a5bac3b304220c6c8624b398ce61c542c58b3896cf11f425291c48d33099414090690bce000c000824d1c264a822d9c5b30d3216da593c1390b2a120c0408b271ca62dac5b38fc120da120c09c8081164e2d9c24181390b2a407c2778b5f164e07540e780811ca60b647e08f4702ea412420c86ad0d4a1e749624b27890604e40408b27006e47325b9c0391f492dae01b8fd6964f0644a0d4b1f964e2c7a5b3c59506160c347a78b670a561aa427c8ef496cf155c780855c96bf126424984e88463162c118902096bb067c5acc68b08ce4cd25a6c72b05ea09dc9524b4b84322b1a5a4c02f24e92d160ec9000968712dc7e94b399ce62ce25a0cbdd17be1dac5d74b3f8c9a1e9259cd2751e1647aa59bcbe317ca1dac5da4b3586120c140cd4b338656538a596c335066e1572309c6130c46128a593cb2716d21d4c5b34b278ebe1d645c04b1f970a2dac3b58b82906f20dc3184b1d906e09dc5e54b1b84ee4e9258cc31929092c5e39087271ead20de392872d1ead20d641a87fd106e21fc0b6871d0b0a2c562458606962719cc25b93d48d3f12cc23691348d370404a6446978d3e226c37186970d3644a439d469f91762fbc39d869f0a412c461d99176961f12942214b0da1f6422c35846d9896e453c04f40138486437c009808104061b6478e48218bc612dc12f828f112a000c000882122212c2e02484b7005611bc99e45eb88de20ec2f54b058f0e1d22581c39508352c06280846495e311f47e44aed89ca2a02574cb0115da2bc43ae8ae896032c0458e8765160d2c063af877716152bfe4ef82c113a1220e017888295fb129c71b42ab860a0aaa57ac0630baa395a455d4432511220e84a91f480130a1c3398879110221fc0048883100a212c45582c70eca4a2a573c05908f6389a571c5e704ba2d2a570c4c10d16129c71c829d2316428256fc25725ba4a2256dc53308c92b5e4e389df0586274256ac3b51c562b0a0d4c1a922ed213e35c9267109e1b8a567c3330ddd2b2e1e58f9895930f4c8144ac787a65052561c6c106d20baa3f0c6c70fc245ea55fc39f1d3d047607b811c95731e041c98418956f1b3c97b410b8216483a559d21d011d1f7e16a92e8823703dc27980c50a421f7c08d421b843637ba53ec71d28e929e625a866926d129de283844a949f11ac93b4a1d81ba))) (q (q (ReplayFast.packedGroup 6 0x119c47b8363189e23f21b1c63501c223c41759099093e12741f589430d9a1a8c1b148fd81c223c401080151dfe0b5c10348f781c223c417588f705ce119c31a90990042005436683eb189e082247bcacf01c123ce1088213125d23c607088f111e523d617588e691e3072447848f391e60bac47a83cb078a0c0c1fc89490d9e250c1ae8d8e91eb23d44798333083245ec47988f70722428247bc8f311ea23dc74983aa91ef1afc85048f59bc20bac47a88f907fa23cc58288f3085a23d424f849711ee0b2c32c8e9500420b5448448f9934a1db44c748f791e63a4c85048f591e6008400a863505ae0b6410340e181c2234a479c0e111a6378447187690042005400d801f1eda37843b4880702be23c624e801f21bd216610a88cc900f3ea40e488c48d7f0f14193837f08310bae17588e51bc21d4c47146a3864e0f141bf841a8607127c24e83c506c50bae39c8de106060bac35185430d7e03a44038941213210b429b854d0aa226044b488fd086a0c5c4cb938f1d2a247408d899c81d3150c07448079bc21d5417586a30a861afc84c842d127a14dc2a6855112fe259447c8b9f062e4e3c74a891b1336046e033844f02351afe4bb875512e91a8e35187550eae2622351c9a30ec22632175cde10d460bac2a9854d0a8e23f429d898d1d2625dc4c0894101ee031418b8e0d10b2163c62042eb8c6a1a8c17589688d4718d418187391bc21d5c35189850a8603a42a88635127615342a18015003e03b42a1897111ee03144b0842d0a6e25f435f90cf089e345235fc015003608ac03f8e8a8d4737843ab8015003e1a8c2a9854d0a8e23d4749896f127203b40628d248d4737843ab83030d461afc403852312dd201e18187390a8603a42a885430a6e25b400a801f01da18d42188021085a201c48b82d91dce25cc2278d15041624dc48081c925d1201e010801520011afe4af854312b51a8e3798de10eae0c0c84c84350d46257a074c49f093a005400f85510d9e3d5c38683c506fe46340748ab68d47426421a85070d7a18d46f0842b002a007c2a88e930a6e23c449a80ed12ba031427986bf0d4616b438c8f97163a341235fc317213210d43d987e5264231445ea8921069e06748c743038e72038484c8de112ae253c3aa854312a6253431a854d12a210d44a540e1a13237841ed80e10e721d644a789a7205215342a1863512d225dc21a899681c3038447242eb9d26265c84c8021002a10d44bb86cd1d960822106c21306a22e72070cde10ee22564070820d225226aca2c86a51d96243a106c0e112b242642a182eb100e15346ff83eb0a6e1944a2c922d0d4a1bc438485511d96083448583b50d7e245c4b988f3060625b235fc4351232264447b897d06070c6c10980f7089e0c0a106c91512b62584478895d128a258c18d82130d7e03dc27983b10419201e1758de10ede42645cf925a85d737843b78431085e10b49c786cb1d2a154431a902912ea246c47c899b0a6e39fc35f831b042625fc4a380f707620d5c3da88071dda3a4c49e40e192b2378484c82eb01c2150c48689112052153431a83ea922337843b79099093e125c2168537245a43e437885510a9a244474a86350cb1244631b891112ca24544ad896112ba193435f84f315ba258a488c927086a24b448c88f7122225f2493c929122e23cc4b68911856e019c07b8b74921b42649c7854d07d643e43528eca87d725ac4cc843512f103866f08771213210c42169129125603841d9897b07d64e3c7498ecb1dce261449c86cd130e0c4c4b78215086a257c2a988f501ee49ba1f5cde1121e26aa175c9591bc21dc417589ab125624341f5890f921e261431ad2330c69243e2d580211213005485143eb876637843b89099086210b49c78e931d963b9c4c289390d9a261c189896f042a10d44af8553122223d2175c95907b64264218842d07d61534927825306da18d45e5854305d63a4c7738551121e18146c983a51262249c4848963126a23c410a831301ea2b52487c971125a243c4c8893b11ee0ecc10a83131223461c07a8e2a85d70fac927825312b218d45e5836d0a9a0f6c84c85511d26150c48886051b260e941758931886a20444bc42eb86da2454493893506360baa488c971121e23dc49d81a30fc10fae4ac8de10ede10c42179029126224442a183b312ea49d44c9938f0d96246c2a88e7f0636084415b88f9128e068c1ab8bdb07d549d66f0876f213210d492dc54d12c9493e4ac854d11aa150c84c88cb11ae10d446e92338c36484a485c90f086a242a053c31d086210b45ed80a70422237c77388c8a4570e2c6de50f987ae1d2a5cfc993086a25d24acd0f91bc124de5cf8937018223ca4a7d12912b2255c3ab894ea44f1b2486449ab9356268c3bc898c93571dbc3b8898893171b5486448879316221a4d3c9a70ed61d7c4d5521d893a007c408815aa42710c42159212a143008400a90a10415262e90e898f0ebe262a90ec7770eca26a2909c6cb0b8d483e36486fd0e5d47d636685ce844f089c9578d6a9e8f008400a86d11e8d39061c98e40a39b127c24b8c6b878e31aa8d0c17702f2106c97c83c52671463e16b841c8fc303d43f0517b872a127400f838102b54576248849728be153427550d1886210b4868515b886210ac01080150b8e0bdc1014ec7a0863b1a4f6c01b092e) (ReplayFast.packedGroup 6 0x125c00f865511be1e1c3c68df911c63db49f9886305fe227406948b98c76238240dc497003604740d58b4b015208643fa82a319360a9a320c8e501820474486463d91ba17fc4704605a80a48120d5c11d092e127c0d5865b0bbe239447388cd11c2237c3aa8f1f117e21d444f932911ba2494471920503ee233a0d5c11d11ca03040d58787119a2384471863d093e10c424b842d0c0918f635a80c10ea2416446885df11be1b8444d88712652237412581f31195177e218842d0bbd1816773865883572334469811d11c20aec24b87f5093e03a432c88df0c7a35ea08ec8e5018204742c981aa889f0c2493043b387f609f20d5c491023a125c27484830356190408e80c10d0e1fd40608751086210b477388df11a6230c197879d0f1609241d988e311ce086419286e30de6113c46641ab8922047424b84e90042005400d801f103603041ed811d0d0e0ecc218842d1dce06ac46781f703de18120d5c0c10ea20c4c5618809113a06aa320c491023a125c2748021002a006c00f89151ed90c6618c92412409113e45c8640876710c421586b30d6a1af42e3899483571b8c471411d835604741d987390182008400a801b003e113c3d2881b9eda151c489444f8766047446983b7035624c4461842b085a121403280c10ea21fd424f84910f3614d42a088e311b2235c35a931f1d6e226c06288bb119e46240f781f70c6e18cc34841ab886210b477380150036235476d807b11be10bc00d8497085a1a6c46c844f1b8504761d986f301821d44218842d1dce008400a801b003e1e743cf811d1db601ec46f88e31eda1ad4370889b11760f0c32088c71696233208ec0c10f3e1e7419783b30de61d44218842d1dce1fd42158021002a006c00f84851262019446f88e31eda230c19280d31136229445d87b10786190446388cd079244ec46c811d21b606740d588d1082e0e0c46246418c8246721d9c0c11256242c06087f5125e239c3c187891dae24b449888d301821d442158021002a006c00f842d11aa238c7b688cd063e1ad40d381ad07663ba437188c7118a0f7c44d881b02864c344684931885610b4498492d8042005400d801f125924c603b8484925f242c47380c10f063b5c47188d3119a2c441b68369119607bc467490b8fea125c00d80ab0432242c473492d91a63db40d788c292571e2c4734929a8aa0a9a302c0e10ea2239446f88e311ba234c46586b5063e18142ce86e3248e16c2493c491092e10b423384eb21a5249624f8491086210ac36581f329b1243e215842d121d24862cc945e923b0dcc75347f58fea2394060891b123a247e4868eda923b090c3fa491b8d1a245e1218eda8feb239406087f511c6228c76d868d22b9228e00a801b11451fd647287f50182232415786df0d6a24643d587a30b26245c76d80651d69246646482af086210b4341868d0bae3b6c46f8065225d1fd606089190fea238a48cc01500361e748ae8edb114742ac03e47f581821d4446482af0d6a4c8c44d88a311761fd448c82d70596238446682111e3e3ad447380650f1a517c76d49199192008400a842d211a081c10782131d1e237a48bc431085a084410988cd1c02237a48ac549122715dc46b49119b7a1e8a487c485121b164ca2f490b87aa4602484c02b24a924161e58ab888c701642314901894e52c21b0c36d06c10d8e3b1836291fb00bc21d43c38eae0f0a47cc3a117a50fde19983f691ef130c7cd48f3898245b2478c03b27f123b63cc94a690bb1b245eb483788fe2dca3edc78d15951d262628af485530f2c15440c18e1e0302351c4691a0d18d60138fc68bcb178c2f2459180621f6a2aac02d289111062598fb886c71984a28431582c62172181c4b50b2101be0ce806e85d71094a0b423782d24fa2114c6d7088103a6218842d1dcd037e47280c19bc203a40608021002a006c00f88e30ed23db2060c0c10a9e0bac47380e101be23c40608c4f09ca10ac00a801b085a3a5a060c0c101bf37840748fe0818303a407088f105d6426424f8431085a030419782d9189e3b9c5d3841f1352267c49983c9078a0c0c35a82151226252406f83eb0db6250c18c92230629037e16c832f0b821552060c0e901c223c447a88c911aa43441e590990042006c06083310a7208dc77f8229055e0c4407e88e30d6a1514479836317de037a1b1ceb508d623644638ee511ad030686888e30d6a0c8c1b182110c6a3bfc20e83271186468c37282b1113a20241a788cf11962e841ca80c1118918d615791a311850d8e35a8363055e0b4c476892f0426468a1b1ceff083a0c9c1a783631d5624921b1ceff060e0f2c8c043158a8a23fa11ad10100ce08d2074d09906c6150c074811b8c6a153429140e986c6150c070833311e20bac84c80e920f2106c1e58f570d9615341f540e986c615341b1854301c20bac84c842d0d4603a453383eb12f2250c9c78e950a6e154448f899f130623fc18a811a8d4723c4070836306660fdc84c88370a86484c291c8dd11aa10d446b436381c2148c6f083630d463a4c49c876d12791a8e17388f101c20ccc6f082eb06c623e41e586a3298a241458190a08d471db42bb897486c7038447882eb06c61a8c4c78a670a8e15dc4bc46a386663bfc62788d5079610ac00a801b085a154c03c8acf090a1a94342874886c7038419988f10c6a)) (q (ReplayFast.packedGroup 6 0xb2c17f808c86030b2c08c808d0732107417fc79911b50b561cc849d078a0f2499c42cb86de0b541658119011a0c5c97986d30b9e0bfc3c9830111c602fc46188cf11a2232c192835917450c06046839927410bfe36985cf093a37848d0875d0666238a16ac08d01be0b52165c08d01be0b2c16ac8d70553037415442cb811a04641cc838106de0b2c6f0876111c10b2e046839902320e041b780df0f260b5416588d71186238447188cd25e60c94a5a86bb119d0b56046839902320e0418082d506de10c42178395175e3d1c358870305fd0b561cc87df05aa2ed41cacb1707650e063cb918e86df02341cc80df11ce1e0437e903311ad0c062488e6106010bfe4708761119e234463982fe862f037c46b430181be023446b82a98da6173a08cc2a9037607140ce808d0732057c06f88d7100e230c46388e125e61b4c2e780f5119e02fc18b81190fca229c17f87510ec240cc37e88e685ff02346f092050f26238a154c08d0732037c3cb88d720664bcc38188cf1d7a234446583591b1d06a60468799073207244768f05030903a6218842d0b4e175a06fc0df011a10c40108015085e006c00f80e91bc206a437e82a905fe3db418088e10ee61ac436488e2860318dc04686fd086210bc32686b111be1b4436486d511ba238c4678f2b1026464217fc08d1cd606a60748de1011a239c17f88e10eb606a217fc08d086210ac17f86d129d90bfe28380e905fe236c84c80df045610ac00a801b085a148c27290ba8237046c84c42ff9bc202343ae81a990ba238a074c0df011a008400a801b003e1e5c3c087990f2623844738f6d11c60c8c35c94b5145a233446883c72895037e283808d086210ac46480df0552177c47380e911c218ec0d487510f26238c35c86e1113621c445d82ff11ba1b4458b85c685ff177c46f808d0552239c6f883010e7d06a60468de10eb63b4c47140e9811a0aa447382d90f2e3f740748de12132238c291875d11b6139434940df91920234218842d03523b9c3cb8fdd218a378447182ff01be432217fc8e716a61d7476f89ed11b506a62d391cd011a1e048b740e98c2e1a3a06fc08d0daa1b4401080151d9a0e5c10540c1a8164fc46be408d81d2005400d808d00f201f42a488d711ca15dc074808d002a006c03c807d0a9e236a046c0df072a030404680e90fea008400a801b092e007c46488e5078223346ff88df03521e6c3c1879d24263db447388d311ba0c6c98488bf10ea3cac31b82ff06de0d5c30188c485ff4c2445e88090af623142bb88d723ea02fc072882b119d06a604688e5072a008400a801b003e238c1c088d305fe23140d4857b1ed906a61b7878911ce0edc2be81a911ae151446142ff81d223241ca808d11ca0e0446988e305fe127a301c8d1028602a4153449f91b61e2447387510d6a0c8c1e1c6e3113622ec98442ff81d223240608395011a23941e088cd0702234c15e88cb0fea162479b87a5078648ac2c488d311c623441d8857722ee0bfc88288d7033a24b41838a1c87870d3c1ab8dbd11a10e063a888e311ca1ad407488c906461b8c44d88bb011a1fd401080150036007c3c5879f11ce3db41e188c721b623441c088cb093e0ddc1a78373118a314c19388ce893f3aac2bb857b119e235c97988c48703124400a838087831d4415b88d30f161e7447388e307820c8c35a86e3113622ec98343818702050c7784395811a037c3438eda81c315b440b40c1811a03a43fa8431085610b446488e501823b6c34085d711be084c0708d711ad2308c23588d509ca234c060875129b6238c3c1855311ce24b43e440e181d2232446f821311ca03043a8808d0f3a536c471408d872a3b6c04680e101d2005400d807d00f2228c3674395811a2434070408d811a0e541bf801f093a0e440ad4395811a0c9c3fa849f0c0624841ca46039e1223d224fc08d064e1fd420e8417061a023c31e439581d2023476d8015003601e4092808e823b00bc873408d81d2023401080150411023647280c1011a180c07481ab002a006c48f8079066204743fa8395082e0f1c5c84395872a127a301c0e9002a006c48f8079023a1244049813326ea231208ec42b002a006c21689211d8d02362d580e90fea12442158015085a047424f8253011a024c3208d690c06243477487ac8c831fd463a408d823a03a424f815f04a616ac3fa849108564b5463a8d69002a006c017808d0f8620cc47e846700fa249a24fc49f092218c48ad4603a43a23d208ec11d0fea190447a8603243919063fa8d610c7a190447288cf06ea2312367c54f0f5519063fa8d61085a3bf45e3830b239a35fc7478bc7079622e231ec0e90922005400d849700f2243c2758eda8c0737840708efb1341169e24f80150036125c00f842d1706169c32a41ab9192238416188d2823b239407480c1121a228c76d40e9823a2394074860301d2239408e81aa8c0707cc31e42ff8036125c49441ab91c2180c46540e991ca03043a8811d01d224940f981f711c6232c48e88ce81d3239440d81ab01d203043a88431085e230c46988dd11be0c7435e8df910de218c43687b3113a22d456194b7119e238c36781ef0d62232c37892248357127c08e84910c5619040d582190fea10ac17f9379025235ac6dd94211b4d0bfe472811d11ba03a435e86370182127c01080150036) (q (ReplayFast.packedGroup 6 0x3782010c543023500562839099002a006c0108551014e148a010c0150036008429b80c3014e141c18b801f2132378446e83eb086a1d7c4b340c3803e0234217842d0dfa3b82053c317003e3784446808d0da206a2010c0150a0e024c00f801b0236156a00ac3170036153429a854f002a0c7418f88fa802b023400a80210da22372010c3170126007c6f0808d086210ac010875f29da2652010c08d2192029c4cc40158d860c5c049801b011a037c00a80c7018a23a447d88f90dca23ac44e88091bed005606f80bf0b56024c00d808d004200540d5893f11f6030c48388f9073e3b0c194820683570c5c00f8de10ebe0aa400f8de1062e1d7c0d542a9811a23bc4c588fe8357007c04680c311ce231446786fd157d037e04680df11c606ac19290c88357007c6f083170ebe239a08cc39d1d79037e47186c3062e024c00f8de100360234372889d114a20243d88df705da0d3c1f1836701be240c47c892281bf024c00f808d17aa3af447540a78126023421894ee8127007c6f080df011a234c47080930eea489c4714093803e378406f88d311c21d8c473401f80360234218842f0ea21e543bf8317003e172408c831f03561b5405388e111ce18ec1db809307da1ac437887030e76234445f8353113e232ca5b82fc812720a444f831701260462053c1ab062e023400d879501be029a0d5c01b011a1dfc4738119003e172418b801b011a1dfc3ca8751076e06ac1ca83c10df62384467863b0c0906ae08c87510356233ca518317076e046418f801f0b92006c046877f0f2a1d44470863b11a21cec90291090d3a226c1b288711196172c32e885883570c5c1db81190ea2233c18f83512211046600d808d0f22238a074c6d50d61029e0d581ef0729024e18f87510dcd007e00d808d0efe1e5407488de8037023400a84910232025404983a101be10bc21688d30552006c30f8c6d0602238c3a8877d003e233c24f92050e06050c32e889b1676231c4668bef11ae499c05388d9118614f46fd401f82320aa400d808d09220054049809506021df447380df11a60e8463688e30ea2187c36a917d07661cd446188d70de20c6498f401b8042007c00a801b1eda124404a8093011a517c16588cf22fa07bc03c8eda8597037c46988e10ef2378404680150922025404983a105fe0b2c36482d485ff023400a8491012a024c1d083c106a20dbc6c642d581be234c0468431085e358435883510e062342154c4911ca20466046811905aa1b2417f8de10f1e517c48b82a885fb07f446e42a9885e023416a86c905fe378421882af0f1e517c6648b170ef6239c06f88d311c21ac437883b70e06234415488cf065a008400f801500363db439e88c11d3622fc3f988c905c60c6c70183f30466231c496820f158d0b56010801f002a006c7b680df11a60abc04684310856238c3bb8de10596233c36a90c90f521a242e388dd12361adc48c42cb81be234c471831f0eee48144538e9b1c06219446388d1028623140d6836705f90aa61a888651b1a364c41386652601046606f88d305963784154945f023202341c083a105aa35846c688e106df19cc58b8d9285ab023408c83810596378415482d5033a0dbc58b83c1011a0e84468870302862fac5e888c70d9223741da8ba911c50f0604688d111c2197415d88cc86df0b2c6f0808d06a20dbc58b82a9011a04641c083a10e6a1bf447082cb011a04641c0835105aa067447388cf21b645f40f788bf1182230c46487f31d360c74626438185963784154808d086210bc1ca8cc9162e0f0436a8beb07010f0615482cb1bc2023458b8021002a0f04909820a8783037c6f0808d004200543d490c90da2082a154c2cb1bc20b5408c808d086210b43c7877d062e0f04773849d01be0234217801b092e127c0a181d505521a6c47188c711ae106c46c449f91c6239c46893e3119d127606f808d22fa07540fb81430042005400d801f1eda238c47388d111ba1adc51643c187820234218842b0042005424e86d529da081a24ec3c100420054101441b863e213a1e0c08d02320e8475643b381ca173a18cc3b725fe226a165c0df0632234c16588da8633023436482fe86030e8475e42d586320b5417fc2ff11b50b560468431085e37846648319011a10c421782d50e061ac216acde105aa0234180878f11c50c06180831707020e5646582c111c10e066b088cb06a62342180cde1011a2c5c13e42d58632023416a8de106020c6416a8de1070202341ca88cb06320b546f080df0dbe02348648ead0f510e561ca8c611ac22c5c1338d38872b095c6318b1704c6356a16ac6df05a90e06046811901be24b4154917d11b6234c3a8831f034e235c467922f118e22740a1880911a20d449894319811a1b2418c88e311b6378406f877711a50c6608c831906df0234192c6d5119d0c660468729030a1b2447180bf0ea21acc18c431781be234a16ac0df011a432444341198232008400f801500363db416a82ff1bc20234180c431085e332217fc0df11a602343b281a885ab037c469808d0e521b246f082cb8eee238a08cc08d093a3a6206fc11901be0234218842f11ae1b4c358849d003e3dc20d4d0c911cd046604680150036125c00f839902320c0417f82cb11da06a478282d5231a492420d80ed065e01e42a093591db50b2e16588da85ff) (ReplayFast.packedGroup 6 0xee413582af1aa608340d9858d0c6e12cc0368f2702be00a434f913508ce1b843718c268053179c6a980510b1a12cc2128847108a21247a087f92232385c41d87bb0ac2447c0c380290e3a09743718bfb1fea119c0c44029a2b21b846828029184d01b602884b3084a133486b91350db2211c4228849030e20c488c883b0f7615840368c2d22b21b02036c58d23be01b48ac8c128773354c10681b30b1a4d146bb41b39aa606cc13583b9201a4d8c66791df09aa32c2218c01900aa088c10143b9a6c60abc2c686370966133486b8485226a211c4228849106220ec3dd83b9199e01b460443b984d613247288feb053a12540238a2b1436114c12585c9148a196432f8683102106ce6a9858d041a12cc1dc84ad0366119c2368e050b5610c437192810ae23582218d281184506ce25684b3084a44d44238431223235dc4238f030b1a19cc9e6825922c215d40d992d5199515c613a91d6886312cc89a84ad0c6e35dc25993cd07861e1a1dcc3b908ce11a421886b5199d10c626690d6877308346a984311b5a1334a4483b9197d10c625991350c6e10c46b48c2d078719cc1e14431896644d42c685fb08620ee621284b3226a211c88c85630aca179c422883b0ff23c0c2c68673279a38b48b082590b5e15c47898003000246dc126845307724c3462d881e836721343f7884b100613240d9443190921eec422883b108e20c4266812900da300a1e1c4250966211c88c85e71e0638b48b082590e3615c4422883b108e20c43fc935d24fe0f0a038cd5300e21b3c2188c4b1946163437d44319aa610c436f858d0df61df236fc4ad096633a4332858d25ae211c96a8f411e06332c36f8a7717f510c6218858d0df6377a360c0291a1910c66748ccf23be46e46588847109220c43dd86c1181210c465f84690ff23c0c33284b3084a1b6c88c9161000615c48d846c1809649fc360921a8d9f01c42598d53041a1cec6508ca318963f2423386ce8e7701c41068d531946320c62592b9237101c664c84b31aa6083439d80708efb4d8c25684b31afe4f3496a8d948e774d8c2568d77279a12e696a8d8e80e317ec25984cd0efa1e2c25c873b0b1a4a2c42387f91ace1e240b1828300e11e2e2668db1291230ea3bec5fb09661334025869f108e21243fc87bb00521df425c873b0f1316346b38d0b279a363c13a87888efb1a7c42487bb108a20ec42388310bf616346d884cd0efa04a2106ce5f1bb901c6332928b109622242f186451006211c3fc80711e06096494094bd0db645848cb82c7058a4b8c001800b0ae208340664789a5021b6c2d581d927491e1e96a8c268dbf1c7458a86de8f07397c6da477d855e01b239fc12919cd1cf623391268e7712e409443e38d7236041f18d608e531d6454a471f8cde1c5497892d68df74ae494546e38bce097437141b38066014c7a28f3b04fe061c1628ee303651bc60bd8d928dcf0a6c875444b908e141c2258ff48dc71c7401f84ad24c6111c28385ab1f562fea370c17b1cdd1b7e38e8f3e8db70a0c88a46d78bde1232036c469009600aca1a935d00da39e421d46c1821e1b02368c01122591b3e95c91348d83141c47846b987be361a35bc2b9169d167e21d84390d8614242cf46b580664baa228c2f5254e145c099925283f7120401c81fa87d74b0416342eb84b6022a149c66500a212cc9a09173108e211414982eb1c2e20ec2b1911f07d611420fdc51702663c8c040901f03ee03b200ac01503f5177600a85dc8c270054309421b802a086a34ec01515911a6e00a8ec08c830054559410b802a042a31ec0151c7518ee00a936a8c0b005486c4603802a467a2efc0152245175e00a90a88b9f005470344a3802a128a068c01501a116d600a8dee8047005401145a7a92e1f5c53c457d89023f220f0c0150c66467c0f0457b8ce64f42291c037254e00640998078893f02ec94e449d9c6e057224bc51b216d124633a83e114ad11c6234813c885b19b421641078926041a137c26f02f643a2218c26b09a910be8998ae2885b0a1c8b9442ba0e6211220dc255108e21143fc8e171c66001c71a43f3a42a41521f6c4b308da1094041884722a620c4858911887d703e40c587e910a6147a1cac02b096611b4883809f0f9a0e5492243c38b3a16d493d43c1a70e504c8d843b59cf64e1a1d9c027005631921cac8312162424a1c3c02b096611b49e19141270e46c489c884510921b0c286859d10761eec2d891b3121221bc07b832118810e060b78fb286eb095c7bc428d8e4241aa144c55f064a157204fc049096e21144248e170f76028404f91ff216a0a3414480f51c510786103820503c21b6c358437182e24cba1b7c6db1d5d0d6e2b48f64864b1b5c7bd431d8a0e4a4a18dcd67063304a465e4107802a02d401d889102ae2d540cd8b3501fa041c852838701cd0c5e3ac875f152d0c0e7da830285ff4cbc805856929ad0bf61ba837114490bb61ae835b13c50b5652589df06b628f2165c0151f32526c3a542a98dda3f020d5c4a508fa47c20d4cb3f0f55059625f84a508e2117c9fd845c823711dc92540df87362ada063c369003d030e077854901cd029e0b282670115024e35a831f0785023610c865880430c34a07401f8d822b0c45b871e803736342348d88802b024c00f801b0042005446b808d0da6432418b801f1152)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333a3cfc16b02ce05bc68087898f12354a3cece1925111e6e0b58d2c8f2f41841e14285850a15f46ee47958a2e04cc0754513981e144c9db479382d6203a3c8d45501551e3e31586330f1b19841298ba48f1705fc58d82f50256509a39fc16f02ce05ac6c98d530f0e343a215c16f1b1d0f067ef8d7c850b0a146da82850e7e354c1e083c31ad210ac6dc878b1a1a2d346c2816f20c11e2e1e1816b20c110ae259842b07e50a1639f8d5307820f0c19f8469050a41d40b78cff0f1335843c3c12b27ed0a161e184f7067e00bc77a8285056a388470b88450f0715e47d3473f87821e0c1e18d69086f059c83043c18f0e354c6ef84cd0e7e0f048388cce87830f0c234802f20e210dc653867520ea33ac6588b4d199605bc94493650f86141c41983c0886f41c41e1920122621104423883120ea05bc12b8d61195204ac21b473f8e7e36d23c3cdad0f07091c1e1477da7ee358236cc2770db11cee7e4854120b91bee28b933a886f0bd40bf91fd01d60074283843716351b86008923c8be717cc8ba46d78aca1b5a36fc5ab11f91b6633d926c8d9f04e483642d188da1edc3dd82d121dd1b0613891c2863b059c38e8bfb063a3ffa35ac18513b11a7e2c5866f168518e63348dde8bcb10942f243c188d2418c9b78cb0850b11a425993c3108a385c41d8e2123b20a141e0457b8ffa15ea2bfc70f1e8215fa2f2c817107618e22bdd1210c5515d63e087f915bd15ce2c68167275915c638e91ad16d915b6016818a8a1719bc822442fa0fe33821f9c67526d103862f380e11ced0fb6259846d004e062a1e1c029193108c62c591eb108e08c4637831d8b560c72064c2b920dd020e89f8d53004e11b402884b301060e5426b85891f8a1f0479a80f9057e03221cac84710921f043dd8f35057e3522041c02708da12cc95a808327a2211415891f8831709942bd40c18fa60a049f74029810a11341ca85e5078600a42348782805302142268029031648441e18f49092a123c26683ed01821cfc0288d79085a0fcc6f443ed8786062c2f28085089a1b3c01443c3810a1134014818b0bca0f0c23384691ad210bc12c83ec885f00f436c43ed80a2179c259867320324d1482a856d1e0d0f0e95485e5018212cc67183c307da1ad42868031236219cc65f43ed833a12cc37d869e878712cc1e18cc5085e32e21e1cb131acd062e0c58085089a0e56014831982e640ba0c5c085089a00a418c818b0bca13346718173215e1cfc66843198316179418c846d08d230bc0b990ae863305cc857819d031617940608319078635ac6129063072a15c21e1c051085a15cc6d743199a1e30542858d0083170214226802903161794360418b833a179467181730dbe0fb418c818b1972330c60c8c0283170a9c25984250ce60f0c26c88471e0620c47ad9063198a33b413a818b04b245842ba8aba863317ec266863707860c6465c43c3896619cc26c88471062418c1e18c0487db03046008cad195200ac33983ec8dbf338c0ce84b300a21a7c37086df19da1bee831850d006220bc8d8866501f11b7e0ce8637162603e441786de8dc302848b987cd0ce620c436fd0631acd1b6676e8cce8d9f3d246da46c1899a113486b46b5995210bc655469f81822c4c67e45e5810a11348a1802884f709ec6c74573a0c615c641780f99c2e20ec07c450b9616142a1f9c4b307e6198484a882f0a17418c6934503a19a330226acf63094510be339842e877f395424094c103e6381210ac58d1aa5062e339941109b103e688f8e2123b248e41df821501f2062c8b187e888a73dd482143b9905e418a060c085089a00ec0608467005205f41dc812b179a02421dcc467099a11348ca90d6836f140c85340c1836e0304042844d0052398c6718cce8527158425141b7810a113401494771aee114c259842b28661362060c0c1099a06dc1499235010a11340148ce7077251dc65f43b9896619cc954842f1995030626681b7052648d40328085089a00a40be8f55025643a4247849528ee2f341dc85891f06075c0c383c9223e1f3c70b883f108a47649e185c90cc2030432c82a31dbe015c7c843b9899a02fc3ea83b9030e1a440608f83137a15042a680f514da2f7454843b982fa12cc26684d70faa21140c390951f0633dc0e64293836e021422684af1eaa00a20dbc085089a00a4a3b819d08a610cc26681290772339c6048cbf0ce606dc14943b982fa067422984cd0866113424284b3084a1354015850b0d22030457993c3256e44e49c391b10ae6084c2848579228e17941dc450b9aee18dc0ce9433052513566118b13187d114e2268085258600a21dcc02b108e21144188e1710760e1c93f843b1c4247642858bd8876b4aac928429389661364422883b236644e442487bb108e20c4015935f228203dc11783b4841b1c74a489400836f0214226802919c611b49a088490f76211c418804b010a1134014817d033a00ec0978293036e3d7c65c41b788da4d0442487bb108e20c478185e30cca012c01d94011ebe06ce9fb8cc4831309dc9964071816a51b46de8e7f276e13ec7f4406d87ae44aa014c071193212cc6a9803d0b1a06cc1dc826b005240bc0af8e51091e1254036913508ce09bc009406d848621144268e170fde388413f82db07b606dc0878fef0032015402b8f7504063a3ca75865e8053) (ReplayFast.packedGroup 6 0x11b41e18fed10d604b4064804e831711b425983c3226e0cfc22881b31c2e38840c58c1901f1062e23684b3078644dc27b8387056a062a109c0af005230b404d83c3232612cc1e18469067e11440b7907500520c7428b8fdf1ac106ce23483c3105e21143c1927c825b0f0c013804b08da12cc7f6886b0f7e1f0c41d87bb236649dc6a4806b04260c8407b82330fe221c45f7851f0d42158c2f285ca815f36b423480af0786028c157812d09ee062e1e184b3087e091c1c384690ade15e42c5927d105e20e441d85e50f7a46cc93b944726be03dc1099164825b02bc09683c302de11a483a80291b1e145c608412d878611a4051802918720f0c21284b3235e1efc23493650f82211c7d3856b102e42cc28486c3005209b42f48c0722d630ea057cdad025a02bc1e18469096605bc22882571ac104b61e1846909660dd41e18469084a12cc8d787bf26ca1f044238fa70ad6205c01787c3106617bc2cf40af80520f0c096818b036605ac0b38d53063602bc1f6842f825e10ba18dcc0d07da33e20d9c3c3025a062c2fd84cd03660fb418d41b380520f0c25984cd089a307c86b8470831704b42fd83c309661334234802f0252062c83a8517195104b60d984b10ada0f0c0b3850a815f0104602818f20fa02d49fb849926b6047c096869b015d15b690483c2896312c428bc3c3048e142e26b8d52896306cc1e18247005211a483a84b308a20c741c384f70af212c493e44f78d460f0a258c04b08d20f0c41c87bd1a920afc67f4451a40615e478841b38366114425884d7825e4fda258c3c31aa644fc2584451836600a41e184b3099a11342288d53096211b40258fed10d61f0c3e087bb108e352426b858b090a36e46da8d69081a09dc15f82c316c112c60148c2c88a300a41e184b3099a11342c6913f181a435c78641b3878611a49b28507048e354ca1783c3048e06cc6a9443f88d20f0c8d787bf0f82211c3e188330f7642cc2f59364863b095c60541b3805213342268485078611a49b291af0f82211c7d385770b1641d43df87c310661eec8598029099a05d46578af702521cac2f58c16805312c40d982430f5a00a40b383c2805306cc12183c3096613dc18e80291aa604ac9ab808108ce10fc0458ba50f7e198470b8e2104fe3f2c1714029896211441e18029096610fc04587c50f821ff4423850a887f114401485fb16b60f0a18ec4f7096206cc1e18029201a12cc2288ccb04ce029c0458d530f8e10fc43f8a7d19d1029e05387c1108e1f143fe82670b1a44d4233831c88a313dc2588451036513de25884f7103a06ca27bcd5309ee00a42fd83c316b6022c3e287c10ffa211c25983c3005212c4285c58d226a119c18e8d8e89ef354c27b83c30052097c04587bf1c2e388413f84b30f82211c28581b304d2090c9a6866116fa3782281d06f1e5d13de25883c3005206cc80684b319623cbc3e387c50f821ebc3fe88470a1633ac27b8ce904be1204281858d063a332a281c683048600dc134840b1e3609fc14b829b2222076487592e523ed13de01484b30cca4b5a258c3c3005206cca558dac885f05bc3be41b3836607ec21741b389ee06cc2588d6889ef06cc01485fb099a0c6a220c2f502fe47f20d9c42f09660f0c01482650ce64d346a9812b0882057c0d984810a2e2dc43ca8f2303ee1b420d9c4b3078600a41328673269a354c0af816f0d3204ac1e180290ce6099489881b300a6175c7c9444189660f0c01482650ce6109404587c70f7e1f0443f884701c247aa217c4f7078605ac2178cfe868f0d1c386442f878600a422084b30a061a64217450389ee1ecc1e144f79aee1e5c220802909660f0c217826501161f04423821523d5110627b8d6900520f0c2598699088113de22084b180520f0c12f84f688e319cc1328ba4888300a43ea83c309660dd46b4856d1a190dd62fd84cd005e04a40c58ca6805300a46ee42858a1e111209ec13d00520f0c142837502be05bc3ca82f51b250dd601487d71af90a16014828500ca0f0c2598d7d0f3612c2175c16b196504f6014828500ca0f0c259813d1ad61cfc258413d80520a141e1813d0f3e0dd4142413d87861334220833f0cda140a014c02908ce3f243ea40298afa1e241368471078604f43ef802902de3612014c789050a0f0c01487b11b0a20f43e082ea8fbf090c29147d7850a01941e184b309611e262be8788896319b42f682570506022c3e387c1100622243d78847058a4b8c16393f50c8e465c92e91a90eca12c43f847898f121f562348dac8f131f5c23883c30faa059c0b787888faf0a141e184b30fae1f246b447d7878611043368d76827b04f41e147d5850a0f0c25987c984ae4bba1bac3c3005e11a425983748f1b426c25144718afa1e341e1816b0f920f0c2388d0c8f9315f43c683c302d60a141e184b31a1a33fc234802f06e91e3614286370f1a15f480683c300521ec43e4833f005a021c3df8e17213a38823e4cd0d067e1ec23c6c57d050a36b41e18469088219b483a8cfe887f090c095808108ce4d5c21f8fcb05363f0c3c682da88a3090c13484508f5b53046a94285850a37742be87ad0f9236dc23883c28f930f0c7f387b382ce354a3d6c7ad07861ecc80683c308e2334a3d9c33f1b6d1ec68068af908d2333a3d6c7ad07860cfc6d647ad9fce354c80683c3048e)) (q (ReplayFast.packedGroup 6 0x1b407e84670106146428885410a0e1ac437d872119224d942f7473f8f1e1cfa34dc4c50d351e3e3f8826d0cfe201c3c7862c900f3b0c76292688feb42040ab473f8fe21cfa3f9c79702b51fc6262869b0cfe09b487d8635008209b43cd80e701861d2409147e98a224a723f3d03716491f960fb82e48fbf42f4233874921aa3efa3ebc6230c063ae23eac0410f36039c06187491fc517ce2f98c268f6f19fc14d912b0e863a723cdc041002e0074059823b04060bcc1888b251fb51a6e136869a8f2b05bc0b68c5e8efb19fc3cd87b70f290d863be921f06c22e5c1ac8b9a8f9702d402090070c6a1ec609180e68d471f9c3df43ed993e42cc6d943c387861a8c1f684c50f6e1ec23decca5188645146dc4363a81a27fc5dc83630ece2f023dbc26d0cfe0c142908ec30f6707dc31647b18cfe1e3c3ca479988b2157a3cac26d0c5a146c762879905c90fb61e184c50cfe43ec3cb879b0b8242041f684c507861e6c3cb87950f5b090485e85ce8f2b131433f83c30f2e1e5413681c585ca0b7c20781bb038a0a5c85e879fa06e0c423cdc7970cfe09b4316851b040a1e641f6c29b03220fb23ccc23b1eb2384a3cbc67f04da004400e80b9017a080c105929d048208ec5928e728f2b0f0c26285f10cfe09b487d84970b82420475192ab02b636f41a58b83062208ec9cc47898b1634ac64f8ff91b651a8e262867f04da43ec05a81710d46125c14d81910b8201c489543c38cfe0f0c0c287890f1e09b431684971d860904843478f84da17040fb8eaf05c9125e24b862c8f130f0c0c2873f87ba363c262826d13921a6c4e6837306b2278c7ac89ce878740541e145218cfe0a6c29045bd8b7a1cfc0da477d87b62e4c90f473f8fde3cca2decc67216635021e1c77d008202d48038d8f098a19fc13690fb0d361a8c39f84c504da1a6c020867f21f60f0c233812301da146428886b10f0616f437d4783898a19fc2cd852d0e421d0422f8f1700c210423bec041016a401c6c784c50cfe09b482390fb0d361a8c36883c30e7f0be41798f1d01ca42f4188823f0c0a0794316842d05ca0424720885d0f321562368c46f1b590f0e09186d1008203b428c85410a8e144435886fb07864f3a37dca3b143e0dcc1ac8a831eb2291a368ca1b14720dcc1ac8a651eb22912351c0b5008209b431a80ef01ce030c299845f0032018411d82028a4344ac1e582dc81ef03dc44d8bef0a411a86a4386048d3719fc14d912b07960b82036c4c50cfe18f414d806c8c7b4e7485e8fbe8c6b02d417c82f321022d5485b90bd0c0a18b22f9c46f1b0917be04c8daa8bd7395c2f2c52f08c9175e39686328b9736f4981834c8b7b163460d45b987ae45ba2cfd081215915e650a8a1706a228622b7c4b719c115b653f876715010a362928527051915ae2cd8a048a3f40346bb451788f63efa289c47b2579142e02c94988a1314cc7df43e58a1a0f947fc44f796120c4226cc16f27590a363a4867b0b2e378c146948089630c746e14431848600dc218908a88e30a6c1fe82e088db05d41d6446982ea4f7a228cfc10176008a220c277274d10fe314842f8c063a7a216c62d0a3644f21f6c37902b90f969c9858687871c843a087a08773113c92f439584ee110400e93a4870f124c31543799b7a44aa1bac5f1067f12ac07c40c181824a8218ec0291ba10c6e35686a50a390bae58f82bd177e50745e0404b809640cc82e42d187425112123c6fd0efe1cc211fc0b50045078684a83b8831706144e381ef139904b6a38865881f316e425140c98b263c62057cd8d07c6354469a4083808208fa027c30b1d1e3b42025c5f104ee18ba014c42509660f0c014846d004e02bc0f0804f0786012c0b7816b02be00a423684b3226e354c0418d2d1f9241746c785410a923392027c3c3009605ac67f804b078600a40b5804f08da12cc3e48d2e8097013c014846d0786012c435812d072a490c6ef404f884a12cc1e1802908da009c02780af87da04b412f85e723aa3c3c1bc87be809f00a423684b3078644dc6a98083031603240278f35015e05bc26c80f905a20bac823824685d708cc6b042d1878600a40c580c9236a020c16890471a4d0b461e1802908da12cc06480af1e6a136407c8cfc848f08cc6c9418b83160786041904b1bb9062e0c5802908da12cc1e191371aa6020c1579047025a0f94175418b831619840f0418b805211b425983c30106091c168816b236a52743df87c50b1620ec3fe92770b92062c6ee905d095617c42f9862b0e4240f20c5cdeb19d64174255850703150b461e180830052091c23684b31a5a417425585f10a0e18bc12982771e6a1f143c98cb10ffa062a123c5c31bb907861e18029004e11b4041804509664ad443593d1045605ac12982571a0232a42e1905d095617c431e84c90ace0782119c12f0df500a60148c36842718bc820905c836702d4022826905ea144ca2085bd2335062e2f8863d212e1e3a07cc2bf056a38c43e58e2081930f0c025846d09661efc3e187c11c2e1eec4238e211a92136415c8634815f0f0c79a846d09664faa041c21308da02bc1e184b3226e013c0af80c9010609a40c590e50f6e0b4407c4083815e084c027815f08da12cc1e191371aa601440c58083085d062e0578213009e062c2b640c9878602bc109842b009d020e2168082809f) (ReplayFast.packedGroup 6 0xbe487d80e48df7010411f43bd941e0ef450646f7939e27844f183ef13a118fe23285351cad15ae262864d0a2514661eb82ca838b142c0e244dd9b0209546cb443d805e3bca0e2c07102e207121d7c5f309ba211c3e0808b18f5036e13c80da838b01b40208071038a3b3c37b431394c61d4c53342e9808202d4803925083372cdc81d8be10eb22ec206dc5091b2d01c628580af00da43ec03882f905e6036c03182491eea0396310859e81b701c417c90fb01b6066c18980d501ca4204a36834b1619066e06d80af00e20be487d85f107ae0f3c0cd814501ca3f4430e870d1619066e05a908102b5036e038804101b6079411f40db815e01c4179804121f6066c1d780d501b6401c3cf419b8cf63a4c179806d0082066c06a80e501b6401c9ce843c83370bcc0cd867b21f60ba417c841d008202d48409007002a42dc0ad82a31b7a166c2848d810c7e0d649e7816f19210d662cd856b14a60af450f42e99b1a365c2c582f9083a02d4840815b1b7a166c9ca419b898a462c7d8864f273d01c603680af21f60ba47678071002e466c031862106b242b2038c06d05d23b3c02080af0cf6107487d819b016a16d48038e671e42166c6c786fb0a3201c4a368f590a121ae69e78dda8a1306549c443afa65e0d343528312833701b4174844f1d9e02bc1d7819a87cf294c51782b3143d0ebe262918b0c9e2d2c99884650a5e020a174c04100da02bc33d841d017e081410486210c3e00740ef90ad0d720ebc284814b04f2166c6fa8d611b2e294c5238a3b15060f9c17493192619142618285088d7342b487d83598246146484040dd84f2363a057c50b015d02ce0598359247502ce51a8365148502be05984c50be243ec05780dd05f203541c343c794ae29643ad8a5c870f0f4ca36834b0b95037603680af0be213141e98ecf060a02cc02090c7041200741c3873720d203742f781d4870f010403680af1d9e082400e90c7016643ec262838701da0f1c2a9853f1f7d0e1e2f883d30d72196c1e6946d26721b4c1c346b98be21d0c6de8745267240cc1c343c780da02bc2f884c507a63b3c87d804104120074076810f0dfa196c1e383cd28da1b7439386b88dfb1d0c6de83cb0d7337442cd86b9279e402235ccd61184e34f46fa8c7b0d723daa057c0b321f61bf405782f301aa42f43894247848e1ec65c1879b98ee196a123c905048e07523c1c0150c591c4e17c946d002a1c4a3bec30703be023410445e580be1794998473f8dba09e43588d8d1ac21d046cb867514962a4454983ef14ad1bf603680b3015e131417990bd01ca035417c8041028a401c00a8fad0c5a0a8c58686fd225514465c182a30cb502be0598171015d09e68dd827906ae0da451a40af808202cc03680b5200e02bc4508511024603b2288c0b50082401c87d84c5054644ac6de807126721b4c9038f98815f02d402090070246131403680b50082401c04180af1e42431c29840af816601b405a8041200e02bc0418511089e066a31ac4590ab914460368145098a17c4848815f1f0e141c19d863d08ce08f2057c4c50be202cc05a8041200e020c0a290ad2122050c03690fb00be14c47d680830a0e02d40af85190a221ac431a85b5065e18b4390859b015e1cfc11e40af9b1a02bc50c8a3706b2290a39fc5f3279e1bea362c195152918d62f88205067618a475892e8847b32649b28dac816708f42f884c507a602cc17c90fb062702d43fa408d889e0234124423d816643ec17990bd008208fc0f4863481671b140594131886a3692059c1c5026208f4122831100b202ca098c041041200740ef80e7026242fa0e2c3130082071239bc40128560f2c89546f7a8ce0822362c305061601b42858508803f27344e789e313a22b9437b801e87a70f5c1e9865a8a13010412490c704120074a4a80e7018614222f7c5410a5a3efa2efc52d085b150422f43c39792104c6f1808d9c160232090c6d31d0902ce059852702424f1c0864313808201b405a80e7200e399a177c9df139a276c4e886c506260bbc406880910da22746fc89dd0baa3c844f0877529710716104801d03be1ec2036c4c50cfe09b40e2806d085a14843db87b280db01b41e184c5208e1df42d58d1c88e3325c6918ff91b5505b60b7816d18a910b60e2806d0cfe09b43cd812f05e642f421685df03ee11c43f382de8bbf19fc17990bd025e09b43cd80410bbe401c0f28311206e11c60dd82e4885b19fc0e2826d21f618d20e2c06d0cfe09b4238806d04da0f0c262867f085a17bc3cb87ad038917be6c684c50e6e1cfc2f74737898a1cfc136867f098a17c49ee87f3098a36f40a68b830f5a4e6439b473f84da3d643eb841515b117be136867f27ba1e5c0ab442d885a01b4262877c885b01b413681710fa901b633f826d21f61a6c39f8185016a0104803806d01ca036c17c82f3210242f4302862d085a4e7484486b10e423a4c21ec59b0ab101b639f8185008209b405a869b00da1eb4101900721da09b433f84c50e7e061405a869b00da1eb41e1815f05be411c02082030032401c2e090fb2102184c2d585310fd2201c82385070d363634136867f098a395c3c186530df610f43d085ee900f119c3f8cda30f1f42cc648443d8b5610f464c406d8e7e061402080b5200e057c34d83c31b1a19fc136904721f618b49f2842d0622))) (q (q (ReplayFast.packedGroup 6 0x72c19887371efd012e074806d00e2007c26280fd024e45f410282530c5242b4301814b00960c82093c62d04a617c431584ab092601b40748071003e01dc07e81b9038e1314093813b044205743708ab70bde1e6438942218b961c241a58b83062103f6074806d00e2007c03b80fd03a615443c98ad713a2277c4f087751b0103f6074806d00e2007c03b85f101fa04ec1dc40e980da01c400f8077098a03a411081bb1df6104ca2687f2882739642f8862b0c5a124c2098b8d064e1cda209c6e1218e05742e58709078a1e6a110c0e900e2007c26282211d8a217410286290f2626b44e689e12322180c44e903310121b1c4ea422181d201b4038801f098a17c4315862d092612ac12982210787055c0ac86bf0dc1088603b83d30386106419985ef0f2608821dcc4c507a6060e18884f30a7a2c22074c06d00e2007c03b84c521f6060c17780e90daa3a7c21f90810e060d76843815c81d301b4038801f00ee1314074818305de075439d820504a618a4856814b064335dc2f78d8f245219d46e842ef8be20f4c0c7916f03e32e0c775865a830718b412985f10c5612ac038806d003e35dc2f78d8f09223742098c45b0c6903ee0a180dc81d301b4038801f00ee13142f881d7039a0f4c07d8e1b1706196c0368071003e01dc074851b040a421c7b88e9e81d343ec32e80e9054503ee31682530be218ac255806d00e2007c03b819d0bf603ec55b85ef06c636f43c986f681f717ec03885f10c5612ac249862d04a61314036801f00ee07341e981d7033a43ec37090c701a6150429a854d0a0a17bc1b18dbd0e7d034e262863f0baa3efc31e8537067501de20e83dd030a2b5c4e883e31a6d007e069801f098a01c433d9067006e03ec03b80591f7e04e41ee81850a66274c8c289db13be27644ea84d3026103ee06980f780b200dc81a40d3803e19ec03684c50be2034c19a8ecf0119034e31b85fb00da01c43a8867b003e034c26285f101ee06fc2008413114242f407d87810a2103ee31b85fb0ea219ec0698401037e3d3490381830f0603ec03941838c5a17c43d940f78c6e17ec03680710ea219ec00f80d30be243ec07b81c70372060c393917d210208143148fd0830719ec90387ab0f4e2adc3a187410dc2412207bc67b21f613140c186370bf601b403887510cf6007c06985970f5651ec406853f1611034e1ee818513b63e3c1dc89df15ae308c69b8d7519fe19dc3ee888b104a16ca00fce91003e1c8439384c50be219ec03690fb01a603dc767832105de057c1ae81d5028a063c7e890910c521ac40468307066e0ca4096919b03e102ce059857886bb3b3c26285f10cf61dfc94c851086431e042098b8304910bbe069859703ad0a3691b82ee81ef034c00f87210e4e19ec038806d098a17c407b8597051a06ec76287810802431c3d8428d80e2057c26285f100da43ec0ea8145031e3f448488629040a3dd43588ab71d860c1c09681f183e2119c22b8559041f141c11e41f18a4a3efa07bc0d3003e19ec03684c50be203dc0eb81cf0f022e0c32d87b71dd503de2cb80d3803e01c40c2867b21f613140c1401f9d22007a057cb99172a0d745dd401f8cf618b42f89207098a01c4036801f01ee02bc0f781f1089e3b3c069877d1e42204a069c5f10786075a057c0f7098a01b4038801f0cf6481c87d85fb101e0a3440b81bb0802104c85e80af156e14ec3708b090fc502be0ce86370f42204c6de8741041e2c242ea852f0a4a1ac4359881b01a64fcc0578a8a81a729244dc8a89150e29ec4f783211e02034a057d3f314d62a3c4f889bb015e2a3240dca0727e6282240bc4c50be219ec0ea87ab07a6063429d86ed09ed0a36038880f01ee1314036801f0cf6481c3a48813156e431c7df8071098a01b400f90fb0519204e3d587a1037636f49fe8de2901f03dc262806d00e2007c33d85f10c5612ac0eb81cf0802104c27984670f26203a279c7490c7903de262806d00e2165c00fc67b0c5a17c431584ab063a17ec1ee8185135a277c00f89c701ee2764279880f93b2278c2bb823c89e7019c2698c34803f1d440f781f11d9e2ed43be801f1e42244207bc7510642203c4e985410a6a15344ea89d7297213cc07b480f80ce30da406c7a70f561d0c7b4480780222fda3f9c4c521f61fcc36a843f210e51b23f9c4c50be243ec370946d02ba1aa436986c928de156429391f283a301b47678f591cb61c3c03893d7031e158428d81d104a616243c98c991c7e022a3c9c793193117ce2f98d8c830717c439387212102172c0c147b78be243ec3db8f5901d3063c9eb81550ace1c0407486e0829317c4310801502923f423f3d0fb0be2081436e862121023f423eac4c5200e05746de85cb0cb60d2c1514379898a055c0ad90071dd60de23dbc4c507a6500a3d9d2ab02ae0f0c370479f8f3e2bac55a82b715a51e7e3cf82bb05722ab23cfcaab05862b32389cb410e262f843ba8bb28f33162c6e847138ede1db43b38bb08dfb1de43b08bc28bdf0ffc2dbcdd107df36e42378c42815f03d42db407180e204bc0388171015d0c5e3cc865e85f327ec1f789fc838b293454b835714b103969c48317272e2962057c50b00da02bc33d8071038a0bcc07281cf293e075a072c1c505e601b407282f900c609247ba42f9898a18fc2ea82490bde41ea072c0af038a) (ReplayFast.packedGroup 6 0x17c42e090fb2102063c9eb86132556055c6de82210022007403b8ab703ee3abc1b187a31b02049c26e8aa9158a0b0c560407784060cdc19783630f46049c26e8abd1b2d01c62a08fbe803f00542e090fb0c4e167a00ac015006e007c038806d011e01dc0a5815101ee079402c818b1d864ec455b863b0ad6034c35f8eb280ef01c40478015006e007c03680770416054c0a880d8837303940dc40d9806e15ac0df803701b23f5c0e0415380b211ec03d853f08c501de0388015006e054400a808f00e21884856861f00b200dc03b81530b6906fe7eb841c81a7039406941539fae0f740a98210811f005402c8071011e062c761814b0c59062e01b8245065601e20a5c059006e07bc81a408f898a005401b801f00e201b42f8808f0c5a146c105801d092e061483882ef0fa9023e00a8037003e01c403684c500ee09140a5808f02a33f5c0c2414b883a1cdc5e4408f83c609141158037098a17c42ee82211fae0f740c589d1139e0d446c7407781ee005600f807700da1314047861d0c063a7c856861f002a396c0a8814b037d07464e889e10ebe27920a8c071003e01b400a8e5b00ee023c30f84c50c3a180c74f80d91d9e42b47cc80db02a207040e68f7f1cce14e458441c187ba166c574415182a206fe0598d8e81b3365c3ca89d1139a0d944e4408f802a17c4262806d00e23b3c046830700ee007c047818505de228406c8e5282930f1c0a487750ec62a620d0c2c106ca28f206cc4c505460364895414995221d7c54a408f802a17c4262806d1d9e02341948077011e124c3148807216d023e00a85f1098a01b40388ecf011a0ca419a830700ee007c72d85fb0c0640cc165828d0cb60f740e882a280ef01dc036801f002a036c72d85f1011e05240a58dbd028e3f44072862103720ca40fa81a1049106e66cb816d89ba053e50c947914490526038808f030a01dc036801f002a036c7678e5b089e13140a493b1029e0574008801d04160ca41fa8e0b10ae1d2429a853d03a9053e0a08d8f04f20ca40f281f5217a008a0a4c6210291023e03b806d003e005406d8e5b00e2034c0728dbd011d034e6cb879501a627444f181ef06d22732047c0db1d9e396c262808f02b2124c9d88149859607bc07ec0e501d309e46cb40db9e422c2429d874881a7365c3ca80b993a2278c1b689c8811f3b3c22784c50be2023c9d8815b00220074105832907ea0bec72782190d4a50b2047cecf1cb6131431081ef215a09e40a782cb1b2e086c79080e480ef17c431584ab002a131403680711d9e02341948335066e0c1c00f8e5b0bf6018413c8dbd069a196c1b186ad0d4a0a8c3ca851d00be02a40a1828c80c336346b08d970cea012e5498a910ed6295a00ac06d00e2007c262804b01fa018407480151e9a06fc5578f7f061a0f1404786e102a90056038801f00c202e4262806d009603f42f88015037201dc31993b1210e12ac0ae8dbd01ca034a05ccab70a7e154c8638fbe80ef01c400a804b0c4242b40a5806d04a60184262801f01fa071c03b932b20ba363c0e285ef01721ddc3b48a5a8173291c5298357150501de26290c701b61f9c3268ada802b0184262806d00e2007c02580fd002a4ec41029087156e0d2c0ab815b038236f42848126802b012c1298061098a01b4038801f01fa00540e985510a72153c39d845d0c9a03942f7401580961884856806d00c21314038801f01fa06440a8814f00ee0cac85e801480ef13140368071003e012c07e8061038205b2030c04b00e201dc030861f2299018603b84c500da01c400f804b01fa02e40dd8efb0292094c3108061215a2adc56786cd029641746c78235244105269d88205210e1afc0ae406180da1314038801f009601dc05c8efb0be2094c31090ad029615a456582ed02920dbc0308223062d0bb600f8d8f00e2012c87d87e7244240f411ac7990bdd02e603b84c500da01c400f804b01fa0bb40e783c327621f6c2b4825329ae055439d80170dc202e431f8ab729d21e4c4d689c713b6278c4f089e5139608d43a983fe85db13140368071003e012c07e83c90386106419382050c4242b40a8816d8422363c3ca816d0b164882108c9cf139a0bb46c74077898a01c400f804b0be201dc07483b9042218cc9d88205210e12ac0ae8ab71b7a0394038801f00da034a108c4c500da01c400f804b01fa01dc1dc81d50b1203a40af819d0cc243ec2fd82530c4242b40a590810e761acc1d78279156e071417c85ef01ca19441918d770dca0f844538a4313d226d4514821110310be617c8a0e875f0ebc6c643b9898a007c025807101d201b42f88143028a42447e88621040a2adc6c781c501a60c846bb826119310c8650c876b1449034e26e85ee80ef131400f804b01d201b42628071003e012c07e81d7039a034c55b80772762421c1a5815b10220c821a5c9d1138e276c4f189e113921dac434407780da1314038801f009603f43108077032242b47cc832181ca049e3ca8d9681a713140368071003e012c07e81d7039a43ec10290c70c42064485680d3210215042a686dc80ef094c2c4866113a2278c03b8d8d28e60eba07ec41d07ba06144e883e31a7a03a44f18369139a2adc4f0876b1abd03a630f861d085e081203bc5f106ae0db44e789c902a218847e8404b803e01c403684c500ee03a40258f4d037e)) (q (ReplayFast.packedGroup 6 0x12bc2498077011a051c4088e93025a0ea40af80990fbe0f4c3a2849c8133166c0a683ed01321c4a0a3c7410e864a7485e80230176140427b412d8be2005413b8493095e12ac00f862d0b5601b417881f703da080403b808d102204360ba83a881734d5450982b1057e28ca046c4c51706196c34e808d01721e9c3d1854d0a6e047c22f83cd1eed02e62cd8e93287a360423893cf06b1023604687a7179e1e8a046ce9300e2057c1d483cd269501de00a82770c5a1f94036c01504ee18b42d584c50be2007c25584af069e02e4036814b1d9e02341d683a5060e0cdc19a815f00e21c240a188a11c6e04b42e7845900ee27ac5328a5114c626dc0d1917880ef12bc25585ab1a3a1b4467740718f4606ea036c4af003e02e400a82770c5a170426285f10956124c87d80d900da01c4635810d00ee101c3a087df253a1494282850726ea08f205bc0b714160ac4519407787ee16ac1a7859b083e20441d5815f028e2cd48c580770ca64cc423383ed0f1202663c78098821b17c4262807118d612bc036801504ee036400f862d0b8216ac25584931706043420383110316047c2938541029d062e2038311217a09dc06c862d0f4214c4293814f8a0a4372086c59b159e06e40df937507d901c605c801504ee036431684c50be2124c1d683a5068a050c1a488a1253a1444408810d217a053c29280710a09053e0c5908e821b3ce43c2833b0a4a1514282406d802a09dc06c84af003e18b42e085ab0be212ac0e083f9080a1034377810d10220eac0af81c90fbe0fb40a7806c821b13145c18655062242f40e2845722a2063408641b9837201b20f2ca91152a1d4c54941c5898a047a0e0c01504ee11b20ddc36303c504c65298a7f0ec62a1205cc01504ee18b426280b90d361e5c3d640b9802a09dc31685ab098a007c25584af0a4203640988507204613e4584846905ca0f6c201840b217a047c18884670a9204340c39375017106e60a88a950eae2a4a0a8c7730ec22a6205cc7f1017216f2098c01504ee036426285210c5a17042f890fb02620544172840308162b3c2cd81b9028e1fd20dcc1b9161250542ac41b9898a042422b885482a3403c00a414f8f1234720a3c38328d904c63a484c5002a09dc290926b023f42f488e8310803f124c00f8014817302e404c90b31f9e1e3a05cd3cf0f1e36aa05bc2bf056a27e203bca811d5228ea036c56d1505007e17a804127ee02d40bc8fe9276e2d5480380c3278e14cc2798fd524962cd200ace5f098a01b400a801f006e02e409880b716d6185c30d867b083a3a446c88076816f131400f806d0be2047c635805916d602da08fc4c5003e00dc0988b6b023d04c602c93490a7e11ec22f411f8172007c00a83dd030a3a446c88059006e11ec03e81f313a227244e689e106ca3aa206ad0eb00b200dc03f8fbf03ce042ca0d40b98a16007a05bc037082e3d4c9e040778cf615ac0dc401f802a007c30c85c121f6167a00fc0150b8201b487d84c50be201dc00f80b718d602e40c28eaf029606ec06c88a1029e51b205cc06d00ee02dc2f884c518d62f1c00f801501aa51340a880b881ab01dc00f85f1098a01b405b814b01aa31ac00a86a100ee007c2f884c500da02dc020814b01aa401c9ee8c6b178e005410180ed00321fa46358171083a1d0432d870d028631da06ac0d501b102de00f8077098a17c400a85c10b8601b487d80b72102184c08f81c1156e04c40a38e370e1a1d040e281e509ba07c43b3877514b507c652b8a4b06ae2a4a0f2c3210bdd04c60368015038202dc302805f0b820bec18283071b222adc26290fb0be201dc8408185029e04c20f1c47107de0fb2098c05f098a17c40ae812d037a04c20e0c11f002a01b426290fb0be2170403b90810c26007c1b08143028e22841c3814e837f0fbc238414f9b7a144208fd0fb002a1704262806d016e01dc8408613003e034c0a787a70e82062c71b811e8317280ca40414f8b2e061208fc7a70e82423c94e40b780ee02dc06a82f3098a17c400a85c121f618141c390bc816f00542e090fb037e007c05b836127ba01b4020811f00ed02de00f93dd00da01dc00a85c30be6034c05b93dd0082047e2f880b5028622843ea40b782be17c400a85c3029e08f428380b70082401c07681c7023e20320a7c04102be13142f880150b864ce41e98141200e08f42838123010505363c4871307d902e602084c50c46180c05a87e901d9023e52b8729152501de00a85c121f606fc00f808f002a170403b8eaf0be21314036814b0172053417e8a3f06ee28520a6c9cd13920dcc4f140b99ac21e4c05c40d98022501a05cc9c913be0afc4e34077802a170487d81bf011e005406c8d9104022adc036801f27ba053c0c580b907ba073403b814d06f1053e047801501b22adc036801f029e062e9ee80d30f461d0475140d980da023c00f80150b8243ec0df80d91ac21e4c0c541bf8c46167a0c5caff1391023e00f808f0029054617985f1098a31ac20b8b89291642f42e08151120a07c412341518be2131463593dd05e617c485e84190c0a02de05b8eb12539053e0a7815106d60d7c5214151942e0d5450c414f939e27241a989d082973b3c197808c81b32d5c0a789d106ca2732069cd8d1ac2365c0308675271e295c51082bd1415023e2e090fb21022d543e54077898a) (q (ReplayFast.packedGroup 6 0x53c52f80291bb1047e3b7811e821b09dc3168015250a17042e185ab081204340ab81f708d9055e3a68409253e51fc0ab836301b5055e2048f1b01b351943774071a50a09dc31685c10b764e3400a81572136078c1538071080a0fe485e81f901b101c60f1807083f337f458085ce83c7055c13b862d0b82426c2dd938d002a1024086810b08d23c6c10082f1234a0ab485e84650a02401a0abc01504ee4e3431681f903c60fe41538405217a1bd42e085bb27ba03646fe85cf08ca140411440d9802a1bd413b862d0b822b3c9ee80b71b0206e40e181c902ae056435f80d883c707e4038c2770c5a17042dd85c3271a0054038830b060a176437782a703c6144c76741e38b5608d482c9327074a0e8c0af82010296012c0f1407184ee18b42e085bb0b8616ac9c680150e9a0a9c11a8dfd1d9607dc1d6815f02fe144c0384235816e36041b180770dde04c418385370a9a43d20fcc277081207e4086c4090c5a043416e81f7068a0e92086c409079a04320fcc2770c5a17042dd93dd271a005408582351e35042e0f382411bfa08ec0fc810b10ad08d63a682ad234a0c1c42b8525045352b4358415184520544548875d152908a65428a810eb629fa0c5c17105fd045e35d8116802300440c542238eda1bf2049c75f012508862598cd48437164c4804117822e2eaa009c037002508463a88954841f0ae4514420ba45248fc2a1820a837b2adc370922902b605740de820ba0121de43b08a5c83eb21ec6a941f182de21820f6c183090a286a0e3c277087d07165c186550bb61a9c3558730838300dc7498e87218e0ce403c41bfa53a00dc12281e708a2506a057cd8f07c202bc5dd88110eae2ef20ddcb7b16c61d645bc41a3806e114a057c3e1015d066e38386b109fe13ec2ad4195991e36847fc8d188317140407b41898a8e4172063ca651472299c52886f30eb2031a0c1c4671f92435a0a9c31314c9005618e80151b85053e5328a6314c21d9c6e74147852e10c207bc10b0a5503ce7498acf06c103566358510803f27d451f89c10fc229ba00ac14f002a035436c801f04ee166c09680f701e6054c1218faf083e28bc1e2814682a709dc1028189210e3b141bf83912762056a07bc01f08f6005406a86d9029e04b42cd801f01ee090c262805902a609dc87d92bd1f7e062c31681830c9e0f9c6c04153803e00dc00a827701aa1b6474981530415062e39687252755060e316864d0335053e5b5801e829b00dc0a5c05908f63a0206ad0fb0b8203542cf412d8d7208542c78d4c824b016423d874926a103de07b801e823f0b046c04073824a01cc9518e1481ab007c00a80d500b2188c24984c50be211ec3a4811f1f7e149494e8745068d035600f8305060e11ec06a404b809604b43b78775152d04b652c876714b503ce197844081b71ef423840bb805600c40178bf4811b131496f401f803e005413b90fb0be242b42b3856921024a742eb406d9f1606549ca87771531007e00a8277098a17c400f87250c461874395806d072639a41028b830cb60cbc167824880db005413b801f0c461cac30e8493098a17c4036916f10220f4c34d8ecf06b901b626285f1003e187400a86230e4a1cb4249827721f62e0c03686b1011a149405d844f1d9e0fd48cd845f0a82201c28240bb8926421c7ba842d0a090236036801504ee007c39686230e56026430e808d0292360435c8a7f14a60b0450f40999d263b2c102408d802a007c39684c50be21c9487d806d0d62188c2498277011a04b410290871eea0e7c292845f25661412046c015003e1cb426285f10c3a1c9487d84af00da1ac45c1872b0c4612ac2208ed31cce075c0af8525165a1564233820e80db17c400f861d098a196c5c180150e56188c392872d092643ec18e86371df20a6c74390bd06221ac407985290176117c28285410a9240dc0c681490d72294c5408a8514e60c7c1db8696803f007c2558015098a01b433d809905ee0bc4046839101b619341e58e69217a1ab428e863f1bad036e2f8806d0cfe005404c808d06fe0e441788619092609dc262812d210e056a046c06d0cf6026474980150cfe12bc13b80db0ca220441d48175011a166c0a5408d8d7201dc2c5808d0642288a0a5ca2f028f287c1258a4681b701b433d8099002a0bc430c867f092609dc26285f1025a421c7ba80db0b3618fc2ea864f028e4d6c9a541478712071c0de903707b20c4206dc06d002a09dc2f884c50cfe0264178812d0cf63a4c0a38d8101b61ae41ac40db802a09dc04c82f102ea036c1d44147963e066c4e2807705d60af481d87691785036e0e981d728f60f3c0c1409980da186433f867b002a09dc26285f1040a3b3c04c832f083e04b4408817507550266036801504ee19ec1d680db0132166a06dc5f1098a01b433f8619002a09dc102867b074a2044096830701b63b3c8cd81c10a124e6c6c08c770d720f9a096cecf089e092470582190cbd02660ba8014811b095c64840778b1635ca036c01f0926005413b84c50be218b42e0806d05e207b4100807706fe0e446358641217a008c0468099028e39a420f86ad0452375c082c1c302b102de05b8a12813313142058409159e166c73486ad0452156408291f310a902362f88b830e1a127c1884077802a09dc316806d040207b40fb82f10b5613142f8801f0956) (ReplayFast.packedGroup 6 0x2e63e387c1090e122443f884723de478203cc4ab26c24db4a5040778506095c2ba8f4280e300ac0384073805e0c0a038c46f270d0086a5987470e0e128a00fcdd1003e50c400a801f00e201dc6c7802f0b161c640b780730cea0084243886080e7162c01780730cd212d4010407399c600546bd900d275203cc61d882d00e501de00f801500e2031c05d84b50172162c03c929b09ae33f2038cce3190236c433480711b1e10ac03b8d6725c23c2c069407799c6320480693a9185621ac6cd40719b62338c640807700e2034a03bc0771acd034e94a83f2818f00bc33a825725121f1c3e088031112211c6ef84b50bda0a0c1f5925c8177005403c8d7a8173005431c40af8aea221204cc47b23a501e600f80778d820a6414a827108120b94935823b209a016c828938d0b9e1c9424f407388de3c42038c575108d018638c81f0803f1d4400f40218b16136200fce5f003e01cc04c80370afa3f5c057401f8132008400f8077002a3b2405c944d00e21e2c030810d1d3d01c600a801f0c4a008404c80371fae02ec26585230fad0186095803704a1008604c801f00f201841228077006e01cc00a857d02723f5c03880b9289a3b1401080d308320f2406d825305aa031a06dc51b02b1034e04c801f00ee0d3c8de402183920e6476a8419229e0082030c037002a3f5c26581a3038e018203cc079017702e400f8623013200dc00a8fd709961f5c30183f9037d01e600a801f0c4a026403b80371d9202e47628203003201e40e581508173007c04c8077002a3b240a4407780ee3b4c0e04077806e18949c78e871d2601da059d3b50d8901c60388da51bb2336c64992ad1ae90266039801f013202cc13b8625002a0a9c76480d3017205243648ed31d0e3a4c39880b702761c0c1058d60816702640398015054e007c76480d3016602e642e944d02a207240e1932e816705247698e871d2602e418280fb1ac23d64059409980e6005400f809904ee18941538ec901a602ec42e8ec5289a03d46e840bb82921b247698731016e1c0c38081bd1ac102661098073002a007c76480bb0b56146c04c80d302920544a26810481a70a9c6c080d31bb50266364809881770a9c7648d1d01762174762944d01b603d60ce815100e207240e181cb05aa2a4451e89df13e626f407a8b8e81770a9c05d80db81a6360205dc2a71d9205240388ed31d0e28cc505858b017204ec67680db137a02ec9c38067184503ce12d8c9c80e7007c039905d04da18bc37f903e80e703cc136811d00e61fec085407384da34cc08583fd081e01ca08ec26d253e042e3de8dda81e709b400a801f1d9203cca26885d023a146c085411d803e03cc42e8409289a00547648eb9021b1c04085c151020b072408240f3802a007c764826d01e6052207dc12f115d03ce7698e891d0d036e24393c9295e3e52069cde71d7e508a063cd8d0052360c63c8d8b0522331a05bd355016e2fc410740b794ae0adc51940af9b02373c0148c9719be3f7c6d540779ee604da039c24300e6404a00fc01f096101c633a86691afd018601b90c72085007e72f801500e2007c03086f51bc205440bf8a010386062c3c940619d262b3c35385c10c5a02bc13680611cb2396c2ec90c70219007e5b5801e80c73e74251406180c202bc0a68ecb08f61a9c6fe92bc80c300dc0f9814a803f02dc136825300e2007c0f981ef1d9e113c057806300c2012c13c8f9d069a1c2c17490910bdd018e00a826d1d9e1d340f980af0bf63c8406d821d00c618fc03b401f816e09b400a82a700e2007c063804b1b02376c6f68ceb0cda0a1c51940c7815e09b400a85fb1d26431c06980db00ee1d343a383050d4a1bba03bce9300ee031a06dc1891f91031e74985b7018e154c0ea80fb03ad01de03b813081a714dc2a6845e815f123ca354077844602bc03b401f816e09b400a825300e217ec2d581eb0c4e170c30a81fd03fe007c030804b04f216dc1e880c701a60f3c965815f01b3326408e8db881a73e742518455047e17ba00fc0b703fa17042e185ab00e200542fd86ef06720c24182874d05d2007c2db812707d9007e00f80fb0f263ef200fc19d03aa150c2a6801f018e1c642f940b781b218b42e0807101a602dc76581f7009605b205bc62d00e2036406985c10b764e3400a80b7009603cc1e880da816f036400a8d81054e02da06dc6ef046a0c1c15540d98c5a17042dd85c3271a01c400a929f01b2090476581f702160c3406d83631d060b8206dc62d0b56365c2db8b5707d9036631685c127ba01c400a82dd2616036418283cd0dde0d8c6cb83611c8a0bea06cc0150c5a0b74985929f0b82170c2d5807101b20d8c2db811f01b616ec3e5411f82be0fb2086c4650a76395a038c14f07f209dc038810d023e055ca0d80370c5a079c2ee417f839206e20abc14f080a09dc038810d023e0fe403980372025053e13b928500e2043408f862d0b82170c2d58015029e3b2c0fb83a5075a0f440bf83630bf6055a0a7c277250a01c4086811f0c5a17042e185ab0bf6053c18286ef032a012c0ab419582fe04aca46414f84ee4a14038810d023e18b42e185ab002a17ec3a6814f06c604e44578157832a04f4238414f84ee043408f80370c5a170437792e50032410a08fc62d002a4aec2e085c321ae12140f68a6514c2047c5288acf0dea))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc07c41c98c6e2fe20acc58d022a3a92031c34d0e16018a070d36301c104e61ee818513c5038608e80e1023a04e4a398ca0829f11cc1424139829e338408e84731f9204e46c9414f823a07240a781cb1896199425a815918d1072e226800c829f32640e4811d08e6053c7e48ce6829f11cc7e48027096a17b40a7828f0f9a22543e08fed03660fc20e4c1c9023a03862268c99001b19942f184b5004e097c8ea84cf0b4e1f1c3df87c10e361c4443f88890f5e211c26d80e1001a10a4213824d2716210c420828b117e21dc86d85cd0c85072608e8c9908e63f240e4905319cd07263e687c1236a08cc696415982b24b5a0e0d143025905664228e17029d03e684d80f88207377c08192c90239048600a813a820736b46708ddf02b2040c0b480270052370c25b847303821a0c20a859729021c3c23984c5008a179c12f91d5112a1f1c13f887f0c1a16ac79284470a1e125432d86590ba204820e0c1c11bc105660ac8c9882d313340b44173802a3282081cddf0052370c0ac8ce1020632640b98d528383097c34f4173804e012425b858d22ae059c9d687bf2172198470b8f8104fe061c2628d2521e606cc05a8493092a4212081cc990206354a0acd14302b205ca0c4c0151ab505ce2668ddf02d300546ee41598ade056438e825d1aa608540b486e308ce07d4225913482b334ec6c7414f80920a3c90b414b896a4b5c6a1413982de4bd2081c58d022a3dac1ed91b50f82211c3e187bb0f7e385c0168049096e4b1c03492d704fe409206dc1891fd10076086859b0039015e33393e7050e22044028f8480ab05bc130808b0f8e1f1443f87fd02de183c2248570803f02ec01c8fd70176007c08684810272165c01c86cf1e2a015c02a8f4f03220aa40a740bb9aee007c05d8103021902ee05d910d096102ee6d68c99003e19846e880db002a33840ac8037029608ac12b80ba81b7374401480db16d6335a06dc01f1ba200dc3308fd7096e00bc1dd80da82b300a49568dcc823b00a46e1410382e600cc081410d8d2a005434940bba43204343e3407f84c2391c045401f817615f405d801f00fd02ee05d81c11af902ee05d906500fe047433a81c10176056403f811d038202ec33a907f0052323466c84b70b164a6c0fd8d1682b306040ac411d8382370405d83bf038202ec08e8c94838302ec1df81c1017600e403f907f03923f5c014866f18e232ec2c584b7253607ec67d41c99aea070605d81c100fe00e47eb8259090241fc1108230838301fc05d848103f6096464881c11a35071e25b8c48838319c40df90030a0e1f1c949887f0b56408205dc0bb1aed055e954815682b31d443998d930e322a4a05dc1c11ba2056405d41c1817601fc95481c083871ccc5ef41578ea208440ab40bb817635da086c8030219036e92c93ae8177377405d80db190502ee6e8802901b602ec6cd847b286e333205dc0bb1ba1036e64c8dd1246a036a0e0c7510e66374438a8675152506fe0b58715200615543e2848b10f906f63998c0f0e5d06e68a786d31015066e0148dcc8207040c048417582ea074a03fc0931e9201fa0b6c4b70bf904f63368db681330a1c25e85ed04ae15d444a87cd02d901fe049857d00fe04f4652847b0126360400a91d3002a36e46f692ad19d501fe64c8d770126165c00a819b012604f46e88015013204f4049847b00b204e400a8fd91bbe19b46c782610f263384958822b006e01fa0cdc40d0e561e9c82c819a827b024c09e8dd0833705d40cd41a38052367209ec5fb027a370a0cdc2770751065602c85168317506c092418996aa4df49fb417f915a21e4003942482db000471a4159a3ca04ea081c1390b2e420c0e781d708023f0480985b50206506a0abc7331525053e2af814f0ab905467ae8eba829f13e407b414d82e2073a09dc0291b9504de1cc81548263183c53b820c825b00a4645412b8e1e5202093cb550769047e02c84fd09f2118c011411da0fe3374830816f02d6364c3c38d1e821b095c96d410b82de38f41c0410596a20adc5b240d3898e017c92593310a6214b429985a101a60a2207dc4811c0a39540f98f66803b04b453f4011803a0042049c0931aed03d6286883520c5024e6ee809301f603d46e840939bba03ec6e88093020a19cc61b8ce319c212dc0248b130e7a22b2082cdd101f600a40498de11b86326461b8fe50f8e21fc06d84730b2e3264339805f098e2b8c7168e771b1e16ac387840d1e4a14c43d540fb9ba2024c07d802923ca370a07dcddd1ba200a40498dc3006e11ec76e80db1931024e0498ddc81eb36b461b812908de2c4c6704093812637446d6812901e5024e04984ad1ba219cc0148d531b8603d461b847321e6498c10a8d25022a29fc2a289bc81eb46fc079cce1042a4d12049cddd193237440498dad025200bc063c3bb19c1024e6e880c71ba2326404980db99c202ee25b86988127374405d8673005209947d884c91bc2370c61b847300be462c4508fe51cae492c9c1827f0f8e194c9ce887f10062a543768e77058e024c54840bb9ba202ec063c6731bbe354c0638c988177374401c80bb00b212043398749098a3efc292902d111e461429f853314fe4cfc791812d092a3fec3a08c6b0f51034e301852d0f421c140cd84a2818f12d49a740bb8ce6354c0148c89042a09940b392e7269a) (ReplayFast.packedGroup 6 0x2401c8fd7038102263398265007d015602a811c80f34b9c04f889480ab015403c800880ab022402a8ddc813f000c8274089a0ca002202acddf00aa022404f88211969022600480891931027e332825f007d022623a8e0526da498a038c05908ea406a01fd2e70f82211c2c684db090e122401f4055a37e002201fc00900724b9c0b391e8801b0a040bf8e2c801330dc0388dad023a00fc004809f00e2003401380c6807f00fc038800d013e19cc0048265004e3f949e887c70f82122443f88470c1211842d5804501f100fe004804508ce022492585250a4e1d24946809f00e200340139331007e19cc15785fb099a2ce402a8de10126363c2cb8de30c9e040c7964089813e01c40068009004e0abc2fd84cd0d222ce4049400980123262037c5e7203900fe04480b3001201c4006809f00de00fc42387c11fca2c4c62540b3a31609fc45081870112354c0228071001a027c3398f290166212c1158803283d02ce0048071001a027c339858d1e52211c42687c11e823c0c3fc87ef22ae3fcc7128c7b18b209642f38e2d049a0bd459e4089808a0024038800d013e19cc2fd84cd01660024038800d013e02240138c6923da312a044c00900e2003404f808901720eec63440b980e200348f6809e81130024038800d013e19cc6258cb704ca02249a6858d02ce02e2059c467055e017c26388a12316492c9989383044a04249ce92d104fe0abc0598a0b07ea399c790832f147a26f45488a571d52045c1b381a11c9231a2059c067137a0cc419c832b14ae2a4451e8ea906ce48a40a189de8013002408e406f80e200345f2809e807f01c4006809f0ce63ca2004c0711b5a01bc0388029007e367401f81290166034c0c08071001a00a404f8cd700123622094c0b319c6034e038800d0052354c25a809f0ce64b5c423884b1e061fe444481288167066c01fc03f00e236b201fc03f099a027c2fd8071001a0abc3488473012605b40bb81810b1604c46c7403f899a027c2fd8071001a0abc348803f01661334038809f0bf60034157867301a6052c423884b1e061fe4444809f096a01c40068673005204a2069c157012502ce0388db6807f131c02f8691007e12b42398445088e024c92593310a62145429680d31c9a392c0108f61060e338c96a92f9016505de0b692630a0e38142d58071001a027c72a8e6f04a6057c0bb8e2f034a21e470b90110b1a32d20bbc09f00e200343398d570b1a4d0a094ce2d22c21af436d93f503b604a2098c09f00e2003433991eb108e3d047818130827b019c4d6412990e64a3a04fc029013e30cc014809f1b96397c26680150052027c6e681291f92119c038800d0052027c0bb8c8a8253027c038800d0052133463f80151b3e12d433682af0306358c1a1409f813e30da057c0af0251027e6ee9473013e01c46da409f9cbe01c400682af013e04f4642822719a20a043518f34827b1334038800d013e005409e8c830132333209ec2af19da334c6438049242e009c3ce409f80e2027c6da4129896a19b40e487c8813f01c426680151b6e027c038800d027a12d423393310252320a09ec071001a12d43e48c828253172401388aa813f133400a8071027a0032038cc37013e04a403884b708de50cc9484129813e01c426682af02523382004c2630e3a0024a3a41c988ce4c4499841b1a55a301a038c071186d05eea0481b080e3072404f802b08de17ec21184b50cda490c03891b1108e212c44486c30bda05ec27a848c82f70a0c0bd41c9899a041a0bdc5e9091a191c32286f90b3a415a0bbc4b50f91041e00a8dde8123067c5fe403b807605dc73081070121027e04f8d76827719a46e7409f813e133401481d3027600549648dc48277074c01481cb013e003423781cd02f6354c18a813b21ee00ec689417b88de073c87b803b02f612d40ea417b84e612bc04b90f7007622840c3918b052a017c263938302f6065c0a284a30b4a179499884650a7614d40e493cf248a29a4426850d0fde363c695823719e5073e23790e3039d074e014809f03a64b246e141d78a1a34920e9c00d03960734237902f03a605dc0eacd57062a34a20e9c02b08de12d433291b10a1a05dc692409f813e33820e7cd5b062a34b204fc00d039a00ac2378d53013e4cda0e6c3190397003426681cb002a326462b8ddc8397072c0068c991bbe11bc25a91371aa64ea408e41cb801a11bc0cf8c98829f29d4050406f807e12b4239814f00de38120e4c6892235056612f84ce821b05c4097900b06e2073c0e684990b2e1afc12880eb001e177a081c10d0c9a1bb497e40f988e6111a006c00d1aed038626686610cde024a006c00d186d01be7fd85c506b500366d693631b5a040c070811d0396072407c84cd00de4ea4226800d18cd03e69d484732496149426381590b1a4f3c6aa80f916dd05660ea93a908e6492c29284c7096a074c0eb818702b1075e239924b0a4e4cc47b08299170e18dc7268ef883ab4ea4239924b0a4a131c25a8fcf1942074e255827101f2074c22186610a0e410426d90910c66211c2b0857e83a712ac07c8d5c839713340e5866500de4ea40e483dd03a64a2c7e78d8f004e3bda0e9c8470f823fb463341cba75207241ee81851142061c0e58ca102b334b40ac8d5a839711cc26384ab2496149407c84430a5a08544ec40f98956)) (q (ReplayFast.packedGroup 6 0x1a14260859509da12a464c409d9932195c23390ff1aa5004e2f382590502458443c8e170fee02746f981872905003661b8dad1a4a00fc00680d50026027c59381a280270354006803f013e051c6e584830026053e340927280273cbc3e287fd02c2004c9e58dce8027004c6c04147801a035401f809f078202140bf8d7681eb053c6bb409f813e3edc5938d5a813f377404d819f08ce058479787c50ffa38246f080138a1a442a006c00d0026326404f8d2d095249947078483164e47c470e830119fe33d4707926525d23e84695409f9bba003464c8013013e03065938d52813f1434707825324ca057c254848323e23874330809f1462378204fcd810e2a442c42f887f1ce900c6376855e8027284464c400d8026006408180d5013e006c0198051097601c40498259018200341ef82750011003602884bb04b241540d8800d0f9a08ac2d587f9040e076488940138032040c05c80d5003609bc1358e51091e1254018902f02be090c004801308ce062c21d882f107647642e480f50cc20b7c1728ed1028d062e12185ab1eea08147f782e70a1a043c2c840d581aa30da095c671037d03566d6803f038e07046ee8d771a4a2d243e287fd1f76149c59392bf0ba2131423c8037013605ac2868d532796378434c818b0b261a048f88c7d090e125406a812b0b09071e0e0803f038e2ff461c84a90392308c23b91f1183a28c461e41c98952165493c41c7a07232620e0c03f270230da027cd6d009e0b2a049c6610ce2024a0d9c6a9101506c612c87fe82b3179c0ac41a995da2f120d2c16d0c25068e6ad8d4b1fa634da0d0c015098204942f881a104ee04220d0cd6d009e45ba074c36301d1066e8308d7a832b17c400a84c1067e45fa0c4c4792055060e40082c4830327cc4f382c313d105fe6e1814f9fa63262079c3e90e2a216a001d06101e5000625e828f1a06097c0018001029d05de1478d0304be000c71192e682e7457c004416d8ace15a494e851a82d33fec7cf41578362308206dc17901b5052e18393da821304248b841438ace476a09dcae1002904c657e8014825b23cc00a4129a7720052093ce1f0029049633e8014824305c4093411f8c061cba08ec49309cd045e14788968217038403a81028213129c00a400980123632083c0090cf1040e0048dd28203002468f40fb8012359207cc0091b4d03ce0048d9881c300246d240d3801234fa05dc0091a1102e60048d1a8167002469040af801233c2053c0091b5101ce0048dd480e300246ba4055801230d201fc0091ba100a60048d4e803b0024688401b801236fa00ccc930013133403880151bbe00a400c802f0036133400482af003e19b425a85731aa5006600d80290032007466780af007d006e004851f003500a60048c990036443c08e401b99c20066059801b0132006200dc029001200dc25b80711932006433692d7083609ea00ccd77014e01c413680090486026c2668055033e119c03990051cfa0064953915f003501ce02a80a700e209b400491c7005206749ba8073235e1f143fe8de10d1208541f28d248053354c038801d099a002405d826d048602e4014803728fa3f5c23390430276482c0238fcb108a205416d40c78b56513a05cc689229102ce266810700e1029e0048fcd00e301c46ee4089808e389a038c05500e21334004801f246a03cc6bb4071801200a45738dc280ab00746d64013a05e09ac009403f8346007602a84cd002a377400480b3237e02e400e80890012133401f801f014e32d200ec0b90ce60024059805908ea133401f801f00aa031c7f88fbf21820404a0d84c509a2029c01c8c450b1a46142928533038e01c400e8a7f267e4f347fd87410c92124c6238723068d02e601f80a7197d02ce00480b9099a00fc00f8d53011202ca05cc009025a03ec0148cd7014f133402a801501a650cc00480b900aa031c7f8822b014e0384069828104ae059c72440c7898a13442e8805908ea031c7df40a780aa1334053817281c300fc2668009003e0154053818881a7015401f84cd014e00546bc40c78072031a05cc0a7099a048402a40a7814e015405c8009098a13442e8805908ea3efc266803f003e005401c90c11fe20404a0d8525230a14fc070801d19920fec0d440a780aa02e400484c509a2174402c84751f7e00e405380c7895a381493185c5023e0d6c19240a780aa02e426280a7099a002401f801f00721634285918517021ad205cc0b323da029a059c029007e35c2053c4cd001200fc04fc01f1aa500fe02a81690012015404f80a7016620741348243201a32dc12f8029007e335c33784750e9250fc05c8cea8167029c04f8009099a0abc02a801500ca12dc1218269016611d402c87491f7e4194a1f80710b56171429f85e704be02e429c80c702ce163438f8fff16ee2ca438d8238818f02146af91830b163ffc5bc81bd26e902e600486830dce2df2059c0a70012090c04f8029096e179c12f881d1aa61c7c01f866104d2373c5be81b304fe34540168894814f027c004900d099a015400a811d16b6419405c8ccb196e029c2c680b28173027c004811d20ca12dc6c780a78012029c6a940b3890e042a04fc09f1a76326204fc00926c6090c02a809f055e00e409684c5032a50fc80291ab024a14cc29c8fcf07ba0614583829b15a22bec3058ab0813f) (q (ReplayFast.packedGroup 6 0x30ea00cc08d019900160068ddf006e001400c84bf005a3eec29c8e70805b001400c93810c6e00b40008db5255a35e201bc005003200dc0c44049811a30da016c019000a11dc25f84a502ca00b429684e8805b001400c84770075001600280931aa5001606684bd00d200640b0802d011645543df87c31c2e1f649bb847d008e00140248c31106e00e4818807a811700b48aa87bf1c2e022688380cc80d301a404580f900d2022400c802d22aa1efc70b800b1b3e12f4147905301423a34614408981c203e404440e1811202646b74089801a371c0068161033501a60708f2f0f7e385c88380e1097a01a479787bf1c2e41d42338d6f20a60a3c618808901410386219800b1bbd01a614092ad1e5e1efc70b8e210866002c6e6401981e2006495680e0803300340398019012600a200cc0e102e6038479787bf1c2e03d40b084bd00d201c4138828f0142001400c805481c303cc07040f9851e140a07ac0f301ea4e1408140f5800203e200cc243003103ce03480f30afa0152034c069001a414c03940f382060004078c00d00e503360068dde812700340498dde818f01140b4850f1f49024e027808da29646d2045c00d1b6d01a63e687c12369013e01f8b27186d006e3459334803346bc3e187d9005a14347fc80c70199005604587c70506199c43f88030f5e38bc1628e330b562d12006c00b001a00fc26092ce8027277c1d08a92801b004c042800b007e010c9ba8013001600fc0d5804308fa00346798d59005a021c3e287fd00161294260812709d235542c48018801b004c00a800b007e06ac021847d094a1304027812709d216240068d271bca30e46bc811507d23daa006c1ab0086006c0068cfc803711f425284c1003646d2027c00b0356010c25284c1106e0654283850f0a2a013c6938de50b1e3d8c14991e2809f002c021804f236a022c1328cfc809f002c41b850703561f143fe910b1bc1005600a8d528033002c38a85870a0e00ea00ac03f0026002c260801500320dd46ee4019894a11f4260868509ce16242238b0f004a141c287851522aa1f143fe8018802b002c23e84a509821a1427385890356010c00a915700371f143fe801b007701147d2401b8a0e143c28a80198b02158426a4015894a130434284e70b124ccc6088c3d236a1c543e287fd2216141c0348b0e80273264005803f08fa498c28a850f094a13047b184a30ad205a2005c00b0036004c00c8595025e4dc423b808d06120ba2009c0130036002c01d80188027004c00a810b003500ee0868191031a0ba200dcdad003200fc23b801b024e377200dc03f0032004c00d8d5308ee053c0278d768037354c1578019007e11dc04d80130d0a028c00586370036472c0b387c70f8a21fc3fe80931bc247c401d8d8f04ce1c742f38ae30c1a041c2d685af086a222c2c285630aca210a049d1cb0f8a1ff40b3858f22163e2421a84870ac2535481393bb1b1d006e00d8c368077125424980b5098a05e47f4803b166a13ca030c1670a96273475489e080370064285800a8033006c6ce8013003600640928db500c23f4c3428d6880c3038400dc019024a1984009809300361a046e5802f00c2373a00dc01b0127006401f80130cc2049434286811fbe35f46c0802f00c31c540ac404fa796378200cc0f31b3a024c00a84c10be201842ca812d08ce03c4005812f094e013c00c8b4d0015013e0278015094e17c40d081310c5616e41684061802601840798093002a13042f8812708ce42543df8d4322ae30b2027c0150982129c2f89371009e0b2c0e2862a81e7370c049801301e6119c09340f3802a13042f880f280c3024c009800b00c2366c00a8b271a82004c21b80150982120c9ac8d6680c300bc07a8015090604b42c484a7098251a42f88dc90b06128c6c7856100c103d600a84c109064d647ef8d768127004c0498dc31bba021407a40938026024c6d6809b033e370c2358c368127002c1a0803e80770d141e98154803304942f8804102e202d49b8801904a24294031816d03fa42041b881e90b52174c0c69250802700ec005801325b2326200cc1211c8a36f45c140138076047400c8015020604ac004800b02fa007c00580b5002a015438e80710126004a095c4d700150476005803b28ee0062067c17106f5032e05a804102f20bd49fb93b701b6030c2a2811c8077326404d803b001736b40058d24816309b40b6400b819e002c00a84a7098204940658595016204b45bf84671916005426081250be20782065cd530016032c0938467220503ce441909504a620bc36f81308197032c69240cf801650e400a84a7024a17c409685890a1a3fe48da816b0b5615ec3e240cb801600540658127090611dc61840cb8016005426081250be2049c23381e0816312a498d400b9b5a002c6ee409d88d6372a03ac03d1e9501a612f94188017002c692400da79634aa005c03f001a0274286907508ce002c6bb80d5029e3782005cff9236a1f143fe87c30fb21eec83a84670b5605ac28680850056012403a8d53022a442c03480cf0196378411582e70162002c8f882052186124c134833d20ed0356132812a813b00fc006809d01aa326425484c10b2a0724274846720c620bc70b8d7720aa370a06acc990952354c286811521fe058c23391f11aee378404fc58f01e50276006803f013a) (ReplayFast.packedGroup 6 0x151405085e1017a4494a2e40bd8b0e3cf43034059800201d406680d901c21d3405180eb0986016c05880bd019616ac02c8ef90e660392065c00100ea130c02d80cd0196016616c82d700b1032e07580d9017a01d406680e10e9a032c75080e4819703ac06c80bd0e2a0334070874d01962edc5f4875f17cd032e00080d9001201d427184e501461654261805b0162403461b81b3023e14ac369855b026a02ea03ac0cd01b203843a680a301d602c403a80bd0292100c39981e50cc6377a05ec001201a30dc6e78db923ba3292051c0010986016c066814b0621016600084c302960b4ca1d8f7d09e100260008009019a0364065874d01d6130c02d80b102960c4405188b32316469c16682d30d4e1aac3979463193202f46f0871500b102f677c8b5a814700045b3900d186e028c6d6846b1b85028e00080eb16ce32640518dac80130004261805b0296033418880f101b2032c277846716ce03ac05880e728ba03cc05180bd1b7200246db40f3a8ba329463480091945039e00084c300b603340a5926b0621032e00086852592032a06cc0010986016c066814b0d1a164c06c80e681e300040c78595113103ae0588ddc8197000426184ed092a03340a5829d0cb64f4c06540d98002130c346805b019a052c14e841101b1039e18884110dda416a070c0010986052c34292c9053a02b42fc85db0d5617dc9b940758002130c03a40d984760b8a031c0010716018a02dc00100b6065c05440cf9f5a000205dcc991aa636b46e190cb1a4902be00084a70ad202ba058c00104da38e426193590a6a15040a180bb032e1a2c25380cd029602c411d80a105ca17d4a1d929d040902ee00080cd0986129c0548017019e018c0aa815d094215a400084c302be02a400790f7002e4d642338e390d16129c2ca854108fa164c2a7854d030a03b455f918d0c6218ac05d82530b560362067c00109860334054805b019e378400084c3094e04ec066868b0152016c0678021002e02b4070827127ba18b47fe938f059e0d8a070c0010986129c09d80cd0d1602a402d80cf00424d6471c801701a6036e2a6814881a70e1409b40cf84761c5a066c00109860a640cc80ac8197000414e86850cb102f605e8d42818326f44da82c3135d02f60518d5a809b0994026406980d213a205dc2cb06c5015e26180a909e23eb414f80568173063c0ba40b38d0213047d892732332119c826843d02be420a057c5f50141029e52992e913b1028626184a280c7018c0cc83cd0159026e2c98b668133095c14185750305024e364872e8123128424d88f7031e005c056815d079a4122046c47d2779022e2ca93668113101472e40878986473a03ccfa3276501d625294a880e711ac83a4069807e0186261800080b306ec5b487651709015e05287910282087c011405587aa0b2a028d1690e9e0f5405640498da6047a023c6af24e100de35491c8805b05e407540298ce2056200eca0d057a288a00dc017001e039a000c00119c100662539366800b130c7c64001800200fc941803f0052006c34394a5186e35dc0668019003a22c43e7883f0f761f3425e803f005a349402180051b5900b600e801b003200fc87e8af11b5900a66bb80cd0032007445887d10fda006c1438001007e37841f4866b23f6094c7988e0f1a4a30dc0b1924c803b006c0668d77003200fc00084a91b8640e410d8c371bc2404433587d310062ffc25c401b9bba00640668d7700ae00fc00084a9097100666a98001001b01d401f400b983a352c2358d4280131d44331858f038500060008c98800b20c4212802b08d6000c52791c112121b5c21c859d02262142001c46b08750006000800d001601cc00580050172000c06780090006090c0058005200a02e2004c019097a002c002801d1aa604cc00440198016001400c8167003605dc88381010f9a15f43e091af0175006e09984bd0016002614785ed00f2096c9fb80088033014425e800b000a02bc099828f27ee00240b7825b20be0282005c0cd0036001469280c11b5a120c7778047097a472c3df8e1726ed000e005805908f63bbc001400b8032000e0058002803f02f4840878c801710cc00580051a5e4ab467f401980060064956843300163f7c6e340198b06000c219800b1af635848af8003800a000c00f8043003233f200fcd690033026400c4003800a007c01480bb01f6000c0694029800a07ec05c4019801a001400c80b303f6029a00cc00d1b62003400280431a5d000e0b3850b0005000606680011bba00a400c801b808600146924019803200dc6bb4019805a00a404d8b5d005a033400d8049000a33cc014809b02f2006200dc01b019a414c87087cc8093457c6c7402d8036033425e81170036009c066802d0052001404d815f0092343400cc0b500820bd426b93f7276e030c00c404984b6363a01bc099019900a600280b9006e00240bc84d727ee4edc17a8061005100de00d8027019a05bc016d14b010d006e02a80cd013600b40ab80cd009230c425f8069187211dc016801b0d1600dc04d915f0196363a034c001019901260668001187200dc04487cd0f8200b4034808501364864024826109ae309a034c089005a1f343e091cb183500b60168c2c8093308c5ac8090806f0014609402d800a010c608401981b615145af4005800a01240028019001a)))) (q (q (ReplayFast.packedGroup 6 0x1bc286935301aa119c87880d909dd01be0378d3080d7047413281d7016500be027811d1fca1f1c43f82650b2a00bc3338ef7292e363c6f0840d017101160198c990b2a011401e8d2e808b013c03980451b9900ae07880ac800f326408e80070b2a04a46ef400780d600ac003406b894e05f2015c4a70cc2022a003c5ed02e617ec0158257251215d404c80770506480c84f87c70f7208bc11686c30b561ebc127824d0762001c0ee806b0b62043c4338de10f6a0f840888d8f072a349204bc22b021e3fda04ac0b10135016601f8033801a00cc002c4a9000900ce2548033012a47440308053015205042da808d00b101c604b810304b201c204bc11d04b20374129811d0952025c12a86f081bb037412b80dd04be047a06fc06100a602840468bed013e02a206ecca104b2039a06cc13b0c9e05fa065c05b025a0c42064c6fb27ee077c09140ab95462a841618a9e814f0c1c18281128143018402980aa813f01645a5806280cb019409f409b80ca03d2031c063186d016602c8c368103020461b408d890630da043c133186d00ce0198c36806b00d461b405380a630da00ac2570029021631281a480ff05bc03f407d8ef6483a03dc06109d901d603084ea80c7014c03d405980a601f202bc3cb009b0cbc080404588ee051a021c595007b04bc078814c807748b498580ac807303ec0048070806f0494084400b80be002c21080228017017c07085ea800b398496a803d1cbe3994a618009007200140fe815100c2016c09e8009006e14ac73680650016018c01d806101ba0594199810a807701940218177009a041a002c03d027a019400480390016018496a805b1cbe3994042800502da2ed4058812b0075001603280612986016c042803d027a002401c800b1cbe3994022804301be032c86380a901e60514251864b000a1534043404380c200ee02180551bc20d8c284805909ca299c8c1803a808b4b5401e8e6500c20594083816b0192032a01cce652986018496a806300b6397c0328045010a023401c80df03de015c0b2816a80af0184021805502ea0364233805709ca0d8c7b78a5b14aa17fc6f540578a12378201cc06500c2016c0428e652986018c96a803902da2ed4058812b00e900e6a618e651cbe4b5402b803d00c2032c0648038811b018402d8065027e2ccc0bb833900e9021601e813d25aa397c030860316761ccc39a859301921ba435486d50a56032c2ac80b1024d011673294c300c24b54031805b007a04f472f8065001207ac0fe8e6d006e03dc02b8045027e05dc19c815100eb018403a80438b26032402187a480eb015407e405780c2001404385930a9a015409c873301d101160f9806100c6002402285c71d761b2c01c804d8b261562022c06100c6168c7ae80a100720514064815d015a05e406e404380c201443828569014100e60af806100aa04e40ba80d909ca029c52e827918ba296a004c4a500ea00e461b808d033a002472a8e6f03e611f40b4809b24c6151409c92d501b1002664c8043010a02340ce9375008a01d42e1808d022e34b49e58008808b1294022847d088a141c03a85c3011a00e461b811508fa023401c8c3700ea16ac252811d1bba027c0268de123e2377a004c47d007230dc03a85ab009a129469891f11a5d0006000800900ad02e605c800080a30144000409b81360002053c009014d060e0048791000105fe459800081430284000417da77e0002048c0910001022e0458000810f021c00040b38166000200cc01900010016002800082f705ec0004179801250a20bbc0091f1d05d600483e28237046c00041739c2200020b8c00915dd05b60048ece82d700245d7416996ce00020b2cbe30001058e00483f682c323dc000415da46200020abc00928b50556a47800081ff03fc000414ba70600020a3c00923a600020a1cf61000104f672180008277462c000413980124ba209bd199000104b67d880008257002479041278012399a055c0ab00010486004868e80bb0174000411f801235f208ec0091aed045e0048cfe82270024152410d85420002052c0a50001042e0048416820f002420e41018012107a07dc0091ad101c6004807081f3002413e40f580120922029c053000102b60568000815302a400040f389e20002078c18f000103ae0c9800081cf002463a40e1898e000202fc05f0001036600483e3019b26d4528806713f900e623f8038811b0004252808d1aa5031e0008009018d032e00080090412431c0ef8790818f224c7ba87908163000402e821909e1028e00483070616107a02ac0010a320154056407588fa3e7a02cc0590ed21d743bb8bc280b301643b2877117e501665df8757178100e6000803900a6129441b91c50a8a01ea01dc1a90ebe2eb2016c8a10001002601f928300020024016811b0a5a130c02d814b019a0c4401d80b51ea100ee00080d9016200b445992c90986052c2ec86a70d561cbc8c58e4d00121654075803b28ba04e201dc0010986016c0a580cd1df20c42016c0010012165405180590a8615441968075005a403461b80bb0a86153401d40bd93a604f44e340758146016419680090aa2150c06c859501d602c4a2e8733010604e202cc00900ea138c27286610146165402c804326ea0004004858901b203ac261805b019a08ec02280c71f3e3e942b485ab0a0e) (ReplayFast.packedGroup 6 0x403884a7002e004c1298e6517da010408e8065029201b4272806f18d1007603084a70c0634cc94e81b70c25006e01f800100e2129c03086030ea2094c00c8ed90109006609880330305004e0008257023900363a8803f000201842ca800d01e2013405c400d84a6018439984a70116180c30b8e9f23360582000c03f001a165401e8000801b007401f8751001a129c00b80130032187c04440198032004e3a8800d003a09dc083400d802600fc000801d00c21d44006813902ca041c051812300360322006c013001a000400e875100321ccc1d08041016a030a00cc001001a004c00c85470aa6020a00bc06100a9004e006801d0ea23a4c00b8013260a006601f80610ea2012c07284e100a9004e3a8801d0026005e1c78106802700fc25387511d2600740308013073a012c07281250041004e01f84a700c21d4405780551d3e0392006c059007e000400e80610ea2003400b8013004a154402b801909dd0096000803f00c200343a88017002602d401a807509de129c2a18025023a00743a8930503de00a201ac001007e01840068751002e004c00e801900ae150c74980830001009602080ec80331b2430f81bc80271d4401f8001003a0184009400d807e000400e80610ea20034009c0550076129c035874b181e03e2006c03f000200740308751001a004c03681490602046430f84e3016a012402080ee80270e5c083400d807e0004008801d00c21d440a980e502ca041c051800d0246004c1de4011811a00d2000c011003a0064043803f001201843a88001004a015401d881100d61d2c06f86ad0d4a1aac18d80450096138406c84e324ad011625384930012018409c8171005e00341c78331008a11dc26f940e808b02f402785c70dc100960008011003a0164043875101ca04e49ba8a008027019c02289c28003004400e8019010e00fc0308751002e004c031807700ae01442a8854d0a860e6c000814b00a6047401c80cd07d233cc03e875914de459c4e04001807e018402c805b073600243a8831100ba02c404080cd000204741f4802503fe31a413b8cf300fa1d645448a6f14ca10d4023407d9482270c0628a7080ef004c3a8803f00c201da031c013007e01843a8806300ef00ec03580ca80c700fc06f803f00c2007400c808700b6057c0098751002e004403180b103de033c18883a7079a02b2031c11d007e1d440308087002e004402b854d0aa2016406683e92419004e043805926ea0cb419b8305060e1d4401f8061010e005c008801d00320164031801300ae153408e802909c601dc09286110946044c0a280ac80ef198419b8339010200fc08e875100c2005c06683e918d200241d98d5b23060562014c07700f9004e19686eb06720cdc1828751007e018404380170022007400c80590012015401d874b094e1aac2e380df218e047407986510026137c06683e91ab632641d991830051004e08e8059007e00243a8807f09de004c1f4846702ae445c64c40638ea20e9c4088050802f0ccc0174011803200741c683a1072e0164043803f00c21d44031808f00224dd47de40118ea200fc03080630926129c04c80090372138c270806d0072024c355801101fe0ce40324011817a155c0278017002203cc8d3817e813300fc03080530142023405492cd013d023e01f80610c061d4400e808700320e5c03180890c3e024c1d081d100b24dd2044c03f011e01ea00cc087003a00fc0308751020e022400c8ebd0e66129c031808f81b601d2044c03f00c21d44044808f09520152047c0890ea2007401f806100aa129c07c40898ea2021c083805907ba06140284087807e001c0048dac80ff00fc030875114a6015c52d803b0ca21db452b407d811e283c1618a5a80ef023c3b7875514b901be1f480cc80333af400c873280d70f5c08680ac80c74bec2dc80ac80af015c52e8a5b0eae294a02bc05715361dc454240578eb21d94541405193ca27443ac89e2809f057c0ad4035810e00d4031404d8152005c0694039866e025406f401d807e0134513801d14321d8c3ac87650ebe28845128a1f14463f742a884e5007100760268a27003a00fc0308751005e003419883330072288c3ad875d1442139450f404d807e01843a88055003a00fc0308751009a2884270804f1432015c01783310071013e01f804d1442138c50f84a70eee1dc4027404d807e129c0268a190eea1dbc027ca2300fa2892026c01d007e01843a8816300ae00bc1988a2300721dcc26f8a1e807326c44fb8a1b00ce020200ec03f001201843a880070072013451388110076015409b8155094e45bc5128211080a0e9450c8329065a1dac00e404d8e7201342ca803e8027295c009877114fd013650f8a270eba1d943ab8a23143221745124047807235140148d46808b0d3c0178333071e0e5c4df89b30c022702021c219013500ce02e805323363dd4194809a805f0594080400d82ca0132003c04f023a1654017800900c2003402f81c9027611dc0bf811b25da149c0a58c99000e09fc1128b870cc203648a88033234e048401886ab0dda02240288f5d0f4900ce1ed840500fe364a018d1a70242011c018400d809e16540068c99000e010c01e80328087013c017809d20e900ce017804f001a001c696402f8066326401780450086013c08e8fe50f8e21fc132859500d6)) (q (ReplayFast.packedGroup 5 0x3f940b387c710fe200c00780110002019c13f8143030e007c0028ddf240615dc8f34025804a006a011c661003600340114025801a009200ecddd0036002400e803e804f037c01f400b801600fa003c007007d00960a7803e800300040bd4023a4e600fa010c069007d007e00081b4803300041be4017895200fa002c0051b590056002801680230004163400f80020b22006c477007d00262c9803e800b002401f4001800200fa001c027001a000c4848097202d000600d8019003e00043408687023a0f7c0ce800f000a0042007c11d1b1e32646ef8ddd02ce010417a80148003007c08e802305860b042c983db001e1bb43d5813500320f7c05f8025005206b44df8001153a00840554001865200044d94029804a007c09a801907be02fc0148aa706520004552402580320f7c00f80bf035e00a41948a81000228ea011c01f001e04d400c8593137a06bc53f400f803e0044007809b00ba085c37d400180022c62007c023003e04741ed8593003200ac3d4800f07aa00a40d681af004a00bc052802d018100be00c81a707b60602016c0d1043e048a012c3db15ad003e00c811d07be164c1ed800e80430e846c7400f804a06b43cf8d8f0742003c15e80208057047400c859307b600aa011c01f00220474011804307b6164c3d58019005700a40d792730aa60302014ca05058629fa012c02505860aec597402597160adc5a34023814202541ed80b70239008615982c11661007e02c8019033a037c00480bb0036018402f817f08ee04ec112814f03050076253868700f5006e0008de08033021c6a94017800236e2005c02d01d6018402f814b027616640b9800908ee05fc08d92ed029e08945c3852522a21bb4841803123e6038c06b800a802700046af400f801e041416186b6801f2cac59082bb1645003603c9446800300340008253007e004c0078071094e18cc2fa8090801f00fc00d8019001e03cc006800104a600fc030875100e2129c01b8017014e00bc0724019802600340008253007e01840388037018e02c400c401b80260004129803f0ea200e4749820480270004129803f001a01843a88071094e00dc2e08017003a004c00780f30306029c00d81610145006e3a886ef003500763a8803f000201c42538017001a094c01b806101623b2c0c18053012a0cbc0724013807e0184006800104a601c401b84a70ea2004c0c18f7d1d2600741938179005600ba00ec751007e005c00dc00d01c9004e01f8061000201c425385bb0b8201740ef801f004500360008253007e0184038801b00ba04b4058800d03be0074063400d8ea2006c1838e87001a028c01f80b1061e) (q (ReplayFast.packedGroup 2 0x1402c8c99000e047400e8fe504ca1f1c3e188230f7620cc00080731a4a354c001816705ce0bd40048d8e800300046e140098e3a0062000c11d000200240098007002900260058d528003007400087eb0f823f940044001800200742fd807080030004004c00d003632640048017004100060128023003a) (ReplayFast.packedGroup 0 0x4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32659 : (runProg 6 (evenMask 217) (s32659,get4 s32659 0) p32659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h47 h52 h72 h77 h82 h85 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6673 u47 47) u52 52) u111 111) u116 116)
  have u89 := (R (R (R (R Z6674 u47 47) u52 52) u111 111) u116 116)
  have u59 := (R (R (R (R Z6675 u47 47) u52 52) u111 111) u116 116)
  have u123 := (R (R (R (R Z6676 u47 47) u52 52) u111 111) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s32659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z929 82),(R (R Z4790 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1642,Z6731,Z1642,Z1642⟩,Z2766⟩,⟨⟨(R Z192 u72 72),Z3817,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1151 21),(R (R Z4886 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1859 108),(R (R Z6996 u47 47) u111 111),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2893⟩,⟨⟨(R u91 Z548 91),Z4156,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1371 27),Z5163,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2106 121),Z7235,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3137 121)⟩,⟨⟨Z711,Z4644,Z711,Z711⟩,⟨Z1528,Z5506,Z1528,Z1528⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z7684 u52 52) u116 116),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),(R (R Z4809 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,(R (R Z6824 u47 47) u111 111),Z1658,Z1658⟩,Z2795⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3861,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1194,Z4955,Z1194,Z1194⟩,⟨(R u101 Z1901 101),(R (R Z7031 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z593,Z4332,Z593,Z593⟩,⟨(R u27 Z1402 27),Z5313,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7270,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3186⟩,⟨⟨Z781,Z4712,Z781,Z781⟩,⟨Z1546,Z5677,Z1546,Z1546⟩,⟨(R u121 Z2516 121),Z7740,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3311⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3661,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1026 82),(R (R Z4837 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1755,(R (R Z6879 u52 52) u116 116),Z1755,Z1755⟩,Z2824⟩,⟨⟨Z471,Z3886,Z471,Z471⟩,⟨Z1216,Z5091,Z1216,Z1216⟩,⟨(R u101 Z1987 101),Z7115,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u77 Z645 77),Z4464,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u21 Z1456 21),Z5387,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2260 108),(R (R Z7448 u47 47) u111 111),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3239⟩,⟨⟨Z810,(R (R Z4749 u8 8) u72 72),Z810,Z810⟩,⟨(R u27 Z1571 27),Z5751,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u82 Z2585 82),Z7773,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1109,(R (R Z4864 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1814,Z6934,Z1814,Z1814⟩,Z2859⟩,⟨⟨Z501,(R (R Z4036 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1251 u72 72),Z5134,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2049,(R (R (R (R Z7163 u47 47) u52 52) u111 111) u116 116),Z2049,Z2049⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z682,Z4568,Z682,Z682⟩,⟨Z1509,Z5454,Z1509,Z1509⟩,⟨Z2276,(R (R Z7639 u52 52) u116 116),Z2276,Z2276⟩,Z3272⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4765 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1621,Z5850,Z1621,Z1621⟩,⟨Z2700,(R (R (R (R Z7845 u47 47) u52 52) u111 111) u116 116),Z2700,Z2700⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z933 82),(R (R Z4794 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1646,(R (R Z6744 u52 52) u116 116),Z1646,Z1646⟩,(R Z2776 u38 38)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3824,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1160 21),(R (R Z4892 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1880 37),(R (R Z7004 u47 47) u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2900⟩,⟨⟨(R u91 Z557 91),Z4216,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z5176,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2122 46),Z7249,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 Z3144 121)⟩,⟨⟨Z729,Z4660,Z729,Z729⟩,⟨Z1532,Z5556,Z1532,Z1532⟩,⟨Z2435,(R (R Z7701 u52 52) u116 116),Z2435,Z2435⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,(R (R Z4815 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6839,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2799⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3866,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1198 u85 85),Z5073,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1935 101),Z7041,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u108 Z600 108),Z4388,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1422 91),Z5320,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2211,(R (R Z7285 u47 47) u111 111),Z2211,Z2211⟩,Z3197⟩,⟨⟨Z789,Z4728,Z789,Z789⟩,⟨Z1550,Z5705,Z1550,Z1550⟩,⟨Z2537,Z7746,Z2537,Z2537⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u116 116),(R (R Z4843 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1762,(R (R Z6896 u47 47) u111 111),Z1762,Z1762⟩,Z2833⟩,⟨⟨Z480,(R (R Z3988 u8 8) u72 72),Z480,Z480⟩,⟨(R Z1227 u8 8),Z5100,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2000 101),(R (R Z7123 u47 47) u111 111),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u77 Z651 77),Z4512,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u77 Z1483 77),Z5401,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u108 Z2264 108),(R (R Z7456 u47 47) u111 111),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3259 u123 123)⟩,⟨⟨Z819,(R (R Z4753 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1585 91),Z5803,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,(R (R Z7790 u47 47) u111 111),Z2594,Z2594⟩,Z3380⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3776,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u82 Z1132 82),(R (R Z4869 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1819,(R (R Z6942 u52 52) u116 116),Z1819,Z1819⟩,Z2867⟩,⟨⟨Z507,Z4052,Z507,Z507⟩,⟨(R (R Z1328 u18 18) u25 25),Z5141,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨(R Z2059 u72 72),(R (R Z7168 u52 52) u116 116),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u46 Z687 46),Z4584,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1513,Z5462,Z1513,Z1513⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R Z7648 u52 52) u116 116),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,Z3276⟩,⟨⟨(R u82 Z914 82),(R (R Z4773 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1626,Z5862,Z1626,Z1626⟩,⟨(R u37 Z2712 37),(R (R Z7849 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),(R (R Z4798 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,(R (R Z6759 u47 47) u111 111),Z1650,Z1650⟩,Z2783⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3835,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1167,(R (R Z4898 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1890 101),(R (R Z7011 u47 47) u111 111),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2908 u116 116)⟩,⟨⟨Z567,Z4240,Z567,Z567⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5184,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2147 108),Z7257,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u77 Z753 77),Z4676,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1538,Z5587,Z1538,Z1538⟩,⟨Z2455,(R (R Z7725 u47 47) u111 111),Z2455,Z2455⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1010 u18 18),(R (R Z4820 u8 8) u72 72),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6851 u47 47) u111 111),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2803⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1202,Z5081,Z1202,Z1202⟩,⟨Z1958,(R (R Z7049 u52 52) u116 116),Z1958,Z1958⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z605,Z4408,Z605,Z605⟩,⟨(R u91 Z1426 91),Z5336,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2252 108),(R (R Z7289 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z798 u8 8),(R (R Z4736 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1554 27),Z5735,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2563 u18 18) u52 52),(R (R Z7761 u47 47) u111 111),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4849 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1787,Z6906,Z1787,Z1787⟩,Z2841⟩,⟨⟨Z486,(R (R Z4004 u8 8) u72 72),Z486,Z486⟩,⟨Z1234,Z5108,Z1234,Z1234⟩,⟨Z2019,Z7134,Z2019,Z2019⟩,(R u121 Z2977 121)⟩,⟨⟨(R u77 Z660 77),Z4532,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1501,Z5427,Z1501,Z1501⟩,⟨(R u108 Z2268 108),Z7467,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3264⟩,⟨⟨Z826,(R (R Z4757 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1592 91),Z5812,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,(R (R (R (R Z7808 u47 47) u52 52) u111 111) u116 116),Z2632,Z2632⟩,Z3386⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3784,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1136,(R (R Z4875 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1845,Z6973,Z1845,Z1845⟩,Z2874⟩,⟨⟨Z511,Z4084,Z511,Z511⟩,⟨(R u82 Z1344 82),Z5147,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2063 u72 72),Z7194,(R Z2063 u72 72),(R Z2063 u72 72)⟩,Z3105⟩,⟨⟨(R u77 Z698 77),Z4600,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨Z1517,Z5471,Z1517,Z1517⟩,⟨(R u46 Z2335 46),(R (R Z7656 u52 52) u116 116),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3280⟩,⟨⟨(R u82 Z921 82),(R (R Z4779 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1630,Z5871,Z1630,Z1630⟩,(R u101 Z2729 101),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),(R (R Z4802 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,Z6783,Z1654,Z1654⟩,Z2791⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,(R (R Z4902 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1895 101),(R (R (R (R Z7027 u47 47) u52 52) u111 111) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z588 u44 44),Z4292,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1398 27),Z5189,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2159 108),Z7264,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u77 Z764 77),Z4692,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1542,Z5659,Z1542,Z1542⟩,⟨Z2481,Z7733,Z2481,Z2481⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1015 u18 18) u52 52),(R (R Z4828 u8 8) u72 72),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R Z1734 u38 38),(R (R Z6875 u47 47) u111 111),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2807⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3880,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1208,Z5087,Z1208,Z1208⟩,⟨(R u37 Z1970 37),Z7108,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u108 Z609 108),Z4444,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1430 91),Z5366,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2256 108),Z7431,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3211⟩,⟨⟨Z804,(R (R Z4745 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1564 27),Z5747,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2573,(R (R Z7765 u52 52) u116 116),Z2573,Z2573⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1099 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1801,(R (R Z6913 u52 52) u116 116),Z1801,Z1801⟩,Z2855⟩,⟨⟨Z496,(R (R Z4020 u8 8) u72 72),Z496,Z496⟩,⟨Z1245,Z5115,Z1245,Z1245⟩,⟨(R (R Z2034 u8 8) u38 38),Z7142,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4552,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1505,Z5441,Z1505,Z1505⟩,⟨(R u108 Z2272 108),(R (R Z7482 u47 47) u111 111),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3268⟩,⟨⟨Z830,(R (R Z4761 u8 8) u72 72),Z830,Z830⟩,⟨Z1603,Z5816,Z1603,Z1603⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7813 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3415⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3810,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u82 Z1140 82),(R (R Z4881 u8 8) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1851,Z6983,Z1851,Z1851⟩,(R Z2884 u52 52)⟩,⟨⟨(R u27 Z531 27),Z4108,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u82 Z1353 82),Z5156,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u121 Z2093 121),Z7228,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u77 Z703 77),Z4620,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1524,Z5492,Z1524,Z1524⟩,⟨(R u46 Z2342 46),(R (R Z7679 u47 47) u111 111),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3284⟩,⟨⟨(R u82 Z925 82),(R (R Z4785 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1635,Z6722,Z1635,Z1635⟩,(R u101 Z2740 101),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z930 82),(R (R Z4791 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1643,Z6736,Z1643,Z1643⟩,Z2768⟩,⟨⟨(R Z193 u72 72),Z3818,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1152 21),(R (R Z4887 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z1862 108),(R (R Z6997 u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2894⟩,⟨⟨(R u91 Z550 91),Z4160,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5172,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u121 Z2109 121),Z7238,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3138 121)⟩,⟨⟨Z714,Z4648,Z714,Z714⟩,⟨Z1529,Z5507,Z1529,Z1529⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7688,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3295⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3603,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z979 91),(R (R Z4810 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6825 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2796⟩,⟨⟨(R Z326 u5 5),Z3862,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1195 u85 85),Z4962,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7032 u52 52) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u108 Z595 108),Z4340,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1403 27),Z5316,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R Z2195 u44 44) u47 47) u59 59),Z7271,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R (R Z2195 u44 44) u47 47) u59 59)⟩,Z3188⟩,⟨⟨Z783,Z4716,Z783,Z783⟩,⟨Z1547,Z5678,Z1547,Z1547⟩,⟨(R u121 Z2519 121),(R (R Z7743 u47 47) u111 111),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1027 82),(R (R Z4838 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1759,(R (R Z6880 u52 52) u116 116),Z1759,Z1759⟩,Z2827⟩,⟨⟨Z472,(R (R Z3976 u8 8) u72 72),Z472,Z472⟩,⟨Z1219,Z5097,Z1219,Z1219⟩,⟨(R u101 Z1988 101),Z7116,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u77 Z647 77),Z4468,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R (R Z1470 u13 13) u25 25),Z5388,(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨(R u108 Z2261 108),(R (R Z7449 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3246⟩,⟨⟨Z813,(R (R Z4750 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1572 27),Z5752,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u82 Z2586 82),(R (R (R (R Z7787 u47 47) u52 52) u111 111) u116 116),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,(R (R Z4865 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1815,Z6935,Z1815,Z1815⟩,Z2861⟩,⟨⟨Z503,(R (R Z4040 u8 8) u72 72),Z503,Z503⟩,⟨(R Z1252 u72 72),Z5135,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2051,(R (R Z7164 u47 47) u111 111),Z2051,Z2051⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R u46 Z684 46),Z4572,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1510,Z5457,Z1510,Z1510⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7643,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3273⟩,⟨⟨(R u82 Z910 82),(R (R Z4766 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1622,Z5851,Z1622,Z1622⟩,⟨(R u37 Z2703 37),(R (R Z7846 u47 47) u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z934 82),(R (R Z4795 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1647,Z6752,Z1647,Z1647⟩,(R Z2777 u38 38)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3828,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1161 21),(R (R Z4894 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1885 37),(R (R Z7005 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2901⟩,⟨⟨(R u91 Z558 91),Z4220,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),Z5177,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2134 46),(R (R Z7252 u47 47) u111 111),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z747 u13 13) u47 47),Z4664,(R (R Z747 u13 13) u47 47),(R (R Z747 u13 13) u47 47)⟩,⟨Z1534,Z5568,Z1534,Z1534⟩,⟨(R u46 Z2449 46),Z7703,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z4816 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6843 u47 47) u111 111),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2800⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3868,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1199,Z5074,Z1199,Z1199⟩,⟨(R u101 Z1937 101),Z7042,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z602,Z4396,Z602,Z602⟩,⟨(R u91 Z1423 91),Z5323,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2222 u111 111) u123 123),(R (R Z7286 u47 47) u111 111),(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩,Z3199⟩,⟨⟨Z790,Z4732,Z790,Z790⟩,⟨Z1551,Z5707,Z1551,Z1551⟩,⟨Z2541,Z7747,Z2541,Z2541⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1044 21),(R (R Z4845 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1763,(R (R Z6897 u52 52) u116 116),Z1763,Z1763⟩,Z2836⟩,⟨⟨Z481,(R (R Z3992 u8 8) u72 72),Z481,Z481⟩,⟨Z1229,Z5101,Z1229,Z1229⟩,⟨(R Z2009 u111 111),(R (R Z7124 u52 52) u116 116),(R Z2009 u111 111),(R Z2009 u111 111)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u77 Z654 77),Z4516,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u77 Z1489 77),Z5415,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u108 Z2265 108),(R (R Z7457 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨Z822,(R (R Z4754 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1586 91),Z5805,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7791 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3382⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3778,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u82 Z1133 82),(R (R Z4871 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1822,Z6944,Z1822,Z1822⟩,Z2868⟩,⟨⟨Z508,Z4064,Z508,Z508⟩,⟨(R (R Z1329 u18 18) u25 25),Z5144,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R Z2060 u72 72),(R (R Z7169 u52 52) u116 116),(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u46 Z689 46),Z4588,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1514,Z5463,Z1514,Z1514⟩,⟨(R u46 Z2330 46),Z7649,(R u46 Z2330 46),(R u46 Z2330 46)⟩,Z3277⟩,⟨⟨(R u82 Z916 82),(R (R Z4774 u8 8) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1627,Z5866,Z1627,Z1627⟩,⟨(R u37 Z2714 37),(R (R Z7850 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),(R (R Z4799 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,(R (R Z6760 u52 52) u116 116),Z1651,Z1651⟩,Z2784⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3837,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1168,(R (R Z4899 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u101 Z1891 101),(R (R Z7012 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2910 u116 116)⟩,⟨⟨Z570,Z4252,Z570,Z570⟩,⟨(R u27 Z1395 27),Z5185,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2152,(R (R Z7260 u47 47) u111 111),Z2152,Z2152⟩,Z3167⟩,⟨⟨Z755,Z4680,Z755,Z755⟩,⟨Z1539,Z5596,Z1539,Z1539⟩,⟨(R u108 Z2478 108),(R (R Z7727 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1011 u18 18) u52 52),(R (R Z4822 u8 8) u72 72),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1712,(R (R Z6852 u52 52) u116 116),Z1712,Z1712⟩,Z2804⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1203,Z5083,Z1203,Z1203⟩,⟨(R u37 Z1959 37),Z7050,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2946⟩,⟨⟨(R u108 Z606 108),Z4420,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1427 91),Z5338,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2253 108),Z7291,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z799 u8 8),(R (R Z4738 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1558 27),Z5736,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2564 u18 18) u52 52),(R (R Z7762 u47 47) u111 111),(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z4852 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1788,Z6907,Z1788,Z1788⟩,Z2850⟩,⟨⟨Z488,(R (R Z4008 u8 8) u72 72),Z488,Z488⟩,⟨Z1236,Z5111,Z1236,Z1236⟩,⟨Z2028,Z7135,Z2028,Z2028⟩,(R u121 Z2978 121)⟩,⟨⟨(R u77 Z663 77),Z4540,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1502,Z5429,Z1502,Z1502⟩,⟨(R u108 Z2269 108),(R (R (R (R Z7479 u47 47) u52 52) u111 111) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3265⟩,⟨⟨(R Z827 u72 72),(R (R Z4758 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1596 91),Z5813,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2633,(R (R Z7809 u47 47) u111 111),Z2633,Z2633⟩,Z3388⟩⟩,⟨⟨⟨Z175,Z3786,Z175,Z175⟩,⟨Z1137,(R (R Z4876 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u108 Z1846 108),(R (R Z6977 u47 47) u111 111),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2875⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,⟨(R u82 Z1347 82),Z5153,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u57 Z2067 57),(R (R Z7197 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 Z699 77),Z4604,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨Z1518,Z5478,Z1518,Z1518⟩,⟨(R u46 Z2336 46),(R (R Z7662 u47 47) u111 111),(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3281⟩,⟨⟨(R u82 Z922 82),(R (R Z4780 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1631,Z5872,Z1631,Z1631⟩,(R u101 Z2732 101),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z970 91),(R (R Z4803 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1655,(R (R Z6788 u47 47) u111 111),Z1655,Z1655⟩,Z2792⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1183,(R (R Z4903 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1896 101),(R (R Z7028 u47 47) u111 111),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z589 u44 44),Z4300,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),Z5190,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2163,(R (R Z7267 u47 47) u111 111),Z2163,Z2163⟩,(R u46 Z3175 46)⟩,⟨⟨(R Z775 u111 111),Z4696,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1543,Z5661,Z1543,Z1543⟩,⟨(R (R Z2485 u110 110) u111 111),(R (R Z7736 u47 47) u111 111),(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1016 82),(R (R Z4831 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1735 u38 38),(R (R Z6876 u47 47) u111 111),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2811⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1210,Z5088,Z1210,Z1210⟩,⟨(R u37 Z1971 37),Z7109,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u108 Z610 108),Z4448,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1446,Z5370,Z1446,Z1446⟩,⟨(R u108 Z2257 108),(R (R Z7439 u47 47) u111 111),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3233 u59 59)⟩,⟨⟨Z806,(R (R Z4746 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1565 27),Z5748,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2574 82),Z7766,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3743,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1103 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1811,Z6914,Z1811,Z1811⟩,Z2856⟩,⟨⟨Z497,(R (R Z4024 u8 8) u72 72),Z497,Z497⟩,⟨(R Z1248 u72 72),Z5116,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7148 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4556,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1506,Z5443,Z1506,Z1506⟩,⟨(R u108 Z2273 108),(R (R Z7483 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3269⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4762 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7814 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3417⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3811,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1141,(R (R Z4883 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u108 Z1853 108),(R (R Z6988 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2887⟩,⟨⟨(R u91 Z541 91),Z4112,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1356 u89 89),Z5158,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u121 Z2096 121),Z7229,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u77 Z705 77),Z4624,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1525,Z5493,Z1525,Z1525⟩,⟨(R u46 Z2345 46),(R (R Z7680 u47 47) u111 111),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3291⟩,⟨⟨(R u82 Z926 82),(R (R Z4787 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1636,(R (R Z6726 u47 47) u111 111),Z1636,Z1636⟩,Z2753,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z931 82),(R (R Z4792 u8 8) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1644,Z6738,Z1644,Z1644⟩,Z2771⟩,⟨⟨Z247,Z3820,Z247,Z247⟩,⟨Z1154,(R (R Z4888 u8 8) u72 72),Z1154,Z1154⟩,⟨(R Z1867 u116 116),Z6998,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2895⟩,⟨⟨(R u91 Z554 91),Z4164,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z5174,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2112,(R (R Z7244 u52 52) u116 116),Z2112,Z2112⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z723 u110 110),Z4652,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1530,Z5508,Z1530,Z1530⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7693 u52 52) u116 116),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3296⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u91 Z980 91),(R (R Z4811 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6826,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2797⟩,⟨⟨Z343,Z3863,Z343,Z343⟩,⟨(R Z1196 u85 85),Z4984,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1932 101),(R (R Z7033 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z596,Z4372,Z596,Z596⟩,⟨(R u27 Z1404 27),Z5317,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2198 108),(R (R (R (R Z7283 u47 47) u52 52) u111 111) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3193⟩,⟨⟨Z784,Z4720,Z784,Z784⟩,⟨Z1548,Z5700,Z1548,Z1548⟩,⟨(R u121 Z2525 121),(R (R Z7744 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3313⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3689,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1029 82),(R (R Z4839 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1760,Z6886,Z1760,Z1760⟩,Z2829⟩,⟨⟨Z475,(R (R Z3980 u8 8) u72 72),Z475,Z475⟩,⟨(R Z1224 u8 8),Z5098,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1996 101),Z7118,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u77 Z648 77),Z4476,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u77 Z1476 77),Z5389,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u108 Z2262 108),Z7450,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3252⟩,⟨⟨Z815,(R (R Z4751 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1580 91),Z5786,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2587 82),(R (R Z7788 u47 47) u111 111),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3376⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1111,(R (R Z4866 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1817,Z6936,Z1817,Z1817⟩,Z2862⟩,⟨⟨Z504,(R (R Z4044 u8 8) u72 72),Z504,Z504⟩,⟨(R Z1253 u72 72),Z5136,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2054,(R (R Z7165 u47 47) u111 111),Z2054,Z2054⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z685,Z4576,Z685,Z685⟩,⟨Z1511,Z5460,Z1511,Z1511⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7644,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3274⟩,⟨⟨(R u82 Z911 82),(R (R Z4767 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1623,Z5852,Z1623,Z1623⟩,⟨(R u37 Z2708 37),(R (R Z7847 u47 47) u111 111),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z935 82),(R (R Z4796 u8 8) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1648,Z6754,Z1648,Z1648⟩,(R Z2778 u38 38)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3829,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1162 21),(R (R Z4895 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7006,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2905⟩,⟨⟨Z560,Z4228,Z560,Z560⟩,⟨(R u91 Z1388 91),Z5179,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2135 46),(R (R Z7253 u52 52) u116 116),(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3155⟩,⟨⟨(R u77 Z751 77),Z4668,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1535,Z5584,Z1535,Z1535⟩,⟨(R u46 Z2450 46),(R (R Z7708 u52 52) u116 116),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,(R (R Z4817 u8 8) u72 72),Z995,Z995⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6844 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2801⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3873,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1200 u85 85),Z5077,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1938 101),Z7043,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z603,Z4400,Z603,Z603⟩,⟨(R u91 Z1424 91),Z5331,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2250 108),(R (R Z7287 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3202⟩,⟨⟨Z793,(R (R Z4733 u8 8) u72 72),Z793,Z793⟩,⟨Z1552,Z5715,Z1552,Z1552⟩,⟨Z2547,(R (R (R (R Z7759 u47 47) u52 52) u111 111) u116 116),Z2547,Z2547⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4846 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1765,Z6902,Z1765,Z1765⟩,Z2837⟩,⟨⟨Z484,(R (R Z3996 u8 8) u72 72),Z484,Z484⟩,⟨Z1231,Z5104,Z1231,Z1231⟩,⟨Z2011,(R (R Z7132 u47 47) u111 111),Z2011,Z2011⟩,(R u121 Z2975 121)⟩,⟨⟨(R u77 Z656 77),Z4520,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5417,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2266 108),(R (R Z7463 u47 47) u111 111),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨(R Z824 u72 72),(R (R Z4755 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1590 91),Z5808,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7792 u52 52) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3384⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3780,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 Z1134 82),(R (R Z4872 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1825,Z6945,Z1825,Z1825⟩,Z2869⟩,⟨⟨Z509,Z4068,Z509,Z509⟩,⟨(R Z1330 u25 25),Z5145,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2061 u72 72),Z7190,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u46 Z690 46),Z4592,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1515,Z5469,Z1515,Z1515⟩,⟨(R u46 Z2332 46),Z7650,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3278⟩,⟨⟨(R u82 Z918 82),(R (R Z4777 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1628,Z5869,Z1628,Z1628⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7851 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),(R (R Z4800 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1652,Z6761,Z1652,Z1652⟩,Z2786⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3839,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1180,(R (R Z4900 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1892 101),Z7013,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2911 u116 116)⟩,⟨⟨Z576,Z4276,Z576,Z576⟩,⟨(R u27 Z1396 27),Z5187,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2157 108),(R (R Z7261 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u46 Z3172 46)⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨Z1540,Z5604,Z1540,Z1540⟩,⟨(R u108 Z2479 108),(R (R Z7728 u52 52) u116 116),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1013 u18 18) u52 52),(R (R Z4826 u8 8) u72 72),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1726,(R (R Z6859 u52 52) u116 116),Z1726,Z1726⟩,Z2805⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3877,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1205,Z5084,Z1205,Z1205⟩,⟨(R u37 Z1961 37),(R (R Z7077 u47 47) u111 111),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u108 Z607 108),Z4432,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1428 91),Z5354,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2254 108),Z7426,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z801 u8 8),(R (R Z4740 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),Z5737,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2565 u18 18) u52 52),(R (R Z7763 u52 52) u116 116),(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1097 21),(R (R Z4853 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1798,Z6909,Z1798,Z1798⟩,Z2853⟩,⟨⟨Z491,(R (R Z4012 u8 8) u72 72),Z491,Z491⟩,⟨Z1238,Z5112,Z1238,Z1238⟩,⟨(R Z2032 u38 38),(R (R Z7140 u47 47) u111 111),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4544,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1503,Z5431,Z1503,Z1503⟩,⟨(R u108 Z2270 108),(R (R Z7480 u47 47) u111 111),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3266⟩,⟨⟨(R Z828 u72 72),(R (R Z4759 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1597 91),Z5814,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R (R Z7810 u47 47) u111 111),Z2639,Z2639⟩,Z3390⟩⟩,⟨⟨⟨Z183,Z3787,Z183,Z183⟩,⟨(R u82 Z1138 82),(R (R Z4879 u8 8) u72 72),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1848,(R (R Z6978 u52 52) u116 116),Z1848,Z1848⟩,Z2879⟩,⟨⟨(R u27 Z518 27),Z4096,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 Z1350 82),Z5154,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u57 Z2070 57),(R (R Z7198 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u77 Z700 77),Z4608,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨Z1519,Z5480,Z1519,Z1519⟩,⟨(R u46 Z2339 46),(R (R Z7663 u52 52) u116 116),(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3282⟩,⟨⟨(R u82 Z923 82),(R (R Z4782 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1632,Z6714,Z1632,Z1632⟩,(R u101 Z2734 101),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),(R (R Z4804 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,(R (R Z6789 u52 52) u116 116),Z1656,Z1656⟩,Z2793⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3859,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1184,Z4905,Z1184,Z1184⟩,⟨(R u101 Z1898 101),(R (R Z7029 u47 47) u111 111),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z590 u44 44),Z4308,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1400 27),Z5191,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2168 u110 110),(R (R Z7268 u52 52) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u46 Z3178 46)⟩,⟨⟨Z777,Z4704,Z777,Z777⟩,⟨Z1544,Z5670,Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R (R Z7737 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3308⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3644,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1018 82),(R (R Z4834 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1737 u38 38),(R (R Z6877 u47 47) u111 111),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2813⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3882,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1212,Z5089,Z1212,Z1212⟩,⟨(R u37 Z1974 37),(R (R Z7113 u47 47) u111 111),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u108 Z611 108),Z4456,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1447,Z5372,Z1447,Z1447⟩,⟨(R u108 Z2258 108),(R (R Z7440 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R (R Z3234 u47 47) u59 59)⟩,⟨⟨Z807,(R (R Z4747 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1566 27),Z5749,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2577 82),(R (R Z7771 u47 47) u111 111),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1104 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1812,Z6915,Z1812,Z1812⟩,Z2857⟩,⟨⟨Z498,(R (R Z4028 u8 8) u72 72),Z498,Z498⟩,⟨Z1249,Z5127,Z1249,Z1249⟩,⟨(R (R Z2037 u8 8) u38 38),Z7149,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z2998⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4560,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1507,Z5445,Z1507,Z1507⟩,⟨(R u108 Z2274 108),(R (R Z7484 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3270⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4763 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1614,Z5847,Z1614,Z1614⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R (R (R Z7843 u47 47) u52 52) u111 111) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3420⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3813,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z4884 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1855 108),Z6990,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2888⟩,⟨⟨(R u91 Z544 91),Z4116,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),Z5159,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2100 121),(R (R Z7233 u47 47) u111 111),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3132 121)⟩,⟨⟨Z708,Z4628,Z708,Z708⟩,⟨Z1526,Z5503,Z1526,Z1526⟩,⟨(R u46 Z2348 46),(R (R Z7682 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3292⟩,⟨⟨(R u82 Z927 82),(R (R Z4788 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1640,(R (R Z6727 u52 52) u116 116),Z1640,Z1640⟩,Z2754,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z932 82),(R (R Z4793 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1645,(R (R Z6743 u47 47) u111 111),Z1645,Z1645⟩,(R Z2774 u38 38)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3823,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1158,(R (R Z4891 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1879 37),Z6999,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2899⟩,⟨⟨(R u91 Z555 91),Z4180,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z5175,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2117,Z7245,Z2117,Z2117⟩,(R u121 Z3143 121)⟩,⟨⟨Z724,Z4656,Z724,Z724⟩,⟨Z1531,Z5530,Z1531,Z1531⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7696,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z982 91),(R (R Z4812 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6835 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2798⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3864,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1197 u85 85),Z5039,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1934 101),Z7035,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u108 Z598 108),Z4384,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1421 91),Z5318,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2205 108),(R (R Z7284 u47 47) u111 111),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3195⟩,⟨⟨Z787,Z4724,Z787,Z787⟩,⟨Z1549,Z5703,Z1549,Z1549⟩,⟨(R u121 Z2529 121),Z7745,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3314⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z1032,(R (R Z4842 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1761,Z6890,Z1761,Z1761⟩,Z2830⟩,⟨⟨Z478,(R (R Z3984 u8 8) u72 72),Z478,Z478⟩,⟨(R Z1225 u8 8),Z5099,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1997 101),Z7119,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u77 Z650 77),Z4500,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1477,Z5399,Z1477,Z1477⟩,⟨(R u108 Z2263 108),Z7452,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨Z816,(R (R Z4752 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1584 91),Z5796,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2588 u116 116),(R (R Z7789 u47 47) u111 111),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3378⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,⟨Z1115,(R (R Z4867 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1818,(R (R Z6941 u47 47) u111 111),Z1818,Z1818⟩,Z2863⟩,⟨⟨Z506,(R (R Z4048 u8 8) u72 72),Z506,Z506⟩,⟨Z1307,Z5137,Z1307,Z1307⟩,⟨Z2058,(R (R Z7167 u52 52) u116 116),Z2058,Z2058⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R u46 Z686 46),Z4580,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1512,Z5461,Z1512,Z1512⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R Z7647 u47 47) u111 111),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,Z3275⟩,⟨⟨(R u82 Z913 82),(R (R Z4768 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1624,Z5860,Z1624,Z1624⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7848 u47 47) u111 111),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R (R Z4797 u8 8) u72 72),Z936,Z936⟩,⟨Z1649,Z6755,Z1649,Z1649⟩,(R Z2779 u38 38)⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨(R u21 Z1164 21),(R (R Z4896 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1889 101),Z7008,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2907 u116 116)⟩,⟨⟨Z565,Z4232,Z565,Z565⟩,⟨(R u91 Z1390 91),Z5181,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2145 108),Z7254,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3158⟩,⟨⟨(R u77 Z752 77),Z4672,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1537,Z5586,Z1537,Z1537⟩,⟨(R u46 Z2451 46),(R (R (R (R Z7723 u47 47) u52 52) u111 111) u116 116),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,(R (R Z4819 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6845,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2802⟩,⟨⟨(R Z352 u69 69),Z3874,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1201,Z5078,Z1201,Z1201⟩,⟨(R u101 Z1941 101),(R (R Z7048 u47 47) u111 111),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u108 Z604 108),Z4404,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1425 91),Z5333,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2251 108),(R (R Z7288 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3205 u110 110)⟩,⟨⟨Z796,(R (R Z4735 u8 8) u72 72),Z796,Z796⟩,⟨Z1553,Z5734,Z1553,Z1553⟩,⟨Z2558,(R (R Z7760 u47 47) u111 111),Z2558,Z2558⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4847 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1773,Z6905,Z1773,Z1773⟩,Z2839⟩,⟨⟨Z485,(R (R Z4000 u8 8) u72 72),Z485,Z485⟩,⟨Z1232,Z5105,Z1232,Z1232⟩,⟨Z2016,(R (R Z7133 u52 52) u116 116),Z2016,Z2016⟩,(R u121 Z2976 121)⟩,⟨⟨(R u77 Z657 77),Z4528,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1500,Z5420,Z1500,Z1500⟩,⟨(R u108 Z2267 108),(R (R Z7464 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R Z825 u72 72),(R (R Z4756 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1591 91),Z5811,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7793 u52 52) u116 116),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3385⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3783,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1135,(R (R Z4874 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1831,Z6972,Z1831,Z1831⟩,Z2873⟩,⟨⟨Z510,Z4072,Z510,Z510⟩,⟨(R (R Z1331 u18 18) u25 25),Z5146,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R Z2062 u72 72),Z7191,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u46 Z691 46),Z4596,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1516,Z5470,Z1516,Z1516⟩,⟨(R u46 Z2333 46),(R (R Z7655 u47 47) u111 111),(R u46 Z2333 46),(R u46 Z2333 46)⟩,Z3279⟩,⟨⟨(R u82 Z920 82),(R (R Z4778 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1629,Z5870,Z1629,Z1629⟩,(R u37 (R u21 Z2720 21) 37),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),(R (R Z4801 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,Z6763,Z1653,Z1653⟩,Z2790⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3841,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1181,(R (R Z4901 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1894 101),Z7015,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z582,Z4280,Z582,Z582⟩,⟨(R u27 Z1397 27),Z5188,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2158 108),Z7262,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3173⟩,⟨⟨(R u77 Z761 77),Z4688,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1541,Z5606,Z1541,Z1541⟩,⟨(R u108 Z2480 108),(R (R Z7729 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3305⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3639,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1014 u52 52),(R (R Z4827 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1733 u38 38),(R (R (R (R Z6874 u47 47) u52 52) u111 111) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2806⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1206,Z5086,Z1206,Z1206⟩,⟨(R u37 Z1962 37),(R (R Z7078 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z608,Z4436,Z608,Z608⟩,⟨(R u91 Z1429 91),Z5361,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2255 108),(R (R Z7430 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3210 u110 110)⟩,⟨⟨(R Z803 u8 8),(R (R Z4741 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1560 27),Z5741,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2567 u18 18) u52 52),(R (R Z7764 u52 52) u116 116),(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1098 21),(R (R Z4855 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1799,(R (R Z6912 u47 47) u111 111),Z1799,Z1799⟩,Z2854⟩,⟨⟨Z492,(R (R Z4016 u8 8) u72 72),Z492,Z492⟩,⟨Z1242,Z5113,Z1242,Z1242⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7141 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4548,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1504,Z5432,Z1504,Z1504⟩,⟨(R u108 Z2271 108),(R (R Z7481 u47 47) u111 111),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3267⟩,⟨⟨(R Z829 u72 72),(R (R Z4760 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1598 91),Z5815,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7812 u52 52) u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3413⟩⟩,⟨⟨⟨Z187,Z3789,Z187,Z187⟩,⟨(R u82 Z1139 82),(R (R Z4880 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u108 Z1849 108),Z6982,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2881 u52 52)⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u82 Z1351 82),Z5155,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u57 Z2076 57),Z7199,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u77 Z702 77),Z4616,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1520,Z5491,Z1520,Z1520⟩,⟨(R u46 Z2341 46),(R (R (R (R Z7678 u47 47) u52 52) u111 111) u116 116),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3283⟩,⟨⟨(R u82 Z924 82),(R (R Z4784 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1634,Z6716,Z1634,Z1634⟩,(R u101 Z2738 101),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),(R (R Z4806 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,Z6819,Z1657,Z1657⟩,Z2794⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3860,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1193,Z4937,Z1193,Z1193⟩,⟨(R u101 Z1899 101),(R (R Z7030 u47 47) u111 111),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2924 57)⟩,⟨⟨Z592,Z4312,Z592,Z592⟩,⟨(R u27 Z1401 27),Z5192,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R Z2193 u44 44) u47 47) u59 59),Z7269,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R Z2193 u44 44) u47 47) u59 59)⟩,Z3180⟩,⟨⟨Z778,Z4708,Z778,Z778⟩,⟨Z1545,Z5676,Z1545,Z1545⟩,⟨(R u57 Z2493 57),Z7739,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,(R (R Z4836 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1752,(R (R Z6878 u52 52) u116 116),Z1752,Z1752⟩,Z2815⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1214,Z5090,Z1214,Z1214⟩,⟨(R u101 Z1985 101),(R (R Z7114 u52 52) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z612,Z4460,Z612,Z612⟩,⟨(R u21 Z1449 21),Z5385,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2259 108),Z7445,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R Z3236 u47 47) u59 59)⟩,⟨⟨Z809,(R (R Z4748 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1570 27),Z5750,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2584,(R (R Z7772 u52 52) u116 116),Z2584,Z2584⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1105 21),(R (R Z4863 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1813,Z6916,Z1813,Z1813⟩,Z2858⟩,⟨⟨Z499,(R (R Z4032 u8 8) u72 72),Z499,Z499⟩,⟨(R Z1250 u72 72),Z5129,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2048,Z7151,Z2048,Z2048⟩,Z3052⟩,⟨⟨Z671,Z4564,Z671,Z671⟩,⟨Z1508,Z5452,Z1508,Z1508⟩,⟨(R u108 Z2275 108),(R (R Z7485 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3271⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4764 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1620,Z5848,Z1620,Z1620⟩,⟨(R Z2646 u123 123),(R (R (R (R Z7844 u47 47) u52 52) u111 111) u116 116),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3432⟩⟩,⟨⟨⟨Z191,Z3816,Z191,Z191⟩,⟨Z1148,(R (R Z4885 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1857,Z6992,Z1857,Z1857⟩,Z2889⟩,⟨⟨(R u91 Z546 91),Z4120,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1364 27),Z5162,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2102 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3136 121)⟩,⟨⟨Z709,Z4636,Z709,Z709⟩,⟨Z1527,Z5505,Z1527,Z1527⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z7683 u52 52) u116 116),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3293⟩,⟨⟨(R u82 Z928 82),(R (R Z4789 u8 8) u72 72),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1641,Z6729,Z1641,Z1641⟩,Z2764,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32659 ok32659)
