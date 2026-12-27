import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s42477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 693635708891643924) (lf 57349)) (node (lf 55528894275589) (lf 1080971124227833896) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670170696942895236) (lf 9150620972045170425880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 1117024657037197408) (lf 1941613) (lf 1941613))) (node (node (lf 1188963496369373188) (lf 3227973) (lf 9445624763136495632410) (lf 1188963496369373188)) (node (lf 15839109260) (lf 1080971125033140276) (lf 15839109260) (lf 15839109260)) (node (lf 184725470322766) (lf 1080949679992864796) (lf 184725470322766) (lf 184725470322766)) (node (lf 8657969233) (lf 14898937907) (lf 8657969233) (lf 8657969233))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 122060555403356) (lf 7822230218758660702340)) (node (lf 8120705081) (lf 138551888470140) (lf 8120705081) (lf 8120705081)) (node (lf 1117010369560772760) (lf 6862972514117985091624) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523849851) (lf 108860778528776) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478164998020038557708) (lf 837755301926486044) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 139101174472861) (lf 1117024662070427760) (lf 139101174472861) (lf 139101174472861)) (node (lf 1585337444088922192) (lf 8486340039101441851438) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 9445881521099734106302) (lf 140746884644876) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1138823) (lf 3522841) (lf 1153002877057531924) (lf 1138823)) (node (lf 15503532199) (lf 963877534184423468) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 7822176177757792567324) (lf 14027399367) (lf 14027399367)) (node (lf 139104127639781) (lf 806222408020246540) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11610988677) (lf 3211601) (lf 17180917796) (lf 11610988677)) (node (lf 434227) (lf 1035930178205564986) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 8412471989217083588638) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 1112511166368432188) (lf 2056437) (lf 2056437))) (node (node (lf 1261021641035644936) (lf 86870747275294) (lf 8117504248913009967172) (lf 1261021641035644936)) (node (lf 4094124059) (lf 1135023667417153620) (lf 4094124059) (lf 4094124059)) (node (lf 9224371956933029675162) (lf 9297996775047603634216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 8117504215927661133832) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832607389) (lf 1080949681804935196) (lf 14832607389) (lf 14832607389)) (node (lf 4228341807) (lf 6641530511643681980440) (lf 4228341807) (lf 4228341807)) (node (lf 59930162274341) (lf 9150422829054728552500) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590849) (lf 9445669791436188024844) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 7674737328758622568468) (lf 1409392645)) (node (lf 11342758024) (lf 864786795295408174) (lf 11342758024) (lf 11342758024)) (node (lf 1695883) (lf 9297933718055750565916) (lf 1695883) (lf 1695883)) (node (lf 69826572574767) (lf 846761400327438362) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1712271) (lf 3342685) (lf 1153035862406725668) (lf 1712271)) (node (lf 846777897163571348) (lf 105562445185088) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16443416773) (lf 837756398552432670) (lf 16443416773) (lf 16443416773)) (node (lf 8121131061) (lf 5460866824533992112136) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 109961364463640) (lf 8191345275000580702288) (lf 32437673631771)) (node (lf 68723839311931) (lf 1144031966183538774) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510666338460) (lf 1026913080728879144) (lf 121510666338460) (lf 121510666338460)) (node (lf 139105067180221) (lf 7305577262904345001996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671579287) (lf 963877533244899358) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 9297870665461944008728) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108016365720846534) (lf 8412670162993851039802) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304224751857) (lf 7305604285601620901902) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 990876586591158298) (lf 4764803079)) (node (lf 1342130966965354530) (lf 1144021519413788718) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6375989263) (lf 9297969746852769595420) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017742) (lf 12616958003) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 15944596496403) (lf 3342701) (lf 120959433146436) (lf 15944596496403)) (node (lf 1466535) (lf 116561655914580) (lf 1466535) (lf 1466535)) (node (lf 14430036119) (lf 9150620975343705309214) (lf 14430036119) (lf 14430036119)) (node (lf 16443416757) (lf 81372987424776) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618172539944263818) (lf 1134990678310223896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570745373) (lf 1035953271707844708) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424395685918) (lf 9297969755648862617644) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9335178535360133824700) (lf 846753699786424332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302681) (lf 837761898996252712) (lf 1302681) (lf 1302681)) (node (lf 581699) (lf 7896044216647034552344) (lf 581699) (lf 581699)) (node (lf 1621357445350457384) (lf 116561655103572) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3318163) (lf 140747018862606) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3244303) (lf 7674539170375017906196) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1135014319756378152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736546106338197510) (lf 6641539521041959993372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792478821) (lf 1144050653250650208) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 13490135177) (lf 3162439) (lf 9445669799132769419290) (lf 13490135177)) (node (lf 1433647) (lf 1135014320561684532) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 8855464061865049227292) (lf 16174948559) (lf 16174948559)) (node (lf 141303419347153) (lf 15839158380) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080579607) (lf 3441021) (lf 129757271130206) (lf 2080579607)) (node (lf 12953526453) (lf 963886881576763476) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 6862999535715749363752) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 129751499767816) (lf 17114833147) (lf 17114833147))) (node (node (lf 14832345243) (lf 109961632899100) (lf 14832345243) (lf 14832345243)) (node (lf 139100905906333) (lf 1144046256076603504) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772459235) (lf 1035937877135769646) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 8781496932788888633356) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3277083) (lf 114359142055956) (lf 1204363)) (node (lf 15503581351) (lf 1026927928967725100) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 8486258964412544385052) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091565) (lf 882803942651101196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 25840603750407) (lf 3342673) (lf 999902477677985828) (lf 25840603750407)) (node (lf 1482931) (lf 1116994971498381370) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879364) (lf 9371702681051725103134) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056439) (lf 990899682174271556) (lf 2056439) (lf 2056439))) (node (node (lf 1261038683667202056) (lf 702645109250031640) (lf 9445669822222513602628) (lf 1261038683667202056)) (node (lf 138001528627387) (lf 117660831187030) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332555816989) (lf 9150449844055423057960) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 639588115316588556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 1134992877333479452) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341871) (lf 702645111196188696) (lf 8523341871) (lf 8523341871)) (node (lf 134156258156770) (lf 109963243159604) (lf 134156258156770) (lf 134156258156770)) (node (lf 70926621089889) (lf 8707863078881247084556) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 8191291198819703324692) (lf 4630683653)) (node (lf 3959808045) (lf 954870335063883822) (lf 3959808045) (lf 3959808045)) (node (lf 1794187) (lf 7895990175650529263644) (lf 1794187) (lf 1794187)) (node (lf 110620845065368920025317422) (lf 417828) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1712265) (lf 3375457) (lf 1062971565098647588) (lf 1712265)) (node (lf 1098981675319574676) (lf 1035933476740448320) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510330671253) (lf 9297996769550045495326) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564565) (lf 6936606350433440595976) (lf 7852564565) (lf 7852564565))) (node (node (lf 32437673615379) (lf 963877532842246168) (lf 8781650092559614853200) (lf 32437673615379)) (node (lf 33539064438813) (lf 126456924258400) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 8486529186987256873000) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 9445399575458545303564) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10671546511) (lf 1116979578335592478) (lf 10671546511) (lf 10671546511)) (node (lf 11806492703664705601592) (lf 900812294651707416) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870067985174806694) (lf 9150611983537613340730) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157564759124410608) (lf 882783596853886990) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 107762474844186) (lf 9597689991)) (node (lf 3020201997) (lf 878307492533633076) (lf 3020201997) (lf 3020201997)) (node (lf 16040730831) (lf 8486340029205837201436) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762097385646) (lf 13154803780) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 29138736029701) (lf 3342703) (lf 140750642741316) (lf 29138736029701)) (node (lf 2023615) (lf 13422559299) (lf 2023615) (lf 2023615)) (node (lf 16711868629) (lf 6641602578033813061672) (lf 16711868629) (lf 16711868629)) (node (lf 974935) (lf 8191020976244990836744) (lf 974935) (lf 974935))) (node (node (lf 15944730714125) (lf 711654512359882780) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187741) (lf 1117018065000661092) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699579551) (lf 900825490133614636) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747998) (lf 999876089398722572) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12953297049) (lf 109964250382376) (lf 12953297049) (lf 12953297049)) (node (lf 1630403) (lf 9297996766251510611992) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 138551887888480) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 8191237152325639897102) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3391763) (lf 9445426601454356086804) (lf 548883)) (node (lf 3154452519) (lf 878300894926897196) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 8486213928416270598172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792429613) (lf 9298276032309361573990) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171595) (lf 3342663) (lf 12616957988) (lf 1171595)) (node (lf 131404458745999) (lf 878307492936286266) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 9298194926834138529820) (lf 6107619411) (lf 6107619411)) (node (lf 140753663541456) (lf 15973376110) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429642899) (lf 3408255) (lf 140753327095916) (lf 14429642899)) (node (lf 12953526441) (lf 1026937276360065108) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 8486313014205142695976) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 7674728314962298044424) (lf 17114816747) (lf 17114816747))) (node (node (lf 103914386186381) (lf 963856091493089308) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 1135043458626453624) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8634112179769926238370) (lf 9150620984139798331438) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808625) (lf 8781532961585907662860) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1597587) (lf 3440925) (lf 130851816718356) (lf 1597587)) (node (lf 22542605918217) (lf 1080971124496269356) (lf 22542605918217) (lf 22542605918217)) (node (lf 745551) (lf 6420241642551826022428) (lf 745551) (lf 745551)) (node (lf 1135039063399415980) (lf 1062947927880466446) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1216014783430647814) (lf 3408215) (lf 1062957271447273508) (lf 1216014783430647814)) (node (lf 1482805) (lf 1144016569262653498) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 900818892124225566) (lf 14832804051) (lf 14832804051)) (node (lf 2056371) (lf 1112519962998456388) (lf 2056371) (lf 2056371))) (node (node (lf 1253527) (lf 878288798956634136) (lf 9445732872617296904260) (lf 1253527)) (node (lf 1126004373065261234) (lf 1035945575126450262) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725987057693) (lf 1026930677478359080) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 7674485122781442850828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870927) (lf 756691608145297438) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575583) (lf 6420178589958019465240) (lf 12953575583) (lf 12953575583)) (node (lf 134156258156740) (lf 9298122882434240004148) (lf 134156258156740) (lf 134156258156740)) (node (lf 116061638510497148659695712) (lf 81373390077966) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 8781641052375011262484) (lf 13221568645)) (node (lf 7181131821) (lf 1035923581135798318) (lf 7181131821) (lf 7181131821)) (node (lf 5436465223) (lf 9371729701549977747484) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735787) (lf 107764152565796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 114361826410556) (lf 82814444134824463330082835)) (node (lf 516119) (lf 1080971125838446656) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 9150548917749667250206) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 8117197971152999383048) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404368998033204142098) (lf 1026927927625547800) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221977629) (lf 136348770959456) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 9372026945722454507560) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527069) (lf 7231817308207136849932) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14966841503) (lf 1144001176099864606) (lf 14966841503) (lf 14966841503)) (node (lf 12953575613) (lf 6862999526919656341528) (lf 12953575613) (lf 12953575613)) (node (lf 8121098343) (lf 109964048465984) (lf 8121098343) (lf 8121098343)) (node (lf 1157564758855909568) (lf 103363622961166) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 122056126218266) (lf 10134610055)) (node (lf 7315234829) (lf 963869285632622644) (lf 7315234829) (lf 7315234829)) (node (lf 13893165199) (lf 109961632546844) (lf 13893165199) (lf 13893165199)) (node (lf 70926084202605) (lf 16577511494) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 129755660517446) (lf 83418980840616371454885892)) (node (lf 9076653869361316282518) (lf 126457260105830) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868569) (lf 7895981175048344272936) (lf 16711868569) (lf 16711868569)) (node (lf 2023639) (lf 7305604282303086018568) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 878294296783290396) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399599773) (lf 1144039662764933220) (lf 103916399599773) (lf 103916399599773)) (node (lf 1144036915530023070) (lf 954857685445673004) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304358985967) (lf 103363488743436) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 303139) (lf 963877533915988008) (lf 303139) (lf 303139)) (node (lf 1459221260487139394) (lf 1080973871933161496) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8255299691) (lf 1117018065336205412) (lf 8255299691) (lf 8255299691)) (node (lf 3211529) (lf 8707754993589701623822) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 936830091722522644) (lf 1138821)) (node (lf 6912598055) (lf 878307491996762156) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 6641584557038233780252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590572) (lf 806225706286743560) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 147336437276676) (lf 3260747) (lf 14764703780) (lf 147336437276676)) (node (lf 130854635823246) (lf 963872584167505978) (lf 130854635823246) (lf 130854635823246)) (node (lf 14698602707) (lf 6641584558137745408030) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 17180917879) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 3211649) (lf 9445615774628938547260) (lf 1253401)) (node (lf 16711622825) (lf 1080980471888609364) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 837761896110571560) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 8781532959386884407304) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861589) (lf 107212853477404) (lf 12684861589) (lf 12684861589)) (node (lf 4362592315) (lf 1144052856904466556) (lf 4362592315) (lf 4362592315)) (node (lf 7315693637) (lf 7822257255745224917044) (lf 7315693637) (lf 7315693637)) (node (lf 70927023743041) (lf 9445624755439914237964) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 872488965) (lf 3440927) (lf 7305793440084505690132) (lf 872488965)) (node (lf 2751766537) (lf 1135014320024813612) (lf 2751766537) (lf 2751766537)) (node (lf 1486246157188972610) (lf 900814493943431196) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129856929895) (lf 846758101792555028) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574514024582) (lf 3178845) (lf 990906273405468708) (lf 7600842271574514024582)) (node (lf 93091568025198314593337364) (lf 954868683447631936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 9150395795362336374814) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 1062963873282097232) (lf 2007157) (lf 2007157))) (node (node (lf 10268876937) (lf 878300893584719896) (lf 8707800060372300988486) (lf 10268876937)) (node (lf 1548349) (lf 1117010368419266646) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 1135017068535447592) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768237) (lf 666609713080860684) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10551816850382935736334) (lf 837756401438113822) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325179) (lf 7822131139562495524888) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 9298023806540972556346) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304359002305) (lf 8191020979543525720078) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1105927) (lf 3522869) (lf 10335059994) (lf 1105927)) (node (lf 7181131811) (lf 1116988374428614702) (lf 7181131811) (lf 7181131811)) (node (lf 6375989319) (lf 810733701276532764) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 135804450734116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403111059) (lf 3195245) (lf 130854501072956) (lf 10403111059)) (node (lf 1515687) (lf 1135014321366990912) (lf 1515687) (lf 1515687)) (node (lf 14967038163) (lf 1116979577060327454) (lf 14967038163) (lf 14967038163)) (node (lf 16980549845) (lf 7305550239107557474312) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008792731) (lf 1080947480969371672) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311901) (lf 138551552344160) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364418591) (lf 900815594528817196) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131228) (lf 8191048000041778364428) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140077751713934) (lf 878296496611885096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 8486313005409049673752) (lf 17248559289) (lf 17248559289)) (node (lf 7584129065) (lf 1144019866924875840) (lf 7584129065) (lf 7584129065)) (node (lf 3227907) (lf 120955809267726) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 8117414153830718210074) (lf 13356032135)) (node (lf 59927477723149) (lf 1026927929504596020) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 8486466129995403804700) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084202577) (lf 16577593424) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136348821) (lf 3449251) (lf 122059750096976) (lf 117110136348821)) (node (lf 3825639449) (lf 131954818703472) (lf 3825639449) (lf 3825639449)) (node (lf 16711753881) (lf 8855211866882985787432) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 1062924286098178056) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569877) (lf 783712101566103580) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138589) (lf 1135033559263707238) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 9150620983040286703660) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358756543) (lf 120955675049996) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 29140078370853) (lf 1026927928699289640) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 1080947480969609240) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846266603) (lf 1144046260170244208) (lf 16846266603) (lf 16846266603)) (node (lf 3178765) (lf 8781587005880947834894) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 84672327663636) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1116985075893731368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 9298194924635115274264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722712165) (lf 1135039055815114848) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1188972292462395396) (lf 3260741) (lf 8117504225823265783834) (lf 1188972292462395396)) (node (lf 129754989961356) (lf 1116991672963498036) (lf 129754989961356) (lf 129754989961356)) (node (lf 1513271053890756686) (lf 1116978477548699676) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419363565) (lf 14899634270) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 129757136912476) (lf 7822230220957683957892)) (node (lf 3825541145) (lf 139651399639166) (lf 3825541145) (lf 3825541145)) (node (lf 136353804779672) (lf 783718700582027304) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615675) (lf 114358336749576) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361557) (lf 878304192388087836) (lf 10537361557) (lf 10537361557)) (node (lf 103915996946589) (lf 1135039056821846128) (lf 103915996946589) (lf 103915996946589)) (node (lf 1585337444088905808) (lf 9150422825756193669166) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 9445881521099733975230) (lf 7231970430594467725324) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1204359) (lf 3162395) (lf 103364025614356) (lf 1204359)) (node (lf 11745419427) (lf 94567328907308) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614601) (lf 7895963154052764991516) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 98415686221836) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11611119757) (lf 3244369) (lf 882808885621522468) (lf 11611119757)) (node (lf 483379) (lf 1035935129162006586) (lf 483379) (lf 483379)) (node (lf 51132995625029) (lf 8486258965512056012830) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007267) (lf 1112497972765573188) (lf 2007267) (lf 2007267))) (node (node (lf 1261038683667218452) (lf 102263910064186) (lf 8191291225207982391364) (lf 1261038683667218452)) (node (lf 4228341787) (lf 1144030862913814612) (lf 4228341787) (lf 4228341787)) (node (lf 1810525) (lf 900825489865179176) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 8707800026287440527368) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914386137229) (lf 1080971123422527516) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 6862891440528599253016) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681093) (lf 9297996781644673400884) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889525345) (lf 8191345237617185357836) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 8117459186528457113620) (lf 2483134469)) (node (lf 101166412513416) (lf 109962840858670) (lf 101166412513416) (lf 101166412513416)) (node (lf 1794243) (lf 6641611578635998052380) (lf 1794243) (lf 1794243)) (node (lf 61030076833839) (lf 882803943590625306) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155209) (lf 3162463) (lf 999920069864292388) (lf 1155209)) (node (lf 1098981675520925874) (lf 107215269396544) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14295802005) (lf 8412553054010376405022) (lf 14295802005) (lf 14295802005)) (node (lf 8389566565) (lf 5682227753418909384712) (lf 8389566565) (lf 8389566565))) (node (node (lf 50029859676187) (lf 109964250251288) (lf 8707854109065387671632) (lf 50029859676187)) (node (lf 33539064504365) (lf 125353654517856) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297944732) (lf 1116985074618466344) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067049149) (lf 7674512144379207122956) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10671579279) (lf 86870747512862) (lf 10671579279) (lf 10671579279)) (node (lf 1581121) (lf 6346436649659320827928) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 8486457139288823463994) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304224751809) (lf 7674539167076483022862) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1543626759) (lf 3522871) (lf 1062934181702828058) (lf 1543626759)) (node (lf 1342130966965370914) (lf 837768496066019380) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449731087) (lf 7084387479601361141788) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017710) (lf 12617932860) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46730922074131) (lf 3211631) (lf 122058944790596) (lf 46730922074131)) (node (lf 1466519) (lf 117661167083606) (lf 1466519) (lf 1466519)) (node (lf 122609976631495) (lf 9298194927933650157598) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 7231790284410349322248) (lf 991351) (lf 991351))) (node (node (lf 8043618171440365453450) (lf 1135014318682636312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714816837451367415836) (lf 1080989264223535204) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699612375) (lf 7084387488397454164012) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872510601273245884) (lf 882782497342259212) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12953313433) (lf 864783496760524840) (lf 12953313433) (lf 12953313433)) (node (lf 680003) (lf 837753100017549336) (lf 680003) (lf 680003)) (node (lf 1621361843396968488) (lf 1135023667752697940) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3326211) (lf 7231970431693979353102) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286727) (lf 3260687) (lf 8117261028144852451348) (lf 286727)) (node (lf 88255274414894044026257412) (lf 1144006673658003496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768159698950) (lf 6862900449926877265948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 1144052852273938528) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13490266249) (lf 3211591) (lf 8191345245313766752282) (lf 13490266249)) (node (lf 3154436111) (lf 1144013270727770164) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 9150611967044938924060) (lf 16174948553) (lf 16174948553)) (node (lf 140753663541484) (lf 15838666860) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5838675991) (lf 3539325) (lf 130856782774366) (lf 5838675991)) (node (lf 12416622761) (lf 116557561462868) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 900818892795314216) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 130851011411976) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 109964250284060) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084401006900703232156) (lf 1144046255204073539) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 1117002670428586030) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841401) (lf 7305793435686459179020) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335435) (lf 3293467) (lf 120956211920916) (lf 1335435)) (node (lf 15503515783) (lf 1035922481624170540) (lf 15503515783) (lf 15503515783)) (node (lf 13490495625) (lf 8855193845887406506012) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 936847138179645452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863667727) (lf 3375445) (lf 936856480001851428) (lf 43433863667727)) (node (lf 1532083) (lf 1116999922454822970) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879316) (lf 6862972508620426952734) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023603) (lf 1112511166905303108) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 878287699444989976) (lf 8191345268403510935620) (lf 10268893333)) (node (lf 138001394393243) (lf 1026938372113596502) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605909) (lf 9371810772940340330536) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 78074720927756) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414155484147122316) (lf 1135014318951071772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341855) (lf 8486204919017992585240) (lf 8523341855) (lf 8523341855)) (node (lf 129757741859012) (lf 1080973873812209716) (lf 129757741859012) (lf 129757741859012)) (node (lf 70926621089857) (lf 8781650055176219508748) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 8781587009179482718228) (lf 4630814725)) (node (lf 7181033517) (lf 963865987097739310) (lf 7181033517) (lf 7181033517)) (node (lf 1925259) (lf 783712103512260636) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567638062) (lf 1466404) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 114358739894408) (lf 3440993) (lf 1153043558988234788) (lf 114358739894408)) (node (lf 516153) (lf 1035935129564659776) (lf 516153) (lf 516153)) (node (lf 134705007206549) (lf 109961766764574) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564533) (lf 7231754255613330292744) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738740763) (lf 83572212629528) (lf 8781713142954398154832) (lf 50031738740763)) (node (lf 68723570860077) (lf 131950724382816) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 8855464068462118993960) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224653533) (lf 693631310845132812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14966579351) (lf 1116999920575774750) (lf 14966579351) (lf 14966579351)) (node (lf 1441222253865320508) (lf 8486258962213521129496) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7584145509) (lf 9150620990736868098106) (lf 7584145509) (lf 7584145509)) (node (lf 9482770506747171700928) (lf 990869989521391630) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 108861986488346) (lf 10134560903)) (node (lf 7315234853) (lf 109963243511860) (lf 7315234853) (lf 7315234853)) (node (lf 14027448463) (lf 9150422815860589019164) (lf 14027448463) (lf 14027448463)) (node (lf 9372022478413690945710) (lf 16577495108) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801155093) (lf 3359091) (lf 114362497499206) (lf 46732801155093)) (node (lf 1368215) (lf 13423370336) (lf 1368215) (lf 1368215)) (node (lf 14430150809) (lf 6862963506918730334248) (lf 14430150809) (lf 14430150809)) (node (lf 2040055) (lf 8781316786604770230280) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025429) (lf 878288799225069596) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472891) (lf 1135032459752079460) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144036915530088654) (lf 9298023798844391161900) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 115457138711704186634747966) (lf 1062926485121433612) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1581213) (lf 954855489308098600) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 900825488791437336) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 139651399532640) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 9445615749340171108366) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3195157) (lf 9932406804) (lf 548899)) (node (lf 6912548903) (lf 837764098019508268) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 9150296715071022415900) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408036) (lf 9372063014101892137072) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1269899) (lf 3162443) (lf 13153894436) (lf 1269899)) (node (lf 104465350049934) (lf 109963646165050) (lf 104465350049934) (lf 104465350049934)) (node (lf 5839151123) (lf 9150666010240467468316) (lf 5839151123) (lf 5839151123)) (node (lf 140753663525072) (lf 15972884590) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 14429708439) (lf 3441023) (lf 140753461313646) (lf 14429708439)) (node (lf 12953526425) (lf 1035944471856726100) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 8855247895680004816936) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 8117450172732132589576) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506572230797) (lf 963877533110681628) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298010295745849426076) (lf 1144050654123114616) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 9298194936729743179822) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 7674737324360576057356) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597603) (lf 3490077) (lf 140747421515796) (lf 1597603)) (node (lf 2751782949) (lf 1116987274916986924) (lf 2751782949) (lf 2751782949)) (node (lf 876623) (lf 6641602571436743295004) (lf 876623) (lf 876623)) (node (lf 1135037413930598572) (lf 9932529684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1216014783430770703) (lf 3424599) (lf 1153029265336860708) (lf 1216014783430770703)) (node (lf 33538661720085) (lf 1144021520219095098) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916741) (lf 7822230222052832739358) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 936857586157355078) (lf 1859795) (lf 1859795))) (node (node (lf 10268876937) (lf 756688309610414104) (lf 8781713136357328388164) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 1080981567642140758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1035937876733116456) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 8190993956846249820172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915343) (lf 774706006654812190) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 6641539518842936737816) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 1080962874132398132) (lf 1892455) (lf 1892455)) (node (lf 116061638510497148122693696) (lf 6936642382528994508814) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 9445723839029763080212) (lf 10000375941)) (node (lf 3959808035) (lf 1035935128356700206) (lf 3959808035) (lf 3959808035)) (node (lf 6376005711) (lf 6862999529118679597084) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 135802839924772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 3359079) (lf 120958896275516) (lf 10134659219)) (node (lf 93696104730989123072213014) (lf 1116998270033264704) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 9298122870339612098590) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 8190984947447971807240) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426501156891) (lf 1035911486507892760) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311925) (lf 136352529055840) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701903) (lf 9298275998224501112872) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104664527037) (lf 7305604284502109274124) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218076303) (lf 1144021518340046878) (lf 122606218076303) (lf 122606218076303)) (node (lf 17248559295) (lf 900818891721572376) (lf 17248559295) (lf 17248559295)) (node (lf 7584145449) (lf 1080969471202164800) (lf 7584145449) (lf 7584145449)) (node (lf 1157563659344281792) (lf 107761669537806) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 129752707727386) (lf 11208351879)) (node (lf 33538124849165) (lf 98965375418420) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845519) (lf 1035937875927810076) (lf 16040845519) (lf 16040845519)) (node (lf 62129856946257) (lf 13959299123) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339658901) (lf 3375481) (lf 130855172161606) (lf 99516339658901)) (node (lf 1515577) (lf 126457260564582) (lf 1515577) (lf 1515577)) (node (lf 16711852233) (lf 774711501327269928) (lf 16711852233) (lf 16711852233)) (node (lf 2039929) (lf 9127100424) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569883) (lf 774704907143184412) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 1080990367493259366) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144036915261587614) (lf 9298113870836938735660) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304358985951) (lf 107761535320076) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15235080355) (lf 92368305651752) (lf 15235080355) (lf 15235080355)) (node (lf 1459212463387459588) (lf 1135017067461705752) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 909419) (lf 1080990367828803686) (lf 909419) (lf 909419)) (node (lf 3227913) (lf 8117504219226196017166) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 990873288056274964) (lf 1204357)) (node (lf 6912532487) (lf 109964250415148) (lf 6912532487) (lf 6912532487)) (node (lf 114912455614661) (lf 6862945485923151052828) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788193594314358828) (lf 12013600776) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 147337511018500) (lf 3293515) (lf 14898937892) (lf 147337511018500)) (node (lf 1071961176664227982) (lf 963877535123947578) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 6862945487022662680606) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 17181892736) (lf 1007699) (lf 1007699))) (node (node (lf 13745439023113) (lf 3309953) (lf 7674737355146901635140) (lf 13745439023113)) (node (lf 16711622809) (lf 1117009265149542484) (lf 16711622809) (lf 16711622809)) (node (lf 14967070875) (lf 8412553059507934543912) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 8117459179931387346952) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14832345237) (lf 1026927927893983260) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 5829873772398985314328) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 7896044232040197341236) (lf 7315693605) (lf 7315693605)) (node (lf 70927023611969) (lf 8117504218126684389388) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 7674728321559367811092) (lf 1409359877)) (node (lf 3825541129) (lf 1144008872681259052) (lf 3825541129) (lf 3825541129)) (node (lf 1695939) (lf 7822194192156302082076) (lf 1695939) (lf 1695939)) (node (lf 62129856929839) (lf 936847138716516372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9597722761) (lf 3195229) (lf 999913472794427428) (lf 9597722761)) (node (lf 93091568007182266614972436) (lf 954870336271843392) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832804037) (lf 9297969747952281223198) (lf 14832804037) (lf 14832804037)) (node (lf 8389599349) (lf 1071978769118249054) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253513) (lf 837753102903230488) (lf 8781587036667273412678) (lf 1253513)) (node (lf 35738222026805) (lf 1135024763170685014) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043740) (lf 954855486422417448) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 81373255860236) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10551960965571011592206) (lf 109961767116830) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 711652310450946072) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 109963645812794) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969585) (lf 8707529813608332689422) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 846761396367818778) (lf 1006706695)) (node (lf 1342104577880981538) (lf 1135002772938129454) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449731143) (lf 8486313007608072929308) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 135804584968228) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 3244397) (lf 140750105870396) (lf 14161240211)) (node (lf 1515671) (lf 1144019867797536832) (lf 1515671) (lf 1515671)) (node (lf 14430134471) (lf 1134993975838244894) (lf 14430134471) (lf 14430134471)) (node (lf 16980549813) (lf 9445372551661757775880) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073901723) (lf 1080971123154092056) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661785629) (lf 139647305891936) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664186958) (lf 6862999537914772619308) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345131196) (lf 8781343810401557757964) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671595673) (lf 783718703467708456) (lf 10671595673) (lf 10671595673)) (node (lf 1153027620231151800) (lf 9297969744653746339864) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8120999977) (lf 9150666030031676768320) (lf 8120999977) (lf 8120999977)) (node (lf 3252619) (lf 122055320911886) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 8191201130125690634266) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 1035926879670681652) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 9298122869240100470812) (lf 1712209) (lf 1712209)) (node (lf 8657969261) (lf 14764703795) (lf 8657969261) (lf 8657969261))) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 129756331606096) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 136352864755832) (lf 8120639541) (lf 8120639541)) (node (lf 136353804878024) (lf 9297933724652820332584) (lf 136353804878024) (lf 136353804878024)) (node (lf 17249018041) (lf 1152996279987765256) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569869) (lf 878297595318222876) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 1135033563021803622) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 8486313017503677579310) (lf 70925010313297) (lf 70925010313297)) (node (lf 140204578824415) (lf 122055186694156) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528357437477) (lf 1035920282600914984) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276696404162) (lf 1116976278525444120) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943843) (lf 1080981565830070358) (lf 16040943843) (lf 16040943843)) (node (lf 3195149) (lf 8781650056275731136526) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 6936669407425293664276) (lf 286725)) (node (lf 88255274414894044227608610) (lf 1116999921246863400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 6198817663272125448220) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 1144046255204073568) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1188972293469052934) (lf 3293509) (lf 8707800036183045177370) (lf 1188972293469052934)) (node (lf 129754989961356) (lf 1116999922052169780) (lf 129754989961356) (lf 129754989961356)) (node (lf 184725470445649) (lf 1144000075715575836) (lf 184725470445649) (lf 184725470445649)) (node (lf 132507192107217) (lf 14899142750) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230220957885309060) (lf 3391869) (lf 130856648556636) (lf 7822230220957885309060)) (node (lf 8120639529) (lf 139651400097918) (lf 8120639529) (lf 8120639529)) (node (lf 136353670561944) (lf 9150368779262130241576) (lf 136353670561944) (lf 136353670561944)) (node (lf 8523833403) (lf 120955406614536) (lf 8523833403) (lf 8523833403))) (node (node (lf 10537361549) (lf 864776899690758172) (lf 10537361549) (lf 10537361549)) (node (lf 139100905971885) (lf 1135039055815114819) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 8855301942174068244526) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 7305757406889440149516) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335431) (lf 3195163) (lf 107762072190996) (lf 1335431)) (node (lf 15503515811) (lf 107213927219244) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 756690505747988508) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091621) (lf 12013633548) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 774704907278172292) (lf 3260753) (lf 891816085010481188) (lf 774704907278172292)) (node (lf 417827) (lf 1080966174479351866) (lf 417827) (lf 417827)) (node (lf 64327672045637) (lf 9150341752166807830558) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007251) (lf 936856486645727300) (lf 2007251) (lf 2007251))) (node (node (lf 10330428896601853558792) (lf 105562444947520) (lf 8707800059272789360708) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 1144030866671910996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 864783493874843688) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889492541) (lf 8781587002582412951560) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506572181645) (lf 1116978478823964700) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341883) (lf 900805697581842456) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079493) (lf 900825490670485556) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889525313) (lf 8781641047976964751372) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 8781541973183208931348) (lf 4630618117)) (node (lf 12349415560) (lf 109964250431534) (lf 12349415560) (lf 12349415560)) (node (lf 1925315) (lf 6862972507520915324956) (lf 1925315) (lf 1925315)) (node (lf 69826438291503) (lf 1112496870435356698) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026907785) (lf 3211615) (lf 1071977664975962148) (lf 14026907785)) (node (lf 9002857885867424759956) (lf 1026926277485690944) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416725) (lf 8486340030305348829214) (lf 16443416725) (lf 16443416725)) (node (lf 8389566549) (lf 630578717038575624) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437539397651) (lf 954870333587488792) (lf 8781641085360360095824) (lf 32437539397651)) (node (lf 33539064504349) (lf 125357412614240) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763703452) (lf 1134999473396383784) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719085) (lf 8117234002149041668108) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12819095707) (lf 107212987695134) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047702584) (lf 6641584554839210524696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1108012517094375590) (lf 1035930175722487866) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304224686273) (lf 8707556835206096961550) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 1153006175592415258) (lf 2617368583)) (node (lf 1417261) (lf 878304193998700596) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 900822190524940316) (lf 14027448519) (lf 14027448519)) (node (lf 8855513644349823500462) (lf 12617441340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004497941) (lf 3285391) (lf 129755526299716) (lf 29139004497941)) (node (lf 1564839) (lf 117661167542358) (lf 1564839) (lf 1564839)) (node (lf 9076798001593970114710) (lf 9298275992726942973982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 7305577260705321746440) (lf 1040503) (lf 1040503))) (node (node (lf 8043618172539877081226) (lf 1143997877564981272) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 1080989267981631588) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610245099679) (lf 900822191598682156) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 891789696731217932) (lf 2089087) (lf 2089087))) (node (node (lf 1581215) (lf 878307491728326696) (lf 1581215) (lf 1581215)) (node (lf 811075) (lf 8486340027006813945880) (lf 811075) (lf 811075)) (node (lf 1621361844068073512) (lf 1144031966519083094) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3416479) (lf 8781496933888400261134) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 3293455) (lf 8191048004439824875540) (lf 548871)) (node (lf 88255274414894044227608580) (lf 1144021519011135528) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023060679) (lf 7895918118056491204636) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 9150621013826612281444) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7379454317793297612932) (lf 3227975) (lf 8707863086577828479002) (lf 7379454317793297612932)) (node (lf 7449468943) (lf 1144021519816441908) (lf 7449468943) (lf 7449468943)) (node (lf 131955422773448) (lf 8855473069064303984668) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507124990160) (lf 16577822828) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5838725143) (lf 3359103) (lf 140752387571806) (lf 5838725143)) (node (lf 12416622745) (lf 116561319559252) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 810740298346299432) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 140746616209416) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186389) (lf 954848892238331932) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401697964) (lf 1144046259834699888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 1080959575597514798) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 8117450174931155845132) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597579) (lf 3326235) (lf 122055723565076) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1035935128222482476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399305) (lf 9150341751067296202780) (lf 14027399305) (lf 14027399305)) (node (lf 1135039063399416036) (lf 12013649934) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1215997190170861574) (lf 3391829) (lf 990899676335603748) (lf 1215997190170861574)) (node (lf 1466531) (lf 1135009370007896122) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 7895990176750040891422) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056419) (lf 1062957276212330564) (lf 2056419) (lf 2056419))) (node (node (lf 84122774184073) (lf 711652313336627224) (lf 8707854102468317904964) (lf 84122774184073)) (node (lf 138001528610971) (lf 1026938375871692886) (lf 138001528610971) (lf 138001528610971)) (node (lf 68725987057749) (lf 954873083440300072) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 7231763265011608305676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1302559) (lf 1144000076588236828) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 9297861658262689251352) (lf 12953575611) (lf 12953575611)) (node (lf 134155788370116) (lf 1135017069340753972) (lf 134155788370116) (lf 134155788370116)) (node (lf 70926620958785) (lf 5682263785514463297550) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 8191345242015231868948) (lf 9463472261)) (node (lf 3959791651) (lf 95666840535086) (lf 3959791651) (lf 3959791651)) (node (lf 1053962173398139018) (lf 8486285986010308657180) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 110621361578709332299202606) (lf 974884) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 3490145) (lf 107764756545596) (lf 1204243)) (node (lf 466967) (lf 1080969473014235200) (lf 466967) (lf 466967)) (node (lf 134704470204565) (lf 954849988864278558) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 7305541231908302716936) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738707987) (lf 107212585041944) (lf 9445795929609149972560) (lf 50031738707987)) (node (lf 68723570860061) (lf 131948912312387) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034719) (lf 9150611973642008690728) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224653501) (lf 84671790792716) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12819095695) (lf 1134993976845107230) (lf 12819095695) (lf 12819095695)) (node (lf 1441222253865320504) (lf 9150341748868272947224) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8121016421) (lf 9298194943326812946490) (lf 8121016421) (lf 8121016421)) (node (lf 1157564759124410560) (lf 999877188910350350) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 114359544709146) (lf 11208302727)) (node (lf 4094009357) (lf 109964250480692) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 9297996768450533867548) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 13289021510) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 3391859) (lf 120959567364166) (lf 46732801187861)) (node (lf 2023591) (lf 125357748478052) (lf 2023591) (lf 2023591)) (node (lf 16711868617) (lf 900814494748737576) (lf 16711868617) (lf 16711868617)) (node (lf 2089207) (lf 84671522357256) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069845) (lf 756690508633669660) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399665309) (lf 1135032463510175844) (lf 103916399665309) (lf 103916399665309)) (node (lf 1004422578034032798) (lf 1026930677746794540) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 115457138711704186634616894) (lf 1071933684510392332) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1581209) (lf 954870334661230632) (lf 1581209) (lf 1581209)) (node (lf 1859779) (lf 963880281621315608) (lf 1859779) (lf 1859779)) (node (lf 893035) (lf 1035953272043389028) (lf 893035) (lf 893035)) (node (lf 3383707) (lf 8117459183229922230286) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 846758097832935444) (lf 9518817198302440767492)) (node (lf 3154436131) (lf 878304193461829676) (lf 3154436131) (lf 3154436131)) (node (lf 8486430125394151096454) (lf 9371657643955939688476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429734148749317144620) (lf 9372081028500401651824) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3195211) (lf 13288128548) (lf 1155085)) (node (lf 130854635823270) (lf 109964250529850) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430150867) (lf 9372062967922403770396) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 17180917811) (lf 1007733) (lf 1007733))) (node (node (lf 14429642887) (lf 3506559) (lf 8117450201319434911804) (lf 14429642887)) (node (lf 16711688377) (lf 1035944475614822484) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 9150395800859894513704) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 8191237149027105013768) (lf 17114816699) (lf 17114816699))) (node (node (lf 121508719730843) (lf 85771235885084) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808193998979228) (lf 1144050657881211000) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778806341) (lf 7084387492795500675124) (lf 6778806341) (lf 6778806341)) (node (lf 70927023808577) (lf 8117459182130410602508) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 7231970434992514236436) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1116999921515298860) (lf 2751782921) (lf 2751782921)) (node (lf 876611) (lf 6862963500321660567580) (lf 876611) (lf 876611)) (node (lf 1135039063399366828) (lf 12013699092) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9961593105864873598982) (lf 3490135) (lf 936857579513495588) (lf 9961593105864873598982)) (node (lf 93089501971846011145191444) (lf 109964048818240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916693) (lf 810734800788160542) (lf 14295916693) (lf 14295916693)) (node (lf 1859763) (lf 1112503470458011718) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 878294296514854936) (lf 8117504250012521594950) (lf 12416393365)) (node (lf 1126003273486450842) (lf 1080981571400237142) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492374438441861204) (lf 1080973873006903336) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852565098911132447113276) (lf 9445372553860781031436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 52228882882575) (lf 878296495940796446) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 6862900447727854010392) (lf 12819325103) (lf 12819325103)) (node (lf 6913024071) (lf 1135006070466150452) (lf 6913024071) (lf 6913024071)) (node (lf 141304359002361) (lf 7231790287708884205582) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 8781650059574266019860) (lf 13221601413)) (node (lf 7181033507) (lf 1080959577409585198) (lf 7181033507) (lf 7181033507)) (node (lf 7449747535) (lf 7084360458003596869660) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 114361222430756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 3309929) (lf 122058407919676) (lf 10403094675)) (node (lf 1515699) (lf 1116999922857476160) (lf 1515699) (lf 1515699)) (node (lf 12618104419007622332438) (lf 1035914782559698974) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114357) (lf 5460875831733246869512) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404369013426366930962) (lf 1035935126880305176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221912093) (lf 138547794247776) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 9372080988917983051816) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664395965) (lf 7674539165976971395084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218043535) (lf 774711504212951080) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559225) (lf 7896017195049270280216) (lf 12953559225) (lf 12953559225)) (node (lf 8121016361) (lf 1116998268757999680) (lf 8121016361) (lf 8121016361)) (node (lf 3162371) (lf 108861181181966) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 130852219371546) (lf 13355835527)) (node (lf 59927477723173) (lf 107214464090164) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972559) (lf 1135017067730141212) (lf 14966972559) (lf 14966972559)) (node (lf 8657969263) (lf 13960110160) (lf 8657969263) (lf 8657969263))) (node (node (lf 117108525703317) (lf 3408249) (lf 140750776959046) (lf 117108525703317)) (node (lf 4362543157) (lf 131954818244720) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 8412490009113151242280) (lf 14295834777) (lf 14295834777)) (node (lf 13872528070710259515448) (lf 882780298319003656) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537050976269) (lf 878296495806578716) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 1117019160754192486) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051153) (lf 1135001672419639340) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887647) (lf 108861046964236) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 124256760676515) (lf 107213658783784) (lf 124256760676515) (lf 124256760676515)) (node (lf 1459221259480481796) (lf 963853889584152600) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 1117019164847833190) (lf 16040960235) (lf 16040960235)) (node (lf 3293449) (lf 8191291195521168441358) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 999880487445233684) (lf 1335429)) (node (lf 11342766243) (lf 954857688331354156) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 7084306414808068325404) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873125) (lf 16577003528) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 147337511141389) (lf 3342667) (lf 15838576676) (lf 147337511141389)) (node (lf 1071961176664227982) (lf 102263910301754) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 900812295054360606) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 882808893070671932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 31337759285257) (lf 83572212391960) (lf 8117459212916736180292) (lf 31337759285257)) (node (lf 9150449853405299277976) (lf 1117009268907638868) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14698569883) (lf 8486340035802906968104) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 8191246156226359771144) (lf 2072701) (lf 2072701))) (node (node (lf 12684861581) (lf 1035913685531148316) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 6198808653873847435288) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 837768493180338228) (lf 7852564517) (lf 7852564517)) (node (lf 70926889590897) (lf 8191291194421656813580) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 8117450179329202356244) (lf 2483101701)) (node (lf 101166412513416) (lf 1144021519279570988) (lf 101166412513416) (lf 101166412513416)) (node (lf 1794255) (lf 774704904257503260) (lf 1794255) (lf 1794255)) (node (lf 69826572574823) (lf 1071955127537877012) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1171597) (lf 3277149) (lf 1062963868517138468) (lf 1171597)) (node (lf 103916265447573) (lf 963875882702389312) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482325) (lf 900822190659158046) (lf 16443482325) (lf 16443482325)) (node (lf 8121131109) (lf 1112519964743286878) (lf 8121131109) (lf 8121131109))) (node (node (lf 1515673) (lf 864774700667502616) (lf 8707854103567829532742) (lf 1515673)) (node (lf 35738222026797) (lf 1135024766928781398) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 8855392010868080934952) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768189) (lf 6936642381429482881036) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10551960982613777399830) (lf 109964250300446) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 8486213926217247342616) (lf 17114325167) (lf 17114325167)) (node (lf 127008828350631) (lf 1026930678686318650) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304358969537) (lf 84671925010446) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 882790193923653658) (lf 1543577607)) (node (lf 1342130966160048162) (lf 1135014320159031342) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5302181903) (lf 8855247889082935050268) (lf 5302181903) (lf 5302181903)) (node (lf 131407411994799) (lf 135805524607012) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 108864805060676) (lf 7748434236364146507923)) (node (lf 2023609) (lf 1144021520621748288) (lf 2023609) (lf 2023609)) (node (lf 14967038151) (lf 8486529181489698734110) (lf 14967038151) (lf 14967038151)) (node (lf 16443547861) (lf 5682263782215928414216) (lf 16443547861) (lf 16443547861))) (node (node (lf 6862900449933387776138) (lf 1116976279800709144) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570810925) (lf 139651063988320) (lf 68723570810925) (lf 68723570810925)) (node (lf 105784551419033653416149022) (lf 7084360466799689891884) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345000124) (lf 9445426597056309575692) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302685) (lf 810740301231980584) (lf 1302685) (lf 1302685)) (node (lf 1597507) (lf 900822190256504856) (lf 1597507) (lf 1597507)) (node (lf 8121098281) (lf 9372026958916594040896) (lf 8121098281) (lf 8121098281)) (node (lf 3260675) (lf 129751902421006) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3178821) (lf 7674728324857902694426) (lf 1122313)) (node (lf 12617883788) (lf 1035935128759353396) (lf 12617883788) (lf 12617883788)) (node (lf 1513271053890756686) (lf 9371909845535072895004) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584194641) (lf 14765416540) (lf 7584194641) (lf 7584194641))) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 130855843250256) (lf 7822122132367603810436)) (node (lf 4362543145) (lf 136352865214584) (lf 4362543145) (lf 4362543145)) (node (lf 117661972889752) (lf 9371720700947792756776) (lf 117661972889752) (lf 117661972889752)) (node (lf 1153058410315284664) (lf 103363220307976) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10478020865789331144716) (lf 810733704162213916) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115557073053) (lf 1144040762276560998) (lf 106115557073053) (lf 106115557073053)) (node (lf 1585320401457348688) (lf 837765194645454894) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140203773386943) (lf 129751768203276) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528894308389) (lf 1035935127954047016) (lf 55528894308389) (lf 55528894308389)) (node (lf 954873085387358340) (lf 1134990677303361560) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846282987) (lf 1117018059967332448) (lf 16846282987) (lf 16846282987)) (node (lf 3244301) (lf 9445732842930482954254) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 7231817312605183361044) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1134999474403246120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 6420178592157042720796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722712109) (lf 1135043453861691488) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1188972293469052932) (lf 3342661) (lf 8781587012478017601562) (lf 1188972293469052932)) (node (lf 129754989961356) (lf 1135006071473012788) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027448521) (lf 8486529180390187106332) (lf 14027448521) (lf 14027448521)) (node (lf 141303419363537) (lf 15838576691) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 3416479) (lf 140752253354076) (lf 1237015)) (node (lf 8120639513) (lf 963886877818667092) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9297942731852075089960) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 122054918258696) (lf 8255266875) (lf 8255266875))) (node (node (lf 12684861595) (lf 878307490923020316) (lf 12684861595) (lf 12684861595)) (node (lf 139100905971869) (lf 1135039060579942512) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 1026930677881012270) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 8117414146134136815628) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3244315) (lf 108861583835156) (lf 1597575)) (node (lf 11745419399) (lf 1026915282369413164) (lf 11745419399) (lf 11745419399)) (node (lf 14027399365) (lf 8412471988117571960860) (lf 14027399365) (lf 14027399365)) (node (lf 132507057823917) (lf 16577036300) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 3293521) (lf 990895278289027108) (lf 1171471)) (node (lf 417811) (lf 1080971125435793466) (lf 417811) (lf 417811)) (node (lf 51132995510293) (lf 9297915704756752678942) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 990899676335603763) (lf 2007219) (lf 2007219))) (node (node (lf 1261038683667218440) (lf 702645114081869848) (lf 8781587035567761784900) (lf 1261038683667218440)) (node (lf 105016045559963) (lf 117657073090646) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057755) (lf 8412580081105698816040) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889361469) (lf 8707854069482969071624) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730837) (lf 1116999920441557020) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228243487) (lf 7895909108658213191704) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260036) (lf 9298023803242437673012) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70926889394241) (lf 9445723834631716569100) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 8117504222524730900500) (lf 2483200005)) (node (lf 3154485283) (lf 954858787842981934) (lf 3154485283) (lf 3154485283)) (node (lf 1925339) (lf 7084333436405832597532) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567834702) (lf 1112511164086730778) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1712269) (lf 3318163) (lf 1153042459476590628) (lf 1712269)) (node (lf 1098979476296319124) (lf 1026927930309902400) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134705007206597) (lf 9150422816960100646942) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566517) (lf 76974940848136) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738724379) (lf 963853892469833752) (lf 8707863116264642429008) (lf 50031738724379)) (node (lf 68723570860085) (lf 126453166162016) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297895580) (lf 1144006672785342504) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304224719069) (lf 8781316788803793485836) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14966579355) (lf 1035935127282958366) (lf 14966579355) (lf 14966579355)) (node (lf 11806492703664705601592) (lf 6862945483724127797272) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1108016365720617126) (lf 8486529196882861523002) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141303956250817) (lf 9529753614) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 103364428267546) (lf 4764852231)) (node (lf 4094009381) (lf 864790093830291508) (lf 4094009381) (lf 4094009381)) (node (lf 14966989007) (lf 837755299040804892) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762365821102) (lf 16577429564) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46731190542357) (lf 3309935) (lf 130855037943876) (lf 46731190542357)) (node (lf 1564823) (lf 13422911584) (lf 1564823) (lf 1564823)) (node (lf 14430150857) (lf 6420241649148895789096) (lf 14430150857) (lf 14430150857)) (node (lf 974951) (lf 7674512142180183867400) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 1144021517937393688) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 1117018061242564708) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699579599) (lf 9297996777246626889772) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023726687) (lf 936825693676011532) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1286297) (lf 109962438205480) (lf 1286297) (lf 1286297)) (node (lf 1614019) (lf 9150422813661565763608) (lf 1614019) (lf 1614019)) (node (lf 1621361844068057128) (lf 131954818023520) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3449251) (lf 8117450176030667472910) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 8781343814799604269076) (lf 286739)) (node (lf 1368103) (lf 810742500255236140) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 711654509474201628) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930605) (lf 9298276031209849946212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155211) (lf 3293511) (lf 9445795899922336022554) (lf 1155211)) (node (lf 131403384938639) (lf 864793392365174842) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 9150620974244193681436) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837136) (lf 15972810803) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14429659287) (lf 3383707) (lf 130857722298476) (lf 14429659287)) (node (lf 16711622837) (lf 1026937272601968724) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 8412526037910170271784) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 7305793433487435923464) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230805) (lf 954870333855924252) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401697948) (lf 1135043454868357240) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772442787) (lf 8486529190285791756334) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 8707745985290935238668) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335443) (lf 3375389) (lf 129752305074196) (lf 1335443)) (node (lf 1384489) (lf 1080958477897957420) (lf 1384489) (lf 1384489)) (node (lf 936859236700815496) (lf 9297915703657241051164) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080994218402152620) (lf 16577052686) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1216014782356905990) (lf 3359063) (lf 999906875724562468) (lf 1216014782356905990)) (node (lf 1466515) (lf 1135014320964337722) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509764628) (lf 6862999530218191224862) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056403) (lf 1071964475467087940) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 711652308504789016) (lf 8781650085962545086532) (lf 10268893333)) (node (lf 855787295844221082) (lf 1035945571368353878) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555767837) (lf 109962437853224) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 7305550241306580729868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 17044242358287) (lf 1144021518205829148) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575599) (lf 6198817661073102192664) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260036) (lf 963869282746941492) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70926084087873) (lf 666610812592488462) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 8707854076080038838292) (lf 10000343173)) (node (lf 7181017123) (lf 107214061436974) (lf 7181017123) (lf 7181017123)) (node (lf 1695823) (lf 9297942725255005323292) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 2023460) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812111379) (lf 3514795) (lf 108864268189756) (lf 1812111379)) (node (lf 417815) (lf 1080969471201927232) (lf 417815) (lf 417815)) (node (lf 9003002017000365523092) (lf 963857188119035934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980582645) (lf 7674476113383164837896) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404224882845128286226) (lf 1026904287253135384) (lf 8781713149551467921500) (lf 10404224882845128286226)) (node (lf 35738221977645) (lf 131954482479200) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 9371972902526925963304) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224522429) (lf 6936669403027247153164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14966579343) (lf 1135014319085289502) (lf 14966579343) (lf 14966579343)) (node (lf 1441222253865304120) (lf 8855220865286147522584) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 6913040425) (lf 9298276008120105762874) (lf 6913040425) (lf 6913040425)) (node (lf 1157564759124345024) (lf 1152999578522648590) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 120956614574106) (lf 13355786375)) (node (lf 7315365933) (lf 954870335466537012) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 954873082634993692) (lf 16040714439) (lf 16040714439)) (node (lf 7584211053) (lf 13288529990) (lf 7584211053) (lf 7584211053))) (node (node (lf 83418980732527781374738436) (lf 3539315) (lf 122059079008326) (lf 83418980732527781374738436)) (node (lf 2023575) (lf 125357748936804) (lf 2023575) (lf 2023575)) (node (lf 14430052505) (lf 7822194198753371848744) (lf 14430052505) (lf 14430052505)) (node (lf 2023655) (lf 7231817306008113594376) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 756690503801831452) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 1144039659006836836) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144036915530088606) (lf 1135017068803883052) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711701987074490430) (lf 1152998479011020812) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105563720745112) (lf 963862688562855976) (lf 105563720745112) (lf 105563720745112)) (node (lf 1613893) (lf 109961364111384) (lf 1613893) (lf 1613893)) (node (lf 7449960547) (lf 1080989268317175908) (lf 7449960547) (lf 7449960547)) (node (lf 3178761) (lf 8191246159524894654478) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 882786895388770324) (lf 1106053)) (node (lf 6912532515) (lf 864785695783780396) (lf 6912532515) (lf 6912532515)) (node (lf 8486466154191170060422) (lf 6346436651858344083484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314407980) (lf 806221308240166920) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206988891270258692) (lf 3244363) (lf 13959299108) (lf 1206988891270258692)) (node (lf 130853629116558) (lf 954865384912748602) (lf 130853629116558) (lf 130853629116558)) (node (lf 14698586323) (lf 6346436652957855711262) (lf 14698586323) (lf 14698586323)) (node (lf 958563) (lf 17181335680) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 8781532987974186729532) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 1080980468130512980) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 900822191330246696) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 8707745983091911983112) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312397) (lf 85768349966364) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 1144052853146370172) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 900822192135553076) (lf 7852630117) (lf 7852630117)) (node (lf 70927023743073) (lf 8191246158425383026700) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1089541) (lf 3408159) (lf 8117414150532183326740) (lf 1089541)) (node (lf 31338833158153) (lf 1135001673426501676) (lf 31338833158153) (lf 31338833158153)) (node (lf 876635) (lf 7084324429206577840156) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 9933086740) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 3539287) (lf 990900775847247908) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 109964250579008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785989) (lf 8412526032412612132894) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 990906279244038224) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253525) (lf 774702708119928856) (lf 8191291226307494019142) (lf 1253525)) (node (lf 1126004372998078618) (lf 1117010364661170262) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839366271999406669852) (lf 1117002670025932840) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792886373586534460) (lf 5682263784414951669772) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52231030431759) (lf 783713205909569566) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325087) (lf 900806797093486616) (lf 12819325087) (lf 12819325087)) (node (lf 7449927751) (lf 9150620987438333214772) (lf 7449927751) (lf 7449927751)) (node (lf 141304359002353) (lf 7305577264003856629774) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221666949) (lf 3506485) (lf 8781713109969049321492) (lf 13221666949)) (node (lf 7181131823) (lf 1080971124630487086) (lf 7181131823) (lf 7181131823)) (node (lf 5436465167) (lf 900818891990007836) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735759) (lf 135803645329444) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161191059) (lf 3178861) (lf 129754989428796) (lf 14161191059)) (node (lf 1564857) (lf 1135012668542779456) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248573974) (lf 1080950779504492574) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549861) (lf 78074452492296) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404369013426501148690) (lf 1080947482781679640) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311917) (lf 138546787385411) (lf 68723839311917) (lf 68723839311917)) (node (lf 52232909938719) (lf 6641611587432091074604) (lf 52232909938719) (lf 52232909938719)) (node (lf 139104127525053) (lf 8117261023746805940236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592719) (lf 774711499381112872) (lf 122608365592719) (lf 122608365592719)) (node (lf 17248559293) (lf 810731502253277208) (lf 17248559293) (lf 17248559293)) (node (lf 8121098341) (lf 1135012667535917120) (lf 8121098341) (lf 8121098341)) (node (lf 3195139) (lf 114358739402766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 140747824168986) (lf 13355901063)) (node (lf 59926403915789) (lf 1026919680415924276) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714383) (lf 963856088607408156) (lf 16040714383) (lf 16040714383)) (node (lf 7584211025) (lf 13959618640) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136316053) (lf 3424633) (lf 120960238452816) (lf 117110136316053)) (node (lf 3825639465) (lf 131954818023491) (lf 3825639465) (lf 3825639465)) (node (lf 16711852185) (lf 8486276985408123666472) (lf 16711852185) (lf 16711852185)) (node (lf 17249018101) (lf 936823494652755976) (lf 17249018101) (lf 17249018101))) (node (node (lf 51129237020685) (lf 783712106397941788) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557138605) (lf 1117019164512288870) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329693) (lf 8855464070661142249516) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887615) (lf 114358605185036) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528088969251) (lf 1026913083346157608) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940565910645915652) (lf 9298122867041077215256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726115) (lf 1117024662405972080) (lf 15906726115) (lf 15906726115)) (node (lf 3326217) (lf 8707800029585975410702) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1071938082556903444) (lf 1597573)) (node (lf 11745435815) (lf 954870334929666092) (lf 11745435815) (lf 11745435815)) (node (lf 110514274869385) (lf 900812294920142876) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091627) (lf 882803942382665736) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1206988891270258692) (lf 3178833) (lf 15972810788) (lf 1206988891270258692)) (node (lf 1466419) (lf 107214866743354) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 756691605259616286) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 1112496872717058108) (lf 2023669) (lf 2023669))) (node (node (lf 10330428896601853558792) (lf 85771235647516) (lf 8707755023276515573828) (lf 10330428896601853558792)) (node (lf 1531963) (lf 1135023663659057236) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 9150422822457658785832) (lf 16846119067) (lf 16846119067)) (node (lf 70926889607261) (lf 9445624753240890982408) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 14832345229) (lf 1035935127148740636) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 6420169582758764707864) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 8486340042399976734772) (lf 6778560549) (lf 6778560549)) (node (lf 70926889590881) (lf 8781587004781436207116) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 8707745989688981749780) (lf 4630585349)) (node (lf 12349415590) (lf 837765197531136046) (lf 12349415590) (lf 12349415590)) (node (lf 1925327) (lf 8855211860285916020764) (lf 1925327) (lf 1925327)) (node (lf 62129856897071) (lf 12013748250) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171593) (lf 3293533) (lf 1071971067906097188) (lf 1171593)) (node (lf 134702859460757) (lf 963877535526600768) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832803989) (lf 7822257243650597011486) (lf 14832803989) (lf 14832803989)) (node (lf 8121131093) (lf 1153043562411065438) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 878307490654584856) (lf 8781650087062056714310) (lf 1269787)) (node (lf 35738222026781) (lf 1144031962425442390) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553297944788) (lf 9298113868637915480104) (lf 138553297944788) (lf 138553297944788)) (node (lf 139105067180253) (lf 7231790286609372577804) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10551960982613777367054) (lf 954870333990141982) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 9150296712871999160344) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 1117002671233892410) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358904001) (lf 6936669404126758780942) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 936833390257405978) (lf 2617319431)) (node (lf 1342130966965370924) (lf 1144009972192886830) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449862223) (lf 9150395794262824747036) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 135805658841124) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 3309933) (lf 114362363281476) (lf 1220629)) (node (lf 1564851) (lf 116561655455828) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 9150611968144450551838) (lf 14967038103) (lf 14967038103)) (node (lf 16443547829) (lf 666607514057605128) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043492070650799079562) (lf 1116999920173121560) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 1035953267949748324) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664121374) (lf 900818893063749676) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513899808129212) (lf 9395535884) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12953313437) (lf 878300894658461736) (lf 12953313437) (lf 12953313437)) (node (lf 565315) (lf 7822257240352062128152) (lf 565315) (lf 565315)) (node (lf 1621361844068073572) (lf 9372062987713613070400) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3293443) (lf 130851414065166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098481635332) (lf 3195205) (lf 9445615755937240875034) (lf 9740061028098481635332)) (node (lf 15839232173) (lf 1080962875944468532) (lf 15839232173) (lf 15839232173)) (node (lf 184724396580942) (lf 1035913683048071196) (lf 184724396580942) (lf 184724396580942)) (node (lf 70926084186193) (lf 14764925020) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 140751448047696) (lf 7822230220957885309074)) (node (lf 4362543129) (lf 138551888011388) (lf 4362543129) (lf 4362543129)) (node (lf 136353804877976) (lf 6641611585233067819048) (lf 136353804877976) (lf 136353804877976)) (node (lf 2056315) (lf 107761266884616) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020038606868) (lf 878300893853155356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139101174472877) (lf 1117024658312331376) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585337444088922204) (lf 8412553062806469427246) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445881521099734106334) (lf 130851279847436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 1080956278874701864) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 8486529178191163850776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1126030764565946594) (lf 1117019159478976608) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3260685) (lf 8781713106670514438158) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p42477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2af45a387a7024e2de440c87090fda0cdc3c0885b154219641cc8a5104220b4a55ec6530b8d29c617b82a101262ad457387a70f5e1e6c57f8af516061c2419b87811526194c1cc833b15e2084c1698d2b0789291e43a89ef920e214a4f5c7150f05279e10982111626291c2e3920d0cbe2c5c3cc8b22928f0bdc1508239046a45fc15d45b18fda216c16942cf8dd6279c37e85b105a20b3c187831b062a0bcc4f784f309da2c1c5388abd128e1b3407589eb06760ae442987e510ea0f124f7c6eb13ce1bf42d889ef15ce1bac37e831b09fa0c5416d82d715da1bac37e8315156a1bac37e82d70f362cac18d894091a7243c4694b2b82122c0c38487830ad226ea576c0930122477c0848aed15ae27343cd81d90ad22e5a576c7a715692b7e58f87a71571292e54387a714cd279e36a89e70daa006436886d30d9e24cc2248029149613b4278853f02022b9c56f8b2b03fa2bb2595c94101d6406c2968afe95c725943c689609533406c2bd901894ab00ac01087810f06196432984df23ed292e36886cf0d421bac4998b2b16762c9c3d387a30f1a2af45998b3f0766173c3c08653165d16c62d884f313df13a457145b193de16c458384ed15bd27be18789e794e213b453545b180520064187831b020216c437389ef01d638da4a7c8530fca206c09145b1862a0b6416b89330122279c4a78abd13d616c41088a4b053a195432f8b330f322cfa4a7c31509da253c55a49fb8b0e16b24a7c4ed1266279c4a789ef01d61b3417982d90dd627ec35685c315ce1ebc3d38a030e12194c5c14a038f4e1e6c3f4870f172d279e4a789e693f70b5c16a8093066e24cc4a789ef01d61b3417982d9012227ec3f48b5b153a1e642d88b4b0422293432a829c8fd30a843cd8ab102460cec40f82b90fd2215a4fdc2d705aa024c19b84ed0dd624cc3c086530cbe2b9c3d78aa514aa08442d849ef86360c5416b86eb127a254c4d8c94b23be1ebc3cd895712ca1c243298780929f084c4a785b1136227ae16b82d501262a6419b87150e1e2cfc3c78b3a93cf2cbc2768af093630b5c16a809309da2b9c549879b066e1c54581494f862a2af42768ab48b631b34150831b0df20c54179802d00320e6419d82d310b61fb442882b9056e03ac0fc81fd128e24dc4a784ed07fa477c31585b09267024c50186eb241227fc4f9920f13c647843cd86cf14161bf438482d505ae0bcc18d830f0f061e0419b893313ba152432c865313c20a844ed89fb07321b9c10c89e713de13a42b489eb136203ac0849211824645f6169917d1031279e373810b05a621843f488b522be27ac27989e6a41f27cc90489ff0dd6024c0158021062a1bf435086a70d721b4436786d30daa27dc50389eb13ba1e341508a0b07661e0c3c083370a92196432989e113f608b438186e70b0a0bc408384df13de4616247918522bd483611486550b8d482e40e88f910ed48264f986eb0f5e1e8c4f18a07062a481e36786fca40b47fc3c14a5f94be28ec1248ab0a40700a401084df0396045a900c7090d6d47fe224844103c615b276ec6df058d3b5604980911daa3ba40d98edca3fb04ec04651fba3f61ebc3d18ad6a3f72b043d28b54a3f32b4c3d78b50a3ef08b417851f58f4e2d2a8f9c7e9103d47c65c791c5155147be2b481d8a3db13bc8f5cb510892110456991a70f4e1bb48f551d78556475a8f5cb8f0e121dfc3c083bf0ad947a615586ed0e2a1ada513ca2703f607e453b4a27944e07f450751e7958a07ec50b51e585520b0a163c2a9058d478e274856ca3c3281c4f187a713e5477e4a589610f4e24f28eed0e50e4643828edc1390119474e04791d323b309a41358f7ca3af1c548ae51d596ce280c51981fb23a7023c8e8d09d04e23d7a8e7c08f05014736048808f0276032a8e5c2710bda185a8e4c90f115d0a663848780852f0a5c1728298902f239440b51c78a2a057a160c2a905811d8e3b186a10ebd4716155870f0669470e36b876123831ab42d451bf85560cba8dec6d90ec146ee1cd91b9879a0b4c695d17d10e516ae2d586a30b6134a66958d250f2634a28bbd177112546de6ec8e050f5638228dac19b099215028d9c6dd0b4d235626e84128bc322142f087e18fc223528d8c8db110323c444051af8622090c8d6c2e507b5135e37484d6a35701541ff51a991f2217a20ac3e90829469e5c98b510f362b4a120c24105b209128d2c2290b0e170a515ca2b0baa2752423c8ff108d468e1ef8599007e0fd23edc09b0ffa1f6c44083f4a343166430a519f8a7246763ff919b91ca22f28ccc3df0b42012c1fa5197807a08e404151958fc221328c9c5f50899464602583df07ea082c8c7c8851087231c421518d8d0a17d43174849920221228c5c0b122d745ac42451898a3611328b3c04322ce026a8c3c0610105461634e88b1120e23b2444c8ff1111460e41f89010fe146062f68614a2ff0b4c428917d921e216a8bdc033003a0ffa8bcc84722ef23fc3fc517580ce02c28b9c7f922e323fc402516f91fe208a8b6c82522d72404403516991be231c4005167840e21063fe88f1108145962cd8614a2c70b3416883c8a2c314b43628730919b233c466515f891e134a8aec3b9066d456e1dc87150665456623b80b8a2af08a42e451558442170a8a9c4e5021e14128a8c0a3050d0f1e17a833b078d) (q (ReplayFast.packedGroup 6 0x39c8154b0f8db60b1a581c379070e2b4c576cb8f0f4e2d42571d20b024d2b7e47c881c952f0eb41974947859e251c53bcb3714d7139c57d4a4b8126024408991ee928f0b3c5258b7f16a20aa42248441012613444a382e90d521bb419b856b1726469c554878d0a9e2e3c723837b06423a82525cb510dc20aa43d1879723f22e3c5c9830906f61c2416284bf0eb9251e1678b510dc20aa449989470612292c5c9878d171e0dec1614a4b8dd21b8404883b313ce25740858a6b0f021c545548a4b052e2962525c2a306060c24154821107420b4c42d87ed1032292c1628a7181be048a535c3b30cb22964535837706ca28cc1248aa894d70c241ed4a4b86ee0924519494789a22d441548ad3234e47ac3d38b8f128e25744f3c4f515f5251e32c8a590736194c5ba82130e12134417e86e9012604640858503128e049c40c87ed10b6457416982a31551251e048808f00fa0c6e24580ca859f0c6c26a82cf09e629aa167c4d506360b3c375893314e6251c36886fd062a299c52587af0f3629fc54586250e121d64528875a928f135453984d1005a00a4224849f0dd6112c0158a77128e1bf416a82d7062a299c52587af0f3629fc54587090d6e1e043298590928f1bac35086cf14962a1c3d1878d14fe2a2c1d987810ca6173c53d471f8dd61b4455082d90df9135637586d5061e1bf218dc6eb06361bf436886d30d9e1ae43508933059e135438f8947163e2c3c3d1878d162e2c8c1d987810ca6173c589494792660b3c375831b0dfa1ae436886cf0da600ac38f84d50d4e1a842688021128e2dac3d1878d16c62dbc1d987810f06194c32c91ff045a480c1784947889214fc26886eb128e13e457f878d16060ecc902494783fa0bdc1588029003204044a3896115c60ecc3c087a312ae173c4a9c65312a5251e15086e9021603ac15d901b10a215dc3f68a968e3f112429f802d0032100c17b82b105421ba40148b0b16862d5424781fd15ce13e4080894b01d60aec80d901710a21c7c2ca87e889ab0bdc15084d5128e2c2c5a18b5503fa0d4c15b88530fca206c57384f923be042c4d8c0eb0245251e26a82f70f4e2b7c5b581fd128e477c27c8afe928f0a8408580eb129e0aea475c90710351356224853f00320ac40148ab915822b1456b81fd0a5a2ad427c810123be03ac80d431b92660bdc15882cf0dd21bac014801905aa0b5c18a86f9063629c4279810113ce135455c8ac1127a1b34075810b11d62a3c4d88adb128e1c243c1854922be22be45787ed14072064091494795721b345608449012614fc56b852d20160c8c4a349b18dd20e944a348eb81260cdc387871515ae1e3456d44d589a200b40148449093e0b5c16a86e91362042c26a8b0b0d9a03ac50186ad11d62a7438791e916aa1e3c5ad48eb8d9a1ba44754a0381260cdc54e88eb8732251a3f4c7ed11d61a7226ac10b05b20b5c16a82f70dd2134404987af0f36280c26a83370fd22c5c591865315e91fa608586e90d9a03ac09187e910321e0c3f68549152f22bc8af44d582161ba43568b2b0b8a123c0758405024613548e4881894071e6c01680290892127c17b8a970d5a2cac36680eb15da47a45014b2b95be1c245914aed8f4e0bdc15086cd01d6048c3f488190e121fb45bc8aad10b6084c5974a97888200b43cd80290892127c17b844b012600ac19b86b70b222a5c2b6878316552a5e3d382b1152e2ab456f83990d9a03ac4a34a9788922a5c3ae81dd0a812a5e52887590c5607741c54a5188922a5a4d8c02d0052112424f844b0056477c4a589b11665279e16784d1005a00a42248a7109e6127c18d86f9062a0b5449982f70dd6112c220802b0042294420c8aed13ce477c4a58b338f5e1e6c4ab89650e121adc2c886250eb22bc63ad8a97834215024f3c2d905ae0b5417b82a10dd2024c0858af11616279c56f879b024e2c8c40c87090fda0cdc42d8a97165f0e641694af182160a843748093091e1b3407581251032206c3f687e5115e214c456915f057212ac19c833b0aee46fc54e4aed8dd22ae4560893d091e1b34075810b024a206440d87ed0fca22bc456915f0aee12aa528ca7109e60c6c37c831505b60b6416b82d512660bdc15082cf0dd6024c5768a51084a1714356833715e22ae449e8ac50d9a03ac08581fd024a0aec583c9ef10352bc601480190562040417b84d10892110404980911362042c5788abd0ad60764583879b16572c8c36680eb0fd12c1e22484d1088215ac5858b4316b6270c07581fd0ab24072578caf1169617645a14af185ee0a843d78127162e2d8c40d86cd01d607f43f2885305752bb65508587083a16b2528c4d1005a00a4224849f00320ac408082db05ae0b545768a5113622bc457a85bb0ca61adc38491fb23ea2e0a57ac2d905ae1e0435685c295e311242208093012215ac0ec8af50f362c2c57889c295eb2c8c4e88af181d63b52528c02d0032100c2d980290562040416c82d705aa024c2e285c7085e1ab419b8a5112961ebc3cd8957157a2592528c02d0032100c17b86e902162bc45878b430d9a03ac3d787e914a22d8a578c1fd1dea3b7c2ec859901d62c5c3428ef895db00a400c82b102022ae449e8ac501d607f476f4a7186360c5416b82d5059e1ba437589331282042c5384aa18b0e1712528c2d905ae0b5417b82a10126) (ReplayFast.packedGroup 6 0x254c1d686ed0e2a1e024abc233046a0a141c0837b13b6255c4b2c019005203ec4f089650f26252c4fb8a7292cb259454589f781ca07e44ee49e1932a1e4c4d64957803200a407d86ed07661c243c0895712a617742ea89a10ca626724abca730f5229fc32985d514f5254e0fc85dd0baa2774072895312ad2776049808f203640040b88f3893b708cc11a828506d627cc3d4879314160ecc38489da850b0994049808f152e0a143d4879f0f26298c59b8a0713c2282c3b18709157218943ae81ab13ee1b6c4b689dd069207fc5994b3784ca0a143d4879f0f26298c54b8b37155a2ac41d98b5e966f099414287a90f3e1e4c53181eb166e0ecc5af89a906920f6c18483c503f22cce049808f16652d7e37687630e1218943c086530baa176c5af4b378126023c4d68b9706921d8c3128b6f03f62cce853905b02e23d8255cc02900321c243ae86d90db60402531c44b17122e0c3b187090c5e27ee36b875c850b07ac14249e796961e445ad4285952e2a744ca8349050a0c241ed83af0fcf09245264285932a27cc014801914e603ec0fc8d2a846b11243f38541033608cc3f384490a7e150411a893303d6023c1428b3314450a1604787ad059e285c3a8828492670e041c489fa846b08cc37987e709fe11242a0823503d62c4a11ac093089214fc52891c50a821b8c49989f312962d6c54e830514960a8c4e181090746279c560833d0469279e22481eb0a8124f60938937a3e623ea499c7a90f5a24cc38481eb15b524ce04991c5126e1d440f58acd0c4a24cc164c2a9059124de04991c50eb61b6c36b81eb1267099455c89e3127a2a3c53391e701d60d0c80a47e7846612fc25d84bd126e06843f387430eae298c0f78b1313ce1ea43d689e3159a2b6c37683bf0f02194c49949e784662c4c4f98ac116b61eac37683bf16961e0432989e696271e4c3ca8ac09607122c3494a6384660dfc1e891d314461ea43c98a2f14761bb43c086531455289e32c829693b727844ff8a0b0dda1e0432c824913b524de49b8b3716262a5c5ba87a90f3e1e4c5138a0713ba27fc505853d14c61c244b6875b1a5618940ff89f6944f0ad45138a6321212a5e04982ab152d298e049853d238a2b5c4be834914c5289e13281f9144e29fc5818a8a9c731c243ad4d2b8126023c80a905b02d23d825bac9f312962a7453981f90686405415a80e50a7a265259bc093064614f48e28b370f521e4c3d68adb13c62b34384875b0c4a176c5624b378126023c5608995153a0cf4811906702d23dc249bc93716d6288a599cac10f562cdc5a5493788921ea43cf8793059e2c4c59981670a86024c8e28b3f0e121d6c5b589d5126e284c5178a0f01ca0d143128a2720292dae047827c967f023c5c48b3714752c4e154830905890b3e58982ce9667023c599853d134225cc59bc62905052cce047827d146d2c4e3d487930f5a2b6c50b8acd0e1218a43ad4b038e122bee312875a95af0d6c1a1898094ef0dec1c289fb942e1eb451149e78baa2d1a499c5d51591214e1248a408fcf0ad43f2c9f30f3e281a1e2ca730f3e2a1a191c2cf16aa1e8456042cf8f3e1eb456b42b58baa176c15a879f168627ec5a342b596d627ec5bc423392660b3c3f38a83078a08cc0f38b5112ba0ad40758b1b0a7a0c8a15acb51056a0c8e5c787a703d62b4a15ac95d03420bdc1508093011e14f48e28b1b09fe2aa43668b1313920424091881b0fca214c15c82bb068607f45198b670c560a12119c3c512660b3c3f38a8305ee11244d28b2f0a82150c4f3895d01ca08cc58188530fca206c091810b14ed08ce54180e505ee0a8404991c515520d1471c900506462bec2738b370216048c40c881b0fda1f9442d885305a608cc15a49e7878a11242a082cf13cd2cbe0148019097e040a4a3c24914b10f1616783c5128e13bc57d4b2b8dae18942d38a6b8d5a1d624a3c3c502760b3c5a88441005a00840f68ad323f2469c8f587a716fe2e3c32987090832279c27d89470eb21b5c8e791d4928f00b400c86250d0a100c21743c5859e24cc3f38947134a0f1427f81eb16a22b4c8fc91a723d61e9c5bf8653171e2dd438486d90eb218942e78b66878b0b3c49987e7128e26944ae8b511506024c047802900322c4c4e48b2b03d62b4c3d3839d171e1c241e281ab0eba131408043c585ee0a8419c8389146607e41e288750fca214c15a80eb14d62c6a595c1eb234d2c4e0ef8b12928f257454182f702ce03944a38b0310a61f9440d81230216042459b89c903ca2c4e8d38a4b877e292a581c33905ee0a8404782b5057207e40fe86c714662d9c5c7862b0501251e4d28a830126251c1af834523e1251e4d28a830126023c014801912ba03ec0728f3d103b40140b890368fcf0b3c049808f1626269459587e7160606aa3f3cb2b059e2c4c4d28947055211240d0853f0db60b2211ac3c510e621dc3f687e710b620741698235024d2cae1678b13134a066c1678b13134a06640f58b5115a6469c3d38b8f0db61c243ae4b238fd621e2589c947005200640b38b13162f04dc07e4b1382ce251c2248541059e251c58d8b130a5e2d42589c2cf15f6251c58d82a900560084589895d061a13bc0988b1703c647b48fc91a716fe1bb41df86530cb247da58bcb3716a211242208093011e27242b68551209a422c0b48fa29627))) (q (ReplayFast.packedGroup 6 0x8d438486ed053e077c2258449005a00ac01487810ca627fc1c5830b145e127c25a8b0e871727cc11a88590e12023c519838a93ff08cc4f982350e121bb43c08653053e077c5258a3303de13ac4ff8a51165628aa519c1a1143a28aa517c7090dda0aa436d8a2f0d6e18942c84a2f8e121bb415486db070e1adc3ac85910a8212ec2d54a2b94561eb456285cd159128ae5a185cd168d25762168242928f12c435b429f846627cc0488947046a0a7452c81df053e0e141b78a2a853f08cc4f98947012208d414e8a590e12077c0478a2f12ba0efc14f838b871618a41404a2f87120dd4515ca330492283a50ec6d70c4a1d624aec9c9150608d43768b51046611242208093134a28740f783170276090c17082e5066e1e0c507856d09d6150456d8b1a928f08cc4f981df06d60dfc1c0837b155228cc4a381ed15062694014801912ba03ec07281e517262d442248441012615c44e48555028240324a3c9f301220a744a34a1d80520064167429d877a196410f829c941f2aa454787ad1539077e0ef823305870aa418586db0585281e0cd854083bf08cc0ef89f38dd60c6490349e7877a19924b2c96516962dfc3d68acc92cb47e44b287a9158125963d587ad16950ad636b8afa83bf08cc0ef82410276022c282423592ca469a0efc2330db208d429e875d0ec61aa438482b503be259418883db05ca08fa4edc9e70f521e4c5c442b593e608ca0efc093238a11242208b5115522a0c5c991a70f2e077c5bf89c90ae21894314855516ce28cc0ff8343215108d636c8093238a08cc15a89db0e121d743ad8b2f140e2aa454189a5068a283c312862916ce08d45194a0f96fe254c8fc4a078dda27ca4edc23313b6469c4fbc6eb13e70c6437e49db84660c444ed89e18dd61bf24edc311089211040498b5115522a0c4d28b93068a0f6c1d889c90ae215540a0907a856b00a400c82b5059f04dc07d42b58db20ad43ae87630e120b3a15ac2330db20ad41888093238a023c4ed87090e7e278454e83db05060ebc3f38a2293c30c44047879307b60a0c1d78a5e93b71b6415a875b13b60b3e4f082cf14e61e4c54542cf8126471416787a90f262e245588625068a2cfc11a8b6e859f024c8e28a9d16b60d143c882ce93b708cc4a9c31106d30ecc1ed42b592ca1c243ae8b2f056a29cc3d68a66856b2594384875b0126471415a8a9d132a2b0419d87ab059f2d2c3128629168608d451142b5812647143d487ad059e2b344c28ad70c4a2b1411ac1ff1a5508ce15a8233046a2594384895313e62b043d58b4b0dda17542ed8b4706d22d0a4a9c2330f5a08d415a89650f522b343848952934306f416991a91071259658989f6846b07b411a47e582f23d5a15ac23504660c8c3f2896514f60c4c1d989db03c6268415a49db87661bb4189813113fe47fc3c187850d62276c17849ff805a006427584ef07f927764ca879f13512686376844908821a84353878314aa15b242cc3b9053d1fae3f5885885730a8415c49738dda1c243bf495791ea24ce48388ac8fdb24dc092475f85520dec18486db05890f1603e80ca86371bbc550429f81260a161558715066d08d6119808f046a0a1414f89f31296288c182831b164e1d7c4b28a0b149a084413e8b550d760c8c371833906ee0df41b383c5132a2a7415080e5074245fc15c475f94460c6c4a589f30052006438487ed15821eac5a586290ebe1d6453b89330dae29cc4ca80fb168603940fe89dc8fdb0dfc5b5431b94f62d6c3c88b1306362d2a14fc285046a08cc3d4879f0f26255c3f6829f14c628ec1bf8b3e8fdb281c4ea89ff06370dfc3148762853f255c1d982330f3e0a143718093060a25cc51b896512c2282c52d821113420c6c14f812710321fb442d82d307422ab41558367065d0a7e049829f05420a8c1e28aad06ee0cba18dc091011e01f418d8afe9343042c0848b3b149627324b9c95704661ea414282350126023c3848973145e0dfc54b876315721d740d58aa50c561b6c4d08b6314fe0d140fe8b3292e7255c1d986ed0e121e04142823504661bcc329897309fe1b643ae837f145525ce4ab83b30dda1c243c08653050a08d41198091011e008400c8a4b141e25cc36c84e70eb2023434280ca941f0ecc37682a9061229524b9c029003204044b987630c5228aa4b9c09312660dac1bf8a1d12e6284c4d98a0f15b703b450bc52f0282402a4abc2330f5a1e4c3d48285046a1bcc1918a17159a2b6c31487090ebe1d641c486d909fe292c0f7428584660a14589895713ef2b6c3d68b5a92af08cc1428323046a1bcc4ab89f315821eac5a585db166e2b9c5a184ff07f22caa4f1c87711ef23e447b495784660c8c38487a90f5a2b344a9c9e30dda17542ed8ac9158a0da632985870b860b943c04285846a08cc142895714f62d7c3cf89f712ca29ec5058a5b050a254c4d4836904922ab25afc23312ae29ec4b287e50de6176c59b8ae7168613fc36e83f9056927de1b289f6966f1bb42ea85db15ce2d1c5a186530b0e10342e04b27821604245938a4b138529ee5318b5b0f162d52531c79f0f262e5a4fbc96513ee1e7c5568a0b0492296a505c091144d27de0488a9d0492289c52649db805600843298659045925964b28b4b0f3e2e0a4b2c79d0f522d524a9c1670fca0a141328029003203ec1e2839312ca) (q (ReplayFast.packedGroup 6 0x15c442c831f14c600ac0b381e703d606840cd81af21b640cc1368321019e025c40087f9118e23fc426882304be10dc0aa402b863e298c03184410892024c83b80911fc2054c0d9910d0ae221640478f810a8600ac0a0816f0286248c86d8757222209c42f6809b1002200c4638871109a227412f80ab087100ae74d844900c61104049907701223f840a981b3221a15b418f8541092a3a5c2b885430e121b6435b871d14c621640478f81089600b4015898101320c8440090db118e1d5c46f911104e217b430c891f0b260a5c32f8590863f11240318441012641dc0488fe102a606cc886856d220e0c7c0478f81012641dc0b883cd01223f840a981b3221a0f8452f415380c6024c83b808f1f02296452a892102a6441c0b8850b013225a43fc819911fe40cc41189b7819e05420a9c92100c6054c0d08968924326dc031809320ee3a5c86d832113720ed4197415380c6296452a8921012641dc0478f810892059c0b7816914a2150486d90330eae1284264911121d209c40a94a4380ca026a43fc90110fd250644488d6924b46c41fa491d8eae150a0d7c0911fc2024c83b81af1d32023c7c08e95051602ac521832121b606648198041123a02648bb8940923b249453f891c948724ec53f8a8e9283052c53b491f923e25dc4c080ab04ae09240a5843922ee02721e6c06301223f8474c809320ee3a542248441137626240d881af0366079c0f5910d12822ad42b882ff079a21dc47c885f05a6083c1458a43077a0a4a53fc2ff237529560478a551f01297e2248063088215b426880911fc2023c7c0845d00ce101c44589010ff6026452ac04514fe43a24dbc06301223f840478f81124226dc146911314b22a0c874804514aa0324044842521fe43d422b8067015e201c48087fb10fe02640b38a5e94ab02447f0844b011e11040658f0d0916108452a4a8381223f844db828d2226248421580911fc2112c047844101963c34245841b14ab016c33290f50b66117452a4a7f811e3e0401c842b1e19296603189ba9497033c04c899182a245bc3fc414f829e02624c2c4bf0a81054e04d814f87e601964018871110d018e0499077011e3e0400c802900c6059c0b481712066441c0f084bf01f9018e0d680911fc23a6474a81e503ba0784493898505fe2964480880700c6118c22b911321fe053c0a9897714960a2c4c8810b2375018e05780b300ca018c8dd4a63811e3e042248045008243a48da903294b3024c83b808f1f0211243fd88250132000c022804102a243a4819850b236a441a0a7c1e103ba053c0d680911fc2112c016802108820a241dd82930452087c52c8f0d019243fc22b80b3100e2014407890111fe21c443f889f1122120433686611496106487a83e100ce102452f85d312d9297e0499077011e3e042248019005205a40b89033220e46d407e90e9094201141f94a5981223f840499077011e3e042248019005200e402d80ad100e24043fd887f013205bc0b4817121b640cc88391b501fa1d5c87484a122220f7c1fb85a12141295620480af0aa722344788808829f07740a74153811e3e04225802d00321104333866d09161a1488882710bda027440088c711be468430a90e90b260ffa0a7ca51029e02447f089ad14c6044c2a9815308ba0c7e26e90f482a729440a789ad14c6044c2a98549012641dc2248543220e142c0478f8113521c0448f81ad01223f8474c8e9714be10e42f98769121a243c439831f1302054c1db8829065e239419c81e510162614059839b07950c7e528891f011e3e042248543220e024c83b850b01223f8452f8439063e095c52c91730165154e04990770892150c883850b011e3e045288995123e06b40488fe1221a07642a983b70776297c4c08a5514ef095c21c4a63932a26b422484410ad626442a7910c94a3024c83b808f1f0211240b38a50829f292c0488fe1005a0084220814f08ba115c87a90ff0842104a0a7c1ad011e3e040a788ff0ff2298c0038098829f02447f0809320ee11244028823015e00240a8814f0a160c8488390db14cf06842a14a63811e3e04049907701223f840d68a5f10b2077452c4a5f9126225444c88ff120223943fc8807105202cc05780010012025c124814e94b3024c83b808f1f0211242a1910702e2142c04e898104a210e252ac09320ee023c7c0844912ee29462a18171220d28ee8b980ae946f01f4519c47b019521e643c887b1215215647c8854945f03ac15c4865921e2192507c21f05260b5c11f49ff87760a4a4edc171200d1f9e1b791c4871708842e243818052006458b429f81ca08d64a782b883bf08cc0ef823513e6259211ac1df04660c4411a823e848b1bac90342358896110417282ed043e0884332829913b6481c5bf8b930f2e2d420efc233046a0c440ef8691019209120efc1df046a08cc188844b08921104016802b053e1d043a98625047e0b8417282ed043e088433585910f061adc26c81e50ad90a7e0ef823507020dac1198311053e112c220869307a20324121820f05da087c110866b0e121e0c2a4848b03da07945498989128226ec14ec2a30746050437183070212268211ac29f046627cc0ef8091046a0a7442c8a0f13fe0b941df87e707161bb422484410ca62af44b9885389ba15b23f3ca7710a61eb43f34a2b827607ba4ffc23313e6) (ReplayFast.packedGroup 6 0x171637785c4a2ab1bbc8ab45c98dde17222e0c6ef0b812b4e37791548b871bbc2e145c78dde171a20bc3e9082d104e1f484128b230fb42c843fb87ce0fea201c3e7080510061f3840087ff0f9c1ff41f5855a07d2272c6f109c91aae3558ad294f70f9c53d52238f8227ca119c789046546ae1f391aaa44312842a0499182d2033c4c8809ea43f21fc3f8521d8a2a2cba90dc46f089946a628991a8a4070f7c901521987d2107453d52178a1e48562368852962702445895213887a1502473c8c711cd483e1f384bb0805482e2c992098bda09c453152078ece192a902c4750a1e2a0a1fec05107ce12ec21583fca40709c480647db808a09dc2d087da80db01ac03651ff84e2026a8fdc0c3085d01b603682f0a3f31c748fbc5930c3547d6138809ea3e311cc287856ca3df0fd48f6d1b10c29478625091e0a3cf01148f351eb8072479a3fbc8710fed479e8ef8480a3c3134408c84fca3bf22848eac7fb0131474e36b875aa39f1cac29c51b580c22b12189c309062603ea8d4c5110d6d2dd65ba845908b64522431c2d310f6218a5a3c7cf168e1f42412c9011049469e1f383fca2b71fc43fdc9010ff544661f5844ca22b4454391911895ff024c57f508b8556456a472cac315ba1e4c56a48bd917a23944414fa38a1e15027acd08b1f4605cc7ac508b82de05ec8454b1383862c4a8bbc7130f05355639586169aa7354c6a287931aa945763bb82910ccd44fe5a1854286670aac1db8332a26f0aac19950a98562040224ac4950d6d41ee37d87cc91db23b434e503782aa003c130501b80a6062c06a81029077233c41d500d808a16643ed50058a6e236645d88a09027236448088a0810f24044094085810e00040424925a34216644924ef9898e12dc5c94ed5897614fa40ac8f110293a8606781549c8f23dc4654823904623fc43e48b391f222ca695c21f05290cc61558330987f143c2a14b97889a2e4e2fe85fb0d6d2e26067832102a92e0e27487cc96ff0f9c028842b07fd2dd6475913b08be44da475c45508a644fa456c8eb11592dbe2878b1b1c7215c25b3c03108992d8e08c80fc96bf1df42b84b5b8eea199a5a8c96b03ca261a5a5c283187d2d1e367876096871c3c1984b3f87da1ada59dc5770a712cde18883da936f10c44db486f91ca21ba401c87110052cce0b7809c965f12ec2a048bb920222ea595c32104bd2c9e28785709637143c5604b178db21d6a589c0d5238d2c3e01c8aec95ff035428d815e95f700e404d4aed88662a3a56bc6f10dda15aa569c2e10d6a170a566c6ed0df62bd22f0c03f0b3e08e42f083f4959305a44db4a4b82d2292a562c039010520a6472882895831dd42b84abd80a2023239ec73d0e921ada55cc06f083e105255ac2930cd52ac61148294951f2a3c04d4aa5898603f2550c72b04f205ec30b916901390f4e1e983d905e12a5e15782ad00692a4e04c8a8fa2d2185a545ca7722b12a1e37d84fe9507073c2b6414f808a053a53fc0290036029253dc05709920ff253bc1c9039a0bc2531c041013e297e8b4861491bf231c46f456f8ae610f42b74a59887e111c2b646518cae194422649eb8dda0ee44f547838dda1e0a511c3730e1e1d6a509c051085610024eec3190485274615480f3061a0b12197c2ab065d270e15e813501f526ce0f89166900b0204191c80511fe1fba04bc09706462bb24d6c2db05ae07624d2c2eb05ca07624b6c59f0415248e40185ed10e2227644e8438924321fc450485b808a213604d881f88fe1bf6401887111510cbe1db832e8d53112404781eb0a861aa437e881f109a05cc0b88f70909b3de40b790d2903f024c04789208dfb1aa454b81e503da07ac04889a9124e25a44c0810905460e8c37e802b07a60f6442687bd134a1b8c35d83070dea23cc47d890f119e216c40f82d3024e083c03e829312ee0844121896c909b25a44ca8449012611042b889ad0aaa435419090708dfb26a43c48923109a0c541b446a9889207ac2a181ed003200a41eb83d500561aa44ca89a913ba249c4d289e10da61b5407e898d12fa14b4075902a8d531aa41eb802b07a20f5422481eb0a8607940f6809308821bf437689c3136614bc2bb8531163e25844e68aad028238fc83892030ada0bc4274820f053a2e3a4d9c093011e00640148f7920de05a481580fb06ee42641348a13028226ca4e1c093011e006401489c3153a05047a6906f02ee400c07d837720b209a451146fd8d520f5c015844903d6150c0f281ed0126023c00c802914f61bf44e889c316a22a740a08f4d20de05dc8018a5589aa03ea4e8c0930f1a14c44e88ab1028241ba37ec441089207942b8809316aa27345568b970282155483846a987ae00ac1e883d5089207ac2a181e503da024c00c844100520aac42c833706ca15c453d86a90d4203ec52a86fd16aa26a44b08a870aee039481646fd8056213429886fd16a12956049808f01223f647bc906f220240ac0d9816912d12946190816f1301291e3fe89b981061fce47887f2924727744d24921a0ce3d340bd906e923f240446c41df8f12077a486ca47057121364ca878d13590f363dd8502864b140c27e87bb063f1b4c4fb41af85460504192415385460c92055c90f1219025e1918ad280c714340d9815080571124049808f088202447c090771fc2018c0a981b3221a)))) (q (q (ReplayFast.packedGroup 6 0x169435b53678fde4d96444922aa6c7239c406536189764d7e20e91a6a6bb08942c681f4a6b7164c8b35359835a48929a5c05107ce48348d385a3252e4d2c94a53578bda18629aac6d70b514d4e22f885ca6a30c341625303a606027a9a7c28f05220bc29a6c4b925fd4d2e28f844ca69311d42265347889a058c38b8330a68b143c29f53438fe21fec8f5472f92061cba9a0c7fd1102468a436c86d0d394cfe11c8084a67b17cc12e533b80e201cc1785339a5fe1132458c48f09a612ac49988b0a66f015c99ac4c3234d4cce5c99188a66345ac059530d87d24c32997c1ad015d476e02791daa65b01e417849b7936e02ba995c0d52653013c25f813901f94c9e26c849ea64b02bc8b98098a6471d442658544a64317d48c4c09323114c7e2a28163263b0edc461531b8472461a98cc05b01014c5e0228599262b4c0c04c5313a5c2201a988c5770a694c3e8ca87dea61b17d490d530b80ca48ca482c1b312094c2607d86e101f94c1e3878332a60b026c981c06507e94c063fd809aa5ff17e497ec5f70d6d4bee07d80fd25f31b848f252f78dbe0b2297ac1c702bd4bce067816900c54bc63a58630a5df102414485b30cc94bb61349242a5d709a491d52e98fc2179a921c5f303e2490a973d1a90d6e17e422652e58b260fd2971c3e708994b862f98860a50b116c94252df88c22dd2552c05715494b0623092c0a5bb11742db828d020b10242a9917481ff041400d80fea5b72bec8ad8ac4a5b3002c8b352d7807208e4945921f15894b5639f86b6a5a7070c05c52d18b4616941fc91a90a8a188422652cf8a3a1ada88cc7510e7e46a488c86b6a59b070c92252cb8be62172964c1ad15914b1e8ad8afaa58b05dc253814ea587201c40487fb10fe1fcc944d28915f54b060d980aea57f0ffc8d3844d0b46169424b85190d6d4af618c823ea5771d1435b52b98e9618b2545c8010ff246548b88a8aa56f129c1f952b58faa4ace3fc809ea5631f4c3e892af8e121e1a956c1dd01714aae1dc87150f0d226e44d881aa553161c2e152a7814e032a952c7b50eb94a8e231900ca457116c91552a1887e18ba94fc4c308054a764148438a5370f7c03087e3110e0fca94cc4750ae14a5e2fc85f7252b12cc26086b6a527142c0aa5291910e4a3e4018098a50b167c942528d911221f2945c59f07e94a2602291b5250f07ec1fa528587ea16dc43e888908114a0e2d286330db2100a940c5a30d6d49fe02884c324c147568ea888aa4fb1b643ae527b91121fba93cc053020549de8ca825ca4eb10748d552738eea15aa938c0cf02da0542937d171015d202e414880b015d49b605a916b04b9483e02a920ea4d71b74267526983e20972933c87d0a1621728c4c4732311499614480b0a4c71b742d452618856469a92fc06f0069497622388eea4b713742085259900e02c292bc5ed03e21f8c44e52558bda2182929c0fd0dbe494618691e4a49f2224203524d90ba235a925c25d2493213c44e52478bb2020a922c1832449490e146825ca4831fe404e523f8cd615bc2d984d1081548f6284889ca47705dc020809ea473015c201523783062d0a91ac51b11dd48ce25383f6a4631b442c385a8a45f239c3244011a2de142c0aa801110b948b62858ea0a45716dc204522988121924913c8e7111d489606a815ea3d700e404c515f80ae1324201515d8bda21728a9c50d120904d602d80ae825704ac09a82f0a27f11bc209500d80b60a340584b7580b602c25b7c55710b921e643c873096bf11c403a80b89687035407e4b1b8ae22c4e38a83b9066100260d98063001202ba57ac14b10b92b068b880b0951702c4005825c93230aac89f491b81222a2a487c47316dd241e3789152920b01044c8490188a247aa47fc451090123e61ef900c8fb70f7c3ed48f188ee4572477c473158123b62398b5e91d71bb457a48d588da23522b9c4670ae516e637385b887e70f7c1f943f787be0fda1f8c3df07e10fd61ef83f489a71ba426948cf8dd2457a37ac6e30de91db6372876c8edf1b943b747698dca1da23b5c6e50ed5102e1f0840a88130f8420442b785420ada15dc2a10575101e1f08406878f0e641e348c783062c4a461c2ab168521ee5ba845111d521c62398b1a90db21ec436482190f62082408c8f910211f8e43887e2909f21c4427484590e22112416c8711059203e438880e90c3240443047d792021f5a41fc901107d22d646788b49067233c419489b920e23b2068c90701a12266483890490cf241c4334835921e20d244bc8c712351f6647887d8911b23c4446485d91fe21723eac8ff0fa9225647f88c28d3b23bc34e4439913210e2449c8970871218644a843890bf226c21c485d912610e2169c86105a5204642f82d28fbb217416940d19022034200ac7dd00291f5e3eb80148fc71f8c00a47df8fbe00523ecc7d900291f563ea8014a3df0f7c2cc803f23dd45d622e9174a41b01441ff4a1387ce284a1c5c6ef07150a663768298a38f1bbc90649538f7e254a8d2c093238d456637791a482c3024c0b0415d812605720b1c09302c50596049816488330fa420c441187d210428abc09122b102e604880b88eff1bb43bf433785560cda19ac2ab06691e1e37687868f031bb43c0415f8126057a24fc3eb093d029604780a48f0b1bb43c240dd855e0372162c2a90589) (q (ReplayFast.packedGroup 6 0x2ac4645491809e014c06540b580ce117405a548f88ae1202a46c9210901522e02483f2a91312040249436a90f111c341862c991b17546464df58bba174c6fa5485808a290c1f9548388ae3f52a40c447087a51fe37786ed0cc151f6033805b1e0151ee02d8082a8f309d47af547787be05d40a754759e5623e47e954738b32166c7284df1a2da018a6f7d4731be237bc2ed8df69be317642ee8df0a8e734d469b85d71a6151c63fc809aa8df13942068504a8db11a4343848ca8d717ac22a885c932f265c302885c9477016c51d4561835a13442b05469835a15b2a33c19907ae07baa32c1772876518e8ce8536a8c32284a2fc87f256d51762858538a8b714242298860a8b313a420954578ffa22041f984a10a8d51560338408a87f1fec8b8943f0131514e3b3855ea34b06248d2545180ce101aa27c51b038e15b2a26c45f0be6481aa25d22d01e20d1c29d54498e5614ea938c50b24e1511e45e853aa88b0fcc45e8536a8871bf42415441857a03eaa1fc001015d50f62f68260a87701040bb8098a8730184203543792420fcaa1ac1712867011404c54318c020a02a17c655285b08a42e1542b843e08faa14c1270b022084468542782160be40918819103647244f784d30d320ae2a12c51b02c1508e01a8a9704460bc2386c109024d1c2e385870d089950862d6935f80ae4d7aa0fc3a90ed550760cf8540a76b010c2cd93b4a8371c140a954198d8a0bfc1a98a2ea82f1afc09189370de950563c79413873e0f22a08c6530f09503e1ce83c8a81b19443c049d1870e2742a05c10913610cce0ac8332a81320d440c5407873a278e3d083010dea278c1e4540588ae12049ca80b0a80717d431854018e121e0a59dc50916754e7e0d9850d273e02ba9ffc50f08e611329fed1a90e7e14fa9fdc04327f309dc04d4b43826e2d0a9fbc4550cee12029fad39522e94fce03093f1a45619dc9f7d3c111fd4fb61df8786a7d7127c97a53e9851a201c8ba53e790ba235c30b53e594b215ac9f1c3bf0f014f863f98b62a7bf143c9df53dd888e18ba9edc1890a2a15029ecc4470a814f5e02981a501494f5625884bd25fd4f4e0c59224a7a34e9423f4131827a04c4178527388e649ca937d26f0fdd051e42487fb0bda09c4430809d0136051c0028260a79f10e48cd8534a5fb060c0e39224a5eb18d4317870b25f94ad628d92f4a2e709a40f892b4a1531f643fe49b3a2e64a8a11dc42f047642a44d98efca79b49bc44f5395901e22a24d9d0cf272a42440f88239007a164c261805507c201844d953cb90ba227a9e4c0cf0a16495a854d0a9219d4ef613593bca1533bf4848823b085e42a40f88239007a0184868845126364f0e9e393b8a77b19f42f6859b0c2a4e6c422c84511c14eee33e93b9807a4c6c47f93a58fee22a2854c03d00c20f8402a8265014a408c98d81f10fe21f5c067818520cd03463eb80d10fb9416e2f6905aa14b1dd42b7505b8cfa018422888ff1142227c451891f11121fcc30a8f61a74a102211dc42f21a208ec01b80571ee23bf4867930120b62402764c2692029240622893bb120108ee21793bd0986100c2c9823b1ec207c47648239007a3e1403083e1098626ce09b89b30fe24c6a4d9c83f0fae082406690a88a5309a44d9423ba1a23bf49d484c30806164c11d90a503e2124611c826922cd08ee01c84c307c20184980823b27724f0c3fe88a3013211fc0b38529026e218407e824f019a1f5a11dd30100c20f8401c84c301be240447f81671142227c45188890fe6101c8da931b010208ec08c810b024603f440c80cd23921f5c127885d0a0e124459784d30a12429a9e2c74b0a7d4ee622893b8a77b4ef49e28f70a78f1fc43f7883f1112081c2e58408a78b433c86893011df94ec640087f91086222420485d30b96081a980c45100724ec498093c2a77b4ef47b853c1911a228a9ded0cf085e4f0477e90d108a200e49e187fb0132416e13493bd204605a40bb90a70a2a416a9dcc0610fe622349dc452982ce141c2948b2f21a54f0e03087f111164ee29e0cefd21a211441f0803900c2240447f88a111461fcc04093c110c2093c3eb80e120454f06217850727794efe23a856ca77b059c59790d302ee408a9ddc06101321fe43fe88890fe64ee620493b78ba646d29dac615276745a404d53b180724ebe47f93ad8dfa026a9d5c50b10c14a660e79298a753114486753a78082026a9d2c5cf230d2e5e1f48b96a74721f48b89386a743008c046539f901e227257fc1d315fd494e02a9252a73b1b7c8f2539b83e2081a9c9c239272548be917885ea7330fd4442888710861fdc103800b01054e5e94e8154a72b014c94f51378e1e44da9c9c03d0b364c6c8c1d183040d4e468c78206a5c3116c970538f8fee020a9c6c5870d6d4e2e28c851726d149369268614a713012c2d083f6a70f019c22e80ae91272234449538589c2104a5b1c03f07e602042508b628e5f1fa4397538389aa13fa9c0c50f034a2612929c0d524a6406a9afc4c326bd2e5e2378b96a6ff17b412e531d82c64c740af537d80de0fa421288d4a6f74adc9bcc87d22e24dde1469174a6eb13742e18418a6e707c43eb53718a86150436c870b0d6d196e28784dd0832196c2b5536f89420fca1dcc71507721e0295bc049256d4db62e98408a6d7147c28e93698b46) (ReplayFast.packedGroup 6 0x48eaaefc4650825577692a88a0abb711841448b74abb32044465857eabaf491c24055d588a615d423f55d389425212ae8c4dd240912460f8859f0921573e2268b3f87d62cfa9a0c03f04e24d0404d55cd8b9e542298fc1a501aa145498f93d297a703b45e955cb831603545b155c9886211fa9dec03d2779571e21391aaab8b4bbc3f755c38016081aae0c07511a956fe22a8673090156f61f0850908b221729dec23927794a7e02b929ea5fb146c97e55bb8a2a062459755b98a1214eaa6ac53708a6466ca6a55b780a2107c8d355b5847200f4a9e5391a7220fd2ad9d2b7024556c602a84bb234d56be26e84fcab5b118405755ab80a602929c7d38f110d202e4059270ab5314249a9492587be2492ad3c5eb0cde1852ad2c67d11fd19a623684730b81198e334843f0cc54e5e19085f3272d568e06a815cab431e144f583b30721567e36582b8ab3b154425753518dc203dc9a8559b860e1afa571c10905fe2b8ca0755999086200404d559789ee03eaacad00302e23ceaac9cf7104e2435aac8c6c70571563e18491e58db64792ac2c1a12b0953d636094f4ab1b1c0c0a9558b877a1e129e4c78f14771c043b6476b947647aa12fc0ab0ed5096e02393c882ab211c8b7825f04b610dc0078154ab131bd4398889911e94cc623193312485192e231864aa7f301149fc806527112106420820a93c71aec4f155878e7a1f32ac2c74f0a85560e382876ca68700e402d9343010556061858edcaaff164c98a4977948207ac4bb4b0b96160542abed17d024d55ee18782c4a5df1174977486f870a15121b1c16f0642027c1b1886f0ffd2d564208202961710c4057498d931a2d542998b0aaaf3095c42e55778fe601faabac7570c6155ce00680b0923b068448e4b1f83e246424d4c177241126364c6852f0a622c7a4c6c98d0a5a26a21b4c3150f7a0da2ab8c77903a215c2ab7c6d113ed4fd69fa88feaadb064c052556b8eaa1adaab4c50f08ce15c2a6cc05d29b1559e03a8034aacb13842df82f0a97b1184a5e5563818e1a4aab0c50d0af21572aafc6b717260fb49ff555d888a19aaa9dc0612a7623fa160c30d0581157e03a88a70abe239c21b8646a4b711b492d464b8c9602c2aadc4dd29c955660988502aaaf019c9154011864217cc0085555819e54be285952e91b3236429c555384d2027a9e5d3cb08f949be9378080aaa30ecc23a8784aa9f09543eb554d93662bea325c80d11ce192a98dc03d2635552e22d9508aa93224440792a2aa8f1924474c84f11d1551623284232a8701bc20a55418b0e1702a9fc801232a4bb28bcc26925da45e491d553d88ae016c240953ba74a020aa9cc0432a6f09a404d5535a2e24a8a9b3c06126ce461aa99c8070ff650eaa98d19504c154be190817302a9036606c81c102bd54b618582c095ff063457f552ba33a0272a74c5f329d11936a21943a8abf11c4453889f11ce22542af855b035a134405c8419051216cc3265529839e137405c84190ade0a242d987650c99549e2ba8453090554961eb8690a25f1154229912eaa471cac2f58a928edf0eac3b7552188ee01d42dd8414aa3f00fc450889f114621fc44487f31ec20fd2a8ec4550ce6120a5b3c0930a3e0cac5b3545188ba5142a8dc455090154662fa93ff22ee1132a46d48d29514bbe033917111124bbc05855178bda09bc190843910be20a48ca8155001e50f2a8ac03f07e5544e02283f2aa2312ec1fd550f88360feaa28c88922e2019ca2880af09a251a2a86c05b25ad542e223861f0a8954260308408aa0f059c910550582ce0262a81d17f283154068ac83faa51f106c8d348c18a724a3c46048d587d2107446a54ff80ea53f61f488d4a9f71d3431a5463a8c60272a7cc50f278926c617c89b0895f043446741298a5a1b14257412182520b3409054f78e021da2a7ac2fb0de94cb603b932ca9e703fca78c6d5061e4792a77c04101321bf447f54ed80121fe2a75c46508ce1392a74c7670c8d539e33694aaa9cb143c236856aa9c705bc00454e180aa100aa6fc05b08ae4f469e88080a9bb241c27d54db80c20202a6cc05f0b61535e22d8406a9ab229423f481f88ae207aa69c8a108fd534640f8098a4370fa490d432380b6115c09a83232971533e03a847108255336340848496cf2d9c0b154cb883a0feaa64c5152839531e3fe8881298b012c94554c388ba5142a60c45708fd52fe28a9244a97b06cc09a549d82ea026261bc273013d1afe35f86f4986b06a4052435b8dc60c1c084881086930d541ad83491b2930ce61a8d5d18660cec61b4d5d986a0cfc1a28d5c9beb37d469b85d11a65358e02d926f0105356e0678041293a055261acc351ab60d446b14d6b9c6a0acc7254d6783420e426b0d4bd1ad6358419d8d66a97b52f46b183471ab952f61a083531ab5526e07b949aa977114c7e654b9807e0202a5bc045013552d622b80b0900b016c40280b0a4f30aa41579278a9670684a58c74f0a8d52be004889f090152b644f8482801345bc8b88461001152ae3fd88a1090152a62cc83f4a94f1a0ca015417860e03aca0b54a5904605428c7d18f0419528e02d80671d994c560229314a943044401a549f8b7610622f0c3df0bc1527641487ff013d526e37082c6a93351e47b85497a1ae09cc84e47eb80b602b234ec7eb0d3952562a788cea927))) (q (ReplayFast.packedGroup 6 0x5b42b76c1772d8b1c8c549568fad1e0202a37c4592c894ede15481009af308a42e34d678dae16ba678c76d292615fa654c139097e141248dd5b3017e480c48d844f08aa1144229910f2de243c248dcf09276e43c403a96ed0cda011433b8681221e4444b6291091236099465483f51102228caea9103292e0f5ca59874f1ace12f425887cf0fa647a4274949e9953167c84e491b9e124edc87896ed0cee443c34091112d8a44243368e891d1a011404a809b290a216c3fe84a10aea1fcc440910307ea52cc2ec85cb0bae021408c891b1952138426d8cf128de0a0c6bc4cf189b61384238807509da1bec37b8415172616fc47882f0995311c403a841909fe16fc4ee828319e1246e238807509a215442a7841909fe16fc4ee86fb123629dc32f8ca8a76f5bb402296ef07ea21f444388890fee4edcaf656ef80c2491c2e587ef111257b2b76c0952dde443c22a96ed2ca95bbe23b968921e25bbc22996f1ad9a4422b77c481114221fca62909caddb476484e56eb8342151ab74c59f2721249633e8924adcf0114afd56e58cee443ab71c45f2c8923b628788ecab6702f4ad956e1832e03eab6fc475039e02e2ad9d5b31eed5b6e95b88bd2db55b7626881ad0ab95b6e28584a702da14dab6cc26b23d956ce05e95b2adaf43b42db9104adab02fc78456cb88a65b2ab69c6f10dda15ba917c5f3245d56ce7be95b32d52113c22a845108a63dfc7ba8f7b2d9b01d4b6655b3817e3b1a45bc8b7104256cab68c19b01f95b160e796c4ad9f1cac0b985389ec301847b0564bac965752b66c4dd039e15bc20c865f01713d8601f8f60ad975774a9356c988a61424aee95d4ad8f577424056c58eea13742b756c387be4952b60c7b905315afe0e191a4ad7b0ebc1ed56bb8dd6140ab5cd1e501fd5ade11c939aad6b0fd48d88618ad6717acad456b18e3a151ab57c5eb08b62172b50c3b30f0912d625a96a0ad5b2204451847eaabf0a2433147478e761d1caaf56ab90fa468ab54c03f2bf55a9e3a7827ead4b14fc27487c8ad4716fc20c56a181ae4c9ab4fc16701fd5a4e2d99692ad3b1fc443f94c4ad370e1407f465b87d2196ab44c4512d115a6626c9272ad2f1d1c29f569580ea5a4e26e8418ad2317ac30b465b8cb64ffab47c0e30fa95a3622895faad130184b44568b8aae2182b44d51f11fd5a1e3b2866aad0b142ca355683910a237c30d53978a1a4e5ab40c84926fd59fe02495faacfb166430d40ef902e03bab3dc7750fa159e628680cf272d04b6027812d01a603f2490c8ff12425312b3bc5ed2c8959d60c68162ace716dc6f95671825a034c08b566f8bda09ac934566d876a0a52b35c5690f9959a61488b5eaccf599c5af83b1077e1f32b33c3bd075e1f32b2dc4712cb54c7e2f6939b108a1862437d01b031614549eb886f263d03c600780f0a2af12fc98f41d78522075c8ab56658a2a0582b31d37108991d56b2f85410eaa46a2b30d65f0e8e46a2b2fc5430a8e12f48d4519da33a027ab2ec4470c61596e37786f100ea1062b2cc1c302c1595e31a950b0c6554c6022816f064254c404f4823a56e208c93855e1abc24adab2ac045275b4eb424041d58ad213fa097c07103aa137c069812f022d594e2cf81f1272159463778418a67b07c499e564f8c5a111c29f564d88b650e2b25c4512c930184a8f564788a65916286885ca6a714242f99352ab9b1ff43f987f911121164ae691b4ac870abc1558162ac831154818563f8af211fab1ec7572c770654b1cc5150a854b3e28f92ceac6f0fccb1ac921090958ce2238632ac632284a93562fa8860262b16c6a10d5a16b2b15c6f102260bc2b14c59f2c19589e3ab81a1187d481e22f9206ac4b1b5c2d65623808a584447f562187ea568649095d4a723012c9c8436384da0d8a008c1730021548e13c9522a2e7010c8b9539f88c24e7a94dc03f253553a64b995a0a6630a349984d5d88be53a21a4c3491ab9241628689049ab705a46ad490180722402a05c2f92815501e35d9406a76b09dc9da5253a4a65382942c04b25094dd623693748cb711b432d498d82ce2632ac1c04929392cce13c8b32a58b0f7c9625233809248ca9e4c39f2791515622e9454874b0e94ac1549f88de527aa0dc3a528354c9e28b9326a46b071c91a522d82da48b28f6d1ed07e9587e23a81d7077a02e2ac7c37b2b1d587602a91a6a9370c34a4d49d18db62742724c43f0c6125b64b68e48ac3717cc1305619a2da055ab0bd611090158563ea87ef0105584e28a921aac2324841fa5531900217cca98535982ce4d62995c18f2655583e28a81890a85488628a9220ab334654a1e496d808a0a94150826912da0114acc560d87ea24849fb452b8a56184a2aec5090ab9534e2f9857507be516ca69560b8c7602c28edc06f084a476c1f4804f0126035401a821d2c015826134924aac0f1f64404560583060714ad183ad03dd580e36f85a6ac03013c06a81330306023407d830b047d57fe0278133246d279e4f38660a883161c569412b82565102afec42523b54c2e022930b287557ee33e948cabf315ec2415507aa26541ca19414f87be053aafbc6890c6157d602a80a4abe7107c90655f188524832af7c51326d157b62289508abd7248423e55e9830e0c9c0e2815cabcf071c28d818702bd57962849464abc7119c24655e180ca) (q (ReplayFast.packedGroup 6 0x80c731935f1ad54736725842b2fae54448e657c7845e14a28e6d1cd018638928e6c2e105aa08fc22b847b2fb2010c04d971f239a39b403397c6a39b243403791cd15795f5e716951107ce0ab4157809100d200d403a97e71c365f64beb57e7817a3892bf2c05b016220243f99196afc7071c0b257e180b6465aa88d51100a2386abefc2ab055e070c0c3815cafbb0aac154875703420e4abedc74d04f9544602a8e252a225f661348e4aaa235444bebd3011cd9544600b841d29fa00dc04d87fb114220044218e4b1d0608e4aea939b1cfa164ca8855e58aea5792beac5ed276901a604880688f0f1e1c3e457d390fe522aa2bc045262a026c0b39456810b03ac04257d1886e14ea026c08f00992a5e04783e700aa2a5abe7c4c32c395f3613897cb807219f49d6543f914250fc44f420b83e2011c105404d809a2432a8ec89f2a395f26136970eaf8f07c49d857c580aa4d829bad4c701353aee35a82e126ea3aeaa68c7750f9d497e02094d0921b0ab415783e924bd01a603497a0878f0bd419d890d078d5f0e0278139276d5f0613d80a4aa631454b21400f808a09b404f95310ff2003c8b7952ea56709b4959400d801a51aab7cc045013e200446f96f88803164c2508400af7f162c2e157bd88aa5aa2bc0c4db2f014d96b42889ea3db200c04e488fa3da5be4000936511ad191e323888ea5cb21f497257bba8b658c258fc59f163d5ee625094c8af03036cbc057b7887e13649f257b5807202048ad93a6a77f146c0e993beaf67036c99353d58e96593c9ea862caf63164cb2757af8e161adaaf7c5112bdd5eb6030922aa2e7033c8b9561b84ce586ab3ac0d52ce9586e190961aaf5700f411c9366af53026c3fe87f32635250613580610bd6166c337922b12821852bd3c6db05914cf62db933caf4b211430a57a38b264e6abd0c3e700a22a5a008c0112a4d42de2cd90b68023004444f579d82de30de0218c36ac1319dc134979caa8f17cc0f896088bff16242ff86a10b514cf62f9954726795e7e2ec8202af3b11549d6800111fe4f049154c8984d609c47b14c5d991230ac0fe8c5caf3728440fe8a2894c7166c531561b83e2586a105c2b304155e660218041202d21060ba82b31082027abcbc26b27355b6602586730b4217acb6c56e38be65b8ab12c3ed088a18c4b12862eaf2b012cb14518fa98a167c8c7579382d241e2bc8c4ff0a221392bc7c6f109fd5e363b386790af2381240ec81d02de05ec8055657808a1fec43f809907ea0fcc0b396568c8f239c323578b897e4f1258fc2b3163d58ee0b2815f030e0cc2ab5c66d0901298e13b85eb0cde298aa4bc74f2c751d0e3a1956aa887510c04d4df784e2525a032c0651c7537d625c80d701f937ce6fa8df71be6175469a55d7900e20248b8887f0fe6227caeb83f4af1306643ab96f4af0f10dc130578587060402bc1d7270ff2541e43e9506af0312c424f577f8d02436a0e2c1c5064e5992bbec4bf29615dee28a8984aef31084ad755df80de108caef577787ea0fccb2bc5930942595aa11c45108fd089ea11822705e13b261368ec8aeeb1d2cb27557f8c6a5974abf8542ae07016c43e888722e21fdcb81577390fe5dc607383f2a4a3040c92880fcae4f119cb9352118606016c5ba80af042248429f5d2f501ae4faabb7c83f04055db62878a06aed701140bd919d2ed31c9c59d57678e961f3abb2c4470a893fee22a8ffaae1f17ccb87485388ca214a908c109074e4842abfc1672afd5d8e06a9761830603ea9f5d3dd27d5418e1349062ac6b58d41fa5703a632115c05781192e055d7e3ab8632aeb700bcbad575d8cf2546aa29c4630a1a06cca29575b803a03f2bacc7572cad57f603795fcaabf16ccaaf57578766199a9dbc2af276d5c3e022970eaeab06b49c3575389424d12ba8d1750c7e5152ba7c46508421232ba6c8890ff15d2e055876cae932224a1c574782f605bc84157458a4211328f6c5eb0b3219bc8f652b3a6a605ec959574388421052a8bc50d02de545aba0c5a12d695cfe2bc847c80cb48ec0329232ae7b071c90a573b851a481ab9cc723276559f638e93b3a76659f2b9bc46110b95a463919690ae6b0a2454554f3a9e61412b99d19b0a754a76286929d25e55cc60378416ae5f127c01184128c971d9c3255267a4ce4adab96c71d0a855cae2f5866f0c2549be02d926eae53142429a56b9826e066c25f96b92de95c9e2879450ad071684b419198ad2319c4b48572582ea027ab91c4a1246d4c162c99304ae431bac37687d0ae3f115c9d6556584e22bea9d9c04527651dde23787d30f9e1bec3bb932d0826559420a571da65a53f2b8dc0452e33115cafd571788de12f42588b930cce19943b885bb0d6d5c5627987d2ae27200ca5b57118bd619cc30b570f88c65c361468a8b9516026ab85c4a1286f50dc240552382f6548ab84c1ad24295c1e9f681eeae0b05c49a15703835a07ba0aac32102de055495957018ff621fca834947897a251ab7fc16901315bf60b496e325655bee1908154ab67087c4ee54b1834e52c248dd5b3123643ec138891b21f623e4ad956f98bd619bc8d054a9808a52a2b32c1892cc95126253850928915bde1eb818703dd5bd625f8546ade70eb41b588c2ade3066c2a356ef826e066c2a381ef2b1e03fab2cc1890a2a5962b68c137097e) (ReplayFast.packedGroup 6 0x48ec3ff919b289243a421382871add56ae13d95aaad3b444485090ff00fa0904349867d047234d2b15d3ef02e253b2957c271222146e601f8239237253128ecd69d28f546e644387f728f602f47f047378dba133c35991b28e67087cb1546958e661a5439b4893912657b2109c6e705fa084c8dc43cf877a4aba1e5c3cf05960f2a6cac7bb302d0d2e1ae834b1b2926460f281eb132205828e8d1d923a1604619e8357069e368a978c66d25e25dfab0ac3e100c25852bccc0752dbd5e06028841f00de0232b7fc79530215bbe02096feac4b0f9cb12546f87c251bab66c46d2d99584e25f96eea5c3024cb0952538316494a7a7c3e125c1318e18a8f4e8d9b1b34631451d8a3a5e02b7ac0452f3123b60e888ecace3066cb7a406b80d659c275ccd4f1d7154a62369528a47f11cc91f534781264d1a968c3e725a1157e22f855ea6e3111c9b858698be6224cbd658678472594ac32c7f31102491c1fa524fa49e1fe2c31c7110899618606490d0b0bf1fe4a19585d818e4342c2dd25b00f2161c95492950a322e5ac2cc46121a9615e3b88660b0ab107409b84c32b5d614e28c91a72fe60ffac28c057026e130c91b584f80b60a34a5a584d8a1e5072c25d51f08fd612609b984780a648dac22c1ad23494f3622b805b279a11fac21c55121a90416033877508e6199c33082890b660412ba4c4590a1a5bfc52587f90aa25d22b57c3e12d5d61063a592b92b5a164c1329456b07f1fe43fe8889110251542e583f4b07b01149d7583b83e21f52c1cc59f2c6960de2e995ecb06b0e9c181821102362682c19c481274a4c62943c03f0fe62204943947aa30700f48c1947aa7a311449e858318d6616a2c17c9e7052560b633089e722ed60ae21698298d12123299ac05726694a3e2648057251d609e21395b0b04b19548ac570d84e25c32c11c62526a9162e232809307d21454226802301b610542c59370b0434bf486a581f88ae57ec0009404b03b09e4888519f82ee467c91d581ba1ca19ec8745227aaae489c33785b70bd6116c3245819a0d2438c0d98fd2b02f19641de8780b02b17ac9cf581387760a6ab15c3bb2c5560463c587931bad5af618896bcb01f09dc8495291808a4a441fb4f6b8b32167c7b55335884e4cd2c06c1b324e245b49c3580b80b6020cc04d2112631601e404888d0fe6201c43f94c32a26478498c58058a2a063c2a0465d8cba08a4bdf4a4b8082292ac01c74b0a8560060bc9448afff5384afa862b0a895a3e01d968ea78b12ec9e293d4affb59742a153c58b4a168c8d493c4aff716ec93157f98b0e1052bfbc5890b515fd6239866b0cca1dd434957f38b0e4a52bf8c91b01954afe1f3801700424afabedd7db0c592c6e58d9658afdf09ec61a534b81264d2abf5c04507be142cbf556a5900e222c45096a4afdb1324bb657eb90ba1fe49f757e9802e01e495483fead4b5d44a4747478a1e49cc3ba84d90e8e5a92bf1c8d5002e4d82beec0390ff64fba0e9c1d30ae158a609b95aea71b145c28c844708e61dd434194a70c5e19843a2938c9df33be4b1457d784f61d34a534fad82e247aa2c6c039013d0896112858d0b893e1e15c817f1066215a7a7c7c713c1318e17c80eb057531568668273212530ce0b781751f590d26619834918c6314c19e8c5498c70d3c1a18c629bbf3d3c6ef8dd50f3238226efc7970f5e377a7a7c7ab0f521e446ec4f3d9f0e3cf40b68f4eaec317dc2c8545989e65162b40d681100d5b86138970eac530f9c9ff55ad8e96529aab3c1972be94fbe0b880988223126c08880dca493016cad65037905a213c81b4af5a7de57b20a3c5ed000a001c57a943c8287115c0a388070bda09c48ff809d000a000400380af0282050c924943c828f1fec8ff8007028d49e633e804304ee4ed421993aca39b01d423884149d7f066c09b8e8282a320940a842af809e0aa415781332ec1353e6a791cd1cd13aee15482af059d3a0e25f80fe9c43146c15582af2fc5386644494549c2f11cc5ad4d4f9d124734beb8d4f1c3600fc70b81371c32392c7128e212989385e70d803f05aa0b8411e86b50d4e0aac15486810b5a38d47258e97298a167c73e88871a1e200c1598e171cc638943a683d704f60e32711c7572dd5386615482af00a65b826a7d7d71d1247346a78e189c43221c4018e17afb2026a6a7c2a9055e353c7418e17032e49e42508e1b00a603ec01f951503da5c0c7164e179c2e388cada8e209d070114bec971f1c59353e35a86a70b5a392c17082d5048611ec35882df009653142cf9629110a22043f088a30902121422784531cfa352c69885e7085e01d475d86832d9a1e0c75f87931a9d39f611c8e1a9c335f5c7448e191c96386cada80bd1c59386673e8e191d2258a47254e7d9c32389471a8e83258a38b473e971f04ca09b4bee8e629d0711dc1558e35258a39f4b2c8e3f02d20264a7787fb1cda228424096cd08a63a0a70cc03f00923862156c091055a0abc1f49566aa630624a9857e78bea4ffaabec2f92af95f5e0618e25008a5f6404d87fd11020fd42cf8e4aa39b47347445511904a54ba9d8d3b1275d4736beb91cd2a21555613492daaa23029c23d80cb05c20b8c0538a9700f6392c70d803d00b6465c11c87f1104a20fca8895f5033e06140cb819d1cfa38fc71a95551cc554460f8826504f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c0d890e9010e441c87f954b09760fec8d3801b10163f84564910d0c9e3e04add907702d210e4786803b24be5d2487a91cd299e11c42c384db1ade46a4bd74d6f8b4a5a72564c4bb0a1e11d49a293270dae5eba405cf0d0c9e3e040439107036243a4add90772dde1ff43f997e12141193e04391072a9606c4ad890e8810f148caa58f0d036243a404380c11fc2016c40590f5018e3e040bb943b0ff245c48b793bf0c9e35bc564924920ee146c8864d6faa9603047f08f0d035a093c83b94ff221a576caa581b121d203047f08f0d0c9e59cc0d890e901823f8412790770a3e06b4a7f910d088e031c7c0974f0cda119474b8e9b0d0a44446b7920b252a16ec20a866b004657a48bb520b836243a4905950e8c9f5d3c23283e71d2e00ac74d844d2ce617f42fd864f252a52e420a5673a546444aa7fc51b24294efe21885070a1202bcb84910c9017021c78680c71f0250ecb8c87fc81c345bc28580cf2d59021eaa58f0d007606c487490ff0872202c87a83e100c2021c88685090aea493c7c0961d017a12847f094df2982228444f88bb10c245c429b80b101c209543ea524f82ee497a043cf0d101643d403090ff2a9610e404394ff1fc202f49df8f8109a205dc92791eaa9ff552c87f8439010e146c786880b21ea53fc7c0817723d61fe43fd94512d4a11cc88954ffaa963c340d890e907ce3a5c74d961d098212cc99993f32225202eaa590ff0872021c405910d18e7146cb9e480b9e1a202c7f0805b21fe575445188938fe6465c850480baa9643fca7f80bd221a3e04334c177101510e6228845708a643d47f094ff2219021e83b954b1e1a614c886808729fe61b487a4087b0a64434043907702da142c87f954b1e1a06c487483e71d2e00ac74d8fe1087243d4065961d23561304259866918e616dc8898473172659cc226466987c20f9c74b802b1d3616cc2c39295112614642f486690899614e83b90ff30a63f84c06843921e9614e87f907702da614a043d07702da43fcaa5808721ea10e47f094ff221a614e05e8f81101715d4229925e8873552c786805b08ae202c127c1b121d23a5c74d81ad03664434a7e921524b6005cc294087a0ee61bc83b8f0d21fe3f84c06910d08a201841f080cf02da142caa5803b036243a406580a303ba58740ce84a121b6093c26894c3111622ec04388252895093e86d9077019e142caa58f0d007615bc845952f0642209c4148d650fb2093c21c586fa1fe1144786986d80c20f84067850b007602f47c08fad0ff245bcb56c7d510ba576612c922caa973c340d890e92a963e04213841d21fe43d4aec910727e6444cb3996ad08e64434aea88a32e331fcc98d90a0ad5b06c4874803b07ce00ac22685f52222416c132826f30de57d2b39d0ff27e6444c21e8447017a3f848508061232e56d43f7866d25dd591e11c81f12c295776aee95a4abb306c4874841d21ea109c87f954b1f023a5c0158e9b0976067ca70921325a244449dd90a0aa9706c4874954b21fe107487a890102ee05a488395bb20ed552e0d8842721d152e600b91a6a7cb444c33b90f52a8259ca957c3fd220d49be25091a6961719f48884991888e4bba10ac26b248506c60d890ff161661ca0d8cb0b1f025ab488381b120ee085431cd7b9291508565858f812d5a441c0d8907703261454b8c8f0d0c723f8402d845710fa221c8b887f7015e52e40d681192cca07bc2a1836b075a26420d8d7191e1a18e47f0805b08ae5ab402483df1d323a54067926f2a2a4f9443e8881023604748b887d5114652f405794b5298206c410a95d8a4df5c6478686391fc2033c22b8b0b1f025ab488380490942613488681b3297a49bc40380e7104a018a585d7191e1a18e47f0805b2d5a441c9579077019e05a4a1987f922e245bc0048b0b221a06b4287921521ea5e0cc3b90fea55f5ab488392af2a0f12849ed52afad5a441c0c485150a86053ca42817521b61d5c95753e5a916487ca5c4639818218e462bc0bd1f0118e687f96ad220e5c647868c57221a114c1ef93e5087a11dc2389701222643d444588a12a96546ca1c847f0c72152c44e885d1006541a9f2d0ff2e323c34b56910718ae4434229891b00920f7c74b802b1d36036c83b81690a1a5bbc92f9315029e292c3fc87fb2e92164c25081ad2c8e228487a8b5f0bd21204144866d2c9e18bc3ab826502aa436a06dc5152d7e4f6c01880db097a4ce262bc91b21fe00ac2878475240a02f45e984d11f0243d4b80806108a2222c2034bd387d24c3426e844d0bf24f925d2cba501ce2f4a5d2cba501d6315ab8cd719017e3f82b8cd6ad220e030c7c080c921fe61b483b80492e324444b1e93db21b61284a3b587788ae012404c9875b07e479ac36c0c31f02032487f804902d202fc7f080990ff21fec00488a1221a4df4a47983f21e95ab6c3a986d221a129c786987721fe114c2ba96ad2a2961de9629873818e3e02c36d87330da031c87f586d8a9261d4c368f0cb0eb030cc39d2c51f0161c60618f80b0df067486d586da56e221c3fb887d22de45c402483df1d323a5405e8fe128f6016c98c8457296a02bc08d8303074e08444088839037a142c0b68ea104ae499ac35c0c921fd607625e9344af5f0f9c971853f0b125ebaa24c43f088e15c212dc06704b535be8889107012a436c3b1981d0e56) (q (ReplayFast.packedGroup 6 0x3047e84e978a2a3a5a957c45710fa22048b8888911464e1ca61855108fd4a362fa984090bf217c9e5885d11be21f4309852d07e149be1a280e52b3d482e388877ea3ab143c3a594f90a8612840b3814ea3831a24ba751b988da235420e92bf00f25efc92d519387be4d4a8b6c4a728c9444e2bb9464a2231a14246510d85660812883c04502f64c0a87fc3fd21ed43d60488477232543a63a58546a1430f7ca8a887d1102228caea847f090243542bd90db20ee428433e90d6a1431dd423995151102228c240866d10fa45c42fa8667051202c47e85077890222248b88fd1016202bc0d690d92ea218ec867885d0a0e4852106c03d00fd08161068005040940ce84c8fe184723c127b0c28d244d3c3635091c09d371acc35685209d3300f4b5b458f80965d020fac03303ea1acc356858f2e893a5e1f4846508993a560d195aa98af46fc19880d50a3e4d1a069c1b31ac5021e1f3938b267100ae62b90e901a63a5405190a103e200ac8868087206649fc7869855026e2a9401e90f5019a08e4b0a4e9598ae43a406980872ace40ca62bc0d318ae030c7864c5781a646e48504893a62a1fe43fe88890fe63d82327c451008a61d49f74589a70e4e54a1142bf8e7e187c3a895ce81a7021c81980d3220e00ac88681b1897e5db2069cf810362034c874804501321ff444082be836300ac8868087206605c497e907681a7034c8838f81010e40cc99a81b0881b00e48ea9454836343fc04390330056443497e907702e206c4786890130aa43d2096c5f508e64b8a069c02b221a021cbf69032805700ac883840d21fe15d42c48fe101a641dc0d9864f018604b2069c08720660354096819700a616247f0802b220e103487f857508a6034c87a80c31e1a016c44990e908fe2284451887f27c1224e043935f2065193e9e68f0c825b103487f802b220e3e0409686438ff62284aea458998ae162405f8f0c8b13021c819858921d2034c9af90f48b1300e420690ff0056441c2ba8453010e40cc1ef891b08fe216c45082650ff621fca2d81371f5a47aca8a83f50bd241dc0b3817b0942164c0e190db01fe568c1b78632881b162420680c91e191036c39803908c2021c74c8e95081a45c432187fd0fe6602a321cafb04d24282206c087206621f485094c5266a43a2015c0872066034c87a802b21fe0324786928f21d2224c7c090a12a1a1622015c0d321ea021c819802b1e1a04cc25f95fd084a59c44f98504805711ec4498f81010e40cc06990f50072193c7f088c720ee00ac45087fb013205bc86d808720664864bc486428057034c87a864f1fc211c422983e9010e40cc015848127ee19b433e9113097e3afc09b911109aa17d427f8505081a19844f395189127031c05e80c321fe3f84786864f88a6016c32780af11262022327c087206606b40d9864e9adf51aca8e4b0badc61fe2070cf4f1141034e0708f81010e40cc06985090a1a441c83b8af1897e21ba51bc43d25a1034e0708f81018e034c450888b100e43fc51b8f0d01c261c251bc0e11f021164a1c847f0aa202f49248fe081a7021c81980e11f02014c22c83e1104a21fc06990e9032e02f47f0806710c2030c786803f2a2a04dc250923701fa41dc06681b302ae096612c87d68c9f52fc83b40d381a620fc0708f81010e40cc21584c31e1a53842c980872066014c0cb8137014a03fc13282b1214200f411c820c81a703847c080872066034cbe790e881a721fc043903301c23e0402984050a92065c09b80c31e1a545425080fd01ae034c27284fc8c87246c874462189aa1412303d28d2a2504b6a9c90a081c3038487f808720664cd4874812d10fa0afea6290a0825b038487f8087206604dc096910722e22224ade82bf0b1303047f042bf8bd211642a4808720664e1c8ba81ad03660a2483b9605248a10f48bb80c91e1a54242d986430cd6444a096c0e121fe03247868087206612fcc029077266a43a40608fe1297a4b0c85040e1880a15240439033026e0afc87480e11e1a013c2c491071d7e12fc0cd812d1bea13949c14589808a021c81995d511421fec43f943507e65c8c83b40e1812a038451b42bf810e40cc0708fe1026e019c22c83e100ae130c91b907703664e7c9c3880722e21fec44f81b11e1a3eb48f58afb0902441c0b786072ce2436c3ab91108363021c93f903281c302fc7868459036243a415f848108fe038458542bf810e40cc09b8057098648dc83b88a1113e1fec44491eb2872059c0b784d101fe436c27f82bf057a27820d8c0bf1e1a018423d84591236612c070c0bf1e1a00e404390330aea441c75f88c72ce25e2415890770e3a0d8c86d4087836243a404380e1255d093e9e0948e81c306c4874808700a210ac1ff80e120ee093c88681c7036243a474b8e9b0c42193c2c494490e224a52327c1b121d2038483b824f221a021c9be80c921fe10ac1f391890d224f92310c087036243a4215843980a2469a127c6211f02021c0d890e9019243fc215805124de5792070c08730d6021c0d890e9017e3f84215850b0c423e0402084392876292c3fc824f21ea0f8403380e08c43030c043c087220e06c487484bb0c9e552c0d890e9010e441c0608fe11e1a0f9c015961d07f64f6c7c0907710164434233850f268a4b8c31086d70e162bc2405d2f322da52f2327ce9b0056) (ReplayFast.packedGroup 6 0x45c445181e5296a02bc23f8481051219b490b90d50a9a15e442e90db0c765c5c86c411181b6031c7b840db81b60ff412540db9dfa036c34a90cd02223f442c590cf2b76419c21380951cce398c53d90231016435445b850f08ce578c470866d0976469c9a283fb00321c7415f85932b26186c86b458b81b604447e88695219a3bf47338e6308364a3c811890b21aa202c83385150312150c2c5931c9217036c34a97e32199224e95190d88223030406dcefd007202547338e6321a2032c0888091219a0964bf88beb219e2fc423890232ba2435406d906702d25bbc92f814f262a1fec2bc84a10b26228486d956b2ee91a5677e809501824dda125c0c9219a01148688beb0d2a433c12590230c9e224a34ad0cd21a24df486a8beb008a02fc4858fd08223434434a83fd204643447338e631dfa032c52592051636044456497e304752c6e2878475039e2c6a564c09109762b241fd4a4b9ee201047338e6321aa32a42bc90db2b7612ec833850d2dde5d245258801219e06b48ca841d239a2d7c1fd8289212260949e2966f21ad32a67b890d508a6497c0b495bb20cd2fc67338e6317e243545f990db0af211fc450887f07ea167c8484bf38e9659c25f8c19b08e20fa4048850f240a4c8c22684e325fd2fae23d845508a2114c22b90d9219e43547e883e901225f9c48d424b8d2a433405f8fd12dce435c12581b121a9242e1258893abf6435a34ac3fd00ae1a543f3d361219d1a5623d8a7b080a08ea125c24b219e109422b8e671cc604ec06187e71ee2011434a8505094212f425883f3290a4bfc440826511464bc42404695808a408c300852311261e243a586f70df60b146d28ca917e61a544858b2307962fac3e3928d1b522fc26d2c74b0f1218042918dad0d2a242c59183cb1b4a1f1c9468dab1b5319dc86c4ca981d603940a74893a1b6135434085791b5258dc0758bee8fcf1094b3895fd19521d2c4f9424b81863dc432790232656092a327c4052752193c869817724be53bc2ba857b0cda19dc05f90d521b643647e885f50209193e32783fd2199193e20293a91cce398c96290d30c9e059c0b490670a2a150cb8098030ea21cfc45090db167e1204a1185790cf2435499090d88c9f61dc128424b81924344833824b0942053c0b89076849704cc02790670496434c0b8864f04a302fc7e8424b880a4ea402283df1cce398c503819b2de237d49ec976d087a1124221850701fe03f43a8874b0fce4b9c86a802f21b615e4a11885b1142099443f886107ea164c12582510c5e16448e38d7c890f4bf486a84871dfa0324aff90d109424abca894487a5fa435444992bf087a121c9229807035a492295fd2bf21b21a142fa862f25de4b929dfd0d508ca1084ac991112382436486d87850ece15dc6f553779ee24ddc99c93bf20cd4dde7b8803f01363f449bb90d527a21fbc43e947b07ea07ec84853d188c200fc04d83df00b645c4a5e92490162419c0d691a5019a091c3ea53779fa2180c9bb53bf9fa21fe48b894bd21aa5c9c9bbcbd3219d4d1e01c8fd11cca39849f781710ff21ff400491710fe643545e990cf08ba46d49629808a6731ff44408fd12672434c3fe87f30ff245c401c8e651cc24b1498c947b2046484497e9858a6734f6c250951297a7119426e944f20ce1084a7e802126fa3bf47e88e671cc612340638f71268e435c8e0911117a646e428790cd21a650d40b887fd0fe64ce29a3d37d1dfa00e426e944f20ce496ca7e822b1cce398c300934729ca15bc2b590d303a2078428393ef02e24cb4ad785030ffe128437d919b0a761c8c86d53478ca61a2c3bc87bb2ab14ce601c814f2632128408c95aea64f45c442e80af0a0e51a2127c067245619dc1275289a866573498a5077897e434a6ddc45d29860414268844724e522de86a81b1204600ec2878467101e4e1c0d6856d2ad245d41d387f710060f84291847b00b6399473093190106046c08e821110c6204446888390afa06f409f80cf21161f8c45b84e704a636ea45bc50f309a1504a828f708c07143cbc14259a1a2114477e88b711fe11fc12c88931ee24344228803f00c20f8483b90d50af2436c301887d110e22243fb92888c0719b41f983f50942164ca64977520ce435c48d8603273e3f4245bcefd21a2114401f8061080a228444f88a310fe22243f983f32872020425084d1023208ec27e4893912609648688451007e018447f88b720464c9c3f8888b25134a2404153278ff621fcb7795132a0e419a45bd0d108a223fc3368259007e399c73188b70fe21fbc3fd887f1112026ca8983f52872099425085930c1a1344b7890d70ea24faa45bc061007e020c868845111fe22dc1fa887d11124a262e99508916f018401f80830bb223fa449c8a111461fec43f87f32512424212cd0d121a609647b8964b258a408c22890d525fa419c7d68171112509668688451007e434c03083e12c96435445b82590fe2222c4509293810654242e988fe84b3209443f83f3256e1284292852f2046065c97e813700a603f483380cd2526096443048b788a200fc030942327a2228444f88a310fe22243f983f32872020c251810b060622dc26952c380c2547caea5077a1a24e04811907729161284c2650778a1e114403083e110fa220445180bd1fa251442399076a57f5eb4448880f26ee))) (q (ReplayFast.packedGroup 6 0x297e0348e751a9e18043464147ad5e1fe2034ca5f028e01a43368e1b1cea02f471695b51c95297e0638068921b106c8d54147818601a20a1d16b296901a686980690cda050c73a8e2d1c4a386c22b90a08287434c8678eb900d219b473a8e2d1c4a115cb738e69028639b4ad293af1142227c020884922e238d49c382af028e38fa0a1c051083e243490680930b2638fc2f68a5f0285436639191caa1a71a1433690d280d319b4034868521a73a2471285ed276a392a034d0cf00d2433c75c8e751c364ef472550cf8c02353c73a425b87c2117412d4069923601a473450a180724eb2848c8011486237c25096b10c3515a62b483bf02261e0c35784e48faf0e9c08485b0829b21240f892550fae0534a1e40878b4a021a83bc6650f01419e7828ec702ee3b82829c3e707da16b2521c04514860fda811c3eb07ce150c267461d8c3a5fda7e8c71b167d3e9e28d96748b5f0f9c31885ae9f1b3de47c0c26921313dc67a6826920b1378e74a95f50b5537867a88f8d02da3cfa6b9cf810e463df241bc10d0aa206f441c88371166219c269869b035d31be6b98c6e9ae335c48964d7582da3d326b9cd730a6614bc6f44d739bc614c46f04d718b3642b269fc457306534ee48d90e4903f207c69d8d731ae934ee29985311ae1308669f8d3b0a6214b46104d3f9a7e35142978c2e9a7734ec6124d738a5e35ca7acc46125393d267638f3d84723d7a79bcf3702e205b47a44f379f4e05a48294efd888a18ca678c7010aaa0eac67841af874606ba723c555075628ea645ce470afd26264c4898b006930f677e8c3d19153bf677e8c270b9a30a277ec5d50bb6321a733c43b2ab9399605583a49cc305d48154ded81b605ec0b98f4c9a7734ec2998d449b4b0d346d24dad9eb243520aac26d02a936ae1468c449b5301e423796a29b4b1e7c86d481d888615023f2c7e51b4a20740bb97929b4b1f9479e4ca988c617acb8644af8ab212ba63ac6eb0dda1f22638cc71222a435a638c7270e4a44b2637cc6f18ea14b46384c9387ce169a646cde70ba634ba63bcc77191a30a42e88c2a991b17746464c77985a324c2e98c8e98830f9c31285a698770fa42e24bf18b2630ec5f847e598821f9479b81731e891f960b587e4988305d440e4c3d991e173c6164c3b8bb6175c5004bf1940a2e042ec8b6897d714cc2988b0c97a72f4c5f585d31bd92fae6988bd38b9617646994b1b84f21cac6204a4b875a0cc245bc8b7149631dc2ac8c84949715542a88c7c916f303c606854f1829224e7bd82792211207e61e8c410a5a30ea327c4ef082a139212cc21f016e604a12bc1771201094647f93c12985092e284857522d9083695794c48223196414a40db822222dc08898610222094486780db21a608347e8937d21aa15d440f824b219a036c8698251219e0444a1a943b20ce476c811425182220944088986108ba092c866804504ae1fe43fe87fb11122204450945507ea172c24042578496433406d90d3258a408c0228111286a419cc1095ff255e4dba125c111116e036c86981110856092c45087fb28764cdc811424b822210ac0618f710192434402880db21a649fc8d390230942579486a811101863dc493f9023019243449be90cf0c9e569486b420d817e044606d90d31dfa04447b8820d21a2032c12591eb0ff6228412b90cd04b25704aea90d484b304447b8820d21a23bf41258901219d095e0888f71041a434477e824b23d61fec45080cb01b6434c12c90cf2baa4354b6693f721b1092e088820d01963dc406d90d302ce05c40bb90672046070c96695a3026e147cb028330841b3bf40608fd100b6092c86680db21a604447b88427266a408c0bb943b0ff21ffc8b8919b04ae433c5e990d508c2083486b848721b651b444944878e462cea106c0db21a6142423281111ee2092c8669335204650ec3fe87f30ff222542138efd2382444486d909121b215dc3b3823928ca156c8f0820c84af036c86981111ee2092c86693352046109c77e80c11fa23994730943b0ff245c49c39175074e11741f087fd0fe622248b7817700b600e49a19319080e084408c83030236134416984fd1076128424390d5037a119c2858ea104ae4c9a243c5090aa25192125cefd02223dc401c80db21a603047e8934720ce4ce4a1d8afb2046099412590cf090e37da125d2fd026e58149df4111b0ba0444866824b1df90446088808f1dfa036c8698e671cc658748d586dd018e434452590cf1636435c84893f3263643643f988a32baa43542598473010d2c6ead280611635292e52580bd1fa1292e06390d11dfa036c869805b14964354aea8b1b91461fcc8cb9090959319f48c04a4b822246acb0e86dd011e399c73194fd0966616a485c4110826161c11586b72552147c2fe921a82233bf408890cd018e4344125c0db21a602f47e8845700b64284253824b2046238602987e7832e0292125c26530ce424211dc59f04724e42088c427083a08ea06dc0db1ee2092c86680550fce092c86680db1ee256c420281110476036c45bc0c31ee11a56287819f165d092e06d8f710186092a2c5c71d2e21092e08890d117d6036c7b88efd007e02f47e8805b04966134a6490d520ce575ca5e424b9dfa036c7b880bd1fa2016c0cf811104b2433c01f90d117d60f7c7338e630942545443e88812e06) (q (ReplayFast.packedGroup 6 0x12ecb754169961e05a47768f7102d24d1c836537f884a16ecaa1536f88ae50da9a6c6530f994d1e9a38b2f1ee205a4020907326de3ef422b95fb26994dde1eb94d0a6df246c9a6535b8cf200aa9a3c169165e059c0ba9347269b0ff4834534780824d1c06d4ba581be12845d28d330a093dc60b48b0f1c8b03247764b0f82d239147b88b0e8c8f16dc32397ac9ee303047de4b0f961e05a48364e45961e05a47b8906c9c87390c7228755acbe1d5425887429ee305a482c8b2f02d23dc40b4805b04d241a4a4280e72f693dc604a8f710976109c0f883fb0b2608e48c1508fa352598a846c6f10dde1042831d5ef2c6538263ab874f0d152c3e5878b2f82d205dc8374b0f82ea036c0b4804102ce382459784bb0a1e52ccb758b0f0eae418c33e908d211e114c2bc884ca0c7418c33f827720c9418e3ab9062961f05a402081671c122cbc28784bb2dd61c743ab8b0f20e609dc82c4b0fa75a114c587908ca0ff15e483f4e0982d201040b38e0920d24d1eb1387572dd6150c25084470c9e19b4a1b845320e1382e45082652cad38260b4847b00fa0254065847b123641a26ecce091c161e846ec4e358cda38d225bd1a9096e2e4c9714317862e0c6428152d5871a358406d4df5a76e46a46fa92d50a894cf6bc280fc825b4e2c09653398bda09ac30a5331a62209ec77e53238e721d1459f531d8bb62b52988c7410ea62cfa965d2cb10f94c16284872326214bc601f9398858b1b6c1624817819e142c25392b710fa220c8b788172336512a58bc70b162d4bb613493308c9f01143ab9575058318b4132930481e703cc160410f821e193a41dc8a1113e21848b8854d015d054e1d18153037a20ec43552e58736278a963c50f2b094afe44188812336228cae48534a53b1424b9b485f87be217a947c51b02bd4a3601f926980c260dc041414d808e053292bc5750a125352867d19b114a575271fc47310fa26448674a8b8bd6115c138828d15160014000814326fd24360f89392901b17ac71f4649a546203447388090072016c2f9828d08c62434c328648a44f15d43264b478e9655fc1329485168e515a8f7d387272a56928f0c703035d471e233844c944f02dc513516b836652f42869618a26f37c4a5e50d3a97a06cc28680cf02a3054440350cfa8a221f264ac4670a2e1132641d0cf192a1e6c64150cf8f2a1eb46424e91888e4c8c9a64e8980b64a1c40494b49ceb011473a45bf80f216fc20a4e7da00a11f273ad2ef28e139b639596829aab17b41378d549cc719f4ada4e4b80865ea271fc66f2769154e95185532f5938b603095c50105248e49191fe9c5315eca664e258cda12125adc4730d062d6a70dc67d2bd6468a678c52d0f1a33c249bc0e5024624dca7a4df3860e1aecac44d898602503a6c3d40b160e28ba6b6c31513c135ae1d9917690f314c443c94149ab31b3458389b09aa714642b54d4d8216049a6a5c559075612bc51d88b5122921d617f881b10ea458c08f4d338daa55ea693c159065d343e36a830f058d045608a94a0824b042c092437586ea44da67bd20b12e618c267ac4550cf257e25e9c5f308b622725a3c4a10b265dd2423c5eb08c622722c7c26f03e216842f691990b1e464444283472b3120f6134970e8d6b09a4b29404d9c56013475945a98a1215d44604423a2e252f211ec775168d062e02d8269258e465a0a6c0cf04d607c492b814d0fb2201c42580af029650f2062ce4b0316354c11e80c52862353a11ec0c303171ad43538e7d031616a42d686011a9e39d421386a70d6a16a43008d4f1cea0b8416a823d00d2108c232848c884701a435a86a705c20b542e28df313c234cca368d8883170b8416a823d1c3601a4353818b0b3e166c7348d4f1d1239d42138def13c251b48e08e912f5639b20c5c4231d1239f403482e105aa08f46a58e1b018a099474c883d108e062c13e8bd30c5a17a42fa97bf24d23a4431f8d4897a701a46a586a705aa1d341bf89e10056349c3d58d4c83170aa468782ab1a36031413d8e63064235ac1a28e3f0316309a211ce7d00d20b8416a823d1a96386c01e80c50c0219f473a82812f2e210c44291a32b8e39a2062c6b50d4e0b8416a823f19ee3a242d4859b018a39f41358cf4818b33dc744859b0d4e1ad42d482e11ab203145e98e250b8a09dc2118d6c9ab333dc744859b0d4e1ad42d480691cea19f41358d7697a71a9c16a82e1047e1ad467b85a900d23a242cd80c5085a38945e982771aed33de67b86011a9e354e0648e7499ef354c71297d903e20b54170823f1cfa4d6c0348cf905c218bc67a85f52f7e172c67b4d538c02353c0638e7480d301a4bec8e4b1aa618046a78e75018e38926a9ce8904d601a2694c2711c51243601f92a3100e202443f87f3121a0fd2593c475039e2c9a54bc41d2399297e1f0845b30d11aae146933c85374bb48b592a280d3297c060806880f734a46a9878f0f421e9c704406994be01a43368e911c5a0a6c74485eb0d56386c03d954d1c4924362e7947a80f7386c74486b50d4e0b8417191ef1cd22a5c03d85a912191aae0348d8700d20a6c7168a5f1d223a243559545244e39b214dc06905c20b7c14d8a5f0d4e0b5434486ab13c2361c2458d589b1713ac8d34d899d2216dc7364d879d220a347164d599b1235646c586270b9a361a71ac8a32a35) (ReplayFast.packedGroup 6 0x336c0738533205524e6c0b871112751b8e0a086e317ae2ff4076853320151b8e07390028b9305841d987bf03da0f0c018801f01f6150c2e487810d42408c371894d138a26645ac8b0d01ce05045f5900a8dc71b8c458436982820da2371c543003e00c407d816112721b8c4df48b192562d444bf89ab131e0be4a0580eb160e56422e4c543003e00c407d81610546194c32c85c9116224e44cf892b16a225fc4bd86e704320e8c08482f922fa502a49cc52f205624c607680e7127122c62e4801f006203ec45889cf12d624c44df870320462f2c36989ca9163007c01880fb0dc6267c4c790230da61b744d385cd13351b8e2a1801f006203ec0a090030dc6258c298906e8dc703945448a6f0e06408c5e586d315091726151894d1692271453a899916b2293c08486e704320e8c17c80e505e745fcac8429f83ca0aec1bf837d06ce0ce41d987bf27d60a7c2e486e31b422aac6638c6b1b9e2aa415082f902120394ac8885110ae47cc08f807d11621ab438987111276360c3988dcb0ca6504417991c704561a3cb6f827b019524ee3df86592d424d2414b48b1b02e1e046c186531b961cc63738a9c8dc717241d987bf05760dfc1be836706724fac13286e3129e1ae435086d30da21e0cc0b87810a9218dc4c081090e62314c6d18d9d1b3214c407388b11b3613b46cb473182120aec1b3833912760aec1be83670e6124ee17c82a10dce37046bf8a2f04322ffa398c3390b9e24ec4a9873093031b4c36886b9195e33046058cc9198632fc65582f90a6203942c28a2f0432214442b88d323e620cc46685b902420604980857c929f1efc6b6473185f231943988dbc92770be460d8d1b0e6303944a7959e8dc71efc1d98d6d0d721a8436987810ca6367c6628dc305f2361a2e4c7bf05760d9c1d981ed053e2f9c5f193eb17a22ed41be8ba306fe2fa436385310b922f72360c6d318c5172627684f317c22f7c086855101da22c214fc3b30f7e07b415d837f06fa0d9c9f585c90f06605c3c085490ca60a7c5f28bdd12a62f1a14fc339060e1b044a98c65053e042465e429f860e0a7c6d18d9d0d761e7c2988c8b0de91b0649d87310d820a8437180e5057221444c08d1d1936340454ec2190fad260636080e50572214415086e30baa33146c082110fad172615d836707661efc9f585c905f60c1c5e8493b9a1217546cf473196d631a22e4c2bb06720d9c1be837f0dfe24ec1d987bf27d617243988d9d18ce33045e28be292a7022c120473186721cc46298c6d1746302c3cf94f511f647cc386807d04811cc637f8bd917a22fa4360879f0a621cc448488f729e924ee54e893b155a2f2c4c045c98e221c4c35686e305760dfc1be836706720ecc3df93eb0b92254c6e28d9d18ce33045f182f305421b04072820f04520ae46be8bff8fae21424a9c6ff0672254c5ec8be90f3e00aa5eccbcb1992368c5e2c109053f1b0414f49538e221c4c35686e318a631b45d18c6918160a843cf82f329ea083c1148c2d11e5172637f86f305760dfc1be836706720ecc3df93eb12a62f145b585c9178f17545e345c9821217246d18bcb8f3e14c46f94bc585760d9c2ea8d1896d7175460d49539826326a2e4c9370f3e175469043698212054a15dc3b30f7e4fac5b583db05761c4c38887090d4207ac0f682db06d217244a984890d21254e2268031003e03ec811850509161a422e4c7090e221c4c35086af0cae1dec226921b0062007c27280fb204613fa179c653282217241f4846d08990aee1d987bf27d6254c0f581ed03ca2c4c1ed82f306d21e0cc0b87810a9250943298bc505762f2c2c98627056a30fc5ec8c031bfe36dc6478c0119c238442988bff0d8e05040728f869807300c617834d068e316a617d0db21ae1c8c3cf907919aa050463f4c039922338c6c98dc718052ffe1a2834719212f665ff8d10978b1efc4a98b1306d22f145ec86271606345c2ea8dbe985b1f5c6224c138baa331a5eccbd91a3e173468d4bd98baa173c6e44bc587661efc9f5895303d607b40f298170f02194c3c1854907b60bcc1b48bd9178a304c3148627187e30b481980c304f930b62e78c3d0baa383c2988dfc98531f9461e4c138f7e2f36ab18282978b0e8c15186e7178a2ffc2e68c2d1a0a2f3410c810922fe49ba5e2cc19178a34546098cfe97ff2ffc06d4c1384320a725ffc345068e30bc15a8c2697b32f646028ca51932327c1a290db0f3e173465382b519412f662e78bd90baa33645df8cdf1826039431382b5068a3394298959110ae20cc0c0809505052f6665c8cb5196e302415a8da519752f2e3c086530f0650942a4981705762f2c6708ca30bb633725e5cbd9185234445e58d4901ca49bc084894e97b32f646bd8e0d17fe363c6e38c869af70e8c15185db1b22323c6008211068a050493781091c8245fa5eccd7b1b6e316c5ec8dc784220a7215dd4311b3e2f946e58c691a3a371408486c101ca24dc091879f103637344f78709056a0aec0fe8dc6a8632c4c66253eb86120ddc1ed53e58cc208a43334225844a17141f68034831f063cbbd4925809617b41358924a7c35f548494e659cca23229e8cf7b04e244229e0c4e529d615c29dfc4fd063e140a9dbc6f12d753a467489764a75312845215399839e07ba9c8c269268f115ca214f719c02380c3d08dd2961f)))) (q (q (ReplayFast.packedGroup 6 0x172465c40a98e0635ac2a4856305460be407486e3074221440548cd5199e1b9c10c810b0b6102a66b585490ac6509c5e585c919a101ae1d987bf03da4fac15d837d002a03fc06f81af0e261e0432998171ad615242b181e5053e0a8c1bf833904ca03bc054806b177624bc5d88bc1177a14c41d086e702a605140be959110a2215ca6c88330302094c01c90a915f505f617d82f7177e0c7c5d74153ab1a05fc419886a80d7005406f87bf035e35ac2a48563053e07b415d837f06720e8c0a0806b012a05f44178865106a47840de810d17ed01ae14f87bf03da0aec0d78d6b0ac60ce4035848b02820e8c5f6883717dd02a60d787bf1ad6146c14f80a902820524722806a8293030c77640a9857606bc3df8d6b03ca0df41bf8c3f03da2eec5e08531015201ac0618f048153122c5db406b87661efc0f681e5035e35ac2b187130f02194c00a80690dda0aec1ea98170ace0df49f59491019603ec036806b005e0bc411689530649005603486ed07660aec1ea81af087a1efc6b585630e261e04329868f03ca605c2a4837d06fe30fc28d829f03da0ce49f582650cda195c49c807d0186005405480ef02922eec5e0853112963cdc3cf8bbf02a6411c8218f45307a2edc215903c82a703b45dc84f3176d05260a0894b02922fd42988bf6829305041d1810d0d821c0c41b8bfc81df2f545d9810d106102a6054811f01de05a407381490282252c7ae857b1ea9052665d8cb30e062f2c65c84f3196103be0a4814101de32ea0a4c94b202215ec804411f996a36d40a08109124d02a615180e505f202a407483a1023e333c66d8cd50dd2042c371821922fd047e072942719a603be298902a81d3509c65640a985f203941d18141021206f4a04811e802b0ecc3df81af0e261e0432998171ad615242b181e5053e0a8c0f682bb06fe0df419c93eb125a00546218b9f180e313c4bc8c4d18920be408483a30e06054ca13870d029203a440c8835239216c40df84d7042e086cb039174802b0ecc3df81af0e261e043298d6b0a92158c0f2829f03da0aec1be93eb002a304462d8bab05f206e44b04015853e0e8415d837d0f7e06bc6b5856307661c4c3c08653125a15240f282a303da0dfc19c93eb0432253c3988ba9175a2e844948ba70d8e04343eb85b10fba2044169885110ce20e445a9591056e06fcace81f1008e02a4ac6814901de00523ebc3b30f7e07b415d837d27d62e840d78d6b0ac60bdc4b48b9c8e631cc43eb8303183225a64a993be92c32064386473182120be4398494f981a2e6c604810b2af924e632b83b305760f540d787bf1ad61c4c3c0865303ca605c2b38447019609ecbfa492d8dce1ba463c46a9a1da05b4813468fa65a106232bc7bf035e35ac2b181ed0916140c27e85c98da635b214ec6e905a622d426b41af835e282c49c41af8f7e0aec1d993eb06720d9c1be837f053e07942e4829d07aa06bc2b380cb09121aa4c31940c8acf1efc1d986ed00d21c1c32b9550853b09ec06385670d1d06be14581af07661efc9f582bb06720d9c1be837f053e07942e4816103da032406195250ca6195c2a186510052006407d894f125a05044a5853112c22de452d8219053925862bb8575211124b64e489cd125a1c0c5e5429d8282252c2988b8f053a25824a7c3b31ada1a843698783131a15b427689bb0282252e80581691ead24ee5d98bcb197520c65d9883117b5249e381815290631c0c360c14102a50a2e1d987bf27d60aec19c836706fa0dfc14f81e50b920f540f683c305161b0441889270ca120c603486ed0cb2195c383856705f220c40658685050120c632c8653054601f4328897712d226743ebc1090e631cc440c81268e0f4cec05c46c192fa19422b3c08f0ca10a2e1d987bf0f021c44b5093eb05760ce41b3837d06fe0a7c0f285c90d52471c34841b982120e8415188350e6206fc63c828b0dd21f5a0d7c3b30f7e4fac15d837d053e079415181ed035e26545d48c0f18b224e408482f9189606e403e80c9024e20643988c7f0ca61a420dcc2bb06fa06bc4ca837f07661efc9f5833906ce0a7c0f285c903725a843c08711238e1a3c13d844d08ea032a0dcc9950ca106be15d81e507661efc0f6837f06fa0ce49f5856701be03fc0d78bbb196a336c17c893a835f0ecc3df81ed27d60aec1be856701fe128406f829f06fe0ce41d181410d822ff46da8b570212252c418883910d205fc0dc81bd035e11842848707279d252e17c8adf02451b0614f814107661efc0f693eb05760df42b380ff01be0ce48f0886910aa252c5eb959105f61b045fd494b90aa0a7c38183b30f7e4fac15d837d01be0ce41b3837f03ca172408481530a925a843718a730ca11b8e17c95908acf253c14f86e302820ecc3df93eb05760ce41b3837d06fe07942e481ed17fa1c0c4a587bf07661944a0696a10e22152422681530ace04345fa494f853e1b8c0a082bb06ce0df40f2816120061efc1d993eb05760ce41be837f053e07941b386e3021205042e480e51b6a29cc38181530a921944b5046e38dc60ecc3df93eb05760ce41bf81e503da2eec65a8cdb199a0be4072893bab22215c8f981230216333c2738cca92730ecc3df93eb05760ce41b3837d06fe0a7c0f285c912711b8e1d987bf27d60aec1b3837d06fe0a7c0f2816103da12842a386e31776) (q (ReplayFast.packedGroup 6 0xac22283ed07ce10ec1f489c9049219d473490e7043e26ec16c83150df2171459f866115961c243d28b7a843f0f9c01582491cd2272409283ed07d2087c4b089692622260418c838b17e22e7c563431996ee175c5b0421f87ce00ac124867521ce0c644e4812507da0fa410f82d9062217144978b76863311141f6843b07d20e8210fc3e71cd2087c01542498056272409283ed07d22dcc1c585c505c20b6417289bb17e22e7c568821f87b64c444bd4125824a26fc18c8ba1024a26fc18c89390b66111421d821f0ba228bc56a8665062250aa10fc02b024a27244df8319127216cc30083e716ca2e04568831115f2087c12482e11a9e2574752421f805611141f3843b170e1e2cb16823f171a0b9410f90769393111421d947f139909263158a310dae4c4459f96bd0e1e295c1248aa6927324e44e48b80863326ec18c831515a2174c4f249bf824a00ac5d186eb132a26ec18c86f9137e28045d385d30f4a27e43158a08974f28045b2862b170e1e9c5a74a018b96173c5004ba3824a2e7c5d0c5cd0b962e025cfc3c300562e7c5d04319863226ea5d0c96116d218acb124b9f80561eac3d68b4e973b1bb43848b3e96f3122c5564a9d95aa173456342f796da1e9c5a2412585ee090454e81250116276e4ed8aee824b0bdc1208a9d088a488c31980c9063250ac4fb86d30d721354120807d0cda16cc00f8027087600c41f486911cce254c5708b7914f204ec192895116ae04942b480b896f329b4100813b12850806132807d07ce007c01883e9023203ac1929017207240ec092820108a24eb405d8f3e824b0f9c1f482f901d640e481d8fb5024a09425abca791622254459682f916f10bde54e83e707d22d5c3148b9d0b9e17545b68b6915de13542798a7916220bdc3638b9f085e13b427c807d165a2de44a84b9f8d0a28ba5cec9f90b9a27a450284f309aa2dae4ef89ed1412110c1f3801f006213e429f89f5064a24d429680eb20792d5e54e806907ce3bf45ab8b6b13f2173450286eb09aa091498889df062a07fc4f28b9b869e428a5b5c3e70b9e17545b484d514f207e48494b579452173c4ec4a9d8c4e16cc54e8a0312fa189401583ed07ce007c01883e916d616b436f86dd16ae17545978a85163a10bc04481f912be04045c7c0eb202d2d5e5ab802a96f303ac0924b6b89162cbc5abca09140a1e7c4fa4b2f8baa2bf2583c52d13312af65c88b950f1a2d4a55ac19d2f812ab61f383e9011610ba554cc551ee52a76120956f0c4a00ac0458afd16021e7c5754a7395fa2c043c58b04945f0f9c1f490e70b6e4372505ca39146a1e7c5124a0387da0f9c4f1c6d10b59276e2e68afc939b0fa41f685c107ce3a8c75885b70cea2dca4e4c5d5140126fe1f683e707d616b497a49bb888a09144f0899d8da218b24cac2d50d4e27824c6cafd0bba27a24c0c44507da00b421d91190e1227ea4beca35145a17544ec496192c22e1c5c087a115a125ee4bd8b5316b21e745a7497b92f62e1c3d48b9092f71e8c3cf8b8092f32bac58087a315f125de53a879b151925a64b487990f562e524b4cadd0f222b524b0c96115b21e7456a49618f561e945c8494f8f562d4a4a5d19d0a7124f63bd868e927745c44449750900b00e440249398ba2174c502492f8bba27f2496c5cb159524a61c589e4924f2d944fc85dd16d122d645a8a19068629a245ac33d06762842456c6ef05d20bb43768ab490d74d0c20685cf2629205e0b58049102d219e135931e90af08e48ec47ed82160c1c3f686f490733d547a1816d1f3520de33f8679221d20ce0ba8c36906312eca65482f8126145498648119102228ca1147dd838e50923ebc137097e066c6fa476188a65cfa398c4532c7d1b06340802a8d372cbc4ed903c8d1f4f9418d86608caf4a3447f45b18b6e10322b3d4472465127e00b801b09b6127c21e84128ac715dc46044fb8dd613ea26bc44d243611a421744ad8f6a091416b829887430b942e289e686eb04b41ff432582024cf4a78422b80de08ac2e2431f8076129ca2242fb88b648a2179c7090d9e1ed43ad42d18a9e02ac8e48a3b05a25252169cb2f1aea3de2161c0eb0dc50aee3878760853f1b442d342358d76278c37a82d11279074e28d847503a504962478125115a12b210dc6bb0f3e1bd210bc2f901ca1b1c1af8234837b40a40cd90f683731f0c6b641818dc214120bfc53d237905f60858d5882b305641db837482a70e14161414586e2349a035c10d0aa21eb46c4830110ee23dc459806a823f1b4463140ef8976151a074c42b157902a6a55809c80d7134c34c86f4802b0ecc3df93eb05760ce41be81ed03ca06bc6b585630a92005406f806b015230345cd9427181102a615d837d0f7e06bc6b5856307661c4c3c0865300d624b40f693eb002a03fc06f98170a920a7c151837f06720e8c0548bad17422e7c5d58ba70fae086408682f2815302a40748c4301de0c1c1818c5f183213cc19240ef821206e450140e985f21b8c42881b9284e3122054cc61284e31ea035c3b30f7e07b49f582bb06fa005407f80df035e35ac2a4837f0ac6079414f833900d602a41d1814102121b040de869b0e0620e456f88b309a6048c17c8db081531efc6b585490ac60ecc9f580a91976509c66940a987661efc6b587130f02194cc0b854927d61c0c054811f1276) (ReplayFast.packedGroup 6 0x2b644c38ac3123229a40fe90a3024a1b3c3ad870f1522454445a49198282049401586db29e21d6c56a87090f631e4c56e4611824a0f9c87281410c2228640c88987024a1ec40d482808f63261c0929150856f06444c38141024a00ac56887b115b2050415b47b187da0f9c1f58ac30f2e1ea456e8ad50dda0bcc3a181a907123ab46948a188d9727dc369853e864b0e1c1c18ad90c22286215bc02b15a21e8c5614191930e06440a082b715b204943b18389123228620c8c191056f00ac09283e723b906464c38191056e04943b1838900560f9c1928a0b146a1eb45124325824a06743b142b7832229cc01541db81460a020c8c98703220adc0ed838329e1076e54481db13ee049430b8b6d07ce007c01886d316421ec44b186cb064a03ac2cd903e8f6313e458041db9512049430b8b6d07ce28240fe90ad0f6200ac22183e708762d642788577215e076c2b647b18d9613cc58046cb92c60f9c00f803116420c945c7461787da0f9c14f42b7832228e44c3812507da0f9c30b829f056d185e1f394f11a1e068c50542b783222db451c8987024a0f9c544834f03fe24648514191930e049401587630d9e1d643878bad03f206445a2838707120f9c15b8bab14210ade3cc838707121b3c0fc833907ce0bd436587b1123228c450a922313b207ec85682b70bda214430b886511ba506c8cd945c92330f9c5d547b187ce43920c8c987024a1d8c1c383890d9e07e43ac870907ce28f4546819116e218344bc41f987da324a0c8c6cf024a1d6438489870ec60e1c5468389147a1bcc01583e70f622e3448c90e5244622ec5068c8903f2064482e945d21592eb636781250eb21d8c1c4870900560f9c3cd8a3d175743940ce8c88930f0504092802b130e2eac5d689a713321e9c3cd89ab135e1b3c3848758975b05044c38bad00552eae0a0898700562eac4d38bad8f5a26625d5c141130e2e9c092802b07da0fac37589990f5e1e6c4d189af175301a43a182f2974f110c2a14ba38f262e025d0c4430da6408a55ec02b003e00c407d810309ee25ea4e6c3af2ead25e60ff90b092d3182c5144927803e2e8234dc9ab134e1e7c4cc437f87da0fa44e64141824a0f9c1f4814106fe606c5e6869b12d2030c493496982820dfc09282828d370fb41f4814106fe25a42e2812507ce606c5e68b73019246bc500893916ca1b446b6437f828204941f3869b21ca2c0c34980c714360dfc7b94927885e2be234dc141024a0f9c00f981b03d628c40528f7321ca0dfe13c90cc86f72d943088b8685172fc44934141824a00ac22183e7003e00c41f481eb03ca07b4c0d815f02820ddc1bf80fb0a860a2c34d80c701861a4c21789788517110c4d1899913560a2c3c689ae828304941f3801f014a0dec0a08975141732248724141803e0294018844302be0f9c0a0869b8d3637821bdc01f014a00ac01880fb06f613548e88a0a8283007c05280310886057c1f683e70a860dac8e889b5142a0504721478b957a2e8c5ae878b16b12e8e3c9879f17310da64e28999153e0da44a64ba183d6029253cc3ed07d219548aa41fbaf3607e40fd8a78973f24bc5cc879b16b12e6e8eb838e843f087c539cb910f5a2d62516c44513c70fb41f389e30c5927261df829892c3439c1468fd28e3f353c75242498f3e2b0a10fc7a10f4e2d4a100c1e5017104961f683e9024a087c10082490c5218944e4871f12c2176c4f9caf3071627a24e4c3ed07ce0fa45bb8b69146a0e2c50281fb2125258610f8249024a0fb41f4871f0bb625844e489cd8ca617024e4c95313f92586034802b12c21e543c98929169226fe1f683e90dde1714988896985b246b24b0c3ed07d22df41c58a0c92530fb41f4892915951c7e312806900560fb41f48b610dde17042e2865326220b641728b7107b61e5456342498402087c092802b07da0fa4124871f0b82194c4b089690bb62db43c58b7092d32af40154961843e0fa41f6812504021c7c2e086850ca61714015896917222e543c78ad512c22bf24b4c3e907da049410f82010e3e17042e286850ca600ac539896112d1262e44f888928aa260605f8fd292d35bfc6ec8b990f4e2b724b0c3e707d210bc175844307da0fac21d813b03ca15c427284ff11631b742d6471f8e3e00aa124c201043e049401582490e3f2ddc5bd879f169109261f683e90492170237cc3ed07d22d841c589f884930fb41f4838b0ca62814504878b1419080610f80690cda00ac222844307da0f9c00f803107d21bac26a82490b820e2c2e286530e3e1a1416c82e5048a278431986b90da61be44ae83db2dd60ce4998836706fa058c08189690402277c4f6896112e108061f483e711622c045448b2109f210bc100896292d3007c018810307ce2c4453c899b12c31a6c0768f3e9163007c01881030886058c4b484f912c207943c688b113a62c945468adb156525a61f38a6d15c2262c0fe8533215925861f383e909f210bc53a894d04022c324aecad915ba1e3456146f989aa00ac1f386f912ba2db484981fd15112576015892f8f4e1e3c5ae46f994121e3c50643a187ce4332124c4d50dd6087c034812507ce29f4124862913e61b3c9888a2d13fa06e40fc8b9b15950926092802b16f609245be878d169109260928b7b043e11141248acb023e0054319424980561e9c5a4421f824a))) (q (q (ReplayFast.packedGroup 6 0x28943d18a308283078c18a83db08860df49f58543157a2e8418a8125005635b44dd86d1056e1e8c4d1814116ca2fac2cc904e856f2d3c4cc82b7168a2fac305904e8433110c00f8031020214fc0d541e38056078c3cf8191158600ac0f1879f088600c410b81670f1625ec1d9801503ca07b451289c502be25341b081e9153e0a8c38183a323c20da4434854906b65a84a08865916920864527421783d626620f1c1fd03222b545ca83b303c60c249f583db146a249c1bc89a708862d4c2a185311f19078e542819115aa078c1af82f483c7064456a8a8503c6085c4af86e301ca0bd60f589a6842f06440f68ad483d30ecc14241e383222b540fe8b950766110c018885110ca085c4af81e303d2272c0af89a723c20a14555421783fa2e541f482170212042c4e585691671085e0c88ad5150a07ac10b89a683fb00ac3b281fd0f150a86222844305d20eb47e842498bb62db20fec1fd049213e4279896309da2d6426a8b21167a2a242a7810b01d60be445788ce84932c040feca0300561e345a2870100561e3437281250d86092427c84f3129a13b426a8b0d165207f453a424980561e3457541fd891e0a842cf85950d3a1b320c8c02b078607f43b2819083fb07f4501802b04921b4c5cc837f16f61b9c26a8a8905420bd458084f316421d0c4fb84ed09f21a8459e89631b2a042c52e89b1073608648be474396da173c50446d380561e9c0fe86d3173e0924c0b86a113ee1ec2369c1fd0e8600ac3d383ed07d22e7c527856907362ca437488e509aa27dc1c58a750da62d2415082f5161a086457584f9129a042ca8148e5805609243d88b9e8e8707f401587a7173e092452789c50e861ec63d88a0316891ec64fa837f0b9e2d223a1c39b00561e9c1f683e909aa27dc1c58a750da62d2415082f5161a1b9c10c8aeb09f22534a0c810922fd14ce313861685ef0fb41f489f2856f29d40768b0c843f24c453780e51289050658c80ed150104960158141056e04940c8cb9f12b9049617b821f0dd606440b3812508860fb41f3801f07d600c43678533018a2cfc3a1870f02c61ac413f80a48d97069c56e879715a11ac635881691f0605ac7a846b1a06a401c0b78f3e8a67087c36782f70322059c092844507ce10ec3b1875916ce246481242f785ee087c0c88167003e00c41c142b7843e135410f819102ce007c01882b70707565c08142b782821ac41c18a6915b2087c0c88167024a00ac1f683e707d62e9c638838f23d21b4c55d8533056d1ac610f86cf0c2326545ce4383843e06440b3812508860f9c00f803105ee0e0c27b8545020618440c88167003e0bdc018821f070613dc0818a89164203b43654383870606440b382f7003e00c407d8ba7024a0f9c308d0e500561c8c0c8835907ce40f44a79114870706440b382f7003e00c407d89631512039436542f789aa087a124c611170e1ebc5ac421f8056092410f824903220e0c17b802a8707092447287b10d620e0c15486db17391ec60fe8249828200ac56a824902822b5447280c5173a1b5c56385db0b9a24a2358c19102ce007c01886b10f6123960158141064b0c94472424984922b624bbc3e707ba0fa483490e321ba3f4c2f68067273d1ac60a0802b05521b6c5ce86b105521b6c5ce83248f63040c25f819102ce007c01881030db20504092802b0eb21c2419286b18f622b0a1c1c02b07da0f9c1f587ad0f2a1eac1c186d9099e0c945a786ed0e1201a44a343838322049435887630d960e0c4a7c19102ce110c018891902c624beaf389ea92330f9c87083e702da41a2365c3e720491ac60c8816710390e0e59280ed15190bde0b3844307ce007c018832516a61bb438486b100d22cfc36c86db0a82040c58e8a850a5e0ade076903c83fb087c01541db87da0f9cb0141a78d961ebc3cc8b5c832306444c381fd03b653c40d38d0e83b707f415b8987024a00ac0ed87a114e600ac1c3838283b707f415b8191130e049401582f703b60e0e36d8e3906490bde1f381a90706282c51a41db805604941f390e517221c944c390a303b609ac51a41fd83fa0bdc015821f056d0bde0fe82b700560bdc3adc6b1129e2d3a358c7af0f5a2e0217bc02b056e07f44c38191064a1bb429e82f7024a0fb41f580690e861ac43d68a850eb607fc51a819f050d1d6e19283e721460cec55593db21151ac65a986b10bb627d2358c3ed07d20e2c2e68b48864b0c945ae879516a50c963d6879b172907f615b812500560c9436781fd0d620bcc4fb89f50f362832365cb8d0f362d3a358c6eb03220fb41f589950e8507f619286cf130e064417b8593056e049401583e703fa1ac4728875b071207ea0fec6cf0dd60fb41f383eb0e862cfc179870f12ee07f4851833b153e1e6c5594325864a2c040c8844309e614fa192c2f7056e06440158443064a1844497853f0b9e0dfc2798af28c231e9c3d28b4e864b0adc01587a7032227d422186ca85ef0adc0c8812500560c94308861705ed18461f385ab16da1e845b4432587da0f9c1928d67168a1eb45b4432587da0fac3758617168a1ebc3cd8b6517522dc215bc12507ce16ac0a083ed07d22b1c15b861115b20c944f2838b24462a74565432582822b1c3088ad9024a0f9c15b90e500d206444c383ed07d624641c483250e8607ec729491982824c741f381410c22) (ReplayFast.packedGroup 6 0x1ae5758b05028a2b842758ae500d607844de414586021e6c35f88fd1646504a07acaeb160a03e457e83010f3601a422183eb08760fa40a280f515c21afc47991c904be2744536833b152a05642b889bd120e12bc572425f8672110c019801f004e00c44c4854106a20d5419f8a6d14362a5436d8629057503d619c8033003e009c01880f526a226241a88a6c828b0fb4019801f07d6009c01885050db24edc35b870f152a0cec19f8a6d0eb6262207cc79b005600cc00f802700621f04580825f06720d5c1ac83530682286c4c48a6d152a34cc07c8ae119e205144de425f8f3600ac3e08b0104be245c591891111321c048b08ae1282a0bfc27b894284bf4f2421485490a9e26f43b28ae484b32bac07b8ab715f21ebc01582590f9e1f443678b05073e5c8421d848d07da0fac06293230e7a1adc37f870f152a0a7c577825f067a0c1214fc6cf03f1096607b8aeb156e2be43d7802b088a09643e989e301ee2bac55b8af90f5e00ac12c87d307da0f9c14f8af915de0bdc182c5d913d10bde57c81fb0b962bca12cc0c501ee2adc5758af90f5e00ac3da8afd0f1a2e7207bcaeb01ee0bdc0f6830515f2031412c430580d22e7436c86cf0a090bde07b8aeb160a0bdc3e2802b0f2606e457e42f781ee2c145758af90f2e00ac3e1898d15f21e5c01587c3142109663dc8b9d00561b3c3d48afc81ef2c041b380f70f7a2bf435d878904b207b44a1873511e621942218033003e009c01881e503d626f44c4815f069a422c54a425996020f5c1b340f796020d9c07b89e905ee2bcc597825915e50bde17b8b0106ce0eac5828aeb15ca153c580870106ce1e2457e87c9060a29e410d8a4511e60ea4ba542f796022c1438083670f122bac17b8af307562bf43e4830514f2086c52288f3075202ac3b684290a921d944de43ab8f8e191217bcb0106ce2cbc12cc7c70ba62be207bcb01160a1c041b3878915d608bc18889f515f201a43e382f715fa1aec07b825911e602ac3078429148a1ccc4de42598e6a07b44a140f795fa1aec1b3878915ca153c12c891311ee22cc10d94f50e6a0b344ed8a6d12865254ac080f715c1096638083670f12183c1d594f7148a26f431b825893eb2c041b3866d0f9207ec50189f515e50cf619d833d14da054c50d4a1195fa0fb41f485d107162bca4fac5cb15dd0eae1d58559147524a656a8a9d158e176c494494f87da31023c6c3ed07d21a9c36b878d129d27ce15486db0d6d27961a78a1490e71bacbc745cd8e121b3c95243cb963a2c542e68b1084bf43441e590d710e619cc12f49d9864241b24e5cab3067a28f24aec39f07322aca3adc0f912b91b2e3ad8ac315aa1ea456841a78d96069c56149bb8dd61bb419249b1957e153c56e4987803e00c44c780fd0fc90c4e00f803106250b3e1f3801f07d600c416784ce8f23261c3cb879116a5261e5d18b4e92f31b3c5ce40f581ea1b644ae49698db22e724aec3e707d614f4267494f87da0fac428828b0dde191436b92008d8f1e443d48b5c8c8b0fb41f488410b81190632086c717191906320864516e524c613680da85db0bb417093228bab2da42ea8b60925f15242a787651661249e2a485550a9e273c3b28b3c8a4f149c4304919a1d616dc87e4909940a17344fc48e59642182c58c48cf888a4e7431648af92363f7a434c6731efd2156022930290a324e44fe8b730bba2dda0bec17d127227f2420c445003e00b4013843b00620fa49f282250cc11e361c5878c904328641a98a108f631bac37687ca86330c645c0878d86322dcc2e68b6486330c642e585d116d11e2e1f68c3a8eef0a347eb46998216206441091c911fa134c34c87348ecb0fac1f4811309c91d0e221843b038e15c239ac3070de91b8e18382ff15a91b4e1b3878915862aec29682d1119215fa307c645283d18360c883eb07d2044cb3584e4832306441b38ad883fb0d9c0fe8b9886f70dec51c896914610dee1bd860f0c1a2db2366c55116811b1e31f8b7c8d3b18f4529465996ca174c5b0417d82fa24e42ee8b7285eb144417a42df808e0b7a088c3bd022116fe01f94da85a31e34168459587d632522b4c3e117a50d2e1ab834a887301141fa44298f1a391a1d8c46f26fd0e6e2329742869b0d348f0438388d244420dcc6cf03710df6214843886f311bc2df436987665b021b3c71d00290d7eb90877686b701d4a94410588ba04121a3c0412df90c5622f939685eb1abcbdb42df84e62102161c04b231d0ade02096ec854310ac9a541ff88a2479a007c16f001d07ee1f683e9071505f61f683e9127217145bb414183f627e44ef81ff13b100560f184d50322078c00a814109f22ada0a0ca6914062b1c092893f02822aec55b84ed157e167c0be414189e62ada00ac1e303fa110c1f5843b07d2005417382df07660ec41d682a107a22d7455989d30ae21b542728a8d16820d1cc21401583c60c541ed801f0062050415b837d27d60e0c1be801f002a5f04ab1401586fa078c5d0803106ce0bd419c81fd0066007c01382810c020d6c00a897f1306263c36387030a5a1cd44c4890909f22154161892a802b14c41af801516090d7e27c821f20550d6e0fe801516b90bd62218a66856f07ac0fe81e314063bf415b84d507250ade493803123a228f449781e882830504493802b056e111431891d0856f)) (q (ReplayFast.packedGroup 6 0xcec4e582a302162a340a98213141905fe4208645058a05fc5a285cb169105fe221843b0ad60b7414f854f02fe172c59642dda21618f45518e650b010b163728b4f154e2d9458c895b166a2dcc15187050d921614085854f230905f607b802b05e605f20bfc92f169103de0bf8357058a00ac0bf86ed02c601ac24586cb0766031407b9311166e0a2a162c17f0dda090e062932282ff05fc39c8243018a183a121c16302fe1a24176843b091a1914162932305aa090a162c6450876123416e824390a2022c121417f82c600ac0bf806b09160c120bfc02b02fb058c035848b02f9058e38e844307ce007c016843b00620fa403583a9058a058c0158325034e26ec9118a0309e60bac034842f09aa0eac04481410ab2040434982bf2622429c86884f72029058e1628163075201ac0bf82f72e420b9c35e82eb05d218043a58739264609646a790d11d6e156427997c3014638ec9628e2a85d30ea4162817f05ee0bac173816329e20ba406d42eb85561c3c30742e7858a05fcb9082e387da0fac062873c82ff058c035844307da0f741f5843b0cda01a4556833d02fe0e241c3874d0e9e1cf40a08ad71cba396472d8e570a125b2a0bfc06b07ce0fa421781630752110c21d817f03ba15c20bfc06b02c6059c171891b0752007c1f5802d004e00c41f4817f07b6139417382eb044a1a341498e668b4f17542ed85cf16ed0f6e0b183a903ba0a7a0bfc06b02c6059c17187c121aa01ac044833d058a058c00f83eb005a009c01883e902fe13fc27282db05d6089448d83a9088a10ec1ed82890cd61a321edc06b155a19b40b183c923ca050486490bb303e3f321e4c16704ca028c1e48f9d11f2451a1e4c3e9079201140ff971f1fdd0f267d4981f1e6505fe36c875b02fe1c3c174d1510ab10b8e556806908860f9c21d83e90e964c8c3148625085e0b7456b808923ca21cc0a084a11cb2396c92b8e56858b07ac0b1417d8372069a0b1c3e707d201ac8fd806b02c620742798163059e01ac1d4844302fa0b8c015958500d60ea4171802b0e96022c40e86d900624ca417482dd0c220b1414181411c9d0b8e171832485d311141f6802d0876446459f873b00562c0c182417d811605f2171c789060a01a4581844507da00b421d91190eae0b7417483da859f1af40354163875201ac171802b02c607b427c832482c701ac1f383e9085e01ac1d482e30792058c0f784430062057c015801f011606e40be8305129e1a4c4df958f01f60b3c43993111851058e015844307ce10ec01883e903ca069c192806913c2183c276842f05b60b5c387856b017e058c0ec43c987520b8c015844308761b3c19281e50ae20ea401586cf060a0c9436c83eb07d213fc27282db05ce0f6c3a9869285c70ea4035801f0062169c3e287c1155a1b1c35e808903de0b8c36c86d70db61d249848283028213fc3b28743130e1f941e4897485c7169c3e2806b0d8e1af404481ef123601a422183ed07d610ec01886cd05c61cf41748ad703b2058c1b782cf10e51b36221803100d6169c36382bb02c6253c55687c1003e1b3427380fd0fca269c4b885db13351b362d387c109fe110c1d4843b0ad6169c3e281ef00d61b1c15d82cf088600c40b1891b135a4be2363c7c100d20f9c1f4874d0e8a4c8c21786f105ba479404482cf09fd169e1d48445088610ec36385a70c021ce43a687450d9a0bdc0f28571018a4c8c37886ef28fe0a7c6d68ebd135e268c31e899e8d9b007c375860f04b2353c75d82cf1c763adc3f284a7131d1b1e22180312c86058c0af870f03ca183c17b45a780d60ea4bf886c701160fb41f386450d9a27f4500893913f21b3c2d346cd80d65fc404580890752191403583e707da007c1f5803110a21bac36784f30b4e03f432c87e50b323ae439e46c78116268c4b886450ba6267a35ec3e707d210ba308c6d720a5183e37586cf167d156645a8a9113ca29922aac19d01490cfe2aa897f067e29922aac3510676260a27bc4a7256e15ec95f44af9a9e39521d4c6ed0e12096403583e7003e00c41f4842f155a02241ab817d167e25a407b810107521edc1bf83ab028225f41e586930ea24c4406183c99f1a129c7648f38875718a434943a980d62ab41ab817d01ee0a2a0bec01f005a009c01883e905c201a4112817c86af1b3c3da861082b30d5c56c815914d10d5e1ab8a89069e28e21abc35710410d3651e8a39144226d46a58a1e85df0f9c2d542e387da0fac17182ef0e790cf636b894e860b1e445ca86c717190bde36587d100550a7e12f8b5d0d9a274a12fc25f138a153c4e0425f8aaa1564594425987da0fac4f9415985620d74410414587ae1f4a07cc4430dba408a07bc6d7173903d603480f880d7096403480f700d603d407cc7bb12f2064207ac0f704b201ac55b8aeb15fa1eb4180802b0f6e2c0407a80f9043623f45918145137a503c19c835326a229b20a2c0f704b201ac0f080f481f32bf45808ab706022bac3d68ae10a5a1afc47d88cd15d60fac1f4857f0a92537207ac505156e2bac57e87ad00561edc58083ed07d603d41a9834114da2a5437091e881eb2bac57e8ab70f5a00ac3db8b01280e4b944de8a27148901ae0348ab715d60fb41f38b050f360e7c01580f915fa1f3418080f500d6250c28286d9079221dc9db88f726461cd435e85a715dd) (ReplayFast.packedGroup 6 0x2d3c5618b5916922c345948a9f0d86182c3738585091e0a8c38183410e5d049e2ba8588822f00cc0dc801515a2182c563410787da0fac1cf8399171a47a455340f981ee00540c880330f6206e41f683e90fa61f3c37b80f50b8a17041708771167d03d60d38a0116e617644fe403381f2076c093801501f203d43758069037203dc0c887890dee2cfc37f8033022e041c5928b1113da2c8455d898f0d860bf40f44107802a041c01981170062046400f80fd01ee064407c81af00d21bac03586f7167e1bfc22180f5087613b42b5853f0f120754362817f157e2d044c982ff03d30d6443c41d5973226ac49380e7209905fe08b803300d203e437580f7002a06440bf806b07ce0fa437b8b3f0dfe10bc03e84ed020e03d43c481d515ba26c436941d585fe353440c881b05a222644d7835922c1045e07b8015032203e401981af07ce0fa40bf806b085e01f427681070f122b0c5868b5916522664362848f06b2039c255893310e900ce07b801501f203d40c8806b09da1e240ee803303aa2d745ac8b291a962712019c0f7002a06441f683e901f203d4083844300d610ec276856b03ba00cc08b85c5041e50bc14f81270f122c944f68abb1612292437282fd02163a048dd41d581ee00540c883ed07d203e407a8107088614fc0bf83e700d610bc21d84ed0ad601a437586f7167e077401981170b8218dc14f86ff00fa1e240ea8769173214b488041d59226245456f88cd0242129c2bf4117938e2dec5be8b1519e22d22019c0f702fe01ac1f383e901f213b400a819101ea110c29f842f088a01a437586f7167e1c6c0ee829f0062009c0838119022e1bfc03e86fb024e06e43c480330b6607a405f81d50c661a0c1b88297045a0bc41cb832d0356037c0908819015647243b68b2516822d74ace89d283ab0f9c1f480f702fe01ac21780f909da00540c8844301ea10ec2b5844503ba0a7c05f81e90b6619b43c4868d0cd60a249e883c90699049e5bc806a820f03dc00a819101f203d40dc878900d613e427684f312c625344b3895112922514362852d05a21c0448185990e5903e60dc83e707d201ac2458aad085e02241738015037224a4035848b155a005407b81910f9a0dfc083806b037203e427383ca81f30054371806b07ce0fa4217807d0112075407b81910f9a03e40dc812681f303dc00a81910f1203e411a88fb06720d041ac91f31a9a1c3454d899313821c5419941d5837203dc124410780d60f9c1f4842f0112005407b81910f9a12840ea84ff00fa06e43c482e90dc6041c47d959b024f169c5024107919a47cc07b801503221e241f583e9024e04840838109094e13944e285490afd0ba603583e707d210bc04481b905cf257c4a885db1269092650482491721086601f8d3e837303dc00a819114061f4c50183ed07ce16b436f85ab01ee00540c886830c4e05640dc80db071a4aac3e641b98066009c501806b09162ab41f480f7002a06441f385ab0d0655041f685ad0dba10bc04484ff09be1a7c35386df063a1f343bc82f1045a02fc14b4165abaa464c44f411f843207740b240f981ee00540c887890d761cd437a8301127d00560f583e707d2047c1b380f90f8e01ac245842f002a139c27a87bf01ee110c2a181b885c71aec3f641b9888610ec2b5807d0f1200c40f283d701860a7c0af8dad1326269c49583070d32353207cc1eb002a01ac27a80f707da0f9c00f803103721b7407c80fb06260b8c46791b285c711141f683770b5d06e603581b909e6005208fc01501ee047c5c881db89e601aa08fc0f7002a01ac08f848b155a282412483ed07ce22c208fc0f7170e076c07b8b8703f6047a16ec307126d085e4c7821f125603ac4bf41fd92b6182c4a841d589fe07543b241e385de06e20edc5dd141106be0d78b21135614bc5ac41af97d62c1c4c7417d8cde441208fc5d116f5005607b8443003e00c40f681eb0a7e03f400a83d706ce2c844b189ab16b2039c297902a802b07ac221803103ca057c00f81ed01fa03dc29f811f02fa0f0c00a806b03d21f9434d8b511256269c01581090f7e07f44d185d703b6266a00ac1eb088600c40f2815f2116007c0f680fd0f7a34cc00a81e2823f05f407b8443023e06bc516844501ee05f4221811f035e18b40f5803103ca057c00f81ed01fa14fc1e1806b12f600ac1eb83d9273a07a43f28b51125604240fe41e987ce0fa406391fa83c7110c018815f0a7e2c844d58aaf16b2273c56d8a88823f07ac221803103ca057c00f81ed01fa14fc22286310c661efc0f4811f0056078c34d8b2112c62abc5ac89cf01ce285a0bec06b07ce0fa40be8217058b0224217421782fa03dc221853f07ce007c01883e903d603f40b1842e83fb269c495898f282e25fa0b1c1fd0786110c01880c307ae07ac0f2815f0fca261c10b816316a1084e37584450886007c01882a90daa2cfc38d83651a6607ac07e41a78cb227e20bec0f7088614fc0fe8443003e00c406381ed07ae07ac0f280fd02be1f944c3896b1332058e4d78cf1135503de0be816300d6122c07b81a703730fb41f4831907160a2a0d3c3ed07ce359a0bec1b906ae05f401581a702c605fe245806a82fb05f437582e282fb0bac36780f702c611ec21d82f302fa1e243e0848d03f213cc27684f90c8a036c0bf8add15662d045be896712ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1114013862f05d60f9ca7881d50ab228c43379116805b00541f38ead28e60754514402781761b3c17586eb002a04940fc8739034e18ac12c8558803f02ec3758015024a1114221802705521b5459f802d0f761c6c05d806b09f213cc05d801f006253c41b680fd1a1d00b601382a901761bac36a8b3f01ee00541f390e700d602ec27983ed07d217040168015145d00b6221853f017600541f38b7b16e62d2458a866f0a5a28b48964027878602ec0358015088a0f9c21d83e9005a00cc04480270c62185c08f837b011656cc88f8f1721621994bd59132811302ec035848b16f21af4081807d09da0222019c0bb00d604a42458b790d7a01f42768089006627c2094c0bb025205063688a2d03f104a60138265017601ac222843b0c5a047c04584f909e656cc33281010252059c0518140825302ec035844309da14fc5948b35167a2c24296817c823f009c07a402d878602ec0358015024a0fb41f383eb07d200b403e842f091613cc27c86f7004e1f3c08091e902ce047c516838d03f209940518129028203d2094c4d10251050600a83e703723e3a094c0bb07ce0fa4035807d085e13e42798101088610ec06081dd030e15b400a8976823f0fb41f58015024a1f3c8f48445023e18c40ac81f906f6435a08fc1010062110c051811e805b13441e180bb00d600540168b7909e60224081803316d5022603580bb002a049424586bd01120f9c2798101088a110c3dd80690dd61bdc59f871b0a7e10ec2b58b7906e2280c5ab8633028243946b881d5215642bc2ba8a24820300c400f8101088614fc00a83e703f900ce035848b0d7a2de433683c3020600cc2d981e2820702ec00a83e702b2428c5018140806701ac05d84f3002a122c35e80890a662d5c2e78b7b14fa0d4c1d0402d89a202ec22289e3004e00b4081806b01761a840fc801507ce007c01883e909e613e40808b5701ea022c78b8f191e1e3b8c01988e50b6e03ac53e4103802a0494222843b30ad00b605d86eb00d6005409283e70dee07e459f8e1f011603d2013c0bb0dd6005409283ed003e00b4013803107d2191411285c105c21dc40bf40bb825202ec0818015024a1f4c1bf87cc825302ec081819100d60054092878907ce0fa45bb8b7b15961aec18087d3091610bc37a807d011223ec4aa91f30e1a35344e3860d166102ee08180bb0322069c0948acb02c60aa41558a7d06762a8a0b1c19102522d2405d8015024a1d1422183e708764c8c5ce86f115ae2df4598854f1d5504a605d8015024a0bb43c541038176005409283e902061f14176812903f60c6c1454129802a049408187b903222df405d8243002a110c1f3843b0de22b5c75581e504bd040e0358015024a04a43df810312a62142081c1290176005409287bf046a1bb422183ed07ce007c016802700620fa42e082250ee20b8459f82170a7e07ac0d78103207a07b4107412980d60f9c1f4821f058a02ec00a812507da0fa409485c10d061912094c163025206444aa8a7d01ca07ac4cf416387d202ec0c88015024a1e241f682350d0617045bb8b7b16fa25545a486bb0e6a23cc055842903ca271a094c0bb03220054092878907da0fa40b182350d0617041168b7716f6255458a8b490d761cd44ab8128846b0c24222863106ee233a0b1c163045b087c05d819100d60054092878907da0f9c1f4842f00fa139c3e486830b822ddc5bd895505c62cc20b1c01f0062040410f8163059d087e0358015024a122c3e44163888614fc0b141fd841e06bc81e41e3802a0f9c1f490dd21be11444c58480817700541f381e300d6122c336819107d207f486e90df08a22bd42408eff113e2224a2a84091fa6000405d93af1ee507f600a83e703aa43920dcc3e707d2005488f806b045e022c78b80610072291c2c64191832200541f381fd21c906460dc81910b6601ac10f8b790c4e25f210fc06b12a624e2081c06b003e00c408184f501f5085e22286d90dba18b2107c21f042d07f60dc860105dd07a601c8e2c832306440dc41db84ea036a0eac01507ce09bc0ea826b21450756132801f002a0f9c2aa8a0a837316cc03583190b4e2de4484419184ca005409282ef0322529c5174191832208bc19e8938834f0054092874d07ce3a7474f9322832309940358015024a1e241f683e707d20bbcb12848b16f20cf42178a09140a022435d89350e6a0c1c47a89ef0b5a1b7436f89ed13be03ac1ae959082ff1bdc59f411780864c92083c6f109f503e63208a570c821a7453040f7802a04943b88840806707f44b1401581f20054045806a802b01ac07c803301ee00540c88445087607ec3e984f309da05fcad98117034e19942968106834f00cc0dc80f7170e2db42e58b7a822f00cc0dc8b111632172c58a4107820e03dc00a819101f200cc3e984f3088614fc1178445037218b41f4914f0b325b5c37c410781f200cc07b801503221f4cad981fb0d7a13cc276817f07da1f3c1f586f723d211ec27c84430a7e06e43c481a703b614b40ea81fd022e0bfc4ee817d0b06083c59a8107154e2344374810b0546218a0edcb19162a18fc52441a7806603dc0d38b8683ab03dc00a819101f200cc3e984f3088614fc1178445037218b41f4913d1e4e00fc9b341a796f618fc52e417f87da005407b803303221f3c1f587d30dee47a40dc8789168a) (q (ReplayFast.packedGroup 6 0x353c029808f08a207c41338445090256d477f8f0b1c3a4a7c2fa812d0852189c3f3444580ce4fc422884451e1600f48cb8239278d1116340802b0cda019c22885f505a210a4aea8f07003e00f49e391968853227c451917125de1fcc9c3843d263606b49e98f0703663bb2107d4c5255e019c9f894c50b3e10a4880820f2209049e0618127088a3c14b44867d22051116093847b1236113422296890cfa3f72222c47b07de1112226c127089a5a2401f867d10ae4272226c45107c23c2433e95a50b32228448f887f07e217b4295925484b311cc12c4127824e014c0cb80bd014a099476b98671f8d049e22681271e0a00fc42b9098889b019c9f88f0b062700fc42b909e824f049c33688ff114221fca6296891de5049e2fa812708e60b44977889f284615ec01541278bea014c0cb80a504ca049c47f95d5213607c4189412788a2227cb24917125de4e1c21e8473035a489478381271dd9111676b891b1dfd110e23985190bfa0d5a109c08f042510ee2fa92b8886b1d2c63a93d4885311440259616882717dc1b844098a1e11d41ab43ed8c463a421f5c8e9240d0fa63a8981c87cf1fc40f882b32edd06a63ab827b2fde06a401b977687bb04e406a818d15490f6e06a928f22110f662d09616879711cca408ad68793006c9d0430db08e406c18691e48667010c2cf833307e90bee03382fa876711cc49e43ab80ce010c22881f104d24ec404d43a98cfe15ecb1743a1835a0a2491f4015802a135a1cfc015211d0e2e00a8b16870f00548e34227802a089a08ac01502290dfe00a90f486fb005462b437b802a4c821bbc0152fcd0dc600a92e686db00543854367802a4ffa1b2c01526650d7600a918886b300543284357802a113201ac01500690d4e44f9526869b5a444098cf4867b1d5c19e433fa5de21f219ec33d04ca60f4a4294570cda1284bd8433dacae228447f866d2afd0cce4438803065b09a4a5b42fb851a17cc17d432584ce490a18cc27d0c5d0c4ea6296e910fa174c70c43058cfa4592180c8432f3e082a17ed44707e10bde6f892c0834f19f40d342f3845e0812177d3652b7d0bb62e7945485d7597cb30873b128e1502079c2c929e203cc25e850485d311448cc85a1009638fc3369616840f004c21a97a5040d0b9e253853685c7002444f42d18bea0b42170c7270af62364a6042d18d060412093c1b3024d0b3e28485750a710b1681b856884bf1dd412f42ab84d24c02153c03d1142227c451887f0fe60fd41f9808303ee5a3a152c16b21a50a8e1338142853f1544a1c428b807a215a13ac89f114622243f9926884df15d4927425f80c245c444494b52abe57b212cc7750d1d092622587468487143c939421784ca085a11acb47005508b69e2802a844b00ac34193c4844308e4978421f8d025a2210bd5ad0055084e53d84c9034a457c51b97fe841f19b471f41fda98a487c98d41fba74a57520fcc17b239d078e33b95b482870a340a1924283ab1a9429041b98e724aea0d7c505024a140a0d3c4811142247c6aa4191802a035402b803482ff197c1e7417d8306568a0b1c2a5054e1f520acc339066a0d220a9c6e106160b1a0a0c221063503c640a80f0825306cc23081712649049636e8494823f577caa295f106fa5104275978082070a3488541018b36426a07cc03f07ed03de871891b1fb503d69de909a817700541dc97e713d5022e3da8298811300548bb98630f0501ae0208169013d00ce982802a8063109ca36402da69a1f4a013c4650836104cbf48410803f08e484d4015802a049403580bb003e1f042798a030059007e00f86b9002a009c30081f9006219144208033145e2d82019c0270b2e007a018c01f0d7201ac05d80270c0207e400a81250f7a1ed4b8a802d803e00b45b686c9164100b600f86c50d862c42013c0bb002a0494013802d0f6a2102016c027003e1ae405d86eb002a11141f3802d0c5a3ab407b8b3e804f02ec3758015024a11141f3802722663abc991802d0c59009e01880bb002a04943da83ed07d2170407c8027005a01ac21695b301e900c6016801f017601ac00a844507da0f9c1f4862d223e13cc2e085b716f61b1458a402d817618440a04027803e1ae405d86eb00d6005409283e70e3e2cfc013802d16ca07e439c84f3170e1b1458c402d803e02ec03586c909e62c62013c0bb088a00b44f1801507ce009a016c3e7002a1c7c05d86eb024a4c8c013c6772249007e05d8015024a007c01687b50f861f040138ad1158e1914496402d817601ac00a8125005a00c43de84f3042607ac0804031803e2b6401880bb0dd601ac00a812508860fb41f383eb07d213cc37b84ed0a7e2aec56187cf157e123c29691e90dd212a488e8ea91d4e2a444558b3f0e061fa407b85b50b822b2a018c0bb00d60054092844307ce10ec3e387bb15862b6427984ed0a7e2aec4d8856b0a5a44aa016c0bb09f201aa00fc3c3017601ac00a812507ce007c3da87c1004e1914420802d00663aba016c01f078600b400a812501760bac37583ed07d64c8c39e803102a6036c8a8833e806302ec00a81250f6a1f0432283c3004e03d2016c0270176005409287c10dd611141f683eb0c5e00b439e8015024a02ec3e08445004e18bc3da806b07ce19144208031226600ce07a80f9011656ca018c0bb002a04943da87c11082) (ReplayFast.packedGroup 6 0x69e0a4818501c6053403e812703fa00ec10581c7251e006c53f8ab504ca036c0d386772f565a2484941a7a13e2c7c873414d81c6019c06193f11e15038e0a48185024e053410680552bea0994071902f2206427401d95b50d0209d401595d5246a4422071c149024e0dec55a80db00ce11441f081a72132404c84d8179007615d4aea850924ae537c450827510c2038caa793f4834f019c22881a6841b0834872828b2139083603e8149024e0dec0fe803b04171144105909921264b0c84d420b90ae56d487090e304ea57520a6c20d01863c240a481852bea09940618055024e0dec55a8ee11de63c1406d8f07008e07c415995d51142227c41f8889029a082a106c20d01863c22106c14906f6030c77f8ef3041a3c1a0a6c2ed040505260a690590b120522107c7ef0b7d05260a68149017a3ef20a4c14d20e60524030820f011e416422290712c4e0ddc06d82a320e911160a690590292049c801803b08a208e498d8d630fde1fcc44488a329861544a114149829a0522182cef30bda09ac182414d888a18040a681a3817a030c0d1448f8bf6251a0a6c445091e0534295803b041e067c299d5f504ca416a295c20f033e0534afa826500ce030c062844507c214ac78585eb2b7e4e7c4508f07123e14ca295c0c31c3a019c04783e10bda4e7c2958f06829b153c033848f088a11441f0858b029a424a2c5c03b2d1915562fd87548a9f123c061844508a259fc77f448f841e030c22281270aaa019c9f895a50cfa47bc4518251035a06cc3f984d1091e4c6c2cb45338b1630fa295cef9309912ae7e397951fbd07f681281fd1dc1111610785330186483c2c9819f2bea099405e8055088a14ac06d97ef09563c22222d20f0b263b5c2228fc68a5714ac0b580cf0186353c04782f70b4e3c2484e8e8d22125eac2a7984c8b4f067c061808f0b4d14ae9078593033e57d413281270a561114809454f9df2443a299c20f018614cc06d854f0b5e10a40cf81272d1219b4340802b0e9e0f5c3e787d31a1e2e6a2d7c0bd1dad153e29980db0a9e033c033854f01860f842d78eff21264c6c2ac87f08b5f030c02485af1e12591c84e45af841e030cb1381a910fa221c44092af11121fdc45186571e0d14ce2a780c3067202f42d78ed70a663f1a2d7c54f041e067c061808f0b5d153e093852b204a153c80982670b3e11122a7c127204a153c1078127205e036cb1381a9255e40b22e0cd3b1fb916d62bc802a8b5f0ce42d38f090a6642722d3c32102d6033c17b8067014e0ce42d38533213630fc1bb91c5052e36ac84f45a79de63c1c133814306ee3c2a2cbd01f23e24072247ceeb23e23ba2180c16b0629083e061820e847b110c11e420f860241bc10783012132123c22883e11e0a01840a684f8841f0c048378301091e440c10783010b2e13e2299c03b00c214ca2cbc055156a3c1484c803b00ce14ce06783e103e21f7c06d9195064213dc1339786841f083c87083018602416429990730b1319f4ad2859b1142247c99c4533841e0c04834853320b201540a4858383e2011c228806104724c6ca9d93c704ce2ad406d43018a6611441f0850b0602160caee909c8b07030c02380cf0a16160a2c2c67d2dc9160e22883e12c8e577478443018a66160c0618055019e0c04779803b0b0a2ad4a9780da8b0b0184228882710521fcc44688a525250c0602a80cf08a22ad406d830109025444450430180aa2ad406d82b3008e033c0f8952f04ce0c0441545838a66033c1079093008e030c84996471dfd156602393728a6714cc2aac1270a9f02f47d84533818614ca171c2e32ba914ce093853320264eec770453380ce4fc409384512026400c770902f206200f411c95b5232e17d46b1866d0fde06cc97784732059083e10784512cfe083c22896a9024e14ae0618ee089f7180423d891b1f61123e093902a841f123c10784f9817a3f6227bc16b019e07c419087d9104e3a82107c20f2131123e24784f7007e114427c92b7094e21f4443943711121fdc94644f9824e400a27bc45107c213dc95b84a7019e499c43e929b22de576227bc12703fb07f480942f780ce0bda247c0c3091d0b46168802a891f049c2288eed1e123bcc7828ee10096123cb6d92b7094e02f42bd887d286e3b5c015893b2fae3c2a26bd4612ba9049e0938af109ad13d62f6939e89af049c05e93d71d7e59c41c284a88957111484e42e9adb2466478592af05d23c1a254c1b1092b584c4d696b8891f3b8406d88171dd9122e0c292b4889b21f495b444580c2465c3f8883f1d31068e7e38ed727763f72093c1a3024e10a493f805308a2065c05e80a504ca3f1c76b8061007a465c11c81f1278510a605e8fd287b7164c8c041a387b649fc0cb83db253e164c0d190332bea099484c8f0503e2460a1edc1a3024e43820d1c0c30345097e1ed9072834f07c401e919704724f1cada41a38852049c228825f213a424c33e95a5253e22842c9891f034e17b406d8615034609946f1425f832e019c9f88429024e1144222929f2bea164c132844d2b4a1204aea8e291e1219b4884802b232e1fbc12f910e889b2284451891f0fe64c6c5648f08888b3bfc9dd90e48853049c061806727e218046a78e95011e10a48498e4f213e4a7c096909b2baa227c261917124a64b0482c44299d2a036c03393f10c02))) (q (ReplayFast.packedGroup 6 0x7fc0a4845126361fbc444943909a21fcc45180a901c638a4aea802b1ef63cac0e790a4843f4ee40a441ff81520524bd583dc829302a40718ec703fe087c20383ab04ae094405480e30d020522128c21f0c02353c05480e304a223fc45387e116fe164c215813b0926179c11780e91c4e3dec010812c89271344379850283ff095c1d581ff2baa227c8b89387035a019c9608051043e18046a780a901c610ac93f8b7f234e168c250925702ce389c7a68f3b252a147c0bc81610656036a203c25700ce4fc405483dd81c63dfa1d5c25707ba0eac10f80a901c6101c34089211ee5101e05480e302910eae0ff8575075602a40718f7287bb019c9f880a901c63e4405480e32f2a3dfa1d9d36907f50eae40894c485570ddc0ef934483ff038c0ff80a91d8d07fe155868104ae02a407181ff00ce11441f0804b298a21f444092af22e222244519387298611fc086857f119622cc269849330750aae07180a9124207fa12bc0a901c602fc795422d8cee3dfa10fc5890152038c7be41ff9ef20ff47b940a9845a02a448081ff043e095c127c171046b404cc289058843f07fc054822d049e087c1558901018a059c980826500fa09047279099097656b411a802b202608cc53d915f24264b42155c901018a059c72f90c5097608d480f915f0b4a168c8d48540846b2404add8168843f02a427d930083ff08b405481ff04ae24040b884512126404c82c964925fa575484d41ff875602a4116824f2126427c84c821f046902a60ff822d080e0aac0548ef304ca08b42158051076619b433e86811a9e4274727802b0bea469c318920d250612cc39c9280876710ac11688ff11421feca1d9337202502a6155840703fe08b4779822d08a210142158051015218042fa91a7266e353c90684a10966404c7279369008257949d6909b0cda0eca054c22d08a2427433e93ad015201040bd81712026036c1ee9058880f08b40ff8ef3045a0ff484c433d8b2610e20ffc33d045a07fc340854e83ff0aac1d585f5067a08b42d78265080e24c40ff866d1de600ac3a685cf1c92164c21c887d017e4bbc7e341ff808a11440ff9623286e164c25085cf218e4b140b8902120ca57fc77d45cf8d0653ea2d7c22d080e0114c1e94b71de660fc05f8fc6880f08b484943ab845a114484996e721390cf6155822d075608d42039093067a24c2203c68111fe227c4448789045a11449d680a9307a0004b7a8167080e3bd211ac22d046a085c2d742358cda08d484945af845a11449d680a9307a5bd40b390b30a8b12fc87443ab845a0eac84e868111fe227c4448789045a1144b73980f1dea4eb405480012dea059c203c407027212fc74184d127050eae116909d045a1144b73867d2b4a603c77a90b3113e4eb4054888900025bd40b38407027212fc74184d109fe52c4a7842ab845a093c84f422d855608b212cc269109908b61d585cf045a49e46a7824f01c610142d795390ff6228447f866d0d0200ac12c8f051c3a3c2c76b95d50bea0dfc783938b2fb64e3212cc0bf08563f647ef920d2baa17d412c8fda845b49e46a7804308a2173c1fe84bb045a23fc9d688a104ca09cc3fd8e1d1e12036c04c875702ce418c2a2422d87fa353c33686811c3a08b478445cf875609a4021809b0ffa2204a6289811dfd171683490251dfe4cac870424f849e4fccb0485c48a9f424c2a790988b8b3f1c2dfc0bf1de516beb6a8fdc8b4f4da494f415182a24e1a2cbc22f04650a7e8b88889053e4e1a070d5d50a1203822c5c0cd2349160e2bd867f268d153e9629013008a11440ff9689286e05c477984a10a6757fc82c452b9fb60ddc7ef42f7819e0bda27dc0e323a10c662fa831889f356a41a94445ac7a036a214c96101610e869959789017e12a2182c72b2fa22a82174d27b2c990b46baf80da84eb1fe4a1d420b8bea2d6a102d25d1c2d07f634187390ee21f3ca01815f87ae09f20a6c06722e2222405883a1270d05261688f7a81c702f410580e3029a12ac7e94127af56404a071c14d01c605240c98515024e1144105815f06f60dfc7ed8fb11fa6600c015857908fe150445084a12fa5057e105847b029a07f42e0414d8186038c0a4814d02be08140c980670a2a049cc01802b04ea0c14885867905d10c160c985153006023c61f984d2c4e071c39f81610176292c2b784eb03dd0ba61f0909b205a3c1c87182a711fd09d60af80a701c6052428a808f08f610142a4857908f20d5c2f4942300ce11441f088a1113e45c444480af2d16530a0afc14d0292038c1bd819300ce1454228980300561a0447f889f22e2222405780b128aa06b414485b302be058453f89eb0cc618a42a1420d8af2438a102c14d0292038c0c9851509765ffa0a6c0c3029a082c84e90e505163c220a6c0e3029205341028ef305d23bfa105c0e3029208160c9921c834f14242ba88d92a4d068e421820481c7068c07184f88347068c07180c3017a07f40d381491fa63f7476b84ab06f608320fec12708a210a4b3f84fa8347030c10581a300aa038c0a480bd1fba3b5c9f9820d06f607f2106d31b0fe6228caea8fda8417038c0d3c0bd1f8d068e07186010345038e07195a51142247c0a680c306090536ad28149030a049c22893bb2c92404c849803b0a65038e071814d27e6443c0d3805503fb049c8188583213d) (q (ReplayFast.packedGroup 6 0x585c2cf90128c8b11f418586011a9e0c4403780e926fa10941d8913f06f2138426d81b90c8a1946afe819923b608fc1ea89ad1455191687086c108ae16348579227202d1636a9c87fb2c62438a185c47d062203a4328830b0d863f6436a86011a9e01bc3228425076244fc27084db0372011404f87fb114216347148fce8d8703a4188847d0ca23f4c185c6011a9e01bc361813b084a0ec489f837909c2136c0dc86cd0d9657f411f830b008a115c360802b286e15ec250969f2c5d1b0e3008d4f00de2aa49be8425076244fc27084db0372438436086c30086428c82e90af216605ec199465188fa0c4436286d323b63f6432886d584d23f1a328d5e11f5e19447d946d38c02353c03784250762476c89f84e109b606e436586cd9f021b22365c457008a1b0436492c504d200ac54c901502f658ba364c0450d825c7a363c457008a167c139977f2c2d1b1623e86011a9e0c4403780e926fa10941d891db227e138426d81b90d8a3f9c7e48fe31fd23ed47f582730aea1424393919e8d8b5bd455490e10d821b0e04d87fb11424d1ca93857b226111f63008d4f062201bc0748425076244fc27084db03723dcc7af847d1e5506e6237908d06f21a0c1e981b906bd11f622b94c511023de401588a308f917962d985e48cd709a484a433388ae15e400494ac862300540748f7521ba0ccc84a41d984fa18d2092c0450b3e4a2c98a888121da05dc0b888a3204e41acaea92fd21dd03a61fe80e9083e01bca7e80e92b6e107c037913f2be6168c2d2846f211a0de455c80510bea13acbc092bd047e0b6c16a82d70622175c09281d9284207bc0d58741005a19ac04b802a8cd711bc2fa80dd243505062ba8509200a549a074c01521d6005487686011a9e01442fa86c308e604ec2158b7f234e168c0a093b7252a0dd43bd80210cd6283c07446c3802a014435d842b24fe469c25086bda1de579481346bb802a3dd235cc17105c51a7e22984571fdd1a76028842b08751a6e45088bb043d1a6628481791cf9198e28694a48477167c11d919105663b820aad0df1eee055483646598eae2c3a1bec18306fa153a32bd0d11eee40a413482b303e22d5491d465182f616320aac04502a919160bd81711f7d1906b16831b0f061a3a31fc04702ee03c231ec2c90dc2169450940f1856620cc16f80f10ff9183e0b48c331f6516362cf88548b131a0c3a6937688fb15ec340847c80c705cc03143518086010480c434584e62412154c50d0b1107f60b98f54802b07f400a858d01523ddc05e8fd6802b163405484051eee0aa40618014855302a42fa858d1eee023c1b390f9212e019c83692c110121fcc061860e802b064c2d782410a2a024c2fa82a9283a56ecb1e8543097a005486882c91a16307c1a883451a465bcc68b462984f655d2311c16902de4022310c0412e49185e2c982248c1b09f4ad6458d8b1a07f4054860d07fa437a2c6c0a91e0601842c690df25ae425a2c6c1fd0152101484b860f0fe21fec84b8f03055212ecadd90291c4605a486882730b19176eb388ebf026e12fc3a586208b130c846ad42a9897e59c475f8137140e21cc39f874b0552144426a85050b4e10ba2a7c1c302f913de97e906c83fb02a40fe90f687cf039ca8941fd8152153c2c481fd09ee0f9c2ed8f030b5e5c14836460f81524c6c78145dba53e031422e80a91cf23c0c2d7936b00724d0c9ac8d6289ef07f42c483e7253e03142a7845d015239e42ed8f030b5e425c047803d1ac604b40d690f9036641b49b5924487cf07f493f858883fb0f9c2a78589012a117405380a907c240a4a1d87f922e245d427b906d03fa032a27bd16f0a1655e491641fd80a239e404a80c506f643e4284860f0aee10ac5bf802b234e168c0fe929487cf16242a7806701520f8481485db00aa2ad486880c31e0600ec1f3818520da142c27b909687cf02a4781803b2bea425c2d7826507ce4c6a2c4c54f0152437c2c48f030c2300fc42b90968b1302a486f80c30b1218360548333212d17562fa92830c5e18cc34185d48a9f18342a780a90c2240a484b82691c9649fc78146118152153ca1d87fd0fe61844781931b212d184605480bf1fad183e028946509424982306c0a921be3f5c84b94c5110e1fdc98d80bf1e05182e02a8ab48bcf03ac5e145dd987207ac6b4449dac5a17720fac52103ea127401a45db8bea153c2c484690d0a176c76392ef0fde4c6c7af45dd9d36148435285ac81af035c06a85208bb703242c4444da5de11322ecd82f0cc907561b681d50eb9175e049936b06ad16be2d78f028bab0db43ae40dd83ea00d424e80dc8ba7129ca2392b68ba3167c2bf45af8472425a2c4c0a91eed15fe01f938f07e9153e054854f1fae031c795454f8182153a18dc2e50636279a2a7c0a909f702f47bb44d38bea56b423b982d06fd089e113870689270994ae9444590da563221dc4b3234d101e0bd80da87bb05d422281688273130c09c80fe875705a492f432ba58a3ec212bc73b0a7d094694a877b1aa508ae9608f4c844b1a0c21d421f8aea5ca20a0c141045603a20ffc50b2d9d05260c3832b02c1038ea2f888a8153052405480e31ebd05260a4807d08f6038c9538149277602a40718f7d02924c6c3f8887f298a02a40718f7304a207fc0a493bb1a9e02a4071821f0d023de4713822484a3) (ReplayFast.packedGroup 6 0x174026810f042e032a112d059297a3f1a10bd65b06fe144c28886011a9e07dc849410f809a017407480cb0c02353c04880752cb60dfc28882170cda1a0c1bb8039105e11bc3008d4f0bea0894132802b2136114c39885792c2e50dc450962f0b261284b2b816702d2446480985bb0b22527c087975a844b00e49d684532135085e04883772cb611bc2fa864f0632164c21c8887100652dc132863109a616ec88c40e9809a00540748f01009a085c0748ec6842f0134065805d105e03a402680912cb60dfc1bb85130a223c1c10b84530c02353c77f9369044a457c0158ee10af20eaa10bc05d009a03a4417809106ee3c1c2298eed008617d42cf93152c2e05bc336864f01b503a610b801501d23dd210bc04d042e032a00ec01d0b21085e02e965b0c02353c1bf85130a2207dc0748f73046a03a402e804d1e92531444088a30e62167c10b92f0846b0e84074805d01220ddc7bd40e9846a017400a826f08a603a2139c6c12b6903a633580e884df08d402e804d01960054048837721dd08d602680cb00ba08d4229826901d308e401e93ad01d2185c360423584d201740488377003e124407485931062438a0fbd369106103a696c92da80bf016c05781ad242d0176026805d1de6017484c805d1ebe017400a805f2129039637e8fac80bf0134065805f00ba039422995d504de22843fd8fad046a424a072d09b2cb618046a782592125017e01c805d12da4b1402f84530aea575442688a104ca1fec43f91eb07ea05ec2c980e901b6173c36080e51f8d03a601c805f2baa228443f83f50b26545425087fb23d605ec0b38fad08a615d442692c504ca404c82c80db026e070c0be92cd06de03fa02fc04d00be032a072c03908ae016c69f953d2bae3934908405fad9a426a02ec04d03ee3c1416a823906ba18dc00a82d508fa017411c81f701d201347ec824121c218046a7841d2a42533c27084db037216d42c4405d8472114c02194c50b3e4b5c442888725e24c54b0b800b00ba017c42187e10fee09cc3408209267e0be407282dd0246178c40c881b11a627bc2dc8697057111f60fb804d2202032c11c82d503ee03a43008d4f2cb61ad412c90e083ef0134065847d0aea114c0fb82d486df0dbcb19447d81d2013423e96cd1e0d11f607482d5009a17d411c847d0af6090401586832d9a159c0f88269083a459c67685932fb511f616a80e9009a090423e44af808612ba23ec04308fa0a24257c1f104d22bec42684af1001159e35a90e288fb08e45af979903ba070c612817120e10b567bc847d01d2013411c82410ace15d42c482d48c1f13442ad4589883a34ba16ac47d0ace00f416a8f728acf0e8407496cd1ef512be219927688fb013476343a1809a032a1bac1792ed1096646a841d002e00841ba42378e4e069a096c173001103a6074801521d903a635d8015024a08dc35d804d01d2096423b80910c02353c00a812d0af611dc04885f51ce24374877802b25c6162413e938c825b010c3008d4f002a17d473890dd21de4b8c096837b0a0e4a7c83586a91f5a23043fd871d1142389431642378d7615d422981f681d30054876804d002a03a411b801504b208e47ea970520d50d7602d955484b300547804237802a17d411b835d21dd08de00a8f011faa43b4118c05b03f507de021825881d33cbc7ca80e91d9906d60d98575279903461ef803d00b615d4aea93cd1142228c15381b5036e21fc3f9951507ea51ec2518237046207dc06840e980b6115c8cb95b503f61fbc0748f9722e2499410541fb83f6465a026c0bf00990d162299616862344fc1bc84e101b90c2e0b794ed28650b9e02582d5ab424a2a0fac2691ee903a63408f98809b030c026406583ea148424c8da8809b17d4074831106164df41d8804d105e0e84032875708fa1a9c03485ad0c59019686890971fae3ddc87c9029068a41b2026c31100de109489f84db09c20de41d8937d0616005403282d5009a06e43288f7705ce42e486090bb203214242bb916c85cf00ac87b90f9205215dc2cf850902ee48cc45e82e685ab0c2c07490de80cb0c440378425227e136c270837907620c2c074801521a2437c02681b91eee425c9be8273005643dcbb590f8809b180416a8eb7009a12bcbec823f0b3e57f4032432b894e159a185c3110c02353c185847d06560c44185882f0c02353c03780e926fa10941d884a9227e138426d81b90c8a183cb7a86d5013e1ff444086d50d823f4c94594bb275919167948f2d1e663cd4306c04b0b3e5844398432b86220c2c3008d4f065611f60d0846f084a0ec4846875486570c44185882f00de03a4306937d084a12a489f84d108fa5bd432286c10656404ca47816923bd1916b7a8aa90d62026c3fc86c1268e438c004907e88fb3dcc22b86c10902228444f887f112a53147a58f6f0d963da2195c6c726e90c2e18880e908fa0c2c322842506f23f4c328832b1fb119469be86508c8b0c2c23e86011a9e0c44037864526fa04ec21283b1227e0de426884e109b606e436186c5008a115c3609617291e167c44f90612186431c44a86cb83665582364c17129da50d2362c04508ae1b0496294372c2e523c250859f11421feca1a94332002059cafe80ff057a08fa361c6011a9e10941d8806f227e138426d81b923b61b0c7c686c88d87011422b86c1258a)))) (q (q (ReplayFast.packedGroup 6 0x3f4a042c03d005615ec340983880b301640428015009a3c02042c05d01a217d4047847306ae145c221837b016e0164026801501b606e402a86011a9e023c7389369010a17520dccfd5007a215c86e408584ca0cd404240d1816e016400a80d081db1a6caea40d1a1da43bc1188fd4814706d40684085a1da41ac0b98321048208e460d80a319d501de34181d480b301dc26e8da9009a016405b805d06f6036c047930d0a0e3c140428eed1dae0296015817305c101de05b805900ba013407680a5011e4c343008d4f1d361074b0e849726be015415c807703723c1406d8ee11dda00ac76b8f070d8205e419940ed8c02353c02e80a503e6085a052c04d00b201960328f048143012cc1c408988de51fc0c2805301aa04dc98492fb259e0b642dd85d880cb3bfc1738f0680b302dc032846f0c02353c2fa88ad04b2017404780b701121a0c2fa846f115a019422186011a9e13746d48059046a1d7202cc05d016e019405280890cda023c986823901da13746d485f508de22b428b803d0c02353c319859324d603a409884ff0de61b442d6949f00b2020c97487f4811317d402e808f261a02dc03284430c02353c0ea808908de22b428b84dd047236a405085d90b2616ec31686b7046b49f436784ff026203a60e8877d0add029605b806508de18046a785f5115a096405b805d01d219b4029819701da0292105c7a70682436a0eac46f0bea51fc047930d0a2e110c10587750cc24f942dd82930d6e0ebc3a2899d0f9503a602e808f261a11bc2fa947f016e019428b84430c02353c26e8da90bb216ec35b84c5010a022411c80a10b2618b4367813709fd028613292f10d8203a2042c20b13fe4292032c04d00ba02840328683010a02dc047846f261a075474d85f5115a19b412086011a9e1074b0e91ab252a189c38995f502ce07ac11a802b04de0b3e2bc857b220109be1378d24857311bc18840dd81b60acc7d84065809a017404280b7014201549af85f50c02353c047930d1d3611bc120806500ee01e42ec840f2c3a125c0dc82390d8234d2032c46f00ca1c4c20e866127ca44fc9ae811501b9028605b808500ba023c986846f014219b434181d5093a58cc076c26530ce03a2050c2b908de17d4a3f80b7010a0174047930d0c02353c0268241093a18b49ee836d238a075429087890e8a126424b82c91b5217640508065014601dc20783d30472307c6988d231a1634b468b859d01da0f1a15cc08500ba023c986846f0bea014c0cb80d7093a18b206bc36d03aa148406b8745092e494211bc41d299d01962378064846b40cc00f80db046e00aa044c62f13f65972042c08500ba02240f9c1f304430614afa41f38c4e49d2044c0850d0619b402e808f261a146c02680b701d200f40448fe102b754f47ec40e9ab6a3f4a044c03d0b3e58d4b0b85750af6115c7fe40858c02353c10b85f5009a021407485930482022436b86dd0c620994110823921c2059c6104089816e0174047930d08de17d4a3f86011a9e03a42c98217010a059c28d804d259e161c4f38661011207cc31587b9014a005c029949f082a0b2427781ef02b60d2406d41f388de17d4120863104ca08842ec82391b520de42738c2121c103a602e86011a9e085c042846f0bea51fc047930d009a18b49ee8265016e07cc96787450db21b6c186824130ce08e43608d3d1a2603b481240b7817a0172042c46f0bea51fc02e808f261a147c28d85070c02353c02680b70c5e59742c986d70e3a27ec12092cf0b0e279c3328661051217343dc823501d202141108e891fb108d603a9521051e527c27384ef09c20c3417882c9063902de23785f528fe0174047930d0c02353c0268265016e08d42c98241057216ec96786df0dba406c11080a30472306406d82b320490ae623785d91b520de4276818518ed08d605b805d08de17d4a3f808f261a18046a7804d0c5a07cc96787450db609040c282b883e711bc2dd859103e6176205bc05d011e4c343008d4f009a17d405182350c5602dc3a286db04820ae63608c5c816f11bca3f851f0eba4b3c47885bb0b22230c332802f016e057211ac05d011e4c3413285f50c5a164c11090e10a36164c110803d21c65754450883f0472570c0fd41f7883a5872074c5f528fe18046a785d7259e161c332828901d2115cbf240e99fce3fa486782ce810b00f41fa888323361c7417e82cf0942129c18688571f71017602e909700ba0054875804d01960214074837f0a22144cb2d80c503ed0216042823484df35143c78d46846b01747bb4085809a0214065412b833204aa042c04d00ba09a4781805d21ee08d4074804d048201742d7826f0086026c3fe87f31002210c1bf850720da05c416a868300560ae487c857728c612840f8939b0406164c91c808520510b560b8804301361ffc8cd8801108617d415c90f905aa00ac59d871d0c5a164c74c42d58bea1d34bd1862c85730314b2d825884df0174868817b04fa305c9af81aa846b0134074805d0b5e08d4bef826f042d0a4603a92d284df01d423792d30caa2a5a11ac04300ea11bc02e92d305220df432b40e980ba03a486f4217883a11bc2fa947f0126175c971862d07fe0fec00b86d9082a16ec96740e980ba3ddc02e804d09223c0a02ec01501d24254074805d1ebd043e01f95d680bb03a40268ef301d2) (q (ReplayFast.packedGroup 6 0x2124b0d833b1f790d06186832d054e0ccc06d80c30cf2114c2bc8483113e45c41a0900d1de50cce0cf875704f65ff2196c2a706663f4c1968fd8868317cc14683eb06490cce18682a7068219e42298579090622844248333064a036a199c7670cf215e43c4801504f60cca1a5c05b08510d0684c9093065b0f7c33c834a854f0c3400a832d018615e48738fdf213e3c2c9e681ad03660a9ca5f9074865b0c3400a8e8f21ce3f7c84f80c306810c3600a830d2216438c84d8fdb107a3dea186c015061a0d3c1968f2b0ece19e422985790f12120c44f889528a63d3419dce0512e6583a196c35d002a0d3c3b3867908a615e419d8fd3090622843fd832c8677010c33c878906750d7600a834f0ece19e42bc878921263d7c7e3804506770cec9a3434fa13e0d1630690e6861b005418683452216426c7ed804b0cf2035c9c88f7a868b0d14306830c869717cc27c4345861a0d1433c85790196114c84c8f5f0a120114b17916d015205c4809909523b641621a2c0150c1a427a1a1c0a9220a43cc8ed86c920e90d06749910501463c2a153c4530af20f7c02d847f054e40c2186d0e3061a00548738679225e120c45388e7002a2584a264315819e0c52151c05b05450cee132833399ee381212ac72704a90c8623191712c165cda18fc46303e217cc1468267249501666ef8059063e1eb43cd8e12863f01646ef8ddd0f26376a184c6c106110c666f38dd10f3237aa188d05102e2403a186c57b0af244aa184c67521f90bf603b91bf01260d5a16bc7850efe0b5c35089e085c3136417042f9887a60b2173c45b0c8d0b8623a8a82822b006c08a42578a26095a05dc85901750646049819085bb024c48542d588c220ea12cc25923710afe03482be859f18048e842b987be499a149c17b163509be0f381ae84ab05ec460423ba1d615e487742359eea101c8764231a1d63dd435e90ec844b09b47ba42178dda1c4c35b8499092e140208ac49b022a1392109c1eb0a8508364e680b6841301bc21291fc83fb01bc069842503e507de2378379211a07ce996938505e10756229805b021e52f20dccd691abe0cec6b24193a1c205ec7b9415b9ee2056c70387ab1bad056e3d287a30f3a375206bc2cf21ee15dc87c40d38de25942068c20d0055021603a8085239902de9f282930ccd019603290d080f70efc1dd866680cb5d1c0fe8f9a80b3377c8db8e010f2a374a026c04d1ac20d2c6d383431b7101361e198111ac1005602c8015009a43aa02ec05d066e017416b83ad1dba0e5202ec39307220c2476e404d80b201347818059212e017403d8059016e2ad402a806480f7016484b805d009a01ec05b80d100b216bc93a8593007a43447eb947b0fe220fc0f88209056640a2068d35f00f502966768d23069e342a03dc059016e019686f828b1fad01660328015212a019402680151e02005402e805900ca023c1bb803d016e01ec11c869f21de41ac0698fd480f70054032805d011e01641bb80b7007a14540c9823921de3f54a3d87f33006228c398802a80cb017402c85f5011e0ddc032807b04f65f5c61a975f0d8200dc02a859321360d14849407b809a0194779805d011e17d402c92e1016e11bc456806506ee18046a780db21363f1c82c8453044a016c190810f22d6424c067821320250196026805d00b2023c2fa837700ca01ec13d97d7186a18a4baf803700aa19b42c98f0700563bfc044c5792c6901ee02e85f500b24b840268065017a036c0f8826700f6036c254823a80f75f1477f406580ba016404785f525c20ddc31b806504f630d4314975f00aa19b42c980bd00f50216273841880f708e401e807b10ae585c229852a80cb02dc02e808f0bea01649708377010a08e401e80db00ca01ea042c05d2f8a016203dcfd33032115c6b140658472167c13392f080b302dc02c805d00ca5f5c74a8ab500aa4264360807b1102228c714848108ae3f3a03dd093256e404a032c01500b2019484a40778e320cc2032c0592132016405b805d00ca023c986837b0a0e18046a7807701b63f1c052905880cb013403280591de5019602c909900ba019402c935f01b6426c809817924ae12840fb406580b2426402e8059011e4c34283807b2126426c2ba80db00ca404a03dc0b700ba0164047930d08de014c0cb8085093a035ca43807b0aea15ec865407b8d82141c242807b019a3f1c8498485113e45c402d94b508ae22a41ef803f279609543f14085832e014c047930d0c02353c2fa80d5011219b4341807b2a4e38a4865407b9142228c43f87f31f8e016c5b1909280cb05e418f4059809a005403d8f0100f6017402c806506f65f5c02680150482182c217803d010a447442b80d0810b3a5405e819d04721b04ada8c1f1f6e05b47e0407b80f60134782804d00ba0164042807b2fae02dc55a80370d823bfc2cf96172c6a115c2bd8eda80f7016403d80858c16017203dc03d00ba019423980592fae01ec55a801704721b04a9e8fd32d26178203dc04d00ba016403282410bea023c23983570a2e110cbeb827b1d2a18046a7965b2d2a16ec35b87530c6258cc32a865324d61b445af8565047213fc0f6807b00550196026805d00b20214305806481a302f47f6408580ba0164305805d00b25f5c02680850d823f8405e803d02b5021602e80592fae02f404290e30462) (ReplayFast.packedGroup 6 0xf5c22984252e420ed433e96e721ce43842848575092d121605484532dce43721bfc3ad005603d424284a909a60dfc87b44d38a12032c1eb8f77018a13e4875841d075e134a27ccf0300720f8422c892289535fc486f4485875a00ac07a8f77090a43fc7bb84850952107c1eb8e79018a0ed4269d0fd101a425a254cf7721d6124609d80bf1fae425c03393fb00861fe4094917120da4e1c0d696f6890b437c48d8fd7090a52cc0a2849100de1276a2c8499887a5612248d0eb03420f5c51581ad274652a2242d0df12363f5c87b848521d6437c48d8fd707ae39e40628425076a1272242c04500ce04a4836813b2dee06b49c388070ff64fec84b43ad805603d42428491075a126425484d301523dd4062826e89a70314265826f89761074418810704ae032c8e68587246209bc17544cb84e202a422997cb1e0112a62298f732f9a3bfa248c3ad07fa02fc7b98499075a036c7e9849120d206247b9827100fa148c06d85c502ea19f45a54499875a437c7bb83fd1e0609c406d8afb1002210c24c90eb243220c48148593212e16bc88644999eee036c1f084592b76545c83643ad8932114c06d83ad1ef23dcc284872b0aea19f424181a71142228c6f6817911761fcc79d853500ae1284aff92371d8e046499f8f5e875b114c06d8271075a19f48508f05017e3f6406d83ad092241bc13880a921da19f422991db205601049d64499a1be3ddc13880db21ee05ec04e87f922de14243958e79018a126405f8f03007212a4875841d08e201d48e694cf09c212e487e935f06f240a41e9817f25a62d7c964906c82ff4d3c37d817e897319bca9144a980721ff43f987f91112200446f845900c257348c3936d0c3512667bb80db21ee05ec3958271013a1ffc8cd95b90942200446f80cb1426164c9ab448581ea12a424c80db28f20fbc33e8599090912a69018f76893b5b8487e449ba12252da1d6c2710a1215d41d6449988a65b9a24bcb4d1add1246a7187f916650ee601f953c86bf05143a79715097e0d7c3e78d0f07710e4614091d7072103c625080f0890b16ac1438d76867f0cfca62447daa4e228422985092d85116ec0088bd256d10a63fc87ff2e6e466c30495b8876b01bc89f83b109b60ed2203c19f2bea09941fc84811026101a207c0072f75101ea7091f90a8d0fae0039254878f130cadb43bfa99e5b745af43afae420eba1ddc17902810ab63958179034d05fe3e9817f0fa106beb2d82ad035d0ee6955838e876b1cf41af43af86be533ca9084db0e790eb60bd952b03f105163a78144842f1a94c1841af88e201d4a6791cd28b213ac2c38217035d054e86880f182ea03c208ad49b02a60232017c02f022903d687c83ad221203d478343ada212030c7bd927921350eae418915923990e7e26584b9073d085e1b687c90e22085c1ab43a189c20f4a1bfc74f161d0d8620f835e82b70dbc0448789002a0c241d0837f0ece056c4b983fd048216bc6a8415b802a1e24184815b01120d843bf87131da90e8600a878906120dfc3b380d702b50dfe00a836f21f90d863c48e150f4e1e7c6ee83611c250dbe00a80890af20dbc054815b0ece0dfa1c9c69d26d22dfa1bfd0f306fb10746f3436f8f12005418443618b9235b42d2964e82b71e240ad431186c20c447a3436182d23e940b68f5a86bb00fcb0b4355a8660a9e3fd88a127ed073623880750ece114c2bc889f039a157c44a82890b662d7c2b0841885471feca19415b9c0a5a844b982d702b5022604490f901120a8c15380bd1ef50cee21888c0854f0a9c22a80890d02438c84d82692ca90a9e04480152215022604482a309f6022400a878905460a9c3b3836f0676437c1aa804507be0d741b090d086bb1d5c0d0835d0a0e150a1aed0eb002a3d3c47189191ab90d561ae875703420d54b1c906c86ab117c2868355212d0cee04482a309f6022487b82a721be464c3fc833a86df19d41534361a1d6117c04885f304da0b140c496bf0386231cb2c802f022a40a41dc8175013e31f460a8b6f0ff10b1613685f320da2764286816f05890d7623890d107be117c04885f304da52dc3fc885d2c8a141c83683572cb217e419883b505210d5613485f307be5c4c44e433b808a026c1349096839b11c403a86790af2117c3b388a7113e157c47388950b66481c20c84370c1d022615386790f12005419d81cd00965e3490589730c5a164c044434f81523c020e6c78905460a9c3b385790cf2005470287852b1607345af83458152437219dc33b054602f47af433b85460a9c3b3845f0af219e419d85bf0072120cb1788a1114e1fec44b809b01b60d061b083550f650cee84982a70cf215e422f87670f12011400a885b04ca58bc0b394e91c090c363269024854f005487e8015068a005484f42a3854643e4153830d0546437c7eb83df212e012c19d80c306663c0c06d805b1fae117c3bb826703e217cc192926d109606b40d987d90b1641b219dc3df21ee14247eb845f01863c0c02d8777262602c2186c2a3212e3ddc7eb830d054d0cb63bb9546861b20f486f42a78546005487e42a3802a0c34153832d01860ccc86a910b21363f6c1518f06865b005418682a7221619e406b90e321363f6c22a84831146030c783805b250e050a153c789061a0cb419982a70ece19e42bc801501b60d047e387611142))) (q (ReplayFast.packedGroup 6 0x1bdcaa1858706e1038600a90fd21be3ddc87c83df01c20f5c3a687d30f9e1bdc37d92ab011a01b481480bf030e17cc7eb8f5920d9038600a90fd21f2117c7bb83df084a4344070874b0bb6583c81486232cf241b2070d0d11eee01141ef90fd256643da046c3d7027657f40cc80bf23b608fc4d281ee806b00ac01a80f5002a04ec046812d024a437487190e701c24382092c0f5006a023400a813b025a02a47ba8121824a4252046c345011a00543008d4f086a164c3a5960f2ce20f7c5a3812101523e5c7a08f851ea6033c18041219e8e3e247d58f5b009214340b583f510fa45bc5c4408d890a036c00a887b011a02a4877902721da43cc33b8575094e1a62046c96d008a0f7c09d801500fa037c05490ef1cde43b487982350cee15d428497bb17f2511409085ef0be21294251889a806b03d4015813b002a00d4046812dab0a0f5c0d085132e0e5d9a046c03521a21d2cb07801521fa3ddc87c82c521d500d601a806521bd01b6163838e80cb3ddc87b92c5205100d601a90f8809f3f5c0d9906c806b00d400a80bf00ca06640274065806a04ec05f8015009e0f5c3a681ef0f9e4fb42fc962d0c59013e86f806521a2013c7988ff31f86003c7fc404f9eee50cc3fc800920d900d673c82af02765814aff80d5009e5d8c0498015025a07940e092b1061e13cc03682f1011a087401a412dac0a03540c1815d244a5bdc03b40f581ea00ac096814521f606bc0ea805501520b569b090f083ab06bc87d80c50b82439405490f101863c240cf8e8d05d60d7c06d81d5205e0b54152907285ab1a8c35980a921e200fc1ef805b011e114c746851529922e5c250910f2a2a50dc43e888122e20c8445180af0a9a11fa0eac0c31e12455c0ea9072835f43ec88180c31e1205fc05490f100aa023c20e91ab2c3a1b740d78fdd04df016c0fd909c82ff3c2487d8e871d16170487280a321390516096802b01ea051487d80c5015243c40bf83fd04dd05fe87d8f7d0b824394bf890e5015243c4037849d01b605fc185907282ff109409d91db031240bc06d8ba528ed05e687d80a921e1051607a802b025a051487d91030aea3df422980c5015243c420e81791e12032c03a847102fe4b4c1df90732fba23120bfc41d299e13848e68e8d04520f4c0bf858506f905e605490f100563a340bc83c7205d05e609d841d0aea1424229804102ee579432688c10942161438e84fd06f20e841b04145a1f6170487297f1220643947be85090aea45b481780a921e2476c35c9072825b051401580f5025a05e2076d5d51142247c45d85750a1214e40768167094257d4a70826523ed0a7e9de8fc6825b01540968453011e030c14f834f26c2107478291ab2c3a13040d78fd900b619f424c848115ee17b416a434f88a602a487684bb2b62538433e8406853f04b414f834e893319f41be43b59d362e5a14fc41d2c3a12842ba837d15d20a7a1a7c0bd025a030c1a780a91faa575444f9171297a41ac11095d5113e45c492481ad015252f48358575212a00f4a6f81192dee09fa14fd5d501da2284302945a82f30a7c07a802b028a04b40bc83b5017a3bfc22dcfd307d719f4ada9092876b12640968453018a0ed41af96a91e090d7e1eb819d06bd0ed606d84532d52163c779417981ea00ac0a2829f025a05e41da8eff0a12114caea88a1113e228c8b887f3017a3f4c92481ad30325bdc08c83eb26310ed609683df2d9105e606d83b50e5615d428495d501da228425088bb03fe14e4834816702f240940298b42876b036c22d872b0aea114caea80ed1142128445d81ff1c360ed224cc12d08a60d1405496a91e01125e0549094876b3b84c248eec853f030c0a2412d81860ed4781812d033a02f4afa90971fae09940f8890d21d610748d585930b5e460a0d1c59b0566068c415412d9e0602f47eb8461025a56ec83681b3212e16bc01e8d62825b02f47eb812d083a0a7c875440fa48e186214fc0db21ee1cac2308f03212e09042d7931b0b361fbc14f8d4523863502096c0db21ee1cac28480bd1fae46acb0e97cf0b26128481481790a7622fc45c88df025a41b4110826526ad0d7e1af94b2876b030c78190df123618447eb43afa2e222249c394c30aae45721d6d15d10f90e06339849686ff17b420791fe828b0ed41c080f506fe114c1d6802b028a12a47bc857509323dcc20e81451ef215d428483d7018a032c33e83af09f5126670d8ec6828b52cc0a2849928b201d406544a9876a0e0407a837f075a12a49af841d08a6132cbe68f04899700ac1eb80c501960ebc33e84f8895300ac1c083ad07ae03d41bf84a90196246c8708669204912a62298199026e07bcbf880cb03863bfc8709069007214242ba8fad02e216a4b1789970ff10ed61bf8485070203d4265837e870303d41bf83ad018a00ac1c084a909a60ff420f8f790a1215d433e8e2707ae0ed427dcb4d1ade3dfa269c381018a01bc71383d7084a0ed44348f7f0bd6134c24ed4b3093a0512269cf7307be5eec7bc44a981ea00ac1d6837f070212160548f7487030e041fe8499028a52cc242806f28b10e0625480c5017e0e04269841f07ae04ec9db83b50cfa13e47ec8a8b220913e622985090aea193424b903089a702a422990ed204e15d433e864c87030f1c0cc81330856130c5528381005e13f2254c0c5090a) (q (ReplayFast.packedGroup 6 0x441a06bc16f2df64902016c06908de1094aa186530caa00b2068c693002a1a42036c593252100b60378425227e1bc4270837907a6136c237841507621cf401686f70df61adc0fe823f065257f41e08d0f03ba0e3a007c17907fa05e406881252be6168c2d280bf0186003c0ad80150f120c249be942106de01b406b8f7b22021934816415b81a2003c0bc8125018a39e412c815a82f30494068800f26fa0222092c0bf018605e41fe812501a200540078789061207047ea90951eea43b4021857b03ea4d1a0e0c0a9024b425c05f8fd7018605e41fe8f770086034400a90fd001e43dc0ad81252a7e02620adc15b21f105e6068801502f202a486e81a7a1e65e5484a4179a1be030c7bb80d1212e02fc7eb8015027320f487e40d181a20ff409c80d102f2003c87d91030af61e2405f8fdd08ae030c7be83c70d8219348174179827205e20a6c7631c0504e606180d107fa03440e080bf001e053433f937d01ae069c7bc81391ef61c8c24188a11176087c25095b6834f19fc0ea90991f8e426c3918457034e193412741d584ee010c9fd93470ff63f64b188fda8383053424b814d090a02fc007814d04ee010c0548fd50b0643b20a6c0d107fa003c33d90971eee4fec40088df001e436487b413988ae114c79940fd885604ec02884c3033204e450980fd0562164c17983c881a3030c0a6800f01a202a4878878926fa109488485790d82379a0aac457015257ecb3f84811eea000479d889f26fa476c8b8822b1ef505462cc963481a305447b990930086603c0a6800f0cfe1e244c09347015203449be90dc82a305447af89250299054648d814d2e361f6c7e3414d818643ec007867b21f63ddc13890fb21be05540a8800f1eee40a40e090f7034205320e0c67b094e09c40d7c1770e4648ec15b87ff086e5cca0aac00f21be3ddc87d82710cf65ce487b967d2ce1054600790fb0cf6003c87d90d10e4a3ddc13893b321bd05362cc849a806b1424889400f818600ac007814d0c02353c01a815102a9057ea1d90e082ab003c054814d002a00d405f937d1faa3dd487990dd008a19dc9fb960d23aa5c7c450859304ca1fec31a94330e9a08d20a8c42b00a20ffc2d191a702764edc94a87730e721f243e784e903ca15ba0a6c00f006a05440a6800f006a02a40aa937d1ee90556054802b017e01f409d937d204e3f54020845702be0ff4876943b0ff245bc0d790f30ce6548c06d80b707ae055483541afa6fa0ff4876943b0ff245bc02080bf1faa48d48359271035a09c42f697350409057e05480bf26fa3f5422b90272cfe43720aad68524e225645718ace82a7128429691f71425053693f800f006a05340a8c0a926fa43c20a6c035001e02a405f937d1eea3f54b8d90dc82670f541e882f0801f030c007407b8b320caa007c035017e01ec015800f2c4e1d2cb0783fd21a2005487e80658eee0552007cf77001e014473c80c507262dfc215927f0ee61ce484b83510b26469c81487cf09420f5c0a9400fa1be3ddc87b8125002a43f405f8fd726fa43ac00783d7000640a4aab84a70c0d003e86f8f7721ee4344032801521fa4bf4007906c824b05dc0b884f7205102de0e3813b2ded000e05f8fd725fa41b4285845d00ce04cc0cc81ef035a0544001932480f700d49be807b016e43ec7bb90fd21ee43ac1fe90df04e2223a05bc07b006a04ec05f854900fa0a5c01590fb1eee43f43bb80b706720f5c3378124816f43440bd80b6824b36346c28bcf0b020bfc46894291646458a05bd0fd21f6434405b9029008212e205bc27126fa43ac1f080bf1fae4bf4836850b23da211a03dc035017e11cc1e5807b005603143ba90f711da092405b407b806a0f2c9be80bf024a00ac3ba807b07ae59ec37b80c502be06bca1d87f921d63f5c22e814c835f3cc40828f9282bf111c096d699172501ee01a802b246a049406f852303560a0c8688523006a01ec8a68fa10ec60a4a03dc0bf08e61dd403d844711de112c29181e5047901ee05b820d00f628aa092d029006a4bf493f90fb1eee41b486f8171262d00d60618034811b583c0b4406d88ae3fea01ac0f5006a00ac21580bf027600549db808d00a210ac8d384a124fe0ff403680e1815208c2046c42b02764edc02891a716fe16942d1869d2f0201bca2084172a8613a421f84412f421adc39c863102be1f4a036d27f07fa005423c80c521d643dc7eb902921f20a84c06906c806b00ac01a8425027603d400a860101c2353c0368f731ef608b46f385751ef21d2c09685db086a583c05f80db1e76164c0928f4d1e56012425081b3019e05ac33183f680db03d4300803501c2353c212813b276e01b43a585db086a583c05f8593024a128425884bd25fe18c41328a4321c640947e9890520d101b60708015035e0f5c3a687d30f9e1bdc37d92ab011a01b40b381c1225e438c87390e1204a19dc91341c186aa07020d7c0e1002a036c0d7912f0326438c87390e10cee15d4640830d017e476c0ee981919ad06be06d80e1002a06bc0e081d5220240b40bd84a7029d0756212867727ee379c45085750ff6560c81541c1a062442c1259104835f0114212813b2bfa02fc11781af08aa19dc9fb960d275a50dc453859304ca12843f092a10a0a550c37985e4835f3f7c1a1910a824b1d2c21293b70a7e141421e84490a22) (ReplayFast.packedGroup 6 0x31420e81152356587484686dd24c62e4c5cb82dd0b76141c26880ed1cc6426a076c4570aea549c0de889e81bb11ec336867f01e90146062826f013a4422008c121018a03b47ef8011013a3f6c7ef8fdd0ce617ac23d868d01ea1e2439187672f762e2c4b98b84802328cc06280511f7a06e402a8ab501b619dc008405180aa2ad411082651f8e07c401e823900a24fdc08c88a1107e080c158976301b903b6519817303aa031404e80ed08f61a3483880f52212442c285857b070107560b98a33018a088404e826508f61a34076847b2212442c1a680f481db11ec34685850a9203d4007910f0e4603b20b9ca3300aa031455a80db03ea07540b9809d03f105ce0b982e283eb28cc02a8ab5030a07d40fc846d0a361f7409d800f2ae209cc84f41f9801e442a0fad5d500b6227c8b881fb309e427a026c1710099075600790748383031404e41bda2e22254058855b05125a1a0dcc09d1fb5064e14d90128243115c09041798cee05e207ed52711421fec1bf409d813a03f20bcd527113e45c4146957326a5010e2ba864d2c5e010c76f4155a85a197474d92e282770cc438b82fc822f4a5424f8115883a10ea07ec41d11aa5fa492d40d7883a035a072c0e527ed03c622985750ab903868e194e081af11b48468258813b11cc04e841d2119030e2bd872306760ea205bc4532f99027620e837908de137492d80e90b7604c412895ae80df11bc047841d2356587484682170dba498c1da8065883a58748d5808f24b6110cbf94051a7ee228c3f9933e809f010ca9f9536809b19dcb17402d84d219dc850400fa5464e549fb4003809e000c032841f00de05e4026800f01a20f5c0288209005a00543a695b716fe04543139441016e0e32016c00f01a20134016868c809f4df4001c04f01861214001404f80ca0ff4007804f0d1a0344026806502f202740bc800f01a20134027868d0e9a01941eb805101c201bc20f95b72be6045431385a301ad03860bc800300ca030c028842b234e1284070409d8e9a0f5c0288069027610ac5bf93b70726469c31387730f9a13a4687856f03ba0e52027c0f100ca0134061800f01a20054027802d0cda03f487890ed212a027481340fd8152000a078c065009a003c0688015005a000c05490f1212a09dc9fd8801108603f2027c3d7009d000e0618f770006019402890eb2be6425c2c997c70411035e104838d15a602de9558b832e61013e0d0874f2c1e055406b400381863ddc05f83e1080a013400780d10cda013c05b8fd721f241b422e92c721ee142c00190fd12321ddc9174003809a4b1c87b83d7002a43ec22e83e1009a05c4285800320520104069d15d0ff247d205bc04f001e034402680b721f1013e84b80d301e243dc83681711fae019c0278459022d03c61fe806481af0e4414087cd1a1e0e52069c04d001e0344a4b845907c243dc84b850901a643ec00a832d21f9034e248804c813b166c4d4404d80ca0ff403280f1083e030c06d8051001e19b4068809d0d1a56dcaf984a10b26189c2d1862501ae4d7c31e820926fa08bc569973109d201341e180d31ef23cec1dd8f7a81a709b406985292131034e0bd85dc813b003c068806501e2005404e83c70186036c336937d01a63de47be8f3b055a3dea069c069083e0de4037846f01a644fc27083d300a2082409d8ab90ca6030c06d8287047e54b46fb86fb0a0a1f3426082bb0371027600a806501e2107c06180db00a2003c33690f721f63ddc395827102f6027481480410c422a4c40087ff086e237c8cd861b080214ea04ec0db00ca03c40618f7702f6005487d8271001e107c1bc806f0cda580404e906c81e301941fe80c301b6035c032817901b601442158b7f234e164c25080a921da3dd4813863f2129035e06b806500a210ac5bf927f234e425c1a8859301e240a204ec50b013905e693f806482ab1324b784153901e5d52026c7cd2556013204ec09d0ffe466c40088df060a054c0fc4065817e019209cc4512905019609c806501863dca09cc0c302aa04e4032801502b73dfcbca8f5e82ab04e400780650cda030c79581551ef904e603280d781863dda032c00f0cda019486f80d7027200548738fd32126056cb1e962730324bb20add0e1015243749be858c8273437c00780d10d1a02a401690dc81af019486f800f01a2036c09c801502b61d2c4b0960f04da035c834415b8152437404a866d21c2064c9be8fd308ae438c2ba952702821934a1f84a1204a57fcc0c4139801e439433693e0824b5c7c9d6812188aa3f7a032c00f01a219b40328121024a036ca5984a1008a0254a42943723a2115c00a84aa824b003c336826d008a5c7c47c84ab002a3f72090c00f0cda01940928045012a0484255971f291e115c7c688a1286e585c96287fb0942167c80994350a65049609c8015024904860328121001e00b4068413981b60114255971f291e3e04450817b054504860548120824b036c0228df72e3e17047e38e6d1fb1019600780d1212e167c134812500ca4ea4a594065801e0344092809501b604e400a874b21fa583c0324139801e03440928523212e07c42cf80db05be06f4134866d093643ea092c00f0cda3f5c84b826902b643ac092813882b7167c22e94c50d56221487e88df002a4ce487d4125a12e43dc092802d001d04962cf80db04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x28cc0e78475015211ec0aa8015030205740bc90ec8303073c23a80a908f600547ba817980ea1374bcc856f08321de4558415d81b628cc0e780a908f6055400a8011018a4b140bd814f262a12842c9817908aa5904879813709ba5e6490a8a590ade13fc28c8d9502b905e600880db02f650cc3fd88a1262a164c0a784a10ff2055451980a908f600541ef80c5090211fc336852510ba17a40ae93f721e505760e796d308ea01d426e97990ade10643bc82290c5a04c42e684fe82ab004423d97f082a33ec40169030825b4aa432e862c822b067c61f984d0db2143c047847306ce2b5c096838a821f27249a24101835a043c09a405f821e017a07ec7f300a6572a016c4570059019601f867d02a101362848a5e805b00fc339948c802300b477f804d00aa004478280a926c23c02026c02d1d8e11ec026801500a33c2433e85ed276a3bca026c02d01523c0477f80111e0a0314779804d00ca3c22026c02d1e162034763402d805a013423d8051002a116c87240f1811e0d9c2fd846f033e613461f93710716138c121405180a200b605e8011009a438423d83451ee600b400a90e501e23f4c048807514165f2c229865b21c503c623d801521ca3dcc22b867d14164282016c04d21ce11547b9802d212501460268050816f0a6c849404d809a02f402680b701e211ec00a80fd0152055207ec48501e311ec00a80f1213a09048e882810472107467640f181e211ec00a82cf15f6200446f95c101ba5f2c219845302021852078d3bd1ebd02de05b804d022a596c062883101fa10745af91cd03ba161c03293552cbd02de008847b1ef203c400a910302ba02dc880415d802202a487695c1009903c6008910508aa3de401c86771f024eb2026ca3300aa0574054817908f6013400a80a900aa0b5405497c501e101360548055009a05e69b08fd4809b02a4be2804c82bb004423d8fd902ba00548818e63213105ce0d08fa282bb00447ec800f2209011e0f8826b2486011c987414b84f21882059c5f32e75003614686730bd6115cadf94051142227c005884922e20034131814b016502c6b4080b0829b05a4904410788aa19e4b1740fd883a0eaa072c1c72cc9030e0d081070eaa484cbfc406589764d8420e8831093e010e2d185a50976041c9fe93688023004477f8043018602f40728e1d018a02a40328f0081cb3c1c2ba847b002a3c2406e8ed708ae02a42418f01114220940728eed036649c49af8ee081cb11ec00a8f0901ba3b5c22b8f070aea120c450891f044209940548f011e12037420e83db2355030e00880431dfe039476380c31dda05c423d80151dae05747848f0701ba00241a940e59d8e11ec00a8f0901523c0433e80fd0299030e23d80151d8e0394784852325fa48d48338ee10056010406140e59e123c1c06e80fc8087004477f8043017a03920aec0c50152027478040e581523c0478580e51dae11540bc404380223bfc51980a91e02010c0a6d5c11e0d010e0548f011e164d7c76384550a46419c33b804281cb07047834011802203940a680bd01523dd423d801502ab43c493c9094829b004407280bd022b02a48798f7508aa02a433b866b2141039600880e508f600540548fd521e203c6731909481cb00440548fd5009b003c879401181ca02f4008847b009a00548728f7324f2424a026c0e5017a0044873845501ca013487193f70cee229c473835a809b004407285751ee600e4873845501e2013483440f188e201d496982890aea3dcc257909281cb00440728fd308f600541f590e481cb0044028d0e71fa6078c8494011802201449af841d06f25484a6791cd2b82045405e847b018a596c53b81c3035a136c27084d1002a0504072813303ba03c407a857b0d023202078c0d10ca61becac340e581b6039445088c501e23dec88488930cfa00e4240872b15d90456028841d299e13841bc91cd2b8211ec00a965b018a2d7c32a865f01ea15ec340811502660c6208ac78901b61c9c08a41459efe07347bd41418a460b4caca40e59bda036c3fd88bb23d63dec7a68f7d0aea07fa052c2230529014605e805101ca570423d86010d1a19f429181450f1215ec391935f014a11c403a92ad19020b4c188902d039a4fda08ac5230299039602895c108e201d4969847b0c021a3433e8523028a1e242bd8723014b380c54b942d0d4629aa028c051014a3df488780e520e50296ae0847100ea596c0488523018a029420e935f239a533c26d80ed25c63a6c29085c30d421d0438c82d9285a0b1c9568201071d03b62fc92970765029623880910a46036c20e935f239a06ac13e815508e201d45af820103c20cbc1a48d3303020b22028c47b027e070c0288f7d0b0a1a3488793f711421fec8f5943b02ce05ec817825f01b62bfc0e6814480a35704238807525a6596c29180c5014a0144336841d239a533ca1691590452540427081d90d5a516493e83cf07a61f42052c47100ea4b4c0e18187152e4564114966d02ba006c20e83fe80a3070c238807525a6596c23d80c501b6014420e91cd299e50b48ac95010452138427484eb04821a8c2508def05921a441e981ef02ce050413e801f014901462a78191044659b2008c01108f60054028829f1fb90146519805108f6005429180c500dd014651980c5013a11ec00a805101ba016c2378055011e) (q (ReplayFast.packedGroup 6 0x234015847b0022007c48d803f0242019441b943709021284450984d0ff600b4a1981670a8e48544e4955a811b1e2423d8011003e003c1f78085011a03dc07a866d06ba167c2cc909c811b11ec48d803f018a613496384a1022a04842c29436810b11ec008801f2fe1019605490f12f7a43ca016cf7f2f7a3df200fc47b002200b40978065003e11ec00a802d025a003c008874b08f6005401f819f0a8e1284a1b8677062612aa032c0bd003f00b4007801100ca11ec00a83ef0216023423d8015025a1d2cb0780851ef63cec795801f1e990216042816701f9023623d801507de2fcc0854065805a02a4007801100ca3dd423d8015015243cc096803f0202409c046802b047619e4083943702ce48840b4410188f6005405490f3025a00fc0cd88c720d60214015823b0cf2041c080885a810b00fc3a58b470a8e19b4b85406588f60054016812d001e00441f780851efe0194818808d0217042c015408d8e96023407e4065805a11ec00a808522163dfc096800f002200fc1f780c50336231c0329075005602242bc866d10b658bc080d43706ba09940b784a10b26043a042c47b002a00b4096800f002200fc0428101005619e4bae943706ba073445081450942164c81687fb296e50ccac1826502ce043ebac80da820301d4238965b012211ec00a812d007e03143a581010942516425884bd286e599c1b8866d0d5a1e1a080c74b2c1e11ec00a812d07be52cc87480db02ce03f47bd8f4d062a3cea07ecb4729ce50ca042c47b002a00b4096800f002200fc1f780c50336231c032802b011219e4bae943706ba073445081450942164c83887fb286652dca85816f04ca0b42032c19b08e2596c048874b30065bc4223808509420e7ca1b85870cda4ae2016c00f0022019401640a3834a0fb49eb40658a1e11ec00a803f033e613405e9803094204840158309286d017e287955b242e5e2c25f810e805b003c287847b002a02a4008962701b600b402f8f7f206243cc8ea8175029e128429f873f2ab64f8c90b405f801e143c054801100ca017c7ba80a1a3aa5c0401588a12eb9017e22a962701b600fc050805b00bd028623d80151e564754136802b0cf20492032c455001e589c06d80a9002211ec59380651eea08948ea935b2ca9019623a80152f320ef414a82292d2900b6b1380db0a1e11ec00a976d03364bf425098032a2a00ac44088a32eba3dfc83a816f029d007e01f94bd019e06cc40391372ee60c8a007c02d003e004401f80bd1fb2115c00795fb220500b60168011007e0fbc03280f72bf600441f7847b02fe4422032c02d003e004401f83df08f6005409680bd00ca028402d80fd01464adc43e8887110245c40b187f7114604d4a5a931928f6575410883a7023a046c74289a0814740b471b8e330146404a07ec05b025a06d4885902d256e129ca4482b910fa18ec56040a19fb6135c7d8406588f6005400888e104ca019402d80a12baa06d4450889f114621fc07e919320e902868858143213501967ed81651fbd00b600f801108f602a4007891b005a019487881392d5101960548549007e0f7c23d80c509ba36a4074806508ae016c050802b01a215ec1e5847f29be4f34450889f1146042443f917102c61fcc1f983f5296a51ec250859f04220e9c1818d59053a04c427f84d51b5d028602d845702024292032c4dd01d236a423d891b007e0fbc06285c11c5e0194afd91a30b3219f42bd8433110a00ac46f8775214a184c0e5871d05e20f4c83d402d88f6246c05480a121e23f5401690f2814311ec48d8121007e31cc05081110b0a50dc2538151205d044626e847b1236048401f8197026e16142409437113e12848b880ff09fe04d426a81ad0ade1ef40f740a188f6246c1f783df0b8222bc1778fbc801f007c05e800f08f600547ef83130021003e00f80bd001e11ec00a84ab0021007e008847b003e0284bf8802b00220fbc23d8110825f04bc01540f788f6115c22980f6825f0fbc088c01502171a4404440a1803e004401f81111ef200ac2bd847b01523dd426e8c731e9a5b6c79d813701a21b040508bf91bf658dc08584a11ab213fc26a8db28223007c015801108f602a408890ed025e441400a96cd22065c6c7ec412f815243b4639906f1cfe39ec22a975d0cf22284453889f0ff6239c8b896ef06b63f6410c92110771044600f802b002211ecbf8847b002a032c00892c5015200fc0889027206231cc0aa4111802200fc0e7811101b65b4c23a80a9018a4bf409b812f03324e6409983d107aa1c1c11481552d2a43ca0aac57b01521154bae8679020e229c0b888e706b641aa088c57b015209540bd8507020e4854879401f88f6055400a801102b600440aa847b002a007c88297952131007e0088155146604440ae803f003e11ec00a910b2c42167c84f401f80224b1423d8015025a007ca69902c803f1d341eb8011026e06640f782410386007c0b8979520b1007ea19814f0c86128400f8c2082bb00440aa811108f600540ae8f791efe05947bd415d81b600440aa8a33022211ec00a80a902ba43b4882835502de41bc7308471026e4b342a79605088e0bf20aec12d02f650cc3fd88a12baa120433b910a825b1154229910a822328cc054847b02aa005400881cf02ba1d340d38475002a1374bcc96950ade08a4088812c82bb) (ReplayFast.packedGroup 6 0x65617894c90bfa123a0a5c14b0652097c0ca8ee1063e3c120cac5ed04e20114a5491b10601052e194825f018a046c04a83df1dc23c1c0a58f0520ce0cba0a5ce1d08d252a443e888722de200c979814b1dda065406d411588d25142047c19f022a155404743318bda09c417c432f894e4c2ca1d85090851065617881950aa9008621094fd00425d3caad850f06b10cb606483128657031c765432986260c9e06480c71d8d0c962f683df0b3248cc43e8323a53a059218fc59926150c6e6f68f78855f16ec157408f811e0d9a18cc4f5028504ae00b802302564cb218ac45d07c221742f492ee8627000c08d42a1aa620a82188c5ed04e22a3a187c5ed04e21c8c33d8a8e861b172c30c430bae9a01aa150c09327b60bc42fd82a0860b322457d430393225142180c50f0b324684b5a866d0cf61c74015821329a10bfe835902725e643ba135c1f104d64e4a082c68708d21dd408242fd80721cac2078aa085f319ec15b42f387be4e7a170c43904ca0b82178c0930a2a0d5a177c2a30bea0ab41c4862c85d7005423482a30bea1902171c68f06365002170c59305590b7e0498e9682a7166c1358e98820b04146dd84471122054c2b842dd807a00ec79c42d98bfe0ffa16ac2691d3108569c48885232a0852169d0ed204e45e484a42d1800240ba00fc467003d0b2600090e4858f0004101410f85360832058c29b021d00168b495a68003118c1468ca904e2001400080b0820f0844406810683ab000c0ea42c5a32621f215fc463014e2384132823b2316092215dc59b007a08e443342b9afd63bb2157c44705f100be28b82e0805300a401742ada31a0052153c38300290a8e34280148543131c25b429fa0d20a764d993ee85270db43ac41498a3e0522128c46304a1081ea9992a2800f001c1034283891a2b9c6f4836d143a1d6436c83fa84f34264406910284e71694266923884df2bec91d8ede84c75c04445425f8192000a12cc26d051a17cc595425588d20052128c28d23160852127c599123e21fcb9583f10e3a5d4a125d18b06490926921810a80cb01942b6400d801a276211fc00d0b5d08f60068918847700343bb4235801a20e2118c00d0af908b6006914a845700348684229801a38aa112c00d1f3d088e0068eb2843f0034767421d801a3d5210cc00d0b0108460068f22841b003485e4209801a44e2102c00d228d080e00690fa8403003486f41ff801a43f20fec00d21ed07ee0068e7683f3003473941f5801a39e20f9c00d2285078e006914083b300347ce41d5801a3c420e6c00d2249072e006911a8383003489041bd801a448a0dcc00d225106d6006903a8357003482441a9801a412a0d3c00d208d06960068ee6832300347a1418d801a40a20c0c00d224d05fe006914882f30034792416b801a45120b2c00d21f1058e006907c82bb0034804415b801a42120aac00d210d0546006905e828b00348414143801a41b209cc00d227504d600690408267003485a412f801a3e4a096c00d2269049600690ea8243003475a411d801a3c8208dc00d1e05044600690aa821f003485d410b801a425a083c00d1ded040600690b881fb003480c40f7801a3d9a078c00d217d03760068f76815300347fa40a3801a3fda050c00d1fad02162cc8084811b019c96e408587be17ac8d1888510fa237c42e972b0a0e5cb203cc0930a2a0afcb074065939215aa028c4bd2d2d012e4229338801b003423d8002805b1a3407a401f8a360d5a008d4fd00f2005c011846d211a3e9c0c68327138607ca007d73711ad0036008800f003e01940168ef3001a3bb428a9585005658f478485a10cfe4ce446d88812f724e22016c00f003e003477680bd1dae115c0328011005a3c2402580dd090222848ab887f0c723b82025c02d001e003477692fd00a23b82006c00d010a003c783845300223bcc025808d1e1203741ec408d803e0194007801108f600540d483331e16220471a4085801a01942878011001e007c779804b2c4e561405e984d1e1200ac76b84a10cfe4dba006c00f003e02f476b845701b60034770816b005a3c240288f0701ba52ba028c00f1e12007c05e8ed708ae02a478080651c3a0044062984d01e21284785867329110036007801f017a3b5c22b80a91e02036c00883df00a23c240068f0701ba1434b63400d801e036c00f80bd01523c040288f091dae019470e80c501e200347854051803e0194047800f1c3a031402880a30a0e14341ab846d1e0d01960078f05002211ec016891b1e12019478380dd08fa0042032c00f1dae02a4780806518e63bb2032c4570022142c2cc867d0bda217a028c00f1dae11ec00a8f0b00220f7c18f8ef2805b003c23d80151e160044bca8ef2803f003c763801f001e014200fc01f001e3b1c007847b002a3c2c22a8011008a00b4783806500565d742bc86790ece041c453885b2c6a50dc0b3889704ca164c2508341021d0196022874b168e19b42408e0b275900b628780a0803f003c23d80151e16007c783800f1e0a0594008401f801e004423d80151e163c14763804501523c046398eed054e4fba007c01107de007c01680f7011a00ac007803f010a57ec0cf803f07de11ec2e091090af253049e688a1036621fc839922107e500b6007850f018a00b42398ad7010a023cc268443091e0d5a016c00f0a1e))) (q (ReplayFast.packedGroup 6 0x5d3ca3d95c51f15035602980c9018e3d2423480d50bea0a8cba794a301d600fca3d87ef25de17447b240eb9d8a0cfc76640d580a6031c7be80b580a6031c7b9860100a6032406385ab04823dac05a84211e9234c205ac6011ed6528c7638f3d0afd02060cc81371d7e12fc4c296132efa135428884ff0a0a044c21084e480a7014c06e82010006005405a8081042102d60049381032e000c00a823f0b5609042cc8d41184e07f4297811b00b603e444387f7232e042a029c08f0402014c00a820307be000c08d832902c9014e0048053026e611c25080d52da2005410181fd02164e2443e83df0bda0c8a047c003254d0206145820c80f7076c085402187be48f2004c009204a008400a808105465d3c00480b50102008400a82a3011e5d3c03d80090bea43741b38469020a07a411780af846600aa040c021002a031c040408f8012008400a82a3018e5d3c04080af204a01ec0048021002a11a42fa880b011e0bc405ad0dd0012008400a8469054617d497787f902bd02be00490e2811f0024834408180123dca03dc02100f6002400a82a32bc610b477f407b8012008400a807b01923b8a03dc0090042005423482a30bea01ec064974f1e1e020497782751e250206178974f015e3bbc0b48f0f05ee3c5203dc00900420054064832a80130084004807b002a11a415185f52e9e02d404092ef204d02063fc887d05c22bea03dc02100f60024047837b02d250cc3fe87f30bea005423482a30ff24bbc01f805b2e9e4b1498a814f0102164c25080eb0c5a1c74876801505465d3c1bd962723aa0aac86d83632101023e010807b00120054151974f018e06e400a80c70bea0d9c00a82a32e9e00fc02d8f75011e04143f7802b0b2e020a03dc14b00f60024a869012829701ec01080b5816a005203dc0090366008400a82a300f65d3c96290ed002a11a415185f525de052c43e83e710d501ee00a8469054617d4178974f00f605a4a1987f922de0bfa0d9c009007e008400a82a3018e5d3c0d941b99eea005423482a30bea4bbc43e92b71ef106ce7ba801508d20a8c2fa92ef0fde3cf4a3d414b802a11a415185f5041d002600480210296005423482a30bea0324ba78ee5032b39d4977826510fa0cf4156414b8042005406480c71d8102be216848c8013008400a8469054617d4004837b2bc603240578169258a50cc3fc92ef0296108478d414b802a0a8c23485f528661fe4977814f094203248ea801505465d3c1558f1e815f0c9c00a4009804202bc0048015019205069628f048013005423482a30bea123417880c902d250cc3fc92ef08423c740048ef0815f0f7c010801508d20a8c2fa80af002a11a415185f50192031cba78ed1089a3b32057c2f10192031c7618ed3019e06ccba78461294602bc40385591d8901ee00a8469054617d4178816925de617a010c07b21ca01ec812814b032a050403d81b90042088c2f6827121ba1084a3690e105f200aa111c15f0ff2045433686870bda09c487082b700550086239850f0042072e86e809519122beca2887f8837311cc02d82230ff245c48b78253038205dc0e584dd18e6058c4db81ad214a0cc40dc41cb8076072c12383e108ba141c0694253a2de45c4287824718e6485c0b18169035a26da123d4510395088e01d91fe822b11cc4c88114828301ec812807b21c6052c03d8141032a1184111809519122bec3fc87ff21c2466c0bb8487048e17b421095bd21b9091ea36802a8447091c0b482230ed5091ea988e6b063d088e0539818832b050403d8157818e3dca0a0c07b0401048620791ca80f701ec8178141024201ec0ab92c52206055c010860321e1055e0638f7c828301ec817812100f6052c0638f7d2212202c9629103018a3a3418f9072824301ec101408f88e60c0a03dc08f00f6052c9a080b5818e3cea047c18d00f7052c9a0807b032a11cc0a5808f0a4602d421084dd24b653f41bc908d018e03a42d991a30b320314442932d02621f8418b84fd0a061cdc37986fb1a62177c11c867b1edd02d606391a310fa22242398f7529861344a278f4d0282142c41185d3035a42946b9408f811e00840638f78811f031c8d1887d111245c444288df018a00fc1ef805b1eea3de471394c3063e13440828f4d23e200ac06781ad0bda19ec3ea80b5048e468203dc1950296023c09084dd18e6050c285816d104601ec0d68723214a00aa090c14b032a023c09284730445023e09081fd18e611cc01f83df00b6143c90b8ad7035a468c062887d011e45c48b7821d019e1f5402d80af0fd610c4129815682430c04090812e860307f4239850f28a25aaa111d2b710fa2224a6184d108ba016c1ef85ed264d04860908223011e04b20d5d38722ea4c64c1a947a832b052c9a08195065e06aa107d2ef041d06560a593410356031c0a581951ef2142423083df064906ae0ca83df02960c040d581a708c21424192c3ad23450c060ca832503f906560ca9341029506560a58195065e031c0628e2723460c7c43e84231e99065618080c507be052c06e816503ea049423781950653016c18c430182960c04194832f818e3dea194c0c708ba03141ef8e27234621f418f96771e990c7e23480932c1e4f6c178836d091d0c060a5816507be016c18c845d007e0f7c9ed84a107e60ebc43e414b84be3bfc12f814b1e11) (q (ReplayFast.packedGroup 6 0x109c06382a70502440c2348427091a01a41538031266a56ec25d83fb01c2469c03d8f0d042e005c09e81ed03ce3b740ac854721ae0914029c0c329b900ce00480070192109c234848d0cda031c0189335059e018c01980d51002237c86c802a8067018c003800908d2031c21382a705020b3c01980e10192090404d848d00d202743368031266a40cc81589d513ae01049d387f90ffa1fcc782805b00fe046407584b3098202d45c9829300a60e1c67d90b70c12141c22e885c81d711a4213848d00d219b4153933507f614142c982170da202d402940e1884e0a9c25d93451f4605cc1fd86d703ba243a031c007001211a40638427054e0a0416780c90482123401980311e92275467980e11ef2018c260829319f61c8c01540e1884e0d9c25d934507f617ecc11409ba76e0784b694053829a40aa019c033000e00242348427091a19b406382a7019200c499a82cf0502014c03784a101aa026c01c8115005503569fd826e81371ffc015919b035e4c14774406f8a46109c1fd807b1e1a079c50e881e80a7001c0048469018e109c1538281059e03241208033091a01a43368031266a014c02d803915f61fe43fe87f300de40cc03f89d713aa04649db807b096613045c983570a0e17b4b9b93b5218501ee21391a707f6141427e8017042e1b444f0923105b60e6c272406f859e2bec40088df050256ec25d83fb0b263c3430d871d2dd6151c97b833503d64b52029c0c9084e3c1425d83fb234e164c01b809b1002237c8c04033800e002423480c7084e0a9c064803100a609047a48427091a19b416782811ef22754679806309421304019806f0e460a4c67d406f8b363dba031c3fb19de3c342968a1d19f500ce2f6861511ba466c0198f7a80a7001c0048469084e123406380c900624cd425d91a704823d2401b805300b63cec15384bb07f63c34336806329320ad414392f70a8e33bc67481e70bcd018e25d83fb0b260a9c58781a10e3a0b3c140861b19de305c46d80e72aed014e1938007802a080c00a80090006001c047869500a6130c09b81972bea03fc120823f03fa30841c280e080a7001c0478009002a03ac34a81fd028a0634085825b0249001e004808f000e130c09b819726be2a9407f802900a653c427f40538012001c0018197098604dc11f95f50482052c07f81fd070a3082003c003000e00240a58053045601ec0908143031a000c11f80cf02ca042c0d1806280a7000c120823f0012052c0038015033a07f40a2805300d201bc0c6816d12de0594a3e831880a7090411f80f501aa30ac391816d00a505160038142824304840a2414b80aa005425d819f26c2100c90995f527b2151cb5380d105c504860d381e3054a0472003c0a7000e032e04a8003019504563918310822717b4090400f82ee1c8c2b14007801256ec00a800708e63884a2784d9000603740c28221016a1f7411f824104fe13041b98c2103f9001e00a82030226002406e814b002a04543c480f500d219b4004800304420994049961d235612cc2608593024a11bc8468b97047e141c2f6810b0c2a001c0078164822b002408a814b883a049208ac0092c3a12cc260812508de42340628093172e4b3c06882ae822700541018009002a044c08a878901ea19b406e816504420994c288509062611741f0818d007649540a587f111160bb4a3d414b8bda493208ac1130012005406e80d101ea03540b287230442099422e83e10a120452095c8072492222c3f8845d230e50e4a2a822f0aa2323208ac5ed27cd044e00480f9ab7607f2075c41d24b65874bfd91aa816b11cc28d8ad706c901de0d6876a80a703f415d81a48043203c0104009801203ac237813700a612d426e80b50229014e08980eb08de0454210805301f21232029c11321c601dc029814b0072016c0538009022a020408990e1025241a203bc14b001204540758053022604dc09596052aca1fe48b890e3249206b40be80772489052e08a80c902263bfa08ac11300a6025405383c503a9044e004813701d611bc08a84b509ba044c05ac421016a4234b14925b0a06146426285bb28da265435b411580a603ac004811308420a9c08a814b0306062c02d804520e604a4884418b814e108415380812205060e02993410229052e21082a7026e060c0958df72ba653ca08ac00900a603ac0898115014e02040648f071dda1b24782411588420a9c06481151e1104ae09b960508de10840c1814b211a07dc1bc80c902560f5415e80ff0482516418e414b80d2123208ac1372c0a060c21080c9018a07dc77993f9094203fc28282bd29e1044e00a8053012a000cbf840f985464392075c05301f2044c07580c9014e002404086870546439477f802b21c200e41874113840203ae07c82a301d503e6029811301f23bfc0c5909281f303e408980531e02543484a410585d6041424982ac820b17d417582ad0c5a0bbcb4d40f981f20414029411381f2032400a41058bea0054234819481f3029c0048053012a03ac12f80cb010211a487290e121ba3bfc07c90e3022a1fe418240f980a6142418a87f92ac903ae029825f240603aa040c4bf03626014040849481d73c24a86909c81ab19ec07a40b5884253f400b8023026e1374281885324e6077452a405380a603240638469016a3d2406a8f8f1d963d8c2fa82a3007a) (ReplayFast.packedGroup 6 0x40e032804f007258ac080805b25ae0702058c039000a0574b1581a680cb00cc058804e8043013c01980b100ca0082079d565021d01960c780f08043013c01980650066013c01080f1800a0632010d85105360084088404f8066013c77940eb81d63c22010c4630be600849514033822600cc00390e701b3543484f40338226001c01c805b000a0364019812920aa4cd40bf40338226001c06c803901e24cd402b817f02d64d84a5e813910121fcc019918681e3036400281a920aa38f48288427297a12ec4038809203e469c1fd87fb0fe64fec82b8043093e4c6c82240d9800a03640aa9335201d036600298512061014612b80510d6d02be21395e28033109c00c40ad87d24bfa03bc671240d00ce11c80f0801312ccbd94005800a0024003828d03fd001603b8001015a01dc23180330012001407981cc815b001403b846316ea201c3fd943b101222340198009000207cc75c95bb2f5a056c104880b013a081203bc0090083001c0ff40338012001402d8015018a010401987f90ffa45c444080ad22ea4b7c0d6813902fe485c04e816b256e0602019c009002a50ec0b58033045620cc0784041801200142318b75100e1feca1d804100cb0a6c0804041800a118c5ba88070ff600240208033293a08aa019d62700120014b1e865902d250cc0b1880b0379002600380af000a01dc8858065220a50ec3fc87ff23361ff43f98801232a237c0bb880b20ea1fec2848e931d1e00240208033221e03640158375167615dc06d871d0a6e061c2508c6e8067016c2f68271006503660038689238204ac87940af82320194002829b213101de002812108c6040c03b812101b20024af18069013a026c231846700ca001c002805b01be0504c1480af0a324e2c1fd917b252a5d842d985c705ca1e042b784d105a6552420540af80fa09042b684d901da02bc971414182420194002820704f1007eaf18069013a119c049944f0a36007c26c84df27821c44345957105b2006cb1d410381b20024af1806901360484233806502ee05a4049944f003e1364076827881b304840818007014e258406c412180ca001c8828103000e0014a1d87fd0fe60484879931b213d0486062809d21cd040e081864900090466103800482070194003811881b30194002846316ea201c3fd815e80cb00240a084670a1e0064af18121020603640038005014e051425e84b1052e25840328c3f042606840ee95691626052cc1481cb21c9052e034846715ae1a2c97f838714b6290451f820b1499019628785230a7a38240a687b7029613ac032414d8ae215ac0e381e5260e13a40b48c47188a31446258c83074a524c118414b8f6e0da44e481ee828b3e8c9a281dd03ce55a425685048033578c28784bb07f6469c9a280190dae18741c3414181b2001c885812101b2001487797ab213504860908009000e5d3c232908d022a0364885880d2135048600480072e9e1194846811500d2040c06c90e3221212ec1fd80590085040e004800702065d3c232908d022a0364002910b08c6052a08ac069242e496caad811503a223acb8e410381b2001c00281030c9243ca081c45d0c06040c0794115a42e556c26e81e10799036606c811527b612c425e95bb2a62001c8738e6b05924bfc16f814081b304549ed84a101b2525ca3b80da81b3048408a93db0962128428a818901b2583c2a48007001200144b9802b0ece0514345861f09120bc20a2c48d29d60f7c02d95131bca37e46f5887d0a960c82090c11527b61284003814507ba053a08ac005101605a408a84a10976053c834411582d20014405800720ea04544d99432822b00240038005101641d400080c520e641a41fd91a720b2010cbd5849f20d5016626d85112e5d0026004800500b2001c21384210242439a02cc11502ce05a40ba93db2c1e145406d8007038a525c7048299005613cc02c81e506d6058208ac009022a001c21390e6822b109c0048115000a16c42108001223d002608a800507de00243248145a406443a08ac005022a118c0a2814b851a03ca0a2c1150842109c0a0c463000e001405390dd2aae2244407834a8243437487085b702ee103208ac427000e04548738119a58a441208ac421084e001c8738007000a43cc1ee886a81e701045ba8805100e1fec43f97712865038633a864a800b0c4c064811301c2001418984271de6025413e8931014e18dc14b80df01b605d4159828d22f230c46ab80f31e0903860708efe800b038477f8005000e19647828f0b22f23bca002c313000e00140648f0a800b00140648f08800b032400281151e09001607080411e123bfcadd8169000904560bb8041000b00147794113800e3c2a070c25f01c20502071c0e32455038608983dd0226038423183df28661fe42f997c910ba036c283891c8227097c78496e101c103ae9bc94a881c30cb41f780091e1501b60b484a100d903560018178800b09dc2cd8005013d030e285809f016b200c2b4407f82ee05c40ae406f817a0892031c091044d00d628585688017002c4dc403382260bf4390872922e200e402d929d0252492400983e507c606dc2228260800f00240038469084e00c424682a70066018c03480c7019247447be8f09006a027484e8e4b21e100d699a80c71efa4744140806f094244240158035205d018e01980070012)))) (q (q (ReplayFast.packedGroup 6 0x31c000c005001a001c00080dd1c4e3dec0238f7508420454ba740478002001406e800d1ef600647b980410042019c915824f1115008600380011efe001c06381fe800b00140008f79018e024a00dc0cf008d0036010800d00b6006c0208007000a000406e8f791efe4cd40c785eb1ee60bcc7a64021818e00140fe800d00b6006c0208007097e21bc0278054801b0c4c063800d0002026a00dc021018e00840498313003601562a48041000e08040ff805f00aa17ac3b3867126c20b9c092401b8626016c00d8041000e013e1ef81ff302a050a00dc02100d201042308601000a0c4c0fe802b00b64f6cb0784bd009e006c511932f2cc9006eab6801b308a4922027c041000e07fc338804e80d315243c4805f8082001c300802c80430084047401f8e3a007a02ec59927b6583c250871d07ee46c402f402180ba008400080411ec23dd202ec05d000e00047bf8041000e1804034974f0d16097c0008ec7010a3dcc25d95bb29663d3415280da810b097c0008ec700b601042f5806908c20f7c042939f03123d32034c00500023de202ec0011e76031c0c640418082031c02e404180023df4000804100ba0324763800700d23dfa020c001000a3de40038f7f00ba032402080a72c4e3d2412080db051a0a5c133827d19cd01760478041040600140fe819f015e08ac3ab8e9504f658f42a1851300ba58ca057c00703fe029c231823b0626016c1254093800a07f2046c2f50b2901a614685f300b600047bd808d01c202ba020c10b018e00047af4005800a031c020400580820324002401f80be46c48d14005803e00040028f7c803f00840008ec7000201a47af4005800e000400f80051ef5007e12f8549003e0004049802b0ece15dc1208f491a8e0b5c4b996a11a8635143d08d248127097c0008ec70082024c00f8463014e1e243a680af04823d2414b828d07c25eb46818d070be6149c44540938002010404980af0a1202c400f40938aee007c3b387890a12152402085230002032406d872701663dcc049853906ea0c6c79d81372c0a1e141208f491a8d024e049801e8167036c99a8f3b1ebe0acc1208f491a1a5e9c6a240af805647047ba40778bd601da020c0010082037204dc003043d024e8c988b880d3016c128405f8b325caa020c05f0456010423180a70626016c085823b0495017e085831300d2067402f40698406016c128804080bf09ecafa828b04010016034805f0002001400382250126087497e819118e64dec09740938002017c03480050136087c9be812f00ce024a04dc05f00d2001402d8093800e0004112846307be0a342f993ab24b101a602f800507be01a4231825f0236016c01f82bf031a129c04981430a16033c2f9889d105a213c3f1922d049a0922049c25f023631cc2458125019a4a6c0f8810a80d3010402fc0c7001a0014010800100b601a47a6850b00bd01a697e8c731e76038c7ba405f800a003401f802108c60f7c02f92cb07e5017e0028001001a008425084a71e76000409b8a5f2ef23dd2010c007003f00047bf400d8192000476340058002003406480c71d8e001400680c7015e01a404e801f00023dd400380012f563dfa00fc005001a02bc034809d018e001c00093351eda3cf416e93671ec900260578069084e026c23380930a36071c004835701da007a006c005001a0c4a008c0c5021602744a08124801b0034020866f000e031404e8125047a0bea006c00703fe00040068229013a154c097400d80b6152402a80c5013a080c55a82bf024a06340fc81fb04565eb401d888b112220943fb880f001a04fc0d5400d8286003491640058402055c000c0d90022000499a825f004200140d890e0800b097c010800125fa03640088001266a017c01c829f0165000606c800104be008402f80b3000a409406280d7024e409a06cc05f0c9202ca02fc00504be3b84000825f00420044059863700be108426e91c129fa496cb1481370046005c262850309aa278407d8acd03ba15ca02fc05f04be3c0403380b304be4a14779405f80224cd412f8efe8023097c010801101e2017c0d8811c80bf004412f8021000202cc31b80f101b2017c9af86490381036612f802101e206c400880b30aa604b2008c25f0042001400880d902ba069405980eb1012223463997ad026903ae12f8005034a4a8c05940d984be001400880d90349004612f80110235036601c93ef0ff254d40594011807202cc008829d0285004612f92fd00410006000801104be008400281b1205d004605982c701b24cd400880b30002192487240d981660014168401184be00147708313266a097c01080b308c63bfc0628f091e0a01142f580eb09723c0406d842100220ae2000c0010167001c05940b789ba009a059c0b304be3c2a059c0d9008200148739335206102c67a793e880cb07fc942810a809f4d8c059403384e2080a010c021009e00cc0028065266a064a032c065009e19240194065809e02dc019402180ca013c01094bd100e21240588033020203cc12c822a81e7001407e94bd100e1fecbc480f2820301940278021297a201c3fd80b100665e7411581010cb203ca080c05b000a03cc96b978903690086010804f020200ca058c021009e00cc058810185360542058c04f004201940588039297a58ac40481010fe6040c9af931b0259) (q (ReplayFast.packedGroup 6 0x143cc01874b29f2119c34481eb03ba478c3e94025800e033200ec007019a001c00e80238126001c07d401d803a008c003827100030254000401d80320072011c007019e0074233850f15ae008c01296270a1e001c01790db007a029a017c025003a589c01780e5000e021401580a3006e294201ec03703be150a01bc2a7054607740f591f109da2592011c377004500be23380bb02760edcab44025803a18dcb1384670a1e2b5c06483e9004600ac11981df13ee46bc04b402387d20314233850f06ae0234209401d800e032a008c041000f030405e80dd004607fc05f8011023600e400e8007024a080400695e1031a4bf40a1817101850036134810a800f008c0068007039e00f200ec475001a007438880910a324b8a00ec0232b82003405e802f017e046c00386ed018a073c23a80910f020b94b0f8017004a00dc2e3801d010e018a00ec01d080500de52c823f006e0ffc2738402806f13440438036802300343768007004611d4048801103fa143c97187110f02587c00b850f08ea024497180c5000e00bc25d9345015a100c0b991d28023004405e80dc802300340038023039e004401ec0752c3e1e0428c9214802307f418980230a1e481426881ff024a0804131964c801b008c0e7856f09ba02fc08d81ff024a01840068201007a0044101403d80462c9c05f80c5005e073cb6992990a3215bc26e81d30286046c09280610216003410083e1017a169c06e807f22e60632006c0650249001e06280bf018200340038549039e1e2427584e709d208fc1208d37193a2f2469783070212086446588c911ee2b7c41a94f50436048c06c8d0b1a72037c1ce875f1a45003600384dd01821e2405f81cf0a9201c4006823f048210bc69b8c9d1a5e34b410c88cb119223dc41a86bf05960b3406c4037807a03a2006c0c1017e08fc00384dd005e13440e796d3004611d4048807301fa021c201811b006e07fc041800d025d020e09282e9236901ce11f84d1017a03a401e80d5020e087a01ec061021600f400680830fe21fbc3fd888927f6535c1164071800e03040e78789017e152427684f1047e090464e8bc91a5e34b408482191196232456f88352816036468582cb14e2343a003c023039e15bc3bc800716be01d423a8419285a16f414a400781c2073c2b7877908ea15b428c802301822964b6980bf000e5b7c383802500e601c437d85030b8e10bc1fc801d8b224a52003c1cf2da611d407080bd0ade1de42b685190046030405f8a59003a001c08d823f014a04340458d9504fa597200ec1cf2da611d407080bd0ade1de42b685170a32008c06093df017e046c52c8091047e35e405286f70116365435b801d09fa133c08680870c59007611f811b09e610bc00e9369021b03a4085803d00420032074c139025e04cc4068208803b007420140a59af213fc281842f07f24a54052859081c3008c06081cf27be15bc3bc84750ada1464a2796d30f1202fc2a48137027a1c1c19b8d2b017a079c0f6807f047e30746128c1b1846301410c8399021a232441a80d880e304c45434023817a008a00fc20301ba00ac01c801f0155018e0198281047e0904089802a804703840388637039e152406080150046018a070c0c1002a246c10040ab8bda5b1203fc23502d201fc0d3403380660372038c549039e18dc05e80c1002a5b4c06281d72dbe0a3c098806385024744055402380e2005c01181cf2da611d409e80e1018a018a070c0e909de362a055c003047e090464b8cf3178604240898219119202ac41a876f01b2038467e83a3027e33ac1cb828482271e2400f80d119f1043e23382a3021d044606080b2821f109c24640438976010c1fd405f818e024a023c05f0192011c069848d0cda00ac059872300720c42069c42700d1017e02f8069266a00c40548085014305dc531809a80bf1f6c04d404d88b2034a023c04700be11ac232805b08d611a404280c908d60134059406f8192028202fc04708d6044c03340478082011c089811108e2017c05e812e80bf142423b806f0006297c08d40478082000c08d804708e20492023c1190226043c016803907c20464089844f08ee017c02385090bda09c492a80d322ba222c298950911ae0c348e541198226095402084710006046c0b281ff009a049208bc41d0b46045c9b4410f8226043a08ac2710125044e23a84670081044605e81d8821f15dc0b2857708d6019a02fc47708d2017a081c26d020303ec04940fd817a03ee063804081e7468cb59887c81e309b406e40ed81221022075d4c728650006000947481c7000471840e1800206ea06cc001037d035e0008ff0819f00047ee40cd80023f62059c0011dad02c60008e2e815f00047dd40a980023ec2053c0011fc9028e0008fbc8143000476c409b80023f1a049c0011e55023e0008fc4810b00047ef406980023f4a033c0011fb5017e00080a880b700047ea405580023ffa027c0011f95011e00080a2808300040504021840620340ff401f8612005400dc67b040500369b38224800f073c09b9466800b09c4b7c4001801a001400080c702c900160038001000a006c34a82008037042c00280010082008400d81432992128410a401b8082042c00080052702063400f806707c2006c010401f800a00040108041000e0494bf18313033e080400f8c3e800f) (ReplayFast.packedGroup 6 0x7f407e80dd001204fc0ff800502ca0c4c003818d2476454c3fc81ad11125eb40928023083a010c026865d285a3a6c020400f8016005c0fa80c50036080c00e8023003e168c2d2800f0d5e045a00fc01d1062002a00ec017001a001c0c680fd01ba04fc00481ff0626049418597ac801b03f400b800d01b9006e00b80fd01ba006c13b810a8037005c00481ff0bd6180409f800502ca001c0c6834722a601ac1f081ad100204944738043051201dc01640098016005c0fa800903fa007400d8142803b00dc150401b802e005410180fd01ba00bc1898007031a04fc03588011086054c08540098016005c00a8203006e001c0c68313007600140b2801f028605b407e80dd0012049400e841d003601340179153035a009401e865501e9002600b80fd01ba001c0c6801f028605b400a8203000a059428483130076002200fc017000a059428480150406001c0c68313007603f406e8177003e0024092401f802e001c0c680fd01ba05dc01880150406001418981f5018a010c029801b006a00cc2f6801f154204c4b7b822a8017005c1004007807e002c0028003000e006c02b8209004e04ca02bc03f26be011c100401b8cda006c07a403f801600fc9af8124807f03f406e805d033208ac0018007040200fc1ef800500ae00540fe81ff2566059202ec00300ba080409b80ff056208fc08582690585017600a84a1000a015c07e80dd03fa07fc0b28201058a544a02bc0570402011c002819b0a8a00661008019008d015e0059219024900e6078822a805f0054019401981a20224015400b880a002c00c8201008e066c00284bf026e3afcb0997890a8200bca789790803303f4001800700c2101401c823f003100e6005915f00ae080c13985a303ea1f5a005c003000e01840058201008e0054032400b801603f406e400b8006001c0028405007207f4085816508b2002c1018015047a6144a848143111605c43fd95528017000c003810b047e002a000c0ed0001016e11b800080b30a440004055ad2a0002029d6690001013ebcc8000809b4734000404bacb20002023c91b00010116b5f8000801f003c1b8404396be0002020c00f25c500f605c8000806f11dc0004035851e0002018c1c3000100be0e48000804711c4000401d80ea0002005c59b0015006600c812f04d603da00ccac522b6559200bc0c10001004601c894a801f0244000c041002e006400080cf001e004407d80930cf6166400b87230082032400391a3110a237c00e861a801f003c015400185460104ba78005002203ec04982a3001e00040209335054e10b40118137020900460008041266a01a2007c00100824cd40348041002e0064008800f019e010423491c13056008e00380fb0126005c002805b00ce036c0bd92888023010401b8101001e005c03e8011007e033c02086870bea1d3416095f6801f010402f80410192003a00ec2770135003e020801700221a1c2348271091a003c02040178002010404080cc801f23e40694001800a003c034800101f6008c049400f80ce005c0208001005e11a40078427018e00c41538093003a035a007c017000200bc01e80410a12106ca3680c701260a9c01c80cf0056003c054402f8082004403e811f00dd000600080cc802f000406680170082109c0188469018e0a9c067801d012500660648010802f010400080c9000e004404297ab009d000600280010032010406280310976109c1fd91a7054e01ec7868217002e079c09e80ef048a014c8e94019810a00640008041304e024c21384bb018a026c02d880d08ca016402180ce8033000404283fd0032001a000c0690082017c01780cf006a000201ec041006f032400340358082033c0638114805f001407d80930152097c0038067006e099401a802e806f02c402080fb012600dc02d84652e9e521403c84a10146388c15480da806f01849d397b5290a039cae68854806b24743ab8e232c7a01b4b19402f8206036a005c27700724fec8b3800b0ff9009e2cd804b02a5009613880aa80230044003808501f6024c0128027008201a499a80a10151009e1ef80f2804b001c04280cf0022010401391c10049009e0138007010a03ec04980110082117c2848025084200ac2bb8767005e13442ad88c5013601a441f859f05a900be33a8465082216cc04d85e100d1009e003808501f6024c067801100824cd401291c1004e1344015845f0a1215dc3b3855b118a1fec04d92eb015100962848a5f00b50046002806680130f8402640078222046a002c00701f6024c004800500d20044011d2c501510046003800900d203ec049800525fa028c0b880fb012603ac04d40098022001c02f80090022001c01180b700b5008e003801100120214064811100335eac04d40098022043c0088467000a001c0048019084e00c400ec3ef0a4600ac39180470505006600380ce801300140088007003200e400e80e300aa008c04c880300120274047803501ad008e002800702e205dc04792fd015d007600e80070109007600c8011001200e40028007018a0274051805b0a16051c9f740198022032400380b2800b001c0118025003a001c008802f258e00640348005010a090ca36803709ce3e8a002c04501b60174002816f014500660088019004900be003802f019d00de012801d03ba21c2017c025003a))) (q (q (ReplayFast.packedGroup 3 0x6240b292ab005258f445b81750455000e0058017001a050c07c800b002e003c101800d028600c400481ff000a059418980030a1200440158013030e5bdc3a68a5f047e09040928c2109d6016a009c017001a050c07e80dd000e06340bb800502ca142400481ff062600ec115801b013e200440191950be64acc2b48013024a0974011828900b1006e00b822b01fa03c2008c01701fa0374003818d02ee00140b28509062615dc00d822b0e4e09b4008401b802e00140b28577001207fc3b38789001a050c07e80dd000e06340bb8031030e05243bf8c84801f005c07e80dd0c020024010810a801b00340058017001e) (ReplayFast.packedGroup 2 0xc0238001024a00140b2850d002a02d40ff40018012000c07e80dd000e06340b494330006011c00481430002059400a81ff07be2c2a000c0230002013c32e8054801300240028003008e008c17885f90bee14540fa83ef018a14744a3805100310026001804701fa037400a8007031a0014018804b008a)) (q (ReplayFast.packedGroup 1 0x6001804701fa0374003818d00920024000800502ca002c035800d10fa0fcc2508e23007100360a181250006011c00a81ff0be651ba005c0090286) (ReplayFast.packedGroup 0 0x2e00040fe800301fa037400392c50319)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42477 : (runProg 6 (evenMask 217) (s42477,get4 s42477 0) p42477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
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
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h52 h72 h80 h82 h85 h88 h102 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s42477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R Z7174 u82 82),(R u1 Z3 1)⟩,⟨Z903,Z4300,Z903,Z903⟩,⟨Z1762,Z5048,Z1762,Z1762⟩,⟨Z2753,(R Z5847 u112 112),Z2753,Z2753⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3635,Z7369,(R (R Z163 u8 8) u36 36)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u88 88),Z4456,(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5174 u112 112),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u52 Z2876 52),(R (R Z6473 u24 24) u88 88),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z509,Z3868,(R (R Z7673 u24 24) u88 88),Z509⟩,⟨(R u27 Z1401 27),(R Z4584 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2273 108),Z5328,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3106 57),(R (R Z6820 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z697 u16 16),Z4142,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1542,Z4712,Z1542,Z1542⟩,⟨(R (R Z2460 u16 16) u44 44),Z5527,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3259,(R (R Z6981 u24 24) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3439,(R Z7214 u82 82),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4340,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1849 108),Z5079,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2784,Z6030,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z285 72),Z3690,(R (R (R Z7511 u24 24) u82 82) u88 88),(R u72 Z285 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4494,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z5202,Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z6516,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3907,Z7742,(R (R Z587 u16 16) u44 44)⟩,⟨(R u21 Z1455 21),Z4616,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2325,Z5361,Z2325,Z2325⟩,⟨Z3166,Z6857,Z3166,Z3166⟩⟩,⟨⟨(R u80 Z713 80),Z4174,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1564 27),Z4908,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,Z5595,Z2560,Z2560⟩,⟨Z3277,Z7015,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z7257,(R u1 Z40 1)⟩,⟨(R (R (R Z1038 u82 82) u88 88) u116 116),Z4378,(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R (R Z1038 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1897 101),Z5100,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2815,Z6251,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3749,(R Z7545 u82 82),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1354 u82 82),(R Z4526 u112 112),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2157 108),(R Z5251 u112 112),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2950 57),Z6714,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z621,(R Z4082 u36 36),Z7803,Z621⟩,⟨Z1504,Z4648,Z1504,Z1504⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z5397 u112 112),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3193,Z6908,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z751 80),Z4224,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1603,Z4935,Z1603,Z1603⟩,⟨(R Z2641 u116 116),Z5674,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3301,Z7059,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R Z7314 u82 82),(R u1 Z92 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4420,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z5125,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2853,(R (R Z6449 u24 24) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z460,Z3817,(R (R Z7646 u24 24) u88 88),Z460⟩,⟨(R u91 Z1384 91),(R Z4556 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2205 108),Z5304,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2982 121),(R (R Z6752 u24 24) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z668,Z4114,Z668,Z668⟩,⟨Z1520,Z4676,Z1520,Z1520⟩,⟨Z2407,Z5441,Z2407,Z2407⟩,⟨Z3209,(R Z6948 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4266,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4994,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R Z5754 u36 36) u112 112),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3326,(R (R Z7117 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3385,Z7180,(R u1 Z9 1)⟩,⟨Z907,Z4308,Z907,Z907⟩,⟨(R Z1788 u36 36),Z5060,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2758,(R Z5851 u112 112),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z185 72),Z3642,Z7376,(R u72 Z185 72)⟩,⟨Z1148,Z4464,Z1148,Z1148⟩,⟨(R u72 Z2047 72),Z5179,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2899,(R (R Z6482 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u27 Z518 27),Z3876,(R (R Z7679 u24 24) u88 88),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),Z4592,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),Z5340,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),(R (R Z6826 u24 24) u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4150 u36 36),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1546,Z4718,Z1546,Z1546⟩,⟨(R u121 Z2519 121),(R Z5546 u36 36),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,Z6990,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,(R (R Z7230 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4348,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1857,Z5083,Z1857,Z1857⟩,⟨Z2794,Z6062,Z2794,Z2794⟩⟩,⟨⟨Z317,Z3696,(R Z7517 u82 82),Z317⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4502,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2138 u44 44),Z5207,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2935 121),Z6546,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4051,Z7747,(R (R Z591 u16 16) u44 44)⟩,⟨Z1477,(R Z4624 u112 112),Z1477,Z1477⟩,⟨Z2333,Z5370,Z2333,Z2333⟩,⟨Z3175,(R Z6887 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z717,Z4182,Z717,Z717⟩,⟨(R u27 Z1571 27),(R Z4914 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z5610 u36 36) u112 112),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3281,Z7028,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,Z7267,(R u1 Z44 1)⟩,⟨(R u21 Z1044 21),Z4388,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1902 101),Z5107,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2829,(R (R (R Z6353 u24 24) u82 82) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3758,(R Z7558 u82 82),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1358 u82 82),Z4534,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2161,Z5256,Z2161,Z2161⟩,⟨(R u57 Z2954 57),Z6720,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z630,Z4092,Z7810,Z630⟩,⟨Z1508,(R Z4656 u112 112),Z1508,Z1508⟩,⟨Z2382,Z5403,Z2382,Z2382⟩,⟨Z3197,Z6916,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z755 80),Z4242,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1629 u16 16),(R Z4942 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2646,Z5695,Z2646,Z2646⟩,⟨(R Z3311 u112 112),(R Z7085 u82 82),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R (R Z7333 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u21 Z1101 21),Z4428,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1987 101),Z5133,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2857,(R (R Z6454 u24 24) u88 88),Z2857,Z2857⟩⟩,⟨⟨Z473,Z3825,(R (R Z7651 u24 24) u88 88),Z473⟩,⟨(R u91 Z1389 91),(R (R Z4563 u36 36) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2252 108),Z5314,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6759,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z676,Z4122,Z676,Z676⟩,⟨Z1529,Z4684,Z1529,Z1529⟩,⟨Z2427,(R Z5454 u36 36),Z2427,Z2427⟩,⟨Z3232,(R Z6954 u82 82),Z3232,Z3232⟩⟩,⟨⟨(R u80 Z815 80),(R Z4276 u36 36),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5000,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2700,(R (R Z5772 u36 36) u112 112),Z2700,Z2700⟩,⟨Z3337,Z7132,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3403,Z7187,(R u1 Z16 1)⟩,⟨(R u27 Z941 27),Z4320,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,Z5068,Z1812,Z1812⟩,⟨Z2771,Z5866,Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3651,(R (R (R Z7501 u24 24) u82 82) u88 88),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,Z4472,Z1194,Z1194⟩,⟨(R u57 Z2076 57),Z5185,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6486 u24 24) u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R (R Z7686 u24 24) u88 88),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z4600,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),Z5347,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),Z6840,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z705,Z4158,Z705,Z705⟩,⟨Z1550,Z4724,Z1550,Z1550⟩,⟨Z2537,Z5578,Z2537,Z2537⟩,⟨Z3269,Z6999,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R (R Z7236 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z992,Z4356,Z992,Z992⟩,⟨(R u37 Z1879 37),Z5088,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2803 u102 102),Z6158,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3718,(R Z7528 u82 82),(R (R Z323 u5 5) u8 8)⟩,⟨Z1307,Z4510,Z1307,Z1307⟩,⟨(R u108 Z2144 108),(R Z5237 u36 36),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2941 121),Z6564,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4056,Z7762,(R u108 (R u80 Z598 80) 108)⟩,⟨(R Z1495 u85 85),Z4632,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2345,(R Z5376 u36 36),Z2345,Z2345⟩,⟨Z3181,Z6893,Z3181,Z3181⟩⟩,⟨⟨Z738,Z4190,Z738,Z738⟩,⟨(R u91 Z1585 91),Z4923,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2593 u82 82) u116 116),Z5630,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3285,(R (R Z7041 u24 24) u88 88),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,Z7281,(R u65 Z65 65)⟩,⟨(R u21 Z1051 21),Z4402,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1959 37),Z5114,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2834,(R Z6362 u82 82),Z2834,Z2834⟩⟩,⟨⟨Z429,Z3764,(R (R Z7635 u24 24) u88 88),Z429⟩,⟨(R u27 Z1372 27),Z4540,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,Z5289,Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z6725,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4100,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1512,(R Z4662 u112 112),Z1512,Z1512⟩,⟨Z2389,Z5414,Z2389,Z2389⟩,⟨Z3201,Z6922,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z760 80),Z4250,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1635 80),Z4979,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2652 52),(R (R Z5710 u36 36) u112 112),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨(R Z3315 u112 112),(R (R Z7107 u24 24) u88 88),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R (R Z7338 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R u21 Z1105 21),Z4438,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1997 101),(R (R Z5150 u36 36) u112 112),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2861,(R (R Z6460 u24 24) u88 88),Z2861,Z2861⟩⟩,⟨⟨Z484,Z3854,(R (R Z7657 u24 24) u88 88),Z484⟩,⟨(R u91 Z1393 91),(R Z4570 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2259 108),Z5319,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6770,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z680,Z4128,Z680,Z680⟩,⟨Z1534,Z4692,Z1534,Z1534⟩,⟨(R Z2432 u112 112),(R Z5474 u112 112),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3239,(R (R Z6971 u24 24) u88 88),Z3239,Z3239⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4284,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5017 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2714 37),(R Z5776 u36 36),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3352,Z7142,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R Z7207 u82 82),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z4328,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,Z5075,Z1817,Z1817⟩,⟨(R Z2778 u38 38),Z5962,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3666,(R (R (R Z7506 u24 24) u82 82) u88 88),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4482,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z5195,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2917 57),(R (R Z6491 u24 24) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z565,Z3888,Z7696,Z565⟩,⟨(R u91 Z1429 91),Z4608,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),(R Z5356 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),Z6846,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4164 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1554 27),Z4732,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2553 52),Z5589,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3273,Z7008,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z7248,(R u1 Z36 1)⟩,⟨(R u52 Z1005 52),Z4364,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5092 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2807,Z6191,Z2807,Z2807⟩⟩,⟨⟨Z352,Z3742,(R Z7540 u82 82),Z352⟩,⟨Z1330,Z4518,Z1330,Z1330⟩,⟨Z2150,Z5244,Z2150,Z2150⟩,⟨Z2946,Z6618,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z606 108),Z4072,Z7773,(R u108 Z606 108)⟩,⟨Z1500,Z4640,Z1500,Z1500⟩,⟨(R Z2353 u38 38),(R Z5380 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3186,(R Z6903 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R Z745 u16 16),Z4206,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1592 91),Z4928,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2620,Z5661,Z2620,Z2620⟩,⟨Z3294,Z7048,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,Z3570,(R (R (R Z7308 u24 24) u82 82) u88 88),Z88⟩,⟨(R u21 Z1060 21),Z4410,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u37 Z1969 37),(R Z5120 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2841,(R Z6380 u82 82),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z443 65),Z3811,(R (R Z7641 u24 24) u88 88),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z4548,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2197 108),(R Z5295 u112 112),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2978 121),Z6739,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z647,Z4107,Z647,Z647⟩,⟨Z1516,(R Z4668 u112 112),Z1516,Z1516⟩,⟨Z2401,(R Z5421 u36 36),Z2401,Z2401⟩,⟨Z3205,Z6927,Z3205,Z3205⟩⟩,⟨⟨Z776,Z4256,Z776,Z776⟩,⟨(R u80 Z1651 80),Z4986,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2660 52),(R Z5737 u112 112),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3321,(R (R Z7112 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7347,(R u65 Z130 65)⟩,⟨Z1115,Z4448,Z1115,Z1115⟩,⟨Z2009,Z5167,Z2009,Z2009⟩,⟨Z2867,(R (R Z6464 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z504,Z3861,(R (R Z7662 u24 24) u88 88),Z504⟩,⟨(R u27 Z1397 27),(R Z4576 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2269 108),Z5323,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3094 108),(R Z6803 u82 82),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z690,Z4135,Z690,Z690⟩,⟨Z1538,Z4702,Z1538,Z1538⟩,⟨Z2443,Z5500,Z2443,Z2443⟩,⟨Z3247,(R (R Z6976 u24 24) u88 88),Z3247,Z3247⟩⟩,⟨⟨Z894,Z4292,Z894,Z894⟩,⟨Z1752,(R Z5038 u112 112),Z1752,Z1752⟩,⟨(R u101 Z2734 101),(R Z5785 u36 36),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3372,Z7150,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R (R Z7176 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z904,Z4302,Z904,Z904⟩,⟨(R Z1763 u102 102),Z5049,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2754,(R Z5848 u112 112),Z2754,Z2754⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3637,Z7371,(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4458,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5175 u112 112),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2887,(R (R Z6474 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨Z510,Z3873,(R (R Z7675 u24 24) u88 88),Z510⟩,⟨(R u27 Z1402 27),(R Z4586 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z5333 u112 112),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u57 Z3112 57),(R (R Z6821 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4144,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1543,Z4714,Z1543,Z1543⟩,⟨(R (R Z2461 u16 16) u44 44),Z5529,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3260,Z6982,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3441,(R (R Z7227 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),(R Z4342 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1851,Z5080,Z1851,Z1851⟩,⟨Z2788,(R Z6046 u82 82),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z287 72),Z3691,(R Z7512 u82 82),(R u72 Z287 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4496,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2122,Z5203,Z2122,Z2122⟩,⟨(R u121 Z2932 121),Z6536,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3927,Z7743,(R (R Z588 u16 16) u44 44)⟩,⟨(R u21 Z1461 21),Z4618,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2329,(R Z5363 u36 36),Z2329,Z2329⟩,⟨Z3172,Z6860,Z3172,Z3172⟩⟩,⟨⟨Z714,Z4176,Z714,Z714⟩,⟨(R u27 Z1565 27),Z4909,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2573,Z5596,Z2573,Z2573⟩,⟨Z3278,Z7022,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7259,(R u1 Z41 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4382 u36 36),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1898 101),Z5102,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2819,Z6254,Z2819,Z2819⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3750,(R Z7552 u82 82),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1355 u82 82),(R Z4528 u112 112),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2158 108),Z5252,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2951 57),Z6715,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z622,(R Z4084 u36 36),Z7805,Z622⟩,⟨Z1505,(R Z4650 u112 112),Z1505,Z1505⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z5400 u112 112),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3194,Z6909,Z3194,Z3194⟩⟩,⟨⟨(R u80 Z752 80),(R Z4226 u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1606,Z4937,Z1606,Z1606⟩,⟨(R Z2642 u116 116),Z5675,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3303,Z7060,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R Z7317 u82 82),(R u1 Z99 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4422,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z5127,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2854,(R (R Z6450 u24 24) u88 88),Z2854,Z2854⟩⟩,⟨⟨Z463,Z3820,(R (R Z7647 u24 24) u88 88),Z463⟩,⟨(R u91 Z1385 91),(R Z4558 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,Z5305,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6754,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z669,Z4116,Z669,Z669⟩,⟨Z1525,Z4678,Z1525,Z1525⟩,⟨Z2420,Z5443,Z2420,Z2420⟩,⟨Z3210,(R Z6949 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u80 Z809 80),Z4270,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4995 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 (R Z2671 u36 36) 52),(R Z5759 u36 36),(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,⟨Z3327,Z7118,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3386,Z7182,(R u1 Z10 1)⟩,⟨Z908,Z4310,Z908,Z908⟩,⟨Z1791,Z5061,Z1791,Z1791⟩,⟨Z2764,(R Z5852 u112 112),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z186 72),Z3644,Z7383,(R u72 Z186 72)⟩,⟨(R u21 Z1160 21),Z4466,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u72 Z2056 72),Z5180,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6483 u24 24) u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3879,(R (R Z7680 u24 24) u88 88),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),(R Z4594 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R Z5342 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),(R (R Z6827 u24 24) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z702,(R Z4152 u36 36),Z702,Z702⟩,⟨Z1547,Z4719,Z1547,Z1547⟩,⟨(R u121 Z2525 121),(R Z5548 u36 36),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3265,Z6992,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3447,(R (R Z7232 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z4350,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1859 108),Z5084,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2797,Z6070,Z2797,Z2797⟩⟩,⟨⟨Z320,Z3707,(R Z7523 u82 82),Z320⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4504,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2140 u44 44),Z5223,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2938 121),Z6552,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4052,Z7754,(R u80 Z592 80)⟩,⟨Z1483,Z4626,Z1483,Z1483⟩,⟨Z2335,Z5372,Z2335,Z2335⟩,⟨Z3178,(R (R Z6889 u24 24) u88 88),Z3178,Z3178⟩⟩,⟨⟨Z722,Z4184,Z722,Z722⟩,⟨(R u27 Z1572 27),Z4916,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2590 u82 82) u116 116),(R Z5613 u36 36),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3282,Z7029,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z7270,(R u1 Z45 1)⟩,⟨(R u21 Z1046 21),Z4390,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1903 101),(R Z5108 u112 112),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2830,(R (R (R Z6354 u24 24) u82 82) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3760,(R Z7560 u82 82),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1363 27),Z4536,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2162,(R (R Z5270 u36 36) u112 112),Z2162,Z2162⟩,⟨(R u57 Z2955 57),Z6721,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z634,(R Z4094 u112 112),Z7815,Z634⟩,⟨Z1509,(R Z4658 u112 112),Z1509,Z1509⟩,⟨Z2383,Z5404,Z2383,Z2383⟩,⟨Z3198,(R Z6918 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z757 80),Z4244,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z4947,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u52 Z2648 52),Z5699,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3312,(R Z7089 u82 82),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R (R Z7334 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u21 Z1102 21),(R Z4430 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1988 101),Z5135,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2858,(R (R Z6456 u24 24) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z475,Z3833,(R (R Z7652 u24 24) u88 88),Z475⟩,⟨(R u91 Z1390 91),(R (R Z4564 u36 36) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2253 108),Z5315,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6762,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z677,Z4124,Z677,Z677⟩,⟨Z1530,Z4686,Z1530,Z1530⟩,⟨(R Z2429 u112 112),Z5462,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3233,(R Z6956 u82 82),Z3233,Z3233⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4278,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5002 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z5773 u36 36) u112 112),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3339,Z7136,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u1 Z17 1)⟩,⟨(R u27 Z945 27),Z4322,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,Z5070,Z1813,Z1813⟩,⟨(R Z2774 u38 38),Z5870,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3661,(R (R (R Z7502 u24 24) u82 82) u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4474 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u57 Z2080 57),Z5187,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z6487 u24 24) u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R (R Z7687 u24 24) u88 88),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z4602,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),Z5348,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),Z6842,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z706,Z4160,Z706,Z706⟩,⟨Z1551,Z4726,Z1551,Z1551⟩,⟨Z2541,Z5579,Z2541,Z2541⟩,⟨Z3270,Z7001,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,(R (R Z7237 u24 24) u88 88),(R u65 Z33 65)⟩,⟨(R u52 Z993 52),Z4358,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u37 Z1880 37),Z5089,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2804 u102 102),(R (R Z6185 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3719,(R Z7530 u82 82),(R (R Z324 u5 5) u8 8)⟩,⟨Z1324,Z4512,Z1324,Z1324⟩,⟨(R u108 Z2145 108),Z5238,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2942 121),Z6570,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4058,Z7766,(R u80 Z602 80)⟩,⟨Z1496,Z4634,Z1496,Z1496⟩,⟨Z2348,(R Z5377 u36 36),Z2348,Z2348⟩,⟨Z3182,Z6896,Z3182,Z3182⟩⟩,⟨⟨Z739,Z4194,Z739,Z739⟩,⟨(R u91 Z1586 91),Z4924,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,(R Z5634 u112 112),Z2594,Z2594⟩,⟨Z3288,Z7042,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,Z7282,(R u65 Z66 65)⟩,⟨(R u21 Z1053 21),Z4404,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1960 37),Z5115,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2837,(R Z6364 u82 82),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z434 65),Z3784,(R (R Z7637 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R u27 Z1377 27),Z4542,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),Z5290,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2975 121),Z6726,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4102,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1513,(R Z4664 u112 112),Z1513,Z1513⟩,⟨Z2390,Z5415,Z2390,Z2390⟩,⟨Z3202,Z6923,Z3202,Z3202⟩⟩,⟨⟨Z765,Z4252,Z765,Z765⟩,⟨(R u80 Z1642 80),(R Z4981 u36 36),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2654 52),(R Z5734 u112 112),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨(R Z3316 u112 112),(R (R Z7108 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R (R Z7340 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1112,(R Z4442 u112 112),Z1112,Z1112⟩,⟨(R u101 Z1998 101),(R Z5152 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2862,(R (R Z6461 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z497,Z3858,(R (R Z7658 u24 24) u88 88),Z497⟩,⟨Z1394,(R Z4572 u36 36),Z1394,Z1394⟩,⟨(R u108 Z2263 108),(R Z5320 u112 112),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3052,(R (R (R Z6794 u24 24) u82 82) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z681,Z4130,Z681,Z681⟩,⟨Z1535,Z4696,Z1535,Z1535⟩,⟨(R Z2433 u112 112),Z5479,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3240,(R (R Z6972 u24 24) u88 88),Z3240,Z3240⟩⟩,⟨⟨(R u65 Z872 65),(R Z4286 u112 112),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5019 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z5779 u36 36),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3353,Z7146,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R Z7209 u82 82),(R u65 Z21 65)⟩,⟨(R u27 Z956 27),(R Z4332 u36 36),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1845,Z5076,Z1845,Z1845⟩,⟨(R Z2779 u38 38),(R (R Z5982 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3668,(R (R (R Z7507 u24 24) u82 82) u88 88),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1199 u88 88),Z4484,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2106 121),Z5196,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2924 57),(R (R Z6492 u24 24) u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z567,Z3891,Z7733,Z567⟩,⟨(R u91 Z1430 91),Z4610,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2317 101),Z5357,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,Z6850,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z710 80),Z4168,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u27 Z1558 27),Z4904,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2554 52),Z5590,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3274,Z7010,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7249,(R u1 Z37 1)⟩,⟨(R u52 Z1009 52),Z4366,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1894 101),Z5093,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2810,Z6202,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z380 72),Z3743,(R Z7541 u82 82),(R u72 Z380 72)⟩,⟨Z1331,Z4520,Z1331,Z1331⟩,⟨(R u108 Z2154 108),Z5245,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2947 57),Z6682,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4074,Z7774,(R u108 (R u80 Z609 80) 108)⟩,⟨Z1501,Z4642,Z1501,Z1501⟩,⟨(R Z2354 u38 38),(R Z5383 u112 112),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,(R (R Z6905 u24 24) u88 88),Z3187,Z3187⟩⟩,⟨⟨(R Z746 u16 16),(R Z4214 u36 36),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u91 Z1596 91),(R Z4930 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,(R (R Z5665 u36 36) u112 112),Z2632,Z2632⟩,⟨Z3295,Z7050,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R Z7309 u82 82),(R u1 Z89 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4414,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z5122,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2843,(R Z6384 u82 82),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z450 65),Z3813,(R (R Z7642 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),Z4550,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2198 108),(R Z5296 u112 112),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2979 121),Z6747,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z660,Z4108,Z660,Z660⟩,⟨Z1517,(R Z4670 u112 112),Z1517,Z1517⟩,⟨Z2403,Z5431,Z2403,Z2403⟩,⟨Z3206,Z6930,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z804 80),Z4258,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1654 u88 88),Z4989,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2662 52),Z5747,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3322,(R (R Z7113 u24 24) u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7348,Z139⟩,⟨Z1141,Z4450,Z1141,Z1141⟩,⟨Z2011,Z5170,Z2011,Z2011⟩,⟨(R u52 Z2870 52),(R (R Z6469 u24 24) u88 88),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z506,Z3863,(R (R Z7664 u24 24) u88 88),Z506⟩,⟨(R u27 Z1398 27),(R Z4578 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u108 Z2270 108) u112 112),Z5325,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u108 Z3097 108),(R Z6805 u82 82),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z691,Z4136,Z691,Z691⟩,⟨Z1539,Z4704,Z1539,Z1539⟩,⟨Z2449,Z5516,Z2449,Z2449⟩,⟨Z3251,(R (R Z6977 u24 24) u88 88),Z3251,Z3251⟩⟩,⟨⟨Z896,Z4294,Z896,Z896⟩,⟨(R Z1759 u102 102),(R Z5039 u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u101 Z2738 101),(R Z5819 u112 112),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3373,Z7165,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z7177,(R u1 Z6 1)⟩,⟨Z905,Z4304,Z905,Z905⟩,⟨Z1765,Z5057,Z1765,Z1765⟩,⟨Z2755,(R Z5849 u112 112),Z2755,Z2755⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3639,Z7374,(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4460,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5177 u112 112),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2888,(R (R Z6475 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z511,Z3874,(R (R Z7676 u24 24) u88 88),Z511⟩,⟨(R u27 Z1403 27),(R Z4588 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2275 108) u112 112),Z5337,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u57 Z3118 57),(R (R Z6823 u24 24) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4146,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1544,Z4715,Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z5538,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,Z6983,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,(R (R Z7228 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R Z4344 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1853 108),(R Z5081 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2790,(R (R Z6054 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z298 u102 102),Z3692,(R Z7513 u82 82),(R Z298 u102 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4498,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2134,Z5205,Z2134,Z2134⟩,⟨(R u121 Z2933 121),Z6538,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z589 u44 44),Z3931,Z7745,(R Z589 u44 44)⟩,⟨Z1470,Z4620,Z1470,Z1470⟩,⟨Z2330,(R Z5366 u112 112),Z2330,Z2330⟩,⟨Z3173,Z6861,Z3173,Z3173⟩⟩,⟨⟨Z715,Z4178,Z715,Z715⟩,⟨(R u27 Z1566 27),(R Z4911 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2584,(R Z5598 u36 36),Z2584,Z2584⟩,⟨Z3279,Z7025,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7263,(R u1 Z42 1)⟩,⟨(R (R (R Z1041 u82 82) u88 88) u116 116),(R Z4384 u36 36),(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1899 101),Z5103,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2824,Z6256,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z392 72),Z3752,(R Z7555 u82 82),(R u72 Z392 72)⟩,⟨Z1356,Z4530,Z1356,Z1356⟩,⟨(R u108 Z2159 108),Z5253,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2952 57),(R Z6717 u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z624,Z4088,Z7806,Z624⟩,⟨Z1506,(R Z4652 u112 112),Z1506,Z1506⟩,⟨(R Z2380 u102 102),(R Z5401 u112 112),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3195,Z6911,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z753 80),(R Z4228 u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4939,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2644 u116 116),(R Z5688 u112 112),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3305,Z7065,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R Z7319 u82 82),(R u1 Z100 1)⟩,⟨Z1095,Z4424,Z1095,Z1095⟩,⟨(R u101 Z1985 101),(R Z5128 u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2855,(R (R Z6451 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z471,Z3823,(R (R Z7649 u24 24) u88 88),Z471⟩,⟨(R u91 Z1387 91),(R Z4560 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,Z5310,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6755,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z670,Z4118,Z670,Z670⟩,⟨Z1527,Z4680,Z1527,Z1527⟩,⟨Z2421,(R Z5444 u36 36),Z2421,Z2421⟩,⟨Z3211,(R Z6950 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4272,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4997,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 (R Z2672 u36 36) 52),(R Z5767 u36 36),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3331,Z7126,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,Z7183,(R u1 Z11 1)⟩,⟨Z909,Z4312,Z909,Z909⟩,⟨Z1799,Z5065,Z1799,Z1799⟩,⟨Z2766,Z5854,Z2766,Z2766⟩⟩,⟨⟨Z191,Z3645,Z7389,Z191⟩,⟨(R u21 Z1164 21),Z4468,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2058 u102 102) u112 112),Z5183,(R (R Z2058 u102 102) u112 112),(R (R Z2058 u102 102) u112 112)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z6484 u24 24) u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3880,(R (R Z7681 u24 24) u88 88),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),(R Z4596 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),(R Z5345 u112 112),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),(R (R Z6828 u24 24) u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z703,Z4154,Z703,Z703⟩,⟨Z1548,Z4720,Z1548,Z1548⟩,⟨(R u121 Z2529 121),(R Z5568 u112 112),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,Z6995,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3449,(R (R Z7233 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z985,Z4352,Z985,Z985⟩,⟨(R u108 Z1862 108),Z5085,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2800 u102 102),(R (R Z6122 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3708,(R Z7525 u82 82),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4506,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2141 u44 44),Z5227,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2939 121),Z6558,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z593,Z4054,Z7756,Z593⟩,⟨Z1489,Z4628,Z1489,Z1489⟩,⟨Z2341,(R Z5373 u36 36),Z2341,Z2341⟩,⟨Z3179,Z6891,Z3179,Z3179⟩⟩,⟨⟨Z724,Z4186,Z724,Z724⟩,⟨(R u91 Z1580 91),Z4919,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2591 u82 82) u116 116),(R Z5615 u36 36),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3283,Z7037,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,Z7278,(R u65 Z62 65)⟩,⟨(R u21 Z1047 21),(R Z4394 u112 112),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5110,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2831,(R (R (R Z6355 u24 24) u82 82) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z406,Z3762,(R (R Z7633 u24 24) u88 88),Z406⟩,⟨(R u27 Z1365 27),Z4538,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2163,(R Z5278 u112 112),Z2163,Z2163⟩,⟨(R u57 Z2956 57),Z6722,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z637,(R Z4096 u112 112),Z7816,Z637⟩,⟨Z1510,(R Z4659 u112 112),Z1510,Z1510⟩,⟨Z2386,Z5405,Z2386,Z2386⟩,⟨Z3199,(R (R Z6920 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z758 80),Z4246,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z4949,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u52 Z2649 52),Z5700,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨(R Z3313 u112 112),(R Z7090 u82 82),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R (R Z7335 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u21 Z1103 21),(R Z4432 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1995 101),Z5136,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2859,(R (R Z6458 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z478,Z3835,(R (R Z7654 u24 24) u88 88),Z478⟩,⟨(R u91 Z1391 91),(R Z4566 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2257 108),(R Z5317 u36 36),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6767 u24 24) u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z678,Z4126,Z678,Z678⟩,⟨Z1532,Z4688,Z1532,Z1532⟩,⟨(R Z2430 u112 112),(R Z5467 u36 36),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3234,(R Z6957 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4280,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5013 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5774 u36 36),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3341,Z7139,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R Z7204 u82 82),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z947 27),Z4324,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1814,Z5072,Z1814,Z1814⟩,⟨(R Z2776 u38 38),Z5871,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,Z3663,(R (R (R Z7503 u24 24) u82 82) u88 88),Z247⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4476 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5191,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),(R (R Z6489 u24 24) u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3885,Z7691,(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z4604,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),Z5349,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),Z6843,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z707,(R Z4162 u112 112),Z707,Z707⟩,⟨Z1552,Z4728,Z1552,Z1552⟩,⟨(R u52 Z2544 52),Z5587,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3271,Z7003,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7238,(R u65 Z34 65)⟩,⟨(R u52 Z999 52),Z4360,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1883 37),Z5090,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2805 u102 102),(R (R Z6186 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z326 u5 5),Z3722,(R Z7531 u82 82),(R Z326 u5 5)⟩,⟨Z1328,(R Z4514 u36 36),Z1328,Z1328⟩,⟨(R u108 Z2147 108),(R Z5240 u112 112),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2943 121),Z6572,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4060,Z7770,(R u80 Z603 80)⟩,⟨(R Z1498 u85 85),Z4636,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2350 u38 38),(R Z5378 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3183,Z6900,Z3183,Z3183⟩⟩,⟨⟨Z742,Z4196,Z742,Z742⟩,⟨(R u91 Z1590 91),Z4925,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2597 52),(R Z5636 u112 112),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3291,Z7043,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7285,(R u65 Z68 65)⟩,⟨(R u21 Z1055 21),Z4406,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1961 37),Z5116,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2839,(R Z6370 u82 82),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R (R Z7638 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R u91 Z1378 91),Z4544,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2194 u44 44),(R Z5293 u112 112),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2976 121),Z6731,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4104,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1514,(R Z4666 u112 112),Z1514,Z1514⟩,⟨Z2392,Z5417,Z2392,Z2392⟩,⟨Z3203,Z6924,Z3203,Z3203⟩⟩,⟨⟨Z768,Z4254,Z768,Z768⟩,⟨(R u80 Z1644 80),Z4983,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2656 52),(R Z5735 u112 112),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3317,(R (R Z7109 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R (R Z7341 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1113,(R Z4444 u112 112),Z1113,Z1113⟩,⟨(R u101 Z1999 101),(R Z5155 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u52 Z2864 52),(R (R Z6462 u24 24) u88 88),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z498,Z3859,(R (R Z7659 u24 24) u88 88),Z498⟩,⟨(R u27 Z1395 27),(R Z4574 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),Z5321,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3075 u44 44),(R Z6796 u82 82),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z688,Z4132,Z688,Z688⟩,⟨Z1536,Z4698,Z1536,Z1536⟩,⟨Z2437,(R Z5492 u112 112),Z2437,Z2437⟩,⟨Z3245,(R (R Z6973 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4288 u112 112),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5029 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),(R Z5780 u36 36),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3357,Z7147,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R Z7210 u82 82),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4334,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1846 108),Z5077,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2780,(R (R Z5984 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3670,(R (R (R Z7509 u24 24) u82 82) u88 88),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1200 u85 85),(R Z4486 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2109 121),(R Z5198 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2929 57),Z6494,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z579,Z3899,Z7735,Z579⟩,⟨Z1446,Z4612,Z1446,Z1446⟩,⟨(R u101 Z2320 101),Z5358,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,Z6851,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z711 80),Z4170,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1559 27),Z4905,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2556 52),(R Z5591 u112 112),(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3275,Z7011,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7251,(R u1 Z38 1)⟩,⟨(R (R Z1036 u82 82) u88 88),Z4368,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u101 Z1895 101),(R Z5095 u112 112),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2811,Z6226,Z2811,Z2811⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3746,(R Z7543 u82 82),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1345,Z4522,Z1345,Z1345⟩,⟨(R u108 Z2155 108),(R Z5248 u36 36),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2948 57),Z6684,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4078,Z7784,(R u108 (R u80 Z610 80) 108)⟩,⟨Z1502,Z4644,Z1502,Z1502⟩,⟨Z2374,Z5386,Z2374,Z2374⟩,⟨Z3188,Z6906,Z3188,Z3188⟩⟩,⟨⟨(R Z747 u16 16),(R Z4216 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1597 91),Z4932,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2636,(R Z5666 u36 36),Z2636,Z2636⟩,⟨Z3297,(R (R Z7056 u24 24) u88 88),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R Z7310 u82 82),(R u1 Z90 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4416,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1971 37),Z5123,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2845,(R Z6392 u82 82),Z2845,Z2845⟩⟩,⟨⟨Z455,Z3814,(R (R Z7643 u24 24) u88 88),Z455⟩,⟨(R u91 Z1382 91),Z4552,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2201 108),Z5298,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2980 121),Z6748,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z665,Z4110,Z665,Z665⟩,⟨Z1518,(R Z4672 u112 112),Z1518,Z1518⟩,⟨Z2404,Z5432,Z2404,Z2404⟩,⟨Z3207,Z6931,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4262,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1659,(R Z4992 u36 36),Z1659,Z1659⟩,⟨(R u52 Z2665 52),Z5749,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3323,(R (R Z7115 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7354,Z141⟩,⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z4452,(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨(R (R Z2032 u36 36) u38 38),Z5171,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u52 Z2871 52),(R (R Z6470 u24 24) u88 88),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z507,Z3864,(R (R Z7665 u24 24) u88 88),Z507⟩,⟨(R u27 Z1399 27),(R Z4580 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z5326,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R Z3100 u116 116),(R (R Z6818 u24 24) u88 88),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z692 u16 16),Z4138,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1540,Z4708,Z1540,Z1540⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5525 u112 112),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3257,(R (R Z6979 u24 24) u88 88),Z3257,Z3257⟩⟩,⟨⟨Z898,Z4296,Z898,Z898⟩,⟨(R Z1760 u102 102),(R Z5040 u112 112),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u101 Z2740 101),(R Z5840 u112 112),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3375,Z7166,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,Z7178,(R u1 Z7 1)⟩,⟨Z906,Z4306,Z906,Z906⟩,⟨(R Z1787 u36 36),Z5059,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2757,(R Z5850 u112 112),Z2757,Z2757⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3641,Z7375,(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1147 u82 82) u88 88),Z4462,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u72 Z2044 72),Z5178,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2893,(R (R Z6481 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z512,Z3875,(R (R Z7677 u24 24) u88 88),Z512⟩,⟨(R u27 Z1404 27),Z4590,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z5338,Z2276,Z2276⟩,⟨(R u57 Z3123 57),(R (R Z6824 u24 24) u88 88),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4148,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1545,Z4716,Z1545,Z1545⟩,⟨(R u121 Z2516 121),(R Z5545 u36 36),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,Z6986,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,(R (R Z7229 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4346,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1855 108),Z5082,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2792,(R (R Z6056 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z300,Z3694,(R Z7516 u82 82),Z300⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4500,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2135,Z5206,Z2135,Z2135⟩,⟨(R u121 Z2934 121),Z6545,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4050,Z7746,(R (R Z590 u16 16) u44 44)⟩,⟨Z1476,(R Z4622 u112 112),Z1476,Z1476⟩,⟨Z2332,Z5367,Z2332,Z2332⟩,⟨Z3174,Z6871,Z3174,Z3174⟩⟩,⟨⟨Z716,Z4180,Z716,Z716⟩,⟨(R u27 Z1570 27),Z4913,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u116 116),Z5606,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3280,Z7026,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z7266,(R u1 Z43 1)⟩,⟨(R u21 Z1043 21),Z4386,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1901 101),Z5104,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2827,Z6276,Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3756,(R Z7556 u82 82),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1357 u82 82),Z4532,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2160,Z5255,Z2160,Z2160⟩,⟨(R u57 Z2953 57),(R (R Z6719 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z628,Z4090,Z7809,Z628⟩,⟨Z1507,(R Z4654 u112 112),Z1507,Z1507⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z5402 u112 112),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3196,Z6915,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z754 80),Z4236,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1628 u24 24),Z4940,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2645 u116 116),Z5693,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3308,(R (R (R Z7083 u24 24) u82 82) u88 88),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R (R Z7332 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R u21 Z1100 21),Z4426,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1986 101),(R Z5131 u112 112),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2856,(R (R Z6452 u24 24) u88 88),Z2856,Z2856⟩⟩,⟨⟨Z472,Z3824,(R (R Z7650 u24 24) u88 88),Z472⟩,⟨(R u91 Z1388 91),(R (R Z4562 u36 36) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2251 108),Z5313,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6756,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,⟨Z1528,Z4682,Z1528,Z1528⟩,⟨Z2425,Z5452,Z2425,Z2425⟩,⟨Z3219,(R Z6951 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4274 u36 36),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4999,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 (R Z2673 u36 36) 52),(R (R Z5770 u36 36) u112 112),(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3333,Z7131,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,Z7186,(R u1 Z15 1)⟩,⟨Z936,Z4318,Z936,Z936⟩,⟨Z1801,(R Z5066 u112 112),Z1801,Z1801⟩,⟨Z2768,Z5860,Z2768,Z2768⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3649,Z7396,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,Z4470,Z1193,Z1193⟩,⟨(R u57 Z2067 57),Z5184,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2909 u88 88),(R (R Z6485 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R (R Z7685 u24 24) u88 88),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z4598,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),Z5346,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),Z6839,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z704,Z4156,Z704,Z704⟩,⟨Z1549,Z4722,Z1549,Z1549⟩,⟨(R u121 Z2532 121),Z5572,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,Z6998,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R (R Z7235 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z989,Z4354,Z989,Z989⟩,⟨(R Z1867 u116 116),Z5086,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2802 u102 102),(R (R Z6124 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3716,(R Z7526 u82 82),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4508,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2143 u44 44),Z5235,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2940 121),Z6562,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4055,Z7761,(R u108 Z595 108)⟩,⟨(R Z1494 u85 85),Z4630,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2342,(R (R Z5375 u36 36) u112 112),Z2342,Z2342⟩,⟨Z3180,Z6892,Z3180,Z3180⟩⟩,⟨⟨Z735,Z4188,Z735,Z735⟩,⟨(R u91 Z1584 91),Z4921,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u82 82),(R Z5625 u112 112),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3284,(R Z7039 u82 82),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,Z7280,(R u65 Z63 65)⟩,⟨(R u21 Z1049 21),(R Z4396 u112 112),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1958,Z5113,Z1958,Z1958⟩,⟨Z2833,(R (R (R Z6356 u24 24) u82 82) u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R (R Z7634 u24 24) u88 88),(R u1 Z411 1)⟩,⟨(R u27 Z1369 27),Z4539,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2168,(R Z5285 u112 112),Z2168,Z2168⟩,⟨(R u121 Z2973 121),Z6723,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4098,Z7840,(R Z639 u5 5)⟩,⟨Z1511,(R Z4660 u112 112),Z1511,Z1511⟩,⟨Z2388,Z5407,Z2388,Z2388⟩,⟨Z3200,Z6921,Z3200,Z3200⟩⟩,⟨⟨(R u80 Z759 80),Z4248,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1632 u16 16) u24 24),Z4975,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u52 Z2651 52),Z5705,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨(R Z3314 u112 112),(R Z7094 u82 82),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R (R Z7337 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u21 Z1104 21),Z4436,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1996 101),(R Z5148 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u52 Z2860 52),(R (R Z6459 u24 24) u88 88),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z481,Z3841,(R (R Z7655 u24 24) u88 88),Z481⟩,⟨(R u91 Z1392 91),(R Z4568 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2258 108),Z5318,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6769,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z679,Z4127,Z679,Z679⟩,⟨Z1533,Z4690,Z1533,Z1533⟩,⟨(R Z2431 u112 112),(R Z5471 u36 36),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3236,(R Z6958 u82 82),Z3236,Z3236⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4282,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1712,(R (R Z5014 u36 36) u112 112),Z1712,Z1712⟩,⟨(R u37 Z2712 37),(R Z5775 u36 36),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3351,Z7140,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z7205 u82 82),(R u65 Z19 65)⟩,⟨(R u27 Z951 27),Z4326,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1815,Z5073,Z1815,Z1815⟩,⟨(R Z2777 u38 38),Z5954,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3665,(R (R (R Z7504 u24 24) u82 82) u88 88),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4478,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5193,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2916 57),(R (R Z6490 u24 24) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z560,Z3886,Z7695,Z560⟩,⟨(R u91 Z1428 91),Z4606,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),(R Z5353 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),Z6845,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4163 u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,Z4730,Z1553,Z1553⟩,⟨(R u52 Z2552 52),(R Z5588 u36 36),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3272,Z7004,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7242,Z35⟩,⟨Z1003,Z4362,Z1003,Z1003⟩,⟨(R u37 Z1885 37),Z5091,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,(R (R Z6187 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u72 Z334 72),Z3724,(R Z7533 u82 82),(R u72 Z334 72)⟩,⟨Z1329,(R Z4516 u36 36),Z1329,Z1329⟩,⟨Z2148,Z5241,Z2148,Z2148⟩,⟨(R u121 Z2945 121),Z6606,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4062,Z7771,(R u108 (R u80 Z604 80) 108)⟩,⟨(R Z1499 u85 85),Z4638,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2351 u38 38),(R Z5379 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3184,Z6901,Z3184,Z3184⟩⟩,⟨⟨Z744,Z4198,Z744,Z744⟩,⟨(R u91 Z1591 91),(R Z4927 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2600 52),Z5644,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3292,Z7044,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,Z7290,(R u65 Z70 65)⟩,⟨(R u21 Z1057 21),Z4408,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1962 37),(R Z5117 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2840,(R Z6372 u82 82),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R (R Z7640 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),Z4546,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2195 u44 44),(R Z5294 u112 112),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2977 121),(R (R Z6736 u24 24) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4106,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1515,(R Z4667 u112 112),Z1515,Z1515⟩,⟨Z2395,Z5418,Z2395,Z2395⟩,⟨Z3204,Z6926,Z3204,Z3204⟩⟩,⟨⟨Z770,Z4255,Z770,Z770⟩,⟨(R u80 Z1648 80),(R Z4984 u112 112),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2658 52),(R Z5736 u112 112),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3319,(R (R Z7110 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R (R Z7342 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1114,Z4446,Z1114,Z1114⟩,⟨(R u101 Z2000 101),(R Z5165 u112 112),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u52 Z2865 52),(R (R Z6463 u24 24) u88 88),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z501,Z3860,(R (R Z7661 u24 24) u88 88),Z501⟩,⟨(R u27 Z1396 27),(R Z4575 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2265 108),Z5322,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3090 108),(R Z6798 u82 82),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z689,Z4134,Z689,Z689⟩,⟨Z1537,Z4700,Z1537,Z1537⟩,⟨Z2438,Z5495,Z2438,Z2438⟩,⟨Z3246,(R (R Z6974 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z887,Z4290,Z887,Z887⟩,⟨(R Z1737 u38 38),Z5034,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2732 101),(R Z5783 u36 36),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3359,Z7149,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R Z7213 u82 82),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4336,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1848,(R Z5078 u36 36),Z1848,Z1848⟩,⟨Z2781,Z5990,Z2781,Z2781⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3689,(R (R (R Z7510 u24 24) u82 82) u88 88),(R (R Z272 u5 5) u38 38)⟩,⟨Z1254,(R Z4488 u112 112),Z1254,Z1254⟩,⟨Z2112,(R Z5201 u112 112),Z2112,Z2112⟩,⟨(R u121 Z2930 121),Z6496,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z586 u16 16),Z3903,Z7738,(R Z586 u16 16)⟩,⟨Z1447,Z4614,Z1447,Z1447⟩,⟨(R u101 Z2322 101),Z5360,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3161,Z6855,Z3161,Z3161⟩⟩,⟨⟨(R u80 Z712 80),Z4172,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1560 27),Z4907,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2557 52),Z5593,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3276,Z7014,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7254,(R u1 Z39 1)⟩,⟨(R (R (R Z1037 u82 82) u88 88) u116 116),Z4374,(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1896 101),Z5098,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2813,(R (R Z6246 u24 24) u88 88),Z2813,Z2813⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3747,(R Z7544 u82 82),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1352,Z4524,Z1352,Z1352⟩,⟨(R u108 Z2156 108),Z5249,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2949 57),Z6686,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,Z4080,Z7789,Z618⟩,⟨Z1503,Z4646,Z1503,Z1503⟩,⟨(R (R Z2376 u102 102) u112 112),Z5388,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3192,Z6907,Z3192,Z3192⟩⟩,⟨⟨(R Z749 u16 16),Z4220,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1598 91),Z4934,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R Z5669 u36 36),Z2639,Z2639⟩,⟨Z3299,Z7057,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R Z7312 u82 82),(R u1 Z91 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4418,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z5124,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,(R Z6396 u82 82),Z2850,Z2850⟩⟩,⟨⟨Z459,Z3816,(R (R Z7644 u24 24) u88 88),Z459⟩,⟨(R u91 Z1383 91),(R Z4554 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),Z5300,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2981 121),(R Z6750 u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z666,Z4112,Z666,Z666⟩,⟨Z1519,Z4674,Z1519,Z1519⟩,⟨Z2406,(R Z5433 u36 36),Z2406,Z2406⟩,⟨Z3208,(R (R (R Z6947 u24 24) u82 82) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z806 80),Z4264,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4993,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 (R Z2668 u36 36) 52),Z5751,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3325,(R (R Z7116 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3633,Z7361,(R Z162 u8 8)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),Z4454,(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5173 u112 112),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2873,(R (R Z6471 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨Z508,Z3866,(R (R Z7666 u24 24) u88 88),Z508⟩,⟨(R u27 Z1400 27),(R Z4582 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2272 108) u112 112),Z5327,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3105,(R (R Z6819 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z694 u16 16),Z4140,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1541,Z4710,Z1541,Z1541⟩,⟨(R (R Z2458 u16 16) u44 44),Z5526,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3258,(R (R Z6980 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨Z901,Z4298,Z901,Z901⟩,⟨(R Z1761 u102 102),Z5042,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2748 u85 85),(R Z5844 u112 112),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3376,Z7170,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42477 ok42477)
