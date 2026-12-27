import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s37419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 8781532981377116962864) (lf 57349)) (node (lf 15704998062) (lf 954848892573876252) (lf 15704998062) (lf 15704998062)) (node (lf 6375989263) (lf 9150611991234194735176) (lf 6375989263) (lf 6375989263)) (node (lf 140203773485231) (lf 8191345235418162102280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1515671) (lf 131954818285640) (lf 1515671) (lf 1515671)) (node (lf 16711852185) (lf 1112510063635562508) (lf 16711852185) (lf 16711852185)) (node (lf 2023655) (lf 8191246158425383026700) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9150485866255372320796) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 990890334647713818) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 122052099571726) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756950164884652056) (lf 1135014321366990912) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412670170696942895236) (lf 1116994970222805036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 8707493781512778776584) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293453) (lf 130857722298476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3260753) (lf 8707755023276515573828) (lf 1089541)) (node (lf 16040452263) (lf 1144001176435408926) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1080987070233313366) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731837104) (lf 76971182768140) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9961593105863866925062) (lf 107214867136570) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8120639541) (lf 1026943870007279712) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 108863664209934) (lf 6376087579) (lf 6376087579)) (node (lf 8255266875) (lf 8781713105571002810380) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129237069837) (lf 1116999921246863400) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325087) (lf 1080956280149180446) (lf 12819325087) (lf 12819325087)) (node (lf 53332555735073) (lf 1153057305031344160) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808577) (lf 10335420442) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863938193) (lf 1144024264971190339) (lf 123705863938193) (lf 123705863938193)) (node (lf 1646665) (lf 131956696973356) (lf 1646665) (lf 1646665)) (node (lf 7315742819) (lf 96766150443016) (lf 7315742819) (lf 7315742819)) (node (lf 3326235) (lf 8781541976481743814682) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764852231) (lf 3162463) (lf 999907975236288582) (lf 4764852231)) (node (lf 132504104607919) (lf 117657408553004) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364932) (lf 1144050660901109880) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056419) (lf 140746884644876) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 878294296514854936) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 131951596240920) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 11811577904) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 891797393312530446) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18144022454287) (lf 1144021519413788718) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575585) (lf 954855485616783400) (lf 12953575585) (lf 12953575585)) (node (lf 1859683) (lf 999906881429028932) (lf 1859683) (lf 1859683)) (node (lf 141304224751857) (lf 108863462883376) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12080971908) (lf 1144031966183538774) (lf 12080971908) (lf 12080971908)) (node (lf 110514207752328) (lf 1080973873811882036) (lf 110514207752328) (lf 110514207752328)) (node (lf 68726792478765) (lf 9445426594857286320136) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457327) (lf 8191147090228696973344) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 1071977664975962192) (lf 84122371432583)) (node (lf 1482931) (lf 963872584503050298) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 1062947927477813256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 9445453618654073847820) (lf 16980582645) (lf 16980582645))) (node (node (lf 7895918115861830975622) (lf 878304192388087836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845856923) (lf 9371702679952213475356) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976408625308) (lf 15838576691) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050861) (lf 999895880608120846) (lf 17249050861) (lf 17249050861))) (node (node (lf 999887088878043286) (lf 1008913531397734458) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 680003) (lf 1080980470076440616) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 140754065293392) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 122059079008326) (lf 3162371) (lf 3162371))) (node (node (lf 2751782921) (lf 1135033563021803622) (lf 2751782921) (lf 2751782921)) (node (lf 14832738501) (lf 1135039060378615872) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413930598604) (lf 7305793433487435923464) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3391803) (lf 990879885126402080) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3227975) (lf 8781541988576371720240) (lf 90119)) (node (lf 26941189316623) (lf 1116978479159509020) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845519) (lf 9371981927318366765128) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 8707863076682223829000) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 1466519) (lf 1008922874427998292) (lf 1466519) (lf 1466519)) (node (lf 16711753881) (lf 1071955127001006092) (lf 16711753881) (lf 16711753881)) (node (lf 8658034745) (lf 990868890010124300) (lf 8658034745) (lf 8658034745))) (node (node (lf 85232590957988797898440714) (lf 1116999920575774750) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8523358271) (lf 8412724189696705167388) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194654) (lf 792721498770374688) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578824383) (lf 1062970465587003406) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88521357631633) (lf 1008916274136809483) (lf 88521357631633) (lf 88521357631633)) (node (lf 98531217821735768226848834) (lf 1135012667535654956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016393) (lf 693629111150690312) (lf 8121016393) (lf 8121016393)) (node (lf 3244303) (lf 792718202181648410) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 999906875724660804) (lf 9463472261)) (node (lf 26941189365801) (lf 900812294115098664) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327672045637) (lf 1144046261780856928) (lf 64327672045637) (lf 64327672045637)) (node (lf 958547) (lf 1071933684510212108) (lf 958547) (lf 958547))) (node (node (lf 97316510998665) (lf 117660831580246) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825541145) (lf 1144037460319125600) (lf 3825541145) (lf 3825541145)) (node (lf 14832853147) (lf 122057803939854) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 10737680398) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805813403) (lf 126456924258348) (lf 10805813403) (lf 10805813403)) (node (lf 17114325151) (lf 1144001175226777630) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450596896) (lf 999895880608145456) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926889394241) (lf 130852219371546) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123708011454617) (lf 1026937276360065108) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436416071) (lf 139654083887148) (lf 5436416071) (lf 5436416071)) (node (lf 16040960235) (lf 120955406614536) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 1062934181703188506) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 8191345269503022563398) (lf 11208302727)) (node (lf 132503030800529) (lf 136349106503724) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104422856248672278) (lf 98415417606152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056518695862450) (lf 693631313797922828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910023) (lf 954870333587488792) (lf 1677910023) (lf 1677910023)) (node (lf 1414197357364863026) (lf 9371846792941266337816) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 12839492374438441861204) (lf 13288128563) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14020088513050675347548) (lf 882793492458504206) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52229017165839) (lf 963877534721294388) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526449) (lf 1080959579355201576) (lf 12953526449) (lf 12953526449)) (node (lf 15772459235) (lf 1153057307447263300) (lf 15772459235) (lf 15772459235)) (node (lf 141304224686273) (lf 129754184122416) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15302295684) (lf 131956428505155) (lf 15302295684) (lf 15302295684)) (node (lf 12175328519692063621130) (lf 1080987068354265146) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399517228) (lf 720650712538939400) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3309873) (lf 882793493264105504) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110511187370119) (lf 3539315) (lf 1071986461069115472) (lf 110511187370119)) (node (lf 1515701) (lf 131953878761530) (lf 1515701) (lf 1515701)) (node (lf 14430150809) (lf 135799081385996) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 8117360102938608271372) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261038684137005078) (lf 963877533110681628) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12550840477) (lf 1134992876326191132) (lf 12550840477) (lf 12550840477)) (node (lf 69825498701855) (lf 15972810803) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549853) (lf 107757508788238) (lf 16980549853) (lf 16980549853))) (node (node (lf 999903581552459926) (lf 1135014320964337722) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 1080989266169593896) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1112518865231642718) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 14764703824) (lf 3416479) (lf 3416479))) (node (node (lf 11879653543) (lf 139654084452478) (lf 11879653543) (lf 11879653543)) (node (lf 14832738445) (lf 9372081002112122585152) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 9445615746041636225032) (lf 69826438291503) (lf 69826438291503)) (node (lf 3522875) (lf 8191345248612301635616) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 8191345257408394657840) (lf 77978150488493595035746308)) (node (lf 11142112670088899641358) (lf 86871082631198) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 184724396580942) (lf 9372062992111659581512) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 9445795890026731372552) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1206988891270258698) (lf 3506559) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1368215) (lf 1135023663994601556) (lf 1368215) (lf 1368215)) (node (lf 1117010369560772760) (lf 417806) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17249018041) (lf 1152998479011381260) (lf 17249018041) (lf 17249018041))) (node (node (lf 837756402579759250) (lf 878307491728326696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228243487) (lf 1080990364875931676) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 98417028759584) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 1153043558988234766) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 106113677910169) (lf 1035937878545055816) (lf 106113677910169) (lf 106113677910169)) (node (lf 127007486189767) (lf 1135017065582231596) (lf 127007486189767) (lf 127007486189767)) (node (lf 8120999977) (lf 891787497707782152) (lf 8120999977) (lf 8120999977)) (node (lf 3375385) (lf 882790194729222170) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 8191345268403510935620) (lf 13221601413)) (node (lf 1369121227842879528) (lf 131952670801960) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1531287651155091524) (lf 1080990369707769956) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2056437) (lf 96766418878476) (lf 2056437) (lf 2056437))) (node (node (lf 96766755176584) (lf 16107307019) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416622761) (lf 1135033559599251558) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 135805658841102) (lf 14698569883) (lf 14698569883)) (node (lf 16846119099) (lf 655374) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345243) (lf 878307492130979886) (lf 14832345243) (lf 14832345243)) (node (lf 70922862469153) (lf 1080980469405351966) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248821471) (lf 891820483057057843) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002337) (lf 108862389141536) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8265006124671624773784) (lf 1135023667417153620) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 44535120437257) (lf 1080966176827719726) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943843) (lf 140746616209416) (lf 16040943843) (lf 16040943843)) (node (lf 3211553) (lf 9445723842328297963546) (lf 3211553) (lf 3211553)))) (node (node (node (lf 891803995751907463) (lf 3539307) (lf 8707863110767084290118) (lf 891803995751907463)) (node (lf 1080961229026295952) (lf 864786795630952494) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134471) (lf 806229004821676040) (lf 14430134471) (lf 14430134471)) (node (lf 8121131093) (lf 8781343810401557757964) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671562903) (lf 1035935126880305176) (lf 10671562903) (lf 10671562903)) (node (lf 12819325083) (lf 6862945485923151052828) (lf 12819325083) (lf 12819325083)) (node (lf 12839492374438441811996) (lf 1466448) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249050875) (lf 999887084514967566) (lf 17249050875) (lf 17249050875))) (node (node (lf 88521357615255) (lf 131954483036212) (lf 88521357615255) (lf 88521357615255)) (node (lf 17248559281) (lf 1080969474959999016) (lf 17248559281) (lf 17248559281)) (node (lf 6778806341) (lf 999907980940656710) (lf 6778806341) (lf 6778806341)) (node (lf 141303956119745) (lf 13153992772) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 6912598055) (lf 1144037463741677664) (lf 6912598055) (lf 6912598055)) (node (lf 1925325) (lf 1080973874617188416) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 8781370829800298774536) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522869) (lf 8781532972581023940640) (lf 3522869) (lf 3522869)))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 8781650099156684619868) (lf 110511187435657)) (node (lf 516119) (lf 1008911879311720512) (lf 516119) (lf 516119)) (node (lf 16711868617) (lf 882803942651101196) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 7305793435686459179020) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954929289) (lf 131954482839580) (lf 88520954929289) (lf 88520954929289)) (node (lf 16980123829) (lf 1080959578549895196) (lf 16980123829) (lf 16980123829)) (node (lf 105785658228184424664186958) (lf 792718200235491354) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023726687) (lf 1153029265336860686) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53328528793629) (lf 954870336271843392) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953940565910847266882) (lf 1117024660258488360) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449927719) (lf 76974940848136) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 17180917840) (lf 3178761) (lf 3178761))) (node (node (lf 11879653513) (lf 131951597060120) (lf 11879653513) (lf 11879653513)) (node (lf 5436465223) (lf 1080981571735568456) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 8707754990291166740488) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3440961) (lf 8781650066171335786528) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 8781650074967428808752) (lf 1204359)) (node (lf 12819243183) (lf 1008893187614048286) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1080990368634028116) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347121) (lf 720652908340822028) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 112160656195725) (lf 107212988088350) (lf 112160656195725) (lf 112160656195725)) (node (lf 1515577) (lf 131955757809750) (lf 1515577) (lf 1515577)) (node (lf 6376104027) (lf 135801497583630) (lf 6376104027) (lf 6376104027)) (node (lf 8389615723) (lf 9445723834631716569100) (lf 8389615723) (lf 8389615723))) (node (node (lf 981886983952621714) (lf 1008913530189774888) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575599) (lf 1144046257217454108) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 1112511164489383968) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841401) (lf 87971265249306) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521223381137) (lf 1117002671837872200) (lf 88521223381137) (lf 88521223381137)) (node (lf 7896134315035445444742) (lf 1117009263874179116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361843396739112) (lf 1071931485486956552) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3522841) (lf 9445615755937240875034) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543577607) (lf 3178845) (lf 8707863109667572662340) (lf 1543577607)) (node (lf 106114751783081) (lf 102264245534764) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804037) (lf 1117024664419237990) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 120955675049996) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 138551552508028) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 1135043455203901560) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057755) (lf 12013748250) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889607261) (lf 15972810766) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 14832345229) (lf 1026927929101942830) (lf 14832345229) (lf 14832345229)) (node (lf 11806492703664705503264) (lf 9371954882630858309662) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15101304993) (lf 135802840023108) (lf 15101304993) (lf 15101304993)) (node (lf 141304358969537) (lf 129753110380576) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12148088965) (lf 1035945575126450262) (lf 12148088965) (lf 12148088965)) (node (lf 13490512069) (lf 1080980470479093806) (lf 13490512069) (lf 13490512069)) (node (lf 2056427) (lf 8117261021547782684680) (lf 2056427) (lf 2056427)) (node (lf 3375405) (lf 7231916398394055458848) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143286557491204) (lf 3309933) (lf 9445795924111591833670) (lf 9740205143286557491204)) (node (lf 434227) (lf 900818891184865332) (lf 434227) (lf 434227)) (node (lf 14430036119) (lf 891811141637423112) (lf 14430036119) (lf 14430036119)) (node (lf 8389566517) (lf 8117288045344570212364) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 1144021517937393688) (lf 14429642899) (lf 14429642899)) (node (lf 16845856923) (lf 8486258964412544385052) (lf 16845856923) (lf 16845856923)) (node (lf 8265136760400524181660) (lf 14765416540) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719085) (lf 882802288551657486) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122608365609119) (lf 878307492936286266) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197630113) (lf 8486403086197690269736) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497681093) (lf 1153057307581481030) (lf 130307497681093) (lf 130307497681093)) (node (lf 9482770506747171569856) (lf 130855037943876) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15503581351) (lf 1135032463510175844) (lf 15503581351) (lf 15503581351)) (node (lf 1794243) (lf 9150593972437638709312) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167116) (lf 792708306576998408) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473719) (lf 8191246169420499304480) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7379382255801213173892) (lf 3539321) (lf 9445795937305731367006) (lf 7379382255801213173892)) (node (lf 93696104730989123072213014) (lf 1144019868133081152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950549) (lf 1112497969007476748) (lf 16711950549) (lf 16711950549)) (node (lf 974951) (lf 8781532961585907662860) (lf 974951) (lf 974951))) (node (node (lf 10805780617) (lf 878307491057238046) (lf 10805780617) (lf 10805780617)) (node (lf 138551351525556) (lf 9150422815860589019164) (lf 138551351525556) (lf 138551351525556)) (node (lf 123710025195735) (lf 891811142845382682) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711704186634616894) (lf 1062958370958917646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 35736342732825) (lf 1035935129564659776) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 9372080988917983051816) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 7305541231908302716936) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178765) (lf 140752253354076) (lf 3178765) (lf 3178765))) (node (node (lf 1523886) (lf 783712106733486108) (lf 1523886) (lf 1523886)) (node (lf 6375989319) (lf 9298167929425630068808) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735759) (lf 999873890375827464) (lf 140203907735759) (lf 140203907735759)) (node (lf 3178821) (lf 882802289357127728) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 891809488611885104) (lf 90117)) (node (lf 59926672416781) (lf 1008892088102420508) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 9371972920119112007752) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 8707854069482969071624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 2023609) (lf 1117002668415320136) (lf 2023609) (lf 2023609)) (node (lf 16711950537) (lf 999897532962947084) (lf 16711950537) (lf 16711950537)) (node (lf 2023639) (lf 8707754992490189996044) (lf 2023639) (lf 2023639))) (node (node (lf 32437673631771) (lf 1026927928028200990) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 9298059818845317169180) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 1112510064575086618) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887615) (lf 129749620490254) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516225564) (lf 1144021520621748288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670172895966150788) (lf 1144016568389681196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121016421) (lf 8781280757807751200776) (lf 8121016421) (lf 8121016421)) (node (lf 3326221) (lf 140753327095916) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3293521) (lf 8781541999571487998020) (lf 872488965)) (node (lf 16040583343) (lf 92368640770088) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 9150621006130030886998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541424) (lf 990868890009583628) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 9961593105864873598986) (lf 107215269789760) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362543145) (lf 131956428898400) (lf 4362543145) (lf 4362543145)) (node (lf 14967087323) (lf 135802974158862) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 9445795892225754628108) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521677) (lf 1135014319756378152) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325179) (lf 954849988058644510) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313249) (lf 990888681219186736) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023611969) (lf 120956614574106) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454621) (lf 1144024269602144328) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453701) (lf 131956831207468) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 107761266884616) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 9445624763136495632410) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3211615) (lf 1062958370958999622) (lf 4764917767)) (node (lf 132503030849681) (lf 123154966773804) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 1144052859924365436) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 6493947545257412608012) (lf 2056403) (lf 2056403))) (node (node (lf 945853788618670227) (lf 878304192119652376) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9150449853405299277976) (lf 1080959578281459736) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555767837) (lf 12013928496) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227619436) (lf 84667764260878) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 34636831121435) (lf 878307492533633076) (lf 34636831121435) (lf 34636831121435)) (node (lf 17248559295) (lf 131952669982760) (lf 17248559295) (lf 17248559295)) (node (lf 6913040483) (lf 1112511166905303108) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751841) (lf 11811815472) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15302295720) (lf 1026943873429831776) (lf 15302295720) (lf 15302295720)) (node (lf 745551) (lf 9371846808334429126708) (lf 745551) (lf 745551)) (node (lf 68726792429613) (lf 6493974564656153624584) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506479) (lf 8707655924293503942688) (lf 3506479) (lf 3506479)))) (node (node (node (lf 92918464454791) (lf 3359091) (lf 1153042459476590672) (lf 92918464454791)) (node (lf 1532083) (lf 1008908580776837178) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 1112518859460280328) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 7231916387398939181068) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 878307490923020316) (lf 1253401) (lf 1253401)) (node (lf 12953542837) (lf 837755296490553372) (lf 12953542837) (lf 12953542837)) (node (lf 1826911) (lf 15839158380) (lf 1826911) (lf 1826911)) (node (lf 17249050845) (lf 1062946276330831886) (lf 17249050845) (lf 17249050845))) (node (node (lf 8191210140627843104918) (lf 1026927929907249210) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 811075) (lf 1080987067146305576) (lf 811075) (lf 811075)) (node (lf 15906676933) (lf 1112511168515915868) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 129755660517446) (lf 3227907) (lf 3227907))) (node (node (lf 3825606697) (lf 1144040762276560998) (lf 3825606697) (lf 3825606697)) (node (lf 15906480325) (lf 1144046259633373248) (lf 15906480325) (lf 15906480325)) (node (lf 1135039063399366860) (lf 882780299124572168) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3440955) (lf 999887084515360800) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 990888681219424304) (lf 155655)) (node (lf 34637904994319) (lf 1134992877669023772) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513262256791076936) (lf 1117024662405972040) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8855513644349823500462) (lf 8781650052977196253192) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957888517) (lf 3383707) (lf 24740957888517) (lf 24740957888517)) (node (lf 1564839) (lf 1026937272937513044) (lf 1564839) (lf 1564839)) (node (lf 1117015867253227720) (lf 1112519959240359948) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 13872528070710259515448) (lf 999876089399083020) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102815008792731) (lf 1135014319085289502) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 1080987066340999196) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161129118) (lf 792721503333777440) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140203773386943) (lf 1071977664975962126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677910173) (lf 1008916274136809539) (lf 106113677910173) (lf 106113677910173)) (node (lf 98530627489893313900199942) (lf 1144019866924613676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016361) (lf 720650709317566472) (lf 8121016361) (lf 8121016361)) (node (lf 3260687) (lf 8117360110635189665818) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122437) (lf 3424597) (lf 1062957271447371844) (lf 1122437)) (node (lf 35737416622125) (lf 954855489643642920) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879364) (lf 9298276029010826690656) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007699) (lf 1152998479010840588) (lf 1007699) (lf 1007699))) (node (node (lf 97317584773261) (lf 123158389719136) (lf 97317584773261) (lf 97317584773261)) (node (lf 8120639529) (lf 1117018061578109028) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 135804584968206) (lf 14967070931) (lf 14967070931)) (node (lf 17114816747) (lf 11811553294) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506840682651) (lf 16106676268) (lf 121506840682651) (lf 121506840682651)) (node (lf 9371810785588751483038) (lf 8264979101420431556638) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321437) (lf 1112511165563125808) (lf 15101321437) (lf 15101321437)) (node (lf 70926620958785) (lf 140747824168986) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123708011454609) (lf 1035944475614822484) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453641) (lf 1135043453861691436) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726115) (lf 122054918258696) (lf 15906726115) (lf 15906726115)) (node (lf 3490079) (lf 1153006175592775706) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8707854103567829532742) (lf 13355786375)) (node (lf 132504104607889) (lf 138548129792044) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104419007622332438) (lf 9127223304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 8117261023746805940236) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 963877532842246168) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 1080987066072563736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839366271999406669852) (lf 13289021510) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14020102025498824900700) (lf 891800691847462926) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 52228882915343) (lf 1008913530995081268) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526433) (lf 1080962877890134056) (lf 12953526433) (lf 12953526433)) (node (lf 15772475619) (lf 108863664291910) (lf 15772475619) (lf 15772475619)) (node (lf 141304224555201) (lf 130853695766576) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1368103) (lf 131956429316192) (lf 1368103) (lf 1368103)) (node (lf 1695949) (lf 1080990366889197626) (lf 1695949) (lf 1695949)) (node (lf 1639378441399468076) (lf 8117288043145546956808) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3375413) (lf 8117450185926272122912) (lf 3375413) (lf 3375413)))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 1153051255569743952) (lf 84122371432581)) (node (lf 2007221) (lf 1116994971833925690) (lf 2007221) (lf 2007221)) (node (lf 15101255881) (lf 12013633548) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 8191147079233580695564) (lf 16980549845) (lf 16980549845))) (node (node (lf 1261038683667218440) (lf 1008913529384468508) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16980074677) (lf 1144000075715149852) (lf 16980074677) (lf 16980074677)) (node (lf 69825364451415) (lf 16577839214) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980484317) (lf 990899676335603726) (lf 16980484317) (lf 16980484317))) (node (node (lf 1318945) (lf 1144021520219095098) (lf 1318945) (lf 1318945)) (node (lf 1859779) (lf 9150611973642008690728) (lf 1859779) (lf 1859779)) (node (lf 7449927779) (lf 1153057309192093790) (lf 7449927779) (lf 7449927779)) (node (lf 3514795) (lf 14898937936) (lf 3514795) (lf 3514795))) (node (node (lf 11342766217) (lf 1135043458626453624) (lf 11342766217) (lf 11342766217)) (node (lf 15906480269) (lf 1080980472223924296) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538450182222) (lf 891787498379329544) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3350935) (lf 8707854082677108604960) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 8707854091473201627184) (lf 1106053)) (node (lf 11142328850567662002214) (lf 837756401773658142) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580936) (lf 9372081006510169096264) (lf 184724396580936) (lf 184724396580936)) (node (lf 141303419363565) (lf 9445804897225986129928) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85771571798148) (lf 3539327) (lf 85771571798148) (lf 85771571798148)) (node (lf 2023591) (lf 1144030863249358932) (lf 2023591) (lf 2023591)) (node (lf 1117015867253129368) (lf 974862) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1153058410315284664) (lf 8191345237617185357836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981871590655615122) (lf 900827139132686376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 9150620974244193681436) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051153) (lf 87968916832288) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881518900173848766) (lf 1071986461069115406) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 106113677910161) (lf 131954817695755) (lf 106113677910161) (lf 106113677910161)) (node (lf 127008023060679) (lf 1144024264971190316) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778593321) (lf 990866690986328072) (lf 6778593321) (lf 6778593321)) (node (lf 3408153) (lf 8117450182627737239578) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1613957) (lf 3424599) (lf 8707854102468317904964) (lf 1613957)) (node (lf 1369129474381430828) (lf 1116985076229275688) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832804051) (lf 9150621013826612281444) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 107761535320076) (lf 2007267) (lf 2007267))) (node (node (lf 96767761850508) (lf 16107307075) (lf 96767761850508) (lf 96767761850508)) (node (lf 12416622745) (lf 136355549151352) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 140749501890574) (lf 16846119067) (lf 16846119067)) (node (lf 9372081034554964132026) (lf 14764703758) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10805813389) (lf 900827139535339566) (lf 10805813389) (lf 10805813389)) (node (lf 11806208975238511067168) (lf 1080987066475216926) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101321377) (lf 891820490371940420) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002305) (lf 10738073632) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8265006124671624773776) (lf 1144030866671910996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899512329) (lf 1080969475362652206) (lf 4899512329) (lf 4899512329)) (node (lf 16846282987) (lf 5903651732698609958920) (lf 16846282987) (lf 16846282987)) (node (lf 3277089) (lf 8707863086577828479002) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3178861) (lf 8781650087062056714310) (lf 1122313)) (node (lf 1080969475564880016) (lf 900815592649981998) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134423) (lf 1112477078017802248) (lf 14430134423) (lf 14430134423)) (node (lf 8121131061) (lf 9445426597056309575692) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893319) (lf 131954482806808) (lf 10268893319) (lf 10268893319)) (node (lf 16845889723) (lf 7084306414808068325404) (lf 16845889723) (lf 16845889723)) (node (lf 139103053717661) (lf 974928) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 1062937480237678606) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014166282395) (lf 1116999922052169780) (lf 105014166282395) (lf 105014166282395)) (node (lf 17248559265) (lf 9150449844055423057960) (lf 17248559265) (lf 17248559265)) (node (lf 7852630117) (lf 1112511167039520838) (lf 7852630117) (lf 7852630117)) (node (lf 141303419248833) (lf 120959433146436) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745435815) (lf 1035953271707844708) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 9150485886046581620800) (lf 1695939) (lf 1695939)) (node (lf 132507057823949) (lf 9445453616455050592264) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359031) (lf 9445615759235775758368) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 9445732885811436437596) (lf 110512261177481)) (node (lf 974911) (lf 131954281414720) (lf 974911) (lf 974911)) (node (lf 14430052505) (lf 1112496869495832588) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 882782498147827724) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780631) (lf 1116999920441557020) (lf 10805780631) (lf 10805780631)) (node (lf 16980123805) (lf 9150368772665060474908) (lf 16980123805) (lf 16980123805)) (node (lf 105784551419033653416149022) (lf 1112485875318915098) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 69826438225983) (lf 108857020432398) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 35736342749209) (lf 963877535526600768) (lf 35736342749209) (lf 35736342749209)) (node (lf 11953868501719538221060) (lf 1135039058768003112) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6912794663) (lf 5682227753418909384712) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 122060555403356) (lf 3211529) (lf 3211529))) (node (node (lf 12416524425) (lf 711654512695427100) (lf 12416524425) (lf 12416524425)) (node (lf 6376005711) (lf 9371909869724328706120) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735787) (lf 8781541966586139164680) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506497) (lf 9445732852826087604256) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 891820483728162884) (lf 1597575)) (node (lf 16040468655) (lf 131951999713310) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1117024663211278420) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541484) (lf 792710503452491788) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 112160656171140) (lf 107213659177000) (lf 112160656171140) (lf 112160656171140)) (node (lf 4362543157) (lf 1117010364996714582) (lf 4362543157) (lf 4362543157)) (node (lf 6241869907) (lf 107756703342606) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 8707863078881247084556) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 1026927928699289640) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 9298275991627431346204) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 1062937480237834272) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841377) (lf 96767358402586) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 106113677893785) (lf 1135017065582231619) (lf 106113677893785) (lf 106113677893785)) (node (lf 8486430125394151096454) (lf 1144030862041055276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843262521384) (lf 1152996279987585032) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3162395) (lf 891797393983979546) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2617319431) (lf 3195229) (lf 8781650085962545086532) (lf 2617319431)) (node (lf 97318524493969) (lf 105562780467244) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443482325) (lf 1135039062928752742) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 122055186694156) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 139651064135806) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 1144050654458658936) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 16577151002) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 17180917774) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990879889489084556) (lf 131954482987054) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788228421268019740704) (lf 1117024659587399710) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345474209) (lf 990899676335603763) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358904033) (lf 130852622024736) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15369412777) (lf 131955758227542) (lf 15369412777) (lf 15369412777)) (node (lf 110514274869385) (lf 1080987067548958766) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 8191047997842755108872) (lf 1941613) (lf 1941613)) (node (lf 3440941) (lf 7305703374689027883040) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205152082650513412) (lf 3342701) (lf 9445804931310846591046) (lf 9740205152082650513412)) (node (lf 483379) (lf 131953476108340) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 98415418146824) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 8191075021639542636556) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 878288799225069596) (lf 10671546503) (lf 10671546503)) (node (lf 12819325083) (lf 1080956280014962716) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344028) (lf 16577691740) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 891809487940616206) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218076311) (lf 900827140340645946) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445602264933327044768) (lf 1080973873006575656) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906676963) (lf 120958292295760) (lf 15906676963) (lf 15906676963)) (node (lf 9482770506746634698944) (lf 140750642741316) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 15503515783) (lf 1144039662764933220) (lf 15503515783) (lf 15503515783)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315)) (node (lf 1135039063399416036) (lf 8117360100739585015816) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506487) (lf 8707755003485306273824) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 9445804944504986124382) (lf 7379454313395251101828)) (node (lf 1515699) (lf 963880281084444744) (lf 1515699) (lf 1515699)) (node (lf 15101239449) (lf 98415686582284) (lf 15101239449) (lf 15101239449)) (node (lf 974935) (lf 9445615748240659480588) (lf 974935) (lf 974935))) (node (node (lf 12416458905) (lf 900827138461597726) (lf 12416458905) (lf 12416458905)) (node (lf 138551351525532) (lf 7379562406379015110684) (lf 138551351525532) (lf 138551351525532)) (node (lf 140202833862875) (lf 1112497969947000858) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711701987074490430) (lf 1071965570347876366) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 53328528777241) (lf 131954280783936) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172896167502018) (lf 131953475354668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 630578719991365640) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195149) (lf 129757271130206) (lf 3195149) (lf 3195149))) (node (node (lf 1917102) (lf 837755302262030364) (lf 1917102) (lf 1917102)) (node (lf 7449731143) (lf 9371954905720602493000) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 1062924286098538504) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195205) (lf 8117450194722365145136) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 8117459201921619902512) (lf 155653)) (node (lf 164933992316973) (lf 1026906486611935260) (lf 164933992316973) (lf 164933992316973)) (node (lf 14966972615) (lf 1080990367828721736) (lf 14966972615) (lf 14966972615)) (node (lf 140203773255855) (lf 8781641045777941495816) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 122891) (lf 3441021) (lf 122891) (lf 122891)) (node (lf 1564851) (lf 1135017066924834888) (lf 1564851) (lf 1564851)) (node (lf 15101141145) (lf 1112511163147206668) (lf 15101141145) (lf 15101141145)) (node (lf 2039929) (lf 8781541968785162420236) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 1035935127282958366) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592303) (lf 9371846795140289593372) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194702) (lf 1112511164086730778) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358756543) (lf 140746078945294) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516209176) (lf 954873085252239432) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630279) (lf 131954280759340) (lf 1630279) (lf 1630279)) (node (lf 6913040457) (lf 9445363544462503018504) (lf 6913040457) (lf 6913040457)) (node (lf 3162383) (lf 7231916395095520575514) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 9445624786226239815748) (lf 4630585349)) (node (lf 1071961176731410598) (lf 837761899331797032) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 1117024664016584800) (lf 1744981) (lf 1744981)) (node (lf 140753663525040) (lf 999876089398542348) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 81605370723245044522893318) (lf 109964250185800) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362543129) (lf 1117015862554853472) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 12013142030) (lf 14832853203) (lf 14832853203)) (node (lf 16980599019) (lf 9445804899425009385484) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279072873855819802) (lf 1144021519011135528) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12819226783) (lf 131951998894110) (lf 12819226783) (lf 12819226783)) (node (lf 70925010214945) (lf 990888683031461936) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590881) (lf 122056126218266) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 106113677861009) (lf 963886881576763476) (lf 106113677861009) (lf 106113677861009)) (node (lf 4899528773) (lf 136355548954668) (lf 4899528773) (lf 4899528773)) (node (lf 8255299691) (lf 108860778528776) (lf 8255299691) (lf 8255299691)) (node (lf 3359007) (lf 990876586591518746) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3277151) (lf 1071965570347958342) (lf 4765048839)) (node (lf 106114751733905) (lf 125353990062124) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232641470535) (lf 806221308240166920) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 7231817308207136849932) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 878307490654584856) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9150395792063801491480) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 13154803780) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619420) (lf 1071941381091704846) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52229017165851) (lf 900827139937992756) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691323553) (lf 1134999473395957800) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 1071964470836232243) (lf 7181475939) (lf 7181475939)) (node (lf 141304224751809) (lf 120958090969136) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15302197380) (lf 1035951072684589152) (lf 15302197380) (lf 15302197380)) (node (lf 876623) (lf 9371846811632964010042) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 7231844327605877866504) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178801) (lf 8781442900588476366880) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110510650499207) (lf 3391859) (lf 1071978764487606352) (lf 110510650499207)) (node (lf 1466515) (lf 1026922979286351930) (lf 1466515) (lf 1466515)) (node (lf 14430150857) (lf 1071955126732570632) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 7305703363693911605260) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428900450345598984) (lf 900827138327379996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953542813) (lf 131951864676380) (lf 12953542813) (lf 12953542813)) (node (lf 69825498701911) (lf 15838666860) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527069) (lf 1071953475719790606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581619609754) (lf 131954483085370) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1614019) (lf 9298167911833444024360) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1112518865097424988) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 130855172161606) (lf 3252619) (lf 3252619))) (node (node (lf 3288670217) (lf 136355549569144) (lf 3288670217) (lf 3288670217)) (node (lf 13758931085) (lf 9298276011418640646208) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 8117450172732132589576) (lf 1957999) (lf 1957999)) (node (lf 3473723) (lf 1062937480238071840) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 999895880608383024) (lf 548871)) (node (lf 61027123601455) (lf 1144000076923781148) (lf 61027123601455) (lf 61027123601455)) (node (lf 1513262256791076936) (lf 1135039060915486792) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762365821102) (lf 9445732839631948070920) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1206980094170578948) (lf 3408255) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564823) (lf 131955623592020) (lf 1564823) (lf 1564823)) (node (lf 1008923978503880856) (lf 1153019920293822476) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249018101) (lf 1062926485121794060) (lf 17249018101) (lf 17249018101))) (node (node (lf 102814874558611) (lf 1144021518340046878) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 9150593952646429409308) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918370892693662) (lf 1112497970349654048) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106334) (lf 1062971565098647566) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863954589) (lf 1008916280780783688) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 963880277192015916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912811049) (lf 792708304429236232) (lf 6912811049) (lf 6912811049)) (node (lf 3293455) (lf 8707655920994969059354) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 1071964470836330564) (lf 13221568645)) (node (lf 35737416622121) (lf 963862688898400296) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287651155091538) (lf 9372063005305799114848) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 111830139851395718072385586) (lf 84671790792716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 97317584773257) (lf 125357412974692) (lf 97317584773257) (lf 97317584773257)) (node (lf 8120639513) (lf 1135032460087623780) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 129754385448974) (lf 16846151899) (lf 16846151899)) (node (lf 17114816731) (lf 13153894414) (lf 17114816731) (lf 17114816731))) (node (node (lf 10537361549) (lf 16107724844) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 1080973872335487006) (lf 1581121) (lf 1581121)) (node (lf 141302345490653) (lf 1062946276330856496) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002361) (lf 96767761055776) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7084274890716363292816) (lf 131955624009812) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4899528713) (lf 1144050653250650156) (lf 4899528713) (lf 4899528713)) (node (lf 16846266603) (lf 129751499767816) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 8191345245313766752282) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 8781641079862801956934) (lf 13355901063)) (node (lf 864788446912512144) (lf 139647641436204) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12618104422856248573974) (lf 12013600776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389599349) (lf 8191048000041778364428) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838725143) (lf 1008913529116033048) (lf 5838725143) (lf 5838725143)) (node (lf 1414197357163462682) (lf 756690502258327580) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12839492374438441861148) (lf 16577511494) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768237) (lf 87966299193358) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86440483642843358226989070) (lf 1026927929504596020) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17248559289) (lf 1080966176425066536) (lf 17248559289) (lf 17248559289)) (node (lf 1053968771944571074) (lf 135802974240838) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 141303956250849) (lf 140749300564016) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 3154452519) (lf 1117015865977405536) (lf 3154452519) (lf 3154452519)) (node (lf 1679555) (lf 1117024661466447930) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 8191075019440519381000) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391797) (lf 8191237162221244547104) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110511187370117) (lf 3375481) (lf 1153052355081388112) (lf 110511187370117)) (node (lf 516153) (lf 1135009370343440442) (lf 516153) (lf 516153)) (node (lf 16711950551) (lf 16577036300) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 8707655913298387664908) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345598984) (lf 1026927927893983260) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980074653) (lf 7084333436405832597532) (lf 16980074653) (lf 16980074653)) (node (lf 69825364451359) (lf 17181335680) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345131228) (lf 999906875724562446) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18144022470681) (lf 900825483422752832) (lf 18144022470681) (lf 18144022470681)) (node (lf 1613893) (lf 1080990365681238056) (lf 1613893) (lf 1613893)) (node (lf 6913024071) (lf 1071986461673111660) (lf 6913024071) (lf 6913024071)) (node (lf 3547567) (lf 15838576720) (lf 3547567) (lf 3547567))) (node (node (lf 97318121824393) (lf 1144050657881211000) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472097415308) (lf 9298113886230101524552) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503516619794991923246) (lf 8117459179931387346952) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375425) (lf 8781641058972081029152) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 8781641067768174051376) (lf 1204357)) (node (lf 11142328850567594819598) (lf 900806796556959774) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 1080987070099095636) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 9395355660) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918820095555379332) (lf 107212585435160) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 2023575) (lf 1008923973939626070) (lf 2023575) (lf 2023575)) (node (lf 1117015867118911640) (lf 2023438) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056315) (lf 8707854071681992327180) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952629915) (lf 954870334661230632) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 1117024659453181980) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329693) (lf 135800424103968) (lf 70925010329693) (lf 70925010329693)) (node (lf 9408965512754617893054) (lf 1153051255569743886) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954577) (lf 131954817695811) (lf 123705863954577) (lf 123705863954577)) (node (lf 127007083520135) (lf 963886874261880876) (lf 127007083520135) (lf 127007083520135)) (node (lf 8120770601) (lf 999873890375286792) (lf 8120770601) (lf 8120770601)) (node (lf 3424537) (lf 8191237158922709663770) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3490135) (lf 8781641078763290329156) (lf 1105927)) (node (lf 1369129474381430824) (lf 1134999474738790440) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14295916741) (lf 1117024664285020260) (lf 14295916741) (lf 14295916741)) (node (lf 2007251) (lf 108861046964236) (lf 2007251) (lf 2007251))) (node (node (lf 96767761850504) (lf 16107724944) (lf 96767761850504) (lf 96767761850504)) (node (lf 16711622837) (lf 138554572406908) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 140754065293326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 14898937870) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 954870335063883822) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568816) (lf 9150593953745941037086) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 141302345490593) (lf 1112497972765573188) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358969585) (lf 120957017227296) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8265006124671624741008) (lf 1008923977362178134) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5436416009) (lf 1080973873409228846) (lf 5436416009) (lf 5436416009)) (node (lf 1958123) (lf 7305604282303086018568) (lf 1958123) (lf 1958123)) (node (lf 3326241) (lf 9445732849527552720922) (lf 3326241) (lf 3326241)))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 9445732873716808532038) (lf 40134926082057)) (node (lf 8855301943827497287824) (lf 1008901983707070510) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967038151) (lf 1112485874110955528) (lf 14967038151) (lf 14967038151)) (node (lf 8389566565) (lf 6493974566855176880140) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429659287) (lf 1116999920173121560) (lf 14429659287) (lf 14429659287)) (node (lf 1532059) (lf 7379454319987958022172) (lf 1532059) (lf 1532059)) (node (lf 139103053652125) (lf 2023504) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599021) (lf 1071944679626637326) (lf 16980599021) (lf 16980599021))) (node (node (lf 122606352326811) (lf 1135014320561684532) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115288670369) (lf 9371810772940340330536) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693637) (lf 1071965570952183878) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506747171700960) (lf 122058944790596) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15503532199) (lf 131956697751652) (lf 15503532199) (lf 15503532199)) (node (lf 1794255) (lf 9371846814931498893376) (lf 1794255) (lf 1794255)) (node (lf 139104396091597) (lf 7231916385199915925512) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408183) (lf 891800692518862880) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110512261243017) (lf 3473785) (lf 8781713149551467921500) (lf 110512261243017)) (node (lf 974887) (lf 1116998270368809024) (lf 974887) (lf 974887)) (node (lf 16711868569) (lf 891789696731340812) (lf 16711868569) (lf 16711868569)) (node (lf 991351) (lf 8117450174931155845132) (lf 991351) (lf 991351))) (node (node (lf 10268893321) (lf 1135014318951071772) (lf 10268893321) (lf 10268893321)) (node (lf 16980025501) (lf 9297942725255005323292) (lf 16980025501) (lf 16980025501)) (node (lf 105785658228184424664121374) (lf 882803943590625306) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747998) (lf 990900775847247886) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 53328528793625) (lf 1008913531800387648) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953940559313576148996) (lf 1144046258022760488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 5903588682303826657288) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227913) (lf 129757136912476) (lf 3227913) (lf 3227913))) (node (node (lf 101716705222793) (lf 756690508969213980) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449747535) (lf 1080987069293789256) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 9445624753240890982408) (lf 140203907735783) (lf 140203907735783)) (node (lf 3522881) (lf 9445795903220870905888) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 8117459212916736180292) (lf 1597587)) (node (lf 131403519221927) (lf 1116979578671136798) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 1135039061720793172) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837104) (lf 882782497342078988) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9961448981879698046982) (lf 13087408172) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3825639465) (lf 1135024763506229334) (lf 3825639465) (lf 3825639465)) (node (lf 8255152219) (lf 107764152565774) (lf 8255152219) (lf 8255152219)) (node (lf 8523833435) (lf 8781650055176219508748) (lf 8523833435) (lf 8523833435))) (node (node (lf 18143888236557) (lf 1035935127954047016) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 9372062967922403770396) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329633) (lf 1062937480976498720) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 107762474844186) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863938201) (lf 1135017070347386952) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486466154191170060422) (lf 1117010363385823276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 84671522357256) (lf 1925227) (lf 1925227)) (node (lf 3195163) (lf 8117459189826991996954) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 9445732872617296904260) (lf 4764803079)) (node (lf 132503030849705) (lf 109960827043884) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 1144046262183510118) (lf 16443416773) (lf 16443416773)) (node (lf 2023635) (lf 129751768203276) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 878287699444989976) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 1144052853481914492) (lf 12416524441) (lf 12416524441)) (node (lf 51133398294557) (lf 12013797408) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889492573) (lf 792718200033984526) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1302559) (lf 1116999921649516590) (lf 1302559) (lf 1302559)) (node (lf 11806492703664302850080) (lf 1135039058096914462) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 17248821409) (lf 990899682174271556) (lf 17248821409) (lf 17248821409)) (node (lf 141304358904001) (lf 140748226822176) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15369314437) (lf 1117010368419266646) (lf 15369314437) (lf 15369314437)) (node (lf 13490512009) (lf 1117024660661141550) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 8707556831907562078216) (lf 68726792478821) (lf 68726792478821)) (node (lf 3359023) (lf 792721500716531744) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152083657170950) (lf 3285391) (lf 999920069864292432) (lf 9740205152083657170950)) (node (lf 417827) (lf 900822189719748666) (lf 417827) (lf 417827)) (node (lf 122609976631447) (lf 135798813491208) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 8707583855704349605900) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429708439) (lf 878294296783290396) (lf 14429708439) (lf 14429708439)) (node (lf 16845889723) (lf 9150341751067296202780) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976811278492) (lf 14898937907) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249050869) (lf 96762392346638) (lf 17249050869) (lf 17249050869))) (node (node (lf 122608365592731) (lf 954870335869190202) (lf 122608365592731) (lf 122608365592731)) (node (lf 565315) (lf 9150485872852442087464) (lf 565315) (lf 565315)) (node (lf 15369789637) (lf 135804450734160) (lf 15369789637) (lf 15369789637)) (node (lf 9482770504547611443392) (lf 13288210502) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1035923583082487942) (lf 131956831969382) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1925339) (lf 9371954901322555981888) (lf 1925339) (lf 1925339)) (node (lf 1080994218402152652) (lf 8707655911099364409352) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3522871) (lf 8781541979780278698016) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7379454317793297612932) (lf 3219847) (lf 9445804952201567518828) (lf 7379454317793297612932)) (node (lf 1564857) (lf 1008916277358231624) (lf 1564857) (lf 1564857)) (node (lf 16711852233) (lf 135799081926668) (lf 16711852233) (lf 16711852233)) (node (lf 2040055) (lf 891789697402585100) (lf 2040055) (lf 2040055))) (node (node (lf 12416393353) (lf 954870333990141982) (lf 12416393353) (lf 12416393353)) (node (lf 138550948823196) (lf 8486403079600620503068) (lf 138550948823196) (lf 138550948823196)) (node (lf 140202833862871) (lf 98416626106394) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985967) (lf 1153030364848504846) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53330676293661) (lf 131954483134528) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 954865381221548076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 8117197971152999383048) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244301) (lf 130856782774366) (lf 3244301) (lf 3244301))) (node (node (lf 15704998062) (lf 864776900026302492) (lf 15704998062) (lf 15704998062)) (node (lf 5302181903) (lf 8486529204579442917448) (lf 5302181903) (lf 5302181903)) (node (lf 132507191861423) (lf 1071931485487497224) (lf 132507191861423) (lf 132507191861423)) (node (lf 3227973) (lf 8191237171017337569328) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 8707755012281399296048) (lf 548869)) (node (lf 1433647) (lf 131951865495580) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 9150620998433449492552) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 9445723832432693313544) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 221195) (lf 3539325) (lf 221195) (lf 221195)) (node (lf 1466535) (lf 1144024266179592264) (lf 1466535) (lf 1466535)) (node (lf 16711950489) (lf 1062947927746248716) (lf 16711950489) (lf 16711950489)) (node (lf 8658034805) (lf 9445624755439914237964) (lf 8658034805) (lf 8658034805))) (node (node (lf 85232590957989897477251082) (lf 131954482855966) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592287) (lf 1080980469271134236) (lf 4362592287) (lf 4362592287)) (node (lf 8265145767599913156766) (lf 1062947928685772826) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140204578824415) (lf 999920069864292366) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357631641) (lf 963880284506996808) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687899719) (lf 1116998268757737516) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040425) (lf 9126920200) (lf 6913040425) (lf 6913040425)) (node (lf 3211535) (lf 7305703371390492999706) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 990899676335702084) (lf 4630618117)) (node (lf 1450033) (lf 864783497096069160) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 1135039062526099552) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007733) (lf 1062926485121253388) (lf 1007733) (lf 1007733))) (node (node (lf 88520417976457) (lf 116561319952468) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705081) (lf 1135030261064368224) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 120958292295694) (lf 16846135515) (lf 16846135515)) (node (lf 16980599003) (lf 10334978062) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397517) (lf 109964249595948) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325167) (lf 1116979577059901470) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695200) (lf 1112510066051481648) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889590849) (lf 129752707727386) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123705863905425) (lf 1008922877850550356) (lf 123705863905425) (lf 123705863905425)) (node (lf 40136939708425) (lf 138554572242988) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355992209000642732130) (lf 9127460872) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3408159) (lf 999883785980477466) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 1153030364848586822) (lf 10134560903)) (node (lf 132504104607913) (lf 16107307052) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232641372183) (lf 1112466082901360648) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 7305604284502109274124) (lf 1859763) (lf 1859763))) (node (node (lf 2080579607) (lf 900827138058944536) (lf 2080579607) (lf 2080579607)) (node (lf 1414164371814629402) (lf 1080973871932833816) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 68725718556701) (lf 16577495108) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227553884) (lf 792721498568917006) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 34636831121423) (lf 954870335466537012) (lf 34636831121423) (lf 34636831121423)) (node (lf 141300197744801) (lf 1144006672784916520) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 1112519962998456388) (lf 15504023779) (lf 15504023779)) (node (lf 141304224686305) (lf 122057602613296) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125356406538372) (lf 131956428505099) (lf 125356406538372) (lf 125356406538372)) (node (lf 876635) (lf 1080980471284400186) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 7305631303900850290696) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3211569) (lf 7305793446681575456800) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92919001325703) (lf 3424627) (lf 1153043558988234832) (lf 92919001325703)) (node (lf 1387172460663054386) (lf 1035930178541109306) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16711868629) (lf 98415686041612) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 792710505600253964) (lf 16712114357) (lf 16712114357))) (node (node (lf 1261025489527685128) (lf 954870333855924252) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16980123835) (lf 1116978477548273692) (lf 16980123835) (lf 16980123835)) (node (lf 53332690001951) (lf 16577822828) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549869) (lf 891820483057057806) (lf 16980549869) (lf 16980549869))) (node (node (lf 999903581619609750) (lf 1116999922454822970) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1630403) (lf 8486529186987256873000) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260036) (lf 1153057309057876060) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 140750776959046) (lf 3318163) (lf 3318163))) (node (node (lf 10920724719606218145800) (lf 138554572824700) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906611405) (lf 9372062987713613070400) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324271) (lf 8191237149027105013768) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506491) (lf 1071944679627030560) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3490121) (lf 1062946276331094064) (lf 548883)) (node (lf 61026184060943) (lf 756691608480841758) (lf 61026184060943) (lf 61026184060943)) (node (lf 184723389923400) (lf 1144046260170244168) (lf 184723389923400) (lf 184723389923400)) (node (lf 9372026984762097385646) (lf 8781713103371979554824) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1206988890263601156) (lf 3441023) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2023615) (lf 1117009265485086804) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227672) (lf 1153057303689166860) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114361) (lf 1071933684510752780) (lf 16712114361) (lf 16712114361))) (node (node (lf 120409073868947) (lf 107213658357800) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341883) (lf 1080989265364287516) (lf 8523341883) (lf 8523341883)) (node (lf 9371950412022486253726) (lf 87966299349024) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 1071978764487606286) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357598865) (lf 1026930679290298440) (lf 88521357598865) (lf 88521357598865)) (node (lf 98531217821735768159698950) (lf 131954817695788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121000009) (lf 882780298318823432) (lf 8121000009) (lf 8121000009)) (node (lf 3326223) (lf 7305793443383040573466) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155205) (lf 3359063) (lf 1153029265336959044) (lf 1155205)) (node (lf 35737416605737) (lf 1008898685172187176) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531287650685304900) (lf 9372081019704308629600) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023669) (lf 87970325725196) (lf 2023669) (lf 2023669))) (node (node (lf 87970662154376) (lf 126456924602470) (lf 87970662154376) (lf 87970662154376)) (node (lf 12953526453) (lf 131956831551590) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 130853897093134) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 13288128526) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572230797) (lf 136352529055788) (lf 121506572230797) (lf 121506572230797)) (node (lf 70922862583841) (lf 9371846796239801221150) (lf 70922862583841) (lf 70922862583841)) (node (lf 123710025212065) (lf 1062946277069520944) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002353) (lf 107762877497376) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8264866511433774596240) (lf 1117009268907638868) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5436416069) (lf 1144052852273938476) (lf 5436416069) (lf 5436416069)) (node (lf 1941739) (lf 130851011411976) (lf 1941739) (lf 1941739)) (node (lf 3178785) (lf 8781641055673546145818) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 9445723866517553774662) (lf 13356032135)) (node (lf 1080969475564880040) (lf 837765197866680366) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967038163) (lf 16577003528) (lf 14967038163) (lf 14967038163)) (node (lf 8121131109) (lf 8707556834106585333772) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893331) (lf 1026927927625547800) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 6420223628153316507676) (lf 1564859) (lf 1564859)) (node (lf 12839492372788973043740) (lf 655411) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 990879885126008846) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 86441664369572614550798358) (lf 1035935128759353396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953460897) (lf 8265006128515753967656) (lf 12953460897) (lf 12953460897)) (node (lf 1876069) (lf 1112510067527876678) (lf 1876069) (lf 1876069)) (node (lf 141303956250817) (lf 108864805060676) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 6912548903) (lf 1135030264486920288) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 1135039059975962682) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 8707583853505326350344) (lf 139104127639781) (lf 139104127639781)) (node (lf 3506485) (lf 8707745996286051516448) (lf 3506485) (lf 3506485)))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 8707863122861712195676) (lf 92919001391241)) (node (lf 466967) (lf 900825488254632000) (lf 466967) (lf 466967)) (node (lf 15101255833) (lf 1112485874379390988) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 8781442889593360089100) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261038684137005064) (lf 1035935127148740636) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12953493661) (lf 7379481341585722294300) (lf 12953493661) (lf 12953493661)) (node (lf 69825364418591) (lf 17181892736) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089087) (lf 1071964470836232206) (lf 2089087) (lf 2089087))) (node (node (lf 35736342749213) (lf 900827140743299136) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042054213) (lf 9150620980841263448104) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927751) (lf 630578715562180616) (lf 7449927751) (lf 7449927751)) (node (lf 3383707) (lf 15972810832) (lf 3383707) (lf 3383707))) (node (node (lf 12416589993) (lf 1144052856904466556) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 9371900862525073948744) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 8191246156226359771144) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408193) (lf 9445723845626832846880) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 8707863098672456384560) (lf 1597573)) (node (lf 11879702695) (lf 963857191340261406) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1080989269122383956) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363505) (lf 693631310173945868) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 112159850864772) (lf 107212853870620) (lf 112159850864772) (lf 112159850864772)) (node (lf 9076653869361316282518) (lf 1026938372449140822) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 135800423710734) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 8781641047976964751372) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983818403986) (lf 963877533915988008) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575611) (lf 1135039057962696732) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051105) (lf 1112510064977739808) (lf 53332690051105) (lf 53332690051105)) (node (lf 2105473) (lf 1153052355081388046) (lf 2105473) (lf 2105473))) (node (node (lf 123708011454623) (lf 131954818703432) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489772093634) (lf 131955623100460) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621351947657871400) (lf 1062924286097997832) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3490073) (lf 8781532969282489057306) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 9445723865418042146884) (lf 1006706695)) (node (lf 1369129474381414440) (lf 1144006673993547816) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510330785989) (lf 1135039062794535012) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007219) (lf 9395896332) (lf 2007219) (lf 2007219))) (node (node (lf 792721505079361672) (lf 136352529252472) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953526441) (lf 139654084034686) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 10335182874) (lf 1810525) (lf 1810525)) (node (lf 70926889607277) (lf 15838576654) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14832378013) (lf 1008913530592428078) (lf 14832378013) (lf 14832378013)) (node (lf 11806492703664705568800) (lf 9298167906335885885470) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 17248821469) (lf 107764152664132) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969569) (lf 122056528871456) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8265006124671490523280) (lf 1026938375871692886) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12101424440460528091144) (lf 9371846805035894243374) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1925347) (lf 693629114774667272) (lf 1925347) (lf 1925347)) (node (lf 3457321) (lf 8781713113267584204826) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740061028098481635332) (lf 3244397) (lf 8781713137456840015942) (lf 9740061028098481635332)) (node (lf 1080969475564830864) (lf 131953073455150) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14967038103) (lf 882803942382665736) (lf 14967038103) (lf 14967038103)) (node (lf 8389566549) (lf 7231844329804901122060) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546515) (lf 1135014318682636312) (lf 10671546515) (lf 10671546515)) (node (lf 2056379) (lf 8264898035527627112476) (lf 2056379) (lf 2056379)) (node (lf 9298167940976811344076) (lf 14764703795) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599005) (lf 1153009474127265806) (lf 16980599005) (lf 16980599005))) (node (node (lf 122606352326807) (lf 1144021519816441908) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197695649) (lf 8412616109902717845544) (lf 141300197695649) (lf 141300197695649)) (node (lf 7852564549) (lf 1153030368271532102) (lf 7852564549) (lf 7852564549)) (node (lf 9482770506747171700928) (lf 129755526299716) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 11745419399) (lf 1117018065000661092) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 1080987068756918336) (lf 1925327) (lf 1925327)) (node (lf 139104127590605) (lf 7305703361494888349704) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424567) (lf 8117459193125526880288) (lf 3424567) (lf 3424567)))) (node (node (node (lf 6198790635083801870468) (lf 3506553) (lf 8781713150650979549278) (lf 6198790635083801870468)) (node (lf 974871) (lf 1135012668878323776) (lf 974871) (lf 974871)) (node (lf 15101239497) (lf 891811141905858572) (lf 15101239497) (lf 15101239497)) (node (lf 1040503) (lf 8191237151226128269324) (lf 1040503) (lf 1040503))) (node (node (lf 101715631349897) (lf 1144021518205829148) (lf 101715631349897) (lf 101715631349897)) (node (lf 105565599989916) (lf 1080966175619760156) (lf 105565599989916) (lf 105565599989916)) (node (lf 105785658228184424395685918) (lf 891797393312735258) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711704186634747966) (lf 999907975236206606) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293663) (lf 1026927930309902400) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953940565910645915652) (lf 9298275998224501112872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 7231754255613330292744) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326217) (lf 130856648556636) (lf 3326217) (lf 3326217))) (node (node (lf 828759099802173576) (lf 85771571003420) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465167) (lf 9150593976835685220424) (lf 5436465167) (lf 5436465167)) (node (lf 132507192058031) (lf 990866690986868744) (lf 132507192058031) (lf 132507192058031)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 106662426886276) (lf 3244369) (lf 8191246189211708604484) (lf 106662426886276)) (node (lf 131404458762415) (lf 1134993977180651550) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1144046260975550548) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990128) (lf 891789696731037708) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9961593097067773902854) (lf 107214061830190) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825639449) (lf 1144031962760986710) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 107760126033934) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 9445732841830971326476) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521691) (lf 131954482937896) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325103) (lf 756691601769955358) (lf 12819325103) (lf 12819325103)) (node (lf 70925010313297) (lf 1071944680231256096) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808609) (lf 108861986488346) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677893777) (lf 1144024264971190283) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486466157489704943750) (lf 131956428505132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 87970057289736) (lf 7449976939) (lf 7449976939)) (node (lf 3277083) (lf 8191246166121964421146) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1543626759) (lf 3342685) (lf 990900775847329862) (lf 1543626759)) (node (lf 106114751783057) (lf 116557896908844) (lf 106114751783057) (lf 106114751783057)) (node (lf 134705007206597) (lf 1135043461646352504) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023603) (lf 130851279847436) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 878288798956634136) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 1080956279746527256) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 16577200160) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 882790193923571726) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022454295) (lf 1135014320159031342) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953575601) (lf 837761893560320040) (lf 12953575601) (lf 12953575601)) (node (lf 1153045214564941984) (lf 1112510067393658948) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358772929) (lf 107763951239216) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15369412741) (lf 1135024766928781398) (lf 15369412741) (lf 15369412741)) (node (lf 13490495625) (lf 1135039059170656302) (lf 13490495625) (lf 13490495625)) (node (lf 59930565189677) (lf 8781343808202534502408) (lf 59930565189677) (lf 59930565189677)) (node (lf 3440943) (lf 8117360113933724549152) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740205152083657170948) (lf 3309935) (lf 1062970465587003472) (lf 9740205152083657170948)) (node (lf 417811) (lf 954865385248292922) (lf 417811) (lf 417811)) (node (lf 118211661586583) (lf 990890333439754248) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 8781370831999322030092) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642887) (lf 878300893853155356) (lf 14429642887) (lf 14429642887)) (node (lf 138001528610971) (lf 9297915703657241051164) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298154428528259072156) (lf 16577708126) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224653533) (lf 990888681219162126) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 855771900802187414) (lf 963877535123947578) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 581699) (lf 9371846801737359360040) (lf 581699) (lf 581699)) (node (lf 134706081079493) (lf 135804584968272) (lf 134706081079493) (lf 134706081079493)) (node (lf 9482761497348356702400) (lf 120959567364166) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1384489) (lf 1117019164512288870) (lf 1384489) (lf 1384489)) (node (lf 1053962173398220994) (lf 1117024661869101120) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1135039063399416012) (lf 8781442887394336833544) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3359035) (lf 9445624766435030515744) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379454317793767399558) (lf 3375485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1515687) (lf 1026930675867746376) (lf 1515687) (lf 1515687)) (node (lf 14295834777) (lf 990890333708189708) (lf 14295834777) (lf 14295834777)) (node (lf 2089207) (lf 8117459182130410602508) (lf 2089207) (lf 2089207))) (node (node (lf 828750302635278472) (lf 963877533244899358) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138551351476380) (lf 1080973872201269276) (lf 138551351476380) (lf 138551351476380)) (node (lf 140202833862863) (lf 135800021450778) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304358985951) (lf 120952453726222) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 53330676293657) (lf 1116999922857476160) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412634141899923931268) (lf 131953878057004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 8190984947447971807240) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260685) (lf 140752387571806) (lf 3260685) (lf 3260685))) (node (node (lf 1917114) (lf 900805697045331996) (lf 1917114) (lf 1917114)) (node (lf 7449862223) (lf 1080989268317077576) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 1152996279988125704) (lf 131407411994799) (lf 131407411994799)) (node (lf 3260741) (lf 8707746005082144538672) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p37419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f61b283e1087200cc1be51fb8b6a45fa8fcc03d231942be13c862d215e1f528fbc4a50c91471e8e383f907f641923eec2790fee1f723cec87d0f3947d62db8200a3e7079402e51f18ee61dee43e877aa3df1dec43e877310c947b61b483dea3d70d94019837e90cb008c432483d92ea260c38f897e8fff20f442e87fe96f31ab43884b77a20e18323e3c02303ca023c3e382368f37008c3cd4b6596ee2d9438f8b78a3d319042d9857d0c21479e097815ea3cb29e4538871f14e9478e29184cca3c316e432451df81f206d28eec0130381476e20b864890cb079485947bf90ca18b23d5c84b0f55085613c87bf042947668ea8648a3af009c2aa876490ab20ec40e405f90aa21f440e405d80be000402e4857a186155442b483390e620ca8eac36b0b6e0f7a8e9c5b923a316dc32451a78e02469a8b4c4a322d1473e29b84dc8f6b1fac3da51cd87be472e2d985b10c9146ae1da91aaa3930d9401683bf06fd471e431904507fe4102431c3f507e6414a414c8631051471600e83dea38712bc08a51878a6a461a8e0c70b0a1546fe380860ca37b00bc04d51bb86d619228dcc515099946de00a8116a36b0f7410051b3884a133a8d8c02f03811e0e3f58782a35f10e426c47b390ba1eca41dc87d107546b62da860ca357079402d51a98b6a0f7a8d3c5310a15469625187010a5a142a8d1c5b503f546861da8412a33f0b148cec5b50401466e2578112a333008c04751978d0619fc2875195879e0f2c8c9c6830cfe14128c8c2870c8e15ea427c84f06e91e6e04687790ef621ec43e879b0ee60414005805aa31f04dc0db518d8046016a8c5c2d502291e7e42e879ea313115428251878e02142a8c2c02d00f91b4636886dd0c91460e02583bb073546063488492a2ff086c0fd509da13a023a8bec34706ae0a5a8bdc3cd22f3099400f509da13a17228bbc2230c190b7616e86b2a193008c0f290c8a2eb1d7c2fd87588f93211c3e45147804e451a8b9c3eb013542f61f390bca2e314842094859908e2162286c0330701142628683d50a1117e61eb83dd0a0d17ce2fc85f307bd441e33f8323220d1c4633f8710a2df00b41df8380a2db0afc0fb47858f0a21ec3b8516b850209f40b451698a5e137240cc8190791459e3fd881ca2cb009c047840d22c71e0c3f588248eeb21ac3ba51618f0e457e43e8854a2bb124c246873522b719943495159863a1cf41ad42cb84b6040c165515784b60b2a8aac28104fa057a444c88b1111454e88583348d2719f415f8692a2a312840a58104a29f0a341ad514da28a023a8a5c7870ff721f43fd485790ae0dd28a4d09f0ef1451e0468373228b1e0c3f58802a28720244358788a283210443d881a8feb1fd43fb88868fbf222c3ef513f82423c726d9c1211b6544f60ea857c86671fbc19947cd9e5e38cc08e8f1c8ed31da43e68266a277033420a844aa27319fc27e8711051a1182889d11304cd44de33e8692a26b03e403c50fd8cfa43f2899c4550a0d44c607c81b0a25f10cc324512d8cd2174437651278cfa0afc87e482f864e182a3e8d127105d1db63b687d0a25719fc351870ca253220c414486190c203aa886c6812219449e445886ca24b130c891c1031e4544863f8887190e621c243ac0ed10c31dac43b47b78f6e218443a511fa21221ba0b2c32902bd05860b0828d02c9447633485d10ace1904376511b8eda1fd288cc5470acd43fe87f80ec8f2b21cc3ca51178cfa198c886827f0d25445633e8667056a1a4a889d10f01d1218e44187928edf1dbc431862ca22343ac3c8510fa2121e4a886c5470af9442e3f7910991061f32883c6af0e211f4e3b787d304f1441602a8da3074a3692881c0e9215709e48558790a20307642fb857ea1ff1e5443987f0a1fb198434950fb82463c6287cc6a30c9143de3f68332a1eb03e403e4c5987463162879c0e1052d43c63cb8e2f023e38e23cbc121023a3cd23b5c76b0f2d43be131867f0d5e1922185c30b21db1a6c16450eb911620ba874c6a30e1d439e2d781faa1cb12a40894b55860a0cec5a9c27921561fb25a7cb55169e1c7c5a950e397be30fc38e8c40a1c304d486fc031012943763378566a1b70af40fb50d988aa0e6286bd0c50aaa213e40085970ecf1d9c42750d587d6434e017809690af215c3fec86b0ff9113633d844ca11b00c484647bf8f7e21cc3eb439b86ce0e6a868c03107ca025a867c2b7057a06d23e0c8610f8143360ea857ea19707642a3857aa193023c863c2310f8f1dec43e87c6a1670eb485950c586ba155401283748ecb023c3be87650ffa0dd2861c5550b8d43063bf90bf90ba20f285ec5af07bd42ee2558648a1730b440a98110a16f083c05050b5895e0f7a047c083011d42ce01e805a8143021405042b985720d6a858c4490c5a20c4857c88310c9201643d8804a15b09e43e590ab91161f4a854c1f100f5429e02080a0a1270ca43519092a14b1de4851c87b0f0942860788296a13f21ec3cd509d90b2211c3c0509b84de09c419b50998982195c362509786060b2612d82c8a12b105422450938cfe14043988710a1231a040ea8296a11f06f400f508d87ca0dfa845c67f0c0642260ec8580a10f1614605508583aa15ea841c46101aa1252840c29b04cf09641334c238cf219ec611507f85360cd25dec22b17792b1614d82a51589) (ReplayFast.packedGroup 6 0x16a485a52e38ac64a4a970c03700b14b7e0138555228b451404652dd8b6a42d296dc1fb03fe074c96cc31f04494b5e28a84c8a5ab0fac8de52d387d602ac04c52c7a58e429a968c21703f54b3e200814b01454b3629d84dca5970fec2b78388a59303e49165145a28a0dd2963c7870ef6023a962c5ad0b56192295dc3e725754b0e1c682070ad2182a960c5ad0b564a3295fd1f70c9216b41ef48439022210a95ec36507c60f7a95dc5dd0bc21b7c31152b9a21a182a95bc1df00b547ae1f191eaa56b12040db52a788024a9a959c5a924454ac620192afa4fe02828f5c56323d54ab6851927f214d450e1c69143214d4aae07d81b6a5530f9c2b0855b255147b625886488da71b9436991f723da1922954d1f709ba1364369912ea54f052c04f521b8066158c90d52a587d600a40538096a53f0dfc1be929f07bd49f6016927ca5470f8c1dd856323214a863c3877b01214a7e256855925194a7629e875ea53700cc2b18382a5330c8c3578714a4670fec91952978a8e15ea94ac3cb07ae1772949c5a90c2a177292bc40324ad4a460f8928f81f201da8f7d1ef01194a3621a843d0c9147a624f810884ab00ac30a80ad03e2094412a8257043a42848f4528b8932132a850c0f721414a263c1808ca50f0e8489a5285900a1fe2941c45901c14a0601683bb009649f41bf837d00f615648428469073949fe10390e6a4fb0eec0258078a4f71c042825279852e49de06b80db003d49d6851809e8f3f1e7c3c5809ea4e719bc22052718d7a172a937c01900f142d620490b4a4db02843c687c9046149ae10380a0a4d30efc1be52678096007a932c6bd0b91498e2348398a4c311541cb525f81f201fa92ec02f012520e641c84caa4b702ac8685259a41a01da86fc3e521bd495e01b90b6a4ab0484048525386b202b40da525184320a5a927c7e10fdd49363088509071f15a4221838ea497126440c5249840e07ea923c49f020d49163f48892a48715742b28648a48312bc4394b5396a60cda91fd11b0c5948f6380875aa477211c2f65239805a012c1dd807aa46b427c24f9235020948de84f849f021248d600787d8a46715bc1c6480b908e202a916c02b245948c629e861aa45f15a437785eaa45b07c403b51df815a477a915c7e905910d561a28354a443008c0465205842e0a5a8ffc037013d47a61aa8076a3af080c8cc51c7880e0e628e0c037014146963fa86c4a30f023c8a8c0010141451e10790a690cf052c433913b8016027a899c59f041e17ba86cc1ed03ea0a5a86bc0370ef2428c0505087880a421a84ac04b06ce4882843c4a32265213e1ae884ea10718e48f4507f8106451a3b2c0270ec9222e341908291070fc4902488187e247fa040c3f1010121f61ae91d690f70ecc86b48738812461a435c409238121a633d913a90cf021c8a84863880a43621b9c35d06e50dde1ae837686e30d741b8437586ba0dd2163c25b058d112633d844890a319ec84a468b8cea1a2a225c67b08951be633b86f88df719dc37d46f58cee1bd237bc6770ded0e3e1af838e859b096c1664109810e0422083c087020d0e261af8388871b0d7c1c6484b8b06421a082c0870209028e04280a2813b021404e40a5810a029204fc085013d0e2e1af838a90830c0c83f408d81060232048c083012120ae8e383f110c51fde20491a48fd31fdc3f447ad8fee1eb23ccc7f70f31204e43988128fab21cc3ea47eb90e620aa3d0c7eb0f411e3e3f5878e902321f44084835909620d2416c84b1059203e425880e8f47212c3d147bf91061efa40bc88311011f8644187e08f7b222c3de47a591161e92008c86b0021202643588088fb321ec3ec476190f61d8240ac87b108118b6434862c9027219c31645a790a2169a1e4c8150791204640983c88fb7205c1e447d990220f2213cc7db04f11f5e3ec82788fab1f5c13c47638faa09e2008c76300211d863b08010a14f0ff404290a6a32300b41bf516f86ca45ba89ec681227943a633f90e88a1b0d9428651018d024402865c6812195433634090cca18b0ecc862439f86ce0e7a1cbc367072d1c3633f870c958b0a9c56247158cfe1c52387c67f0e1d108e1b4842286fb0d941be47138cfe1c4a061c265018515f6340857ca1131a0484445818d0216022bcc6810af1197632e9080a10b1a04842457b8d0215ea2bfc6810afd0e761b3839c87330d9c1cc454d86d615321bdc36506f50e0e1b2838287030d941c0437f86ca0dfa230c68308c110fe1b2843e8c7f18fc8c852298e82449a611c675184542361b2908c90bb109426c484590ba2112913c3bd00f110fe01983e1087e15941c152258a7246ba911c40707bd47de25391f6a44300ac00f521f83ea07b40a98151052d46be1f091aea43b1014899485f87960f5426c4847908e217a90dc3e106ca10e41c152198de217ba90bc02d07c20d9421c83bf06f90d561aa920ca42b1aa40ff5213810a1dcc3c38059013e038c09e81aea41b011c9064255868a087c12a521181560fa409a8098a41f00ac0f881c4a40b020c9025207814e481a906c049052d482e2cf85eea1c30f8405590e0a4131024251852f0a0d481e1f4813500520252900c3a3004e48042075205804648123bbc7eb0eed48169008080a40704ac8725201903a1dec04651ff8752103a040c3ab081d01fe03f80130101)) (q (ReplayFast.packedGroup 6 0x52bca58c29103ed52be03782bd01fd52b64338778a9570fc4a3053b5806e0fdc02c8775276952a625184050a0951b61d8803707ee1de43be90a30eea028404f805b28da031c18881cd0552440a9c0c03707ee4e0402c488b9116122aa53c3f32931529620a842ca9472074a51522386ce488aa51c3af0819150e2a190aea94304749f3549f94125276502859113e947168e28116a9370ee41bd549987621032a4bd11f04cd0e0e1f08382a92b0fdca47549387fa4ff2a48c77b103a523e1d7840ea91b0fdc206548b829647faa44c3e106f5521e37286db1f05521653e8a8906de2a82a41c6510d155206280947f86521c4aa3ec3e90272026aa3dc675055a031c3ea5479a48651de0198382a5f304dc17d40d389ce4be2067c0d3019e007aa3ad20d003d51ce1dc91fca8e30dd4a37d167081951b61d8802500b151ae013808ea8d30fdc05054678442088c14b5465826e5132a31c81b081d219e84f90a30802219aa30c77b28bf2074207545d8aaa0ebc1ba545b8d0619f42475145804e4512a2cc0d9003d515e1ee83d528ab1a0433f8610a8a747dc36d843b09b5514601b809ca89f10ec8fb544d8dc6136aa25c76d0c5951262728850a88f22244245445864a0c848ce5443a3f602c2a20c3f7014550fe40e8880a87b0ebca1dc3a51eb950e61d48f4e9bc73784a1c8de3074a37aaa1cc3b3075a406a6f0c3af07520ed46f0543787ee103aa0cd167081d2da65b49418a86b184c9d854338eda221aa18c58b16212f2e2c58bcaa85f1f7c43f542d877a0e6aa15c3f1081d50a61fb8edaa84f0f741ea94258d0219fc3035423808200dc6eb5421806e016aa0fc3dd03fd50761da803727651d961ae876496d32da45b8859318692da62ca858f16d1506e906807ca8332d6c5ff85911815505e00a801301c1505621285c6a827167c1fa87d8a4eb00dc93a87788b8f104c2e383a10a9e0e02a08c13d0a0d503e090849f0209503601480a700f1430686084caa81712641f98810a813119c1cc44e180820e3226dc4db079e1382a03c6e10c45501608e820301214fc63bd90a327e2023206dc0db01a201e2a01c02727054c5e0149316a8031bc427a53ff827202629fec04107154fee2d781fea7f314f41a981b6a7ef05640da53f5a2c610429f9c3a326e54fc6000809ea7df0f449f6c2d503fd4fae8b38372a7d304849f3c02701194f9600993e3825e026a9f0c2d5022d4c5e1f59316a7bf0ef403e84750731178e88a81c08bb7176c1e885e2a7bb17dc9edc1d90af54f6607685290f3221329ebc0cb053e03a43c8879321d64424224862904cd4f56063817501d91a9635286a707bd4f4e18986f6a7a3004c0e453cf874610329e6c3e9026a1362398c6a30e621bb29e5c69f22ad4f2632b84c70d894f1e34b86f6a78b195c1528266a787012c1cc846f00f14f0639783270bf643a29dfc71d271b0c2419b4c078bea1c4a600c307066d2ff62f9870e96bb1944390938d0d152d6606380e896af2ff45ae8b590b062d5a5fecc010b22162c5fe4c01980e161c60053bd87e6102c8a084f0a7770c1c9dcc727054e1a2c9dbd121066d4ed640f840ea7670fdc207937901414ec62d485dea75f1a8c38853ad80260e6a8dcc49923714eae25193a988120f7a9d3c3f5081d0f261af83c8a74b4de485353a38a26102a9d0c03d24664e7e402881b01014e76091936726e54e6e1948714a6db14dc9b653998d6a135a9cbc59d0d6a177a9cac3dd0bb94e4e0959391895213629c7c3dd09b14e368908334a71714b493d5389886610ec9625387a70a458c9b9538580464e0e091808ca7034dc420640f381f603cc14b527b881249ea9bfd2750ee10046008877ca6fb0d6412b537ba4ea206a9bcc78f10494dde3ec881aa6eb050404f53738a4210321e4d2330b3e0f229b8c77710494dbe3808508a6bf4d7c1c6536d8dbe135a9b5c40b26d3202440f5367a2c602329b2c02311024d8e8b1808ea6c3127c408535f8b0e42ca8e6c3672399215e1ae8856a6bb1fe49add0a3268d4d6600c807ca6af12bc0b35355815249729a9c5a90c1948ee91d87daa6a31ad42f0534f87d6025a9a6c77700b54d2e1e881faa64712b49915349895a12ac2af534780820ff404f43c990120f229a2c459073113ce27984430731473620391cca687083c051534187b607fa99fc04b06ce0ef4431533d80524c5a85bc403216d02561f4812f01294cee10790a70f12202491953398d7a148c26853378a960e7a99ac4dd09b219ac3528648a6671abc191870ea66304f48ff532f8b724a32996c57b072d157e2ac855f0c914cae3b89329900a48ca993d28b25d64c963c7883ea64716e41ef5321908e1e3298fc14123fd4c7621c83b906f94c6e1f291bca63300c41f293178152025a98ac52b09ad4c4e1f385dca623167c2e3530f81fa03d414b4839893e4bfc28b909f10714c3625190bca6170ffc3ec5309922616444cc53078a561362945c51725154c163b9877b24414c0e22e8422a6031fa431652ff828a128408252fd8a6e135a97dc459052d4b8e1f192e2a5f31054224842d225220c297bc49f02821e7c08252f58f82084a959c36725654bce09e809ea5e305240c052ef805601e403e81f101654bb60278296a5d710040a4809ea5d3113c21152e780820ff40a0811d25cb027c852808ca16b) (q (ReplayFast.packedGroup 6 0xe941ba55ed8a9e528aaf5c6492bd309ac0e44a79957629e43938abcabcf578c207554d87ce5532af2c3a52465578e8b38374a61b10141b3930cabbf153c2f055d586320892ae1c6eb2b85335e2a781c49897312c66b8ccf075e5754aef8ce92bc30f9c01393a7103a1fec1ba854f2bb716bcaed55df9896335caea95dd87ce009c2d483af286e20743fd83750a9e576e37585e0abab33840138ccf2ba30fdca7054a3875e0dd4958d167274d45262d785de99bb00dc9584cb7875e4e9a625cc4b2ba24cfc66795d519d2100c042914919ba32dca5195d98b3a4fb2a51c51306ba502ca5145e78932144c2f394f52283450427a55d1999e574466455d78ce2159aaead149196e333c01383f729c23384ae9c5a927d9218e1b38862aba30fdc013835d010a097c12e804107461d8400887f910360dcc261840c9897333c62583f7004e0d74042825f04ba00dc3b080110ff2206ca6d84c32931452609093e92292573e12f825b23d1004612f825d004e00449f3482f905e181aae6c5472109539610394e4ab97147c20855b38ef656ca42ed4d910ba4f9a83fc35d20fd57261d8840eab8f0eec8c855c587e20eaca6a531589464c52ae1c4a90262137a85cc129217156fe0aa95beab830b3c10c81f8ab7f12bc0948112ab7b16bc16781fca677010499d50a9805642a2addc5af21ce0c7c0ff55b9a61e01f2adbc2032b6b54a48b19542ab672074a1b55b1a1ce56be10393a4ab5b540414b4aaf8ade2abaad5c40507bd56a63108aa2ab4f183c27a55a5840e4702909c03724254e8e1f993a2a62716bc98955a3806e4baaad0c76f10fe1b12acfc3b32b3946ee1b491baab3b080c43e534d876607949a690c4a6a313342ce9350a65f0ed45405261880a1154930922f0a1147561b283df23aa4cba8f8c02310ca47c4a67559b86be12641fc87d8ab3314043885597875a0f22acac4a902564892ac9c51b082513ce20084f2a5370f8c94d5591805a0eec1be531d87c24c729c8c3e92721563e01884392969563622a848cab170fdc9b955898802027a9a6d34d10054c2e24c930aab0f0ea491954b9875a48ca3e8c0cb29721f442265245880a10242bc460f861e1a7c16492450ded182630783d70c11561605590d4ab07115c283558186f2159c1f384408c0b1c4c883831d05f51806300860507bd1fd634b87f5277d55fe34d86c4aafb139c137557b89865292abcc5c30d8555de1569482aaeb03740b450ff818e0a9487f8c00aae719641335571854e193434d83370feb1fd4361556f826e5562ab6c653297155ae1938712aad31c74ab3c6970df155961fb9275a4ea4882ab1c11f0139558634586c52abf205c43745ef880617baaaec1cb0fa9556e9bc92cea77319349dc55598dc61372aabc79501cd555634f86f8a60b008c01b930500b5554e30a93b0aaa3153c8a240c981925542961c3fd2585554606380bb0786027aaa7c6190dc2177aaa6c6eb0bbd22ae455801eaa971c140ac850aaa93198c34955478b1e2a92aa2c88129c6206aa1fc77b287d550e0918090a0434cfc8105541805609a40f981c0a85b012ca16553f8052029ca7f53a5a74a2202a9ec231054608caa9dc139237954e61fb803703ca4caaa9bc4a927c1462e3748648820b12a4098918a817702ec0638104aa6b11642bb8296aa67081c8d15463a146518aa45c401291554c61fb952aaa5f19248e5836b275554b6851881b2a570ed420755298a421042a93c1d303ed54963678648a6e300f41d593710101548e1e2840eaa43101493045ef8bde0282a8fc45529515476056925eaa370b6c0fc5519808248caa8bc3d103fd215642a84ccaa2b0f6c00f5377a6ee102a9bfd37f00b1544e01b8023081e207440d881f0ef6428c3ba9221013e016408d813d01c606c2a88c2c121f92f4e3918bd2aa1f004c0e245ef8f1a211c2f7550d80560712a85c04b073554265528595145d541e2a38578aa0b0ed4a81c3f7006e103c9b8d37100b54cae1da91f9881e4dc48c6518f875602049b891f8a167127c0a081068f6300f41d6932b21651ebe1a7918e813b05040c187b10f5e1e7485180a3013a0f0c0058104aa0302f40a88112a9ff04cc04951a78812469aa7ec1eb038153ee0f880ad04ad53e62d793eca9ef15842ad8648a9eb144ca79c3f3082153c61a9834f0c4553be1fa83f320754e561e79394a9db00b41c054eb8542099a3eec25b061a1f7237dc3150df54d7e012881d1036207c3fd88050eea4d7c1ba54e987ea1042a73d0d503424b52a72c2d503f9471625982d92389538e1fe93fca9c30ebca0c945ca5870104851880525860282a6fc3eb0131537624f811f020949a601483e524d1536e01283b106e55366013837289e7126440a90a30a2e4bac0a4803509e54ff640290a300824ff404f84432821535e1f383dd0b9a137aa6ac03d0719534e35a85c4a9a353147b754cf8406023a42ec11b10b9533615b81f6a3df008c09191eea99742b49e25289899a4a2441f54c9895e116ca63c0c1084553161fb8eb8a9870d9c1dc8862a9831b842ed50c1a1820242a5fc4a326db0f9c9b654bd87ea3df2218c29f01d109be066885081df130432b843081cf03bc13780e6a9771a5c37a54b985421a2aa5bc0bd288a059a9c0c02327014bb602692eca96b0f941be5391825e4e42a59c06f057a) (ReplayFast.packedGroup 6 0x3ae2b58d28509c1497e103824ca4a70d3c12b5065874237f605681f124bd317633e867f0eb912e625c80ad06b216ec1b6802b03e2093462e8219042e07140e082610ce2428431d856698bb02b40f88359049a00ac916950f0382550413086710a7a159c929863b064a483262dc3f726c512e6b8792b10972369c1d98617004e020c1ae855506ea20043fc885920ca316c62e97132d6237f42e284030d6a1f6424b96e91bee4c2c24f8df92e0236dab84c2d523855ba6ae096e90486085c07987aea0cb009c2aa837510061ddc3c187f92146200442c861706b200dc02c92df01c6046c83293e92df6027c09e81b10e8e0bec16a8f20adf7100ca685065806e185c1ac853d036206dc09e8243013e0f1420184010b8a418483286b52e1112e695884b90766369aa9ac4070ebe1d6c348870324174bb41cc9535073512feb8681b689734ac4b878359241614f42aa802706ea200442c87f901060d74b7d91fb1bfa167c20187d90b8a127c25c84bf1b6e04a4585520b8a7a155401383751002211c1ac96fb1bee1b8c8fd875b25f237f437792990806482c25182072dd15bee2aa802706ea200c3bb87f9214600dc02c92df00b6038c08d81df03625bec12757138b3e47ec6fe5711a5da218ab87d2b11d615c3606881b2a563009cae892b0ae17009cae8570989465ba2b83d3a71d714ac61d791fb2e0e4ac475c5707804e5172b82d3a71e155ac629a853b1bfa37e4b588df6ae0747b408c570182aa5b029f5d3eb081d5bfe8509258adfb49248e056fb827a5be61039450adef04f40d8485d8ef61fec42e512f887644bab7ac12323c71af48f156f38cee19e42f551f5895204c426e51e1840247d48f056f187ea4d8aaf7c0270aaa57bab77d0c51b4d5bb629e875aadd70d4c09481b0a15f0c0c85750c38b3e430ab74c13703f60f4426e56e7a622216c3c194ceadcb080cb71c555074a1d92b70c33103095b7e1b5801ea6df14c49b756dd874a4112b6dc203287621f2b6cc591161d5b5e22b9416adab105c23054478df2511c29350c7a18e533ab5fc3f52d7d5b4e09092deada304dc26d56cf8b7207eaa92c2af052d521ea439524a0ef0fcc83b56cd804e5382b46c0272d19335e66b95fead97149420956c984c64672a48d491011d5b1ea55808ead8b047479c54ff805e53fab61c52f094621aab60d3ed05aa04a41ee8114a477167c91d56bf8b3e17b2b5ec3f51c155aee341867f0a115ae62b789dcad6f147c20956b585ca07fab59c67d09250f2625083c890af167c42b56b18b3e4c2ab57c6b509b55ab68db8f20ad57167c1fd8810a16310a421390b0ad530c7438956a7903a45c2a97c6cf0db654bab52c577073d5a8e2a79692909f0e7c2b4884ead43113c93d569f8e322f8ab41c0872d055a762898dccad3711541cf56998b3e1722b4bd1b71b395a562a79690ad27077cb48c02f03895a3e38386b2ad1b0fc4a70568b804a5382b44c02507ea5382b43c415215d4d7e9af8080ad0b1feca6d5683893e504ab40c8590b9559fe05e801eacfb1484808567b83e607ac14b567981a20a5ab3bc071091d59d62ce81faace7447cab656718a061d62b37c81b29e559b61d783a51a9959461d79650accf127cb33566b8a1e11bc285566987d204bc8de5667823e132a9f1c3e927c55996198851d0305598e043849f2a52504c40d566184d20702b2fc2d503f146de16a812d27de507c8db809aacbb1f843b1565b8a6e513ab2cc2d505f5595e0148096acab159c33881c0aca70e941d98deaaca30e9473e4237866208dab27d44f09b21ba48fb544f89ba513c26d50fb8f2e43ec791564d837e007ab25c0150389592613081c8a56f00d495b950eac8f0d9c1e088a4ac8b0d3c17f5643879e0f742ef54d787ce176ca6b85e09b77127c24c8dbaac830fd41f99070ac7f144c28f8e0cac7b009c9b1d363081d58ee6e9851f1b9558e62d785dcac6f0fd41f88fdcac6b1404281848e9fe7144c28f8ff2ac671a041cf52bf87ce4afa945c123251558c61f385d907ba135aaf9c3cb2be558be01e935eabc7578cac9562d83de5832b15c49f09323e9ab14c4a1028a041ab13c26504c6045ab12c3f529a1588e28d852520e558861d1840eac3f0e8ca15561d8a7a06c2625cc4b192147b625991ecac37072417585e0a9e7146ca795619875e104a8b3d1670825576e1f395daac2f0f3c1ee85e0ac2b2074a7a5613a7ea0232b08c4510c91583e00b81c0ac1b09a40e1560b87960f5c2f056098866137ab03c68301ba0a5ab02c2f902160bfa8b4c3e70dd604dc8b4521987fe4862b01c54f241d58063788ab6abff009c44083a32bc557f6acd881aabf70dd48b393a2abf3458ca9445e7878a179a3fac71d0fe92d761538b5ca5ef047c97b5237810e48da91ac08724691f4632987d08c0b44ac302557b8cbe55eaabcc6552af1461e1fb9186a1ff05cc87f55718e4e55c2a5bd4b702c14f961f493e4a7e70fc49f953df80964f7a5acc29f16b14eee32693baa7430ed49d053c3877a4f0a41cc11f107142ce08f90b2aa9714d4aa554fd805653f2ab4c3092ad157de05594fe89c30ff42705555861e5552a75c65329d5519629d9464a7ff0fa49ff53cb861e4f2a974c4ab25d149060aa9240aa770fa4a9d54b5806252d2afac5b70a9957ce1eb85deabe30dd48b39436abdf)))) (q (q (ReplayFast.packedGroup 6 0x31fcbcbd79729130fdc6434c8d850a0a24080815f19194ffe0149266991b05041fb8265191a02a40148899003e00d404f90a319b3206c66c83f72a51323666c8c4d19130fdc0a091ff2146321e40d952898e331c4131826127fe04e417b823f03f131c614282890202057c643814107ee099410d8c8918e24c7c9a38c45212a31da638d0a318e2320e40d94e88437098c10d4c71a146206c3c3915f0a22149428d8c8d19061fdc251921d191231dc2cf93a707460e84a448c70af2f428c84f913aa6af0a14144826304ca04449ab9626a6b74d6c3bc579584c64feabc9c20723395d160f8974498b35dfc62c95f0af230f9c959578f911e20cc225578d876a3132933c26506ce499abc5c12f2f055e2601a801eaf0f1964abf578584da0b22bc1c4a92c4d5e061d78de6801300240069412aeff0ec4af8577d8a9e10941c055f9abf24e12a44c3e10872522498a54d3a8e636a2a44d4d329115dee26e846309bd5de62a5857aaeef19c43244ce588a23392994d6831035215e42b90c300024ca442957758a9e51c2866d0cd2a0e0712bb9d76901195dc6a05881d27455dbe21294b4a50b4a14a5c4ce581823392bb6d28d06f95dae30c976aac631864b1853998dd60dca21fc0c125d10e0e1f0843f00660e0c2a7855d0b8a47dc9cc56318a6e1b7c1f3963127121762a69c54f29a558e61f19638aed71b7c2ed57698ef22014a5cc03d29715d9e9a5837aaecb127c08f91e2ab2f00f41fd9596aec71af4b8c576186ca00b48bc575f8a4a1042baec81d274d339e01683bf19cd48cea1593692465339e9878078897712ec1b84ce399ce338c14b5757875e0e94821574580565be2b9fc3c709e95cee29085131cb55cd61fa83f31d395cce17f96050275535e08e8f2686e7009c3bd87fb011a0dd41b9811b29ad4fceb9d93f2a3171b5c8c556238a42588ab7bc52320b95b160918f689b6736cc091811d1b714ff66058c050b162d6a982d357022d338610c975a80230044bae8ce1260a580c8a25305abe25b1479c8f2702463dd47b684a92be2009c1fb920f0a9e0dd4af194a30ff23dec7c0933f081214ac9fe8f6299cb10cc2114ce1802202b467091450a9e03e4bab4ce1aeba0044af88f6d023607c4056834f2e42081cb86813d01f206b2008d5f11eda57c4bae80111b5a5cd479c4011abe23384008973f1bf500460138ce1011a1df43ba877921460d740418037260a004401392e102d657c467291fb1f02100c8814ce1abe236b467095f11ed933861a7811b02d657c401383f72dee0dcc6708ce52e663dd4ba284c3291a4e0440f91030eea5082b99c027069e5bdc1ba854f07ee00dcaf89503286e077c40d881f21461dd404f92e1027a038cb9981b11e4e14bc0a58f7aaebb57c475b575b83de07a414b551b8432546a89dc14122765372b9ac0272e695d661728118aeaf07c4a87922caeab0dd41b994d78a9e1094a6b53cf87e24f3aba9c0c1022d5d4600f81d7052d55461f385db2c86554426e574f840e077cb1f574d827a0412b7bc0370ff2200c3fe90a30eee207cb7b51d1895204dc16a92f9022e1b5c37480c123a207faba5c12110cd440e15480372382027c0e69102ac7f093c0d58250ab1b58fc70085191c0d1e663cc80e89d8714ccac64ca3828a3b0a650cca119461922ba4c3dd09bd440e06383112205554608d9550ae8f0504a6e55bd843256f2ba2c78721461fec40d8373098652328b3d16706e94dfe2928e0682e305c40bd937eadef4b841fb948d013e038c28896f6ae871bacba0c3e70bc136ce6d98dcaae73428c8e05401880612840a59400ae0f0c7430656fb843a5d02b7cc261038157c6af880270aaa0dd43fe881f09725ce4a1b8f32abe35c1cb7c8027241e153c1ba91450ff2047409190a32be25bec79097431ed157c601395f0ae0f5be401391fb241e153c1ba87fd103e5c1c7585743acbe041409e820701455d0610f8296ae7f009cad9808cae7b562cb9dd163280554de0989536ae7312e4754552584c2549210dc21b23395be69588da7218a200c3bb87f921464ac401392df2e7204747588f2125c2597c0b696f8ae7312e479957378a6249ea8d6c21b23595cd6b969436ae6704c4b2590e4ae63222437c572f8a9e543ab96c3f7103a206c40f877b21461dd491091ff02da4b82b95c4af0a624872b94c5692a415c9e37791e50e421c8c5525653875e594ab92c3b3074a37d2b91c3b31bfd0f261ff83c8ae430d3c126440b8a32102ab8fc15524390cce8848332ae3b10043ec5717a22a071a25cc4b9074237f4b8e97171b4d5c761d784b8ad035a043c05717876612e2964c0ad25915c16025839cad3f02b48545645840e597aa91c6d70dd247dc324843308a2217c21180190731200617581fe897312e4a9195c123f65c5c2dd861b004e15541ba87fd103e50dc40088591ede5c647b8834f0d6a5914b4f82fa8f5f14e407c80ad0f5d548e25c80270aaa0dd43fe881f2a4647ec78293a71e2d548e75884b90aaa009c1ba880110b21ff440f834f0b7647ecae095230c361ad435e9705026e4be4b22969f85ae445438790e30e4e5a7ab8dc1e9042e0932b8cc59f0b89548ea9185c4ae2f046c96f537f806e4dfab7dd1fb2df55c5609e96c0ae2714e4b68570f84c2098c17b570d87ee50dc9bc80a289930f1c26456e9a3f6) (q (ReplayFast.packedGroup 6 0x892b67d08d2d9e490a86cc03303f65b3c1e885b7248651e4324867303910d161d195f083eb14ac251845510c64874a54804d02c907b607c951d03ea07b41a2815902ae581cb5990d8868b547407c80ad2d7606d41aa834500f25b5c86c538f87a24e3ac1ad107065205840b38b7901ae045a0fec5af03f960ce01b934d804a4d32c18c3f72f7e562a98ac3f1262960be9a39379279d60b60ab81592cf54af62d484092579468629091a0b057046c98d582987c65642c12c11d3049609e00094e09907504c641582590ce1de4a5042c98fbe0b22c11d369286d6086257921cae3f14cc257971eb03f049c8de581d80b221743b957cf87ee4c560419200887710ec98a407f80fe01ec024930ea95b5b4409094ac8d97074cbe746c78d8e189c365581b83760bfac0cc26105620a5a19ec31b032e059a19cc72d225509b619e826d06715f4639a97d6a3c30b848f050e38e422dc25f0cbe121c65f445f1581780960eec016927d00f611a4ae69704b02b4bac851881b0742564ac09d59326f24baac08d2eb26f253cac07c02d0776012c03e43578a7a0d5a5f0c6ef17c12f6e3908bdaa59b0f9c96657a7854a5e9a42bc3a510ad3fce2908ff2aae30c0cab85133880644cac01c52f30055fce2ad97f2af530aecbd44ca7a1aa329abd2c65f2f490b2618782c8b01b0facbd94ce589623392c05c61929815b0e0ac96c29a230144688524d881249323cdc0870f354cd61ee9334b0131aac1ef580787660042c02c6b103fd600e25193ccb0030504bffc3f7006e4deca4c514380821c04204860d0c0e081c2b49142a557100404290a30fb20034975435786ae4aaabfec1210806050491a87792706000400292f68b8f43043c0877b084a216440e85c6a55f0fdc95757fb86b25bb2bfcc3bf23d5498eae394ed0796498abfbd53327495efe40e97bf10351ffe1ba87ff09995fd61dc91eaafe715d4bcf56a78ef65a9abf8c6190dbe590c96657ef87d25fb609a91bcafd71dec40e9530afd30fdcb455161a62245848a357e78c0e20bc5bc44d182361342bf2c3a725855f8e2ae928cafc310d41be534388064d0a8f9c3b323e55f7e2fb90caac5f0e9cb1757dd805a0efc03c44bb8aaa167c1ae915f0ff6204425d9718afb70fdca708001276549be00a926e9017546440583fb8ade167c1fd85ecafb33e147fe814b1db15f5e2fd83270e1d5f5600a801900f52f8687197d117c15f4e1928224afa31c84be84be18e322f82be8c72718855f3e1929606af9b1c6c5ec4bdb8e321c7c5ed4b5d86122d72be5d16b219d4b8601b805b22064b82945c51d0de22864a3f8aa88bff17fc0ec9778907f4a2c0919327107e00043c19382a59b1b7c96651cf8dbe473abe4c5130932132c85f882129e95f1e29e917d2a694c1e2518439260d5f162a3839aaf871024308860b0e021892be0c54725194a7e1b28013253d56ae25783672b555efe3ce90a322755ef6013835d0106127c3ec87792da15eee9cc881caf730e84ac757b7a986004c98e57b580461decb68523d8a6a48f2bd9c6e128695ec6014934eadeb080caa187810efe216485f9265078e5bd2bd7c12124415eb609691bcaf5705049a357a98e9e44dabd3c17318015e9614f8266af471c6453b57a1ae4e2aa2bcfc5ab0a99502623e9408af3b00f41f8935f87624d7abcdc3a5267513fe1b283e127550b2634f82c889f713fc27d83deaf33158cbc6c03303895e2e01581c5056259ec906967eadc32fd459684e9181d5b46090808cab8b148cb7040d9883e036406155898a6e55629cfc0372b11315e9cf95c48437086cbc683a11bfa014210dd18718ae5d1410d4c57a86e206c85183f700a2461c25c96d12f065d1410391c118ad5b46b689789840e5e0e13181f8ada300cc1b294371036428c1fb82652f120282b64c13325a956ce1fb91c0a37f10248df53f18dd65b429abc3b1274e4de492b532b82565e0a8dac5a907ce4eaa8c3d79519c70a1c142827b0512338a8bcc2072d9145c613182610dd604dc17e4cd9844e0a1c13d826100663362028c051044e32e2683c81d10361dec85191869a034ecc0008c5a99f3098c9a04cf5850e09ec1308cd983ee070265ed517012d32e6143828504c607e40ff85b5044932ce0f29370995f02d48684cada146206c4404ca78c8e18dc130802f21a2159c0e44051998632f4bca974500a132761d78010991b0d94018917880a30144656821b18ce31241428289076a323464e8025218a15543fe95e32946207c6548caf2d9645c46598ca70fee5e2c0af4c8d8436319c131826100620f940fc80970476070210dc21b189131c629094e8989b008c1da936284375dfc64e836504c2086c01981c1195e45e40ef83f5006a4caa028cc7100a2050408e95652e8a3132630c81d27e2206a62cc3a300210146646838518e232e4028974518c10146ba28287051209940288c5918ae00cc1b2801e99730fdc01183ab2e5a56cc20681712441323663883f72e8a32346838c5119f25dfc67a83b923fa57e46804c8dae8a31c49ab8c8d0ef2428c62683f704c632e2646c11b24423132638d745191a0fdc6388cd9006e313266cd0a304c6099404f80a1027a081c8da811898e331c464690a307ee098c6288cb9806e028410381f8991b33646358c712f1632e263fc3e9267931c61fb8c71191a) (ReplayFast.packedGroup 6 0xdecc4382ef056603fc71e8a8b8052024a532cd5f03f12906aaf957e947f55fc9e486971705285e7a981231e5d0dee1bd87eb834a0acca57987e86f70acc52081a901fe0bc4177837b0f2e29040d48a1700da621c5b587eb13fe28142c78a088fd7048c79682031e711e5e52589f7098e28fa1bdca410352285cc4782ef05c60bc41bd8a0515562a2c5328aad0c9a1a6c2378797152e0b343f187eb29490dee17882e300da285c522988f310e35945418a8f15720dbc2e1837a9acb01b450b8a450b1e0bc454285c31ac9290650b806d148a0bbc1788a8914812dae0f89882948301b4c479887290a40cc1c08b6b241e2902819c2e3310e623c036948528ee285c17782f1002a04442868b6b1f260d44c3b9879206d0dee819951706f551dea428a1700da623cc4382e305e20acc0c8947716de40caa3bd4770b86612aa3bcaa115562a2c53294771559521650b806d05c60bc4a428a911aca170c5558a8b14ca51de392864d0d3655fc442887f10e21f7cbc294829acb623cc438f749ac71a6c165942f2afd285e1598a1701fe30ce1a9911496d740cc1018ffa942f01b40158a1700de071250bc67d04c2620c88a83432cf501b624482ef05e212145b58a89142e0d3c03682ef16d6024c1d0988f310e29048b78e3900223d4a5b5ca1700e229061a78c32942f0acc50b81a516d5285e2398485311e0bbc1788a8928ee1edc52081910682142450b8d632a49290617882e3090a11cc1778a8928ee1edc52098a1311e621c159806d012603fc03a964b1aca549418d83430a12285c088949d1f5935966b28203190129065208a4b1472290cc4e9899149a21fc2729856a8ef628c177988f090a11cc178819106a653fc07c960107962a24a3b984d313710141e0560185660bbcc43988f090a11ccc5082f115120a2c0c8835329fe03e40b582e304c25804c2685090a0e1ab4c4d870eb09b0e84071984d142e1814c4dd6a528ee0f02c26ce011d2641747838023276958061458a89079e0f4408a8507309a189484881d30c161814c4d8a172c02080c83758a1b142628e03682b301fe01d40e2406d856601b407f58a1890a623c17782f1034a2a247a2589f85de0bc4544589d8e4a1c6c5d6589b949629245268a1114861c64a235899949628e4524864d2afd625e1ec801e95232a44556836f15096256014947cb11f623cc49c2f105de11ecba4989185c607fa5abd5250d022d5ac47c2ef05e20b8ca0f951709b962360f581c4b11700ac033801eb11300a48b9588785c64feac42c0d90186106c24558838056543c03d4d058cfa1a0c50b8d051ad66206c3c9876b0ff03fc03581c4ad8b5b14799584da93a61fc544ca89309961fe6dc8fb11f16079451a8a330e4a28baa4ed87730f25274c3ecf7902423902c3cd87930f6040c5018725141561ee536872514c561e650c8725143d61de5048a6b02062872549ca030e4a282252fc88510fe21c43ef8a5f27962aec51b8b1d1525297e5358a25163a297ac3ac3cd07b61782c39c41b088158f61d8963cb0e306a43a9835aa88f1a5c2748315288d0b2e18682cab0df2214438868ab0db13a418a956691db23b400f586b91ca007ac34ca010ca22822c33ca0b141a1c645045865845227d2c31c6510cae2c6ac2bc8892aa92c76155948296271c9438d8b1c95ab2b545894a45947a29242c78a44b0972ab455c858f150930c628b85131f792c3650189f309d22832584cfcb0a36409a56bcb0d1612164456b484b909630c265ece931d3239d47448a170a3211cca424a9f805e32f2544c11b1512612a510c3cb079e142a50bd857153e28842728a16953f139c2748a9eb0c3064418d816283af0c640eb9524b0bf064456c56a5809e101cb52585d962e1c6458c585b879a0f6426c56019d2e3a4cb008e98ae930f44ba4426f89de09bac2ccb050e322c02c2bcaa9152a13bc50c53fd8cfa19fc3aa4c3986ca159a5b6cc3927fa16242ca8b6c95fb2c54a188ada95b30c6c61a4ad595aa16242ca8ad895ab2b542c58afcb0ab0d94c29c5d10acd61461cc910c8f6f19fc18e952483cf0aac0f387b70d15357e18c868103b2549261cd3fd187216345b84c35a60a057a589cb0115ba1634589484b909661446024c33856603fa5b7d16f01fd2dae03880fe96cf357c4f24b5796ae2d9c2c285930b1e2dba5b3cb670b1216345b54b6796ce16546194c3197fe30c42c48c34b0a3163c61c5305a60a04426afc591123d32ae26384c5134d2a2626384c51511321668c8c851ac632ac6af8d43309f0ebcb9e584db096280c2608a00b097282c54884c3154d6126239839b08c15f4e0e997d2a49f0c14927576f87425dbac23c3a911024da4a49515da2ba141298ac1212629489e02580f9244d503607c804b077a5032b96c0232e5961162da97c2b0870004c0958418082561a2d9c3970732151c0ed8649252e12cc2d99222b07f609cc085411810a428c3ec809f092e5042c11c0410752608cac356a7ad4e500aa44c3f70282027c8519488b07b05249a1583b87ee1fe43fe90a3100a207c9a3949309ce10329bbd0a30eea440c8c647db8fb64ddc3ec88590ff217142608370b073193c345524f8456425c92783348d571aac38654bf87ce128c36f94bf09ba109408d907ea53f1014a6183b9253e013cbbc9520b06f046c8b956d783a6))) (q (ReplayFast.packedGroup 6 0x1f0635991ba80d7019c0dd806a812732ec08e8cbe80d7624c171941f05660bbc0d4809308de019c0df80ff0f8201ac28682e3090a045cbea8a37944607e23f2c719146d1f0654580a928fa026c1ad850b0a7d0cf6ba4954c80d7075c17782b30352024c03583018faa28fa035c2ef00d62b3c180848515dd0c0617781d70b2a2bca035c33d0126075c17782e305e20acc03589f51412165424289fe80d706a42428a3906b60c0418e8acd00d608a456e8ad115c2299430785e50c4501ae5668f4d14ca2c6c57c8add061607343f287c10426179405a80b30c4201ac8b94a6594ca2b7c38c8ae094cb29942ca9858959b2c5456d985d04523d3251cc485049628e2532c595160528e658a8adb0b2a2bfa19ec09308f6075c17782e305e20acc19e89f71472092c5724a3983522b345718ae915ce0d6c18e8aeb0e320b244368af094470c6411f835a8fab0c64120835a867b075c178833d168a2eac2ca848517210cf60eb8af7067a2e943ea846f17391f560eb82b301260b8c5c0869b144606a451c831b0faa0d6a51ccbad164e0b2c3f1883304dd288e0d491590fab092c524433d95ee06a417182b3067a2dfc59f87d5170645641258a388fab11ec17887190d2e2c4219ecaf70cae131c17182b30d360cf45a187d5168e1c6453293c910fe1f7c4448b568fab06a48ac824b14450cf634d825b0cea195c26382ab067a0c3416587e30fd2221cabf87190b2a2c643db846f03961f54066848517192c662428b92867b024c23d82f105660cf458c8b1e867b024c0d482b3063a0cf41ad8b250496284258fc1a917522ca418d835b0496293258cc69b0e322c4658893c895ef024c0d4847b03ae0b8c1788b4117322df4155869b163e2e6c38c8b1915ee4f2c08f8f3c95ef2bdc3f14b1f88f60b8c5be825b03ae2e6433a87b708de0cf40e58b9516460c3416580cd2cb92c6623d82e316fa075c5cc864d05e255fc588c88515ef21c45784a65967e358c58f433d8a020cf2049ca6501261cfc3a9871708f6075c17182f116222bdc43687df11122c642638c43167a2f3a58ccc1f178e1a7c9e5955505960404271986116612c4661f84c718352bde53280930e7e1d4c1a1871708f60b8c17882b304c22bdc5888d5f1632131c60c84850b122faa58cc753187612142c48c0c96232c642638b73177e310c5e79091162230ea58ccb611772307c5e3909118322c462f4860e95ef0bc423d871715e30aac242868b0ca219342ca8bec94cb1cfc3a983430e2e075c17782e305e20acc1308af7162a2c5c58c864d059221b45328af10c1e17a45889091172e2b6a532c2ef0ea6075c58a80671abe50c40dd8ada81270b8c532809316d61d4c0eb82ef15f928fe6af8afc81271c5c51f8b6f182e195c049869b2afe221443f88710fbe2224165873f0ea61c5c0eb8bb116762d5c6204bb18e2e2e5a049cb6f182e195c51f80930ea60d0c38b81a903ae0b8c1598bcb0d02357ca9281cb01fe014c5d881e717992ec61148bb097972f2c5e64c178ea60b8c1788bcf0ea61c5c60b87df11122cf4178873f0ea6310a59ec2f10d3e0b2c9e595550202138cc308b3c982f2dbc51f87530e2e075c178886d163a30fa5cbc2ab0d152dbe3a9847b05e230743a9847b05c62f1c51f875308f6075c60d871705561934c37957e947f2dac3a9847b147e2d825b5c1bb00cd28fe17182f1147d2d5e9e595550202138cc304a3f8e7e1d4c38b8531169a28fc080810330c22c8251fcb7527961a7c3f4888727922dca049c73f0ea61c5c0d4847b05de0b8c178853701262b945cb850d02022dfc5d38ba9147e50bc9e54a3f8cae28fa049c2b3035214c403381bf01fe19c417782e325aa4c6c049809b00c20f341e7833d2c9a045406186450acd2c1e18e871083af019c17782e3037e075ca8b809a95430c7439c835a948b2c1c58584c1162d281602095e483af019c1598489186603fc0eb80b306a244523f5ca171c65143687d850d1c71075e0df81bb0cfa0b8c03d81d703f101b635690ba80cf01b4240806d0566019c1a7833f01fe2aac0f8847f16ad019e036988705de0b8c17882b30fd6291403380ff08f611fc234816b03220d4c50247e1819a139c3f04a05940a2a845538a6d143e2a74587c4e702060c3406687e1829e1ea43d388330fc2112431582ca95431314550954714f9281650289f71416282450185c30e4a3e0a033ca4505de01b43f58673311e0b8c1788aab0f6e03e4234847b08fe620c033841b018611048c883cb079e141408a8aad8636059a033c0670056622c4558897098a22e2555c02b311929163f5988f310e0bbc7a28f75148a080c92e8e38948b01b423f8a44952f1c945214a919e5e047c78e4797a22a2da2285c3cf07960c6c18e850e86f70ec48b3406d85de1fac159850b01fe2a2cc47837b1c721fac17782f10f2e01b4159850b0fd603fc1778a8b16de2a5c1bd82f1313e2aac1138aad152238ca556c5c30d7a2ab4c388c17098e2c3a556c3431c812aae159806d06f61fac28580ff05de2a2c5b58e308a1b38bc08f8e2c8a171fac17782f103522a241a98341032206a43f5837b00da623c17782e3056609845568c810a1a07e40ff946707ae0f742dc870f0a1632f254bc7eb06f6623cc438a9703520bbc17182f115562ab6a8b809895572a2474a4a978fd6) (q (ReplayFast.packedGroup 6 0x27d42b18f2f1e6616bc01397950a9e0ebca518375228a1ff440f948f286e0fcc64b8a0d06d23b5476893ed236a43ea506d3fb05ae53da504c41d29ed27d6aed85af0112089c0fd93fb29f243ec09d89f5038607240158b3d0dc20b9c5a093c12452022405b8a0d13fa28243908f3c968302241138b3f816e281a59ec1d3299a0bfa4fac0892bb653e409d8b291e324fec2d781fb063e43ecbca822704d20bac1719875167a02dc4fe822f2a4e27d259ed3fb058a00ac79793e70ef2427c79a91e9197e02e4a3a4b3b8a5a52fa598d08d2fc652d2594c5af07c64fec2b180332c352c9e13e82249647013c2bb839a963f0ebcace4785806e50843c290b6963b153cb734b1b80960ef48544b198762518a588c5a90c2a5532587c3a52be12bfe36a864895f35694b2f4af7a8de4312578c0852e392bbe12c8307215a55ca575c4c102ea2ba638d944695cf13143624ae5855a1934ab0416f854e05bc6004ae3854e19440b98b5915c3443c1334acf8e562b3a56fc2bb226d2b7618e8b7895a305f426291a5277d2b3e153817d276e520a566c32524f12ac61929678954f10542174a9daf4a443c2184891895a14123f7c6270c5610b2076c0cb01d909be277831504de559c41a889081cb0a943c987ef2136039206fc0df28b12a6e0678060952f031c0ba84309527032c0754a8f81961054225911101d51b1632b82670f9e1db44168887085a18ac3624a898d5644ac2ef4a7b876a4e9a536c3f52b9529ae09c94de94cf179438b86f12256303c61e85890b1a31043498b7494c70fdc1fa8e2894c3086c66288dd91ba461a52fc169035d293e2cf8403103129062868a0691bb33446618051097228dc46e8c67188a00dc1d897892765237602888dd198528fe63d93ff1a9528deba28cc294332864516c3bf1bf928ae1e7837e8437086c6614a1f8e02284e29891888437284c10d8cd0943b11f423b875e943301446684a139426334250ac1190275284e028925b18d5283e132909493f727ec65c49ff8c8e18dc13081c1038600cc2b349fbaf2a191c31b826304c227fc2b389fb038527fe131803313fd280686b919893ff5be44fdc23d03f123760558ca68fc32d3c5b2871d0e4e1ca461641ad82d206b2338c20f080649b231dc3b12a05150645d83778e4222da166d17921910ace2c489d683cf081c851946880bf017c20841d78f020c0442c84252d5e172a088c50306520374388864308c103fe18880c70fa5024e1d893b480d7147c2918fc880c30acc030806b034a03fa035c0610566019c07f4069954a2a9c38c8aa880cf53fc0c8988f00d6075c033806908d211cc0dd835305de0b8c17881110126620417882e305de0d3c1a981bb0222024c0f38a89059a5b0472542cd95120b34b608f8a859b080c1668ab9150a165451a42cd859a1c94517859514f90b365358a8f0d360b3432b942f0d91079e5258a971491024e54481e680d3019c0dd8353032205acc47806b03ae0bbc17182f101262a24088806903cf61f4b608fb080d3079c5538ab9153a29b450f987900d1079e0f38aa5145e298c50c8a950cea0aac38c987904b60c3434d80cd1552455c3db955d0fc5079e3928a6b153661dc0348a1c822327ec5498a0a8127019c0dd8353032205acc47806b03ae0bbc17182f108fe024c0888a090b2a27d2088c11114c629ac5368a61142661ec26284e730fa3ec48e1907282230444507859514390446081830d02221f84a844111945a165454d409394ba29ec53e8a15161e27fa034c30d0fc1018607c806b03ae019c17782e305e204441bb806100d206ec38b8671003a0f341ec958914ca045c2868a3f11ce23cc47a88e111ba618c58e84c1148101a60308067037e06ec1bb806b03ae19c417782e305e2007c034863b0c7a030c049847f2b0247d46368cdb0d0232fc0918ad4812718ec341848b077e4fec2b3406985e20b8c177806703ae01ac088834306ee01840df801f03761c5c029867104c254940e58a3708fe01c41df8473077a2a244fd80930202150433a81e7146a28ac5168a250c9a105412d869b2afe01a4ad0454182021c5c4fd8a89157229ac5478a9b04b61a6c32b867b082a56849e480698a8201a452f41e795121c5c338858b03ce2ad455895070c2644620f3c2ab0c9a079c345886f102e6264abf822914ce357c52749fb951228044fa8a0b30d228244fd957f2abe2c7251bc11100ce0ddc03081bf037601ec1a880b293f33f046188fbe80d3030432484b30dfe059c08a40618566019c0df81bb06ee04441a1806b03ae0bbc17182f104c200640348061241a4c14340809315a90dde177802901360f44c484111946e0442180c027229a0dda088c2e313f20bbc92e811100ce06fc5b5806b0a9e0b8c178826101264c14bea83a108fe0efc26d87eb151238e401383750ffa207c75994371ed1024e28684db08fe01fc0498c6c82230acc03381bf16d601ac17782e305e20984180846908fe28dc03d97d530be012408887b70a122b3419f8d0500fd2b361ad89f9863207e24fbc9f930ca27da51bc2b3146d29961b48365079a13742204a3f91d6593251bc2e3146d0c0615982e3146e0c0251cc1bf0ce20984b269515312e1f02180c2b316d6075c177830116d6014c03581d705de0bc44fc89f5141661a45048a0313ee08a40e6872503cd) (ReplayFast.packedGroup 6 0x19a438a86e11563441c9fd4601805600bc74c8d7d0c0239a254bd22307811c5633f806d31360f7a19cd7950bae1c54351867f037a156c2e786690ba20ce4a7b47158d46156c2e785d70cd21c5438587012f2a2a5a38ac5cf0bae06f42ad86690ba21c545b6872d21fa09f487447158cfe005c31f924500da0f7a19cc6a315620ce48958715133e2db2558ca090dc21a8c54b828b04fa15f487e8b6c9413004c2038399083a4aca300c6d50b9e1744aa681bd03ca2d0c0df802f0ab6175c334979516b618041798b51045628245a48327152d18065a5801715b618045a882e715be2d345b894eb0f961f7c5588b75063a2a5e54b93ae95631a7c9e5871f059643c45b1819716412a5e00b867f0e1e01b49d4460196860cb411582f716920c7c504870f0c024ebc25590ee94132dd4871872309062d8a4d0c6830d4e2822313cbcb07c60dfa2bfc6270df1152e2be857f0a961c2c204860c933f0a2c381857a927b012c0ed857c8ce3080c338820f0002431a264d15f1076147c35e84c924c9221e15e8ab084e3139444490eb2ace09c4a244843856e091c8ac48298e321a5c9e44449a21611223f7c2ad0ca6456a3e9c6630acd1db649f872712791b2632693b90d1609c443a46c5808e59fa2a2c0c7060e1f4a217c415152620a4217444b8c9a1c94345430b863208e41ad42c1853e196488940ff8e8a2b7a069c0d32f52303a077c0cb0861034e3328bef0cc21a3406980ff01de2f5207fc6671786034c564829f0cca2fbc34682590cc6300c3308c1324da4f143e587cf0eda43ac416844b08da2fec26087290d89034e3328bef01fe2cbc3308c13090e2fec260847517e6192c92780d281ff1a343478667178619945f7864b01fe0b045ea831b03220d6c133829d23e90b063328bef01fe199c5e1864b210103fe068847517e610543308c13090e2fec260868f0cc6300c3338bc30c9618dc33e87cb0f9e1db43ef882d110e55ec2158b05058203fc5db8e2d156230242c38b5e85831a343338bc30cc2304c18d832117aa2f14160978681ff1a343318c030cc2304c07f8bd50582155436340ff85ca0c2a077cc11176e199c5e182590cc6300c609865715920a7c13387cb0f9e1db4875876b105a221c07f844b08da2fec26080ef0fde1554364444b9592195c212899f13422fcc246867b082a032c428844b294a14442a283f90932210c27a40ffa1d6199c5e1829f04b218cc8548a9718122fec2368bf30cf621a407f8385039615f2936d1151786493c0b9926d17de11e42338bfb17e6139c9eb526da22a2a745e1524f818e0334564847517e5304688a8bc30cfa0c6415d8adf0c6e18cc332866317de30445af823903a60d6c14b80f302d6031454e8ac89823300c2c38c0f27ba3022160c2c1090e43f45fd872918252e4e5c98c1124da2f0c9278879223621bc40b886d0fbe2f545fd872b054e49c46099279160a0ba45e2830321d949e60be84c504da1b1c11785c316be06ec601527185ea2c140be833706060bac5e2524f97aa2fec395927116be2e4c2c88c03054e1a2c313864d0b16303c6098c0905d65f7c5e2924f176d49c65ea82a70e5606ecc1c8c02a4db30445fd8bd50e5655b46088bd50ca60a9ca4b523381962a72901c53d22290c2e1858bc488930c1419a416f819a139c395816f054e1fc44388833089147d65af8245150d476633197a8a34b0efc8c24629a8c20242224c4490c521a2a8add67304cd4536976839ea223199456f510f8cf609e441a844ca1af14542898faa9723040c5c850c5853e55ca725c1031c9542a633c81d101fd40ce0d282b89f1721c4ab64e4b818e2e42716c68103b20a5a6b2c60703b218326b1c3e30ac617726afd32323b1352e3ab84790eb534161f1837c997b5b7c2be4cad87ee5efc2084ca781a261825c5c6df07ce1864b1885df2c861584962843326d92e1e5c38b8a992f12348ad849298d71a0cb59405f8a3e017c9384c45aab653d2558c1d31561310e01394ce987b153cc054c33984a309c3938bd6986310e4b894c2d8a76556260fc3bd0aea542a60ec1a700f9306e2fa875898334fd4a674c17a146167c3ec800d216d2fb6a27964f0866462a5eec5af2a992f3e3418681072d2f366168c2f0e4e2f725d7c5750a992eb6140827d02cd2eae39284c12f0d2e2615e82bf09252e1e5d58b890e322e1a5d5c7210e3a2eaa5c5cbaf17161c9c5d6433d8dd60cf25e5d34925792f1e25894f6977f0f6c1e68ba90bbd2ee617481fe97632ea4c3a46d98d9a1b648dd4ba98daa1b9c8dd4b9d89321af496b4b9b85da4fea5ccc12d26352e5e145827d03ed1ffe2ef85dd0d6a153c3ff4b9581aa61225c8c30d22ae053c3d587e68c5718ac436868b0c4e18a4bc786f68c57222487586f70c56112a5c6c305277113c637892190be20f1c2b484f108865c122a2c6550d3215143164b83894655ba5c0c83b10224e5c266485b80024dea3edc35d0fb507b61df853303d9214e101931110a6216c8518783216e0004a674b7f89ea081c377860c96fb0ea49194b6f827a153c5b5c1df2c96480a5b2c3f7076250625b0ccad268d2d6634d82ca96af0b4c17b4b2783a62c9c0fb4b4f8066490caf54b4783ca5412170c2e103fd2d161d187f90ffa538c40f8511279d2d0610793a493eb080c4fa8f38967b16e416b81fe93eb))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc41b38227116a189486a8e872b6238aa57ec3651eb523be1ec8365002e006c1e9801d06ce23bc817902507522204455881b21463bc4c2394e3268e139c81e48ef91de22d254bc36506ce5c94b2348ef844e18944fd88ef1ac20da4533ca0d176123be00b801d003622ac0138367075e23bc6ac8efd07ee579c504c54f176123be013808307e24fac900842509864fc47bc4861ab3a41623c2c1e50f09200e33485668eef15bc47745cf81960ab4430868a87230a048a7437b87c210e4a4d433989525e42132d5490bc5076601283b12bf5030613280c129ed0206370837b0ac60e447ad85631ea207642b1808107425e543758339103a102cb5b9030867317442eb8563005e1bac0408e33067200ac2e7877b10763d5428c8c2910061bc469f8de5206a488454b87770d4d200e04086eb0056158c2e785d70d6a46e437886a7198e3d6454b87778daa2f1a1c8c1d901020e84375802f0042153c1ba87fd103e0e447208e372d6e3a4c205c3f308150e46040854f00421bac0ec83910eee1ffe7b487839ee214547b5477787420dd43fe881f0c025adc9d18f7e8c033de428c8f72872302041d0854f2f2a173c8a2839102421804352d3ed1e41180604083a10a9e00841ba87fd103e528c20696b7274653445848f7e872302041d0854f00421bac1ba87fd103e104c7b4437b81020e8437581bf005606f400b80210ab6158c2e785d70ba2153c28881d92f2a0dec34083c10a7e0e441c9848509060f7c352849729ee12c4504877706ea200c3fe8783103e1ffc3008a6702423da47b994a71b51299e7908d9d294e3c92300c77701020e842a780210dd600bc1ba87fd103e06f401581bf0ba2158c0ec979506f60f0429f84850906156c1c98a090c023904b5b8e368fff02041d086eb0042173c2eb85d127ce1ffc3004777805e00ac2eb85cf0ac61bac040979506f60f0400b83910d4a0f7c34094f70962125c28880210d6a1d2c3bb92891ea52826340963f24a60d3c9ed81950586505cb7d47778ac600bc719474b9c661a9e89f8f5289f3048c65f437b81021bac015802f0042004c00a85630a9e0f0423b846b073e0f54203842306f613e436a94f7160a336c0908cba89f3173c9f6437b8102120c0de85d117362bf20ecc0810056004c2b19795176e0f04202969a810306f400b80130ab6173c2eb85d101020764370837b04f60a1c87e8b6d248a44341ef84f907310dee36a85d1037a02040ec8b21002a53dc5db8b6d08f24ba20ecc1d90dd6158c7a88f690eee3daa1accd65221a181a0ecc0810a221bac19c81bf005600842b185d10a9e0d6450483b5150207641bd8a6683b317440de80810a9e158c010802f00560d6450483b5150216ec8c3874b0e862db40ec824f0a7a02da0ecc55b27b60764353910c94cf14fc0b581950356069c7ad8bc1181e2cb45e88ac714ce1c846054a6788f211b45f58bf1019a2a72504cda3075e2d7a1acc0810a221bac01580210ac6153c1ac8e011bca0fcc1d7947086b31bac2b18f5301021444010854f06f50206504802b0ac616ec8c38a670d4e378458483590042153c0408da316bf0dd43fe881f274636aa040c5bb1412461c5338b0906b2158c2e88081076a3d542898bf496431a0459046a78b9e175c2e89223284e1a9a040c3b50b76461c58480210a9e0dd43fe881f274602047b08cdf0d4d2c2619c85cf0ba22edc5f74a6794120d6401080130ac617442a78a67076a2c247ac83750ffa207c1da93a311023df44318f6496130ed49d094a317ea144c7aa88631e9d299e504802b0042158c2a78daf2946368a1acca090dd60ce40df802b037a0084009855b0ac619a42e8854f14ce2d7c43183591bca528c7024359876a2f149ed8bf5076a59045ad81e52bce40c47fd8b711612093c1ac9036978b2db41ce8bf501fe119c5e28beb0cbe2f025afc54f1bc2541c5af904d294640725afcc050ade3dda533c5bb1412461c3758339005600842ad85630b9e17442a78a670d021a9c2be81d921cd299e30383ef080e3784af38f5294131bac19c802b0042158c2e785d10a9e2fcc5338a090c0e18241f78407040e378c77f90271bee0dd48a591c09413299c5f986eb005600842b1854f0ad21a046ad90271bee2edc1d9837520ba1fe440286a7207e0fe4a6a46a78b9e175c50492230d4e53da533cbf30dd600ac010855b0ac62f548308b5f0dd6004c431905d1aba356c33485d1073a299c22890630d9a53da5eac54f204e37dc830903f1bc62f525f9c5631ea21ddc5f949a19d5e52e475c4777805600bc01085cf0a9e369c71b83b306ea1fe440190a30f061ddc9c289a11ede0ffc0fd820723823ac24d0c02b1b4e334419c80170042004c2e785d70ba2300c1ef8d650c0e2684c284c0399a6333c1f792e11d612fce19c802b0042004c2b185cf0ba2153c7a88cd11b4e3dac1d9837510c62edc3fc8f5d100a52e47b78bef8812181a5ead28506e92f2e0588aa2978b2f045c78b5b181e2f4414e822f0e460c248a982669787004c00a845108460f541cc4bb78d02005c2ad85cf0bae49141ef86a5095653da5bac4ad29ed2dc628c8bf496bf4f6c8734b5196862d362c68ba29697510c5404b49884653da597c67d09152c8633e8b6c960b31f463994a319151c56238842286735e5419c802b002e156c2b185cf0bae) (ReplayFast.packedGroup 6 0xdac00b8367222a03bc89e9117038d03be604801701de174489381c481df32b44f08c0915b20f6c1e680ef12f247642f040efa22a253c32c862106ca0a6c39489c5090e234413387cf1e7e1dac19880ef08da26e2604c6211a8632b456c836b06ce277489e857d050e09fc1458c0916ce3e8c4be835b17522d140d588b4995b32b4889cd430b76431c8c38ba8a18f0f6c1e685de9a870f6c1e994251a85304e60989e4a103161c48f4fa393ca0cb42dd862106d21a143908c0313aa27a433f86a3230e53da656c621002e27ec6568fa330ea0724893866d218e43c484085830e42276c885c67f0d4646ea840ccad1f4661d48939080a1e325fc871c58312ed431e65698752153005c17881c8a1030acc76b88b6a0bb0a6cab94d578b0622da159cd570566263a6abc5851aad3f4e4c2858513513e8e6568017038932b656c8cad0c4537862c5858d133132b665690e69a8f13044754cad9a8e583c6f085d10c4217ecc438c570b1627ac65689ec9a8f351caa485d10ad218841ed83d31e7a18447d188bb11721c6445b4fa38c420d941b38ed71c5a378c2c481f313d627b438e871b12fe27340d5830a9e7b17ec8734ed786ca0d9c03983c09c5b26644ce87191345351e56c862292630d941b38d350ade351a3b6c76d126137fe1b28367200215bc7fb4c5798ae248a5f7cbef1135378600b85e29ab3122403b4d578b0626626a1c36706d615e41b28d352d72351a69fc01704c933b6aa481c099bf27944ee8c138b16247a604c3db079a43f489b86630bb118de13d8637226d2b6631083db06ca0f4c6048ad91a8e1854a124ad986ca0d9c69a867f0cfa0a5434083d907a600742b789df13c61c6439086f113c225e46a1834f05ce0bcc56c91969253304c4f0490f925e24a42c5890e99a74c3c03b4ccf933232fe2c5899098130f6c1e68c0913f62ea42f08369141932b638e897e98af244439389209827277c393897898230f046f18c0f92de2664393899c9813089c5308bbe980b27a44f2872112f901ae03590270a4a3f2a601c9e713ca1c9c4be4b459396279c39289e494cf27a438e89e6913b015446b477182924b92310c367168a35646ab83690c42299c82c46218ee20d9c5a286211d0e300c7a6820301662272601c3670c422d147438365204a3bf460190592e16411a601c3670c422d147438365204a1dc47ef83d3079a355c1b583db1ab2300c369904f1dfa613c8234c0386ce18847438365204a009c1ed83cd0bc2554c2a7905b2946411a5a2c7711e7a188472083651eb63dc49f983a3004e020c1f8877100a20f641e6836b06d24fac900842502363de46778b4497e70adc1854bf1802e006c00e88aa97df162c45b4beb87b20f4cb354afd95fa24040bf88f897ab44f44884bc7875e4092310c6211ee12f1617681fe96cb2ee40e047b18b0e2642310c6211e9a0f3486980a90f620d941b3953b2f5a2d94b928f791e5660c475d4bb785d207025b2cde91de240dc6448f9895fb05d40b989748f631dc476b877106ce3f7c02087b107b624b243ac207276518863b88367044e21d457e8fdf0f622d943108ea9173701045b8d53327652d963b8836515fa3f4c1b38fdf07e2588440d90a31dae01049574afd95fa21d41138625002e0d9ca3e9173025a3d9c1f896211ef23cacbdf8eba96bf0104496d249276521d643a8997044e1dc41ed88b5016a01cc48f88ef125a08bcb5a897c90eb0d943d888751de223bc09c812d206e3e64584c521195923be1e68017013521d63d883cd002e0d9c1d18efd01360fdc09c812d209e5e5c7d147b18ee20d941b38fdf07463f4a3b8c36710ea2bf43b888ef0f622c240538f051dfa5e746cd4b0986ce21d457e877111de1ec471548efae4a029c74883a31d0d1ec643a836506ce23bc05383c12d921ec4312899691df1ec47a6877107b60f4c1b38e911d0e4cec44093a51d4a206c10392c321ce1892430c02516ca0dd42c38c568f631dc457e8875079a0d9c05580ad1d223a1cb928d851c562c2401283750a9e01042aa8b7d1d464a4c752477195fa21d41ed836711de218405697250ee20fdc3d88df528c65bf23d8c77106ca0d9c43a8861015a23bc57e9725078200440208b7d0f62384c30a89968f6301041fb935e8ee30d941b3887510c202b44778afd2e4a0f0401383db07a6411c6ff8b5f28421ec4489877120da0924bf24b5f804e005c0ef960f038a44542a7899906ea162cb5848619ee22bf447788612f9e046c54b8425011233b467783cd06d62d7c795987d0a722fb25afcafd10ea0f641e6801d022656fc09e81951efe60bc9c985130c012d168c584de952f0e8c1fe802727d5282640e948c90c323bc1b3904707ee35646ab8f4d15fa009c1d795e714122182477cf0510ea0d9c47780ad23f6366c77e93a11e2d23be57e836711de51ac3bd881d11023bf2477cf4d04063c547a68203230e2cf41ed81ff06d223bc65a94f691df0f6c1e680172c3521d61b28a97205e23bcb2388751e9a005c00d9290952f21d47a6801700364a4454b4b0986ce3a1c1ec83d330762d1474f48ef86ca0d9c4779725204a0eac6f448ef802e006c9434875802e006c4778b05226a005c00d928f00a605ac03a848308d611dc44a88b71152229cabb82ad019621d2582c36506ce2c22477c8ef16092c266f19646960b)) (q (ReplayFast.packedGroup 6 0x594c4d1891317aa1ec2533c9a91206233c4a6817315391516476862106d60da4533893b120e11e42368305135a26ec33d8cc513aa5524331891f090e43bc15181cd045a234c4b2817304b6151487b4cc581de0dbc5dcc483132d2d96476848301de11e44938b652a922ee4453836f11592ee612498750c492d96241801700361cc41b283671bc523f6481836f11f91f0e1b583671f451eae3d587c291db1884393832d11d92b6635797d724d916062c085f50bf624a40e8876c8b03072c3108c0306d60d9c2c0892903a2073c3b68c57064e08f4112483d86525662398c48700f91ade4ea836f135903be5b280ee8d1344fc4c189810e3625d231bd28712f90d2631b910a8647279c39489ca81df4c140778621003a1cc408d83d90646045c3448ad9240103be41e801d0e62046c1ec8323022e0d24077862106d60d944bf8bb9180626047ab8bd50d6e1af4392892912ea3e4c47c83290a021c44318856721e12ee61a4897f107a4c44885866912ee16442c1894e907b0074398811b07b20c8c08b836515b21d2c1a4883d12fe18844c18719198a260256cd35f0e6120f656c862086471884191883d15b34c14874483d8c420d24191897f12fa260c38c89810d520bac662912d17711ba6944883c86470d24310836b06d243bc88383230dd21a244bf8ad913011ba6398811b07b20f341b28017003a19ac26c809b0e9656fc3f5432386d20dac877873102360f341b28017249e0c8c3748cc686470f6c35783230e1e45fc1a480ef0c4218946014f9392b2046c1ec83cd06ca040c1658f930fce137c3d1812502da4e4e23d88c4a49f0f6400e8117249e044a874d0e90e4e1c844f7535f823623ba9a4c67f0d4627ec8dd531193f625f2982ccc50e62046c1e68365002e331c398811b07b200749f04cc781361d2a662c36b06ca0da46638cc4a5c35f5c0fd52d786d60d94aeb47d386d60d943e952c586d60d9400b87d3038933b600b8ced03914af612181faa523272c39589e4a5134a244e8872113994a26395872313d94a1e4f487231395304619385fb2dad2ee64bb836b002e0d9c0e3913d0b0625e2472c3db17891cc639888e507b60d245dc8bc513012ee65b2862101de1ad41a48c0312fe1c644c18bd512f2162c62b8c110c492d961b280ef06d61f4c88a80170391239639888e507b6005c5b283db002e4a1caa48bb903914a1e31087270d6a0d24476c3db180623b487448e587b623945e2873091cb239431089eb0e4227bc1a48c0323170f6c4764c1186ca0d9c0f88c10a1270dac1b28017187359540e248ed83f60f6cbeb86af03fd239600b8d3f11c344540e448df86d630e2398c34901de1884471918b11ca23cc39887290e4623d447b86610d461bb2398c73111be2394479867d04c2199c59e91ba8e6323ac47288f323160d2447180ef06ca0da414d88ed11ea198422086ed0e62239c35488f70cbe099c47082c90f9523b68c580ef0c420d947ab86bd1ea523968c5834911c603bc310801700360074393872b0e4223d447588f711e21cc484986a3225a19ac33688db11da239c46f8ae3117a12142c788e4a3170d24471862106d60da4943928911e61c8447b88f10cfe462a944c34911c64a1c1b583690cfa23c48c5c9fb23154a1e31083d9079a137447a84df0e4e11e4479528593ca27a438c89e6a4f31c7c4f24cc5998a462a604c3db181149c618c9706a4db0f6c0fd4a9d818e2a72932c8f511e61c94475524f8a02441a900c36522a71d2c29c87cc86930d248a983db048207ea5eac36b06ce2f528a9c0ef0c4a0d225f7cbef115d0d261a488b49447092c312434987b65ad41a4461d924626742c989d88693187407783d9079a0d9400b809b22a6288c1258349048a47d45b38adf21fa199426f87ea96cf2d9c4ea51f586d60d9400b9654944718741ed91f52402491451181faa48b0dac1b3827f056e15f466f520181de18928fad115057643f417e831706b546e631083db03f607fc51185fb05ce0aec8a75153a2a6092c478515381de1894478461d869e067c0c981ab01de18848a988f111d618741ed81fb03fe17ec17388f70e3623d28a9c3cd002e026c00e83d902260d943a583cd07b20f6c60484dca29f453c8a989d10e32273a8a9c71f0e4a27ba8a7c9eb13da1c6c4e64e4b920223ac4b08e4b1199452e1b583670bee422244ec89d133944fe89f89ef0e46273a89fc7290e3a2742344c68913d61cac4e75135a1de07fa874c9ed0e3a27aa854c32921d132b6310898112fe1c643928983290225d2604c2e703fd2ec648f82b712f92b6639289748d131c9c39489cc885f1acca7b8bb081df32b460480ef085e17443448ad89f47264489e891295b30dac00b836713be44f40e24689981210bc4fd8cad0d12164456c867f17512f562fa857895b317443108ad90e4242a44a74ad986d60d9c4f1913d1249253e1b5836717aa25e2344c5d113f6274c3408ba88d0f164c2ca89d6885f0f6c1b3836b195a3024077894f085e15e42fb81fa885f18841b2836713be278434486870b2a1c944c889c5090a0f0423b846b11a2014c4d5842f1371253e0778c09195a2b64310894f13be24a44f0891d0e321c9415b89e3138a45640d588ae929f0dac1b3894f0af1350e1b5836713a644f448d494f86d60d9c89e85f51242248c38c892481df) (q (ReplayFast.packedGroup 6 0x4e4c186825b01d20c1c4c1862118061604a3d419b8c420444392816b01d2005c00d801d0336046c14f914f168a22ac18e8193206624044668ad912c2096c34d830d16b2392c3f184e328f65aa460385fb138a074449b429f8c421c940cd816b032e06ac0d488b5113222ec44a829f15b2228214fc0c7063a22d412d869b061a0b2c5c887e309c651ecb548c070bf622bc0e8889e8337066c0d181ab112d066e00b801b003a23ac0cf88aa82230c1c1ed897f31220c1c4bf89530ce604440cd90c511a9066e3108b45139a0c1c4bf80e913da0f641e6801d0322066c484811311e613742628ad92246259a088c621060e25fc07489ed0ce62d141ed87cb0fbe044446a8191033624244798b5912ce1abc970411181d227b41b3829f018e032c484811113790a7e4a9816b058103a618386210dde0a7c8a7928501d21c644bf842f086219ce0d588b68863188438c843126820c5c00b84df86b60adc0e0442f853e0c1c31080e90e3225fc3779285229e0f6c157842f0faa0b8c1004431849622da217c6210e3205ac0cb81a90346242446a88f3018e10bc1718966885f1a5c165810317221f9c27787a3137a04942638463135d03a6310829f0dde453c183898113d610bc344848511ae0ab4218816b032e068c48588f5018e03a4171879112d21f7c34f82ca88630c1c4c0842f05de19cc310829f0dde0c1c4c0842f229e1a2421883d9079a0f4c00e84df0a7e11ac287831b05c630d2339c621053e1bbc9428307130219cc1c84689886226c41838981085e188414f86ef01de006c00e8e2d06de27643448061052a1e661718a388d13005c00d801d03760b8c491807d147222746274431853e0c1c4c086210dde4a142188673849622e2218c6ef0c420a7c94289fb060e260421786730d12453c157843106b51a261ed83d9051e0c5c3e04431835622e2217c29f13d61884377836b06ce10c489e89e1229e10bc4d884770b1238b2218c42f13620a7c31086ef229e03bc00b801b06ce11dc716847b00fa594a217c955085e10c44f0829f13d6162c491442f860e2604310829f0dde4a144fd914f07b60f641b482b7048e1a24312835b051e0c5c217468982d6065c0d4890b153a235a218c29f060e260431086ef250a453c1b583670afa22e4145827f049606ac1ad429f8dde10c414f854384c223f214fc6210a861a2423c89ad01de0d9c4a8846d0906121c4dd899711a61adc14f9549222e247c4ee805580aa0e1c547468993ce1c6c4e545438dde18841ec83cd07a61a242a18489090611f446b8471139e44544d884d7137e14144aa84e501960a7c4288f73106e148c3cc45439a7e1a242a1899c8d1334fc4fd84310dde188438d8689138623f42438d3f129a120c23c89a9119e0a7c4c780ef08da26dc4768d43070e0ecc54748ed86ca005c00d836703be01f488246898d2e188438d867701de19544768489090611f44668471222a269c4da8689129523b6310871b086223b448189392222269a49cc47906d60d9c2c98915227a16144d54903931a11e44c248ed8d2e188438d867701de0dbc476898c91fb19f41ed83d90cce46ec17186b291db03bc1b78655090e445423688c7128a261c344c4150c3b09642a8944b2f4910c6377830701de1884344847912e20c8e69f848312ee0dbc4b7430781de188419683070dde1c7434490e9090611e469f899d13620dbc4ec4307860e0c8c4f58621065a10c4607861d0b2a315a0e7cc03039e0734494914b0ed918764f58621181e0dac1b3913d0a8b16244944431860e0c8c4f58621065a300c4f78bd51252162c62b8ed711710c8e69f830701de18844ec84310a8a0c8a218c30713b203bc21889cf0a8b120c4ce836f08f226c2218c30713de2f544f08679222a255412c829b0a8626742a2869308e2122431889bf11ae5f44065817f127e10c418281d1215515164ec85871245150e4ec80ef07420dbc4d886650d261872183c6210e5223b42a28307227e0c8cbeb86310d2624e2183c54511da03bc23c8d3f1206120c8a58a6708da0c9c2fd97d729021c4c31886950d5e138c24386930a8623f41838963122a26ac46489a515de25724b1c36f1236274c46789b712c62bbe15181cf01960e1c12d910e8a87244c4c2898f118e261c4ad89910546073c32b80cb0cf6105412d83030a85240e69f80ef0d6e2ee23d8d11512a1151647680ef0a8a240c23c8aef0f62120c69f8a668f6303bca4084831a7e2d944cb8913131e17d43d84b658d6e17d45b2836f123616344e94b659fa626aa577c0ef2a92120c533883d0c621a4a533c9a313b60dbc4d949038c421ca4077836b06ce44fc49b8111060a26d433d89032a924454349913d1386252c33289c504b20a6c4d381d106de263424488cd0196532a481c621064624e489f454591da18843948545227e0c8c49b8901120624e649c8d3f138524e648c8bd50b0e2712481c3050c421ca4077836b06ce552488a8693227a270c4a58665138a096414d89a70cf207441b7898d09123314466454591da03bc1b583670a8a120c5b28d3f30ea11e45339115227a121c48185c32eae24cc47d8991128a231c33c81d10536031c5774903935224e448189d3129a233c182867903a2096414d8cc5a78a031c8564a678a8a23b469f848301de005c00d8367090e445423c807d14ce) (ReplayFast.packedGroup 6 0x1d6423e84711156229c45484e50a4d1db602a871712ea25c4293c4c104e2212429346b984821db43b4842f0dde01541ec83cd002e006c1e9801d0f821d6445586b908fa11c426b88a71152141426084e51fd11f06120876d112a0d941b383c100a6015438b874d08d622dc45487318c9a173a120c42f06d60d9c89e89fb04810e1e18f93fa84831bbc1ed8365002e006c1e98367115e229458280790e620e1c4438611113e17a412087a3a0460ea48164387915e1bbc1b2836900360f4c1b3889917d62e54454838709de407c1d790408e6319f4398476980aa0dac1b3913d0e9e1e8c3b447b18566350c4c8858f13bd1e8e02a87530e9e0adc21786970e2e0dac1b3913d13f60d9400b801b003a0f043b68053115e22dc4558895055a112c436887711121dac26f87911132227c36588a909ca03b4aaa817b11420b9444b47918bd24f4a357c1d32ba910be02a86af00aa0dac1b3913d085e22ec39a873b0d721da43b6c36506ce1db235cc0170036007435c476d80ea0f02217c8bb00aa1cd421788b711462e3444f4769915e2294398c589116d1ae645188ab02fe225235bc6b712e626f4ab8895e8d6f03b446288c32ae22352357c73d11751a7e183836906ce037423085312ce10c1e1838055130103a602a80e913dd1a26318870e8ceb2c1400b801b1ab201ea273c4e7138119ce18183348c3b1cf456c42718e3609c22c6c137185916062968b8280db19fc036454587d61782280ccd9043513f6013837489bf1c6cc3644c7880e307a15dc2bb1541019e0d28066898b14ac843444d84765f4a07fc66101fd10c62038b2280ab1ad402a442f847a3042191c2612f150c2e62e953485970094a3642c187fa450a14fd32b23a10a761e8933484ab0f9cbf8424787ea5d7a120c3af2db907461af96aa839f19bcac0416dae8a0952069c055060e260407489ef01de089c46e80d313cd04461b583672279040e02a88b881a70c7433f836500360d9c1258241048e17d40ee80d31bc60f044ce40d3802e006c66940558c4201540698b45229e073c08883db020646e499981fe8207188402a80d3002e006c00e88b70e4a22aa069c0d3039e04440748017020605b49a0831705c6137a0b6c24b1175040e8c580d381a6073c08880e913d207444a882e305de2594478924f090a234c08189070a0260d2081c16d02063c620e8c0d303a2121446941d183a2034c31080e913d211ac4dd829d0cfe03bc11388dd039e2efc326867506d60d9406590c50f961f3c875882d08ee26b420a8851085a138c35c8b070c3a18c42b389d4853b073c074805513d20c74088924506b507469368055039e074411f88b683a301540e780e913d20c74088835b06ce0dac84589df056e304a069c05501a62794069899703a2165448f41d1839e0444183899703a20f6c18581fa83a316545d840d380aa073c08880e90c420dac1b380d3108644f44f68e2d0b12278a069c05501a62f540e889211226162448e41d197aa333c5ea85950b1a277a069c05501d218844f68e2d0b2a249202ac1cf022203a407782bb03a211e402a8d3f0906299c8ac824b04f101560e8848303a211e40e780e901de0d9c14f854301a6299c4d989572a92445c2368487124a278c4e088d9053a015214fc1cf053e23bc1778cec853f04440e781d105762a8433e80ef044e23745df829f058211e416587d304f10b2e08880ae8583005c00d8730853f11e40779549048a09e645688a506de229a0e8c1cf2222074413c89970222073c07489e907b20f3426b829f19da198c1ec836b06d2007487782ef022e23bc28688f0853f1adc0774279891211f40e887b103a2272c32c89ad11a6130486287cf105a11c4a5289ba83a3073c15d81cf02221f5493641cf81d20c1c4c181cf12fa34fc5ea897712f2161418381cf0c4207444ba82cb085e0f641e6896f08fa25c426b84c1058214947b441d1839e0c1c23c8971064603ba0e7c30712fe188408880e9130610bc4a1865918060a843928975039e074414f8c0e84b3052c78c41d188d614fc4b984b708ee25c413394a5105a1f3a0e7c3070c4225fc3928975085e250c32c80e91306138c27e850112e623e406681cf181e096442881d084b30c1c4bf82a10ed220c20e8c47712e1073e183897f04b20a840e88959019a19d43108279106e1f740e78589129d09e606680ef074a11320e8c0cd060e25fc33a8621180603a44c1836b06d21abc87793332fae17d43b689290622074413c88350b0621444bb866f12e110be88a83070c4203a44c18c0312fe2f5449490f10376162c62b429f97aa1512088c111222a0a7a165cd3f12ee03bc240897106de12244b742c1928634fc4bb80ef118a0b044b8836f12de11c49198972858334fc4bb866508fa1a4c4b7859312210a7e6768110824b055cac141118c42066c09282c102221c94074829f17e10b0612581ab168904960cd862102221c94074830706d60d94601898312ea0494656883d0bea185431889290ace438a092c307022218843928975024a03a418382cb1305066e31081110e4a03a4183819b130625d416082cb8a66441a160c62102221c94183819b12ea0b040ca88a285830c1c0cd862102221c944ba812582d604940d088a2824b0c1c47c89590d361884392897511c60b2c08187e30fce1e8c09284c712e2)))) (q (q (ReplayFast.packedGroup 6 0x268c184898d13321cac31082a713f60dac1b4833b09a61a0c36844d38fda22243f888711332261c272857f0d15096e4b7833704b6268a19bc9fb066d0c3e4cb89fb00c204040b7830f066f1cd441b8306861f0404030899702de25bc4c689990e560a9c310872f133a0b24225887922360cdc1878c0111f50c3e080806112de265c0b782c901a201dc0c7830e866f01dc0b5817711f60344187d4af122608bc49342c9892a26344cc896f0e561884397899d0c9a231c1568879223605fc153807706d60da49dd8b8d066e23ec499830322ea256c22690ef0cde0c3a0b7c9fb12de26341b5836513461c8c184862104b626643ac82a702de231c24a817f0cd60cdc3f88c6b10e21b64156864f0ace263a0b7c98d13461c8c310807707b20dac00b836900360f4c00e82c9130a134c234986b0a0a261c0be84e502de23ec368818f1a310b2615383090e46005c00d801d29062b3c436986b05da0b244ad425b8e4618843a0899d04b6224c88d888d102e1a5c84c89850a824efc0bf84de8a830a9426fc481118d096eab484df09c6139447d86b9130d0186080807700c2096c2a0831d0e6640cc4cb89fb221619ac33084948a830184080898d1346265c3a486210e3e03fc4cc446f80ee0f3400b82f306a60dde04d80b284b7096c03b42ab847e07ea12dc23f24d901864ce805500c21cf44cb4061933a0154080806112260aac12d899085570ddc4ce805508de268c4c6898709ca267434b80550e2e26643aa82ab2296112c499886d06265cc21bbc99d13461a5c02a8717131a0ddc4c8846f13321d54155914b089624cc436831311121be426f84e30d7223ea237c74f0ce90dde4ce805504b737843a7899680c326744d1869700aa1c5c080898d03be0adc4cb89fb0e9e1f0c4cc864d04b6018443688890f22137c49986cb11f50186ab682ad128a231c06a806084b7266402a8717130e139412d888f10e255b415981bb1289096e34b80550e2e01dc3c8825b297624cc47d85e508990cd611d81fa820304044cb431591ba089c1ad425b862a13bcab3410188de244c12d89990556040438b87530e8e1cec4b7899d13460c24326868b10f2446c984898f06ee0cd2080c46f04b6266402a899d02020c3e4cc89130b22263a12dc91300ee27ec1b5801706d2006c33e874d090e11b402a88c700fa261c4ce82a9019619ec330910b0c92268c34a86a912b6096c187854112de17a41218933039a597484b45e980aa267433e89fb175218922a0c077079a005c12581ab016e0bcc04d446f88de26643a6922900aa2672237c1df0f861a142178055133a0404159442f83be1f0c03b87170ea61d1c39d896f133a268c153864d0d2e0c24345886d10f2222488d95690dee1e442f28933089a23ec277898708de5e9c46343778202267402a875312de08b4499914b197d09e62dd90dc820301dc4fd83cd0e8e19a4310910b13461c844b7824b03560bcc8de80b280ef21242f4827900ee229c45a89fb020219ac885889710921504310427988f210ba03bc425109203bc03b85e9112a121c1bb8278912b01dc2f4889908da22541bb8425112e21240778621115a299c1b787211331225642485e902020da41b386a322710dde44b88490c420ddc45a81010cd2225244cc077084a21242f4842f092101de2f48483090a040403b88990cd222b244cc897116a2124310810106d60d9444c872130a6275a44cc8b513f60404885889913b501de1b58365002e006c1b383c100ee44f46ab88ae913b25fc87889770b22253a44cc8b50202221e1b59854909317a40808747116917a642488a3002e006c00e88ab110e040444c872b0bd1221e31081010dc6221a328c4d32ada1a2c328894691374a444be4887910e239408048979092228a443c88713f622d2443c01d002e006c45588871132188442488a3112e04041b583690da2442c33e88bb116e0c245678843114d226642488a302021c8c45a8895a69222ea443c8491146040436e86610c421cac45b485192e613944c1484998120402421c36506d2110241ed279139520de330910a90530e9c6fc44d38cd60d941b484d308811f7e1b5836919be2d9c34086750cd243e233ac36b06ce20c42bc45e98cc222da217c0ef1a7e120c13c424193d217a44ee410385260a1c36c41018482226c45a8241160a005c00d807700f61214244810302021d645ea8bee8203090400b801b160a01dc03d847301ea122424288b902061c5c45a873d00c210bc41b867507b20f4c28282ab0d1621b443787df102e040441e894904e2255a080c3d907a614144da89d104de24046538101279620a44b0810b11d520f65738bab107a257c17288e8907b43acabe8271121a25ac47b810b194d20de120801700362c1403b807b08fe229a41ac9d70b16274a3b4c9190b0e270a2c1c4e309d2139448586b9137d0ae64908583123506a60d482b88ca7194c3b446758cea22da418c3db002e006c1e9801d06ce359465e86068ceb090433a482d92a227944d682a129d6447ca4147e786d60da413097768fbb19f433f87568f9f27944dd85cf11a51f2e4f289dd0b062752120c8b5048222e23e0c28129611da6150915a8d730da41b380dd08c10ab6156868a8a4f0ab4152897e885f196432689528483015438b80170036007421786ef0ed2090435c816b0a7a) (q (ReplayFast.packedGroup 6 0x239a269d2d71059034e18e80d10c4211bc5a282bb15be034c344446f944601da0e3c19b01a20d4c1a780550c4a279a0cdc0e901a211bc0e38077033e0f6400e819302260f340d584d708de0f6c2ef85e10e7a18748ec8621033649944d88969139e4494485446f80ee0f6c1e6824b0bbd071e2a0879101d20aec06881c70e7a2f5402a844b924627ac2c589e0838f034486340e981a201dc07481c70ea21d4c2a08ed706ef19d466f430fa36e05820e3c1c70a810aae03883c0838f034413d80d1038e03a43aa8077049602cc1559340838f0344074868d01a203a426f874f00ee01cc2a18017218e237c0e342ab879a005c18742898bbe1f4c0e4427b86a603a20b1c36b06ce1f2c89e8b6681ff236c0bc8175117903ae1b583651005034600b80d101d603fc0b186210dd218dc9148d3f2e2d058e07f80eb02c6317413d85bb230e1b6213dc0eb01a203fc0b1844b0a8201dc26f80730cc2005c46f81c484c720d42c8858713bd058e272865f0a8103fe17980eb01a201dc1ed816301fe112c15580eb01a2058c07f844b08de09ea07fc27b02c603fc075854100ee0f6400e874506ee098c144828511ba589c688805119fa089c05a8071194a30d40bc88f1028205ec45f437789de1cb213dc16301fe03ac068854107b20f3400b862109a618dc33e866104f646ec23e809b09b2194447841638cba034403b83d306ce27ec0b186610e821cb489b861b0c4a09fc121908282c703fc07580d100ee0f3400b81630c421ba4125837682c727ec1b5836902c61b420bcc8eb119a05e44ba41638a8218bc44386690dc60f6407583d323260a3c14a868301fe03441e68365002e0074175809b022e058c1998c848cd31e4437c465d8a8219743c880170ba2071232ec6692f2a1972334c0eb01a2134c370862081ff0d941b3854100ee03fc05383c081ff03ac2a080ff30b611f403b80ff01d6159c05680d107b20f34334858d0c4119a638b84d30dd618922b3c4df0a8103fe07580d10a8201dc2b3862101fe069424486e881ff15041b28367078203ac2a080d10ace19a439981b10c4201dc03980ad01fe1bdc26986251086516c5d447338c4201dc1ec83d3003a064c31b86e913f644dc3968471050209f43548505022e05a2334c56700ee03ac06886210cc2134c374824b0dce18922b3c541002e1e442b386690cda071a2b3c56701d6150403b84df00e227ec1b583690da2210ca2d45678a821ccc37085668e6701dc1b28367015a0f022b3c54100ee02c403980d10cea0d941b5836919be19f4330856713aa155467186d081d7150424180eb003a1ccc2a0801705e203443cc8c050c420f3404d826107420f641b5836905d61b8c36881170cbe153c29e850d228a31b232fc077002e197a3ccc0170cda221c0e287919dae01da399c2f501d5197e76b81c4848b25fc117892081d70d942a083670782150403b807300a6091424280d1090611dc23586f705e603ac4a189570e66254a075c65f10de21dc884876b01d51cce39086210e8e1f7a075c7330a4e03acbd280cb13491ccea7588d48cbf1ccc32f87910a4e2b843cc479191b223543c888c48e6726bc399956c8f331e644bf88c512e60a845494799958a1e6454988d90f2223523ccc9c1137a1e46390956c89bf0d941b383c0848b137c354824505ed137e12284df05ed1cce4d989af0e4225c226fc3db09be18843a3873303f6098c1ed836b06d20f4c18f86d105265094112473389be18843a382630e5a034403b836b07a60d9c8d6926d0476422466f44df84c61cb412280d100ee0f6c60292bd01a2098c3968245180a137c39983cd002e026c3c88ba90dd632ec636812119b51e4638b86248e670f64b13836b06d21ccc368807707b2007408981950e661d1c1e680170136589c08b86a90e5a150434080af00e6337a399c3cd002e026c1ec9627003a045c354872d00ee044c0ca824501a2188460280b300ee0924b07472d8cfa19848dd424580ee06ac1e68017013602cc122960e8df3005c0e3434986d20d9c24781b101ba58d423040d187b603449e081fa81a3150403b8ed706921bdc0688b668def005c00d801d06ce0a1c4fd8cbd19bd0d26330872d06911b2e1ec83d30dfe1412343c68707460ec46f7468790524102342c67d07b60f3400b801b003a177c0e0873505d228e2339c65920ba50cc361465d8cfa2ea2328c3db079a0f4c8e2850c8c9f0d9ca1e45e980ee092430c91f48aff04b48b9417d80ee14f43ac81a5033e05f22a0c367287a0182277c3db242913a648a8971045a24d2273c25b13c90c5600d801d0f32583a13dc27b050a0c52272c669110d137e47b88f30e42238a269c83d13d1112e44d875d0c410cee0bf80e685670dac1b3868705661ec46a1913d0b1e2482199c33313a2139c48643338666240427288fe866713a427789b4861f0b9404d425b86d60d9c2ca8589123e44f44ee417d892a04061ec810082ef08ac199865c820319bc53240d18cd2442a030c101131a01844b78997061e096c4cc872b054e188419d82c90e5e2674068826d0fe221c422540d1933a25bc4cc82a70e56005c00d801d02d605f40bb986b11f60ca4068844b10f2446c339895b0216057a19dc96f131a096c4cc872b0c420a9c00b801b003a1d6419d817d30d60bd417689450ca2256c89088408677) (ReplayFast.packedGroup 6 0x154077836b0da10406120893a81ff01541b283670f45026e4cb805506ce0d940808d3301360dac00b801b04b605e40b18de31f8e279407c866500fa46ec89e80ff13ba43742c289d482f30d9c02a8365020234cc04d836b08f20acc33790dd01fe46ea0b1c36700aa0d94080825b1a66026c077901b13ca199423391bb0d96407c28d89ca82030ea407240ff80aa03bc1ed83cd0d9a177a068c05501a203ba072c36500aa3d42068c6fd1061026e02a836506ce34d44cb83a91a71015603b80550ace01cc2a04061a6d20e3202ac09b01ca193c030805509062d9a02ac0d100aa0c1c07287dd01360dac1b3875f0eb61a34074857d0af20a1c37e91ba81d3275484089dc81cb03a430e810100aa03a419b867d13f6026c06883070e2e1a348dd869502c6039407f89b3135224544d8897111ce19541518ad081ff015407f816301ca05ec068830701d21d340e389fb0cfa150434691bb0d2a0f6419b83d308e214141e684d70e2e066c32b817912e6270447482a515a1066e4f785831ee505ee0bd817f11c505e607289fb01d219f40688055060e15041b283670d1a46ec34a83c100a611c407f874d066e1c5c0bc898310a21db20bcc2a501da1e4c40b909881cb034402a830701d21d340b181c706ca0d9c2a083c100a611c407f80e30e2e25d44d38179139e26d432b8415085a44a4072416381a20f6c1ec805501d20cdc4fd867d060e150434691bb0d661d341e984710a0a1c5c0b1819b045a27444e789b504de24020cdc0d100aa0c1c1b5836701d20cdc3a680ff07b215041e984710a0a0f6c4fd867d0d1a46ec359816304e20d242bc86170afa072c9ee83330336040438b89b3122a25c44d284e9126a19dc15180cb1a522d52116c0d100aa0c1c1b5836701d20cdc3a680ff07b20f3426b83650a820f041e984710a0a0f6c4fd867d0d1a46ec359816304e20d242bc86170bca4f74199819b0d2a014c080871708961bd44c189ef124a2504260822d2021112eaab888e869324144f089e313562bac4e2427181a20f341ed809b0bc201dc1b2836701a215041e0819b003a006c074847101fe038c02a83070e9a0f6419b83d30a0a0f6c4fd867d0d1a46ec359816301c20ccc1a480ad0ad21a44138861e869315a40688055060e03a43a683d9066e0f4c2a0836708e21414348867d13f60f6c7ec856f1fe209c6a33861082c701dc0c48162833703441ed83d900aa03a419b89fb0cfa0c1c2a0868d23761acc3a683d308e2141407f816b15fa058e085816082031e442a040ff81a2015418380e90e9a0cdc04d87170a821224238847d11ae233446c88cf1196232432b84c104e21a5c43f85550d8103a604d807706ca0d9c2a08791078201c40808055013622742a0879101d2015406883070eb22f5404d80ff02fe1da44e240ff80aa149c2a0836506ce0f0402980ff0336026c0b1419b81a2015418387170d9103fe04d80d101fd058e131892081d3150403b836506ce0f040388791013603a4080c8d5119e164446040e98a8203443c8809b01d203fe491862113d503a62a084770f22026c07489a9135e164448a40e980aa149c2a0836506ce0f0402980d1060e1cec235809b0e2e03a44eb89ed137a2a4c34b8793102e55e449740e98a821e44235809b01d2245c2c889b681d315041b283670782195c0688055060e014c38b85ce8127009404940d3881e216c9f5409b8136150406880771dae0f6c1e685df23e9026e2a080d100aa0c1c3c8809b23ea184c2b081010742005c0e080d100aa0c1c1ed836b06d2034c0688055060e153c00d801d0a221cec1748a3919d633541b3916700022df466640d3a26a1d6204dc54100ee0d941b383c100e2014c3c880d100aa0c1c08083a101a60f641e692fd002e03a429e846b013623bc0e080ff0ca21f9c27c8c6c81ff034402a83070e2e239cc3188e911e6173c45e409b81a2015418380d30a820e8408085e900ee0d941b383c100e203a429e801707b20f3497e80ff013638e207fc077011202ca074c01d01a2015418383d9079a4bf42a78759038e0d24074811311de14348a283d9003a044c28680ff1cb104062a083a101a2015418380d307b20f3497e854f07a60d9c34688df08e2120c08083370c2614144158163038e4b5471c80272bce3da20b1c0d100aa0c1c346854111be01dc76b86848203034402a83070d1a431c46f40d386ca0dac86e85bb0cde034402a83070e2e01dc1b483670a8211fc76b83c108ee11f423280530eb21d7c37b867f17aa43bc8dd8695088212dc069810111862b944b3410181a2015418387170d8e221443887950202058c4e6897f02fe23520b1c0d100aa0c1c38b864d055a1a2c15388c482031adc29388d52ae22312069c0d108950156068801701a6066c2a0879100aa0704177810080ab01542a087912d210156277805502c601dc1a9824b0165058e2a0863702c6034c06883db079a0dac1b285df21b918de23e80d289df034c06884ef13d6187623e854089df034406985410f22248c277861d0c4316444ec461d86ca0da493944ef87b2066c06883cd09ba0bbc2a0846f8f22583a0cdc0d308ee1502074c48f2c6a1ae2069c19b01d20344069873f00aa11bc4f344d383a6182a0e3c4ef136223d426189ce81a703a40cd81c701a61ce439e871709a6058a277ccab1a8e))) (q (ReplayFast.packedGroup 6 0x99e798803d04c72df479d425f96fa3f4212ed50304b7428c881424983be5a54af342458b3a4922120c77b103a29ea116c25d04be1d820eac1d52219077636f955083b7052c200812125c9072e4fa946a838f12cc8e6419b8cde476a0bfc81d234105f621294ec82df0ebcb5b41118e3a1c8455c410b89c60524945410380820ff497b800525cd04069bc983c81df4d9c12340ed802e076c00f40eb802e2de4c04871081d30cd40e2406187e2018444040e58cc610f4a7640d196d244345b640cb823a026e95097aa80ef01240ee405598361d7a00ec04b080e006e1de8398802f0d9c00b8365079a0f641ed805501de026c072867d003a192c00d89fb0f22120c3a0873523761acc23e84d701961f4c30990cd01d2070200dc01d0c9601dc2dd88df0035032e00e80cb13b2196c4d840cb803a195c32a89a880ef007432580e50cfa026c02a80ef230e46ec03b89d511be1b3423e89e70cae26b203bc01d01ca026c32d847d13590076072805501de007403b87450e8225f203bc01d01ca015407783db079a005c03b80cb0e72150c14440cb803a260403b80e50cfa026c02a80ef07b20f341b5836506d20d9c23e84830d1a11c426b897112ea1d6c4b98415098243bc33d842b203a34f469d8959104e46ec34d876f01a215b42bc897880ef039404d805501de0f641e6836507a6120c3a7873512ea260423e847109ae25c44288505098240c200ec09b003a0a8c152879101ca026c24488c0803b042c072867d0136015407783db07b20f341b5836506ce00741308667237601dc24187350d6611f426b80cb1eae184c2bc80e985d246f416c81c701d61d2c3bb901c8197039404d87910b764b1203bc01d04c2039433e866723761a54196809b00aa03bc1b58369090611c43ad86cb01a243bc04d80e508fa120c23880770cf60dac1b3857907b20f3426b805506ca032c81a90231a8a40ec222844701d2144c81640e9938a25842b9856d215d032e04d80e508fa120c23880770cf60dac1b3857907b20f3426b848900aa0d944ee856f0ad615c4698901f203a03a44b088cd134e0c0c065968681d301541b283670a26406a03bc36b06ce15e41ec83cd09ae01541b289bf134a26d44dc84c1203a15bc81a401b813601dc76b801b01d10076237809a8037039433e805501de0dac00b801b003a0d9c33a8cbd0af20a1c37e810081cb026c076810b0206015407781110eae11ac1b2836701ca0f341ed817d0bb233e434095070dfa46ec32584850782014c38b87ce8223066c07240ed81ca042c081805501de1d7c5ea875881cb042c08180e501360154077871700ee0d941b389df13c225e432682a7022227141e0868b00a601c443b88d10ed605fc9ea80ed120a1a7c4dc411181ca277c0818979054e0154077871702162784326809b08d626e4345886f22522a9c23b89aa8217042c0be410382fa0154077836702de1d2408181cb022244345b341cb80aa03bc0b7874901ca27720b7c17d00aa03bc1ed83cd02de1cf42ef416f813601dc1b28367055605bc0be80e501360154077871706d60d941b383c100a611dc23287550c2615e44ef89e111a21cc44dc416f82fa039404d805501de0f6c1e6836b06ce05bc2ec87910c2615e4131891c82df05bc02a809b01de01dc03981cb0ea60dda0e5c17d01ca015407783d9079a0d941b3875509ae184c13d8f531ea2541c79785211389066e8a5926c82fb026c3c8909282f70d4c3af416f89be026a072c0e50ad2026c3c8890e81d701541b28f5881cb03942b4809b04c61e4415c40e580aa03bc1ed83cd01d6077c072816f02f6177ca1a85e91bfe09141ed83cd0bbe0154077873d286a24c418a417b81d6077c2728c1282df162c075410b80aa1b8407740eb81360154077871700ee0d941b380e501d627ec3c884e50c260f044918921126201c432688c1055a21bc40b85bb00aa03bc38b836929ee1a5436140eb80aa444a072c09b00ee3b5c8fa409b8136015407780e5021603ac3a7874d02dd03ae04d836b06ce03ac89e81df0f621394075809b01ca266402a80ef085e03944cc80eb03be026c1b58367227a1ec41b281bb128a0a844ce864d0216268c34b807704920154077871702fa1a2c437881729661b0c13c84948217039404d836b06ce03ac89e80770492077c02a80ef0e2e1cf439a873b0e5e25bc3d8899905922674153806f21b6193449381bb03a62514499826704561122072c36506ce0154a1c80e481d7039408580eb07520d9402a83671e9d03ae04d805501de1c5c1b38913133237842c88991131e452c5ea95071266268c2f28613062603ac96b899d128a4f1c7c5888e8217026c02a80ef0e9e0cdc3a6816f00aa03bc04d874d0e9e0cdc3a0867d01ca27ec1ed83d9079a0d9400b801b07a60d9c6f183a900fa1a3407c80f5090211d48dd92fd0a0a1acc80e901f038e0ccc085832102bd040634691ba81ff46dc78c409b932e139c0bd809b132e0154077807707b60f641b28017003600741b3867d0d1a1a44243846d0e6e1d0c8dd8de30cea20c4359807d01fe04040e9844d063e43ca0b1c1230ee1026e04d817902f6058c02a80ef03361a348dd81cb07b60f6416b86b283970154077819b0d1a0f6c1b583692269066e273899682f7265c02a836506ce34cc1d48d3682f31a0c597416386d2) (q (ReplayFast.packedGroup 6 0xcdc79f8f1b1d560e1427c863701290cde15c8047066e3a9c7568881103a20ec1c2835f07e218dc04a85212cce1094a5a84d90b3a0f94017931b21a607fc0398bb68c6f029c86842b98c6e3aac31b8f1b0572220231bc337008e3ab42d3ccaf07170f9409991bc866f220440d90a32676429c10382b923463ca215cc81b2146429c103881d07e20d7c32840bb85724e8a023c047070a0cdc05d8094827f0bd40e440bb87e23c8ca47881b21465eac7594047870a0cdc04a83f126e658bc05d80471b0e03fe05480fe808f0fc49b9881b100a428c290802f070a0104c099831308216847928d9d081202a49aa90d302360f4402340bb870a0cdc04a86371d5602ec09f864a81770e1419b80950c6e0fc49b9881d0ff614841af80bb16fa00041ba854f1d4e169c75b40bb870a0cdc04a83f126e618dc75588250f6a206c40290a3103a1e7441d852106be3a9c6498c910b423adc24f811f09b2599c2d384cd0a9e1a64c0695e71d76000400295c500c20e2c97f80bb0ada42c231bd8310c950cde31b8eb30cb60104055833721a519768fd8f768cb718dc75985cf8082173c5b88f768c6f18dc32580ab21a60f445af8ea68c973c6c75382a300824ecca998f288c6f192c1f8968b0c6d195e8fd8dae8c6f18dca9f8d868c6f01041af83f12c3e4ecc31b881c8ca359d426c464faa1e4a3a325d79d0c963dd49528da88c9b00bcafb464bad923c9c75b83f106be523c40e93a50c6f091426c4621878228a230ecf75262e36a230bc207234640d2138c40904e117ce22b85088b7b57f49d145a3a69646f22d0ceb92f563ca227dc0b5012d011e0f8881b104a428c3da90a7040e0934196818501c648b402380492a1e070488687b70c210e362da93ec827f0fc49b9881b100a20743fd879d107614841af811f2b9e127c26c966709f613342d085a30b7a0dd40008005071a0e2ca6e8679027e42c22f4c4af2e6d176616493728b9f3d141518eb28b4f20ec96a811b09b2127c2ce84cd0d6a15122c1c295051e057c8cb457187c215c22b9c54f2bb515c625183da8acf1d243a984dc8a870a54147815f2d751506292851b20f510ee372843a8a4f0e8403f44ef815213ba27dc35f07e21484208881d093220943da881b102a1e7408f9683028a58a4b3295a689f31484c18976f2f564c94b3344ef825a2a2a26fc40906ee137a1c4c6790cf60e22274c409284e464a273c01526b11396212883889bf1024a1290bb06c91366043936081b7036ca22967b00fd12ce2048376812b02547984279804e5242131c5c70121092630a8248812b025475491fb04c5092636a93b0812b3cb404a8279049212cc6cf44c188120f6a259c9f507e23aa41d492171a0218a41038487acbe43ea242c569308911be09e82072499005e00b86c48897005c6af4449802e49da223c0171599111600b9750885f005c54d40df802e037a067c017019d10b600b90b48857005c27d4323802e0c8a20ac0172c990f7e00b92be87b7005c8d443d9802e4b721e9c01727550f3600b8bfc86ef005c991436b802e42f21b4c0170be50d9e00b908e86cb005c1ef401f802e007a1a4c2cf044607e2199c4af2eb2466a18ac6eb050d0ace7f98fee850f0dcc40e961e84f33cbc04a828704f104660608118850f0a1c0f8802b19ad0a1e8fd8249062a374213cc027074609e47964095812a38ba12fc017236903fe54581f1153e0ba48d8409581fe025412483e9267a367a04ac0ff04be485c07f828704be00c404a8f1921be046c1248d8b2f720fdc159840f103616d443384ff1b990ace1248dc71b16010412f80ff2f72370c1608dd084bf03fc1f482872cae09246c582b31b8d03fe14390d104be47ec07f425f866603fc7548f310082097c1d18041267a0cde1e8892c866b4ca49d34333850e09246e390d11b160ace6e298230566374218ad8231b150a1e14380a90492367a143c2871e590b5eb2d94530d9e44bc26c42c1841e4eca143c0ff016a485c14342ab80e65a42143cf311e5e0a1c1598ea88547451c9bc961e850f3aa414382c12c3e4cec7e8428787463cba07fcf2d05ae03fc7548f31008216d48db8f1907522d849d280610296081c2b497c31e6d09ee0a58b2481ff0b5cb1b82a3050e09ec04282ab1fba3f6c18a80ff182d0c5668680511036103c1d08313a11a52d421a8307967a490a155c2a304c609ee7658ed504f63b4a143c2d705460a1c1558fdb236e3f747e3835d1e325a0c40d8cb685570aac07fc49f01fd0aae04282ab0f0e428c40d961f1f9e07447e842ab810a58dc8a382aa850f58dc7658ed51d923b4c1af9621050e206a181d22b0b4d098e020826285470a8c7eb42d79d5256c479842c9a55a206a160c81b2146451c79d42b990ce206a156c5a905590ace1d18b9a855b184c16042ab86be3b547e880410746587c9d9881d040e59d440842a39d9e2d047f642a18f3e491a13dc35f110209ec40d4289884253da143cecf04f75a0c07f4267ae763962124c24923f6099a138c70106b109261248f2c84df128c9c542499e6209c47178f310492014c657424984920eac13782791cae4dc44308e18849300f45be8287049200f41d5827a84930fc41d58248850f0eac7e8802526e2218476a427ba34621d47644249804a09249b8427993ea5b1a138c9f526c909be01180251cad) (ReplayFast.packedGroup 6 0xfec8fd95c12a825c6c65896fe83c7089c51b802b023a325475395c12a82597c00b9204836306c40f18a2d00bd078e1c2809503c6017c4409823274a206c10390a323f6597c2d041e380be1764b7441b183c60e140d8809500be02b402081f12e42081c83293b28363078c023804300be0d145b081b102823c720e8c3e107b106c6ad7965e80bf220440d90a300be08340d88047242e3d140908f1b1d565914853405f80be2202066d65f1e51017e1d481b1242e011c10684870086080c683820703a2192c40d880503620834214848721464d1ca4980cd088603e41df80470086080c683820b040e0fc40e8816b0b76014c041812100be15bcb3a85bc8adf053c3d487ad0f2a224c07386fb158e2b2431287350e76124a243c881008e010c101881d0ef6023c000881b100a485c759958702423ae41c68ea68853011c0218203041a06c444084291a0e081c90b8486885308340d88047070a02540918303a42e3aca106c20d0606220440d90a3214e081c0fd98230b6a3d2a181c20d1d550a1e1ee817c841b010c1f88047075204220d8c1b11e7e011c0d8804303c60744bfb8f5883c73ab40d8c0432d1a011a0a6c137068206c2084c2030c51010e021810930463ada022c0ad2e41010e084804500860c0c90d814c808b5fe40218109008a0536c118eac808b179402383a3004e0a1c36f86232946153c9894043aff218fc08498231d66011c344804329f21a9a021c04702420fc41d493a7103620141c492cb10461d9c42387c9103a1fec5be800126c6010c02298230ade020c1af8c4b27d613f421484bd084e154440885a521621efc3b787a70f720814106814d0ec6179c0f18235054e1662344c16b29f243ea31fc1090bb3011c1d48b7d274e00049b34109821217647c091fb02111766bfc91fb1eb20c0e0f88302821b048c7bb41098bb2043490b810d2ff2011c7ba81090b6a4fb479345d9821a5fe47c043038056335c023410d821a3d5c08695b11d59043618185d92b623d24030c0472f9e01041d18385152e22042129847274a018440d8443040e15a48519347027a18fc04a94650c4a04349048609220e467231fc0471102206c8519347027a046c020981329ae5c247bd45d986063adc18ac315008d0c0e18195b11e925fdc086430386063ae22b6c54f090b4a54a03960a86073adc75683a9008e50acaff881d0a9e1dec75993e921ce088c01581c9192a0c8c7534047808e608c31f4047808e15b2156c3e72b85011e31f804107520c0c02382ad302638ea156c63f07520ab425184090a565512164c5fd21cd0ab631f8041008e0ab45be8e3e855b47ec31f8041008e0ab418183a9059201842b493b3040e604cc228e92859347ec31f830307520fc49b9881b100a428c853820709c20104c188047055a604c242838d1c990ab631f804106060ea402385d930263a4c1568e9905925b2a2ecc63f06060ea41f885d88d0b12cc32445538d7e154c2e2467b8cee19ec9de44298aae10a41b84675a3d611dc94d4669a51a1c1c448466794d206845e4465da6f253d2181c63f075201045b883028c7f011c70a457983aa24f48d24303808e38fc32e8385012a199c30f8669008e0fc41d4856f0af200ac31f88810b3e0c0c5be881d1046206c01a80010082457c423880518d2319c71285eb259614bc37784430a12007c0aa81570cea538470e46758a5e0e0c21b80c28c7f39b499d8e268af30ea4023838501622abc54086810c7e15e41e086450c820f8421c94788ccf011c5be93a10ccd19a6c11804707e20d7c7138e231102167c181881d09b23894b808e168cbb011c32e95b11c51199e01a8041259235ba32ec385012a4e8433386690cba0ea4023933b1c2919a607c80ad245a00d45be4667808e608c6b7465d808e608c70d465b81da32f232acabf00e62b1a106c20d0de617c22b6c0471c7d13ae1f191c8861b45bcafa928c8607220440d88051046211c1d483f10ade167c5be92cb0bd613ac004421384261eac0a74109910220743ce877b07520fc41af8121093e1364b688001000a0184a0781090ada1a8418683028bdf184ca6045cf815a03e4bee431587460c52264d40b2c2908ce29081232c2507462cf820301060fc40209147041e45843c3878d0bde341c3bd915f03a21f2420880912d321a74119953d0e361954568446f87e20eac01182a2871f1de42048041214620140509347040e04f4305838f241105f602090a3100a0284237934680bf147c208881d00be13242a7817c8547080c9b140478752011cb34865a821b3d5c1518f808093439c9fd810d05b6007c0248224857300bc2bf404787520ae475980471102206c40282b92a321972023c2b91d66011c15c85ce808f0ae47a98b99008d0ae61d491b705710b868e982e12485199624c851310aa53d2331c127263519862d8912e8cbf4e8475c465baa76011e1c28047012a0ae4440881b21463accbd58f228ca3089c6574047808e18dc023925b05723d146d4803d1d664ecc16082070c97468c7bb40478572011c7a942b9870a0ae432d8651012a4c6432583f126e6206c8518d9d274247ec2d0464b8572196c32883f1070a02549b9881b100a4c64c18838523f6192a32dc047070a194404a8f1d30623ab2328c64d0571192e4d08d8689f3148404a4337826645ca15cc0470572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59ea3d5c5612fe616a426f47a9880e012c39b92670c951b263648f708f4f1e640e047a39ee21b2c364479f8d8e30cc364479b802a07023cccb97056e134a3cac71918511e4e5398ab30e422ada3c8cf3d022111c68b696a508e210c23bbcab515661c9c539474f8e9e28d2360ca3b0e4e292a239c2970d8211ccb5246c188621b023b9c01503911dc606c801e8edf1dbc576822915a51dbe1158af30e4e2bd23b6d02f28d63a423b4c1530d811d8e06c91c68ec31b2cb91902e8ea30ed46d8474f944a55c4513411194f20444bd18a748e9328d43f28a328e8b0e7c235839a8e87101c22d84ab073e17d428744ad895a5a3a313c4070bea189a3a0ca830e322a1a39eca0b1626280a39ccbcd17b630ac38e8bd88e6f1a0cb19473583ee074c87345d98a7e02dc2ec8a71045e290a399d72714f11cc65388a550456290a397cab3156a55c45394503ac0e55d42818d648cd7101c301866b082e0e7a269c7c109a607da396c329064a1832269d09109a519ae33590f884af06240c582568df745143c183b31bed0cde74483371d151be60578256822747b408946f7a5da0e8421892fb238d1bd638085350eb91bce0d08bf48c43563431085131f623a64250879a8c433ed474f862120e51ba66148c250e422f5a372cfb51c1a5ebc74f46d995b65b6458a46cf880e181c1c9850e8d931b248a28f5a8d970ed41d78de88d933a7c73d8e991b0a0094afd46c78d8e14642899037228a3a62363c6c71d26451481846c78a3e3dfa361c615043e1b0a362c51b1b951b0e9a9831d049d1b06b0392ed238d0aceb1182b28d7300945a346b7884a0ee4a5a46a78a4258ea350d1b71f1d1a7e20e841909151a7601b98128d370ebc6ea469982b21c2c284468ba2ce579c289851f07ee3c42344c5212d39197e01a839e8c9747b4959463fa3ee5e4212ed38104ba206a314c3f322821032313c503073d1886090849f0f35176605b853f145d16f6a6183b90026189a2d6c3f7214620545bf944082c700dc0b145a1876a36922cdc14102923c922ccc5370615162ec2195e28adf149428d90548a97353c5848cfa89c30fdc80297971f0d121e014857e88df4014c188f868867009c1fb83af2bbe579a214d6a5052d0fee1f983f71ded0f6601683bf086a3412052c78f01490e9e07c93f88747594473942ad8812087c2a5882e854345ac0da40cda41a02fc00f4059a3f6016204bc3fd00820a8202cc059005e51f404b405980b20332154c425055909660a4825880b3025c02c853907ce00f42d481370dd65d0c9f884dd0ab6158421984a7074501661d3809700b200f490b8f5080b3009c154803d00b227d41ec8ecc80b353e4013803d00b24b9c79043d9a4fe4b1a1d3c03d074e3d0a1d5cde30c410e9e01e8da7012e0e9c04b803d24363d421d3c3a710ca4e643b943a399aa3344324438982b221aa19bc5151d210c5601181da854305041504097812e47ec154c03d1e8508b619b80b5269d02760908f20812f2ca401e8f6900b2025c066803d21ce081c85387870ef616a49f68f5127d23c8204bc09707d64ec496a85a91789025e01e8f6921aa00bc1138097066e02d204bc61321aa016401e8097014e0e947e4902f0662148c8d182070572558c7c84097812e0274309802907d616a419b934f0afe45cc2f082f505da1b548ce853f0bfa0d9425a841d038601cc0378c96813b025c01483eb0b5210241b284ab096610b430989fb007a0cdc8b985e102361b9c176809d0c9246741c291012be9025e79e8613007a44741168315040e429c3c687890f921d9c40484e1040e0fac0148097014e14fcc44854f1ee20aa40ef858b0712178c1a2438985de46c21a2cb87045e2f94be68be6862b16a40fd42a9846a166c19687270e562f6c617422d87d600a404b80a73112046c30989fb0b5200f4204842d09660d94255809d29ed083614880c2813b33fc6ae8d151ac2515c2918331040e02720d8c6ad0cfe53dc2b084ab08321074388853f04fa44dcb3b848a819b00f471b4059807a3ac2023c28b221a20ba022ce8d0bde3a4201ec04507560fc401e80470cbe0112023c0450362011c022805908de47ec755405980b206c4022403d819a00f202cc20d00b24b8c75b420d808e01140118059231e077cbcc8cb31e91078e59e8b4e839b2cf49464045839a0f6402298231b5d073644083d91036428ca9990a680bf564c704405980be50fc02c83fa83630164066c3ab295501661d583f1007b103c0239199004600f41d5808307e20d7c40d881f214620141168775214e4d1c1c4918d00b208a40e680c706220aa43eb93a125e901862d6912e80bf033402381b103c6316402f804507e25b340308ddc83c756c40d8c047074601141f881b103c657c46cb41e3804e0d146cb41b1862a017e02f81b12f3a4e847ac405fa3f6011c0d8805f2f3a011410681e2836306c41fd80451b46011cbe7842921464d1c09e8045262a36741c293f32d820252214c3a3008e1fe440d94d909864f3a1fdcead2f3a0f660228d86868b0a8c6c6420d9b4611bc79f41e3808e1a9ca7c8f56836301146d440cd808a368a02fc883008d01160f181b100be011c1c29823274a081c0228095023a47ec066404583e201120f1c05f0362010c02388811046211c1138a3703e200ac1c281e3012a02b41a79721040e) (ReplayFast.packedGroup 6 0x2c419b94f7083a1064246804501f644da19bc6ad0d62044488a82f8864f1d8417e419d85ea06740e0912709210c262928ff30a323fa2022c3a10915001620385a9000a1b542eb85d50dc201141788b070386359430682b7047207da022c0050dc22ac4022406b9c6e3ac40138f6b1e42076c7b44045880e16a400285d5284a175c36a86e7079e5fcc6b2806b2f2a19240228451054e1f045cb981927a20e6423b877308450a9e1e7964b2a1e108c23b8398808b01ac00286e70bae1b840a885d507d6011405b87930fcd054688a86930385011600286e7080e16a42ea94250daa5fcc1f5806b2f2a19242eb83cf008a074c0e1964b2a1e0bd42288399084611fc05881b6818b1ba415f8b0a808b001437384070b521754a1286d52fe60fac03597950c92359437085d707c616ecb06912721b603140db811b154611445c4848f074210943c98044818b01ac1f580b0808b0314022907f205d0316ac68337103a1dec3fd922129b639ea035c5a9000a1754203860d1aca509437085d70daa1b9c1f583cf2fe601642f282272c5a087c53090fd25da1bdc14b8649018a117c05f8399084611dc23f928300d602bc3c987bf14e22a945548a95054e0c24315406b82a201ac25f823b0db20afc374818d8ffe0afc28f860080d704f408d82570312077c3c98f710c422a8a002c005310e01ac79e818c83531b04524418d80d6184c002911504d2174c30a89fb07d60f3c20385a903a6592ca878737035214fc0588745022215dc2fb818d293e0afc85c95ac831b0ba40ce818d25060cac14b41a980d616a420389fb0c2a001413481d30c2644541f583451e9a176403586150c26001488a85a9080e27ec13481d30ba6543c39b83e307d606a417d80b1064d0d165c387390fc204641a2822f17b61c945f44327836606dc25f832108e506a608d80b10e661e8c7b886cb066e20743bd81a92b1a488474c82618a263a7a0d4ca2f0b222a92002c06b0ba618540e18005056e1cd2002c06b0ba6070c30982ff05f20b1488381a9000a14fa0d4c5a9080e01ac4fd86150ba6070c30982f9220e074c17f83eb03520e4a0e9cb970f8207dc84881d30c210016094811b00d6184c30a847103be0f8c1f58511034204447b886cb082620743bd879d04c2000400283271ef106a603586150ba60fac17f81c3025206a219bc40f07e63dfa193c6e523d20fcc6e091f91ca509863bd808d1c81046608c85150a3e40320d4c0b12f9501ae0d4988700d5073e6d0802522ce3d0a08cd0110a32402a035c5db035206fc0dd826904c2153c20385a9284a0f8c1f583cf09a61b0c1939107222a073c17d811b027601ac37b872d0e120462035c53f0f3e1b240358c32864f1bf438194f725da007c05f841f0851073e2d483cf07d60f8c2ed854f035209a40dd81bf09a61b0c13097f30b76441c88a82fb023604a40e78511034205ac3978666839f153c2039425039e0c9c058871b1e9a30cc38a879f0fba0cda38dca310fe2291a38ac7d30fc9073e9768711003e190c06c81cf0186033c24746c384c2101ca128d650c1a111c36187150eb61d5c241846d0f9e0e6418f8019142a0bea38ad11517c23d342eccf7105661762361c6c30eb6480c3ab46c384c244545f082bb023661f417d8f71063e0a5ca80874b1e4637040ec8fb489a7176c0d481bf037609a4130854f080e16a4a1283e307d61b0c37c824f25da1bdcb7d801f01be02f48a686032ff644545f082fd8d920afec3e8f2a8353176c2a784070b520f8c1f591fb2f2a06a43cc8b9709a60bfc17c82bf02360aec883929d07250aee3ab87f883530fac8fd97950bb6158420385a9284a0f3cbf9879b03521c54938871b05760bf438b834d0dfa53dc3eb8451084611fc3f647f18452295a3f7c9f90a3659f23f6c0b71566296c3f789f08faf101c90542fd86b6441c17e8bad0fad01ae0359145066d1c6e2d484070e2a49c41f591fb035202dc3cd97950bb650941e78d650e360d3414b87f10f9e116423b87ec8fe35e541a6829725da02dc3cd85db0eaa502422c87ed884653dc35982d905ca290238dc0b70a7e1c6c3f3c7bf15451c561f581a90b520bfc1c9d3ed027506a63cd83eb23f65e542ed854f0b520f8c38a834106960d4c5588407284a4bb46b28607052e0e4c0cb81a925050e4e3f3829725da1fb41c980f301c205440c9871b0d9261f45518fb521ae3ec238dc71b15451fb620387ce8fcf101c1d087ce8e2b1e6c2ed8561079e5fcc17c87e70fda287429e875b0ebe1c5487747ed87c61f9c1d082ff02360be42ed85610a9e101c2d4942507d60f3c8838d650c1a181c1c986c917c244dcbca82f9063e03cc3cd85db058611f43f647e7880e1f9cb7690e70382180c9d647e788620bfc08d82f907d6176c2b0854f080e16a4a1283e3079e441c30687f10fce44dc3fccbe10f451fc6939841723ba471a3f3c2ff0f365e542ed87e7033a0b0c23687ed967a2d223f3c2f9063e5e542ed80f3091a114450647e59bb20ecc7fc47df9852309c38e8bd68fbb1bec7fc471b956e1c6c55a47d782760b94b8147d3876a1464bc047cfa5da4d1414b47cb883a106424747c387e62c64a4547bf85663dc2144c40700961cdc0159267003e0a2495947b780960ef424a91c7082e49ca3d8c02b03811eb6203804b0e6e00ac03e91c701be)) (q (ReplayFast.packedGroup 6 0x6460ad826927a247ec14183eb2f2a03ac00297f3080e176c37386d50c92116c1cc8477299214cc286813b167d056e07591fb000a101c0ad97b32f2a06443d583370a6645641ad828f063611540ce850e832300148fd815b08be5e5405897b30ac2158c07597f30b520cdc89b84df0ba206441d08533256610ac0ce81111a42323c6b08d492d4e359a0c8c5a9000a056cbca8407179e0a020adc0eb23f6001420385a9079e0fac2e9815b24e20644299835b0e7e284a0c8c5a923f60d2c124415b880e174c1f585d7079e15840758005032211542998a1f23f65e5420385a9284a00141ca914d2d4a0a5c05b81f7226e1ddc7a6871b2e22068c301815b0d9d0e56396870b0a1d0646203800503221c041e78a1283230fac8fd80fb0bae09a417f84070b52174ca1297950ac603ac0028a0d016e04eca64847908ee1ddc3b08a8081f703ac299800481d747ec00297f3080e16a407580fb0bba17844fd86e70daa0644193c2f50c920a4c39b81f72a1d0bd62559222832327ec203828304d219249e8845b09560bd43a140fb81d65ecc8fd80052f2a03ec19b819106b60a3c18d819d10d5064600280eb2f2a03ec3d583372f66158456f8563064e1a0c31e96bb0322110424740fb81f60014075842d2f2a150c2d4828081f75b242b0856301d65ecc8fd80050b525e5419b91370f56174405883270cfe03ec7b88c8f1a9210cc65a4327833a0e2419343378b520a0c140d223033b12ac5ba40eba3f600141e780eb0bde067414082f306b60c6c43542f3856e5832140c19d01d60facbca8005232a0f3c17985d505020c9c435815d064204ec17d4281880e0a0413e826927a25a6c2fa8a212c0a057a179c3eb23f6067405b80eb2f2a00148ca83cf2fe6101c2d485db0dce1b54324845b2d4a141c39682f3052e056c0d142f3800a0f3c203919523f65e5407585db0dce5fcc36a864908b61414b5285ef0566583413490db27a2123c33590e6833b47ec07583eb2f2a00148ca83cf033a02c41c482f3064f101c97684550a0e0bd6313850485e7101cb068269219e4f4431391888567445423881c2833b03ac2f791fb07d65e540029195079e138cbf9840700b2176c37386d502a2192422d96a50a0e1a64282815701620a5cb0682690696436c9e8839f0c060acc7a6819d14ea2ef452442b395462acc3958a7281d747ec1f585a90ba603ac124c0b7039f4fb40d1c50d0276281a0c3c0132cc103aebca8005232a0f3c20380eb0e161c1ca7b845b2d4a141c0ab8297069600148fd83eb2f2a03ac38591950e0e53dc22d96a5080e0f3c2838157052e09a405885d70ba6138c02c82ff030e439c301839f072e0064211847d0eee2acc0cec9f114b61f4454c40eba32a0f3c203850508b62832022c2d901810016022800500d30b9c9fd4005833a011400297b300d214fc1a5834129ce5e540d6846b2d4a07dc33a818d0356068c28895d3080e16a42f093b10a9e476419380eb0e92619c8a981cf047e459c0f28da6847f00940138d70835b101c2188bcf0f9d063620383a1179e1bda034c19d08be067402280052f66101c2d4979500d2178436a82f1160e09240e14069833a5e5402284070b5201a404085d105e21e9a034c0052f6601142b08adf033a574c058806902c206b49598add031a143411f4249856e074a11fc73d161a0acc833418d8a1a280a034c19d01620014bd980450ac22b7c2b1854f2ba6101c1a081ad01d60c9c39e818d00d106b602281a985ca4fea0cec045000a5eccbf984070b52089c30a82492526554c1a78a61284a2c1c2b082f30c96183496a823f1481011600297b30b5247ecae980450a7e539c0ce85e10daa02c495984b5083a5a949fd82ed05d6070c5cb87c121b606b20cec045000a5ecc33a853f29ce574c2a783270ac247ec02280052f6614fca7397950cea574cbf984070b5206a436a80810ba250949598649092e5f9c210841d0832153c28880b1033a2a0424183950f260d9c20a86ef220e180c17b871b023610a20cec0b10a7e0e840ce82f505ee06ec88a87930c061c6c3f283b50d350bd617591070382449c3c941a98a9e011400297b30cea14fca73816b0a2247ecae984070b764ec405892b3092e0cdc25a841d05ea06ec88a81a902221bbc2fd85f5220e0e5c17d83a1023611cc214822f04522942239c74f146510a62148ff92fb218a47fe4429a28a38c217ac41905f2441c088954909062f0c0e04045800a47ecae997b3080e16a40228f4d085217742f086e70daa054495984b5083a5a943e590db0386543c17a839f25aa17dc15f80b113ed10a68fd842908bf00bc1164429800a574c02297b30ac61d84209c54f05f901168fd80052f66101c2d480450bba178437386d502a24acc25a841d2d4a1f2c86d81c32a1e0bd41cf92d50bea0e4e05880fba3ca5c9cbd0872b157501168fd80052f66101c2d480450ba24acc07d97e68543147428a8fe081f71744040822d04ca02c43c993af0c062e5c38d81191545011600297b3276201142b091fb07265b241c980b101f61e4489b8489054103ee5428a7d0e5229ba022d1fb000a5ecc20383a1179e03ec36a808119ea53dc959841d08320e840229511091903ee00297b327624acc8fd80fb072702d486a813b0a1a282c501872913f903ee4fd840707422f3cb6483a10ac2) (q (ReplayFast.packedGroup 6 0x1642a78563066e006c2b0855b005616a40788f6705322e1c0ca81a1034e0bec273807d28360c7c0898035127a18441f7808b15f62c0c3938b008117454c03595e7011638d219bc059000a158c8fd818d04ca15842ad8395066d0e5e0d58c97092a5b5406f8c96872b018c037802b06ce0ce4248833f883649ca19cc41f03090cde193802b0f620cdc0d2c1a5055e0d04a0d4337864e0c8c0158345032a06840d384e700fa044c49e8ad5287a454a193d66d1a690c8e5e3904685eb16a41e585d306b109960158264831b16a40c6953b2e8215842ad8005031a486c1e083e7033e47ec02c85bb01620bc433f91f706d22a02178c0b105ea445456f831c831b00140c6824996520f020c6cab105e209242d4818d0a8a00140cf91fb00b20bd60c882b1a08e3a1c6fa8f4d2a723bf20e9c2b103a509260c691fb05ea06348fd85a92c16092218eca8514b22a1c53786970e3a19ca17ad11502a2070c3188b970e210bc68fd85a9031a15140584249a22a05440e1868f03a5067e1d091eb1bc506368fd818d21aa4b54124819f016909260c682b307d64ec402c80050a9e158c0ec82491bc60f0414c867f06d21ab434f94f68567539c29f429997260acc5ed8bd2831b0164002854f0ac607641248de307820a642e99443031a064456e836883231d04542418da886092400285631bc60f048fd85bb05e2441c0c8816b03190bc6a218059000a153c2b181d904920442159cbfb17f21c645fb41d9a08e413c6fa902503b2415200dcc791a6a35346a7801b1aa50a6600291fb0513158c6f1828587820a060588a8084934454aa491b123f6158489b829915be445400285631bc60f042dd80b1150a29bc52c818d05f219640b591070fea2a1a0c6c53f054229f20c2c0df08c1006e01395fa800b006c0159267000903ae1de8598800b101c00d804b0e6e00141f397f30b521b4c91184a7094a53dc2f0401b800a097c00285a9003627ecaa6401b800a0f9c0c680050036061420385a92a9a03ac14187d528a903ae2d480eb2e8506162dd9187000a0f9c0c2818d8c261b7c8a44185a3f6006c00297f30b525d0c375953b0ac202dc31f840705060a3c33e867f0e6e063408880351a4235ac6b098131969006e00d8184832302c452e8a6f150a55c45414185800a16a4ba140eb8ac25fcc31f401b800a0ce41f397f316221baca9d917100360d041a580b1026e14e40d6971317da11fc14a8a5e803700148b881372a761bac588856106720f9cbf9840725f2006c14782d323ee5824a7b401b8a7204dc37583e727e213748fb8295179e11fc0b480b103690016002933f003603ac2f7853f054206140c88bf321cd06462f785a90386592c88a82f105c60bbc2a29617022e143456b4185800a0ef407585ef00360a8429f8005030a09240f8840700960a0401596490e6e5fcca8591c703221b9c36a9610849307c4025807300de471c124841d050a0a242ea92b28513012c2d485dd07d64bba124c02b2c92101c02587372fe60924142c5a90a8a02ca0c8c5db032217dc3988f4c8503001401580eb0bde238200dd7f3000a101c025873701d6006c015964902520a0413591ed06460b440a98114850300ac0e4401b800a00ac203804b003e036400d41918bb617d439c4185800a00ac07581c481ef012c1de90f481d7001407580f7080e012c39b85a9141e0a0207bc0f72fe600142b0802b01d61ea4bd984070b5214fc0c88adf030a07c40f9839106b60a1418b831d24e21744203804b0e6e00ac2d483bd238e1144a7b86b3310a625a0c2c5a9080e064414492710ba20c6c18e8317067e03acbd980f70542158456f832d0a7e5fcc002802b0f52012c95185e5077a01ec03e80b301c64b5408d818485431efc18482a12dee3f8a0c2c18516722cac159860e830b0b640c282dd1e6e3c040a08fa685bb09646518ecc830b0b7479b81850f662084b0c42dd87e6096420888250f6a061475442d985b23bb47e681411f290b6612c8ec9028a3afa159cb39166e1c6459a4289800a00acb7c81a3880e012c39b83bd086256e20c8c0eb000a0a240c881a2851303acbf980050ac200ac3d4802b2df2101c0258737077a10c48e3807d08a2036498794f70daa1c241698a3905f1064636a828881ef03ac203800501ee06442038341056627ec11781eb0587012c39b83bd0f9d0ace2d482a780d2177a117d8870f610646203800500961cdc0158191077a4f0c07c91c7034201f422c84512e1e06ecb3d8b5729ed068e0dd82f925661ac4144419181d65ecc0028561080e03dc89b92a301f21eda07bc02b03e64f7c078c1f304d20d2c07b82c280cf03c403394fd2141056e6128795184d03ae00280eb0056012c8bd85d7079e101c39b85a9077a10c43e791c708a253dc38482dc81f72f5c5cf822f16c503aeaa08005afe616a400291fb02b603ac2ee85e113f61b9c36a80fb080e0c9a07dc5a90bc21b5437385dd13f65fcc14182f50c9103ae0ad85ef23f6001407582f301f60d6c22a850a81d747ec1f5979502b617bc15980eb000a5fcc20385a90322068c15385d501f602dc22a96a503ee070ca87826b0e6e192425682d905d21434a4f42a78b5250942ed82498dce2bfa0d1c40708b65a940fb82a683230fac1e7815b01d60014203826927a206442ea80fb08aa1d142fa97330a1d) (ReplayFast.packedGroup 6 0x11e038806f079e01b4023804500fa01d4179835b0636142c235886a80eb0f3c2048533232a0e2403c982d00e901e62998aab038601e4a9281932b0501f60028045008e01b401580710bb601bc0d4805907d60f9c1f180e1016601f4179835b22b20c5c18d81c905de619c8e1850c81c301c403680450bb601bc1f5819d00fd01d6ac1967a80e301b40238045000a158417a8adf0cfe1c2c38394f7019a47ec3d880cd00560abc217920d06b6496420a81ab0836107c247406f8c2a176a036c06f2aa616a42f08005033e01142ad85630ac20f0403680e1050101be0028047008a102403782b700e2185439a40718b521e6411c81e92572176a037c00507c60f04023806f00da621c0e1406f800a0f8c1e083eb033e011c140834f00dd011e0228409000a16a402380658c261c041ac85da808f16a402385e100e2063c088807500e6016400285a9008e1514032802b008a0f8c1f381b100fa23843c841b18a664654c1681b4822316a402385e100ca0f9c8f58071031e07ac0f98059000a16a402385450c2a01140ce80b300fa06c4088867f0e164c3c90692ee836301c402381a9805623820cec3cf081203e429991950712457422b967a831f011ca86807080ff00acc41950f21ea02ca032c5db008f01c4022818f00e2011420480050b5250941ac80470e0e53dc0668045081216a4a12800506b21c1ca7b819d0ab61584070856300fe01c402c93b107ce01940d491fb00fa02cc3bb41a9a22a11f43cd92e880cb001422784090b520d6402c853301f21ec42838f67222a58d43bb841b00ca105203fc071008a01fc0c7c5d300cf019c21685610ab6102400280590b52435412f83650966029c255819d194235342a58d0c80cf15842b1855b008a102400280590b520d9425984ab00ce067203fc5610ab601c40228409000a16a4a128359008e1c1ca7b80e1019a01fa070c5a907d6137a03fc0e1008a102400285a9008e5094038818f016601fa0c7c045081216a4a128005008e01c4015824f043a4c3caa0941a81c3011420485a9284a00141ac870729ee011c038818f03e607acb3d982d241a428422e80bf01c1063e0028071008a10242d4942506b21c1ca7b819d008e1ec403f9115031e09fc068418f80564834a0d8415034e063c20f850682ef02547ea4071800a0924002819f0b5206c40d4861500da15140588a7f147a0114002819f04be2a14537861523d6102402c85a90b76074c18e81770bf605ac529822b00e1074e88a81d3150617ec3938a5304563d320bbca6f14b20c7414d85fb14a60c140bb406d8c2a011420485a90ba601b486a92d506ca02d40d081892d760672036c5d30ac2156c30a8005033e011402c85bb00d906c68f58005033e16a40d885450bb6185405883ab04cb29fc0e191150b222a0a0d8c005033e011402c85bb0ab615840d881a90c2a174c05a90d500db0bc403683688363011420485a90352174c0d8828f033a0d920d8c1a90ba618542b0855b000a067c02280590b7609940df822d036109962e986150ac2156c002819f008a01642dd82ff026606c6178870700da0f320d4c005033e4ec41f58b4a832303e4a0d4113805601fc06881a704fe506a022c0450c26176ca1a85a92be65094002804705ea1bf4a7b8113019a06420cbc45301c1033601581f3019a59ea03fc02b00fd0646089802b008a184c2d495f3284a176c002943505ea1bf4a7b8047038209a4906801f017e0a5c11090e6831b02ec8a28f4e81773a0473e8e7f1c3e02ec7234113808a47ec00286130b52358c1e0819f286a0fac140406f878202bc5404045808a54ec037408b81f2124a037c04507ce16a42f0806f07ce16a4045836480df15842b1855b000a016425384a500dd022e1f382c9276101be8fb8ca118f234d4aee8d4c80cf328463c8d3508663532022c18d000a01642d4804521aa4b542a280a70a9e158c03781a900cd01be1509047204a415477e83231fbe459c000981080cf01140c690d5014e0a842d4854507d64ec415982650e7206c41b44045808a06340338ab100dd01e6015864e80df00ac0379887039101be02c800500563d9c470811080cf06340158045038a2384033802b2bd1019e2d485e1000a018c037807307c600ac00f833930e61242022cab100b200148fd80450ac2158c2ad854f031a16a417a826527f60cdc14c81eb03e6044c088802b062e0d6c172986700f2006c0c88297241a019c00b82e3032e11ac070839501160fbc1b242e3889206ba03cc02b07420c9c906806700f10a661178110834b0b8c0e041139492292c38c8a4c80fb0c8c089404595620112038d0031cca40147fb96a71f75011614c80050ac601f40c6807100e6019401591fb016601140d587b1082a0ce419f848e808b16a402c800523f6158c17a8337034a02cc14c807d074206340398065068a2e1c0d082ff082a4ec402c80050a9e158c00d85610ab616a417d839506ca0fbc2fe876f008a022e2889153011600041cbd1671eb90e5635884210c910cde8238e87204a10cc77e4299a22a01f40c680730f6106968018e651fee10cc76d4113a08e413c74390252d4e3f7a03ed1fb01660cdc002818d04ca00ac02c807d037601bc1cb82ff03420a647b3407d80b200142a7856323f602cc19b801b031a00ac3d881a5031a00148fd82650166)))) (q (q (ReplayFast.packedGroup 6 0x6e661496a917ad06d60d58bd0836300147b741a7a53255ac0fe408181ca2b7a021d6c90086001404081a700564fec873831f2dae0bac0e041a98dd206a43958723188106a63748be30e3e2f7a0d3c081000a010c89580b127f6439c18f822504fe0b9c87e879317ba4feca7c82ed034d066e0949752822b04a408a408180861bac04085632c7102060408043069e53ec3b093fb0b5e439ca7c880105da066c0e1823b034f0afc503419ba9f2104a040c005008644ac1a790e70b5e20040cd87930476070404081c2833716bc40086e7224e054404081c08333147c28c9030832f439c0c3c3872dad0446389870d04fa18c489b4043abe6590c0c3804306d60a4c1478005032e0662021c5db0ab6010caa6813700c25d22021c0050086066c08890e68337010cb648187032e08bc0cd41a5834a4fea021d5bb2d92061c0cb819b000a16ec38981a717c23d9c0218f70834f5b240cb819b0bb615840ced541226d066e14485da832f176c00295072d9215842b1854f069e53ec6f183c12b7a1c4c0cb869303762f8417f812905f9065e5b6834f29f6494c3899137056a0bfc08d825703422fd436396e11d161bec8144187ad92061c149828f000a065c0ccc22521cd065e33f867d069e2f846774187ac8657cc1b580052be6176c0c38197068206648734197830e176c2b0855b0ac657cc002819b051609f42bd9137070e065ca168b96832f153c0cb92990c0a0be408d81bf01ee02c43bb87a28337176c2b0855b0ac6153caf980050e2606640cb90850d2606ec17f811b285a0aea0cbc197005603da0cbc0b10e36065a0ccc55b27b6089459e827f29ee11448a641979e9a2f8408c9137154609fc23684832659061e1a795bd0bb6156caf98005032e093c9ed8b3d29ee11441cf81872299065e0f790852eb606f406f914c832314c4b5040bf817e03cc0cb418f80363d7a0c6c4b70d4d025e08f809680fb190c03e4015802a0ce20b6c717061105a62028a12827f1a0c0cd412587ce473a089c3e7087503961df80e4822308e435740458956011207dc55b2f3d03b61ff84f081c3008cc0e40d1810a305a066c5bd253d03161d98af681830ebcbed407d8c72478203ac3f52cc501c600292ba80d302145274067af064362032c3fb208210047794059a0923e744338ef4808f11240b44045817e4c0a00dce3502423c7a002c5bb230e011437085bb230e01140348071165200142dd9187008a006c2d4802b10020722002c04700ca006c2dd8059000a461c02285a900cd01be141829303ed019e1e0819f016229bc15880670baa01bc03a9127150501d6395872114fa10ac54340478036483c00280591ece001400d86150782067c03a85bb230e01148938065081216a4a1281e9055a5d6c9ca8047150214cc057404790961024023860304a6049405740758f2e070a032c06500e316ec8c3804525aa006c017813e80cb01c49718065003616ec02c8005230e01142759127172e3d0433a93af0726411c6fa8efd2a723a1a038c0750b76461c02280710b522002038c5bb00b200148c3804500ca01c403e802b0036072203ed12703be067c1e08b9701624ebc5418a6f150e1c8482390251bea3bf4039c0250c7501c6002806503e20f040cf801b0c2a4a542dd9187008a449c2d4884b227a19143198441111614fc03981a700e212440dc818480e71854540407184760684306910705ed019600d978d00365a4400d800500ca5434037c19f078202c41328a2880db0fac2ee4067833e0a12032c01b0b7600148c380450b5218549719293049e4a540e1964b2a1e0fac10f9425222a4ebc03286070df200ac32d401b8b76461c02285a90ab615842e885d709be006a032c005049e05b410e83c101a1006e00d806f0b76461c022806d0ba247ec375853f0542019c03280732f6201e2033c01b0b7601640029187008a1bac150853f0daa01bc893806d0ba2175c8fd856307420c9c03c807d21aa5eb41468063310a0d9a023cb9300ce1ba200dc059000a16ec8c3804500da4a9403785630a9e1bac36a801b00fa031403890b9008d01c62a7856300360304023c04700e103162dd8059000a461c02285d100da01bc36a854f0ac64a94375801b00fa075489383a106462ac414681bb0c121e4c18f806305ee0d9c0d081293109006e69a966d003501f606694f680df00142dd8059230e01148fd806f0ba21bac29f82a101f63d0203cc0b3154501d62dd91870dd60112037c0050b7601648c380450102178c036806f074215842b1855b0a9e16ec8c386eb0daa54fc0788047003601c409491ed0182540485c8117052e0baca7e4071831a38d43a58027072d01be00285bb230e011404085d10bc601bc14580d080df016400285bb230e01142e8806d2a7e02042f180f10daa1bac2b1854f275e01bc00d80d116da2a04089941b01da066402380c1018901be193819080db00142dd8059230e01142e891fb0102158c2a7806d224e2e5c9d78bdd045a0764058879280db158c00283c1033e16ec8c380450ba247ec03680b5150101b600285bb00b2461c022808123f6178c2b185d10a9e2ac41e0819f0502435496a94e7026a2e4c0ec86f300cf1c8c5e840658a7e0a845fa40479ece011c3c1903e808f147c28c9048808b00142d48045081201942d480470bc2011c03680670089) (q (ReplayFast.packedGroup 6 0x73215ac5930b0a2d0c89e8ba2852b04b414a83bf005a0df41e5804b0732114407b916f230657345e7926707a203e41b387ad2486036416f81fe852b45bc1df802d06fa0f4409680f90aba15e40f18179091a005414a8203056a31ec0fd81ff2a82114c1678444852b03e42468015171e2d441b38063148d078e29e8f70825b04b465782ae825b0abc86883bf211a49a421a812d164227fc183412d8aba4c6c0968063191a0d9c061829503c50ad663e8c7b060d0abe71b8203055b02cc5234299852a030a145c20318fa0732142c2031c6d094e2cf88b3261508561508aa2841b519c306403b9e8e3dac156803b041a40e41298e08841b00ec1568f6b041a00bc14282af0aaa08540f2934d03de21ec01a83ef0ad2007c1cf91b701b108566ca80c1040e083c8d18e0a841b00ec15682991ed500ee1068f7a807300e401d830504290836106838b1ed60ab405881f705150ab6106953f1ef60ad47b5803d041a0adc01580f703be07cc1568e771c4a0304103820f03f616d474e42ad877a2c7c6a0903d1dda19c481d84070b6a131c0d682ad2a150ade7408b1f203d0ad67b5820d056a503414142b5805a3dac01e820d056e41e4671905101ee07ac0f982b4856f00b401e82b7057603dc0f581f3056600b493383bf05930d240d642bb877e03e4016803d1d02354482a8d5304060ae48668b8f20a62d3433842b980a655041a991a315822e14110844721fe2c9215bc02d1e223bdc07b81eb03e632a415ac2b105674b6c1eb977923050ac61df84070b6a131c0d69183055b267c8bb420d841a3dea129c025168e3c32106cf6b041a094c15642af9dda379ca0e8207041e468c81d42ad9f9a0a9e76880c1040e083c8d18ff084a7094c7b5953b236e3dcc75a8b091e49099681891b716123e52106cf6b04a632bc90b820d04c90a6e921804b0cde471c0e3c1c7051908360259269086a0efc84683e500625eb41469705238e007c1069296851b012c23480d906ce603a129cf7b1ed6094c1468299853239dc71297e91afd0a6658f8de72a723bb2146c2531ed600f41468e771d020a3e1d780b3077a2a02146cf6b04a62c7c7aa4257877a1b8c075834d068606b2129cf6b04a602dc01e828b0406095c14683b915020ed46ca83f72b6a47f4700428d9bde54e477b428b807a3a046bf825f87724cba12bced12a723732129cf6b005a485c129828b016648e40ef82571cb638947498521161201e472693c307ae4fb212bc20304ae19c47f8825f20e10a2e7b5802d242e094c02583bf00a210c420391c7179e1144059927d19ce4f0c23a846900f256448b782a107a2490c37e92710eb90a262129464850b00f41428def1dee407c9ab9052850b00f46f78ef7203e00dc3438b70850700f47b0427f841e5afa132c095007a412477b8b09236e3e7a12fc20304ae0fdcada42579e0e3c3c7688e2507ea56d2129c095007a412474084f90406048caa195b50f021dec1e183c510b22074a0a90c08493167c107840310a619c42c385ec84731b8c618422d8162291a0fbc203148d06e63c78068834f009c1019681299d056e1f1928082230f642af84ea81031c5c0d381110dde02040ad41a78e2e07da088c71702221f7a036c06d1ed62f740d3816f037201b40df87170a7e14941f58f4706622f5c2d782a682df2f740b741fd88064c7a0f7c02503dd06e65ee81b883df0ec4af341b980da06fc38b8005054214fc0b781a71ed60ae498b83eb03de3df44e381fd0372047c79241fd9f5a3804c008f0683730fd41ae81b9093e3c920f7d4ef207640c47ca8a91010e127c4e481b99702207412341a7837e01b479b416f80da3dac0368e3b00da069c002816f1eaa009c07781231ee5069e0df87170a7e0a840368fe31f9a2a8c0578095077a05ce1d78bf482df40ec74e9071004e4e0c3bd881d02dd01b65ee806c80fb110c2b4839c80db01b40b981bf0e2e14fc00281b10de2147403e4173837e01b45ee87170a7e0a840028fe70de201f60d38c2880db06fc38b800500a201b411381fd00fa0cc40dc86f102e614fcaa681ef0d560a0c147835b17c506e6036807d066207f41138519037e1c5c0dc800515462f5c05a8391090e2ab4599814502923b1203ec22d0de206fc0fe806d044e146438b800500fa06e60dc853e845f208c40d8847102a03b203ec3eb0e2e01f2116c1bf043b001479d41fd97ba01b41138519037e1c5c29f807882e7146438b817283df553409c9389067906e65358139311202d2036cbdd03de06fc38b80050a7e01b20b9cc2903721c4c94c96a90e1a44ac197832917921a546198173166501f65448c2880db146438b807d03fa01b20b9c14502e6455c01e8acb0fc611d42408833184221a460a406d9e9614644e489c70e2e01b428c822d262e08746d7422d87e61464208881b214627244e38e971c522c2426481492882394410fc59d29c901b672f8fed262e374401283b109921a2c2ce854f00d901f628c80510e2e3d643788c290e261c34ab583290c622ccc03e82d8843b0fcca4c881b2146568c75c41ef97ba14640df8717000a14fc0f781fd8de207de61496a9225604460888c3283df06fc00281ef000a0ebc79d96a71eed07be1f98fd11dde40d4a7a8149024631820ecc1212c25074e01e8dd683870ec48b241bf8e2e06f62dd91870085) (ReplayFast.packedGroup 6 0xf475794f51036428c24c835d15e205242ce9249288102ee00a8f5101763ac20dcc35d0372495a05dc0bb3066369a05dc0151ea23da405d807f0076503475884991e660aec1ae82b8857700a49339541077a0b247b742b9837260f205dcf6901763d7210fc787014502ee01d807f01763ac41fc849906ba010414a8f330a2e0524975878b108a13d430780972d5902eea9f807f843e01fc00a80bb05350ac601e8e70853700f47a740bb843e00ec03f8b1f06ba00f473f8e1f0a2612640428c831d0a00f4b2880ba843f087c71b42958372451a10fc21f00fe5b6a10fc0151ea1037e04190a32e96566c853821f1f2101fe14d829500fe037c711828f8182081c10781fb0b6a3a5a06fc0df052a01fc01d82b1051d0ade1d78a80856300ac15883bd01ee07ac15ad2db07ae5de4a8542b1877a101ca7a88230ece144c015804b2a1615a42aa83af0b2e2a045fa81df18390a6e14a8b1f00fd0a5600a8e3300fe00ec00a8f530406020c1f98513093253d460c800719063d647568239aa66341a06fc07f0076037c0588b1f047235f4c198e228473144ca7a881d0ff608e41f980c5075e51746b798431ae908e628983f3154614f40628d8481bf01fc00a803b0162037c73d8e751c3a35dc28980371546604429e8e56839b08e4068407f80fe005401d8f51052a02cc71b802b040651ac3c08859039a35746ad8fe11dfe052443e90c314360e8406d9060852b38dc025820328d61e0442c81cd20c635746ad887d0aaa430c1d081a720c210c48e386b50529073624c820328d61de41ae8eb12e962bc42ce86a481cf10040b1407f802a3d446d3959f1c6d0056073801500fe061601e8f6281cf039c0e680e700624c740c28caf01cd061600a807f030a00ea0e7c3b9296a4234337843523960f948e69805248506167c1853d07723dd42898bf5076a36b2073d473002a3dd403f80e7039e061401d40e7839e01fc00a803b01ce3dd20a8c04b238e131c228815081cf126428983f30822206c40a805301f23e0c0b5853d06a62f5c56590ff01ce0a9427a876b0fe64e320b1c02302c50a5622c97c6845b0ed41dc853d17e9073e14a807f002a00ec058829b045a02c445988b1099216740e742ad86ae1da40d9429b853214f455142999d463844a9c8f14852b01fc00a803b0a2608b674a8e032a723c2200ac22d242e0a54116801500fe00ec1f283bf0c6e49a421e8435211a014404a842529e600f440d91bd02365f246a782e100b10a5600a822d039b00c41f29591003e571c2ae909507ca5eb414c81cc851715740e642818006001c2644239a26613b49a1422d802a32bc1c5801580fe08b400a81e3807a38d200ac1e30776012c1168015005a01fc01d92ef263a02cc016823902f506161dd804b005a144c0c2417b82f601e2116c203055a005601d807f03c60a041168014817716d49f6818f0175005607c9217077e00f47438c7918ee39fc70f853d0a26126404289c919061324742859d002a123421297c927da063a142c3cb07310a061dd802d01ee07ac0f98cb904a70b24159422d87e608b412984111046211c07c803d040600b47b38ccd1d5e332c124826785723d92129c22d007a144c90b8f5e845b080c01683f3244e08b4208881d0ef6024490b8b9f0a7a0654b6082be845b144c90b8f79141e00b407b81f303be485c15883030ce23dda0f1c07f0076078c116803d016e094c6c2825f1d0d094e01e80b704a602546bc94f31036428cad18e1e84a722c4459825f1aea146ca798aa3103a206c29b8d7d0932094ca058d830b3a35bc20381490b5908e628d8266845b01fc0f1803d016e00ec1f9822d047202546fa856f0046306211cc03b00fe078c05b822d04060fcc1dc8a81076a374c28d95b51832381c010931c845b080c01e83f3045a025428d95b518322a8c01185371bd908b645888b307722a041dc820307e647f41da820d082220743bd80911b6636a4aec940a841b144c36241e380fe078c106803d1d0e0ee46c283b50501083603f81e3007636c41f9820c83c700ec03f81e3047214f41f9822d074202c4207803d15462074289877b1bda475c73f422d87e600f4116803d0a2616845fa422d9bda39fc106c2031899078e0588033263a0ee4540853d1546144c1da8da8803f012c20d801e839314ec09b835301164ad4a32418581664bbc551817b88f64f0c1e5959080ff01fc7b6412d87ca5fb203fc12d071601fc142822c82a31b441854115858a48da06fc203045900561df85b5005a00540c280df003e191421a893d06fa12541e5869128ce182a045c53b0dc605ea03fc12d0c6e04b407c83bf005a078c635807f009603dc045864703d607cc2ae95c707960f3c1cc87cf2dbe03640a982d10229022e14a808b040631ec145408b805a04b403f80f700960efc07c829503c631ac04595c707960f448bd9183251a4214025839908b207ccb3d87090419022e1c283bf18d610d4016805306da0de40dd8b7b171e499c1db829b101e573443b97052ada119c5d2407f877e04b414a802d056e46441e8808b0406592403f8e9103f607fc96d828b06a607242a6860305d6352a045c3bf056e46441e8812d01f20a540f18c6b086a10f4016964917420ad42a68185219a022c15c8150856b0ad45c742b7825a03e42ae83bf052a078c63581cd9972))) (q (ReplayFast.packedGroup 6 0x1704140417b8166095c14c802d242e49f43f7817a85af5b347dc429987e65b3479f4257807a0fcc04a8edb02920a6490b900502463184a7a41c98aaa57ea045c08b002a3d3412b80b10391095e00a808b007609ec7a28f4d0a7a144c5e54245ad9a3fea0a8c5131545022e01d827b002a29847a6824505ae022c90b83bb1cd2386c24c8513010a31bc1a9853d02a227246418e6e811709145308e1b010a012c63783530a7a0ef40a88e6f0b3e0baca32825701150bae731835d1cd20ebcbb842d7807600547a6827b048a00f4732424585ae485c122808b28ca0a64025940885cb489c16e42d785ae298416e83bb005a0d4c29e80f901ee31ac0a882b383d60aca16ec03d1e810b5e530829901060d4c1f9853d077a31740a896cd20023fec24c851301750a6601e83f32d9a3fda13dc0151e85095ea04824587960f542c641d7826e14ec1a99131027a4d74af7407f8d020e7202dce550576386a01fc1d728d5005600a803f1eae016ca9d807e81d714dc16b40bb9392320a03fc0bb007e005403f80eb1c650516423824881d7368ca9c8eac8177016ca9d807f007600fc02d80150176051405980eb048a387472b8101017a39e205dc03b00fe0fcc01f805b002a02ec12b84111036428c13d8e1d1c8a4b3c144c207041e468c73c427b8406291c5cf853b032a3e6413d8ef084af00f42888137167a32e47a78f5b28ca1b8c1a9825722624e6c6a540bb807e016c00a84a901763d6a0d1d67b034509161f984111036428c60c80011e5e4bac7564153877a1d8a0a2c51b1e5d03ae0b082d9143502f616e810480ff00547a8803f817a3adc01f80eb00fe02f401d8dad076200dcc09824481d701fc05e803f0076016c1f997ef053203ac35c8d80807f02f401f8eb681d7009c075403f8076016c03f80bd19c600fc01e83f3028a3fd482c851b02920404a47907d1036101c8519441040e16d45bb919c828b051429b83e905ca46f20a2c0b3028900fe01f8f8281d70ebc144403f87e6481c173853b0056014c07c83bd244e03dc63581f302a603ac17583af291e05cc40d90a3013e4d0c01f8ce91ada2b1c5968193089a2f445da82a5060a0cec10490aa85d7052c79340eb877a14ec07c8c6b0096131c8e381ad08a20d1c07542e7807a0ebc741802705130a249f542e5825e09640b08b330a363ce216ed4b72a6d0ade28d810081d7521c07542af841e030205ec05b2a7601fc01d805b017a2c7c15782b71c550abe01d807f017a0abc58f805b05ba361473082e3806e604216ec53700f2146cc198d74855f01fc05e803d016600ec1578b1f1cc23a1c715851b0292040450d8ea5296e425215bce190a3614dc03c42af80fe02f4059805b0076051629b80790a36051404a40bd80fe02f458f8e14846b00f470f4131877a0ebc5c740bd817a01fc01d83f3047e538205ec07f00b600ec09883530a765194212813707e644c409e80bc82632c7c72040d380024a9a05ec3af01a501fe03f8f6c81774fbc2c6407f9ee200ec03f8235016a02ec02d807f2a6e0b54b2f86e30262041405e82fb0632059a11ac05b00fe625415740bb82c20b7450d407f80fe016c05d82352fde388211ad7ef306635ea05dc0270406023c3be87fd2ddd01fe7b8807f00b614ec90380bb18f604dc371835304ae2cf43ad939b2261054e0f5853b025612a4a80967b22fa054c89840bb840651942128555060101fe02d92072db638da02dc01500b63d5c02d8f7500b600ec03f80bb046a3adc289824502925ffc6d642458d72373a11ac05b1d6e02ec01d807f00b606141de83f3291e206c79c84f3080e144c7c08101820253a20a2c3bd056d02ee03f805b01763adc35c8dac817700ec03f805b030a00ac029851301f20ef491380f703be0ebc0b98655035606545e890ff165901fe7b6805b802a00ec03f80bb028a016c11a8fcb29e6206c85183f31dd660f40a490352a66028a11aceeb2a7e379401b83b5283a0b0430b405b828a02ec00a807f0076016c11a80b5048908d601e8235012a0b467738b090d4108d6a7a881d0f3a425405c82351d9246dc15fc2d929ba3afa11ad4f51036126428983f3057e16d420385ad02923cba02dc03b0176051403f82d100760054a7a881f0eea206c851851300b6001c00688b3125627240d5897b045651a48d58d8e80b753d440f8775103612641718d8f1de20ed40f2805d046a3bbc2cf80090502016a11ac0e329ea208c3e4802f2346088c1038235065a04cc8db80472c390b8ea7a881b21461264578859d03f6081ca3480371b450b862d1820728390b4605382459166091215fc0d11fa22c248db8f96828b02ec01d8145057e0b4216fd53320990b4675983f329c203040008207041e60448d18fec857f051405d803b00fe54fc1f982bf2d16364a15fcda9057300940f783b12d46540a122c8b109924974523811b0b8219920a2c0bb028a00ec1f98513048a03146c3424586ba53d440d84990489051605d803b00fe54fc15c83f329ea20743ce881b077a0afc16883bd00a21264289835d2a8246dc1648161075e264c5968c83028a3b12168d0a309320344279913b0796101cbd68f28857f0ef4028835d057e55048db83af05923c6419a8ed4857f12641ae94f510362bc42ce91b703f63c641038c4485770fccc1f42458182091457842b9812a) (q (ReplayFast.packedGroup 6 0x3dc0f581f3077a0b2415a414da8ce468a098c14d026238ca0a6c1311d5a03e4098803f003600ac14d933f077a03dc0ef81f30ce2055c29c81731a8240ec0d685b5080e1cb40a641738406069a0abc1eb03e64cfc01583f7040606642088d07040e07ec0fc926707ae0b3c161413181f2055c01f801b0e2e064c99f83bd0056489c07b81311c4a0ebc2aa851908162b1c5ff8173103a55240dd819503561fec6058bc1165a2f445718370826304c40159227077a4cfc0da851f02f506d6147853902e6146471d41a78a322e7a0c9c15703c600fa0bdc3af018205cc11581b482af2c7c01fcf432a7e3db400d8e3702ae14e409b803f1ea1055e0aa81a71ea1055635e8f68807f080c2aa803e825b2c5c0d08c26822315542cf87da817700f475740a7814e05ea00dd53f0035014e01e8f648037014c0de801b267e044200dc01b0b76461c0de812d00a600f405d801b000a06f499f8e6520123fdc01394a30a9e530205dc1bd003616ec8c380bb025b0efc1f1802d06fe1564682853501f231ac94686ff0d9a1d543ad869108ce0d1c906850903265f7205dc1bd267e014c01e8e3500a6006c00281bd007a3d947578f4f0b5e009c29a83af294602ec2a793ef0bb902eea1b881d10361dec85180bb05824d0c000813d011a046c1a99130817700f48118fa1025a4fa4826401b8036014c05d81bc82134cfc73240bb807a4cfc7a0401b80a606f40aa8053017606f400d933f007a3a1c0848c7718f20efc07c802d02ae0f2c1e783d12a96550496d941a82af00f463c837f05160df2084d33f18ee49043808409077e14cc99f85b504e246fc6b2919104460f3c0848a208037014c05d81bd007a4cfc757933f007a3d9c90b933f007a006c7af410982ae49ea00dc3f70a6603e41df8c6b267e080c01e802d1996075c00d8f1f0122127c3bc80d104cd02ee02981bd0212092401e9021007a4cfc82c80bb209509260de933f00a600f471a8053007a06f499f8f4f163e014a084c053037a04240aac03d267e3d8a084c053037a4cfc0848111807a3d9a084c1bd0a664cfc07c8053007a0d4c0aa801b1c6a00f4101810901221e043bd8847103a044401e9437075e0924811415582aa5baa084c203007a490491e801b0d6a02443c0877f10b242fc2e585c9078a0f1c08484cf06de3d3a0c5c34b06820a5a088cb1f1dcd02ee77c83f705cd02763b8839880a754fc7a18e37031606f4029811b013a128c9668f70813b014c0de9701013a3da2029c18b037a45a40c58005037a014c782906d01762ca481740bb85024f9a029c18b037a14d4370835327fa1d6c37f80532f2a0442029c1bd03161b8429a83530eb61c14271816b01f24cfc0028053207e02ec81340539d6200147b786e10ebe1a449fe8053041e00ac14a96d72f2a4feca0d81c1143a0ba452242818ef2428c8a3933f208d075e29a815501f25baa0d3c555034d022e380853507fa022c048813d0ef20a1c439418b837a4cfc140818b1e9a403c733900b20063b7490b81d71ff1062e140818b037a4cfc14c8e8d1c4239f47448e8f041e485c1d1880a85330a040c581bd267e0a6416b8f032086417c90b902b2eae4cea16bc20305ae214c338854f03be543214cd06904060a6216bceff1de6485c42b8ee8828b05143c04299a0d2411483092172dc640b214acbbb17662b0c29482a5109a4f6488d909a85033d0c0c581bd267e5c047908f6f1eba3ac47b6849f06be0a5213dc59f2f79062e13d81bd0b6a0a641408f690fee0f4c0c584d524790a6613d81bd267e3d348359063208e3a447828203242e0ff41c7876c82fb0ff40be419187ba06448e5415782ae14cc27484090a0645f434886f4850316d429984e908124cfc38091bf06a6181c6b291310dea15f40ab86910c8e519a13dc1bd0a664cfc7b68e371e863dc47ae8eb104061c0492083fd1e4204842da809102fa1de2122c03d1d01077601e8e84837b07740de801483bb077400a422d832e07120eec53d000a0d4c370875b25324fea0e9c02b039f065c07b412d8a7a077205dd3e70ef2428c75891471edd022e9ad80908077403c28d8ee3048a3ffa00ac0151e92022c09680bb002a00ec0e78f43007a00c498e92172b1e3b6c04a94233029073e00a8f45025a022c01d8015017609ec0e783b9296a1094c1597c8839f00f476d8095236e11bc7c383a1291252d400584e4825b005479f803b002a02ec7a18f2d05763aaa062d1b71f0902ee04580151e9a00ec06280311e86298431b80bb025a4c741dc8ddb1a4e52d421a8edf02a3507410396ce825b00f4096900481773d0c530851302a208b431b8d8d010a315428984990a7a02ec0e78dde82a33d0c31b81d307ca00f476d83b52746206c851948b303e3e1a062c151007600540458f43018a0a047fd8dd51db204d417042819e860a041f9968a85035fbc6ed40c5807600540a88f431e7e144c1f980c51b41054601d80151e9a022c29e8f43281a029c903803d02a240120bdc133074d022e00a808b1c6102de34e8e1a8117022c01d827b002a3d340bd80b6848b0524bff40b7816e0b74122853728e60fcc16b851b1545091612282810772095c9978dda85030ee49978dc2848b0a041f9825704890a067dc8fbf1b86009c1d881c882f7022c13d803b002a05ea12bc1230a360fccada96130cca) (ReplayFast.packedGroup 6 0x3d9c7578cc9039d06a607781a903625ba48fd8ce903aa00cc01e8e85006e0fdc1dc83b5081e206c851809f027a06fc74e8533298654840e9921c837f07541da83f7081e206c851941d040e00f47428c8b291639440fd806707ba10d40df41d582d606f61da80c7037a144c24c867a83a7013c94b8a2a819b10145e780cc839f0ed401183f70a3e0974b5b41b5881206d41dc8bce818f008c01b83f7076a54c4a0e881d10364ed4a81877b21460784bd7809f0622031c10941bf88a2531a0ccc5132746262c0cc41b5877210c4203853308aa548434c857501e619a476141b1835206c48fd8ce9036a397c68f81bd804600dc1fb83b52a6247e40c9c193276906d61fb95f91c7d06c60d491fb1c5205fc76a41a9a4b606a453081b519123cec644809507ee0ed4207881b2146522c20383b9179e06c479b41bbaa42013c94b41b59d5200f475785212342207441d86b72ccd06c61dc94b5211a0f94a9084b32f8106b676980051da906a65308b99035106ae8d18f3a835300f47538f1f006e3c641da981307ca0ee484694b51e5232ec79285650aba10d434241a587ca0ee42028455211a52d45e78565086a16ca077cda301de19340d28f2e834f167c24f83f529d2320c40e881b06c60d8441d9237099a43b435f81a6834b03bc8db81a4834f1aec98041a59d5a322478e41a183be497a0cec49925550666a05881c832b428c40d8a7a8327096c40d418b87ea57e20c4c241244105fe9c2877b02fd058e01183b514f6540c40e97b51d7d03be71984b7031205ac3f5803d23f63d641fa8f4f1b463ab401181632aca03bc7aa813d02823d6c29898211e3906267198da303123cbc1fa8ead006e29ec40e881b0ef6428cbd7809f2e2a3c720c4d1fb1eb105ce031853f0429055e01e9004817f172c2e4854f078e46cc1c0401b8036055c00d803f00c603e41df853d18d600b44fd85b503f6550459e85f70442088c0a6920d061a111c05f924282af187cbfc803e81bf00f473f40d9a12a0b6c06c404787e250a201fc047007e54fc7184047807e3cfc01f8f43075e011c755801b00c61b84002803d06a6009c01f89fb07ee50dcaf3881d0a9e1dec55584850a7a023408d82fb05fe44c4190826905863d02023c01b0c3e00fc7a183af00c616d406f93ed008e3b8c76f96d31d79011e01e970b008e401a096c3f51dc9029e00280a681bf00ac4fd91a32a8217ec06f410f87e652f2053c3e70dbe14ec4fd916929e2163497c9299094e1294b0b87590cfa53da01fc03f0036029c015803f003627ec8d195410bf6018c06fc221026e14ec37183530eb219f42239130814f27ec031861f07ce16bc8738071070e08942b0855b052647dc2c6403f803600fc053806280d70fdca7a849901a2206a01fc03f01be043c03581d3053501ae035810f8036037c002803f07da0a6c20383bd003a542c2fb909507b6467408780d881bf00fc06f812d000a074c0f141558a3e0982096c01b0c3e037c01f8e151c7a03c6a9980c081cb080c0a2808e81bf00fc01580df000a03940e780ba81cb00ac1fb8027075e579c2a7822c808f0d4c02584070e6e00ac4fd83bd098e0074913804701ed037e00d861f00c600fc01589fb06a6037c0258407077a131c00e922701ee1cdc023d50b27ba114422c967b0bea011a06fcb1f0309022e852934280d7187c00d403faa7e00fa031c625000a188a01fc03f1ea10156317863d0882516a01fce37007e00140e9805500c63ac202aceb11eba0104a7c806a807f006c30f801b007e4cfc312924100aa3e44815901b204e39cc77481210406022a02ac03f003614cc312870100564cfc4fd805518fa468caa08221088e17cca3340559eda009ca6787810f92080c01591a3040e08c40ef81c50a9e50ec3b2403f803627ec01f804b077a10c426391c7080e0e6c312868308a211642fa93dd22fa00ac91380f72cf6011e29e86d100aa1a3432482d30656062417d403f8036189471b853d008e40ac80d90271dd240a4101835301be1f1401f40478a7a0d4c02382031ed9011ea3587810f9200fe01585b527da468c0ff8207044608c402381df176e44c200dc03f003606fc01f80050056006c38b90e727f614cc0c393330382069488a81a880c706c40318f511eba009c8a387870ef65b44b808f2080c7409cbcd903e807f00fc072806319c600b407b81eb03e60eec12940e581ca018c0c240e59eda018e01f8637007e485c072803f005a03c4172801b01e200fc07282dd267e046403186bd1e89018e01680f70e2e04b48938062825b00b407b804b025a309c08d81ab3036064a078cf4301cb00fc0aa801b0e2e055c072803d01e20efc0168cb902e61af47af4157807e006c38b817b02ad018e1df80f90e2e07ac0319761032a31ac249849508b210f40c586ed0d4606a20cac063034206ac0c9856503761bb435482f683270efc01683812322118c14241578e2e055c072c0e50339055e1df8c0d187e03c40168cb902ae05ce07b82c90565055601f801b0e2e05540b9817b967a05ec31786ec82f732e459e86ed0c6a18cc5a7415582aa006a0b9ce3704062e9a0abc5890b1e165461d8c3703aa2dca098c3f707e6389201fd53f02623d240988f3f026238c401f801b2e16009c1d7945d0ffa207c2058ee1267e00f476d41318262338c01f81850056))))) (q (q (q (ReplayFast.packedGroup 6 0x507453d8207103a019c8af84370a560e0a06fc0df007a3bd401e941d2a62081c40e877b2442597c0c74033806604120bcc3b52e5a50da026c0192a6d00ce5308033080a0ee4a619521179e013c02681bb2ef2071467081fa82cf4c347134105813e04140b381e3007a3abc0878283006e05e4c08809482f314e48fe83a1069e544a0b3c10f007a3bd4824941d2a56081c40d81f921460b54a458f9c820b027c530817902cd035e08295370432035a0bcd4731d6638e42dd810f02fe05e41a785bb0c360ed401b80232a064eccba7951282ff38e4011810f06a205fc05783b5283a0684a81417f86a214f41da951282f302bc150853f0c362a8a03fc68300fd059e0b3818b02f251cc0ea41799eea04dc0bf8511186210e498e83b906f605e442f80132f8a548a0bfc10f0822206c8518f271ef6522c75b4167a9f205fc0ea81052a6e597c19280d781ae059a0eacf0920de0b8c7f5417fab2a597c103810f1e1254b48e0409f813e368404f82dd02fe027c79f41738c3e005438b817282ff027c0bf8caf071605fe0ea81eb1c62075c0bf8ec683af0fdcafc85e51a1206f20eaca6102d6084c0f585e503b207540f981d683ab05ac2f281d503b30fcc28982150046076410a8023006e076c67881bc842b386c721865d291507660ec8ebc84270e340f541f38bca05ac06341eb8162033430f825e83af045c77041d594c2045c735412d87ee04b2066c03321ce158c59381c4813f027c06680ee822b428c08a41d3807a37ca0dad84107524daa077c03d1b49033604f80cd01dd06a60028dac819b033432b4117836a074a066c0cd24b62e6498d811b022d057601a94c2822f045c530840507ca0ee4a90908d296a2f3c2a383772519045e6dd868907ea104440e883b0d6e132a08ac149022a0672066ca610352045c0eb815d080a179406681d50a42314c1dc94c30376013cb1695c10f9d0336066811682bb12bc20285e503d614440c691932e56530c0dd815d2c5a4bb20f5c3f50822206c8518d871b3e08ccb2f800124d5075e08b85e503a507561fa81d50822001c40d8d9d2d0636b208bc1d7022e53e46d58dad04ae367a0dfc129069e0b540cc82f70cda06fa08bc11703ad07862898daa83af36ec6c3818b03ae36aa08bc129069e0b54b2f82f70432085c16a812927da5b0413483d707ba17fcb03811700320e7a0ebc08307ea144ca7a81d51036001cba594131b790756208881d0ef65b446ce41bf8dda16e40ff41a99ade29842f281a91b02167c0df8d7f03aa35cc58481d31ae907566b78a61035236042cf81bf1afe179416a83b929865484027977903fd06fe04284c929ea003440d90a3254e51a4b228d7283530f8c0d480cd1afd06a628994f5103620542d7954f1b0a5004a7c8d72822b179ca20409f81de06a408a809f037e4c6c08d83b9211a52d421285e503765f2475a41bf94c2045404f8b99037d06ee1dc81bb298506fe98d811b24b600dc01883e507ea0ee40c9908d296a1094be481bf191254a440d90a30142081c65d8066837f0ee459e92430d02548468c41b1840e019a0c5c5af0066158c873818b1ac5067e1e8819387725f820c5c23d0389027e08a818b015e064c0d88e1507ea00dc71795293022208c40d88472146027c09e8e3b0b3e16ec1fa85e5077249840cf932e83630fd401182331d5200dc1fa85bb0bca0ee41da941d265e47e4103861b03be0d441264193831602bc08a81931c2a0ee48f580370bca397429083b530222a0453e8e9b033f14c430d41938316045401183f5032608cc754419380460fd411997f50046347468d83b52a56064ca814199825259620c5c19f0b3e04542f28a610772074c0c581bf1c4a0ed428993a3036238ac29e8989033106fe2cf85bb0bca38ec04284c9076a06649188994831729842f2811503a60ee40df8eb50106167c1a7816b07ea179428984c929ea2074411915f108e5bcc64883b50aa6062a0e9c3b9080a530c22a85332a422f3c009804f252e15ec1bf8641079e487428281590e1e5c440799180837f06fca98941d103a081c3bd965f2f5e3c920dfc115077206fc041859f0b7613240e9853d076a06620e9c5e50c361d444ca41bf804616ec1a783f50bca1c5c536861b1036428c8e08207049e077ca8241b19046211c40e915f1076167c5ce9763243210942a782072ecd067e08a83b9033e47ac1fa8e27076a00dc9d3881b2146027c050813d040e5b040d88e4f29163a6a0cfca612fea067a066c3e3077203320cfceb707ea54b41dc80372382027c103813d0066067c0d881fb1ad20f5c1e883dd23aa0df20cfc0370046076c0cf8f268363115429985f903f5067e57c8eb6831716ec1b18361132a262c4b6861b0e8e1c5c4cd826d0d7648fa08ac18b033e045401e8eaf012a32240d8803d17323c7a0d8c03707ea0254a94881b214651a41038c89007a597c7234115807a06c401e859f07ea12dc92d8a7b283a206c103965f03f2391c0c781148363496c70f419f87ea008c119818b007a3abc01e80230b3e0fd41da8a7b2a064ed4411881b108e428cb798cc92205062e530818b0362061405d8095006e067cac5881b21464aba0d8c03d0362496c70f8c79006e29ec40d90a3253651a496092488363496c741418b8316061401e85e500664a6c8f58563219a119423e980b1846) (ReplayFast.packedGroup 6 0x46608d81bc81c3001401e8093013e00cc53080e1023204bc7a04119800a00941d89803084a04b49f540e1800a00f4049809f01c24c3480440e181c2024c04f8033261a00f41d88e65012a3b6c59d972d048e3d32070c005013e3d2c049852f09460f9c01e809f00660ec49868e6510ba5d72049c09f0066024c07040c7808e5a2a049c09f000a3d2c0198093004a031ca5196a300e5031e04f8eaa8127027c718809f0126031c0198f45004a0ec408c8005039e4e1c7e181c91f8104661d881d7270e3cb2063c09f012600cc063809f1c61031e0638fbf02f23b7a063c16f02320ec4063973d02464b7c77140c78bca138c0638ec682df001408ccc4b0762046409693872932342c763881b103e00dc9bb938082330ec401285211f8a342c1fa8ec705964f9c26193ea8127027c718809f03123d340498119006600941d881c320220fcca4c881d0ff60dd40dd816f1e99070e04f81891e9a024c08c816b0066076c0e79499038607520e7c3f707e63b820e1c083004a0ec41ae81c3293220743bd87fb27ce0dd425e88110b7e3b8c6978d2d039d076e019809f03123d34049816f86da0014311816e837715548094093813e38c404f80330376024c80a800520265c2c76f40939a4a348c0b583b107ea4e9c40d90a301263b7a0ddc533013e06247a6816b0a3e076c05881bb2b51076e28f8033007a027c002812d293220743bd97af1e825c7c78d41d787ea0fcc80c41bda7ce1dec40e95c883130624002809f00660d4c29e8eab025a0ec4a898e30837717947a28eab198206f20c4c033013e03867a480252ba23aaa030c6190dbe5dac29b85df2c864ff426b854900c1027e04f953b01c103a620484051df5038604f803301c20624074418faf76564a0c4c3b10022001408797bb081d03a670a80e1026200cc01283b1006e03a4a708b19255e3a6cc098e5c81d3038401980e9006e04c40dd416787ce0622074c033013e0384012813101d247eca708ea081d304c401296891d361f0c58c94a31c9e47fc5b7807281c3027c01983b101d2004401e800501c2059c1d883e7094632dc40e852b10b905d61f38005007a128c297885d103a32dc0b3d30d1df503861d8801107ce128c1b683f7006e2c648ff813d02ce02bc29584c501c202541e0817514f9059e1d883f700220f9c251852f10ba517a074c0e9013e063c0b38234831f03a404f8033006e0fdc0eb83f71632063c8ff41d7837605fa0ead68510390716b6184c508aa58d4b5280f281d30714019977f01d247ec71441c5ad1200ca0a7ceb507e6075a04fd1fb013d049e58c9331243903a6bf48032813f053c04f803303aa071475c810f004a0ec40ec812703d220743fd80e906e9049e1f5802507624b4c08d81271d6a144cafd854f03b63a9a0f4d3a326e63b420e2c1c51d71076e1ae949903d620720e2c03d004a0ec41ae83f503b607641f5802f25aa046c754852126e63abc40e881f080a1154a5187750a9e07ac95b8ea7073e56acbbc81e9038907ae41d849f26a213620edd58503b30fd401281d7a9c23ada0eac033013e0fdc15c414f8066027c0a7802503aa075c15c8f0b294603a62a7802f21aa16bc07441d7829e0ae478441d5ad16053e1fb83f51e15027e8fd8033013e053c75c83b100220fdc58c81d6812701cc8818092829f38fc04fc3f5013e00cc01283b106ba07540418c4b196e528c2a88557103a208cb1e93eb0ef6211c9f381d9270e4fa421384c3097a20442d282050f761ee440987a50f7a19dc33c827304ea09dc33d814f0be25ffc10841d9876232dc40d90a300223acc0ebd27f2b650756019809f1c2a0fd401b8e3d037749fc58c80a0813f00ccbbf8a632d1500ce04f80331e7d06962d790e7219601c204fc03305ba51cc04f4151aa66507204fc033013e3d12097c12f02a100ce0198da30066069407741af807a37c20d2c033013e534a033d7b71c1500ce8fd8033013e019c14d810521c2025401e8eaf007a563c1d08f6507ee00f401893a71036428c9f1931f1e3d019e019809f14c2019c7a98ead1eb2484401b81a5025e3cbcc088f54825f04bc2548ce507d2101422a852b2b564f948c993370539069690883f702a20b640ca91fe82a30fa420284550946160c26281a106ca4554194914d02be0a44bbc406780624c74759925b00ce00dc018931d02a260440d28f7282a30f940188193263a0ee468b815080cf00c498e8f7724b60ee41f2803103264c741da941d00ce081c68b96ce80cf4e9c40d90a3006e4ecc0fe82071a06019a019d1fb0065062636f8619229100ce019809f1c6606240578ead02f23d640118fcb076a29eca81881d1036077c3bd90a3244256cc08d820721ce07ec128824d07a20f742b3861a834314aca8f418f827a13120c4c0331eb2027c01981891c66063c75683e70a721bac09b84dd2c860ed401b83f500464e9c9da95131036038c12590a325e606ba0c7c3b51d5a4e9c40d90a300460fd4a8181df2b66081c1a79513049e14ec30d418b869e0a7a0c4ce331dd640d453d881d10361dec85192212b66081cb2f874a82ff00f47414105807a3d7a06fc3f520ed00ce04f8a61020a00cc06f80bb007a05fc0c581892436415a0c4c4a30a5646bc08d8188831700f490d8e8282ff05fc251852b235e046cbf5922082ff00f47428c790b3e)) (q (ReplayFast.packedGroup 6 0x4c3406340d3ac7606349bf404f800a01346d783af009a031c8b4804f1afe00441fa93a71036428c6b7820f05824b3c0008d7305524faa027c0c70dd6017c1d080c7026e004411385bb230e0014aed804f00fe14e495440c7809a031c6b8404f8b5e013c0ff92d921cd031e1d793a7103a1dec013804d0b5e4fb40968d9c80e700f40028f64809b01cc026803b07ea4d5c0f7854f044e001470a81972d2102de0028eb880e70014a6280b7000a07bc2a78eb92d2601ca05bc04d007600940028b471c5102be0028e3e809b00ec01e8025000a013405b80af168e3bea05bcc4b007a001406380b71d5d031e01e802507625bc48cc8efb209a3554b9e82ca809b00ec002804d015e031c0578025076200142dd91990ef6207462d80d3035a564c7878b3b2d963c5a069c3b1004a316c0028175021e58f2057c3b12bc10136044803b044e0014058804d015e031e75c80b787620fdca1b8073103608a4b9c40af876200140128c5b1d7101361d893a726ae20743bd8eb3270a072c1d893a7103a1dec910811b103e1dd49ab82270b76461cbd7804d23e6038c9fc806300850136b8f8ea68023024c022803b0066004402680b7015e02dc1d78112816f02dc6ba8d7f1ade0ebcc0980010ae6578a05bc6eb016e0ebc0028373103a564c9d38e0a816f1bac1d780051ba2017e1b9975c809b00440498045007600cc026805f015f35d46c081271afd017e019803b008a024c008804d015e017c1d780d280bf00cc00880450076500c3bd881d075e017a057d2b11b9d0136002804d1aea35f46c18d7f2e6a0372026c3af004e001405780c7016e3804702804d1b261c5c29f810a818f00140978dca816f500c8b180b6809b38047038c3d2bc500460498045007600cc53080c709461154262813d01c20134b9b83af002204d46ba8d6f1b0a00041fb937b2d95044eaf88dac809b03840d086ef0a5611541ae804d1b02360c6b78a630b3e32dc20288231036211ca0881190bd5013600883a103ea013443140e18a56128c002811307ce1bac0fa84d7047e0e8421280e114c64faa070c00506e62cec40e8cb71ba25b2c70940c78126011401d8033075e059406381a92be235c2063c0d3018e35d46c08d831ade0fd404280e12b15031e01395f11b9e031c70741659b520014097c23f1ae2367cb12939c81a735f4af88e02813f0fdc04f4093808a1934049409f87e63652049c045007600cc0698093075e00140b24093a9f2027c049812f188e062a097c4b918c6062a04fc35d025e35bc6c18d81010a01e42cf84c9013d04be25c8dac81a700cc01d8045025e47ec1d780d302cb08fc09a40d3826e1bac8b48255075e043c6ce8165103a206c3fd837321465d546b780d31afd059665b840d1c161464709412f808a47ec0974135802235bcae88d80825f00ec0198daf1b3a08fc65b881d0ef635c4096d6d11b51017eaf8805e82270f9cad585ab080a068467281130cfe0f7a093c2bb1add04662b4865e81c312ec40e40dd9ade045464340c787ea4e7203acd891b2e01d46cc40b78d124e8cb5e840c813f35fc25c8e0880f300f403c40939afa12e47014079ae3e35e2022cda10077027c019802506da038402281cf007600cc04f80e1008a073c049802529c2073c1d8840f1036428c0f7854f1dc6405ca45939f00e63e3409e8b6a808b027c01980e10126128c063804507d2130405b4045812614ac019809f01c201147a680c701ba018c03c85251d8e5c2c72a40dd876239b47718fc307ee5cb42929498818f024c2518a610a5e03742049193018e0fa4c0184b30cc20d92063c09f006600941d880c7084a4fac1fb8eaa818f00cc070809f0162024c251852f01ba10248c996c302d601145308119018e11540d080632d4a2a640e28a8d01e644544f8923314b5046601e8ee3200e0fdc09340dd812614bc251809f008a00cc0708025076204b40bc93eb081e109440e98030ef605bc9f3811b09b6487485481a0808b027c01980e1004a0db409a8045039e00eea70803a816b187c00a4045812604d405a83e914c2128c2968045023210243fb826f0e020f4c8c980dd082e119c2d8952f0eb20a7418d91e6823300cc049809f01c204d405a80b794c204bc0bc4045812614b425180b507d2298426b86db008a10241e991930321011604984a3016a0fa429684d70db6027c01980e1026a29840bc8405008a464c22540b5813e00cc0708135016a1c5c049802507620db408c81cf002a02dc9f5840f03de58f4212881d0ef64f9c08d86e309b61d3439d87530076170c53b8abd16ba2ae201dcfc30076405a08cc093023209bc04f803301c2009422a8047808e072208cc135013e00cc0708025076204b40b78119084a536c83f87fd103e52640dd81711f8a5a247e14119812614b408c944c808b1014251845b29920114a5481650a0d0466019809f01c205bc0968118826b1c5c04f803301c2024c01283b114c214ec0c48135037a073c00a93eb081e07bc212881b0a9e4e449e6938f09b6428c36d81c323ee187c5d781c9807a538480341c3993234aca458cf2837b0fa42c041bba74e3b920bcc03d200e5a24804416f9cde5a2473640e182de0384002809f00660db47a6862300d905be019809f000a03840eb809303de153c1d8802527d6109436f961726d902de73580b71ca9) (q (ReplayFast.packedGroup 6 0xeec025807f25a207ec10c8ce7261e08ec8c2403b80960eec9314009aa861dec40e852108220f0c1e28008804316ec11380110066089c0108011021e16ec00383bb211a187c2a780150e2e05b429f8411103a457cb8c86b50101008600882270b760084019c0b302e50086008810f044e16ec00383bb296a109430f80150e2e05b429f80211e1641c47f68149061e2cca010c6bd2b96207498d883b09a1004699f80068013001c01695430246171a003c0090022001c6d14009800e00f46d29473008a001c004804d0042027a004c04507e6001c00480211b5500260228007013e01141fb8009000e530c6c98d8b0026048c02283c50786004401980090076080c1314045810e0ee48fe80071b52001c022804d03c2008601080110066002401d8203000e045ca61971f1892317c8bc8c51006a51a48529254809b1444010840707722f3c003805101a6013c38094c308aa54840b48013112215d41e7976c808b1044022838d00410116008803300760024101881d0ef600840038d9d24aa08e46c94021800e00841fa8044804300440198009007a00ec10180070042074c6c8867110a6083c2c98d008043004401980090076080c033804d00ba023c98e837b00422c7202ec3b9000e0044019803b00ba045a026c0670772013400491fd002200cc01d8203000e013c03a8d8b2b6a364a033c04d000e00440198227007616ec63280671ba2045c0414067809a0044019803b0012080c00395b50a36019c702408f802200cc01d804d000e089c2dd958d0e2e02d2041c0831c1501360088033001200ec1018007009a207440d877b2146023c0008daf216e361a043c00701dd020e28c80b480df208c40d884700dd002600380091ae101be85181cc80bf0b548ce405d80ea312201cc3f50b3e021cae781a7028648d2003c05f002200cc01d80070406008c8eb877d0ef61dd440e81e5076a1f1ca9c90c9235629ec02e82a5193e326c01c400780be001c00880331c3a0a24a0e405f802200cc01e803b00be01bc10191d70ef62074a9c90c914f6081c8d18efa80df017c01e80071c69017e00380110066089c01d85bb03ca0ed405883b9265e28a430f8063172e1f0403784310e2e60648b68a590ca62a0a003c00702a200240088eac80130e2c00886510065001e0048011007a3d3ca9d800900be0f9453d881f0eea206c40e803d2f5a3d7c0038f1e80bf014c004d53b002200cc04180090126017c7754093802200cc53d881d1036207c851877524ae001c8db8ebe810700ec2dd80110066089c30f803107ca0ee40c981e5076a2d6c593806f19ea5b3a004c0111eb1001e1fa803b0b3e0044019849f09b2002400391aa80bf065492b404d882253a4022c3f71b3100ee01d8dad165200446d1403b802200cc113803b0b4e00447ab803b0022017c019403b807638f401d8011006654e475b403b802200cc1138005007603340088e33002254e4019403b965200ec0088e32807700440028eef002200140118033044e00ec53d881d17ba53e43bd8623011a029c3e6403b9dd60794a7c816280230114008803b1b5d011602280f100990116022803b1b5901366c3803b804a00ec5a3804c80f30fa41ed404d808a00940a78011007600f4074804d1d5e0ec40128455269a15540f28035109d01360228eb6802300440268d8680eb218ca9080350ad242dc990827e802300441578078802301e41fa801100ea51f401094e080eb00448db83af012601d40428079009a0fd49d3881b2146020c6e58db9304e4dd2041c079274e20741fa84ba80eb01342f2804506ba362c03a8d9280f301140268dac809f08343448e00809b00ec022935703b10046027804d008a0374008404d802200f4027804d07ea0d74041802700f2167c15194cf18320e843c08779108e504c24b814507ea36446c585250a36366c6ca8169245e548203cc027008a0044027804d07ea373c6cb8233041e380c03c8dbd075e022eba6970c80f352840a0808a802300f402783f5008a00446f896cd1af1013e1fa804500764d5c027968b1c4d013e01283b100f101360228093009e013406380dd9b020abc6b740c7896e05ac1fa8027018e0374101859f299e306484e87810ef2211c851913315d24d0a063c04507ea5b346cb407985463ada027c0450126013402780c71b0235f46b7807900d635fa063c04f008a024c026803d07ea009c06380e501bb01146d640c79b225c7c6cb8d931b2a144c60c404f808a024c026803d07ea013c0d78ded1af209ec6da404f812601141fa804d009e083c042835d047e031c6c08d7d1ae60cd424f8c45074248ecb948d7e818f0fd41d78045054636b2027cd6f1b2e364c13d8d88809b0ec40129357274e20743bd8e15299e3ada022c045007a01346d24045808a00140268dae808b013c1fa804528fa008400981390dd60facaed8bdd21ce153cbef95e707420e6c1ce83d52ef50116027804500bf089c22f4045875e013c049804507ea01342dd805f018e103440e881b0f3a428c30e83f5009a361c89d9696818f011402685bb0a42187202fc04d1b3d013e0268005009e017c6c18dd1018e382c6cc982529f236fa063d30d009e0014026805f1b06374470294030ef62074a4a8d9880bf0044027804d00be35d406e8d7f0a3604046b7405f818e1bac1d7805e81bb) (ReplayFast.packedGroup 6 0x1e402583bd25de01fc07e80f5029a000c01c80070112089c00d80b30c3e07da01cc00307ee5b3401c80091e7d01ae977800703e200ac00490951872033c035406780123d6201cc00703e200ac01c8009212a30e41de84e70c8a16dc07a806680d719142db8067a7da030a029c12b243e439201cc00307ee5b3403c40118bd601f427b4003802200e40298067010201bc003801b075e564c40e953b007a0aec0038eaf212a001c02587fb28ba000c1d783f300d612ec8db81531d7101be008803900a60204033800700363aa41f980070036523c06082071e5a01bc0d5408180ce020475a83f72ba2523c000881b21464dd48db8f248103001c00d82a71f8101ae79a82bb1d65016e58d809480a700e400880531c76001c113801b00d5014e00380390022014c00d805b1cd5014e0298011007238ec035ce2f05763852029c05900a6001c6fe83a1007200440988e391c2a1264042811123f638fa02cc7af000d014e0088007005602b4913824480730044004800700a6089c00d805900f20ef401c80812a7601aca79881d0f3a020c7758009000e42548db80b9057d020ea79881b2146001c0a480a3040e012c01481fb236e0f5c04e406b800e012c1de807f0052089c00d805100123f2c764806b1fa20074164845904fa068a040c007044e006c0048eed1f9a54ec132407980120a6a02cc00700a600440048e77007a39c402583bd000e0024113801b1cae31cc0288e1d25de0adc07a80fd029a39e2029c0110012001c040808300a6006c7fe8fb9039e3fec76c94f3103a206c3ce807880a7001c0548b1b00a600f402c40838012001c1f4933d1e7d01660038009012a3b9c80e84ef00b102060048e3280f3428c89d80c4807300241f983f71dd900460038039002201e499f808103c60ebc003801b012a02ec01e9831236e3c7a040c157007a3bd415782df018101e6003803900360044004933f012a00f480e8e71007a002416840398072019e07f800680b30024584803d1f1d014e00380292bed00e601e8007267e38d2008c4a30022102403c8011000e00e499f803d01e2387a01cc007267e00b2008d53b0022001c99f800903ba00f47328e71055e387a008c011000e31fc0f1402d80120ac2010c01b1e7100260038021007a3abc003800900430eec033801b00960084028801f0166471c97780d524720af403f814c803f101c8c1857500960eec03f91c7005a007a004c009004200140c24009800e0084033801b00b20224059800900960eec8e3927d01aa48e415e807f00a20532004c00700ce006c02c80890166021c01e83f700a2008401680530072080c0048d4f077e0e3406d8a1102823e7201cc03d00ce0084002803920090166010800700b20eec02591c70102008402c800700960eec03f91c700ce006c041401f87ca4234a5a8565003e071c09f4059810e00f40038067003601440f18059096e0efc8db854b062501661f28087007a001c033801b00a2008402c84b32f5a54ec2a5809280b3021c01e8007005a51f402c966f2091024e1df8b30811f16d427f8f5e80b351f48db931b02360162043c00700ce006c04a804b077600848e3808701030f94bd68080810f001c033801b012a012c1dd807f0042471c041c05101664bbc91c80d5057a0532040d08d051a52d203ad33f1ef5019e8fd802080bb13cc40d4053a42e001a010c007242e0082027c3f50369002610180088073001c00d80952b6a0b741018f62804300840828b29004200e404a8007009b28b400d403b869e066201cc03b004200f401c90091df6415c1fb8b091f4246dcadb8e84807300f40108f6307ea00f401d8521004253a42cf881d1046206c3ce88472de601341f2804f26365eb408d80391d81013e29094e9103a457c1f2859f000e013c2a797630b8a5eb435f86bb0b3e1484a74881b033a0fd4bdf8823108e5bcc851803d09c233dc13f80d122664d0c2b5849b028e204c4479566809f4344155908c809b0fd401e803b0042013476d95b71c3d01360b5803b01660fd4010861f009a56d410182dc809b021429088b31906126c24e94e907ea5efc2cf8823108e5bcc40d90a3103a457c01e8e6518ea391c13f93430aa615ac0a3862d05aa1fa41638a68807700ec0108052807700ec98c80068077008401e8eaf07ea1484208881b214600f458481e30466000405082072cbe3c7a019d65f2a824812010c067009a004401d8033004241d48098feb20de3c24c1e861f2146005440d82468067019c0278089009a00ec0088032809f001c02e804f02b6013401d80b3005a60dc02e804f000e0134c148011084a5f2479b405d80ba019e951800680bb0134010805d1d423c4c58491b71f6d0176008804d0042037c290803b0822207441d8173000e0eec02e80b3040e52d430f8425002a599c11791b71f650176008804d0042148401d861f002a1c5c29f8bbb1d6e083c7a4404f809a008479c403b80760136003804b0b9e006a010c011021e00842dd803b0fde104440e883b22be05cc059861f002a013438b901520223b7c7df853f0de20524599947f185101362dd861f002a001c1dd94b5084a01345ce9018809b16ec00383bb211a187c2a79763002900ee003804d00a20eec02592ef007601161dd804b00fe00b459e8045033e490a026c3bb01524234c0b94b4808b)))) (q (q (ReplayFast.packedGroup 6 0x31ea063c0011d1d03160008e8c8187000466840c18002343a05dc0011a2502e60008e48816f00046fd40b58002410a057c00120d502a60008fe4814f00047b640a58002403a051c00120150286000905e813f0004831409d80023f8a04ac0011bf1024e0009028811700047a84087800234da041c0011ed502060008f6e80ff00047b4407d8002369a03cc0011c6d01d60008f7080e7000466a406f80023cca035c0011e85019e0008fbc80c300047f0405d80023e4202dc0011e4101660008fa880ab00047d2405180023eaa024c0011b6d011e0008f9a807f00047c4403d80023d7201cc0011bd500b60008e7c805300048014021800237da008c0011b9100260008dd8800f000463e40039d6200060008007016e000a003c011000600140038021044e002401394a30a9e00ac1164021800200247558011004e57b4024401180220084113800325aa001c01480788043001c0018011262e0004755401180023852004c0091d5a000601080890002001c01580030b76461c0028011044e006c059802d007a439c03f803f030e0e1c2a78225021a0a4c2939144805b001c00882270036008400083f70006001400489f504f23f42008c021011200040018005000e00b40b5801100964cfc1de92ef01c600f401c805d021a4f9c3bf87b325e23df201cc02d002200f4003933f004200040018005007240641d7818e8073000c1f3802d002200f4003933f000216ec8c3800500c215041d78039141100f60008003000a019a016c00100060014003803d00960ef4016969f1e7500b60018005005a001a01ec021007a0004003802b07ee000c0028009204640241d78095004e07c4056805900ea4a3c826905b2a1e147cbba403980424e64001402d80363f12010c047004200e4003805100224cfc1de802d00020044001822707ee00141d7948f10363df4035858b0ada13ca008c0010021014602380210002001cc4a805a808f000c0038039044e006c000821c807300040038003000a008498b8f4a804300040578002802301cc00140018022000401c8027008d000603e8081007232dc40d83af002200841608001008f528c2a7803f800e00ac0018005045900860088021007a001c0848050807300841fb803f008e0204037805500710206008807f80060f9c003802b0b76461c00293fb21ce06940c38387038203ec1128bdd05d20a4c0758062808f0044010804700fb000c96a8011000e00ac03cc005006b4fec87382e9030e0702016d895000d004601a802d004200440378039005a0fdc03c8002807300f4004800718e253cc80e933f20610046010803d000616ec8c383e700c200e41fb84111046206c4238815004200f401c83f70012001c7a78f5b00964cfc1de80111ea901e693f805480df05ac0048a1680ab207440d877b214645440464049a41e001a016c02d006b32dc40d90a307ee000c00390e7241e081c2a780a10002528a016c00700064c5c010802d00960024639927f02d616ec8c3933f077a39dc977851b0292038ca20878d0f16211c3d98845030203b43f58b8b1cf50086003802b000600140248089006a025402583bd009e001c0248021004e580ca514021806a0082027c0b3032e01ea01fd27f000500d6024804f00060024003803f015a07c401e802b0b76461c6fe922707424a3c69a9437006a0d5440d81e70499013e0138009000e00fc05681f100560fdc6fe83a1251e5cbcaf3404980de0ebc001804f000e006c02a80b325aa025499f802b000a4e9c40d90a31e5a3cdc9a1804904b101be0378003009e001c00d805501664b5404a933f005600140048fb91f9a083c622807880df013c003801b1e6a001c027801b00aa62540594055800e013c00d8095077a012c0158003000a002486a807b1cae49fc0c383af14a5013e0038003262e013c0568e2e809f001c58d8095000643540038b1b03e201d4004802b251e013c25b80f90b76461c03e851102aa01541aa954100de496203ec3f7036a38d2027c00321aa001c0f8802b16364a3c6fe83a1006a0fdc2dd918700b2320493f8e7f06aa013ca8c851123be203409e80a480f3012478c40758c324df2035c0070052000c002907122e6046c433857f1f5d017600180050a42146c838405b800600140048007206a39e458480290afe3e5a028ce69022a39aa023c007005a4cfc0048e63056e39da008c1490de2004201cc009000e146c2929025267e40f2008d73f002100860048f2e8007000c75b83f7004200e40288027000608cc03c805b008e41bc1d781492a665c3202dc06b0042000c003805b0a3601d202dc3f7007201440139613004200e4028800329ae597c1d782070115014600180511d6d011e023800320de0adc83a405180420144a9d806b07ee000c0038039077a01d47ba805b291e101c02e4079800e4cfc035c003030900860238003000e089c010405b808e000c0038075056e3e02023c0031e9200e464e80070006011c0548b1b0309011e023800702d6000c0bf804b077a01aa023c039008e3274023800700a202a4a7f805a80df14cc9fb4051800638f2023c003000e006c7e1403980123d5c001c03900062c7c02840398006014401380070072011c99f814e808f000c02880272562011a028c03900123ab201cc00307ee5b340038003011200e4113801b00a2) (q (ReplayFast.packedGroup 6 0x1fa018c083005201f401b8021010a00c459491fd07420ee402d80a7079200f2018c083005201f40108403010a016c03980c30116522c0a584a106ba60943c7806924ea206403780a70236167429c92a92e8500a60418029006201f4011802129f2035c06a4031895201f40118021080656540958539011600c409283e700ea137403685cd0ba201c41d9804310ba037a018c0a709720352014c07f0052008403e802329f20352014c07d01ce00a403794f9037d00a61138a6100de01cc01d82d50dba036c8e981fe804300140404019877a012c01581f1241e550497781c12b8203d4987826b01a6085c88c8076802b1fecb0184fc802710d421f4011844e298402940098242016a002c005014e00740048039007e14cc00980110042008c01885010406045c00c849f2da21de48fd8029075a16d400a4019803201fa018c021003a002401c803f002600c43bc90a3008e045c166821a808f468c10390a70079010603e803f803628640f640118022016a01cc01900260044004801d009a016c041807d01d601fa018d19900f9006600e8073018610e41f08009186204dc36b9225094a51e200ac40901de05f438080628027004c03c801d0012006c2d34013803a002492d807880230024b808005014e004c044800923f6006c058801d2b2a0014010801100621c5c00a89fb003201941dc8038803316d400c8779214653948e04039880e2f3c218853d02520d4c15640318112006c0588063002a1af406e8ab4804300248fd801f803601f200cd1d700d5004e00e80090cc601e2008c01d0012565403f400981f647ec00f801d000a014400c8009015202ec06080671e3200444fa80370046475c3c087790efa1dfc42c90a3213e1dd485f802102ee0ee4a6197b7002601840f2812121921f1c05f80570412082c15286bd01922d4a010c0fb000a002405491fb00ce014404d4009800a029c004801900a203ec00f801d012e080c01095430ef2428c84f80a30062530c22a801301a100c601c8047028242cca2882c52f25008607d809700120064028801f003a02f404380e902825014011807b0ef20f0c851909f01e25142004c01900a203ec002801f081200741fe800900b2050408e81030ae200c2004c01900a247ec07d80090406032c8f88048801300fc0728008803303ec04491fb0166007c010801900ce05dc4fa84550bd2027a00cc02100a203ec04491fb0166001400f801d00aa029405a80b70082530c22a8023014200642f49383024602bc031877f0a460cc43d98a73030604f419940558042007c257805123f603ec00e8055011e080caa187792146028c2f491a708aa04f401c805f28a1028e07d8203011247ec059809f80c6291a047c123001200a49c283b9298611543c0877f002617a442c90bf1e9a4ce4bbe80d880ab008402880fb003e0074074805523ae080c3c087c9011e1154bdb85e903ca08dc04f402180a203ec8fd8005004202a4033809ba3e20042010c05101f647ec0028021013602948f780b6813703ec01080a30406026caa140a381f6008402891fb00124e1404dc7792146017c8534021800a008402080a0804301541fe801f00a203ec00e82030b6a13fc0108a0100bf081c02f40418082007a02ad1fb003e01040514051803e4cfc01e806f071a007490b91fb01f6001400f80550206016401f96f504060144aa185310e0203b202ac0a1014601540438203013503ee07d8079003a47ec65740fb803a0efc03c80730186007400f83e509662cc2078c207233e041a074c0212f6e00e205ec0552f6e011a043c11b023a01541f0930680f749d4972815d007101060e8801c806349d4010401f80de007c018804100f6020c200805b00fa047493a40418106007c018804101ce01f2020c0bd00fd00c600e9217003e0e3404481610276033c03d89f323f602ca00fc031003e01e403780050bca029c041808700fd007e020807d003a007c03c404180fa00c400e807924d210948db806f00fe020c0209327023e016a020c00b008220e40234031803a0f8490b8079006247ec27d40d181a24dba06cd1e3078e03a2032c3fd00c90346a22844902bd02761ae924a803b001404580a7003a60cc04bd1fb00d5021e24c84010a2e568c0a487870f1620ec3ce884509ea46dc02d97650c1e42ca00ec07d0116021c00e803d014e025cb72806a812f2c3c0534087a3f6021c00d801d007a01fc03785b503fe0b1404b838d00b5021ea9d807880f7166c04e401d81a247ec03e8089080e006c025873700f6021c1de801d08620364977407b80f6006c0258089077a4bbc218801d080e1cdc67180d880f700ac044801b0166012c1de807b03be00749778431080e1cdc0788c4304061e043e4823122f20362078c01d0036012c04483bd25de10c420387371986036606c930e81a301f4203804b0e6e0e14068802b003a11640d180d98b6a088c06c820081df0ff41af80850fb2167496140ed8b6a05f43bc40eb806e0c52074c6bd0b89039601192e681c700f4973805a81af035cb2f4045a41e089c51b804481c313643c393748087089c53090e702ce090c02140df8046484a06ecb2902f5034ebca80d2803f4ffc00f40db8962066a06ac0a701ca01aa069c5af21ce4b44928409d84b20272000c0012c5503460008a3e819f0004b6240cd8002) (ReplayFast.packedGroup 4 0x26008801500fe00249868028802b005402d94f90011005e008807d001233740104015802201f401180090042100cb688779214649fc8e04009802a0024008806b00fa005cc03808a802f004403e8023005214ac25180212f6e46bc01e811b2ee5005601084030022083c00a8203140201f200ac011016e008c1138016801300540118009002f03540104015802201f2004c07f002201f40538015004600440148017011a5c040044017802200a400a822714c212e40458117007a5da401040158042167c201806f270a5ff43bc805b21462be2008c00501020074008807300b6546c0158017044e28dc0194011803a07c4015801100fe006402680f700290066039801d044e28dc044806f020600f402280188023009c99f8083242e022c00e801100b660943d7806e8023009c1de8073003a00c405680f92a3a49bc0084031804e4cfc06b801c804f485c00ac08b007a00741d28a05002a201a00ec027077a012c00d802b006e00c41b6801d0112013a013c01b006e00c4013806f29f2038a01bc03106da007401380d5010100c604580310106485c00d8021267e01ac067803d228e1e1c3bd809104065fe40534031803601bc03580050102022cc1e92170f0e01fc3bd883f2a861094101929b014d00a6041802900fa00c4011805b295a))) (q (ReplayFast.packedGroup 3 0x44006800f801e4bda002c0a70012001486a92d5005e16bc0fd93fb006a0ba411d91b08023050426c821e8013002403c4007802201ac0558007002223742998133069e02640d981b700e60f440ac92d101e500460098007000a0ecc0084013844e007a008c0250f0a0202003c08b0022005c00480cd022e00b400a8005018e021400380b9093e565a003c009019a045c0168007000a031c00983ad0362202a00bd25b007e169a00ac0050102002400a80c5019a045c01694b9101a1e3c66e4015802a496c0354015a4ae1e2440494b91652338c08b80b48023010404540098042004403e80170f12202400494b90079) (q (ReplayFast.packedGroup 2 0x24000864d236e0084037805b000a001c0068403001e001e24f859f08060384034800b0f425d1a000c00500d6004400d91b70042004c0248007071600040dc805c802700842cf820f0806021424f838b000e004c967878f013a022a009c0950372024a008c011236e016a008c0210b3e01ac107840300de) (ReplayFast.packedGroup 0 0xc004953b00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37419 : (runProg 6 (evenMask 217) (s37419,get4 s37419 0) p37419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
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
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h52 h56 h71 h74 h82 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7650,(R u1 Z3 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4759 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 Z1973 37),Z5776,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2847,Z6869,Z2847,Z2847⟩⟩,⟨⟨Z193,Z3874,Z193,Z193⟩,⟨(R u91 Z1381 91),(R (R Z4864 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2265 108),Z6080,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7004,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨Z1553,Z5154,Z1553,Z1553⟩,⟨Z2418,Z6270,Z2418,Z2418⟩,⟨Z3245,(R (R Z7147 u71 71) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R Z799 u8 8),Z4548,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1762,(R Z5451 u86 86),Z1762,Z1762⟩,⟨Z2646,Z6728,Z2646,Z2646⟩,⟨Z3378,(R (R Z7290 u10 10) u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3692,Z7738,Z35⟩,⟨(R u85 Z1187 85),(R Z4783 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2109 121),(R Z5819 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2909 u104 104),(R (R Z6893 u71 71) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4004 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1398 27),(R Z4883 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),(R Z6134 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3123 57),Z7034,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z680,Z4304,Z680,Z680⟩,⟨(R u91 Z1591 91),(R Z5204 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2450,Z6348,Z2450,Z2450⟩,⟨Z3271,(R (R (R Z7180 u10 10) u74 74) u104 104),Z3271,Z3271⟩⟩,⟨⟨Z818,Z4587,Z818,Z818⟩,⟨Z1818,(R (R Z5495 u56 56) u86 86),Z1818,Z1818⟩,⟨(R u37 Z2706 37),(R (R Z6752 u10 10) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3449,Z7368,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3750,(R Z7771 u104 104),(R u1 Z101 1)⟩,⟨Z1236,(R (R Z4805 u8 8) u86 86),Z1236,Z1236⟩,⟨(R Z2168 u74 74),(R Z5870 u56 56),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2939 121),(R (R Z6916 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1430 91),(R (R Z4962 u56 56) u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,(R (R Z6185 u10 10) u74 74),Z2341,Z2341⟩,⟨Z3179,(R Z7059 u71 71),Z3179,Z3179⟩⟩,⟨⟨Z726,Z4420,Z726,Z726⟩,⟨(R u94 Z1635 94),(R Z5318 u86 86),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2488,Z6550,Z2488,Z2488⟩,⟨Z3301,(R (R Z7229 u10 10) u74 74),Z3301,Z3301⟩⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u86 86),Z4648,(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R u82 (R Z930 u81 81) 82) u86 86)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5613 u56 56),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2762,Z6778,Z2762,Z2762⟩,⟨Z3540,Z7429,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z172,Z3830,(R Z7806 u104 104),Z172⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4841 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z6945,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z560,Z4144,Z560,Z560⟩,⟨(R u85 Z1493 85),Z5087,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2381,(R (R Z6221 u10 10) u74 74),Z2381,Z2381⟩,⟨(R u94 Z3199 94),(R Z7113 u71 71),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R Z772 u71 71),Z4488,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5386 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u82 Z2585 82),(R Z6628 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3317,(R (R Z7260 u10 10) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u52 Z999 52),Z4704,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1936 101),(R Z5748 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2804 u86 86),Z6839,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3591,(R Z7462 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7658,(R u1 Z8 1)⟩,⟨Z1154,(R Z4765 u8 8),Z1154,Z1154⟩,⟨(R u101 Z1998 101),Z5782,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2854,Z6875,Z2854,Z2854⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u91 Z1385 91),(R Z4869 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2269 108),Z6094,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u52 Z3070 52),(R Z7010 u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z643,Z4244,Z643,Z643⟩,⟨(R u27 Z1560 27),Z5172,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2431,Z6301,Z2431,Z2431⟩,⟨Z3252,(R Z7160 u71 71),Z3252,Z3252⟩⟩,⟨⟨Z805,Z4561,Z805,Z805⟩,⟨Z1786,(R Z5462 u86 86),Z1786,Z1786⟩,⟨(R u52 Z2655 52),(R Z6732 u71 71),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3385,(R Z7335 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R Z7743 u104 104),(R u65 Z62 65)⟩,⟨Z1202,(R Z4789 u8 8),Z1202,Z1202⟩,⟨Z2134,(R Z5849 u56 56),Z2134,Z2134⟩,⟨(R u57 Z2917 57),(R Z6899 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z391,(R Z4020 u8 8),Z391,Z391⟩,⟨(R u27 Z1402 27),(R Z4888 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2311 101),(R Z6150 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),(R (R (R Z7038 u10 10) u71 71) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u94 Z700 94),(R Z4352 u86 86),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1598 91),(R Z5221 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2460 u44 44),Z6473,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3280,(R (R Z7186 u10 10) u74 74),Z3280,Z3280⟩⟩,⟨⟨Z822,Z4600,Z822,Z822⟩,⟨(R u52 Z1824 52),(R (R Z5505 u56 56) u86 86),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2729 101),(R (R Z6758 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3463,(R Z7374 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,Z7782,(R u65 Z117 65)⟩,⟨Z1246,(R (R Z4810 u8 8) u86 86),Z1246,Z1246⟩,⟨(R Z2193 u44 44),(R Z5958 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2945 121),(R Z6924 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z520 27),Z4088,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5020,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2350 u38 38),(R (R Z6197 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3183 u30 30),(R Z7072 u71 71),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z733,Z4440,Z733,Z733⟩,⟨(R u94 Z1643 94),(R Z5336 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2519 121),Z6568,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3305,(R (R Z7235 u10 10) u74 74),Z3305,Z3305⟩⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u86 86),(R Z4659 u56 56),(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R u82 (R Z934 u81 81) 82) u86 86)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5689 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6785 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3550,(R Z7445 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z176,Z3841,(R Z7815 u104 104),Z176⟩,⟨(R u94 (R u82 Z1344 82) 94),(R (R Z4845 u8 8) u56 56),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨(R u108 Z2253 108),(R Z6032 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),Z6976,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4160,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u94 Z1532 94),(R Z5100 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2392,(R (R Z6225 u10 10) u74 74),Z2392,Z2392⟩,⟨(R u94 Z3203 94),(R (R Z7129 u71 71) u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R Z776 u71 71),Z4508,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5404 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2594,Z6680,Z2594,Z2594⟩,⟨Z3331,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u82 Z1016 82),(R Z4720 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1940 101),Z5752,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,Z6847,Z2824,Z2824⟩,⟨Z3596,Z7474,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z7673,(R u1 Z18 1)⟩,⟨(R Z1169 u21 21),(R (R Z4769 u8 8) u86 86),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5787,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2858,Z6882,Z2858,Z2858⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3885,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1390 91),(R Z4874 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2273 108),(R (R (R Z6101 u10 10) u71 71) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3097 108),(R Z7015 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z665 u69 69),Z4272,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1570 27),(R Z5183 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2435,(R Z6318 u104 104),Z2435,Z2435⟩,⟨Z3260,(R Z7166 u71 71),Z3260,Z3260⟩⟩,⟨⟨Z809,Z4572,Z809,Z809⟩,⟨Z1797,(R Z5471 u86 86),Z1797,Z1797⟩,⟨(R u52 Z2662 52),(R Z6739 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3432,(R Z7354 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7754,(R u65 Z68 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4795 u8 8) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5853 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2931 121),(R (R Z6905 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R (R Z4033 u8 8) u56 56),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1422 91),(R Z4896 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R Z6164 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3150 121),(R (R (R (R Z7045 u10 10) u71 71) u74 74) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4380,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1626,(R Z5281 u56 56),Z1626,Z1626⟩,⟨(R u108 Z2467 108),Z6533,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3293,(R (R Z7193 u10 10) u74 74),Z3293,Z3293⟩⟩,⟨⟨Z826,Z4616,Z826,Z826⟩,⟨Z1831,(R Z5528 u56 56),Z1831,Z1831⟩,⟨(R u101 Z2738 101),(R (R Z6763 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3470,Z7387,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3809,Z7788,(R Z139 u71 71)⟩,⟨(R Z1250 u86 86),(R Z4815 u8 8),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u108 Z2198 108),Z5966,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2949 57),Z6930,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4104,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1476 94),Z5076,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2355 u38 38),(R (R (R Z6202 u10 10) u74 74) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u94 Z3188 94),(R Z7077 u71 71),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z751,(R Z4456 u56 56),Z751,Z751⟩,⟨(R u94 Z1647 94),(R Z5369 u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u52 Z2544 52),Z6582,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3309,(R (R (R Z7249 u10 10) u74 74) u104 104),Z3309,Z3309⟩⟩,⟨⟨(R u27 Z954 27),Z4672,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1892 101),(R Z5713 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,Z6791,Z2790,Z2790⟩,⟨Z3570,Z7451,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z185,Z3860,Z7835,Z185⟩,⟨(R u27 Z1372 27),(R Z4852 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2257 108),Z6062,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),Z6992,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z596,(R Z4176 u56 56),Z596,Z596⟩,⟨(R u94 Z1539 94),(R Z5111 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2403,Z6245,Z2403,Z2403⟩,⟨Z3219,(R Z7136 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z781,Z4520,Z781,Z781⟩,⟨(R Z1733 u38 38),(R Z5412 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2601 52),(R (R Z6714 u10 10) u74 74),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3351,(R (R (R Z7271 u10 10) u74 74) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u82 Z1027 82),(R (R Z4747 u8 8) u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 Z1959 37),(R Z5764 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2831 u56 56),Z6853,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3616,Z7481,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,Z7680,(R u65 Z25 65)⟩,⟨(R u85 Z1176 85),(R Z4777 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2096 121),(R Z5807 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2900,(R Z6886 u71 71),Z2900,Z2900⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z3984 u8 8),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1394,(R (R Z4879 u8 8) u56 56),Z1394,Z1394⟩,⟨(R u37 Z2278 37),(R Z6124 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3110 57),Z7026,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4288,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1584 91),(R Z5189 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,Z6332,Z2443,Z2443⟩,⟨Z3265,(R (R Z7173 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨Z814,Z4580,Z814,Z814⟩,⟨Z1813,(R Z5478 u86 86),Z1813,Z1813⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6746 u71 71),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3439,Z7361,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,Z7760,(R u1 Z90 1)⟩,⟨Z1232,(R (R Z4801 u8 8) u86 86),Z1232,Z1232⟩,⟨(R u108 Z2154 108),(R Z5863 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2935 121),(R (R Z6911 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z406,(R Z4044 u8 8),Z406,Z406⟩,⟨(R u91 Z1426 91),(R Z4901 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2332,(R (R Z6170 u10 10) u74 74),Z2332,Z2332⟩,⟨Z3161,(R (R (R Z7051 u10 10) u71 71) u74 74),Z3161,Z3161⟩⟩,⟨⟨(R u94 Z717 94),Z4400,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1630 u30 30),Z5297,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u108 Z2474 108),(R Z6540 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3297,(R (R Z7199 u10 10) u74 74),Z3297,Z3297⟩⟩,⟨⟨(R u82 Z923 82),Z4632,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u108 Z1846 108),(R Z5555 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6773,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3527,Z7424,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3816,Z7795,(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4828 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2205 108),Z5994,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2953 57),Z6940,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4120,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1483 94),Z5083,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2377,(R (R Z6210 u10 10) u74 74),Z2377,Z2377⟩,⟨Z3195,(R Z7108 u71 71),Z3195,Z3195⟩⟩,⟨⟨Z760,Z4472,Z760,Z760⟩,⟨Z1652,Z5377,Z1652,Z1652⟩,⟨Z2573,Z6600,Z2573,Z2573⟩,⟨Z3313,(R (R Z7255 u10 10) u74 74),Z3313,Z3313⟩⟩,⟨⟨(R u91 Z980 91),Z4688,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1898 101),Z5735,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2800,(R Z6821 u104 104),Z2800,Z2800⟩,⟨Z3577,Z7456,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z189,Z3864,Z7847,Z189⟩,⟨(R u27 Z1377 27),(R Z4858 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2261 108),Z6068,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6999,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4212,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5135,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2409,Z6258,Z2409,Z2409⟩,⟨Z3234,(R Z7142 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z789,Z4536,Z789,Z789⟩,⟨Z1755,Z5417,Z1755,Z1755⟩,⟨(R Z2641 u116 116),Z6722,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3372,(R (R Z7282 u10 10) u74 74),Z3372,Z3372⟩⟩,⟨⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R Z4754 u8 8),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R u37 Z1969 37),Z5772,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2840,(R Z6858 u104 104),Z2840,Z2840⟩,⟨Z3632,(R Z7644 u104 104),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7652 u104 104),(R u1 Z4 1)⟩,⟨Z1111,(R Z4761 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1974 37),Z5778,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,Z6871,Z2850,Z2850⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3875,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1382 91),(R Z4865 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2266 108),Z6082,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7006,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z621,Z4232,Z621,Z621⟩,⟨(R u27 Z1554 27),Z5155,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,Z6272,Z2427,Z2427⟩,⟨Z3246,(R (R Z7149 u71 71) u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z801 u8 8),Z4552,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1763,(R Z5453 u86 86),Z1763,Z1763⟩,⟨(R u52 Z2649 52),Z6729,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3380,(R (R Z7291 u10 10) u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,Z7739,(R u1 Z36 1)⟩,⟨(R u85 Z1189 85),(R (R Z4784 u8 8) u86 86),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2112,Z5829,Z2112,Z2112⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6895 u71 71),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4008 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1399 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2304 101),(R Z6136 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),Z7035,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z686,Z4308,Z686,Z686⟩,⟨(R u91 Z1592 91),(R Z5213 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,Z6469,Z2451,Z2451⟩,⟨Z3274,(R (R Z7182 u10 10) u74 74),Z3274,Z3274⟩⟩,⟨⟨Z819,Z4588,Z819,Z819⟩,⟨Z1819,(R (R Z5499 u56 56) u86 86),Z1819,Z1819⟩,⟨(R u37 Z2708 37),(R (R Z6754 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3456,Z7369,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3752,(R Z7773 u104 104),(R u1 Z103 1)⟩,⟨Z1237,(R (R Z4806 u8 8) u86 86),Z1237,Z1237⟩,⟨Z2170,(R Z5871 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z6920,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4076,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1446,(R Z4975 u56 56),Z1446,Z1446⟩,⟨Z2342,(R (R Z6186 u10 10) u74 74),Z2342,Z2342⟩,⟨(R Z3180 u30 30),(R (R Z7060 u71 71) u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z727,Z4428,Z727,Z727⟩,⟨(R u94 Z1636 94),(R (R Z5323 u56 56) u86 86),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u57 Z2490 57),Z6552,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3302,(R (R (R Z7230 u10 10) u74 74) u104 104),Z3302,Z3302⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u86 86),Z4652,(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R u37 Z1879 37),Z5616,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2771,Z6781,Z2771,Z2771⟩,⟨Z3542,Z7431,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z173,Z3833,(R Z7807 u104 104),Z173⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4842 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),Z6020,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),Z6972,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,⟨(R u94 Z1527 94),(R Z5090 u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2382,(R (R Z6222 u10 10) u74 74),Z2382,Z2382⟩,⟨(R u94 Z3200 94),(R Z7115 u71 71),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z773,Z4492,Z773,Z773⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5399 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u82 Z2586 82),Z6656,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3321,(R (R Z7262 u10 10) u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u52 Z1007 52),Z4708,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1937 101),(R Z5749 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2805 u86 86),(R Z6840 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3593,(R Z7463 u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R Z7661 u104 104),(R u1 Z9 1)⟩,⟨Z1156,(R Z4766 u8 8),Z1156,Z1156⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5783 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2855,Z6876,Z2855,Z2855⟩⟩,⟨⟨Z264,Z3881,Z264,Z264⟩,⟨(R u91 Z1387 91),(R Z4870 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2270 108),Z6096,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3075 u44 44),(R Z7011 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z647,Z4248,Z647,Z647⟩,⟨(R u27 Z1564 27),(R Z5174 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2432,Z6303,Z2432,Z2432⟩,⟨Z3257,(R Z7161 u71 71),Z3257,Z3257⟩⟩,⟨⟨Z806,Z4563,Z806,Z806⟩,⟨Z1787,(R Z5463 u86 86),Z1787,Z1787⟩,⟨(R u52 Z2656 52),(R Z6733 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3710,(R Z7745 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1203,(R Z4790 u8 8),Z1203,Z1203⟩,⟨(R Z2138 u44 44),Z5850,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2924 57),(R Z6900 u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z393,(R Z4024 u8 8),Z393,Z393⟩,⟨(R u27 Z1403 27),(R Z4891 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),(R Z6152 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3142 121),(R (R (R Z7041 u10 10) u71 71) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z701,(R (R Z4355 u56 56) u86 86),Z701,Z701⟩,⟨Z1603,Z5251,Z1603,Z1603⟩,⟨(R u108 Z2462 108),Z6476,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3283,(R (R Z7187 u10 10) u74 74),Z3283,Z3283⟩⟩,⟨⟨Z823,Z4604,Z823,Z823⟩,⟨Z1825,(R Z5506 u86 86),Z1825,Z1825⟩,⟨(R u101 Z2732 101),(R (R Z6759 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3465,(R Z7376 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7784,(R u65 Z118 65)⟩,⟨Z1247,(R (R Z4811 u8 8) u86 86),Z1247,Z1247⟩,⟨(R Z2194 u44 44),(R (R Z5961 u10 10) u74 74),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2946,Z6926,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z522 27),Z4092,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1470 u30 30),(R Z5038 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2351 u38 38),(R (R Z6198 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3184 u30 30),(R Z7073 u71 71),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z739,Z4444,Z739,Z739⟩,⟨(R u94 Z1644 94),(R Z5348 u56 56),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2525 121),(R Z6570 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3306,(R (R Z7236 u10 10) u74 74),Z3306,Z3306⟩⟩,⟨⟨Z936,(R Z4660 u56 56),Z936,Z936⟩,⟨(R u101 Z1889 101),(R Z5698 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6787,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3563,Z7447,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z178,Z3854,(R Z7816 u104 104),Z178⟩,⟨(R u94 (R u82 Z1351 82) 94),(R Z4846 u8 8),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨(R u108 Z2254 108),(R (R Z6034 u10 10) u74 74),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z6977,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4164,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u94 Z1533 94),(R Z5101 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2394,(R (R Z6228 u10 10) u74 74),Z2394,Z2394⟩,⟨(R u94 Z3204 94),(R Z7131 u71 71),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z777,Z4512,Z777,Z777⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5405,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2595 52),Z6688,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3337,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u82 Z1018 82),Z4724,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1941 101),(R Z5757 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2827 u56 56),(R Z6848 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3613,Z7476,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,Z7675,(R u65 Z19 65)⟩,⟨(R Z1170 u21 21),(R Z4772 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5788,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2887,Z6883,Z2887,Z2887⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3886,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u91 Z1391 91),(R Z4875 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2274 108),(R (R (R Z6103 u10 10) u71 71) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3100 u116 116),Z7022,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z666 u69 69),Z4276,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1571 27),Z5184,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2437,(R Z6319 u104 104),Z2437,Z2437⟩,⟨Z3262,(R Z7170 u71 71),Z3262,Z3262⟩⟩,⟨⟨Z811,(R Z4573 u56 56),Z811,Z811⟩,⟨Z1799,(R Z5472 u86 86),Z1799,Z1799⟩,⟨(R u52 Z2663 52),(R Z6742 u71 71),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3433,Z7356,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3719,Z7756,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4796 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2144 108),Z5854,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2932 121),(R (R Z6907 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R (R Z4035 u8 8) u56 56),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1423 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R Z6166 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3155,(R (R (R Z7047 u10 10) u71 71) u74 74),Z3155,Z3155⟩⟩,⟨⟨(R u94 Z711 94),Z4384,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1627 u30 30),(R Z5294 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u108 Z2468 108),Z6534,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3294,(R (R (R Z7194 u10 10) u74 74) u104 104),Z3294,Z3294⟩⟩,⟨⟨Z827,Z4620,Z827,Z827⟩,⟨(R u52 Z1834 52),(R Z5538 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 Z2740 101),Z6764,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3472,Z7389,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z7789,Z141⟩,⟨(R Z1251 u86 86),(R Z4816 u8 8),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u108 Z2200 108),Z5972,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2950 57),Z6931,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4108 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1477 94),Z5077,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2374,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2374,Z2374⟩,⟨Z3192,(R Z7079 u71 71),Z3192,Z3192⟩⟩,⟨⟨Z753,Z4460,Z753,Z753⟩,⟨(R u94 Z1648 94),Z5370,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u52 Z2552 52),Z6584,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3310,(R (R Z7251 u10 10) u74 74),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z967 91),Z4676,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),Z5714,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2791,Z6792,Z2791,Z2791⟩,⟨Z3572,Z7452,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z186,Z3861,Z7836,Z186⟩,⟨(R u27 Z1373 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u108 Z2258 108),Z6064,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),(R Z6993 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4180,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u94 Z1542 94),Z5112,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2404,Z6248,Z2404,Z2404⟩,⟨Z3231,(R (R Z7137 u71 71) u104 104),Z3231,Z3231⟩⟩,⟨⟨Z783,Z4524,Z783,Z783⟩,⟨(R Z1734 u38 38),(R Z5413 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2604 52),Z6715,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3352,(R (R Z7278 u10 10) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4751 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1960 37),Z5767,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2834,Z6854,Z2834,Z2834⟩,⟨Z3618,Z7482,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R Z7733 u104 104),(R u65 Z27 65)⟩,⟨(R u85 Z1178 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2100 121),(R Z5811 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6889 u71 71),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z3988 u8 8),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u27 Z1395 27),(R Z4880 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2281 37),(R Z6129 u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),Z7028,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,Z4292,Z671,Z671⟩,⟨(R u91 Z1585 91),Z5190,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2444,Z6337,Z2444,Z2444⟩,⟨Z3267,(R (R Z7176 u10 10) u74 74),Z3267,Z3267⟩⟩,⟨⟨Z815,Z4583,Z815,Z815⟩,⟨Z1814,(R Z5480 u86 86),Z1814,Z1814⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6747 u71 71),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3441,(R Z7362 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3743,Z7761,(R u1 Z91 1)⟩,⟨Z1233,(R (R Z4802 u8 8) u86 86),Z1233,Z1233⟩,⟨(R u108 Z2155 108),(R Z5864 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2936 121),(R (R Z6912 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4048 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1427 91),(R Z4902 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2335,(R (R Z6172 u10 10) u74 74),Z2335,Z2335⟩,⟨Z3166,(R (R (R Z7052 u10 10) u71 71) u74 74),Z3166,Z3166⟩⟩,⟨⟨(R Z719 u74 74),(R Z4408 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1631,(R Z5307 u56 56),Z1631,Z1631⟩,⟨Z2477,Z6545,Z2477,Z2477⟩,⟨Z3298,(R (R Z7200 u10 10) u74 74),Z3298,Z3298⟩⟩,⟨⟨(R u82 Z924 82),(R Z4636 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1848,(R Z5568 u56 56),Z1848,Z1848⟩,⟨Z2753,Z6774,Z2753,Z2753⟩,⟨Z3530,Z7425,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3817,Z7796,(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4834 u8 8) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,(R Z5998 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z6941,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4124,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1487 85),(R Z5084 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2378,(R (R Z6212 u10 10) u74 74),Z2378,Z2378⟩,⟨Z3196,(R Z7109 u71 71),Z3196,Z3196⟩⟩,⟨⟨Z763,Z4476,Z763,Z763⟩,⟨Z1657,(R Z5378 u56 56),Z1657,Z1657⟩,⟨(R u82 Z2574 82),(R Z6606 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3314,(R (R Z7256 u10 10) u74 74),Z3314,Z3314⟩⟩,⟨⟨(R u91 Z982 91),Z4692,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1899 101),Z5736,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2801 u86 86),Z6823,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3578,Z7458,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z190,Z3866,Z7848,Z190⟩,⟨(R u91 Z1378 91),(R Z4860 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2262 108),(R Z6070 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7000,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4216,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5138,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2411,Z6260,Z2411,Z2411⟩,⟨Z3236,(R Z7143 u71 71),Z3236,Z3236⟩⟩,⟨⟨Z790,(R Z4539 u56 56),Z790,Z790⟩,⟨Z1759,(R (R Z5439 u56 56) u86 86),Z1759,Z1759⟩,⟨(R Z2642 u116 116),(R Z6723 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3373,(R (R Z7284 u10 10) u74 74),Z3373,Z3373⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R Z4756 u8 8),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R u37 Z1970 37),Z5773,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2841,(R Z6860 u104 104),Z2841,Z2841⟩,⟨Z3633,Z7646,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7654,(R u1 Z5 1)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R Z4762 u8 8),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R u101 Z1995 101),(R Z5779 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2852,Z6872,Z2852,Z2852⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3876,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1383 91),(R Z4866 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2267 108),Z6084,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3052,Z7007,Z3052,Z3052⟩⟩,⟨⟨Z640,Z4236,Z640,Z640⟩,⟨(R u27 Z1558 27),Z5156,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2429,Z6276,Z2429,Z2429⟩,⟨Z3247,(R (R Z7151 u71 71) u104 104),Z3247,Z3247⟩⟩,⟨⟨(R Z803 u8 8),Z4556,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1765,(R (R Z5460 u56 56) u86 86),Z1765,Z1765⟩,⟨(R u52 Z2650 52),Z6730,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3382,Z7333,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,Z7740,(R u1 Z39 1)⟩,⟨(R Z1199 u71 71),(R Z4787 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2117,(R Z5847 u56 56),Z2117,Z2117⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6896 u71 71),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z326,(R Z4012 u8 8),Z326,Z326⟩,⟨(R u27 Z1400 27),(R Z4886 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),(R (R Z6138 u71 71) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3136 121),Z7036,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4312,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u91 Z1596 91),(R (R Z5218 u56 56) u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2455,Z6471,Z2455,Z2455⟩,⟨Z3276,(R (R Z7183 u10 10) u74 74),Z3276,Z3276⟩⟩,⟨⟨Z820,Z4592,Z820,Z820⟩,⟨(R u52 Z1821 52),(R (R Z5503 u56 56) u86 86),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 Z2714 37),(R (R Z6755 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3460,(R Z7371 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3754,(R Z7774 u104 104),(R u1 Z104 1)⟩,⟨Z1244,(R (R Z4807 u8 8) u86 86),Z1244,Z1244⟩,⟨Z2181,Z5954,Z2181,Z2181⟩,⟨(R u121 Z2942 121),Z6922,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,⟨Z1447,Z4988,Z1447,Z1447⟩,⟨Z2345,(R (R Z6194 u10 10) u74 74),Z2345,Z2345⟩,⟨(R Z3181 u30 30),(R Z7066 u71 71),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z728,Z4432,Z728,Z728⟩,⟨Z1640,(R Z5325 u86 86),Z1640,Z1640⟩,⟨(R u57 Z2493 57),Z6561,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3303,(R (R Z7232 u10 10) u74 74),Z3303,Z3303⟩⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u86 86),Z4656,(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,⟨(R u37 Z1880 37),Z5671,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6783,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3545,Z7432,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z174,Z3835,(R Z7810 u104 104),Z174⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4843 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2251 108),Z6022,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),Z6973,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z586 u10 10),Z4152,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u94 Z1529 94),(R (R Z5098 u56 56) u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2388,(R (R Z6223 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3201,(R Z7116 u71 71),Z3201,Z3201⟩⟩,⟨⟨(R Z774 u71 71),(R Z4500 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5401,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u82 Z2587 82),Z6664,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3322,(R (R Z7263 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u52 Z1008 52),(R Z4712 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1938 101),Z5750,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2806,Z6842,Z2806,Z2806⟩,⟨Z3594,(R Z7465 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R Z7662 u104 104),(R u1 Z11 1)⟩,⟨Z1157,(R Z4767 u8 8),Z1157,Z1157⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5784 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2856,Z6877,Z2856,Z2856⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3882,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1388 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2271 108),Z6098,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3090 108),(R Z7013 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z650,Z4252,Z650,Z650⟩,⟨(R u27 Z1565 27),Z5175,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2433,Z6316,Z2433,Z2433⟩,⟨Z3258,(R Z7164 u71 71),Z3258,Z3258⟩⟩,⟨⟨Z807,Z4564,Z807,Z807⟩,⟨Z1788,(R Z5465 u86 86),Z1788,Z1788⟩,⟨(R u52 Z2657 52),(R Z6736 u71 71),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3388,Z7340,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R Z7746 u104 104),(R u65 Z65 65)⟩,⟨Z1206,(R Z4791 u8 8),Z1206,Z1206⟩,⟨(R (R Z2140 u10 10) u44 44),Z5851,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2929 57),(R (R Z6901 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z396,(R Z4028 u8 8),Z396,Z396⟩,⟨(R u27 Z1404 27),(R Z4892 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),(R Z6158 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3143 121),(R (R (R Z7043 u10 10) u71 71) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4356 u56 56) u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1606,(R Z5273 u56 56),Z1606,Z1606⟩,⟨Z2464,Z6481,Z2464,Z2464⟩,⟨Z3291,(R (R Z7190 u10 10) u74 74),Z3291,Z3291⟩⟩,⟨⟨Z824,(R Z4608 u56 56),Z824,Z824⟩,⟨(R u52 Z1828 52),(R Z5507 u86 86),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2734 101),(R (R Z6761 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3467,Z7383,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,Z7785,(R u65 Z129 65)⟩,⟨(R Z1248 u86 86),(R (R Z4812 u8 8) u86 86),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R Z2195 u44 44),(R (R Z5962 u10 10) u74 74),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2947 57),Z6927,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4096,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5073 u86 86),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R Z2353 u38 38),(R (R Z6200 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3186,(R (R Z7074 u71 71) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z745,Z4448,Z745,Z745⟩,⟨(R u94 Z1645 94),(R Z5359 u56 56),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2537 u81 81),(R Z6572 u104 104),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3307,(R (R Z7237 u10 10) u74 74),Z3307,Z3307⟩⟩,⟨⟨(R u27 Z941 27),Z4664,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1890 101),(R Z5702 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,Z6788,Z2781,Z2781⟩,⟨Z3564,Z7448,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z182,Z3858,(R Z7817 u104 104),Z182⟩,⟨(R u27 Z1363 27),(R Z4847 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2255 108),(R (R Z6036 u10 10) u74 74),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z6979,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4168,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1536 94),Z5104,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2398,(R (R Z6230 u10 10) u74 74),Z2398,Z2398⟩,⟨Z3205,(R Z7132 u71 71),Z3205,Z3205⟩⟩,⟨⟨Z778,Z4515,Z778,Z778⟩,⟨Z1712,(R Z5408 u56 56),Z1712,Z1712⟩,⟨(R u52 Z2597 52),Z6703,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3339,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z1021,Z4728,Z1021,Z1021⟩,⟨(R Z1957 u104 104),Z5759,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2829 u56 56),Z6850,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3614,Z7477,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7676,(R u65 Z21 65)⟩,⟨(R Z1174 u21 21),(R Z4774 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2067 57),(R Z5798 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2889,(R (R (R Z6884 u10 10) u71 71) u74 74),Z2889,Z2889⟩⟩,⟨⟨(R Z295 u69 69),(R Z3976 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1392 91),(R Z4876 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2275 108),(R (R (R Z6104 u10 10) u71 71) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3105,Z7024,Z3105,Z3105⟩⟩,⟨⟨(R Z668 u69 69),Z4280,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1572 27),(R Z5187 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2438,(R Z6320 u104 104),Z2438,Z2438⟩,⟨Z3263,(R Z7171 u71 71),Z3263,Z3263⟩⟩,⟨⟨Z812,(R Z4575 u56 56),Z812,Z812⟩,⟨Z1801,(R Z5473 u86 86),Z1801,Z1801⟩,⟨(R u52 Z2667 52),(R Z6743 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3434,Z7357,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z7757,Z88⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4797 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2145 108),(R Z5857 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2933 121),(R (R Z6908 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z4036 u8 8) u56 56),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1424 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,(R Z6168 u71 71),Z2325,Z2325⟩,⟨Z3158,(R (R (R Z7048 u10 10) u71 71) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z712,Z4388,Z712,Z712⟩,⟨(R Z1628 u30 30),Z5295,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2471,Z6536,Z2471,Z2471⟩,⟨Z3295,(R (R Z7196 u10 10) u74 74),Z3295,Z3295⟩⟩,⟨⟨Z828,Z4624,Z828,Z828⟩,⟨(R u52 Z1837 52),(R Z5547 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6770,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3475,Z7391,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z161,Z3811,Z7790,Z161⟩,⟨Z1252,(R Z4819 u8 8),Z1252,Z1252⟩,⟨(R u108 Z2201 108),Z5984,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2951 57),Z6934,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4112,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5078,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2375,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2375,Z2375⟩,⟨(R u94 Z3193 94),(R Z7080 u71 71),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z754,Z4464,Z754,Z754⟩,⟨Z1649,Z5372,Z1649,Z1649⟩,⟨(R u52 Z2553 52),Z6595,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3311,(R (R Z7252 u10 10) u74 74),Z3311,Z3311⟩⟩,⟨⟨(R u91 Z971 91),(R Z4680 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1895 101),Z5716,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2793,Z6819,Z2793,Z2793⟩,⟨Z3574,(R Z7453 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z187,Z3862,Z7840,Z187⟩,⟨(R u27 Z1375 27),(R Z4856 u8 8),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2259 108),Z6065,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6995,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4184,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1545 94),Z5113,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2406,Z6254,Z2406,Z2406⟩,⟨Z3232,(R Z7139 u71 71),Z3232,Z3232⟩⟩,⟨⟨Z784,Z4528,Z784,Z784⟩,⟨(R Z1735 u38 38),(R Z5414 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,Z6716,Z2632,Z2632⟩,⟨Z3353,(R (R Z7280 u10 10) u74 74),Z3353,Z3353⟩⟩,⟨⟨Z1032,(R Z4752 u8 8),Z1032,Z1032⟩,⟨(R u37 Z1961 37),(R Z5770 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2837,Z6855,Z2837,Z2837⟩,⟨Z3619,Z7487,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,Z7735,(R u65 Z32 65)⟩,⟨Z1181,(R Z4781 u8 8),Z1181,Z1181⟩,⟨(R u121 Z2102 121),(R Z5812 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2907 u116 116),(R Z6891 u71 71),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3992 u8 8) u86 86),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1396 27),(R Z4881 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2284 37),(R Z6130 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3117 57),Z7029,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z673,Z4296,Z673,Z673⟩,⟨(R u91 Z1586 91),Z5191,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2445,Z6339,Z2445,Z2445⟩,⟨Z3268,(R (R Z7178 u10 10) u74 74),Z3268,Z3268⟩⟩,⟨⟨Z816,Z4584,Z816,Z816⟩,⟨Z1815,(R Z5485 u86 86),Z1815,Z1815⟩,⟨Z2700,(R (R Z6748 u10 10) u74 74),Z2700,Z2700⟩,⟨Z3443,Z7364,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,Z7762,(R u1 Z92 1)⟩,⟨Z1234,(R (R Z4803 u8 8) u86 86),Z1234,Z1234⟩,⟨(R u108 Z2157 108),(R Z5865 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2937 121),(R (R Z6914 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1428 91),(R Z4903 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2336,(R (R Z6174 u10 10) u74 74),Z2336,Z2336⟩,⟨Z3172,(R Z7056 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z724,Z4412,Z724,Z724⟩,⟨(R Z1632 u30 30),(R Z5308 u56 56),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u108 Z2480 108),Z6546,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3299,(R (R Z7201 u10 10) u74 74),Z3299,Z3299⟩⟩,⟨⟨(R u82 Z925 82),Z4640,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u108 Z1853 108),(R Z5581 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2758,Z6776,Z2758,Z2758⟩,⟨Z3536,(R Z7426 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3823,(R Z7803 u104 104),(R Z166 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4839 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2209,(R Z6000 u104 104),Z2209,Z2209⟩,⟨(R u57 Z2955 57),Z6943,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4128,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1488 85),Z5085,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2379,(R (R Z6213 u10 10) u74 74),Z2379,Z2379⟩,⟨(R u94 Z3197 94),(R (R Z7110 u71 71) u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z766,Z4480,Z766,Z766⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5379,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2577 82),(R Z6608 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3315,(R (R (R Z7257 u10 10) u74 74) u104 104),Z3315,Z3315⟩⟩,⟨⟨(R Z985 u81 81),(R Z4696 u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1901 101),Z5737,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2802 u86 86),Z6826,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3579,Z7459,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z191,Z3868,Z7852,Z191⟩,⟨(R u91 Z1379 91),(R Z4861 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2263 108),(R Z6072 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7001 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4220,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5152,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2414,(R Z6262 u104 104),Z2414,Z2414⟩,⟨Z3239,(R Z7144 u71 71),Z3239,Z3239⟩⟩,⟨⟨Z793,(R Z4540 u56 56),Z793,Z793⟩,⟨Z1760,(R Z5445 u86 86),Z1760,Z1760⟩,⟨(R Z2644 u116 116),Z6725,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3375,(R (R Z7285 u10 10) u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z4757 u8 8),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z1971 37),Z5774,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2842,(R Z6861 u104 104),Z2842,Z2842⟩,⟨Z3635,Z7647,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7657,(R u1 Z7 1)⟩,⟨Z1148,(R (R Z4764 u8 8) u56 56),Z1148,Z1148⟩,⟨(R u101 Z1996 101),Z5780,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2853,Z6873,Z2853,Z2853⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3879,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1384 91),(R Z4867 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2268 108),Z6090,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u52 Z3063 52),Z7008,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z642,(R Z4240 u56 56),Z642,Z642⟩,⟨(R u27 Z1559 27),(R Z5161 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2430,Z6282,Z2430,Z2430⟩,⟨Z3251,(R Z7158 u71 71),Z3251,Z3251⟩⟩,⟨⟨Z804,Z4560,Z804,Z804⟩,⟨Z1773,(R Z5461 u86 86),Z1773,Z1773⟩,⟨(R u52 Z2651 52),(R (R (R Z6731 u10 10) u71 71) u74 74),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3384,Z7334,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z7742 u104 104),(R u1 Z42 1)⟩,⟨Z1201,(R Z4788 u8 8),Z1201,Z1201⟩,⟨Z2122,(R Z5848 u56 56),Z2122,Z2122⟩,⟨(R u57 Z2915 57),(R Z6898 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z390,(R Z4016 u8 8),Z390,Z390⟩,⟨(R u27 Z1401 27),(R Z4887 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),(R Z6146 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3137 121),(R (R (R Z7037 u10 10) u71 71) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z699,(R Z4332 u86 86),Z699,Z699⟩,⟨(R u91 Z1597 91),(R Z5219 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2458 u44 44),Z6472,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3277,(R (R Z7185 u10 10) u74 74),Z3277,Z3277⟩⟩,⟨⟨Z821,Z4596,Z821,Z821⟩,⟨Z1822,(R (R Z5504 u56 56) u86 86),Z1822,Z1822⟩,⟨(R Z2722 u21 21),(R (R (R Z6756 u10 10) u74 74) u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3462,(R Z7372 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7775 u104 104),(R u65 Z116 65)⟩,⟨Z1245,(R (R (R Z4809 u8 8) u56 56) u86 86),Z1245,Z1245⟩,⟨Z2188,Z5956,Z2188,Z2188⟩,⟨(R u121 Z2943 121),Z6923,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4084,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5017 u56 56),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2348,(R (R Z6196 u10 10) u74 74),Z2348,Z2348⟩,⟨(R Z3182 u30 30),(R Z7070 u71 71),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z732,Z4436,Z732,Z732⟩,⟨Z1642,(R Z5326 u86 86),Z1642,Z1642⟩,⟨(R u121 Z2516 121),Z6564,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3304,(R (R Z7233 u10 10) u74 74),Z3304,Z3304⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z4657 u56 56),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u37 Z1885 37),(R Z5676 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6784,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3546,Z7444,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z175,Z3837,(R Z7811 u104 104),Z175⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z4844 u8 8),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2252 108),(R Z6030 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),(R Z6974 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4156,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u94 Z1530 94),(R Z5099 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2389,(R (R Z6224 u10 10) u74 74),Z2389,Z2389⟩,⟨(R u94 Z3202 94),(R Z7128 u71 71),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R Z775 u71 71),Z4504,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5403,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2588 u116 116),Z6672,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3326,(R (R Z7264 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R Z1010 u18 18),(R Z4716 u56 56),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1939 101),Z5751,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2821,Z6843,Z2821,Z2821⟩,⟨Z3595,(R Z7466 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R Z7664 u104 104),(R u1 Z16 1)⟩,⟨Z1158,(R Z4768 u8 8),Z1158,Z1158⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5785 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2857,Z6881,Z2857,Z2857⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3883,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1389 91),(R Z4873 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2272 108),Z6100,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3094 108),(R Z7014 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z663,(R Z4256 u86 86),Z663,Z663⟩,⟨(R u27 Z1566 27),(R Z5179 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2434,(R Z6317 u104 104),Z2434,Z2434⟩,⟨Z3259,(R Z7165 u71 71),Z3259,Z3259⟩⟩,⟨⟨Z808,Z4568,Z808,Z808⟩,⟨Z1791,(R (R Z5469 u56 56) u86 86),Z1791,Z1791⟩,⟨(R u52 Z2661 52),(R Z6738 u71 71),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3390,Z7353,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3716,(R Z7747 u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1212,(R Z4792 u8 8),Z1212,Z1212⟩,⟨(R (R Z2141 u10 10) u44 44),Z5852,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2930 121),(R (R Z6902 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z4032 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1421 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R Z6162 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),(R (R (R Z7044 u10 10) u71 71) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z706,(R Z4360 u86 86),Z706,Z706⟩,⟨Z1616,Z5276,Z1616,Z1616⟩,⟨Z2465,Z6483,Z2465,Z2465⟩,⟨Z3292,(R (R Z7192 u10 10) u74 74),Z3292,Z3292⟩⟩,⟨⟨Z825,Z4612,Z825,Z825⟩,⟨(R u52 Z1830 52),(R Z5508 u86 86),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6762 u10 10) u74 74),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3469,Z7386,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,Z7786,(R u65 Z130 65)⟩,⟨(R Z1249 u86 86),(R Z4814 u8 8),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2197 108),(R (R Z5964 u10 10) u74 74),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2948 57),Z6929,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4100,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5074,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R Z2354 u38 38),(R (R (R Z6201 u10 10) u74 74) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,(R Z7076 u71 71),Z3187,Z3187⟩⟩,⟨⟨Z747,Z4452,Z747,Z747⟩,⟨(R u94 Z1646 94),Z5366,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2541,Z6580,Z2541,Z2541⟩,⟨Z3308,(R (R Z7248 u10 10) u74 74),Z3308,Z3308⟩⟩,⟨⟨(R u27 Z945 27),Z4668,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),(R Z5703 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,Z6790,Z2784,Z2784⟩,⟨Z3569,Z7450,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z184,Z3859,Z7834,Z184⟩,⟨(R u27 Z1365 27),(R Z4849 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2256 108),Z6056,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),Z6980,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4172,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u94 Z1538 94),Z5105,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2401,(R (R Z6232 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3211,(R Z7135 u71 71),Z3211,Z3211⟩⟩,⟨⟨Z780,Z4516,Z780,Z780⟩,⟨Z1726,Z5409,Z1726,Z1726⟩,⟨(R u52 Z2600 52),(R Z6713 u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3341,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u82 Z1026 82),Z4732,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1958,Z5760,Z1958,Z1958⟩,⟨(R Z2830 u56 56),Z6851,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3615,Z7478,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,Z7679,(R u65 Z23 65)⟩,⟨(R u85 Z1175 85),(R Z4776 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2093 121),(R Z5803 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2894,(R Z6885 u71 71),Z2894,Z2894⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z3980 u8 8),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u91 Z1393 91),(R Z4877 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,(R Z6112 u71 71),Z2276,Z2276⟩,⟨(R u57 Z3106 57),Z7025,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4284,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1580 91),(R Z5188 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2439,Z6328,Z2439,Z2439⟩,⟨Z3264,(R Z7172 u71 71),Z3264,Z3264⟩⟩,⟨⟨Z813,(R Z4576 u56 56),Z813,Z813⟩,⟨Z1812,(R (R Z5477 u56 56) u86 86),Z1812,Z1812⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6745 u71 71),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3437,Z7360,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,Z7758,(R u1 Z89 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4798 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2148,(R Z5858 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2934 121),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4040 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1425 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,(R (R Z6169 u10 10) u74 74),Z2329,Z2329⟩,⟨Z3160,(R (R (R Z7050 u10 10) u71 71) u74 74),Z3160,Z3160⟩⟩,⟨⟨(R u94 Z713 94),Z4396,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1629 u30 30),Z5296,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u108 Z2473 108),(R Z6538 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3296,(R (R Z7197 u10 10) u74 74),Z3296,Z3296⟩⟩,⟨⟨Z829,Z4628,Z829,Z829⟩,⟨(R Z1840 u44 44),Z5550,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6771 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3512,Z7395,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3813,Z7794,(R Z162 u8 8)⟩,⟨(R Z1253 u86 86),(R (R Z4822 u8 8) u56 56),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2203 108),Z5990,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2952 57),Z6936,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4116,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5081,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2376,(R (R Z6209 u10 10) u74 74),Z2376,Z2376⟩,⟨(R u94 Z3194 94),(R Z7081 u71 71),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z757,Z4468,Z757,Z757⟩,⟨Z1651,Z5376,Z1651,Z1651⟩,⟨(R u52 Z2555 52),Z6598,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3312,(R (R Z7254 u10 10) u74 74),Z3312,Z3312⟩⟩,⟨⟨(R u91 Z979 91),Z4684,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),(R Z5734 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2796,Z6820,Z2796,Z2796⟩,⟨Z3575,Z7455,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z188,Z3863,Z7846,Z188⟩,⟨(R u27 Z1376 27),(R Z4857 u8 8),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2260 108),Z6066,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6996,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z608,Z4188,Z608,Z608⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5134 u56 56),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2407,Z6257,Z2407,Z2407⟩,⟨Z3233,(R Z7140 u71 71),Z3233,Z3233⟩⟩,⟨⟨Z787,Z4532,Z787,Z787⟩,⟨(R Z1737 u38 38),Z5415,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2639,Z6721,Z2639,Z2639⟩,⟨Z3359,(R (R Z7281 u10 10) u74 74),Z3359,Z3359⟩⟩,⟨⟨(R Z1040 u116 116),(R (R Z4753 u8 8) u86 86),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1962 37),Z5771,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2839,(R Z6857 u104 104),Z2839,Z2839⟩,⟨Z3620,Z7643,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3691,Z7736,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1183,(R Z4782 u8 8),Z1183,Z1183⟩,⟨(R u121 Z2106 121),(R Z5813 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6892 u71 71),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z322 u8 8),(R Z3996 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1397 27),(R Z4882 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),(R Z6131 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),Z7030,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z675,(R Z4300 u56 56),Z675,Z675⟩,⟨(R u91 Z1590 91),(R Z5193 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2449,Z6343,Z2449,Z2449⟩,⟨Z3270,(R (R Z7179 u10 10) u74 74),Z3270,Z3270⟩⟩,⟨⟨Z817,Z4585,Z817,Z817⟩,⟨Z1817,(R (R Z5490 u56 56) u86 86),Z1817,Z1817⟩,⟨(R u37 Z2703 37),(R (R Z6749 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3446,Z7365,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3749,(R Z7770 u104 104),(R u1 Z99 1)⟩,⟨Z1235,(R (R Z4804 u8 8) u86 86),Z1235,Z1235⟩,⟨Z2160,(R Z5869 u56 56),Z2160,Z2160⟩,⟨(R u121 Z2938 121),(R (R Z6915 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1429 91),(R Z4948 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2339,(R (R Z6176 u10 10) u74 74),Z2339,Z2339⟩,⟨Z3175,(R Z7058 u71 71),Z3175,Z3175⟩⟩,⟨⟨Z725,Z4416,Z725,Z725⟩,⟨(R u94 Z1634 94),(R Z5315 u86 86),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2485 u104 104),Z6548,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3300,(R (R Z7228 u10 10) u74 74),Z3300,Z3300⟩⟩,⟨⟨(R u82 Z929 82),Z4644,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u108 Z1859 108),(R Z5582 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2760,Z6777,Z2760,Z2760⟩,⟨Z3539,Z7428,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3824,(R Z7805 u104 104),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4840 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2211,Z6006,Z2211,Z2211⟩,⟨(R u57 Z2956 57),Z6944,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4140,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1489,Z5086,Z1489,Z1489⟩,⟨Z2380,(R (R Z6216 u10 10) u74 74),Z2380,Z2380⟩,⟨Z3198,(R Z7112 u71 71),Z3198,Z3198⟩⟩,⟨⟨(R Z771 u71 71),Z4484,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5381,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2584,(R Z6612 u104 104),Z2584,Z2584⟩,⟨Z3316,(R (R Z7259 u10 10) u74 74),Z3316,Z3316⟩⟩,⟨⟨Z989,Z4700,Z989,Z989⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5747 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2803 u86 86),Z6827,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3589,Z7460,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z192,Z3873,Z192,Z192⟩,⟨(R u91 Z1380 91),(R Z4862 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2264 108),Z6078,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7003,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4224,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5153 u56 56),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2416,(R Z6264 u104 104),Z2416,Z2416⟩,⟨Z3240,(R (R Z7146 u71 71) u104 104),Z3240,Z3240⟩⟩,⟨⟨Z796,Z4544,Z796,Z796⟩,⟨Z1761,(R (R Z5450 u56 56) u86 86),Z1761,Z1761⟩,⟨(R Z2645 u116 116),Z6726,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3376,(R (R Z7286 u10 10) u74 74),Z3376,Z3376⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R Z4758 u8 8),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R u37 Z1972 37),(R Z5775 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2845,(R Z6862 u104 104),Z2845,Z2845⟩,⟨Z3637,Z7649,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37419 ok37419)
