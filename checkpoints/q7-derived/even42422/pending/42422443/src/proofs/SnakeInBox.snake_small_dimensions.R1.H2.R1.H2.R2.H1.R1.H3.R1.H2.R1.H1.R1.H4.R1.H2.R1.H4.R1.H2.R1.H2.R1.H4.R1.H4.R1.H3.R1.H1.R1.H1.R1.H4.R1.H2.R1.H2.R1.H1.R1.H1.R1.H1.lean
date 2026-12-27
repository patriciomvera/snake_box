import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 8781641078763290329156) (lf 57349)) (node (lf 31339370061833) (lf 864776900026302492) (lf 31339370061833) (lf 31339370061833)) (node (lf 647235) (lf 806222408020246540) (lf 647235) (lf 647235)) (node (lf 1639378441399468076) (lf 792710505600253964) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 96217938927759) (lf 3277151) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524493969) (lf 7379454319987958022172) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443482325) (lf 1153009474127421472) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 990869989521752078) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 1026927927625547800) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 1080969474959999016) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 135805524607046) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768237) (lf 7231916398394055458848) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8191075032088930599054) (lf 1008913531397734458) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 9371846814931498893376) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 96762392346632) (lf 6913040483) (lf 6913040483)) (node (lf 9482770504547611443392) (lf 14764703824) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 873787397950718084) (lf 3309885) (lf 1153052355081388102) (lf 873787397950718084)) (node (lf 1417261) (lf 1026913083681701928) (lf 1417261) (lf 1417261)) (node (lf 1053962173398220994) (lf 990890333708189708) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1957999) (lf 990868890010124300) (lf 1957999) (lf 1957999))) (node (node (lf 96767761850508) (lf 3285391) (lf 96767761850508) (lf 96767761850508)) (node (lf 8855234388183685070992) (lf 9150422815860589019164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967038103) (lf 14764703795) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 10335338522) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983952621714) (lf 1144021518205829148) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 1080989266169593896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 135805658841168) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023595583) (lf 990879885126320160) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 10625612834976808796184) (lf 954873085252239432) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744817) (lf 1080990367828721736) (lf 141300197744817) (lf 141300197744817)) (node (lf 129757741859012) (lf 122052099489800) (lf 129757741859012) (lf 129757741859012)) (node (lf 3227913) (lf 882802288686039088) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585039) (lf 131954281414720) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449862223) (lf 16577151002) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 720654010402734094) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954848893111255172) (lf 3219847) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 466995) (lf 8412724189696705167388) (lf 466995) (lf 466995)) (node (lf 16711852185) (lf 1062947930162167856) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 882790194058133530) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361549) (lf 1026927928699289640) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311925) (lf 1080969475228434476) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 9529573384) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 9445732852826087604256) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123708011454621) (lf 1135023667417153620) (lf 123708011454621) (lf 123708011454621)) (node (lf 1728707) (lf 1144046261780856928) (lf 1728707) (lf 1728707)) (node (lf 6913040425) (lf 7231763265011608305676) (lf 6913040425) (lf 6913040425)) (node (lf 3408153) (lf 8781713125362212110384) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452239) (lf 139654084034686) (lf 16040452239) (lf 16040452239)) (node (lf 8043744303020015894674) (lf 1153006175592538138) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007699) (lf 7231916388498450808846) (lf 1007699) (lf 1007699))) (node (node (lf 14429642887) (lf 107212988088350) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 1080987066475216926) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 107764152664132) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 8191345245313766752282) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882882575) (lf 1026927929101942830) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523358271) (lf 1080969475765305396) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313249) (lf 87964957016072) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002337) (lf 15838576700) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3154452519) (lf 131956697751652) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 1466376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 720652911562194956) (lf 16040960235) (lf 16040960235)) (node (lf 3293473) (lf 129749620490300) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 129749620490310) (lf 548883)) (node (lf 101166882300070) (lf 131951865495580) (lf 101166882300070) (lf 101166882300070)) (node (lf 876635) (lf 12013633548) (lf 876635) (lf 876635)) (node (lf 132507057823917) (lf 990868890009960460) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394321764486) (lf 3490145) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132503030849681) (lf 8412471988117571960860) (lf 132503030849681) (lf 132503030849681)) (node (lf 2007253) (lf 16577331248) (lf 2007253) (lf 2007253)) (node (lf 8121131061) (lf 1152999578523009038) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590831888008332066826) (lf 878288799225069596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 8486403086197690269736) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441811996) (lf 140754065293382) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719069) (lf 8781442900588476366880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140077751713934) (lf 1135014320964337722) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222010417) (lf 1117024661869101120) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504007331) (lf 107756703416328) (lf 15504007331) (lf 15504007331)) (node (lf 3227907) (lf 17180917840) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 1153042459476590672) (lf 4630618117)) (node (lf 59927477723149) (lf 1134999474738790440) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611405) (lf 1071955127001006092) (lf 15906611405) (lf 15906611405)) (node (lf 13503516619794991923246) (lf 1152998479011381260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10109185075051814371347) (lf 3391859) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 434227) (lf 1080969474154692636) (lf 434227) (lf 434227)) (node (lf 16711868629) (lf 15839158380) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 129752707727386) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521691) (lf 1008913529518686238) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026805) (lf 9298194933431208296488) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 140754065293392) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 1153009474127577120) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756967207516209176) (lf 1035937878545055816) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197695649) (lf 1135039060915486792) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892455) (lf 120952453726216) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 8781532981377116962864) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205143286557491204) (lf 3162443) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594819598) (lf 1026930675867746376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972559) (lf 882803943590625306) (lf 14966972559) (lf 14966972559)) (node (lf 132507192107185) (lf 8707583856803861233678) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087519273092) (lf 3441021) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 516147) (lf 8486529180390187106332) (lf 516147) (lf 516147)) (node (lf 16711753881) (lf 1112519961656279088) (lf 16711753881) (lf 16711753881)) (node (lf 1153058410315284664) (lf 8781532969282489057306) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832378013) (lf 1135014319756378152) (lf 14832378013) (lf 14832378013)) (node (lf 33538661785629) (lf 1080987067414741036) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161129118) (lf 1062927584632881160) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 11811733552) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123708011454609) (lf 131955758227542) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953940565910847266882) (lf 9371981942711529554020) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121000009) (lf 8781289767206029213708) (lf 8121000009) (lf 8121000009)) (node (lf 3162395) (lf 107757508788284) (lf 3162395) (lf 3162395)))) (node (node (node (lf 774704907479523460) (lf 3408215) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1450033) (lf 9371846792941266337816) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879364) (lf 16577200160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056437) (lf 78070694772750) (lf 2056437) (lf 2056437))) (node (node (lf 31338296188937) (lf 109964250185800) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023591) (lf 7379472340983537303592) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 1071964475467087940) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 8781650062872800903194) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572064459407374) (lf 878307492533633076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 1135039059573309492) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976316379168) (lf 1062937480237678600) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304358904033) (lf 13153992772) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11745435815) (lf 131956831969382) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 12012978184) (lf 1646665) (lf 1646665)) (node (lf 16040943843) (lf 96766418878476) (lf 16040943843) (lf 16040943843)) (node (lf 3457325) (lf 107757508804676) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1062970465587003462) (lf 1335429)) (node (lf 12349472937) (lf 900806796556959774) (lf 12349472937) (lf 12349472937)) (node (lf 1794253) (lf 98415686418444) (lf 1794253) (lf 1794253)) (node (lf 139104127590573) (lf 8707745985290935238668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520417992845) (lf 3309929) (lf 88520417992845) (lf 88520417992845)) (node (lf 132504104607917) (lf 9297915703657241051164) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443416773) (lf 13154803780) (lf 16443416773) (lf 16443416773)) (node (lf 7852564565) (lf 720660606801412122) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008792731) (lf 878307490923020316) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 9371846801737359360040) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928797) (lf 135804450734160) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975724) (lf 999887084515196960) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 53328528793629) (lf 963877535526600768) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862534705) (lf 9371900862525073948744) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778806341) (lf 107756837699592) (lf 6778806341) (lf 6778806341)) (node (lf 3416479) (lf 129757271130206) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1071986461069115472) (lf 1105927)) (node (lf 15906218125) (lf 131953073455150) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 9529876494) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 9445732841830971326476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 1080973872201269276) (lf 1482931) (lf 1482931)) (node (lf 15101255833) (lf 15972884590) (lf 15101255833) (lf 15101255833)) (node (lf 974951) (lf 8191147086930162090010) (lf 974951) (lf 974951))) (node (node (lf 33537319477261) (lf 1144021518340046878) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 1144046258022760488) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938719) (lf 1153042462899437660) (lf 52232909938719) (lf 52232909938719)) (node (lf 140204578824415) (lf 1071944679627030560) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357598865) (lf 1144024264971190283) (lf 88521357598865) (lf 88521357598865)) (node (lf 1153027620231119008) (lf 9372081006510169096264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 140746078945288) (lf 6912794663) (lf 6912794663)) (node (lf 3162383) (lf 999895880608383024) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106507) (lf 3178833) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 1008922874427998292) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513262256791076936) (lf 84670381948954) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507124990128) (lf 9529950222) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2080563219) (lf 3408255) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730989123072213014) (lf 1080990364875931676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867253129368) (lf 12013060156) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615707) (lf 1062934181703106586) (lf 8389615707) (lf 8389615707))) (node (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919687724) (lf 1144046258291195948) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 53332690051153) (lf 84666422083592) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889394241) (lf 129754184122416) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8265006124671624773776) (lf 1026943873429831776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377215173) (lf 1144050660901109880) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621351947657871400) (lf 693631313126834188) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3326235) (lf 5369282620) (lf 3326235) (lf 3326235)))) (node (node (node (lf 918828892453707908) (lf 3539287) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416605737) (lf 6346391615862070296604) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531287651155091524) (lf 87965628260384) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2056439) (lf 882783597659455502) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 136352529252472) (lf 10805780631) (lf 10805780631)) (node (lf 4362543157) (lf 9297933724652820332584) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 7986610246) (lf 16846119067) (lf 16846119067)) (node (lf 70926889361469) (lf 107762877497376) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606352326807) (lf 1035935128759353396) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575599) (lf 9371846811632964010042) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 13153894408) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751809) (lf 130855037943876) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15503515811) (lf 136355549569144) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 12013142024) (lf 5436416071) (lf 5436416071)) (node (lf 2056427) (lf 9395896332) (lf 2056427) (lf 2056427)) (node (lf 3457327) (lf 1071964470836248644) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1071978764487606342) (lf 1597575)) (node (lf 128654538801314) (lf 837761899331797032) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925327) (lf 76971183071244) (lf 1925327) (lf 1925327)) (node (lf 8855504637150434525356) (lf 999876089399001100) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87970662170764) (lf 3244397) (lf 87970662170764) (lf 87970662170764)) (node (lf 132503030800529) (lf 1080962877084827676) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104422856248672278) (lf 2023494) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 8117288053041151606810) (lf 16712114405) (lf 16712114405))) (node (node (lf 837756402579759250) (lf 1026927927893983260) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 1080981569588084776) (lf 1531963) (lf 1531963)) (node (lf 121510330736797) (lf 129749620490291) (lf 121510330736797) (lf 121510330736797)) (node (lf 1153060609204256988) (lf 8117450185926272122912) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 35736342732825) (lf 131954483134528) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268288241712) (lf 8486529204579442917448) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307497681093) (lf 1071964470836232200) (lf 130307497681093) (lf 130307497681093)) (node (lf 3383707) (lf 882802288551755824) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 8781650099156684619868) (lf 2617368583)) (node (lf 26941189316623) (lf 900822189719748666) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 720660606197432346) (lf 5436465167) (lf 5436465167)) (node (lf 140203773255855) (lf 693632413309550606) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12147957893) (lf 3449251) (lf 12147957893) (lf 12147957893)) (node (lf 1482805) (lf 9150539909450900865052) (lf 1482805) (lf 1482805)) (node (lf 15101239497) (lf 96762392371248) (lf 15101239497) (lf 15101239497)) (node (lf 2023655) (lf 84667093450778) (lf 2023655) (lf 2023655))) (node (node (lf 10478164998020239958042) (lf 900827139132686376) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570860077) (lf 1080966176693501996) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664121374) (lf 76971182751752) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099733975230) (lf 8781641058972081029152) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 9150621006130030886998) (lf 1597507) (lf 1597507)) (node (lf 135255904018598) (lf 1062971565098647560) (lf 135255904018598) (lf 135255904018598)) (node (lf 3293455) (lf 8707854091473201627184) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1206980094170578948) (lf 3293521) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403519221903) (lf 1117018061578109028) (lf 131403519221903) (lf 131403519221903)) (node (lf 184724396580936) (lf 1062947928685772826) (lf 184724396580936) (lf 184724396580936)) (node (lf 974965) (lf 120955809267726) (lf 974965) (lf 974965))) (node (node (lf 10671546515) (lf 3309953) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 7379454321087469649950) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 120952453562419) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 999883785980477466) (lf 16980599019) (lf 16980599019))) (node (node (lf 34636831121423) (lf 1116999921515298860) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564735) (lf 9150485876150976970798) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1062934181702746120) (lf 53332689952801) (lf 53332689952801)) (node (lf 14167680482238152835136) (lf 573500) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1306097771362959395) (lf 1117015865977405536) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8412670170696942895236) (lf 98416625664008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8255283307) (lf 87970325725196) (lf 8255283307) (lf 8255283307)) (node (lf 3490079) (lf 130849266253884) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9961593105863866925062) (lf 3293533) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369129474381414440) (lf 9150296715071022415900) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510330785989) (lf 87968916832288) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 999877188910628878) (lf 2056371) (lf 2056371))) (node (node (lf 1319065) (lf 878307490654584856) (lf 1319065) (lf 1319065)) (node (lf 4362543145) (lf 7084387486198430908456) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 122057803939910) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 122056528871456) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076303) (lf 1144021519816441908) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 1135039059975962682) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 14898937864) (lf 15101304993) (lf 15101304993)) (node (lf 141303956250817) (lf 14898937926) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 8486285992611741450374) (lf 1144050657881211000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 122052099334152) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517284) (lf 130851279847436) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260721) (lf 1062957271447371844) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 8781650085962545086532) (lf 155653)) (node (lf 3288670217) (lf 900805697045331996) (lf 3288670217) (lf 3288670217)) (node (lf 745551) (lf 806229005090111500) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 882782497342455820) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030849705) (lf 7822176177757792567324) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810645) (lf 11811577904) (lf 1810645) (lf 1810645)) (node (lf 8389599349) (lf 999877188910710798) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673615379) (lf 131954482806808) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120639513) (lf 7822320299542938452008) (lf 8120639513) (lf 8120639513)) (node (lf 12839366271999406669852) (lf 130853897093190) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768221) (lf 792721500716531744) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8191210140627843104918) (lf 1026927929907249210) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 1080987068756918336) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 990888681219162120) (lf 7181475939) (lf 7181475939)) (node (lf 9482761497348356702400) (lf 14898937936) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1089541) (lf 3350935) (lf 999920069864292432) (lf 1089541)) (node (lf 33538393350157) (lf 1035920282936459304) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738501) (lf 999876089398845452) (lf 14832738501) (lf 14832738501)) (node (lf 69826438324271) (lf 999876089399083020) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 9297996768450533867548) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951382) (lf 14764925020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 10335420442) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 878307491057238046) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 9150611973642008690728) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811278492) (lf 140746078945331) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 69827243663455) (lf 999887084515278880) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10625756950164884652056) (lf 963880284506996808) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197744801) (lf 9150620998433449492552) (lf 141300197744801) (lf 141300197744801)) (node (lf 134155788370116) (lf 129749620408328) (lf 134155788370116) (lf 134155788370116)) (node (lf 3326217) (lf 882802289357127728) (lf 3326217) (lf 3326217)))) (node (node (node (lf 91269532598407) (lf 3260743) (lf 91269532598407) (lf 91269532598407)) (node (lf 11142112670088899641358) (lf 1135012668878323776) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989263) (lf 792718200235491354) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762097385646) (lf 720654011073822734) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954862087519273106) (lf 3375485) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 516153) (lf 1080987066340999196) (lf 516153) (lf 516153)) (node (lf 16711950537) (lf 1112518862144634928) (lf 16711950537) (lf 16711950537)) (node (lf 17249018101) (lf 882790194729222170) (lf 17249018101) (lf 17249018101))) (node (node (lf 14832345243) (lf 1035935127954047016) (lf 14832345243) (lf 14832345243)) (node (lf 35738221912093) (lf 8412616112101741101100) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194702) (lf 78069352218632) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841377) (lf 8781713116566119088160) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 106113677861009) (lf 1144030866671910996) (lf 106113677861009) (lf 106113677861009)) (node (lf 1859779) (lf 1080990369707769956) (lf 1859779) (lf 1859779)) (node (lf 8121016393) (lf 639588117598289932) (lf 8121016393) (lf 8121016393)) (node (lf 3424537) (lf 9445795912016963928112) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95118293082253) (lf 3490133) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 8264843990133075312664) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 10737836064) (lf 1744981) (lf 1744981)) (node (lf 1007667) (lf 8781442890692871716878) (lf 1007667) (lf 1007667))) (node (node (lf 7895918115861830975622) (lf 107214061830190) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 9371954882630858309662) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 990899682174271556) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 8707854079378573721626) (lf 17114816699) (lf 17114816699))) (node (node (lf 52231030431759) (lf 131954482987054) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228341807) (lf 8412616116499787612212) (lf 4228341807) (lf 4228341807)) (node (lf 70925010214945) (lf 87965628104712) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304359002305) (lf 15972810812) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6912548903) (lf 1117018065000661092) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 974856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726115) (lf 8117288045344570212364) (lf 15906726115) (lf 15906726115)) (node (lf 3326241) (lf 130849266335804) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 130849266335814) (lf 77978150488493595035746308)) (node (lf 11812544678) (lf 1116978479159509020) (lf 11812544678) (lf 11812544678)) (node (lf 12175328519692063621130) (lf 9396215820) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091565) (lf 882782497476739084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837190414786694) (lf 3514795) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 106114751766697) (lf 8486258964412544385052) (lf 106114751766697) (lf 106114751766697)) (node (lf 134705007206597) (lf 491571) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566565) (lf 8781641049076476379150) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957989897477251082) (lf 878296495806578716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 1080973873006575656) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 120952453726259) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 882793492458733600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1318945) (lf 1144021520219095098) (lf 1318945) (lf 1318945)) (node (lf 35738221944865) (lf 1135039060378615872) (lf 35738221944865) (lf 35738221944865)) (node (lf 8634112179769926238370) (lf 4698112008) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3252619) (lf 122060555403356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155205) (lf 3473729) (lf 1062971565098647632) (lf 1155205)) (node (lf 1351139265865973805) (lf 864785696119324716) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 14832738445) (lf 1153019920293822476) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538449985582) (lf 8191345237617185357836) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1237139) (lf 3424627) (lf 1237139) (lf 1237139)) (node (lf 483379) (lf 9298023790048298139676) (lf 483379) (lf 483379)) (node (lf 14430150809) (lf 15838666860) (lf 14430150809) (lf 14430150809)) (node (lf 9298276040562678857908) (lf 130852219371546) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537051025421) (lf 1026927928028200990) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 9371981909726180720680) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701911) (lf 999920075568562268) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457101795695841518534718) (lf 990879885126402080) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357631641) (lf 131954818703432) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197630113) (lf 1144046260170244168) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927779) (lf 122052099571720) (lf 7449927779) (lf 7449927779)) (node (lf 3260685) (lf 96762392526896) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205152082650513412) (lf 3195211) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702695) (lf 1035937875122503752) (lf 11879702695) (lf 11879702695)) (node (lf 16040714383) (lf 98416626024474) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363505) (lf 8781370833098833657870) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 417831) (lf 1080989265364287516) (lf 417831) (lf 417831)) (node (lf 1117015867253227720) (lf 1153018270220443696) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2056315) (lf 84667764621338) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 1144021519011135528) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810909) (lf 9298167914032467279916) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918370892693662) (lf 1071934784021839880) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023611969) (lf 11811815472) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 7084274890716363292816) (lf 1117010368419266646) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11953868501719538221060) (lf 1117024664285020260) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8120999977) (lf 5903651734897633214476) (lf 8120999977) (lf 8120999977)) (node (lf 3195163) (lf 990899676335603772) (lf 3195163) (lf 3195163)))) (node (node (node (lf 918820095555379332) (lf 3424599) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941189365801) (lf 1080987066072563736) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531274456545771588) (lf 792721498770374688) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2007267) (lf 990869989521588238) (lf 2007267) (lf 2007267))) (node (node (lf 1261038684137005078) (lf 123158389719136) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023575) (lf 8412490009113151242280) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 1153029268759904324) (lf 16846151899) (lf 16846151899)) (node (lf 70926889607277) (lf 8781713113267584204826) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88521357615247) (lf 900827139937992756) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341871) (lf 1144046258828066868) (lf 8523341871) (lf 8523341871)) (node (lf 15101321437) (lf 1071944679626637320) (lf 15101321437) (lf 15101321437)) (node (lf 141304358904001) (lf 120959433146436) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11342766215) (lf 1117019164512288870) (lf 11342766215) (lf 11342766215)) (node (lf 44535120453701) (lf 107764152565768) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846282987) (lf 9395732492) (lf 16846282987) (lf 16846282987)) (node (lf 3359023) (lf 990899676335620164) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1071977664975962182) (lf 1597573)) (node (lf 15772016813) (lf 131951999713310) (lf 15772016813) (lf 15772016813)) (node (lf 1925325) (lf 882803942651101196) (lf 1925325) (lf 1925325)) (node (lf 139104127393965) (lf 8781532961585907662860) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316511015053) (lf 3391851) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030833297) (lf 1080958479038251036) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 573491) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 7231844337501482516506) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073885339) (lf 900827138327379996) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416524441) (lf 8265096200508301541416) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218701) (lf 122052099571763) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 1071944679626866720) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 35736342749209) (lf 1008913531800387648) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862534689) (lf 9371909869724328706120) (lf 70922862534689) (lf 70922862534689)) (node (lf 7852630117) (lf 107757508788232) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 130856782774366) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1153051255569743952) (lf 1006706695)) (node (lf 130304007577741) (lf 864790094165835828) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 12013649934) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735759) (lf 84671925010446) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147957907) (lf 3375481) (lf 12147957907) (lf 12147957907)) (node (lf 1532083) (lf 9150485866255372320796) (lf 1532083) (lf 1532083)) (node (lf 16711868617) (lf 16577839214) (lf 16711868617) (lf 16711868617)) (node (lf 974935) (lf 8707655920994969059354) (lf 974935) (lf 974935))) (node (node (lf 51129505521677) (lf 878296496611885096) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 8486313016404165951532) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 1071978764487606323) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 1153009474127659040) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677910169) (lf 1144024264971190339) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231053472) (lf 1080987070099095636) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 135255904018658) (lf 999920069864292360) (lf 135255904018658) (lf 135255904018658)) (node (lf 3211535) (lf 1062946276331094064) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122891) (lf 3211601) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 1026943870007279712) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513262256791076936) (lf 990876586591281178) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1153054011731837104) (lf 107761669537806) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 1117024659453181980) (lf 1515699) (lf 1515699)) (node (lf 1117015867118911640) (lf 16576462908) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615675) (lf 1071941381092065306) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022454287) (lf 1008913530458210348) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919622172) (lf 9298276000423524368428) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329693) (lf 84667093172232) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926620958785) (lf 130853695766576) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8265006124671624741008) (lf 1035951072684589152) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172896167502018) (lf 1144052859924365436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361843262521384) (lf 693631313797922828) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3490077) (lf 120952453644348) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1171471) (lf 3178845) (lf 1171471) (lf 1171471)) (node (lf 1369121227842879528) (lf 7084261378811794538524) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832804051) (lf 98417028677664) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 8191237152325639897102) (lf 2023603) (lf 2023603))) (node (node (lf 1253527) (lf 138551552508028) (lf 1253527) (lf 1253527)) (node (lf 3825639465) (lf 7379481348182792060968) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 16576544838) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 10737991712) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014166282383) (lf 131954483036212) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 1080987068354265146) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 573448) (lf 15101321377) (lf 15101321377)) (node (lf 141304224686305) (lf 140750642741316) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11745419399) (lf 138554572824700) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 7986610184) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 120955675049996) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 1153029265336877124) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335443) (lf 3506491) (lf 1153043558988234822) (lf 1335443)) (node (lf 128655344124076) (lf 864783497096069160) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794243) (lf 98415686582284) (lf 1794243) (lf 1794243)) (node (lf 9298240007368015970476) (lf 1062926485121712140) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96766755192972) (lf 3260781) (lf 96766755192972) (lf 96766755192972)) (node (lf 132504104607889) (lf 9297969746852769595420) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104419007622332438) (lf 655411) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114389) (lf 96767358402586) (lf 16712114389) (lf 16712114389))) (node (node (lf 981871590655615122) (lf 131954482839580) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638710399003) (lf 1080987067146305576) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053717661) (lf 129754385449040) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 8191237162221244547104) (lf 2089087) (lf 2089087))) (node (node (lf 53328528777241) (lf 1116999922857476160) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268288241696) (lf 1080989268317077576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134706081079493) (lf 1153029265336860680) (lf 134706081079493) (lf 134706081079493)) (node (lf 3424519) (lf 999895880608219184) (lf 3424519) (lf 3424519)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 9445732885811436437596) (lf 4764852231)) (node (lf 61026184060967) (lf 131953878761530) (lf 61026184060967) (lf 61026184060967)) (node (lf 6375989319) (lf 10335182874) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017742) (lf 87970459942926) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295670937) (lf 3506553) (lf 14295670937) (lf 14295670937)) (node (lf 11363716799950966136882) (lf 8265105201110486532124) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711950549) (lf 135801497845808) (lf 16711950549) (lf 16711950549)) (node (lf 2023639) (lf 84667764539418) (lf 2023639) (lf 2023639))) (node (node (lf 10805813403) (lf 954870334661230632) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860061) (lf 9150422824656682041388) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424395685918) (lf 999876089398525960) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445881518900173848766) (lf 9445723845626832846880) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123705863938201) (lf 1026937276360065108) (lf 123705863938201) (lf 123705863938201)) (node (lf 565315) (lf 1144046261109768278) (lf 565315) (lf 565315)) (node (lf 1108016365720846502) (lf 1071978764487606280) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326223) (lf 8781641067768174051376) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1206988890263601156) (lf 3342673) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745419407) (lf 1117019161089736806) (lf 11745419407) (lf 11745419407)) (node (lf 5839167571) (lf 1071941381091909658) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 122055320911886) (lf 1007733) (lf 1007733))) (node (node (lf 14429642899) (lf 109964249595915) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 1080956280149180446) (lf 1564851) (lf 1564851)) (node (lf 6376087635) (lf 120958292295740) (lf 6376087635) (lf 6376087635)) (node (lf 16980599003) (lf 1062934181703188506) (lf 16980599003) (lf 16980599003))) (node (node (lf 52229017165839) (lf 878307492130979886) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592315) (lf 9371846805035894243374) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329633) (lf 1071941381091704840) (lf 70925010329633) (lf 70925010329633)) (node (lf 14167680481138641207360) (lf 655420) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 87964353036296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960547) (lf 720652910220017676) (lf 7449960547) (lf 7449960547)) (node (lf 3178785) (lf 140746078863420) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9961593105864873598986) (lf 3342685) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783085) (lf 9371657643955939688476) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804051) (lf 990879885126164512) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 1062927584633339918) (lf 1859795) (lf 1859795))) (node (node (lf 1515673) (lf 900827138058944536) (lf 1515673) (lf 1515673)) (node (lf 4362543129) (lf 1080966176425066536) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 129749620408371) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 129753110380576) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606218043535) (lf 878307492936286266) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 1144046259230720058) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474209) (lf 15838576648) (lf 141302345474209) (lf 141302345474209)) (node (lf 141303419248833) (lf 15838576710) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 4899512329) (lf 122057803939848) (lf 4899512329) (lf 4899512329)) (node (lf 1639370194860933164) (lf 140746884644876) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3309873) (lf 1071964470836330564) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155655) (lf 3506485) (lf 120952453726278) (lf 155655)) (node (lf 3825541129) (lf 1008892088102420508) (lf 3825541129) (lf 3825541129)) (node (lf 876623) (lf 806232303625043980) (lf 876623) (lf 876623)) (node (lf 139104127639781) (lf 76970512056332) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 113811198713999) (lf 3375457) (lf 113811198713999) (lf 113811198713999)) (node (lf 106114751783057) (lf 7895963154052764991516) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443416773) (lf 12013928496) (lf 16443416773) (lf 16443416773)) (node (lf 8121131109) (lf 1062927584633421838) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738740763) (lf 1116999920173121560) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 8265042157312772997160) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861148) (lf 135805658841158) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180253) (lf 8191147090228696973344) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140627843104910) (lf 131954483085370) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356260913) (lf 9298167925027583557696) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504023779) (lf 999895880608120840) (lf 15504023779) (lf 15504023779)) (node (lf 3162371) (lf 15838576720) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1062970465587003472) (lf 872488965)) (node (lf 59927477755949) (lf 131952670801960) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480325) (lf 999897532962947084) (lf 15906480325) (lf 15906480325)) (node (lf 69826438291503) (lf 1062926485121794060) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497287824) (lf 7379562406379015110684) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101255893) (lf 14898937907) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 120956614574106) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888236557) (lf 900827138461597726) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845856923) (lf 1080990365681238056) (lf 16845856923) (lf 16845856923)) (node (lf 9298154428528259072156) (lf 140749501890640) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747998) (lf 1062937480237989920) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10625756967207516225564) (lf 1008916280780783688) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115288670369) (lf 9371981927318366765128) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260036) (lf 130849266253832) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178765) (lf 8191237171017337569328) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142328850567662002214) (lf 1144019868133081152) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731087) (lf 84666422288410) (lf 7449731087) (lf 7449731087)) (node (lf 9372022478413690945710) (lf 8117288046444081840142) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087250788484) (lf 3391869) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 466967) (lf 9150593952646429409308) (lf 466967) (lf 466967)) (node (lf 15101141145) (lf 1071953475719815216) (lf 15101141145) (lf 15101141145)) (node (lf 16712114361) (lf 8117450182627737239578) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572230797) (lf 131954482937896) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 8486403088396713525292) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265145767599913156766) (lf 882783596853706760) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841345) (lf 11811651632) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863905425) (lf 1008923977362178134) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 9150621013826612281444) (lf 1613893) (lf 1613893)) (node (lf 8121016361) (lf 639588118269378572) (lf 8121016361) (lf 8121016361)) (node (lf 3490073) (lf 9445804919216218685488) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552868493) (lf 3539285) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458745999) (lf 9297861658262689251352) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 12013797408) (lf 51132995625029) (lf 51132995625029)) (node (lf 111830139851395718072385586) (lf 882783596854083598) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 107214867136570) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 1144046257351671838) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 999906881429028932) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 8781641055673546145818) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614550798358) (lf 1116999921649516590) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 9371846808334429126708) (lf 4228341791) (lf 4228341791)) (node (lf 12987084341976450695200) (lf 87966299193352) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304358969585) (lf 17180917820) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6912598055) (lf 1135032463510175844) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821732469624815622) (lf 2023432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 8191075021639542636556) (lf 16846266603) (lf 16846266603)) (node (lf 3359011) (lf 1071977664975962172) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 140746078945350) (lf 1106053)) (node (lf 12349415590) (lf 1134992877669023772) (lf 12349415590) (lf 12349415590)) (node (lf 1695949) (lf 16577036300) (lf 1695949) (lf 1695949)) (node (lf 132507057627309) (lf 882782498147827724) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927837191354318991) (lf 3211625) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 132503030833321) (lf 1080956280014962716) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832804037) (lf 1466428) (lf 14832804037) (lf 14832804037)) (node (lf 8389566549) (lf 8781650056275731136526) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957988797898440714) (lf 878300893853155356) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 9150485872852442087464) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 120958292295760) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 87965628334112) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022470681) (lf 900827140743299136) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862567473) (lf 1144046259633373248) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876069) (lf 5369200648) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 129757136912476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 1071978764487606352) (lf 13221601413)) (node (lf 11879686285) (lf 131952939237420) (lf 11879686285) (lf 11879686285)) (node (lf 15906480269) (lf 806229005224329230) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735787) (lf 8707863078881247084556) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 3473779) (lf 1269907) (lf 1269907)) (node (lf 417827) (lf 8265042150715703230492) (lf 417827) (lf 417827)) (node (lf 15101255881) (lf 15972810803) (lf 15101255881) (lf 15101255881)) (node (lf 991351) (lf 7231916395095520575514) (lf 991351) (lf 991351))) (node (node (lf 51129237069837) (lf 131954482855966) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 1117024660258488360) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 1062970470351863900) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 999887084515360800) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357631633) (lf 1117002671837872200) (lf 88521357631633) (lf 88521357631633)) (node (lf 869299194036617376) (lf 9298276015816687157320) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913024071) (lf 129749620490248) (lf 6913024071) (lf 6913024071)) (node (lf 3293453) (lf 1062946276331012144) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152083657170950) (lf 3244363) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879702671) (lf 131954818285640) (lf 11879702671) (lf 11879702671)) (node (lf 130856783569038) (lf 84667764465690) (lf 130856783569038) (lf 130856783569038)) (node (lf 141303419347121) (lf 9445453619753585475598) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 417815) (lf 9150611967044938924060) (lf 417815) (lf 417815)) (node (lf 1008923978503880856) (lf 107764152565820) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523849851) (lf 990876586591436826) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832345229) (lf 878300894926897196) (lf 14832345229) (lf 14832345229)) (node (lf 68723570745373) (lf 8486529189186280128556) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371950412022486253726) (lf 1152999578522468360) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 120958090969136) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8264866511433774596240) (lf 1135024766928781398) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11953940559313576148996) (lf 1117024664419237990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778593321) (lf 84671790792716) (lf 6778593321) (lf 6778593321)) (node (lf 3244315) (lf 1062957271447273532) (lf 3244315) (lf 3244315)))) (node (node (node (lf 918828891648401540) (lf 3473751) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622125) (lf 1144046256949018648) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531287651155091538) (lf 87964957171744) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2007251) (lf 1071934784022216718) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218440) (lf 126456924602470) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361316282518) (lf 8486276985408123666472) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 5369282611) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492573) (lf 96767761055776) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606352326811) (lf 1008913530995081268) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341855) (lf 1080969476167958586) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490653) (lf 11811553288) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358772929) (lf 122058944790596) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503532199) (lf 1135033563021803622) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 12013060104) (lf 4899528773) (lf 4899528773)) (node (lf 1958123) (lf 107761535320076) (lf 1958123) (lf 1958123)) (node (lf 3408175) (lf 999906875724578884) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1153042459476590662) (lf 1204359)) (node (lf 12550774947) (lf 774711504548495400) (lf 12550774947) (lf 12550774947)) (node (lf 1695939) (lf 98415686500364) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167116) (lf 76971183226892) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 97317584773263) (lf 3178861) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751733905) (lf 9150359765465805717532) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232641470535) (lf 1466438) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852433461) (lf 720660607472500762) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 954870333855924252) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622825) (lf 1080980470076440616) (lf 16711622825) (lf 16711622825)) (node (lf 123709890863261) (lf 122057803939920) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609606910172) (lf 882793492593016864) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 53328528793625) (lf 1026927930309902400) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 9150593976835685220424) (lf 70922862469153) (lf 70922862469153)) (node (lf 7315693637) (lf 999906875724562440) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 130857722298476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 1153052355081388112) (lf 4764803079)) (node (lf 129754184654988) (lf 131953476108340) (lf 129754184654988) (lf 129754184654988)) (node (lf 6376005711) (lf 78073312100366) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 7231817309306648477710) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147990681) (lf 3408249) (lf 12147990681) (lf 12147990681)) (node (lf 1466531) (lf 9371846795140289593372) (lf 1466531) (lf 1466531)) (node (lf 14430052505) (lf 96761050193968) (lf 14430052505) (lf 14430052505)) (node (lf 2040055) (lf 8781442897289941483546) (lf 2040055) (lf 2040055))) (node (node (lf 51131384602653) (lf 878300894658461736) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 1080962878158569516) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 9395339272) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099734106334) (lf 8191345248612301635616) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 106113677910161) (lf 1144024269602144328) (lf 106113677910161) (lf 106113677910161)) (node (lf 9445602264933327044768) (lf 1144046260975550548) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720846502) (lf 1062970465587003400) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244303) (lf 1071953475720052784) (lf 3244303) (lf 3244303)))) (node (node (node (lf 221195) (lf 3244369) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 131956428898400) (lf 105015240155279) (lf 105015240155279)) (node (lf 184723389923400) (lf 990890334647713818) (lf 184723389923400) (lf 184723389923400)) (node (lf 140753663541424) (lf 9530032142) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 1144046257217454108) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 12013142076) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 1153006175592693786) (lf 8523833403) (lf 8523833403))) (node (node (lf 52229017165851) (lf 1035935128222482476) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714816837451367415836) (lf 9150422825756193669166) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690051105) (lf 84667764260872) (lf 53332690051105) (lf 53332690051105)) (node (lf 14167680482238421467232) (lf 140749300564016) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 8265006124671490523280) (lf 131956428505155) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7822338331541218279556) (lf 98415686025224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 8117261023746805940236) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 122052099489852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9961448981879698046982) (lf 3195229) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369129474381430828) (lf 7895918118056491204636) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916741) (lf 135800424022048) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 8781532962685419290638) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 139651064135806) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 7084360464600666636328) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 120958292295750) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 10738073632) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606352326799) (lf 1116999922052169780) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114341567) (lf 8486529196882861523002) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490593) (lf 655368) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224686273) (lf 655430) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503581351) (lf 139654084452478) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 16576544776) (lf 4899528713) (lf 4899528713)) (node (lf 68726792478765) (lf 122055186694156) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178801) (lf 990899676335702084) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597587) (lf 3195197) (lf 1071986461069115462) (lf 1597587)) (node (lf 128655344107682) (lf 900812294115098664) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925315) (lf 76973800554508) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 1071933684510670860) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 792721505079378060) (lf 3309933) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 7084346957107568115856) (lf 7084387479601361141788) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104422856248573974) (lf 1466448) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114357) (lf 10335256602) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952629915) (lf 1116999920441557020) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 67624059232283) (lf 9298167911833444024360) (lf 67624059232283) (lf 67624059232283)) (node (lf 9298167940976811344076) (lf 129750358917200) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023726687) (lf 8781532972581023940640) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293661) (lf 1135014321366990912) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268019740704) (lf 9150611991234194735176) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1099008066820260036) (lf 5369282568) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178761) (lf 1062946276330930224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79187223900077411688054791) (lf 3162439) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 61026184060943) (lf 1008911879311720512) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 12013748250) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017710) (lf 720654009731645454) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295670941) (lf 3539321) (lf 14295670941) (lf 14295670941)) (node (lf 1387172460663054386) (lf 9150548916650155622428) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 15101239449) (lf 990888681219186736) (lf 15101239449) (lf 15101239449)) (node (lf 2039929) (lf 990876586591354906) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 963877533915988008) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221977645) (lf 8265006130714777223212) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 1071933684510195720) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 8707863089876363362336) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677893777) (lf 1035944475614822484) (lf 106113677893777) (lf 106113677893777)) (node (lf 581699) (lf 1117024664016584800) (lf 581699) (lf 581699)) (node (lf 8121016421) (lf 78074720927756) (lf 8121016421) (lf 8121016421)) (node (lf 3391763) (lf 8707863098672456384560) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1206988891270258698) (lf 3375445) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040452263) (lf 136355549151352) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1071955127940530202) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 129751902421006) (lf 958547) (lf 958547))) (node (node (lf 10671546503) (lf 107212585435160) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 1080969474288910366) (lf 1466535) (lf 1466535)) (node (lf 8255168603) (lf 122052099407923) (lf 8255168603) (lf 8255168603)) (node (lf 16980598971) (lf 1071941381092147226) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915343) (lf 900827139535339566) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 1080987067548958766) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313297) (lf 1153006175592333320) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002361) (lf 14764703804) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1859747) (lf 1144037463741677664) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 98417028366344) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255299691) (lf 7231844329804901122060) (lf 8255299691) (lf 8255299691)) (node (lf 3211553) (lf 120952453726268) (lf 3211553) (lf 3211553)))) (node (node (node (lf 87420906365063) (lf 3162463) (lf 87420906365063) (lf 87420906365063)) (node (lf 132503030849709) (lf 6862945485923151052828) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916741) (lf 999887084515123232) (lf 14295916741) (lf 14295916741)) (node (lf 1859763) (lf 1071934784022298638) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 954870333587488792) (lf 12416458905) (lf 12416458905)) (node (lf 8120705081) (lf 9297996775047603634216) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 129754385449030) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852565098911132447113276) (lf 130852622024736) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122608365592719) (lf 900827140340645946) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 8412616123096857378880) (lf 12819226783) (lf 12819226783)) (node (lf 17248821409) (lf 15972810760) (lf 17248821409) (lf 17248821409)) (node (lf 9482770506747171700960) (lf 15972810822) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 26940786663433) (lf 756690508969213980) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416009) (lf 129754385448968) (lf 5436416009) (lf 5436416009)) (node (lf 1639378441399517228) (lf 7231916387398939181068) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3326257) (lf 1153029265336959044) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 548871) (lf 3522869) (lf 122052099571782) (lf 548871)) (node (lf 101166882300070) (lf 1026906486611935260) (lf 101166882300070) (lf 101166882300070)) (node (lf 647179) (lf 9395658764) (lf 647179) (lf 647179)) (node (lf 139104396091621) (lf 76971183144972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 783713206245908614) (lf 3440993) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132504104607919) (lf 8264898035527627112476) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745093) (lf 11812134960) (lf 1745093) (lf 1745093)) (node (lf 8121131093) (lf 1071934784022380558) (lf 8121131093) (lf 8121131093))) (node (node (lf 85231410240267290920763402) (lf 1135014318682636312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 8412616109902717845544) (lf 12416622761) (lf 12416622761)) (node (lf 12839492372788973043740) (lf 140749501890630) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719085) (lf 8707655924293503942688) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627843072142) (lf 1116999922454822970) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862583841) (lf 9371954901322555981888) (lf 70922862583841) (lf 70922862583841)) (node (lf 15772459235) (lf 1062946276330831880) (lf 15772459235) (lf 15772459235)) (node (lf 3195139) (lf 15972810832) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 1071977664975962192) (lf 4630585349)) (node (lf 59926672416781) (lf 1116985076229275688) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758931085) (lf 1062947927746248716) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538450182222) (lf 1071933684510752780) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5570256915) (lf 3359091) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827363070096) (lf 8265006121918684200988) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14430150857) (lf 15838576691) (lf 14430150857) (lf 14430150857)) (node (lf 16443547829) (lf 122056126218266) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 954870333990141982) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126004372998078618) (lf 9150620980841263448104) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976408625308) (lf 140746079264848) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634747966) (lf 1071944679626948640) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625756967207516225560) (lf 1026930679290298440) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197695665) (lf 1117024662405972040) (lf 141300197695665) (lf 141300197695665)) (node (lf 134156258156740) (lf 140746078863368) (lf 134156258156740) (lf 134156258156740)) (node (lf 3195149) (lf 8707746005082144538672) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943850287122137102) (lf 1008916277358231624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845519) (lf 98416625942554) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363565) (lf 8191075022739054264334) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954862087519223940) (lf 3416479) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 974905) (lf 9371954881531346681884) (lf 974905) (lf 974905)) (node (lf 16711950489) (lf 1071955129416925232) (lf 16711950489) (lf 16711950489)) (node (lf 17249018041) (lf 8191237158922709663770) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805813389) (lf 1116999921246863400) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311901) (lf 9150485875051465343020) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 78070023307272) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 107763951239216) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123708011454617) (lf 1026938375871692886) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 9298194966416557129828) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912811049) (lf 8190993956846249820172) (lf 6912811049) (lf 6912811049)) (node (lf 3522841) (lf 107756837699644) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715618958) (lf 1080956279746527256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327672045637) (lf 10738393120) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023669) (lf 78070023684110) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768329) (lf 107215269789760) (lf 18143619768329) (lf 18143619768329)) (node (lf 1368215) (lf 7084324435803647606824) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 1062957276212330564) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 8707863086577828479002) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550765582) (lf 1135014320159031342) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 1080987067951611956) (lf 8523341883) (lf 8523341883)) (node (lf 12987084341976450596896) (lf 999887084514967560) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304358969537) (lf 13153910852) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11342766243) (lf 1144039662764933220) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768159698950) (lf 4026949640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941739) (lf 8781370831999322030092) (lf 1941739) (lf 1941739)) (node (lf 3440941) (lf 1062971565098647612) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 999920069864292422) (lf 1204357)) (node (lf 101166882300070) (lf 756691608480841758) (lf 101166882300070) (lf 101166882300070)) (node (lf 1679555) (lf 76969840893964) (lf 1679555) (lf 1679555)) (node (lf 139104127590605) (lf 8191237151226128269324) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927837191354310790) (lf 3228009) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751766673) (lf 9150341751067296202780) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443482325) (lf 2023484) (lf 16443482325) (lf 16443482325)) (node (lf 8389566517) (lf 87971265249306) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897410068490) (lf 878304192388087836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 9298059825442386935848) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 120954265763920) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 990879885126238240) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342749213) (lf 954870336271843392) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567457) (lf 9150539933640156676168) (lf 70922862567457) (lf 70922862567457)) (node (lf 7315693667) (lf 130849266171912) (lf 7315693667) (lf 7315693667)) (node (lf 3326211) (lf 130856648556636) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3547567) (lf 1153043558988234832) (lf 1613957)) (node (lf 15906250925) (lf 864786795630952494) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097415308) (lf 806232303759261710) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735783) (lf 8781650055176219508748) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1728659) (lf 3539315) (lf 1728659) (lf 1728659)) (node (lf 417811) (lf 8412616103305648078876) (lf 417811) (lf 417811)) (node (lf 16711950551) (lf 15973376110) (lf 16711950551) (lf 16711950551)) (node (lf 1040503) (lf 792718202181648410) (lf 1040503) (lf 1040503))) (node (node (lf 51131384569883) (lf 1116999920575774750) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 1135039058768003112) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 1071977669606621276) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358756543) (lf 1062937480238071840) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863954589) (lf 1135017070347386952) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119024) (lf 9372062992111659581512) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927751) (lf 130849266335752) (lf 7449927751) (lf 7449927751)) (node (lf 3326221) (lf 990888681219424304) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205152083657170948) (lf 3342667) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040468655) (lf 1135017066924834888) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 98416626106394) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663541484) (lf 96766553096206) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 974871) (lf 9298185919634883772444) (lf 974871) (lf 974871)) (node (lf 1117015867253227672) (lf 4698112051) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615723) (lf 999883785980395546) (lf 8389615723) (lf 8389615723))) (node (node (lf 990879889489084556) (lf 878307491996762156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 95507501207548606221221916) (lf 9150611975841031946284) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843297) (lf 10334978056) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 122057602613296) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8265006124671624773784) (lf 1144031966183538774) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11953940565910645915652) (lf 1135043461646352504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8120770601) (lf 693631312455745548) (lf 8120770601) (lf 8120770601)) (node (lf 3277083) (lf 1071964470836232252) (lf 3277083) (lf 3277083)))) (node (node (node (lf 918828892453732493) (lf 3490135) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35737416622121) (lf 6198817663272125448220) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287650685304900) (lf 882803943993278496) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007219) (lf 882783596988366862) (lf 2007219) (lf 2007219))) (node (node (lf 10330428900450345598984) (lf 16107724944) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 1080958479843557416) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 12013142086) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492541) (lf 10737909792) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521357582479) (lf 1026927929504596020) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575611) (lf 1080973874214535226) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 491528) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224751857) (lf 129755526299716) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11745419427) (lf 1144040762276560998) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 16576462856) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925347) (lf 9395814412) (lf 1925347) (lf 1925347)) (node (lf 3440943) (lf 1062957271447289924) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1062971565098647622) (lf 1335431)) (node (lf 102266259734690) (lf 810740301567524904) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794255) (lf 135799081844748) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167084) (lf 990868890010042380) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97317584773261) (lf 3195245) (lf 97317584773261) (lf 97317584773261)) (node (lf 132504104607913) (lf 9297933718055750565916) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232641372183) (lf 974918) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 720660608143589402) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073901723) (lf 1008913529384468508) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 9298113868637915480104) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 122053777408080) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 882793493264105504) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 53330676293663) (lf 1035935129564659776) (lf 53330676293663) (lf 53330676293663)) (node (lf 96716463925156082222497824) (lf 9371954905720602493000) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564549) (lf 1062957271447273480) (lf 7852564549) (lf 7852564549)) (node (lf 3358983) (lf 140753461313646) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 8707863122861712195676) (lf 1543626759)) (node (lf 1433647) (lf 864793392700719162) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 135799216144398) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 693632412638461966) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295474329) (lf 3424633) (lf 14295474329) (lf 14295474329)) (node (lf 1466515) (lf 8412670146501176623132) (lf 1466515) (lf 1466515)) (node (lf 16711868569) (lf 96761721282608) (lf 16711868569) (lf 16711868569)) (node (lf 2089207) (lf 882790193923850266) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569869) (lf 878307491728326696) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 8486340038001930223660) (lf 33539064438813) (lf 33539064438813)) (node (lf 105784551419033653416149022) (lf 76970511663112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099734106302) (lf 8707854082677108604960) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123705863954577) (lf 963886881576763476) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027619828400288) (lf 1080987070233313366) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 135255434215590) (lf 1071977664975962120) (lf 135255434215590) (lf 135255434215590)) (node (lf 3260687) (lf 8191345257408394657840) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155085) (lf 3260753) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 1135030261064368224) (lf 131404458762415) (lf 131404458762415)) (node (lf 184724396580942) (lf 999883785980239898) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753663525040) (lf 9530114062) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14429659287) (lf 3211649) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 9298275991627431346204) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 16576544828) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 990876586591518746) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022421519) (lf 131954482970668) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 8412616113201252728878) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329681) (lf 999883785980035080) (lf 70925010329681) (lf 70925010329681)) (node (lf 14167680482238421270592) (lf 13153894460) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1335331) (lf 131956429316192) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 84665818103816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 8191048000041778364428) (lf 7449976939) (lf 7449976939)) (node (lf 3440927) (lf 129749620408380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9961593097067773902854) (lf 3277149) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1369129474381430824) (lf 8264852999531353325596) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1745107) (lf 87966299349024) (lf 1745107) (lf 1745107)) (node (lf 2056403) (lf 990869989521670158) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 878287699444989976) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 1080962877890134056) (lf 8120639541) (lf 8120639541)) (node (lf 51133398294557) (lf 135804450734150) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 120957017227296) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606218076311) (lf 1135014320561684532) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 9298194943326812946490) (lf 12819325103) (lf 12819325103)) (node (lf 17248821469) (lf 14764703752) (lf 17248821469) (lf 17248821469)) (node (lf 141303956250849) (lf 14764703814) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15503515783) (lf 1135043458626453624) (lf 15503515783) (lf 15503515783)) (node (lf 5436416069) (lf 120958292295688) (lf 5436416069) (lf 5436416069)) (node (lf 68726792429613) (lf 129751768203276) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211569) (lf 999906875724660804) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1153051255569743942) (lf 1597603)) (node (lf 128655344124066) (lf 1008898685172187176) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925339) (lf 135799081926668) (lf 1925339) (lf 1925339)) (node (lf 9298240007367613317292) (lf 1152998479011299340) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96767761850510) (lf 3342701) (lf 96767761850510) (lf 96767761850510)) (node (lf 8855301943827497320616) (lf 1080966175619760156) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038163) (lf 2023504) (lf 14967038163) (lf 14967038163)) (node (lf 16980549861) (lf 107762474844186) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983818403986) (lf 1135014318951071772) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 8486529186987256873000) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8265136760400524181660) (lf 130853897093200) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023726655) (lf 87966299504672) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 53330676293657) (lf 1144021520621748288) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 9371972920119112007752) (lf 106115691323553) (lf 106115691323553)) (node (lf 134156258156770) (lf 120952453644296) (lf 134156258156770) (lf 134156258156770)) (node (lf 3211529) (lf 1071953475719888944) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 1035933477075992640) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 10335739930) (lf 5302181903) (lf 5302181903)) (node (lf 8855513644349823500462) (lf 7231844330904412749838) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 810733705035399300) (lf 3187075) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 134152768102578) (lf 9371909845535072895004) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711852233) (lf 999895880608145456) (lf 16711852233) (lf 16711852233)) (node (lf 8658034745) (lf 1071941381091983386) (lf 8658034745) (lf 8658034745))) (node (node (lf 121506840682651) (lf 1008913530189774888) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977629) (lf 8486367059599694495788) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862815) (lf 693632409685573640) (lf 140202833862815) (lf 140202833862815)) (node (lf 2105473) (lf 8781650066171335786528) (lf 2105473) (lf 2105473))) (node (node (lf 123705863938193) (lf 131955624009812) (lf 123705863938193) (lf 123705863938193)) (node (lf 1614019) (lf 1135039062526099552) (lf 1614019) (lf 1614019)) (node (lf 6913040457) (lf 639588116927201292) (lf 6913040457) (lf 6913040457)) (node (lf 3375385) (lf 8781650074967428808752) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9887652997285959254020) (lf 3391829) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819226767) (lf 138554572406908) (lf 12819226767) (lf 12819226767)) (node (lf 14430134419) (lf 1112519960179884058) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 130851414065166) (lf 958515) (lf 958515))) (node (node (lf 14429708439) (lf 107212853870620) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 9371846796239801221150) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 107764152582212) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 1153006175592775706) (lf 17114816747) (lf 17114816747))) (node (node (lf 52231030431771) (lf 1008913530592428078) (lf 52231030431771) (lf 52231030431771)) (node (lf 4362592287) (lf 1080966177230372916) (lf 4362592287) (lf 4362592287)) (node (lf 53332555735073) (lf 10737680392) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304359002353) (lf 14898937916) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1368103) (lf 1035953271707844708) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 417800) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13355992209000642732130) (lf 720652910891106316) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3277089) (lf 122052099571772) (lf 3277089) (lf 3277089)))) (node (node (node (lf 96216999387271) (lf 3211615) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783081) (lf 7084306414808068325404) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804037) (lf 1062947929088426016) (lf 14832804037) (lf 14832804037)) (node (lf 9224480056518695862450) (lf 1152999578522927118) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 7379562412976084877352) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 129750358917190) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 140748226822176) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7010483411371519295630) (lf 954870335869190202) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 1080973874617188416) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564941984) (lf 17180917768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482770506747171569856) (lf 17180917830) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 2751782921) (lf 774704907478728732) (lf 2751782921) (lf 2751782921)) (node (lf 1646788) (lf 130853897093128) (lf 1646788) (lf 1646788)) (node (lf 13429788191944845590572) (lf 792710504929165324) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375413) (lf 8191345268403510935620) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p31879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x368c012805b0f5a220c410917f024604dc09590110e323b428bfc353063245f62f6821ea2f73f5c1c68435202e153c43c856b202145e6098805c90f33f5c21a901710f2048c0978ed122ef02b48bac4ed023521e67eb90791c3610e473d84310806141443c887710ea220c45088c1113a1fec42b87dd04ea09e422c8237011a02446d1916d008a06a283cc407080604dc83c51739fb61cb47ec516b880a405c8b58fd4a2e310ac048916f829601aa8b6c4051e4a3c348b5c2250bf945a62a48b8322cf449c32951658f4e225c20285fd1b46386c8b1c02500b5458689a8858a29f10148a7515f8d761adc2a6515d882210348adc6bb0d6e150a8acc2dd0cfa16d2448c891079944f604a913384b2022a7f9c17522793fc6101820b16153fbe7f791330866101c2028ff10aba3fcc80f84271c3e41447ed4ff188663fc47b35153804a012a7f7d14d22a63fba8abcf2520a2377a8a9c433086e10e47f8855f22a545560ba81791d29454e7be840d0822153c39685491caa05d47794ff1884610cc7bb4fefa29a44cc21984370872101c201854f082210347378ff10e5a15240a8817502f23c54760855f1fd610ac70581251fde3f1a3e7c8a10f9d3fbe7058fef08261034114805d0f4a22fc3e4810b0632098410d86410c9608d2403c64b0c810346085810d01a2201c0b351518e5a1522886c895113a22fc44187c90f5a44328a7d14100b54536219914b886a3de28a4c0f9228f121c06050518dea41428a2c0f9090e02b401780c0a0a308a409b83a98bfa414402e43a387460ea41765143856e0ad40105141a0a217f289fc2b7056a00bc0105087804a080c843513d84c2023a89dc7830c6a1dfa89cc261011544ce8998429084a10cc7f584330aba3fca899c425086610d48998feca26f1b1c267513591061fea899c429084a10cc21c854f08221034899872d0a9239bc7f581750abe3c52899c433086e3fc2898c1750a89440e0149102a25f10b40385107805e108c8835073885241ca0b7c16f02e60bb2896c55f08b144ae441889c8a97109c03845478a96105c2a351298832107c2a251278c6618b421050c58d6e0dec86247398d6e1ce23d8c7b1117e1e72892c2d905aa0622891c56f0a45213e427840aa24320cc429511f8052447602d845322371ebc411885a8f4322c43d051199182225a864d0c90575445e34d86c8a22b0dd43b583b486430aac0808320a2270aac19048cd919e2332364c6b5062a1b22888c4df02ba0422887c1bd0765443602c80030211442e3d98833918220ca884d0970799441e23f83d4a20b414c3d2510380b20f2c880c7af104620ea87fc84111621ed2409c87d117e2142400c8cf102507b60f685b68f231e4440082baa1fb034c22d849aa1a7434c15d50fb8d6a1b2285ec6b5217943e6239867ea1ef03e405f50f58d6a0c5485e50f38cee1c4a86fc37f0c7d422e34f90de900f0b4484587d68f2b1e5440342bb85520aea878c6b70dae1cd2877c8c710bd43b635c90caa1d71e4440a831ea1d30c141d750e7905222de45c88b6a1cb1a7c38950e38f2622ea870c6d70e21437e3038710830b120c063418183020b8c0c250dd8526195a86dc7a721b323043ee50bf8d461c4a416c795105903be85f80ee8f8722e43e150d78d6a1a6486582d70d91435635a869d06161b22869d0cd01d5434646387c0914f1efc07547998f32229c33250cf90ce1efa866d0c70f81432e2c285b6a193209c863c8c7100143163718738a1870bcc15481ff20ba0af2404c79910120b42860c0eb20b70b4482d87bea17f1f0c45c8828a17b1a5c36450bb8cf20bb285cc825072d1f161f58bec8f271e4c3e250b785661adc371867e857f0ac415f50b586c642ce369831f85560c7a433c8cf10cd2be636b873695eb15e407c814903a91c66273811a8e2b1c64334871494ff29fc57a833315f142c634f8717215f19d42cf50ad8d421c5a2d3c35d073a1686168905b10490ede2d0866b0b4d0ece1db82d5076542ae16a82e104192e265c48bcf0e8a2f42854c149214f123428f50a582da428e056811aa143052c84fc02d00d51db63b683750e7142760a3909b805601aa1d3c3a707420bb2448c8390ba21e363c68890a13341ec83e9097913242564588834a1270c34107909185c20eba24ec6b30939423e215802b029a01aa820c02d208142363f7908b91722032844c02d084e01b23f8c8a50fe108460f685b88417082c16b8210a10f016c842c27321071e9c46087f6a0cf0fd48335081849e18fa83fc20304e541f61dd8595004e0f323c5c05b0f521e2c41a83cca0f716542fd507980ba141483bc7ab20eb228443b50738bce1082838c5e1084141be1188618a0db13a433f506b847a01e2834c4ed0841016e028805aa0cf00d4025407980a601e2832c24d0115418e1898208a0c30c3c1da505f8932199443488a9918e22a241ec8bf1079417616887ff20b7233c4045059807601e25a2c5af16891d861c086d70ec1415e3d29055917e1ec2829c8bf0f91414644e88830f59413e27c868d0df122264458888a09b0d6c155832b063d412e22d84988ec31adc29f87610e7141262238642a08f1ae40f682eca08b0dec3718326a087112c0475041884e0f5a2ddc1f50b7540fe5e685c1165940f625180d709a52ee635886b317712d561ad835d16a9) (ReplayFast.packedGroup 6 0x22843e487dd0fee207c0858109034209d413c8357063602940f082f3049203b43e187eea35b04c40938dd0a35717f46d151a9880e100c44a91a7917e1f24085826123430c648cdc5ed046a086a8b6c12b221921e643c8ef307161d6c20291a10bfa40448c08bef0fee4596460887490f31ccc0bc9165087210dc3ad815110f2101c2028403233617f48b68ed10716049c8c087f70ff2230445087cb103a1f7c08483570342028c15c80e5029a00ac05f519d8bda19028cdc42b09c215b40a88895112e226c45f88c111421f743fb881f23160e2c13a827903c208048cd81a106a60d5c07382ab06c6200e32c88b90fde092232cc80d10060b4432c82bca3171f2427081510862101c201915504c2462c085919b82464666241851ea3170c648c2c5ed043e007c21051658eb61ccc0a8887904d210c42039165014223043fb91851e4a386c1c5813104ea017411b87ad0116220c00b882122fd461621884050bfa453c44d8ddf1ba222841c58127103e0984045907f802e45fa43cc437080e1014201901d1e4e466c76985fd0716049c8868895112e387445f88c10f921f7408481a1014603940a6802b23091cce21c84370eb610d4218840508061ccc43c8e7d1cf639e473f8e67154e1cb42fe8e77112e226444d88c1116222843fb888d106a21dc5f78e410aea152420d8411083e13b471b812f0a0a141c22784630862101c20290511b86351c83f82370c8a16a483e82031cde17440168d058b1a0f6a5f7c403233921e621b875b0e6610d4218840510f23f547ed8fd71fb2334c66891730bfa2a9c44d8fd3114221dc5f78f0d0aea362c2a48547229e13ac8cc8e0497df10d47ea84030abe1414091812922ee3ae243cc4370eb61ccc21a8431080e101443c8d051b4636846d28bed17de369c8c585750e5a367c2a4854720a213ac69b919981220224046917b808200fc13283a322f5341643c84370eb610d421891991a0a405c80c914f1c32468e048919f84c202328ccc437086a1d6c399919f04d21c548cc80910cae297a83cc8b911a5341621b84350eb61ccc43c919f086215d483c809101120234020803f04c234128bdc6bb03a612dc07e877f05da19bc38b4d059a0a340c1d1814703a141e621b843122ca45ec460872d0f3e15242a3841b0822107c27686bb2346386c808802520f2113c130808f00624696101804aa34710c420284030bfa453c44c889b1c2e374445888a1025e20d443b85070a0a118c2278261011e19140068041219641f41ed8e0aa33f10c463a917b23322a9c80b914f1c31466680f914f1c3d45ee80e914f1c3931d60489171001a022243cc4370eb61ccc21a8431080a100c43c8d631b46462c2fe91991b3d21e63ad843518ea0e2c43c919f22d521e663a917b080a1d6c1c58879234217f243cd0110abe21e28d0c38b233f225c46087f7230146762af918890f31d6c43c9010a33710dc2028403203a404c2fe91998abe04d444d918fa0ea14128bdcc75071610dc3ad8733231e10c4202842b09c245ec810901f0bfa225c46087f704ea08dc8cbc08f003246562f68420a2f710c48bd872d1ef931d621b875b0e6610d42188f291e4a45b47918f270e5a226444d88b1114220d443b8c75232715c42a44c75886210d479184371e4e1cb48bd8f2118ea100c20d8411083e13b474a812f0a0a141c227846304c2023c322800d0082432c83e83db1e2946462708548a31f09a421891830716459446087f704ea08dc8c6c0a10119462e6d08da51b4e2a9e270872d154d460e21a84370862101c2028f291e463c9c8ab872d1e4245ee2708aa78ada15223adcf59044a3dea399c40522f617f421c82690e662a9c733838d087210d473c84371cfa226c4508877112e230446b88530e7e10c420191830ae6462c73b87150aba140422c875b14ae2e1423183e90d7a070c269518b8856052c27085490a3e148c39886a10e21460e39f8e410766027c2b18a43147a15ac38a4aa78e6610148bd85fd1136228443b889711821fdc39f82690862460c6c5838d04ea08dc046809107661fdc134843108060e3413a8237011a023c00a80191ac6158c5538d9f231304d42824aa79ac6158c21a8da10e7e10c42b58aa6a3071ccc202917b0bfa225c46087f70e7e10d4218918301220224046800d046e45c413a8715071a3f547e985730aba295a8c1c40522f617f444b88c110a6460c7868563230f0ff422c5183880a45ec2fe889711821fdc1c69181840609e2553c42b167a018c553871923063c8c0938ece8e6710148bd85fd113a220c3d68439080e1ccc6e18e6700ba414409581231cee305c71b4733880a45ec2fe889d11061eb420387331a6e362c02e90510256048c6cf8d53182f02b438c4733880a45ec2fe889b1142207c44b88c10fee10d421b84312302453c70e8e051c320e3413a8237011e00540068017008200fc8bf81230e66385c09791751ba11cce0918573182e305427085490e660bb407e9185890603028a7c025229d460613480a1011a08dc13a838d072a3c328bdc437087210c480e8e7b1fae0e348c0917b0122022400691712022157443c517b886e407421c8e7b1fae0e34218918122f610d480b873f04d20ecc792856310f228f44c98b3d202201948c1c4e122d146067eb84311c36459446087f704ea08dc0478015002e)) (q (ReplayFast.packedGroup 6 0x5d48a84ecd8dde1bc48084519a0121bd48024515834e06b470b873304d210c42038403087210dc83c8519071604c43ef87ad0f4a1e9c44188bf11821fec3e487dd04ea08dc7208515231a05440bc844f0abe3b348d0810a9c8339ec37a8e769c2f386c37a8e168a33101c20291571e41113e1c581a4835b1ccc0d3844f035a146472090091c2a1bbc806857b0dd2377c7f481491e2b12342934e418dd210d480b86ef203615ec0a48e378906149a70fc21f002e023a28cc6e909c215bc0a48522835b1ccc21181ad0a32402470f8e148a331ccc20284351c32405c28c8fec835b108c2278733080a06b48048e151fd2146601485189c3f3fa46efc0291a8f101428cd1c700b506b62188439086e06b428c8e7b203a05d48cf4519886e10e421184110e66069c2188407080a100c37785191b8639f473f8e6f22a205440b68e370256443483d4a2b81f207320d6cf7b086e10e42b78411034e1ba421886ef0a3239f473f91510e5a06b40da85430a4221e6254877e8a3310c421b81a70dde05d47be8aa71efd113e399844f0a2a385478f87df07161eb444187fb04f2080c6ce45158e6610d47918e1907161f7c3d688830ff645ac13c444f8a2a069c37484e1089e40243778d472019113e28a873304d210c421c84370a32113c73d8f251c3640741c587df0f4e23043ee80a110f2467c2b181510349113e21c8519086e138428a8733034e1ba4218840708021bbc86888791c82370c73e8e7f07161f7c2b68aa70f4e14740a888c108c61f740d2847f089e440c7374879887214642708733034e1ba421888791bbe0e2c3ef87ad0f4e220c46087fb0fba09d411b8a2b0119377e2708e1f1a8f15b45004a2b82a206942a78a018906147243cc4372306377c7948f2722aa21e42b687a5117e462a28ac733080a108c28a8439140114562118733080a14548e58a01a012385478f8fe9238e1f7a28ad0d11eea146420987330862101c20184370a2a39ec70d901d00ba467c3d2815102f222fc76887c904c2042c0458319002e087a28ccd471c8204c46e14515834e1bbc21184110e661ba413485151412146478a8e408a3309a4218838b14020ecc3bd876b0a4228142a1844f094e280a28ac4230e66101c20285151b86472473745158a2a457428c81a70dde10dc211873304d210c42038f1507163df48cf815102fa05ec130808b002a00340208a2b018a03940d087dd11821e9c02e8dee94570ac41768305046a28aa78ac43723063c9c8aa815123523c528e5c733086a3c8c70c90170262101c20284351c323fb48e4c05d238f1eb4441889d20f547168e1900b0882401a8e1c437086a4062868c2690141217e868885e9e2b101483d8f14a383052428f51bf840635ca8dec0e5018146ee276811ca373077410f51518aea45428dbd01720a2403a69bc407080a34dc6d190511b3d46d63968640a153108c85451b3878619fa8b6c13d22da01aa40ec8c1103946c62a98504a35b0c341d751ab880e100c44a889d117e220c3e487ad0212000c02f51798746074a8b6c41102350c7645f87c9063a042a8b5c2031b41452e1c18274a0f3101c202901d1c3a41448094ecf801a44e274ac4630a0d069e0d38f749ac713b40904d5382f2305a6a3cd4702f246b474a812b1bbd351e0918d471bbe45dc8d64d47824604c409b812b1e42305c74a4cfb9142207a399c2250446386a100c8230f5d069e20284390eb61ccc1008e7b1cce17f444e88830f5a226c4508877113222c441a889711821e7c44a88bf0f9210e421a8e790802069c720816d1c6e21e46e18cfb024604bc73b856f09c210ac854851f1cde118c6a383f919ff009c1e54cfb887210d473c816d1c6e10dc73e81510862101c20181090146000c00285ed028e00ac67f8e7719f6351a67fc14709c210ac8478659084206d473f838d122133ee20185070a0a118c22780c117df03940244879880e04ac02e41a7913a220c3d6889b114221dc40f889711821f7421c84351cf205441c58bef1cee13843ef8dc310f2048c0938e37015a00ac32c811f1cfe0c642b18351034e0ae407280be90f310e444d88a110ee2fbc73b889d11061eb43ef8dc3086a39e41c5889711821f740a881a50ac6196473f47df880e45e2100c73302a210d421b8407080608040ba816b20323f548b58ecf112a22fc3e487df22da38623efc431080e100c048831d021604bc847900e863b0c6413085ed043e005c04542018e6605443ad843504023f547eb8f0d02f23ae418e8d8a8e57101c201812522190c7620285fd1136228443b88971182214c3fb87dd086a3f548a78e050e5604a47e986591fb6158c1ca831c8e5710d47ea872b1fa619647ed8563072a0692395c4030abe141232cc4e1085605342b691988403452c39981510eb610140bc8d5310f23bcc1c58201024e3b4476a85fd0ac6225c46087dd0fee214c18ec1a704f2011422c4201871610141008ed11daa17f42b1889b034a0c6e45087de84030e2c20282010bfa225c46087dd034a158c7bf4201871610d421b84070806407c67f8cfb0ac606943ee87e11182220c3e5881d0ff62364085810906ae09d413c875706360c7405281e104021cac83c86589aa71d6c399815102f2358c6a98127235546be3fb8274a35710148d5838b086e10e42038403112a225c44d88bf1182) (ReplayFast.packedGroup 6 0x220c3fd8275046e46340a881791bbe3b6a381c38b087a10fc2198405044a1c0c0a8817918361bbc2fe8895112e226c44e88bf1182228444187c90fee207c3d687df04f209d460e8dd3024e354e0f0843d087e101c201835306ae0aac17983630212029432c4c1b9c52349c6918ddf1dbd1c0e112838b04d210f42198431080a46342a482370e061bbc2fe8897118246ba381c3b3206a18d46d1445d880a3cbc7998de1044a1bbc2fe889d11061eb422e81230256354c74b445d880e01720d6c04f087a10fc21d843304d210c40d68d191a3640ac68e8e8520623cbc2708aa702a205f40bc8edb1bbe3894215845d0e060c9c60d4ddf824e0e2c203840304461f7c3d687a50f4e220c45f88c10ff61f243ee827504f2042408581a103c20d8c05282ff0cb30b448468248835b013c0d6843b086619647c14c1b84c246123adcadd1682064428cc063155106b620282250a3217f444e88830f5a013c21f84330e5606b46e287df1c851cae21d84331c461f7c79641ad809e089420285190bfa227444187ad0e56225c46087f7086609a421881ad154e1c0c0a8817d02f21d6c1c587df04ea306c11b83272335211e20384030fbe374c093810906ae068405182b901ca030a3adcde11d2e04ac8d5472b887a10cc79887df1c4d06b602781ad0eb5146639586e9009e1464219843b0856211c7fb814d1e29211e219843b044a10144238daa94030f6c44b858d0bf5211e1f790988e57013c39586e9087610cc3ad8f828fc312341ed475b89c22802395c225087e10cc211872b1b8a390c3f08e708e57108c112843b086606b47118ff70fc23cb20d6c423044a10f42198431080e10142018401035a37847138e0d154e05440bc8dd3024e0fb42ca907b112a226445f88b10f9220d40848003079906b62118411087a10cc2188f870e5a2a9c2a1815102f2124c1128433080e10142018401035a3c5c761838b02621f7c39587ad0f5e1e942fd8883104622fc3fd88470f9209e408485c10b9a00141f241ad844a377a0d3c0290b2a1e2a027c1ad1fae069c7e884351faa013c7e986ed1fb615c43ad4cd38a0628f68b288528eb728f40d68fd1086e10d47ea8fd7034e013c7e986ed22e63f6c21c8e671fb21d6c6688cd308623b3c04881751e460234044854709d645ea767cfd30872399c21a8fd51e1a157c7678fc7077e109c0168f251e4e2304429912d07d2121c1ea4f27877e1014201889710ea17ec281858d08c60f6a792c12302523ae476ac17922ed3b3e20283f720f61164766c8971182214a51ec1ad1fa2381421b84351faa013c21c8e671fb21d6c51e81751b16009402d87a711821e7c101908707fa012c11b803120852cf611b8274947b38147e98fd7080e10142018f0d0abe04cc02e87ad0f5e220c411889d10b621ec2fd84590a0616341f48463078e3f1c1df802f07b1013e0d68fd10872399c21a8fd5086e3f643ad81a70dd210c402788790ad63c3421584e104d2148c22e8fdb07660e542b18b3d00c628f222ecaa702fa1172027c1ad1fa210d47ea856b009d368e11a8b40809f06b47e88e05086a3f5427084371fb21d6c6688cd31fae069c37484311a8e013c7e34d478846368a027cd8b004a351a026c04f0002013273fc0e503a51f8609887e09c8341ec2ca91089b470efc6d1851c8917122c23c8d369c2f1eac18d81a89b47122c23c8e1690d722e44354d09878617bc2104cf78be217bc33f47e1880e01743d68883113a101483d41ad835a3dd228cc42b09c21452253c017042d06b60d681a7086210e421b84350a3239043f084a71d9a1ba40488175011a0224020803f19ee1bd46808cfd203a342480f4cf782ea33d467b9013202a34261d182650aea1cb43bf81d3062e0bb23f0d00f0dea405a253c1a70a321d6c0d684a702a2342479290110716157c09a844f0fc2368c71bc8830ff64602684c4050dea3c841c58d9f1a12080c1fe827921321fdc7f588c1077e225c2fd858d005a121c1ed4d09880a109c7f583f92131129e0d384390a323904766875b1a12129c79290111b460e2c71b4e7984c2467271bc20307fa09e48b0912c894f1bd480a8d9f086e404c3968cf708621014130808f003201042b8800d0a92151c20f864521960ff484c8feb07ae129c1ed4d0988623b3421b84111a124074683901e9a13104421b84310dea404c80a8d078e5a464a28cc435087206b40d386e9086210ac28c814b0e66471473c8879a2e20244767473389c2448a28cc1ad086a069c28c8733202d1f8e2bb85228e6710d4377901b08561ba40a685771c6d15b641187e28a3306b421584370872069c374843109c2146473d8e7d0dde39fc2b68aa70e5a148c28e8543028a037c0bf837310f1146621b81ad034e1ba4399817d02f214643778f7a8a33138421582690862146422e83b31e52341c6848ed50716049c0a685251222123c23d8e179a6e108222ec4e10ada1cb428e85430d76117425484810efe0eb416982d71a6e10841e185b704c2191269bc5eb0bd219fa399c1a70dd206b421b87330dde40742708d368e6713843998d37885610c413091968e6710dc28cc4e1085640842b68515829a148a0d6c1a70e6606b470b8519087210dc21a85151c8241e479381751a6e009402d87a711821e7c2188261011e00c41fe91a49e4f101c20291b69e47))) (q (q (ReplayFast.packedGroup 6 0x344091851503fa34e40958c171aa9145628a9023026e388a28ac1230a2a388409791771ba51456091812b026e28020fec12303fa388c0958c171db107f63818431154e14540fe4703824638940958c171db5145644e86ef229e37c21d4c8230ff907f60918e2902561452068c04f0866211c44e843b080e10140688d391b5636b40fe90511b5107f62188407080a2a9c6d886ef0751034602780d103fa10cc423889d0862101c3818e2500ba1eb444187fb104209d411b808f002e2cf48bf4703809e03440fe8433108e227421884050e0610cc44e8b3c83fb10cc44e843b080e07f4711805d1c6e1eb20fec433108e10c45538f8508662274218840503fa1c0e2fe88971136230445087f7103e09d411b907f011d07f621986ef1f1103460d6804f0866211c44e8407080a200c0688d391b5241446d640d1809e06b44238433113a200c21d8407080a1c0c02781ad108e10cc44e843110060e141c4838d0706062c21f843b080e100c59e88351a3234747129033004a3c8c02e84ed0f4a1e9c76d88bf11821f643e4879f01a207f48334835835a013c2198431080a100c2fe88971132226c46088b111421e7c446883510ee453c710850708c638a42ba872d1e46106c20884eb18361c5c34f820307ea41f48338e0d00460f6a60dc77f0d7a080c1fa907d20ce174c70680231a092cf6219840718361bd459e8e24983710cc2038e21167b009402e87a711821e7c28c4803871a10ec2198431100636ac5538db0913b08947c24803870a0e241c68383087610cc203889d1c4640ac817914f004a15ec02e832f0f4a1e9c45f88c10f921e7c4018ed9027e305a401c4330876345c6898035031610fc20384031005227601a838507120e340c5843f087610cc2188407080610042b784e1154e457c8198e291a4e348c692914f004a0174374832f0f5e1e943d38d47104622fc4608ffd10761f243cf83ef0796012c23181fd0a42034409f8ede908f10cc21e8f86900703440fe804701ca05240e742f38ad646620d6c04f035a0bca28cc20320cd0bce2198f5a835b013c21e843f087610cc2188405080606b428c8803204640b48158e831e5a1bd409a8225071617f444a8897113622fc46088a10f921f743fb881f10ee0d5c1a985070572118c3ec815117e60bca401c04f100610cc7c248038a3206b4027843d087e10cc2028403044a22741c5884710063a0474386f5026a17f444a889b117e22843e4881f10ee0d5c1a985070a0a0ae423185611d121cb459e8bf38056050405680c6967b0c6421e843f08663a1c61b81510862101c2018e390212028c01585ed018a33fc06a837d02fd200e423843302f2200c09381351dad200e423817902a208942198405167a306c2fe8895112e226c45f88c111421f243ee87f7103e0bce1c5835706a610f421f843304ea09e40d082f317e6354c6aa42f385e60d8c0f082a901ce200a60dc38b044a10c420384030dde1bd48148ed70e5a343c08587c9117e1fd460d4d0f9a220c6413085ed19fd306e13c82031b512cf61c58225087a10cc20384050806409c76e86f50bfa225444b889b117e230445087c90fba207c43b810906ae141c01580a30572118c06280e50341211e1c58225087a10fc2198431080a100c60d8847186e3a0474386f50bfa225c44d88c111421fdc40f887706a6141418c854f0ac23a243968549083e2cf467fc645043e07740ed85b69837048c0938135140345dc76b484788620e2c112843d086610147c38847086610f47c386ef0dea40a42b884330dea36a43779029044a10141fa90991fea00b450048478bfa226c450881f108d2806396838b044a10cc21884050a92106c208820307ea09e484c87f71fea23042438a00913b013c2198ef4908f0d4c3ecc3190e5709842f68e1e8a3306b4027843b0866101c20285190e07408c7119051205514660d6804f087e10cc20384050a32371474090511d0914660278433087e06b428c838b087a09a42188c1b009e10cc0d6843f0a321cac1c5843d080a100c112870302a205e40a787d90dea17f444a88971136227445f88c11142220c3e487dd103e21dc3d68e95108d1f666878d0b1c42377c76b4703809e10cc21e81ad0e0609a4218826123191d6e44587d88e5704c409a8e208e07101c202902720a2389a28cc407080a3cbc79590511bc106b6027843b08663e0c2b581ac8a2b305c76f445d824e374a0d6c04f087e10ec2198269035a0ecc22e842b0a2a3a0c72184e10716146409181270a46147c71c86a1015a1c4436e811e8a3310ec219843f1d06138421e8e87085610c42f6814d1222108228ac43b08663e0c2198f8509c211742158269076610cc218840508020894381838b0a2a17f444b8899118222c43fb88350eb605e428c8123024e147c231848d1d861cac6aa47df87de0f2a28cc38b085609a421885190ca6053455589110a3e108435085eb0e21146628c8a408eb709a459e8549011a023c00c916922ce1d6a28cc5191681145621586e90a291c0e1128433080a3ccc377838d0bfa225c46087f70e051cae1f78cfe8e0746046b2445d887e10cc202870308ba37147428e431d12089c37791410fbd1c0e21d8433080a388c817902b044e1bbc8a0872a88bb10f421f843304d210c4270845d07161c0c60dcd191a3a389411187df0f5a) (ReplayFast.packedGroup 6 0x151c2d4849307cd3f8e20b8fe1849a02327efc4d902153f762c9880c9fb70eac32582a49fab00bc1ed4fd18bfa3f2620485049e5304ec46c4f2780220862791d05309b23c8c0844f258d520afa791c0090f793c562d783e29e1f009402c4f0d884600bc3f04ecf849a0a9273cc03300ed3636113916281ef096404640f181e203dc1764d19812a0964225808c9a2f00cc03c4cd788320862553c4231e29236605680c0919f016c0008078918f08f476148c582ba222c460c00500ed22fe00d80be917300cc3d2905500f122c6225872a91230eec44847d98ce21f62457c05122051e2e014878a915b1aec81e48ab88663632452c4331a31224e2198d16834f0eec0d3488f8d6643f2445c05522210f2e1dd83ca879f0eec1e743c987760f221e6c3bb07991266359849891071acc82546c18d5a1b0224dc6b309351ca635787288e4b1abc39247278d5e1c9a1f3c3bd07cd043e02a810e820f0154083410d80aa0432085c05502150f7e1de83de87cb0ef41f243e3877a0f8a084c055021101ee029807a857b0aa415e407580a601d203bc05300ed0f861de83e080b3014402c405d80a2017202fc05100bd21de09d887690c3218466b487d889639e2430c433238520be2238aa68f8f20bc3e3480d917220323cdc8b90f351e1e45c8786904722e4430478f90461e3a3e8c8230fa11eee41187ba8fcb23043f2400b9182002a437c88b10dd218e44588628fa7222c3e947e9914a1fa22efc8c70bbd02a646380a8909b231c4624815918e20520ecc8cf03b100f6467803c8fd7233c3f547d5919e1f52425c88311b1208644188208f1322c43c448499162223a420c8b110811ef645f87bc8f0b22fc3c2480f917e21f2332c8af0cc920364558664901722b433245df9126177a205c84d08151f96425840a8f7b212420542d1901e0b423cdc80d05a11e5e40582d083b31f940ec40a98f7a02a201ec79700791e1e3cd803c80171e1c005478f8f1e002a3c4c78900151e163c2800a9b470eec1fd8595004e368a761c43f00a641620f6c6b903d92be635b8af88edb1adc3b642118d72084275ec3fb20f91cd635b87348e7b1adc39e47378d6e1cda230c3c108c10f561df83d48e771adc39d45b78d7216da2ddc6b90b7516ce35c85b28b6b1ae42da45b98d7216e22c5c3c30b150f4e1df83d287b70efc1ed43d9877e0f621ebc3bf07ad128e35d84a284c7112c13146738ce6456275dc76f21e92ee63568bb89d330efc82048a188c6147a440c8a11101085600d8215023d3a5e419879e9d2b15e47444cff89ca33fa744c423214d3a1604a857915ea03e424183a5039a05bc020825101163a0e20684170a3d39c612882ec9147220c45147e1877e1f82734c44909c215bc8984e378896382612c863e9c0f112c8994de38dba08726efc0530f3e1ecc024807701ca05440e64d8d80a236326edc097085645ba6eac6e90b1a18026e7c423012e42826e5c2d1101a22e43f782449b8b111c270856f0a89368e1e690970bf534761f580291a3a11526c6c0251b191e8e41187a29b1b347468b4d53884642826a3c3bf220d1c6609f87189a4b193c5264d1d90a61e9c02c4d1987e2115268bc3f308a934462f6824f0431343e37a85049a0b00d48a948a985a21994454880a84c70104131808a99ff138c33f4cd7a38a10ec21e902c88bb335c098845c99af37840958e9690230b4441788108f9723043e54cd58bde46e261bc2ed0082096c0474875a1b221d260dcc1b1bb6373c0948e089837306c09281331d79306e787812d1d212cf63cf87a791821e9a515c7a711821e7c44e4a018782108244ec0250a31226e1599044912f264c4cf87471335223600a808890f321e4715812f1bad21e609581371dc121de0b58c16908f1bd42fe4835a10609d240fc25f05d90c9e1598379064d200e1b983ad05b2060a3fdc7fb0262049c09a8dd48ffb098482147fb8ff604dc0978dca8ff7378c0958e988fbf1bd452147d98cea17ac2db86448f93018c47347af8ac21412381c2b3064d101e13085ed043110061c58274849322cc46787eb049106b61c5918081a317c433f404f809e10f421f843b086610c40d680d11cd23f7c7f08fe302ea101c3818123086610fc734843b1fbe05d46c68227004a453c02d86e90f5e208c41d84011fba04b48bb8eba880310cc218843b1fbe363421e8fe319ae3354200856f09c2351c2908fc908c61f7a203c04f0866034421881ad087e39a421d8fdf02ea10f47f18fe1080e1c0e8d18e06880f10cc6c68035080e089c012805d0f4e23043cf83f523490c762b784e12331034602780d1063914560a38a2a863b10cc21f8e5681a306b4027843d087610cc21880d1063a14540ba816b205a3b6443c812f20451456218804f086606b4068809118ea10f418e8089001a00548b6919f204e04bc76e431d835a0344048804f087a10ec2198431080e1014201851502a205d40b5902d20563b6443c889d20461bd42fe831d112914560d680d10122013c21e8433086202341308431012202240468237007e010463a8405080640c468f8d21204e089437a85fd112e226c46088a10fee21dc282854f04be0bb48a580fd03a503460d6804f087610cc42380d102a205d40b58ed9113a388c0958269080e100c02e91a70f4907f62f6821a81a3013c423843b0866)) (q (ReplayFast.packedGroup 6 0x111c2104e859d0a35ba963cf1500020162742ce851eb14b16324844b0c7d4b0e21b8454a583006c00880c09d0b3a147a25247877a491a945c7bb1d853a167ad83ff1d0a00b4116854b2112025c0498035086605044498eef1ca24a2c74e52bb845a00b40a6854a9d0b0ffc1f48f5b1d0a4aea95fc55108a14ade2d792b6a57309342f6844b227a3464210801702d64ae2824c72d20914aee2198f5d1bd64aec94b812d02463bbc8a28e9ca29302b48a44e8587fe3a147ad52bd806a45fc78a52bb915637aa95cc6e522f94ade2e891f78f1a2112742ce851bd622ac09281231d3a139c05691f6a2ff49e44494e85806a10cc6f58eef191a323c45588930246214474a905509ce13847428e9d1ebe45fc72852b58aba114293dc57724f54ace01d8076a5631754374861aa55f1ef444a85fca55b1e848de523da47a428a955c035004e0eec3cf883f10a601241f0845301ce15640cd8059115e1ea48fa90950d220f32954c09502ea074a953c41f0c314a9609f92a389ce147a950c41f0a3d4a7e015814d00e14a76239848123894a6e27692998282428a94bd295223649f294ac025252704cc02c52918f46114a886c44722191e76883879ca14b04ec85245e38c3e186436c85e2a51f1e243d4528d889205d4044528b82a64a268838850a50f157c0a984392502114a3ddc7bb10b54a163de8850a507025c84e528190a2415473c527f82a601da93ec55f08a5491e78a85d7248d1e8e3d1885a815302a43cb5269a4d20f8a93dc70b0a3949e64208854a4ef446c02c527588921512939c85908a949c601288a524df446c02d526d89b21f92935c1751a3112160ba8484a4d31704833526784e601ec3fad0550fe9499682a9248a4c713b40c3526190660f2a92fc5e10c81442e013843f07de39e488583cc8107105c04190a2a0ff00b483f525d8d4e0afa8dbc5ed236d03ee07d80c0a4b708dc31f52598dd2187292bc6dd0e05495607280c4a4a7121c0625177885a45da926c093045a4932928c7a30095493e0bd8088a49b0934036808b0826005c10c45f189d617c2925c4eb09d248da924c03b087e01da923c841081546f601383cb237a01222fac5f50a0946f623191bca1f3061c16c80d51e49123e24790f885e713840a682f2a0ff02b483f8bf2a44b05049125245847a01ea835c44520d5490e11e8ec324831ed44208f14a47f1b8c1bd8736a47b0de408f522da45a01c291dc23300d948e627884ef246f16642cd867e81ef024c07b52358f3a20f478a514ba296479c919c7bb10f517c62f88420a463054403d522f91461ee2916c22d013d48ae21f922982a639e2913c02d244b109c911c22d00e14886116806ca43f15ac28e521d8852186290dc151214548662eb85faa42f1a7c2cf521589c241ca909c4410f7939c60448e710115484649c85cb1359483e270856b0a3d207e12d881ea41b05ec0be82ec9ce30df4738520b88c6452e2aa914aa413050c903c0ad023d48163cf92038f4e3c3a900d0951d7947fe05191bca3fb055426f8108a3f700fc02082eca3f3471421051f7890600bc74484c5018147d622d849908da43bc434509f805e109484f51f389b2054c3e78108a3e334dc83451ef81f603cc17651ed81d2204443851eb834647a618d87b691b3050c46c51e78886056c03b51e5893e11828f1c03b087e054c092905780ee415c02c51e188521c342478524a3bf178483451a3a34619fa8eec0330091476e014859523b3440402c50fd8b1a43f28ebc5ed20d1474e21691d2a3ab024484e51d3846201c28e8c1dd0b15473e1258218a39b110c0ae807aa39702fc35480c0a3931b741935139889644e28e3c483018544f6225913c87bf10f42d783dea20344041e651c58bca178e2f1867e9e4b02fc79280c0a2f71784110917b0c361a7c68891c383ba168a8dcc3e3046e16a431f4a8f8b922a3a8dbc261043d21fe3f2887ea35f0efc2128420a3571c2c32a51a98886345a8a3c02f228d469e1178618a34b110c8bf51a3815e118287fc09b04162872064c3e321fe3b0a061c0c9001e030a8d0d163167a454a8ccc5e7045e08628cbc4250b32166c1e88cff0a4a1814210519389de19fa500c70d0e0a33fc500867ea31705ac80f5183a30622728c0d18100b1460e59e9162a3031ea43d08048a2ff057403b517b8442179c30c5177846201b28b9c7b30f4e01728b7c09722d708cc84447838f061e0436b873ca2d30dec371873c9e2b10f478a51678b0a16d28b0c40d0832186250ac20b1429457e044803f05d9456624383daa2af17843248618a04311148104e9784060fec0258e970795455636e861c945728ac02c44858892152223ac475090a19fa8a8c4d90219452e26b8502a267080402c437786ee1c0a898c4250b36187435083daa24720fc3d38058a22320f43ce510d8e5a150a372c6e5064d442606c80dd0041441e82a80768f9f1f3c3db8076a20715e429150fd8dd217fa86cc6ed0c0143463d990cb90663af2853c097045a42840088068a14308b46885069888e41a284fc48707a942662c6846307b5425e37685fc9cff0e0c73f508d87d2351a841ce97079941fe060907b8d4e41e618482bea08b025c8225059845a01a2825c427213d41161169088a083051c034503d87560742810c03320d5407e09d90a2a02b15cc2a250138c8a) (q (ReplayFast.packedGroup 6 0x1727e6d28b114938467e682231c214f1e21c803304064f1a9f8c0a5019a04229f7c14121354d3682a934ca6db110c9b653ed8fea09ca9f5d05510a24fa61fe8454a7cf157c22b53e5883a19129f1c5770cad4f061c693c0a79300d41f993c9112531d62248c7485e710ac1794c7582ea31d29f0c5bd144d4f7e00191fca7bb17b4322462b8c5601e29edca3d0a094e3e68b81e1006601dc0128049019a0da49c753d9883a00829ebd28508a1335e1168cd6806f00dc0ab80768f3b1e7402453d581ca073a9e9c50f018d4f46552829b140518ae3dc88a30c5534262d985b90cea335468482e109da1c0a9e7c5850b654f361fe93cb887200cc22a93c98f46012a9e3c3fd22a711543d19152a78b0fcc44987a31a094f0e26c8153021548d601a83f5246a419a9e0c6f106a54efe09a844e9a0f111c68353bda0ee01729ddc551277310d422b53b788aa3fbc22c53b5886e10d480152ab88664aaa953c411254d4ece37a85d722814ec6155836510214c7e0ac8e78a4d3009c429885110aa20cc41e87a124d20f32984c43708ad493621f9308a3730fdc99a931e9e4f00ec82a883d237201e266bc093049a3c9c036800d0022335c0454f27849a10342098f2724994ebe1c58278a75b13640948108a75704d42aa84d71a1d4ea6098805ea74f009c1fc83caa62f00a41e55309907a415401d930900ee124c98b46038852107c3018524a74b00d41f153a38dd217e29d0c22700b549ee2cc859b19fe1472450c123114128ae012813314550e8e04481d3007e01041d15133a0ba4b8a43dc505226621ea32ec0b108c111c6214927a88d711c432e846aa73f0bd4075539d81a6220a9cdc4f90d1a11c2392c6cd0e494e6617b86c0a72f00949c4430b8d3a0c2c15f5395884e0f52951c1452545231646287a4a72705e409051ad852a46b29c8c3f9006610e43d287a920aa1e8403c807700964d5c066836903c24e3e17f90c0a71b04ac462538b805a0f6a9c4c03308724a469488048a70f22b4265538580360044062538388b611b29c0c85708a54dfe1428218a6fb00cc21c8e790f624d5a2c0c58111514dee09292f6a3eb034c8fa4a0b861e0ec2503ca0b140e172c4fe537987f2114a9bbc42307b54dd614783b2a6e710fc984537187ee11529b7c43908a54db60ae8e7894a7108c1e94a51948e29441e38a52a6d71a1c36053698a1e1a8438753678a7e0e0439d53659ca6165472e53638d5a0c0c066879aa6c300cc3ce804a830b0ac415b8184a6bf14b48fa535d8fe220aa9adc89b0c894d660a4848d005e031a9abc3f9004e01229aac02900b54d4e21c8078a6a30fdc1fe8beaa69f30cc0198be080c303e4030534d90a21152462d05320aa110c462534b8f4e4cfe4298454a63f16541fb83cca573191c9664061829201828ecc3f70e5700a48ec40db81b60082030c4e509ce105c030826126964ae4395870b265e1b9499f931ea697107c20b86b90d6e19129a4c2291e894d1e7a882231ec14cfe38486a50a4101d60198074a63b0df41bc917c8a1b1b3497286f9109a23420c4c48119fd018627084e70a1a107c20d84830a421c2c38486e5263a4cfc0c482df05d6037406c8cff263e07741278021043a133c3b8806103a94d163ca8664a68714ac4415341919a221299fc2e506fa4c7a99ec43900f54ce699c933b1b260fb46ce533b87f60fd47f4533987ee0fc41fe8d90a66f10e422a5335a2421152999c2031af54cc611382251bd54cbe20f84110c8e1852568c5c515a14cb62198454a6571ae435b863aa65300cc025532782560172992c3fd00664b3a74bc0271d2d1e2e1dd878aa4e709d4027913524e54b461fc92d08a1b143499053238b2a3242990c4830a414c7e8be8cd5056a33fa286c1cf09ce139497483ab039a107c20b870b0a1a1c243b887630eea18ec26786b909c6138420f841b09460b7c07080db19fe077410e802100c3018411a531d8d76139c27080df03121b9416d837d19aa33fa95cc4e509ce104420d841704c24ae439586e5233645f400891708e57073c974872aa637175c21b87bca20f00cc88387a4a6330fa42c683d8900f1cb4403531782a2151298ac8c102114c4e3d487a7212a214c1e5845308c6153c290452780760f8a290c5210822149a988c125044e0172987c323064a1cda97ec7a720aa4bf402c530d80524a4a985c71d0a7145068a0805ea61300ec1f0530784624c162f3821ca60710b484d5301a236115a97fc3eb24f94bf60008076a5f700d41f052f9825a4bde0148058a18f1944504461f857a433407646178c2e104c30f45bb8c6216ea36dc1e90411126606782f501d61efc3e08867218e126432e82ba83df00848a181ef05d91b6636c86db08414bd61b58726a5e709940b9808ca5e30fac22952ef877e108c21052ed8856052c28f52eb87760fe43c552e986de1c0a973c1c107614b963668726a5c71a3417d92e186820aea57cc75f06fe18d457c50e38d0e03ac87186c0a5bf1d1496ec36107354b6e317873aa5b30d7c1cd52d7819a03aa5d1c111064d2c265d18b0d161216f45834ba39746172c2e28b9897472e8c2e08b9c8a6b10d422888130a694b561af92d38e9e0bf436090e7a1ce0e6a968cebd1b464254202885508a94b3e21c84550f7601e2966c5e10c354b2e36b8738a363135c8d852c989c2) (ReplayFast.packedGroup 6 0x30ea823cc4325f232f2703c5e70c3934ce208841f0c3933663d38cbf10a64eea3ebc083021e4a9c30b86e9243a1f5c160803d1972314c7ad47d78fae4be463d8c5323163112629c2ab055200a46294c7ba316310a01ec2ab055200a4160803d18d631b4629c223026e45b23ebc2ab055200a466c8cbd0446016c3d6882106aa04ac8c58c52858300a466c8cbd18f605a6111943f19f6016a01ed30d0266157c01e87ab07f24a5c83a84030a0900f697c82cd05820b2c16483bb00a24c34099855f0f561e9c947831b20ea214c28292ff09ae1e1c01e87d70f7e05a407681a28107020ca254d13a602016260bc44902ea02325edc449011d1b960568120864f19a433a85a2854305bc8af40dd84b2112c2f092c51c0e190415082a3011a03741c0830d208d0c4e35d80df05d9020e2f3824d0436086400b8083011610c42068c9b182e16348aa832681070c4c32485e7049a086400f8017005202546318d130dca020c02c87a710a62f6a041c12328c604c40414d13855e0aac014812500b21e943d3905310a6041c8fe8151011e112469994511a250c4e2f3824d0432076c18982a105460c341064313812a318c2f3824d0432077400b821b05520f14189829f28ce168c334869f0d4e186c206842928c9519e15486190c2e103421486dd28065192189c5e7049a08640ed81dd0022005c00d821b078a0834183831328ce168c35280c4a8cf0aa430c8617081a10a436e9465811e518c5d18a98810741cc0418c44a8c704c40998cd8a8c31a7c2d1432780a2093410d8087064e05ac6458c9318c604c468e4c178052305ca2fc029114a0fac3c4545d826e1caaa2dc3cd22424afaa25c10f18614ff6a288c4c8dcb105c37253b384524eca30fc2f50c3d47ce09491f29e47015479148cf8872233a077c19301dd4bfe21992fea1c70c0c87152d785ea4b5a96ac68325a94af61fe92bca0ff41fc8e853f9886e4ad2828c05120a14f0e09493c2a75300949d4532784524c9a9a4c22726914cee1fe933a80c315ec03052e7860a4b9a962c2592589076615681d88c870dcc321406b812201aa9cac36127f9149e21f8526a7170d9c9fc52f388964bca8f2c4e923c903de22580f6a53f10ac94f521b805a4e528e8c427271517be2f791d0a20b106430d4ced87da0f3260bcced07ee2f9e3c4845497b732b4a288c9a8f9b0fb478a4789a2420f32087c7cd1926043c01483bb00a60abc156803b087e1e2494787b5024601dc0a88c1718751f365ed8ca0863b048c90d410f80520eec02982af05560ab4a25812b063a33740ae84df021e1f343c4803317cd0c765ed944b025633642148123063a4412a25c0530776512c94752b38ade0aac90a8549113605244875105855e0aaca2c92b302a64bdc8828106a5674acc63b5459824a04ac63652b3a5660abc15592f70f4a414c083815318e14ace156802900a60eec157803b001620fc3c487b50f0a2144418843f17b60b3432f83eb25660f2c9b7935f07c1515e21c91b8a8ab0fdc1e691212585514e2f3861aa8a30fdc9614813902614e2a27c7a710a64f9a985c553261551360969150a87f088ca1f53178d4e16725fcd33507952f6e64d931725f22f6c5fc8bd6a62f10e401483bb00a60abc15680330f0a4a3c4188851262d2f6e64d843900520eec02982af055a512c3c2928f106221440998bdb262f4e9c27d937897f3326c1dd8053214a513409b928f25ee00cc3d38bf910a64c5aa26cc9b0052512c85283bb00a60abc156878510a22f9c66e83f9257d4be609692f9220a4542a25c03317bd454615782ab22a14a3e15782ad00524a3c97b50dfa1be18eaa24c56f0a3d511e2ae8456a62f0fdc95f48a1a62e228497b5445829214823c7c4390776014c15782ad00660fe401384550f1e216a2a5c02d0a95510e0a18c16a8831eb48b1543f85560aa4098838b069d50f621983f32749487e270921ea48700ec921543ba7ce446c94554398b5e2242a1bc11b082e02226efc0331bbd50d60598020a867142c21052bf886a4afa90ec5e72439504e21a9412a86300cc8f3542f89ae1412a16c79911861be28d9c3c1236550ae11381a6a4a30fec10192511d7950a6215814d005602b42738bf301821494a13c6a320f146f60a080ad2379496628285d524b150960498e06a847050476a5421804a227459e93a0a83f0ef426b843b0f79507629f8738a8370fd49235159805e4562852c4ed21495066273813f1d294e06281843520ea4e02a0bc5e704314a0621c928124f94a8e21592a28dcb086c0478117822e1b92a0ac2210431504e2ac8452a82300b423f9394a81f10e493e540d888601da928d2511075484e26b92129c830eec720540b87e23c52a04c3f51e291c0e3ec87028c8706cc505463d8c86106431e4f11815a046231cc4a10a8918de31b863908413a46748815d1e21306e34982ba8ff71fec60d540786064daa077c0cd05f603bc96c5405819e03aaa01c30528031a8c15f53998d124e629ffc37f0e754ff63a293fb8d9a1ca2883d1071e1d18ae222862aa5a71a0c96953f98daa1ca2902c02500664814025524d87ea49329fbc37307613c9e21f8f26a2db017c1aa8cfb99f61eaa475c8eb004101ae0b5813d22da01ac00a840d0111490601d9240a7eb1a6436447f580f61fd413a53f3871a1bc43ab528b8266))))) (q (q (q (ReplayFast.packedGroup 6 0x682959cd751f0a3af441c91351eb608940d652af8bae10f43f2505f88ce119482f52558ef60eca8ecc6f51b41440e1ba873a88ef11dc8ec4e07997e381c88150cb90a644b2703d2552196381c934528f846e18f2934d15f08663d2292ace071ad9432e7a88e079c0e432c8828ef2a49f10d48dc51d9815e4792865ce0723b2432c449912d1eed432e70391d92196493c8968f8ca3b3381c8ec929f04424b428ecce0723b2224c7bd51d990a6216c419856d274e118ca148ea91ec247641798f90a49f1ccc7bd5209844a4eba903c1991519062624185770312147a8ecc5591d7d46ae09381a89c0f381c6af4f3980aa3ce2703cd7b2356214c8b291191c0e35dc2af8fd11add381e8d5885b0ada0bcc2418d79285215646a781551c0e35ba8d5c455086635ca8d3c2250dea175c2fe4fd1844a1bd409a8fd0a3270504903516d804e10cc8dc51039bee34d488191551bf1440e65f8d350142112c130808b1bde00c4881515f804e46e28aac027086e46e2865d0cb10a54416219803520ed0d4602a8350a207224c2199268a0ef49a444950738346028c92a504788961adc35c903b84c24f727a0c71b0c893ce626c931a9e470adc15880c49e2710dc219901c88031cb42b88780822b089420040d98116105420c84490042087c04380d902293afe0aa8e069ce315043bf4e07824e113a423c225108d22362248179111a0482699c4d91a6536862eb92ae999f333c3004d338252140a685c483285133ee1ca855b034933769f38f2310a1336627385248a6f055426f8536999f09e488c87f6999720543cb4cc5815a05040604145828a139c08e434f80aa0d3a372c4ed0dc932fe1fb8cb8822b0de408a818299730fb41fd8d9c90eb04d42aa93ab10ea113a0c4c1890e1233fa0c4c5230312148265bc131034932d62739208994b158464dc38f0349320609881371e5531f6372814e98f741dc02f403f807e493a638c4d9025a1412636c3ff11d131ae208841f0c3531860208e7098b705ac08e4c5798ae04ac09b8ee498af3afc0968fe48c0710a430b86030c39314e78981371e71311626c84d71aad310e21984351b41037604a8259182e4bcc2f0844b0c92190406e82a30cf20eac39c4c31a4de11520bdc5e7234d038e29f8541099d02ae01f817b094202ac07980e297af15442ae8f40919310a430a841f0a39230e20691048f1310dc2284787887a4bea399c4330def00d493446638c9a112412c85e1236913c63c4941286a310d41a7c4df0f790b3626f815502150b262f3824d043505a6282850908060f1c229410f856e0acc08f41078ab2158c81d403d821e00f4618408387d6115201ec4f1193600f4110802900b61eb441087870106322c38586e905560aa4a1f88c906a20e3443b8c80810700f4110802900b60abc3d290530f5a20843c3842909ea043c16686630592197c15582a90be6020c0c5873319160d541a7838d0dee230c3ea8169020e30ea086c3eb2659041e086810709be059a0b4c13f02d11cce0418029007a088402d87870852048c3998c8b025605a462b843526260fe45eb47d78bce18523c3c4f1007a088415582a90052016c3d688210f0e1f5c6858f5b25f2314c09b8c4d0de20d3c07c816b0276348c1c18c398afa073a3ebd155007a3284110802900b61e9c4298bdf07f24afc8528ca48f0f13c4041c03d044200a402d87ad1042020a278cc83045e00f20b4c4e7220500f6087803d1861020e645943f18c500f664d8169007a163404187d70b1a32d43c38cbd07ee5172165c4f1232505a601e8083005205a42c6808305961f5e1fb8029079a20ec100805b0446322a165c58d196a31ac09891d8807b020c01e82cb0f0e10a401487d71916088c02d87ad1042381c464c22305560aa4374870b06aa0d44095838d18c10dde10e837704311f5e041803d05961f5c09f84e702d6046c00e84290bce41cc30e844b23551e1e15782ab005232d43c38c43025601643d29053020e04340a884d509be32fc22492b28f0f03fc2738c7a859700f40418029059605a665c8f5b02d231da165c4f50106043c16682af0cc60b2c32f82ab055a0aa42f980290776014462d8c6d188a088c02d87ad0f4a1e9c41090530f0a214ca1f8c3928b204341a7835508060e3437b84551a3a23241fc8786988b0abc155802900a23114a2c80590f4a414c08684031a3a333a636c08318b600a40a18ed51916088c02d87ad0f4e2084429943f18fa10d422a83eb18e1316e15782ab0052014465a8c6b026201643d2905318b6310c08684031a3a32da62dcc6b005201643d38853058232fc457c17928850b062ac93b8807b020c01e82c119723d6c6858c5325f21ba46268d3323150b0601e87d7010600a41608ca125f222bc622822318a6016c37887a718c2214c32393fd18b522be8c58411083e18743748c5319150b060148cb5197a411c09b90a519b2016201ec083058200f465c8f5b18ee4c3467d943e807b020c16092f90fae043c01e8cc518da1eb441088af188a50fc61c48af8fae31b43d3885327760eec3d5831b0106331437485e70c3a1044665812319ba13e41fb88ae99bb0fdc22c4ccb815a3b5408d8c7d19ba05442af93be98db00a402d8059261a0d346364cc5996a31ac378930d19961e9c3238853198a10dc9f35121a24211628aacca125f2) (ReplayFast.packedGroup 6 0x3c92123c269051a0a4458384dd16f908461e2878b19920ffc14e8c4300e6062c13485f3076e16547cb8b5707562df41ae84dd160e08445cc81e5048e1fac412839d05e20bf45b1830b173913761ae81e105f2091c9ae839c853b0a7401484dc8f7b0acc15a821e8b5704dc0958ed689bb175c720429d853a33243c58095182e00a47be8f93087646e47c3429d8f1602546648c1710c2310c1108229078a0ffc2eb85f3005201441dd83b70b2a0f347af8b9b107220c4327912b11461e3490984dd0f7a0eac7e18f1309b60a740fd8891103e174c2d58c930d0650b2664c24d0f15310e6218cc91fae310e1fb8fc10f160254014926f04b2305c621859525d549be2f983c5076e1cfc327859524d30ffc5cd4fc184421cfc3c580950be60f141ff8fc11499310e6218c309f833f043275261812a305c12a857302ea519c9468041089203c415083a525513c961d281b31e49493e04a91d9849a305a8cfc55708a1463e1108fc1a27a005c6884c5f98ba317c1764cb988861ef23c5cfc119721e2a8bcc1491b413f0e2eb85f88f3b00cc3ce478b8f163f0c0d3510589ae14023c5c5f3078a4d943c550c78a9e4dba842c4090a0141ce07c814909064acc6d04b3da2c62cf48ee47818d6a1adc3c04fc384523f0c7ad5041887230c27f3c1371eb53f5e1148f5a9f8b175c6d14fc18052515c7e04fc38052515a7e0c5f3078a4d941fb878b8f163ef61148e509f7316342ff4fad859604827cfc13727653e7609692049f37118c93048a18f4e20cc4504f3982661eba67dc12502aa33ea3d7c6ed0f5d31d663a815520e53c4e35786b10c4d33660a18cd881a3087c66a80d09dcf446c7874eb5886e30c2759c89b116139fe2aa942e9c0f050c290481f8b2a207a676c0290b2a33b240fc02907da50e20eac81f03aa3d2a6d0c5792641073e07c8579029214840e794030185361e07c848327b9332665c81a6998f080c91a4bef846a08620eacbef03aa00a49d087a9212a207c2ca8cb9079913762ee84dd0f79330e0fa85b89983139c0904c75824a47f25f7cf85103f0fdc40f45a58d3e1692531d08527412826937932c903f207c50492691ad928266c391051f59281618282ec90af00a48dc481f83aa50ac7bd81d500524cb442987a7268e016a2fec56308b1097e02d911b26e1075612f8cb903a901ae502806a83ab097c70385fd03aa207c5028ea2903f075470385fd04be01ac75141d58bfa00ac02a8e070bfa207c12f83bb22e207547c084d91e963d6c02786f5044a28220eace070bfa02440ea844b233d0756703825f03aa05ac75141d58bfa00ac703881f0bfa097c8b881d51f02136402a817501220eec0a3806904423d6c37a8f8310ae3e1a504cda11f0d215e2208da083ab207c70385fd04be09846ba802710ae13640488263089605cc04580151412298c0788147018202fc231946503aa0f2a531c6b90d6e1914209909c94130ac407c8147017d07560ea8f5b106e153c09786f5231d215e8b88f80903f097c7c24733889205d404745fd9be2097e1fb8e07275e4764015825e8a2b118c9d3425f94121ccca3483bb00d645c412f8f4d0a2a4afc4288f391d35145626b85511d6a3e7c37a812f0a0a41d442b92be84bf45c40358a090e6651a404883bb14c6207c21b85d70a2a4fe4228854f04be3ac47cd8f390dea22542fe82212081097e048844902ea4a3401f8c1728ce010412f8c851dce3d5240fccc719923efc7cf844902ea15cc946803f182e1bd4020881f01fa45e43298fc50e2a15745df4a63a2e23d3228ac0910776214479c8eb102ea15cc28a4a0980561ccca348027249e2824961946d1f252826504806b14c65162504d1551411298e42a87a110b244d404881750ae64a3460b946b006208dc11093571cfe09d2504d1711f1d1ccea3487331f8228247de802b00d645c47598fb909be154453188530f11298e7ce812f031645943e585030a0a118c37880f9028e030c7e180c1061615f40518a63158a042406690e2941333046618091089205d463a8573251a00fc60b8fb90082097c0788f9d22f23f0c32987150aba1bc45df473380561cca502c00d001e02440b5813d286d1ccea34809100d62fbc21a845528de15443998ed11fae04bc0a38a0927722812773c0f122f12fbea34802728de02440358bef1dce3f9c0978147218d2fbe04881750ae64a3460b946b1e2600c411b822108aa49cc42a838317dd51be8b88f8c97df074c3d08beea8db02440ba8573251a00c4a36804f08a951b601388550f42012407281470399072e0448015017e0c140e551798afa45e28ecce07275e35cc2198d7b28d200ac048806b22e24764820546b812201b4206806b02ea15cc946801728d547661dd82211aee35f46a78d6f00aa13648ec546b80da10442098549043a1b8c1bb54698122112c979826304c244e4046801702d61c0e8be889b0e05519e35d86b70a8d519613192f308960ac418282a0a8c71654a2ec2250dea1802a2ccea707763e4c2eb8f39112a211c7af544b8122098460b543f8b5e17429fec55d08b14f760a480c0a77315f432953af9a6a37dc8af84331bdd3fce2248ff2a63705ac38c531386e20eba97cc6b509a14acea0080c29c0f381c9598f4aa58b0e3479941a182aa0682875c15128851e5e8758796a5674acc77a41a1824e)) (q (ReplayFast.packedGroup 6 0x69a666ccfd17fa31641f5812524064aaa63ac2b524252fce6048bf317d6338c94a87a710a64d448964bf397e62f8415a82b307f231d441d9297086e50246814c7587f20acc6958d2d276631540928f0f0f4e214c66886630bfa34c25f9c8af17e6338c5fb943918412fce159855f17e62fac6728c13252a4ecc3d58c4920ea31c437a8ccc97e70ad4159927326a2069a0c2ccd71909041608287e481ef321416d82df0a522fcc0c18c75030a024c07b908f19a334bc68e8cf4830b31d416d82df0a52060c2ac8435030a3344a244cdb85665022668c2b50566513c62fc12526ae3c3a0c2cc5517b2300c16e82db05a60b7c6688c5f04b2112c0478c4b001a0fcc229818510a6048c9014cd1856a22bc9098c5898eb335c63a8cd7056a0acc68e942f1a3a10d415a82b307e64a5c9394c758ab210d41588bed182a312c94b81331e1e0fe43d287ab19be414c18d802f090e31d25f9cc852676336c66892bf10a60ad45f9943f24262ff2a1fd16527562fa25f9cc852676336c66892bf10a220f44299165086a14a494b8bf328be4eaca1f809326ba3332a2fd459012605049ae930319cd516660a8c271a3a50f461485a928af096422585e10c9218fa5f9cc852676336c6688435252e4afc4298833056a0acc15893a708c62fcca27cc151a3a49cea048c2899a30fa4a2483f307f20ac415b8cdf005e121c84f8bf3018e33f460a81231e1e334493987aaa8930ad41598bed1a3a50be5ff940984b245f299dc2b31969336e642933b19b630840498141213610440874cdb97ee156421a802508a6214c3d380590262336a99dc3fd17ed2236276888c9d8300ac0a68184915f4b1ca1594491bde175c4578ec12676367c8288d8aa67710dc1348d4707d21154766942e9d8322bc21b8a53289d22bea04843714a650e47f588af1d82049478787a710a64cec22a5449a8564b1c6f794491ae55026a048d90a89310dc5299449289f3ddc21b85d71a8e1234786842307d2163422a88530f4e446478785f9024a1ba466c8ea0a89350e47f682c110a61e9c78781311f8d33760948cdca87f309461093ab182150e61fc81a6a8574b1c7ba4509826a14229d1c2290bfd294ea27929490bb108c23f921f2746294a3ccc79910ba11ba817d0290aaa40baa04c3f7034d0fee1fd81a6a58f34746af92bd1a3a3bd278ac0251d69347666b94091a3a0fc46ba4d1d9a3a5024134942b1a6a3c54961885310a21e9c41e92c69e2b351c961885310a21e9c41e8f1500020164a1bc1311d094b1e6bb8133258d50be6a38f0d0b1a48641148e84a85b1bc41c787569a3b5024a158d71087a34d40288d1d026235baa15cd752813335c95e9408908b1b7438946278c4e2112a04cdf11eb60094098940900b1118620b8524816302c423043cf879e1ea293ac4ed02f249d2a0dc64d28354a762bb870b0852232494e8614a74716349d1541b8e16185aa04c7a5107a4fe601a9408a7bb179c8d75215889248529dcc319024148ee216923aa76705e437253af89b204a43d75371806a10f4a0d51b18dde46c2284c6f50a114d760a0904a859308bc16453578f4e214c16053218c9a05ea980c56308ad4bae99692791e294ace1f8943ea55308a47ab528f9d9a4862939d075275549be1fb83ed201100fe224803ea42709348cc4b4f8786103c20e861b28c218621e7d095079d2d362388dfa95d72d3457585c5169d43ce33690f2a41f15e45e051e18852483a41dc83b25fd189e4518626a19303540c141078abe041a85dc561204539ae33890ba9c8b4c0402d447ba19239140988e6a815f11ec05780c0a3b72e9c5d085c51615470621491c0a3630e3c1a944738b522d0a230c47308c123060a988c1275933268d88cc9034e00a477d8f61026201643d38853266e3e12664d1b1034e3d846bd8cab194e062c0148cc9026e01649c88f849993069c0148f8519920164502c7a7140933260d38d7b1ec23e347c28033025610e466451b1834e39726f1c1d70f09180e1e683cb0b1a118c30142ed88664bc20f7c1ef03e60bb21bbcde306ed3ef617f80331a2e01dc0f08fbca34710a48f085250e0a468a8cec22f0c35463e2c68e40a24313840a49448a19304cc09b8e3c98f700a409b8c7b210105a62ae86f102d1420637891b09c73055471c4fd7845e0a9a7e1c41f0a493f0621b8e8c9f7b03341b490c09e4b1bc42844cc99d523e14a218cc9266d3c4e2c6817a9db3054c9d6479da2420f320cdc19103361e7276ac7010cfd3906214817a999305449444c4382b649225cec5a9251d2d8e76b93ab1db1095e18580c484a7094c12b4b438bda420212bc25705d9281642993369123503c41dd11b261920e61588a0489bb093c8be41a789ba3f5c0d344dd89ba069c412c2291add207e2b8910c89bb13740d347eb8e5a1a26127919c89bb1a2426e8229005216548ed84f1024604947af8ed51d391e2e688801720851a2626e80291f7a0c1c99b44dd84221654a2f8ef2873b233439443078872214c42888550f4e41543d08f0f1cf206348ee4211997e084214ec3fb1b61091e0b5812084231e2c6218211231e025412c83c507fe44f4006801504c634643108073031609a42f98029076e16541e68b4316ae20ec100805f048e0a741528b7d041a0c1c18a835d05de2d8c5ce839d0d120cfc864429d8246) (ReplayFast.packedGroup 6 0x46ea62ac02b23a5311e1938614987b00ac0a391d291831f2c82a88c08e331234890416d82da1c62617c1790a911fae22387ea8917122c5734c2d8abe4f9c429916522323f42615c7150766290a614c22725161eb43d5912b20ea425c2048f38984f492c8d74c21825a3c3a608c1a5065e39fa602ca9100c628a22c4c1f10b1216da600c153249117fe02e87ad0f5644ac83a8fc90bfd2ff63bc90fa97e7064c96c42bd85ea0af25eec03508660fe483b4ae7877e108c96446d58daa0c7a54ec4290e164ae254dc147013d29fe096805894e70fcc2199296948b00cca0647bda2fe50f2090cc33056a0acc15b8439266e214c42887a720aa4d3c9678077046e05443de8217083e0884090805d191a04ac61e4a3f829203e48e34a378056051c51b47f585660adc0b5813b023109d613a87f5192128de15882b721ed217621c8d168feb32a45f083f9004e2814604885d1862410421b87f5186528ce21691d4945f10dc68145038bc210a49644275805e01ec07c8bf281ef024403fc427213901f62e6904080f703dc134807f00f6075413a8ce7077e44fc03f827500f603dc13481d519ce2ff403e803119fa0fcc668427581ee01f4113826900fe01ec0ea82b1056e09d442987a700ba458c02d812317d6008c24380c684eb03dc134807d044e01fc03d81d50a0611649968455276e153c21a827518e62fb467c912d229e33d437484e1143711fc28e47f5842632ba281c8a507fa2fb213ac0f704d201fc03d81d526a24cb466f407d80fa3022109c2b5056646da03dcc3300f608dc07b82b50566140a03dc07b185e3f34639407b81ee09a410982210fea30cc21c8a1b119e01ec3d687a7226a214c13a819708ad286e3d987b920aa1e9c89a885100ba09d40ce84568feb03dc1348213044201f46028c010872286c3fa838b1821286e600815318fd2866225918c80ff323407b8c65071609a416d82d3075a01f450c80a100fd286607b8c650716194c13482db05a60eb4305807d01ee09a450bc0a1148121761108653856a0acc9824503847a45f4657407d8a0603dc134807d0425140e07b850317c209a416d82d3075a0b741038221191a080c15982b1142e2864194885c8a0703dc134809f00fb281407b826900fa0754648421385ba0b6c15a82b3042e08742f68266820b080c9e4407f85660ac45198a37066a290a03eca0501ee319413482db05a60eb450d8c8d01ee17b420f85d504d201fc1098caf01ee0e2c134807d013e28bc11e8c3280fb0e2c134867d05ba0acc15885b500fa28bc5198a37148228fc19a86530c4a290c3af8a4480fb0e2c2818c95077a10dc15982b700fa018c0908be1187a224c02a812710a62a740828a7280ff140c15a82b32112085c03f809e9437281407b8c65191a0ad4159821f046e32a45f08115226a21644498c94940b0ad4159930690bb0acc1588ae714fe018c50d410f86820cbc5af40f7990a03dc6328cdb021d140e1df802d2285043e0878c32834700941fe8c30821f32540d1810f02a60b6c16f80ff02fe015c8f1802305ba0b7c04c80430a0520be42992fd10a1140e4709142821f068c64a882f007630f421c810f024601743d287a720aa214c03b91e702a2140c9f38bdc905f068c6548515845232320cdc439004a0fcc1838a0508a6066c787450385660adc66041a38a06415442e81a3087214545fb8033185a39e228ac1a3105e217454d8141034620bc16e82df17b214546248c03877e00b402191429547121c90d4a9b821e31545ec8a9b189214561fc85149537315462c86790cde0acc158904b0a960a3c38b8c470dea04d45518a9b06522aaa281c85d105e068c4288503021e31545ec83fd281d140e281814118a92176760882f83460acc6018c7f196a10e46108c2910b9068e21c882f034630846668439184d140e21c93e68347054c21c802b18562fdc2af812909b233343ed88730346140c07284631e4530ae0a9843927d639e2614d055184f21449f34c2587fa4a1a417cec1105d3056116929e905f0b6c16f80ff02fe309c0a984dd185220bc42ed249182920be82a882f10a24c2226ec2b505661372417d05510a21ecc88c85630ab230ac612882f185230542eb92c307d60fa442e8c1299b71f146424ccda0aa414c4604c7f82a20acc15b8c011806056c09084ed1849043e16d82df05660adc08c9263021d31d61f4909e98df49943d24c2da3ce05445ee45158abe009c616940f271200ac42980e5106614547914bdd85660adc62a8d631a551f1615a82b3045e4c120c2c23722f903de64280f7030a335c602418597ba1f1463783f9056a069c0c247c599ae2f7415882b7180a00943e2800d006231cc1f98487199a3c8a3e2c3bf227d06169098c7e81ef321407b81850f8a31d41fe944898eb512463a83bf005e450c0188cd1056a347466d8c2899a300bc15882b7004a121c0628ccd818e0394091918098eb0efc017914300620acc60a8cf9004a4ecc62581251e1e1ea43d0804901ca2fce2438f228f8b061407b8c8505662fcc65a87c517d633946098c4909c2049478787a50f4e20f44298cdf17d63474219803507e60f8467484530926153c2b1910d19d51f161598bf3196a1f146128bd5182a34742198c2922da309ca2c8663108230ac42a856325e11f1627a87c518ea33323e2d4390f8a))) (q (q (ReplayFast.packedGroup 6 0xc2407c8f1103221fec43cd4010a41099677b8ea5024e3d720c8c0f901b2201c1b9942701660ecc0f58a2302463c4405d85210612292c510925d032209940ea8019085a4cbc838419182463c442908a21013e426c1ff8cbf10f229445278a3914220cec0c88e3c949749748e84a238176509c40380f903d602cc18483b324ba47449328a2306161df2511c77907fe288a510ca4b14423c640938ec494973f2c75b81291e15288e2dc80b8944304d40978e9293ff2c4c27f8b1c90f310342088548907321e47af480781662a2a1b8c0b306120dc41d646678496076c9ec821e8b9304c40958e928a1b1de486a44a788263f0a22ec45d1eb50ce6299939c85171ad435b877c83cf079c8ed85c30b9e2c920fccad315a22a320f8c3bf0c0e16720f5c6b706ea20e20f3d1db179a171c59641b3836627c208cca810b962aca05cc119161102ce18482bf0cd6199c05a94030616497406c82b103ce20e41d383750166088405c81eb03fa16d20f5cabf053607ac0f88b7515922f145e38bc9066e1d047b241f1851629620f5c3391eca07ac2e093e083d7296c2e58b290e822caa08cc1190b7e17342e48b26823304642e185c71645046658f85cf178902e6184820c81670c2410680b501660dcc08c8309057e19ac05c9403061649742db839f157e0a6c148806915d614347778deb1d3a04944ff41e7861202cc05c830b24ba03640fc81e703e22afc1488287094e0c2492e830b01b207e40ed81ea8a1b14342de85cb144514365a98a9506762cea19cc50d06720d3453e85cb1541143628683371522172c56b450d96ee170457e428b8b8a28820f8c1f1149507e600f841d03f209fc10f41f9803e006414581f9050e2afa145c1f5083a07de00f821e8367172c4a240d986120dbc92e82bf0616500c05c80b50cce19a441c92e903b62a2c12581f7082a0064207841b083a428c10c864303660a3c14580d903f2061c4038d0883ef092c0ed80b5016602e405d81eb03ce07dc55f829b05220864209841f21463f54321873f0ed61dec1ff850c957f49cc81f8bca95170c241d6c0f90759292e0fb81ea81b3076c02080d8944f009459e4a2395162bb41a68b288a1b288c51385c70b8a2acc5ac8baf171e2e545a38bad09fa0dac312868d0a19289e52585cf14b5288e5138a230b862bcc5828a81161e2c445748b0306d6189427d86830a1b0d342864abb952e2c942df8b0a952f17042e68ba094ef08a437a8a968bff08a437a85fe94eb29d453b8abb0a662b1a53bc52f0a5a2afa53aca7714ea14ac53d425180820944043437d9c2208941138e0283d702e4a1a41e783d6079a040c1e901020df23f6c8150fd94cb60138443240a01643d487a10f4a41549c7531387e2229493c9372860f009418353079d0a2a8a982c4e102963a523f0c02d08561f828eac03b07e24754a055101804e44048b14e17a52a04cc70b52fd8022428267cc15b19f14bc6862863ca5db3d5c7ad92ed034e37aa976c3f107ee3f1a0fec24f03f9079e0f38020a5731b7c39a52ad87d6069a838c44b20e14a8620992a0a557179c10d52919e9a080c6bb50af8cd242ba947d2e701894a2685582a4a4e749cc59085bd164949ce2e585c517853a469398efa9c7b3a4471e52738b2a3bc2932c2e105aa081a931c231253d4946019802724a147e61df924b23f1230621c88c1281d448e92487bb05d9448624191208a4f00948918526a48f178422391aea48b157c8c352418bda2b9a91ec8332559480e20b916c8dab200436a51d5a4f24cda8e3d241180146ee38a8a56a0874a3c9844d2d806a34b2462c04911421e7a132c26520851bfe53f812d11890c4e0f483128df71bec32d86fe99cb1d9467440d1864a0342671c74916592e266728b8919c62e328dbd4130f76479a8cbd1e70f760b028c6c73301411c662118718a303080c6b74ce58e3633925f9c2fb17e52d3e1df8b4e8f1709843c541cf8906073a5ebc55f17ad41fe0a0907ea1ef15bc87b4bfd86222ff28bfc0ad24790af634a82bc8dab0d9c36a40b189c602c268dc2751a35404e2239012a2db0efc8cb514f887a491a89fc3ed199144e686d92f6a25b13b40bc8d06a21b00bc07c84871e5143de27092eca13b054c82c5077815a050427681510235416621c803325124de2820c0971fb7051c01590589f9314b47af40c980761cb422386410c7608dc2d480c8900f111c4034f39a14a3ada791c02907d62822460c85311822142760c09303a91e8e22a87a323b936863d388531ac70ff499b4d538872457a698c7a710a6514267ec44b19f934b621983f3252119ee33d859e9a570e547b24419883218523e6c7cd106133f689c85ed04c2005c00c8421011a045c8be4cf9888a49123e6c83d0f991bde1f786f699d716bc2eb843d0c5133a631a837f0e6d339e9a4934699cb2e246718ce486fb0df41334ce38e92338a672c7411715338e3a78bd286270df41894cdf84fe0c3498943cf80520f3c02f4cdba7da01e2150c2830db507ce24694288397012c7de91dc81130224046800d03e603c40e582a099a3139c0a1851e999b33fc8d14cc18122354a3f1c70b0fc5052657a8149147e500c6d04ca98b1a474264ad1d10a9618442924c8d81f23ca263fc47f253a166c2cc8cff08e131ce04a82591fb5319622386450c7e1cb432b4c5998fa) (ReplayFast.packedGroup 6 0x2bf621c8e4495e72ef45df874f1705189e2d7862727f12bb61f78cc895d701842914ae98c924b3256bc2d905aa061a302c6050c1e1082383d24b248d1c06380870723652b4e20485f884b7076c12d9416822f08c42f3844b04c2505c10d8017003e023c08b8a8495a310b4015814127de2b0404f4acf86ca444c0b28acd8eb6206a565c35d25a5199604a931b02d6005404345838d161b3c2c18664959310e403b87bb281d2b1e8b287e525621412560c233225d2af660a8f5d1eb609a45608093012e39446b78eef157a4c1c7ab4abd8abe00cc1fc909d20b246dc55e4ac1958235ba562c58926b52b067ad8ac1084e3d5c1fc8411182a3d747ed8eef19ae3944940928702a24a6474e4ac18056488255ece9d20ee3d7a55cc55109ae4e0255bc44b1a6e3822559c2272432225444f9055040241ac00093a0955f1e9c8654aa18286139ca21917f030d2a5e1f892ea952b024c91d4a9188720fe499a4a8f815a0504015923c951b0ddc30d4a8b82823152544d2490f762292542c5e7085a10823b3c7670e6d2a0e36981189503080c9e64a7d83aa027a53cc2231ddd1146669845094b308c4a0b47b180664ca43d8906a949f0fe49a64a4b87da069a51bc89b22f928be37a887a9447111c32391b49443014c65c47c585520d7c82e865a8a27144ca19473d85fa1a1c0c992d7219a0aea33cc7530cf119f618890fa8cf30bf40ce90e726d519869038a668cb71a3c970446d857a43349cf40e18cb6198423640db81c2036a339c0cd032a4e7a076c0cf01d9194e067845b0936433c076459f8d1a0aec402879510c6232c23686610df1145695c90f10c3513761fe92c2856f10dca2342b588c632a2109c2130242324210bc5a30c29084e10b821319090ace1f793a4848f175c222884e842f3274642821719ae29f46424217990a01ec1088c09190a0ad4159822d042e08dc5f083f91445084e3e28d1a841b05ac68c4121990a083410981211939083664281850cfa19e416e82db05a6091c12c84dd24d616dc31e8739041a31ca123cc85048e01ec68f92c719dd091e64287c5190a167c28a821307d2321404a80511a36194c339873d048e0adc0968a21145e28dc5f68ee727d128de2eb8051077a22ac8a793d7006215449468bfa945f340c4558bfe944310cc5174247990a02540b58fe3048d1cf626a84d9048e0ada339ccf517ee4af469742b797b2312c95e8c5c848f0acc15b82468ca734343298a2109ae3452329cbf119de4dc468f459f85ba0b4c1068185012a0b4c337867303ce43ec1d58ece8a2b321428a84dd80f633bc96384dd1a3d084e1098c9c8a2b0ac415b935884273024822807a830b061411086530426296464e4213830a346c28a8c08830b084c0c28a37056a484c68d43d7889215bc0ba9190830b327452785f3030a193c51b821315020a4c13e829114f219e416d807b182e1cf41eb8a4b17c23c5460443d78cfa19e43378427005a373c2cf83d707b61c5c25f857d0efd293e2f981850c9e28dc1098a81052609f43398a790cfa19e433782db0b3a293c9a883ff00f6305c39e9323173e2e643128b56950317cc1098a3714f206143278a81149e335c9a885d71506069c6d18bd49507304c78a8bea949f293c6704a81946e32741098a81181206143398a7915062a145f683fd1e292a161f88b44950717cc0c2864f042601ec1d5867314f20acc15883e91e2a2fb42d78b3716662cfc1948be89503024c84448b99172458a51bca371939293e53c82130c9a2fc47e28d1a946f01ec51b8a8104ea293c60992d117a92a060908c0905ba0b7c60141219496048253ec07b0422302253cc185195d29d60128cc694df08f42228cda94b70fe49e54213830a327413a85f30ca106165f08c9d030a084c6194185856a0acc0c24a59946e01ea0c2c1852649294621c81a2949f4d440904a4b87fa2f8251cc5c313c5288e9a792cf1865288615982b709aa13649c98c4e942300946184a079d9a115a2a0c5410702037c39c8677094527fe1b480cd10111fee2cd91f88f470fe41b8463f8c7e1cda297c6e723650d8e1b1831e8a1b0dd439c43ad9de60fbc0d3437188721e8a190c371064213f427c8a8286e32c5c58e84fb15210c864ff8a8686130a1c8cc42e985d23182107c40f083a18720c8c42507b504661b2832081b314bc1b693fa81670c2405980d905c20eb206cc0b301b20c241b88191016a046428684c924ba083c3fd8acb152e2a3208cc0b302320c24104491992320082403c9130041046608c80b5032202cc83d8807140d21e620a93e4900f070c05047fb99aa16da348c4251fa907ae466938a823302d408c81eb0386423a0f5c119016602ec1d981eb0eea288429041eb8232064405983b303d615dc56141eb823202ec184854f10f10466a138807016a06441b981eb0166418c18580bb142216345118119098a12d43fd8a7514962ae453c8ad7157a1a4451c4a4b8d0a172c5418a6f15222a1451cc4f923e9284605d830924ba288c55b8acf1512046494884c51421288e51185cd151d288e56685cf151128860e39254823304645574a1189f21fee5628ac10b962a1a0c8c80706e603640918f11016606440e383b30aee09963fd8265024e04bc77b426584ca04d474747fb9d3a3bbc094826488c3103423041918246201c1b980d90176)) (q (ReplayFast.packedGroup 6 0x974169831516ee0974169831508e616a410b89e113e226641868b4f136210741df841513e61d04193820913ea0b840f4863e88e711cc4f843158cde0c444cc42d384ba26c45c086b505a619bc18a86c50bc62e3c4f089450c22171c4f989ab0ea2130c4eb4b8f8b8225125c0c25d16ea2dde2de89f096eb0e0c4d88b7516ed0c5618a866e96ef2d4c5a789e296eb0e0c4d886bd16a627845a7c611169d28e635b86d7236528064cd895b8b7a265232dc2f10cb5097610b820b04b924ce4998a39134d24ce2df8a008edb26842df89ba81db0bd4076425d84ba0efc3b685c10b8e0ffc4d3476d928216fc2de8939128e12fc009801d0992095a2d7c33d1ead097612e8377077e16bc1ff83088b5f16a41df89470b860ffc5ba43098b8a171c4d6425d842e0c241df83c30b461a943538609083a007c009801d0432097483180c48b3f26b44d7874113690c2610b8654851b167c4ad4217803e1db45c08b770eda0a3430386090786085c2d989b106ee0c245b289330b5e17145c74b6596ca25225c7c9f7068a266a184c01f061116be1df8fc70b5e3f3a5bbc76d051a181c1e182170b66007c5bb919886ef0f0c1df837696ef26c41e183bf050e2d6c1bbc6990b450a363b683c3042e16cc4d8841d003e2ddc4ef828d041e0ddc10c821d261e0a0c14389ef1286265c3a587490b9a274c4f584c313510a36148828d0c16265c4a18b5b13da17343a889a90986274a5c0c28323312dde20e840f16ee08bc30e4b778eda26c420e801f0c160864141828715f22ddc4a0899513ce17142e3874b13c6269c26189d096ef0efc2df85c107fe24e2500c5bd13591db61178b4e88e717144a2421788e6105420e86492656103c1e183bf05a619bc16b86c50b6e46cc31d86d7042d178e20783c3077e0f042d185e28cdf107420790bd21f61a6430a42d385a619bc87d4473882a192423982690426105420e8649265626c41e183bf13d207b42db81b305ae0b840fa89e114022d1c5a983270eda15cc1d84a01883a103c1e1841514021b5c8724b5b96b627b2499c95912aa17144994b7592722dc64d68b6f8b8a26a25b2c9370e9e251a5adc9eb0e9e265a5acd33916af26344d6874f135d2d4e4f989f10e9e26625a3c9d713e61d344f84b1192da1d2c4bc4adf93ea1d144f94abb808a241a55ac3bf07fd2a460ad905694df007c0098019003a23aa534c1ed126d298e2e5899a93ff1ecc91e87b4929f17044d4494d929a253c1988968929b0cac194894c9367009c54883cd0b821ef2293d2050a4e170439549b19efe26c47c48bdd1afd26c61df8f7291970a3468848bf877e4ce463647b184061ec243fc7a10a31217e488897b067626723fdc4250ff51c0e12787028fff10ec01d815b00ee113e8f4844e8f2704d4840471789ae1c5a3b8c435233d1d760fa90ed0c751c5e2a9887a8dfb2aec5cd8b210b8e2f0a332c24d0cc91bee1138a6f047a000453146dba23245942ae86ed210a425a361cd35034e35ea340c6d70d2e1d743884673861a0a5c88a466b8dba1c5a321c6990b39167e4b3874f12c9160e2768449185d035606a83810a7e060c8628cb50afd1336066835f101103b622d80ed10be11ba24cc6830e9a1b021a5c0e10cfa1de45d5427f85ea1a3c1a590d281df1dc433e40e18d3a2d9434d8b910d2e2ec433486c30d8a09fc53480ef1702038419a834b16e22ad41b78ba307622b7c0c586db08d903be34e8b6504fe29a417a869b17221b0c1548699173e1a5c5d880ef06824b8c3ff88050f2a219c43184cd095e2e5c27c87510b3d09fe34d8b9104fe2b7c34b8bb1098e2e5c27c84b717261a0436d935e84ff1b0c13f8643170109fe34d8b9104fe1a5c5d8869d16ca1a645cf82f10682306a13fc4b71726116c34b8bb1098e2e5c27c8681100a1e5443188cb08d21b0c34c8b9f0d3a2d9434b8bb10c862e041a08b470b2a1bea070c27f16b61a745b282a90d322e7c5d8868d14d20bd415d87ff100a1e54433879310c6232c24c84cd095e2e5c27c939b01c2165437e44cd94d21a3423189b113662e4c26686b308b6033c441849b2706153c2c1843b09ae21fc29c44998d3a2d9417a82a90cd622fc3398ba5172e12bc5c986b313fe077c2db40efa1aa2d9417a82a90db60d7c0c98b5317221a6c25d84a90d922e5c5c98b110d6614b424c8bb106821d445f980ef105207fc3cd449989320cfc1948ab516e2146c4224b53a1aa11b45b246db819a034c53484b7172509fe188867d0cd61a645a98b1104fe1b6a5a9cb9f0b822eac2dd8ba4968f0c5c26390bd172e1d445d84b4580c6027259fc51b21592cf6067846c822304448e44b3ba7ea185a59bc69917f92cce9a5805c965707243bd937496531a6c33e4b278d660b44437849c959f04045674b25a3f6023a306c1010c1922fe35881e513fd18ce0e190608c5b22dc9cc460d819a2b3a032c29b06ea1dac306910f26ea06d459286550dc218d431980652309183614d83750ed643a48879375038606d45928ce90e6e18b410f8011117d0196032860d23352c9637190c511361cdc8ba84ed003a449c306865683eb18ec0fa864096472dfc5d4832f16dd0f5621283d4804316242db83c300412c7e2b08f2483d707ac4424b1d8d764be258bc55d140e4362589c5e10852112c99591b319fe41c2584c6e928a5) (q (ReplayFast.packedGroup 6 0x14444fb86ef1ead144623487c90b1a146c39e81ab1362087c10b85110d560f0c1e0874f0e9225dc4fd90b713120ca4487465b8ea627c228dc9b1043e11a439e81ab0a2e146c3e4865b0ea625d4254840f077e3d5c1c783291de2261c952889a8cb7276432d85cb127d196e1e181ed0b7a274a254c4a913ba1d244ec44a98ea61d2c4fc446988d21cf40d58517043e03844d883bf19221a5c35a83bf23661a0436e8b111eae0ca44c0874b131511a63e4858d0cb625dc47b8b750d26087c17881ab09ea1cf44d883c30782242428889c111962b7c25789cd08b611a44328795095242dc4c483290575242620d840f222e147247bc1ab0836103c25f84c30a39196e3e4821f03561cf44d8841b081e196c47b890912ca14742e085cd06fa12fc4d4490981c20efc7b787c90bee1cf4261890912a2187c47449098b9a1f2247bc68b0ea213d447b465b8f921a2c10f89b10ea206ac27a873d0cb623de4b989d7095e14444e489bf08b611a4432879525c6131c481465b8f921a2c10f89b10ea206ac27a873d119624d449f8511095e24ec49e845b08d221943ca865a9197038400f86571196193a3e4c21f03561cf407089b1002600743e488f70c8627943a889d10a22242247bc3bf076e27943a789e28f930f0c1df85170f9216944e8875313c51f2632189d10e961a044f3421f81c20efc1db8071078623dc48d899d043e24dc0f68ebb1402265a10fc071132a01c453183bf00e2246c4ce873d0356145c4c989211eae23dc070841d003e1a5c38886dd12f6253410f827d0f9208d2490c07101c226c4351830b0e22266c36b891f8e8e267a48dc0e1077e3dbc4d886ef121f0efc7ab4909898e031247bc071133106ae0d58071121223dc4ce41ab8356242607089b1077e3dbc3768f6a835723dc0d5873d136227dc3a489fb00e22d4c20e801f1212243610c841d003e33a4371821c921326c40388b5301c223cc30fc063052608d22d7c95513b62d4c30f85af037e23ca30fc395071e187c7a245af877e3c2c2d7861f852623ca0d5c73d11ee0c2c0d586c90953038432189e50d3624241e184c903da26bc2df89ec835725dc070864313ca1a4c1df89491ed612a44d8841b077e105426389db096e154c2b08f6d1de206ac2a244a9920e242425489cd019e12fc534861e9213004c00e82568c870f0c1df864291ef038438a473d80e203844d889110e7a23dc48e89090ea21d2c48f89210d2e1b5c387490991ee247448b84c7003a004c25d80c091ef1cf4038891101c226c43a78715123d1cf603889111362106c1df8019082a00745bb8b81123a1d4c3a489171242246c28786b715f21d8436b8185122a023c08d89092366226c351890f121a0ca475b8e650e7a054c47b88df038a3c2a5c0c07112222ddc07089b11702245c3a5868112412e06038891116ee004c00e850f098e03025bbc9b10836103c291891f0a4a1d3c25d891c92af27c44fa874113e5181e4d88013003a02fc06381c709822d1a2f1c01f1a2111ce0a0814307624fdc1b78c7c852314fc86241b38026007405f84bd018d01c603881b3050f0a4420e801f050e08621bec3c30c0d06ce070865700e323bc1e18071051e178c2db80e106fa27a420e801f08e6337c0d991ac88e72e3c23989e10d3219f21bec28f0cad01c607080710536195a038c41d003e4dfc070840f077e004c887895700e20df46fe8fa704523e625bac949135e17344f24b4f969e2dd44ee874113b52dd63a3874d13f52d3e4fb89f90e862762306c929122e260430688fe966f004c00e80c48b770f0c2dd4abb82023ada534cabb135d25c64b289fb0e96276a4b2c7510e8a27724aac7510ea627da10bc21713ee1d4c4ed487993f21d144fb466f9362085c3a7874526ce27e231fc9b1133a266c3a0874d133e4d9c4c946318b5e3e641ca8f0a8b5f0e341c78f0085432514186899884d706fc478425d8e9a264a10bc74f0ea227620f4c9050e9e23e20d9c36f043d038610b81e90366038412e860b054209aa169c9a903da24e2135c3c3077e27ac4ac85b303da18c44a3896504d63d1a150c1b304ba07a410b83c305a6172c15085af0c0f18bc2d945af8416250a150c9b10b5e1d2418a860712860a8443c865485430c341504607878616dc2f1c2d7212116be1e189ef03da252a18ac3c314d2265a169c60713620f0c4ef85b30b6e18bc16b82e113ce0ebc3a4899484bb03840d981e913620f0c1df825d05a616cc31783150b5e0ffc2cf45af8b9a173c4f14315883a007c1e181e90366038412e82d30b6618c4304821885a70efc4f585cf07fe26a212ec0e1036607a410b89b104ba27ac5ad89ed12861d043a6830d13de274c88a81c911d909761e185b3078607b4317894712921d044a540e18366085c4d883c304ba16cc0f685b70b7618bc86b82d705c242f487d80e1075e267449b8995133e17343a1898d0986264a070c9b1077e0b4c070896704de3d1a070c9b10ea21d144ee89e70986173407042d392921d144a5425da1aa06cc0f483bf12e20974305869712aa03bc2d7899684bb43540f489b1002600744f682d313de1d0c12e42d383d227b40d9841d081e0b4c4cb8b370c3a019447642d3a1aa26c4009801d0ea209764e984c7097603120d9c1e9042e0f0c4f481ed0b6e0b5c170866f03662dd41d7899883d3) (ReplayFast.packedGroup 6 0x9ac2618377048509ae038936709860ddc13589ab1272269c317894e84d706ac317826b078e25042e389de84d71db44de426780e24fd4261824304ba19a43644243936a279c1e389c283bf26c43a88071078625c44af854106ba271435981df27ea435436481ed13a225b434d89d305520bc44dc81e5078e269426488ff019e44ca0efc9b101c2083c4b8408f823e03544d88751011e25c4070895f1252077c107c20f06ee2742107c93f06fa17044e941df86ba26c43a8807107864fd486a86c903da27444b6869b13a60aa417889b90d6207941e389a50992099c47f408f823e035403883c303be130c047822106ee083c25d824321aa07b4263826b0bee49bc4ae8925135225ac47d86b103ca0bc406687c484d726ec4b0892b13be25bc480835d0d62079415482f104cf4b8c066905c8487047c0ef80d506ee130c03884c721aa12ec1218cbf136a24e41be894e848726ec495890112de064c066846c83bf03544d883c307822b7c4b1892d097612bc1ae89bf13921acc0ef89e127ea1a644a284c7216e0be40f0826f120626140c982ab065e133485c41df80e20f1c0ddc4c31355023e08f80d500e2007c0098019003a130c047890b1226090c48c83c709762452047c11f01aa130c00c8415011e077c10b8951037623a2121c6090c85085e1df933883d324ac1e3892683bf047c06a84c3037e01c465f88e883670f0c16941af8eb61fca06ac9b10e9e0e0c00c8415123a2d4c10b868101aa06bc4c386e319d2023c0d9895904d623c40ddc293168906ce20e801f282906be06a89b107061d3c369832f035e07a40d982f1016a25d20d9c9b108d2085c155831907061a040d9892f06be2d4c0dd93ff0a7a272c06981df12b209f418f88170f36099c1ca8f4483bf107400f8221043906ee234821703760aac497835f07062d4c1e1828d11e20a444ac826d06c6205c40c88150fe2209c1cb824303be07942da8b5a84871e6c0ab824288d3085c0dd892f06be1a041c18b530c4218bc31a8b5b051a0794478829112b209b41b187ed04890a461498063014106be19786d305560e0c4d8874f042e1a040d980d5125e0d7c5a982fb032603340d7879b0507099c317863516b60794146426783be26c45a983c30b6a2d6c0f281e3051a2d941bf93ff050614a4133807302ce2b3418f41b393622d4c1e186b10d662d6c4e5862f0b6a14f4170873a835f26c43a780d5125e0cbc1af8817216503564d88681042e0e0c5a983810cde14fc96d863516b60a341c0853f13621d3c14889870cde18d45aa854125b62ee44e581af01aa26c43a781e5065e0aac48282fb019e11a208fc123002600740d9848921aa047a244c1b3068e26c43a7838307860f045a982170d020df45ad86b1091212f425290b7120a272c4c382fb0332033c155835b01d61efc400880915060794497828d0c6a19ba234c79b102e42d212ec381283906ce09189b10706004c00e80c70182435410b83bf098a2d620d5c9e1078e26fa0c6c971133e26743a1899280e301c486a80710356048c009801d018e047e26080be81c327cc3a889d680e306ac03880e113620efc0c681b3023e2d4c4fb8f6f04ba087c4f185f712b24374478425d8b5e085a08fc18d035609740d9898709520074091841b023e26c41df84690ec224bc0808c4914721a8c2d741b38a1e06344d8874f095206ac091807101c22d4c10b837d16b616f44f2821f03650636254801d0356048c20d825d023e01c407089b107860efc4cd852516a6267442f8f6f06fa1bac376874d16b6264c0c68923070214fc39c86690b3a2802292c0711336143e0d5812300260074287865a895301c44d885251336267c3a0899d0c3e18c403885250c3e266c4d8899f0e82267425481ab0246004c00e93d28c3f26c403885251336267c3a0850f133914964d88071095200740d581230836097408f80e1077e006434085250e92262c4fa832d1ede1a4c30f89310ad615e432b92ed0c9e50940c046938a1e18c2292c9b10d0201c429284a88b5f048c0d945258356048c0708013003a1c542d793d284bb06ac091807101c226c4009801d04ba12a434985250d011a4e4d8807104ba12a40d5812301c2004c00e899b133e1d044ce85258dba146c29244a98952225a12ec07113620f0c1e090b70d261c3c10b899b04ba2672387c1ab02460384009801d0a361a8406346938356048c349889a8a4b4da4063418d92f6048c20d840f077e040408c8ec5103614943e98139031a1aae25e88f88d27106c00e811f0522046a340c8790e9e1d244fd450f81c206ac03889b10e2a0ac43518a39003a048c0098681133e1d1c28789928d030ac43518a39003a048c00984a90a1f143c83c80c08cb7031c24186318356048c009801d018e1a8403880e113621c3c0d986d70952247c4c9461f865a2aea2d7c9b1035601c44cd84690a1e048c009801d284e030228dc6a30dba1c42234c1230026007425489d90d6e1b5c32d818523661a8435180c6843f0f0c1df9316835711a41858469043e06ac39e807101c226c420e801f0a361d3c3a4861f16a616bc48689fa8c3f187c4d8451b88d2087c0d5873d01c226c428d861f8a2e1a8c87084a88a3726c407083bf00e22d4c10f82170e7a107400f88f1037e187c318851185120862234c0e113620efc234851b1ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4406a810113e90386060806501aa004c00e80e1023e0ae40b6834b099204620b6c311222a0a6c55a88e8823f0304188811f01aa43544bc411f81820194080c3750761038665f807081830354047899f018226641bb837d132a265c2df808f018204040708013003a263408cc4bf01890306047899b1362019406a899f01c225a43478b5305ee1d344c98119218a25ec19a811f01822d5a09cc15d1d1d047e256857f132213d425c898f05764e0c43188048233023c4d8899b0e9a264c070896905ee1a3c15480d5133e14a429e853f1322248c069811912f60cd408f8b5702da220c09c416d811e266c17b879110d104e625c898e823f023c4cd82a905ee04644bd80d30d5a26c408f88712762077c2e18314823f034c03883ed09390466069808f13361ab44d88b5301aa267c1e183c10dc642dc91f8ce90c5e0a345ad836903ca0b4443785bd11062654352898e81c3435404789b116a603544cf80e10d4e0df45008b5a81c31adc15891b316a60df45ad8a01077e0c9a060c37d023d019603290d5011e0194060810103160382080c377132a01c4260898f078e13244c640e192d20ddc4ca807111f203844c783c7131a12cc59e899081c30ddc4ca869b097e1b244c685cd126d030603280e1038212ec00e8013038e0302070c06501aa106c1e0841501c20b8c16d837506e60dbc0c689dd131624c42a4869d094625e44e783351f910386070806506220eba070c0e101aa0a1c4fa839f00ca0c440098019003a04043b3873b0232199c7354119883610540b88638820310742f1827b03ee03864d880d5050e27d403883bf003e007444d90c5247e093c0b6919901c20ffc4d540e181c21bc43778db507de4042070cf611eb61bb41f583f91b3d01964d8806502020464070874d01aa07a45374119853607245a3410180ca26c4070874d01aa023c1e183bf16a6267c4c981010c7e097431786490cd22d6c2ce895a8203023c07089b10e9a264c08080d5011e04e44cf4065936203843a680d5011e01944cf8993023204e62b990c4823326c4070874d011e01944c98119036e239a08cc08f00ca26c4070874d132604060c58101037e239a080c08f124625ec36989b10e9a264c488885f0232040440b881b0fa604e427f898f0d560d9415580d5011e267c4d88b53019a0a0c9b14065936203843a6818b01aa106c00f8013003200740f1812303d22d3c5a388eb06ea01940da863312a624a408d88ff069a226c4c082ab0da60d94541860d102e14a49b1910325b618d44e981e512bd07a64d8874d03c6048c0c5841b003a06e40e481c70236238447a88dd03d2226c47241e9819a0dd447782ab0da60cec1b28119159e205c294936322064b6c31a88ed03ca238a0f1c1e30382072446f41e3803e004c00c801d122e06f447541bb86de43a2070c0d5011e266c4fc837501c20c141d7808f133626c40dd81e9168d0386047899b01c2078c0dd808f0c0e266a0f1c1bd11e10386047899b01aa27e41ba80e1120a0c3c1d740e181aa27e407080cd019e24bc2a089ca81c3023c4cd8975031623c40de827f1239035604789b10e3603545a7895701c21d044cd81e303d3072447841e393621d041d981bb853623c20d5c30506de0ec20c6c41d08360b941b7852e81c3023c4ce89b101aa1c6c4ab8b4f031a03840d5418d831a27b406a89f70b8a25220d5c08f133a26c406a871b12ae0c3414b8208831b0354047899d13621c6c4ab8b4f078616dc070c8f305c20b5c14d81c90769035638d89b101c203540c681ab09760ac40f141ab936203540c684bb137e01c44b984af0986131c4e489ab120606ac17a93f521ae25144f4804507ba194a0c6c9f30e86275a06ac013003a035426484bf21aa031206ac377031a03544d7418d86ee0614070871b13621d0c0c689d10976078c26384bb166d063636689b10e861abc038868b0376132426184bf11fe12cc86a89b9138a06344b641bb93621d0c07081bb03d2083c59489b8841f12ec1e185cd127607b42df89bc83d3269425d89a083771b344d887430d5e01c41e381bb1349078e35a841d0836004c00e84c70d3a46cc373836f25ce03020ddc071078e1a2c26390d5095e23ec4b589a3031b116c1548591268a0af2070c71b011e01c44d8818d0976263c1bb84c3132a0f1c4c6408f80e226c41c1808f0e361d140c68681098612ec1bb89af13820f1c4f2408f811e03844fb89b107062ad45ab81bb0b9e2d920efcb5303c607845ad85bb051906ee4fb89b116ae0f0c0f6811f8b862d6a070c377011e01c44d889e5023e06ec070411f811e2794038811f13b606ee26189af078e12ec4e0411f811e27ec1be89ed0d6243544bb82a905e203544d7811f0d9212cc2648669139a241c67280cf033e259c9cf835d03ca416a08fc9e50b82252206ac9e500e20fa41e389c10d361b245ba408f93621d4408f80d5011e06ec4b880e119d219a4364820e8377023c08f80d500e212ec1bb81bb098616ec12184af06fe18d467493670e7619a436586e30a52131c36481df03d20d7c135893b137a23f44db826712fd09ae1e3894113be24044e3898304cf0be40f180cf07ba0aac59341df927226844d388fb134625f44d482f903c61a3406786b308b60aac1ad858083770ddc03881ab0375023e08f80d500e2023c0ef84bb04ce) (ReplayFast.packedGroup 6 0x2de009842522ae2ba412c844b28ae41c438386d921da48dc17382d705c213bc05b41f7826e343a0f8c58d22b1078e9e581dfa0aa3ef20d9c7a710a613720d8c2610ffa17b400b8bee833b04ec7884187855a0abc3c2418582ba110c09690568307214c922411b87ee4ff2088c013015a00ac08d917f030e085488440df807610fc8f9800323c5035e93b81188197004c1bf81ee81830bec26688a6816710cc05988a4816f060c5924071a66616546b84065824a45cc600401d95124c4c7e680d306d2372a00cd1c30431004e55a80b7002622fc14c820a80270efc00c9339016e004c038873f127226b418485cb1352269c2dd837d279e25744da86210c8e0dac00e821f135e25ac972862d11a5006605b801300e21de400c8777042e019205ec025017704cc54840b7842e26aa05ac43305da02ce93c83e2811f009c3d140819ab236d46b488c11a9100864d993c8803f0a4c288401d87860efc2d24013956a32fc0094019830a0062009c9ab030a00840658065002600663b281f7011d004e0658021135601944c689a5135a1d4c17e89b10ebe26bc04080b3093222f441680b50026249496c8341017625aa009c0cb134a00844c689ab00ca26b43a989b10ebe26bc04080b305fa126405a88bb111222d4426868311b622fc20d840f0772007c0098019003a06c405b8523100e13f41a386f90ad2159479086cf0da210d4942810c816b007c0098019003a067405b8806816726b44d7898d05fa26943a989a109f24dac45d88890166065c49281df099502ce4d283c10aca14a49c3408189a626344d289ad0ea626c43af89af07860f040408341065e25ac4be86a9216d02064d289ad131a1d4c4d8875f135e1a0c47d81e9117a20b40cf82fd117e0f0c1e092d515960e6c492895d06b644ec4be8081216e1a941334065830a26344d283c3077e26d43a58361136202cc4d6877f05fa019405a88fb09a6067c350839b10522c7445b870103d21a142ce89a6816b26944da841b082a02d44d084ab0a86268c2958f5e816b0bf41b0874b003e004c00c801d26d619e445988bd100e20b496e8197124a044436a897c80cb26944da80b3135a0bf43a5818508360f0420a8065017a26849b588b310ce030405a896b065225f40888549124a22b419c89a28183106c207801f0026006400e88070a3e0cfc1a1832d12d625444be86a30c1619aa05ec01f0026006400e80b70176201c19f896a80cb0f0c00f80130782006400e84d30d422c7433f86dd12fa0ca4196806481671d2c4d8876f135e02cc1a0830b12d502ce3a589b10ede26bc05988d5105a234442686cd209e268406092df033e02f2060c2fb017b130447d40b3a72a0364294852b124a037c4d1406592d602f44034021819622fc010806501660dd43b186331356061451c86a10d2e134a059c021019626944da89ab0eea26c43a380ef1359019645f8285016500864d7806500421dac4d540b3818222fa010c9af00ca032c05989390042035c4d44021836626bc0328021136a26944d1852b135e1b34032873f135a1df418085bb09322574459836b073906ce4d789b50d9a019439f89a5036626a401089ad0efa0c042dd849912ba22cc1b588cd0e52036429480df124900863bc8020836726bc03280d786121de44d540b3935e26d436680650e7e032c4d281fb061a26ac0c28779036626b434181f1016622cc46681e301b22574189892481674e640f4896b11f6035c05941f1935a1a0c032873f134614ac0f888d3116e21ac24c939903d20b144b588fb268602ec4d041f18d9a019439f88bf03c607c4392895d124a188404040cb819626aa0f8c36d0a664fea065c0cb127209744d6830103e21cfc3bd87730ed226344d789b506c21a0c36088bd105a48444d38243041d07c6065825d00ca26bc0f88267935a24e42e589a684bb24e445f818507860f0435a8777098e12bc03288fb134626bc17f80cf0d661a5c51c867f136a1b2c36e897d05560d9c12e898d04ce0a24149895d12a20784665904c84cf01944d786b5030a0f0c1e086970cfe1b744be86570c162544138832b1e89097645f829b03920eca065c0cb135a1ddc75d8065135d032e0fd81b30d7a032c03289af03e224ca065c1fb036622fc1e0873f0ef61dcc3b48571131a26bc4da82fd0d061b341b086c1116623349ca872703c618844ae8081124a14cc4d184b1094a128c47d89a10196064c871424383e226bc032877b131a09bc4ae85bb16dd083e1cc8345068225444b58609043d07c634f83c303e107de34b8a3880430f0c2d9841d0026006420a801d03ea008431d41ed85fa4daa06fc3c101be128a0f4c3030d81078e31292f483bf023c1e080df094615c4738408f811e01944ce41c7860650120e0c029079903663a180d8831b00ac662408185020202077c69701dd0196374806482e300448bb416d804e4e42064c43f0191047e2118c94823310dc9804101831622ba070c3bd255d035609a8ca480cb2ad403240c1883a007c060406581c2040403289f081830a3c10c40658202030403280d513ea0dd404789ab0762173c150410181c2030403280d513620f0c080867303da27e42cf85c313dd0406070810106fa04644a389390b86250a08cc37d16e20df42e785c713d5040607080d5136227e42cf85cf1295038607080650182)) (q (ReplayFast.packedGroup 6 0xec54b85f304ea10b4039802b01922b049418141015e46dc460837518820d9c75381598e0e4562064c073016b00ac040d1d3028e0d1a010c433004202048af8d76810300840648bdd1b6900861468269004202bc06484330abe49f442988510dee20cc41e80810b2a46e41e48001152e02d41f085b102b20d041df4159a4fa214482a8ac9259e46dc01b8159110609143f8886c810302bc219927d0dee0df421980af24fa1bdc1e28073010200ec8db8db8804303241a58021012e0efc7c6434b828e03241e283ff08660a3404b83bf14063d840978ea91af6429437b92bf1f210a36064828d17ba07546a0428d81922f7401d83c507fe0edc1058d7b1ada165496780b317362c1c13785a90cae2df43bc80b8819303245ee8d76819330f405780c9005610cc93e86f7051a48ec1a0c0931a810a3661e80af086649f4429885b0ada214441e86f70abe03241e283ff02ae048c0a0828d0f9645941de8be31ade2f7c6b68d4f1afa13641cc8d33068a4fc475f83df0bba176c82f428d822e35020abc55f00564c0c8978d6f1ada04d41c58aad15622cac55240c9885a0f141ff843300e600ec61e80af15a246dc54b8157051a08cc0648db71dca4fac60040c98c924b348ab858d0d3e03246d98ee102a6442a064c0c906821c4a146c09f04164a4450e415780762a5c8db842d078a10cc93e88c10dee055c6a88d570696178422380c905a6357426a828c894f051c85344a5a232436484c86da893b1bd4842884687d7192c824439f884e0c221bbc4ed103d07961cf82b50a11055e01d81571b323b241f99281236e054494d900282af157c01d805307d64bfc05a9123236e214c42886b102a2055c0ac883320aa20f4761937303ca0ddc6ad929b1b7502062af8d491b2e448c1f5815125360202237c687116a43bc2374499804e13c21cfc6f515a60e7a244c45b0a0a1a343cc446d88960c32234c5390baa3d02210c44b082b108c20a441da886373220dc5d5029a4a7c2468f0d094e088487e441589c20c32207c42b0bda0bf21eec70b05164a721e3c12715510d8e1b18f55071e3d12175c42b09c2112416942e58e8a29820bfc2eb05ca05fca3343c388121eba1e0cc2d1ca10d6e0a883ae85e317b422382f106b50efe1e28595076e0ffc52443b9988648cc9d543b5805a109c039935d028248b21d8ce9f25363db21d7cea925363e421cfc6f523110e760a092228737118c6994399871646aa1beccd71a910dde1de80271a5a4e9c0c391ed273900860ea83eb1aee3964013802086eb394c4608ad11d3d0db6223830106b50dae09a8b1e86cf3aac7c9942315a10d9621685e720dd0d8e1c58d2a86b7111c995906d05a50d3e6de803b236e3c9c2238df4869704d40948d50868f027c8bb434580aa49b21a0c44705e1097e014825e8673054411b90128027004c302431f8026144a0f7c01303dd036e00980da862b004c5424313802641c2188c01323bd0c3e0099214861b004c8ca43098026475a181c01322850c0600986d885fb004c96442f1802617c2176c01323e10b6e009906885a7004c21042d197ae3cea15ec24f00310ac60098502855b17841f58433021a2f9c428858d22c23c9a154c64b16850a862c486448533192c3f540838872020a14bc6ef0aae281c30042918f764afa064c5e101910a36378855d27b64dba064c64701910a1e15b86f10aba4f6a141c7cf1fbd020e46387bb010509fe91b915884fb135c2a88504815f02bc6af427b8b5238da138c5e7151909b6a2b8589242509769c28d10843f08cc94f42178a5a4bea0fdc477246d012e009803507e6214442a8f27043e1e8420b84470c6e1b5c02581fb053e1d8c286420f8b1a00769928a8906d21ef42d88035152e224c42a87a110b21e3435883f3003a091410287ef009a4d8c2e940af815e09a4779803518c6319c1078dd9152e085c71d9325278a1ef40f282050039085e7798035041e376454b8efd24e208846348217015e01ec05b8efb04523bba107cc6718c6085c05782691de60fcc213820f0c42097471d88a5264a2a243de885910aa07941b4878d0f42007412282050fde01349b181f10ba5097666b80ae843f00d482a883d26a62e74a1e42179de62f74778421589c611e432e40af9dda3bcc10a80af1bb108561f98025042d02be77992bd1de6224c4299119015e085410f825d1df63bfc94f814d1e1a08842c685770c021ba455340af9de6085410f873f04ba0fcc44987bd10b221542d491350f423bf41018657009a0394016807b18d2082c512929f091a053478680c3013e088405786a7089609cc69b925a84d7191c63f4267871a09e2121cc0515e1087e7768243042a3bcc03d821f18d2351c246814d1e1a480c08f42159de608541338eed1df6224c42987a71b1a3762133ceed1de6085412e8efb1de6224c4299119084e3bdc77782250dea07c4300425d8866087c780915f1e0d087e10f8104842b3bb410a8243848600946ec4243820a3bca10bca791411085610b82151de60fcc77b8eed114a080c429885910a221543de91650f1a1e842d6804d01ca3bcc1f98433107a4bec310842d0be60ef403d8c6922b2121c0c6858d0e0e3bbc74785d31df213641a7812f038e154428286cf0bbe1f0210bcef3042e087e0138ef0842f041477642159de6083e01a8a971df9) (ReplayFast.packedGroup 6 0xce61f892c310a61e9c54b800100b20ce40578131257a35ba19cc3f12586214c3d38a97000201640918851107a0f7c2198c31257a47540108341068e35dc53f8339228a353a19cc13704d21acc419805107e210cc1de8d71255a0f2c1e6833908b6119c27d84f70b2200f49eb85dd04561fa4405434788660fc495e8a9700020bf4618434198620bf414b8d4086731b0c6b842fd9ada0bae1118d6e84c7346489e92f304c6112c0b580170e05085e82a883d042e49220ecc22f03b10a5e04a814883b302541649213049a005c0458087118605ac8e440f59d6621f2067c0fd01ea30da051c55f0266344a005c0cf01ca048c02880eb0f7e076400580a3228d0a36888878684ef054480f4273826e4202124c5e11445083e01d9055107a01e419c924883d310ac0d6d2fd2445066626b855127b64eea0b8c5890519043624590f681d30c640fe40b98abe02ba041c427012233f2010c3f10042342c010814d085600ac911808301d202e40868bdd0042423c04f80af006a10ac21988a50f7a2a5c42988510b523a6c7a38f532232203c225841b05a60bac26a8f4f0ab2055429c82611e810436015802122e2039a05cc021029a10ac01592230172020c7a840e9821a00848478171012603a20b8c02102af0534847842b005648b2086c0210056376c074cd6d010700846858021029a4a7c11080b9021a224c42c913510aa1e8404180af04d2080c105804d04f203940cc819f0cc24f8c5434083821a055c4498853223203a40418021253e088401591711ca63c342c686010dd245e20abc157015e043405c8021253e088410182f31d523e442ac918710a6216442a87cb226a1e8413c8519009a06649ef415781d202e4010802b22e23972086c43302ae008405c808301d204341348021211e027c219845510a644640418021253e08840a68d711e1a106c2c686010dd22a9c2bb8d6f05d635e414b8d7e82af02e46bd410da53e088401591711a9235142468f0d08aa163442991190c02350c37486ef288a15ec6a640e980e609a4010908f01ce027a041cbdd0105039e21580b2810702e4010908f1d8210ac6a08083021a35f442885ed20aa0bf49248d7902a20574a218d4e8173498c01040b3a24201c60e7912520e5015611885e702e22a32010c3f100e2335c0388021016639640738cd700aa10cc2139283015e49f4429911922ca397405c8abc80ab10cc2139283015e49f4429855f00560ef4560923b0466048c0a08093157a015495e87bd0b52397c324828c80ab459469f805509b2141456386f10c9a3532073ccd71ca501c607380e901ee02bc038929102ae3d340f481ad1eb907a689a8859114906b69048f8c82af039c213915900e24a44074858d022e35dc7c793f923ee4aca074c07101663962073c02100e23daa05cc55f03c901c601080b302ae01c4213843322b2163405c8e4f01ee02bc2af927d10a6459488c8f4503ca3d4205cc433077a229442991650f9602e407b80af0abe06b4110854b0246050410780e7185a3a7426c85f50689039e452885b0ada21543d088590f1a44d49998cab1ec235ec02692b30ba203a407385b104ed06b645288550f4221643c6913510a6446421981ad162e486430083470de6080c3de804d0ba609e413985b103d20d7412441ad914a21543d08859226a214c3e593331af64f240268279000603940c993ad090e063475440b98866397405c8147078202ba05cc8a510a6446442c878d226a152c8258221013e18040c586f51a86080c2e98279159609ca038ce531e8e0ffc10583b700e20244057855f1ae2080c3de8b0b160a16a432b8777017101c65248a1d040601c20abc0b30042055c2169159187a02bc62a8123028206b47278d6d257a045c7a941ad886649f442d856d10aa1e84428883d10b244d442987cb0abe17cc13a83bd035a080c95e810525f650f402680030d6616c407480e7041e09dc7b18c8f1d3a1c1c8fe8f5e84ef157c1c593bf04ee0da432c420fa2a230ea0d6cd411ade2f946a78ebf068a35e42ea8449184d055e0ab8147015e157c10583ff1e8e02bc7ab8d710716080c57f8b0b24aa2c120abd30307fe394c04880af1e8e10cc93e8859226a00ac897822102ae06b47ab40b38166083c0108a891ed6109c94180af02a6489c0a08ea48167008410783411ed6109c03991590b1a0d2c0a38141013e42240598ea4869700841078f6b084e45642c69291007601cc219904b0a96027c110818b0696336c11c88a515124c4c42c885501a644d43d086b304f235dc65080c181820132059c4332522088401d834b19b608dc9218f8f151217b4059815d0b5231947c5434b997a00746c14341841e00ac21680c915824a0c0a080af08663a949a68c00851b093c0fe889b0c79083e146803b004210cc1079041015e157c93e91b7159223044298151075e459488c83b103ca2af2107c28d00420d046b68f471906109c1079158868300ec45293131f9a02cc429885910a2215411c85a922ca446489a878d20aa1e849248151068202bc2af91b711820ebc1d88fd1076a3a721a0c0d302a24464359802b0316051c1a0842722b2152c2c68221068e080c02685d304f2071c3e380c1117a197c65384a503d10d1e6bd86010dea35ba1a0c20b07fe35c41db86fd040602e432b804d0eee1de49ea428d8042))) (q (q (ReplayFast.packedGroup 6 0x37b43de85a90316214440788591096214c21983bd0ab204146f9842302c6096400e8559101e137c0aa846906a1058e69a8de9041602841018a1f27c62892082c44b0b52062c88c916509ae17b413086450e3614e406081511bf60aa450c40c18dda1d543ab85bd031e0f0c2fc401d861a139c6e64019804200040af8df7114a21543d08851107a21644258853180e302c1f88433015e34d401a92bd0f7a4bec6fc85a90b62124c00e8df5003236f454492cf02a2034c11b8dc502ca37cc38d872d1bf6157437687550eae1714060401988660ef4734926b1be642946e683450baa006200ec0210002057c6fb8d3517ba37b43de85a9257a37e44528851107a0fc421992fb006a41541de8495035e36f454491a5042e058c2988dcd1442176400e826904060414105809b0362008c50e84c509723ca200ec0210002057c6fb803507e24b3c3de85b10b5a4af46038c0b048a00747ee87ee836334d46f4820b0136080c50f41af8a52203c1de844b035e37cca0c8dcd06a21754977826304c206c427280610c8a05cc39c41af889610cc2a884d70bda098c13086450e3614e40a881b082bf06bc0578021000209fc6fc826b1bea0ab401a815f1be610a46068c0907e22f748db8ded1b7a066e0cd831284ff0ab40d780af000200840af8df30852303460483f127f22f744208ded10aa4564246859b0b3217f467f8b4c84d7000401082f0835f000401081af1bf2057c6f9826b056237d2135c021000234d45ee8ded04fe36f40d78df902be37cc6068c0907e209aca0c8dfb1b9a1dc43dd936c84ff00040108d35035e37e40af8df3056237d4214831309c613946068c0907e22f746f6847f04d648dc6fd81910ee200340118855227a1e8428c8de8835f000401081ae82bf0084000827f02be37d4178c2ad181a30245ee8ded02b310940ac41c78e3650b46f5415f84fe17840108001180e302c1f88433257e154442c88511096415441e82f11bf6057c69a93a525f607fc10282030b52171424b8de928ae19246de834f2492058c299879b0eb21d5441486f1072d057e000802105e237ec1f892bf10aa1e84428880f107a21643c684d70aa214a427a8c07181610cc69a86f7274a4bec833804d1bda16c4249849700460394212848722b216342e986bd0d7e133c2bf818b1e52071c6e687bf1012057c390853885e30fc495f8851107a41542a8827f0bc200840008c07181610cc39f8647055a4e9497d85a90b62125c1788205040637a4a2b8dbd069e3b0c05785a70afa0eac5c142f18042000421983f1257e0ab437b8ded084a214441e92fb09264e942d4827f0c8e21543d088590f1a178402680e5090e45642c682f1015e0d3ca2b820b01422892178c57d099e1af42e942ad8002008469a427f800200846fc81afa57a34d20cdc4e509c609fa0b2c4470a9a107c32240b38bde11d2025c4290bc21924127822f02f6505c5748a9d0d3e16240ee834080330984632400b848a06bc0b240018002012c53988ab0032009401a83f108660ef49f493c50f7a214c428885503fe08142d6883d0f424bec00580488097000400c804b06720d1c15680b31942328c012803507e210cc9f493c50f7a214442a85a920aa1e84a2b80491cb2066c7de40b3a4e2088421291570b322ba434f8649004a041445582130e0a2c4c1788131015e506405942ad804a04144558213024632247a6847f1a8e3c348b68599082e0ab47414347884a009408288ab0426048c6598f8f08fe351c786859b0b3233fc28f82ad895a468a025c2ad0096006400088ab024649c41108025006a0fc421993e910aa1e8402480e5228e006c68842f19d0a351a156c00119ce49c2025c00124e20ce41a3401980020094082804b115604b453980af05e20ab4938822106720d2c06e864917ba0064729434b87e210cc7b88eab0dee429495f8f9285e30fc42198f471d361bdc85292bf1e9d0bae214848319a202ca025c2eb055a00049388221004a0ce421993e917ba1ef47b88f6b0b521784324842928ae186c0258e5285d70004012810517ba3d1a156c00124e22f749548f6e80030d746bd82ad084a0bac19c8d7d069608848ab859915d21a7c3748649000209a40908d6f026e0bc40cc8d7886970ab41a5800086bb000415683f10866121c0178825166650ec09680af191a353a1a3cf9504523d8a000c2ad05d609a409083391afa00045f28d77068e20946bd43478846088432485e118fe1864574859b0b32093c8cc858906810bf61148f5c800335dc156847f08462f94175826902420fc421988a518622ccc42988510002008c0919119107a4ddc1f0858d09260bf4374869f0c020d1c6bd42fda2f2336405781251a9d0bae17e82eb055a0d2e1f8843318622ccca1d8023024604b405791491a9d0bae17e82ad07e210cc5f08d6d17ca35dc452842308fe30c4599885310a2000401181230f4e446441e937707c2163424982eb1af6166c1a3c59919990bae30086e922f2336405793111a9d0ab6219834705d60d741108d710052215c6bd8649069620ec05782ad044203746a0434b869635da00cc5e104420fc44528fcd10a208dc793916111861a7c00c434b868e0bac1a58d7b0c9210a48bd835c85d735b4175835d9e4635c21a5c43310ae35c21a3c3391af90d0612781fd06da4bc2131c09504c5) (ReplayFast.packedGroup 6 0x36a19ec67d27ea0a9a06dc0db0945041e083833d06fa42ec79643b1827238e472143af875e39cc78d81531d8d0ebe09c8e3f02aa38d21cccd951e1e383a083c107205e3cca1bec55b0aa63caa19ec56317ae155c79a43359fea154c7fb432f8aa238c2194ca5d14c21d0452f431f97822efc3a28b8285cb290451d832f14bd0b6e52082e514bd0ac61588a4085a30cf451a42b194ba1d24530429d94be29743a78a4084ff3d141018d6084932db45b08335171500860108b8306522d9a0f1c02910f5045e08b829d1ff9043e0878b6906522de20cdcf5b0b5609fc71040bd9c4202f471141858c1e0c04872415997822ef43a48b82822f0ff41fb8d9a820f041c168401d803a08c408b815900da19240b88d1082d328f413e406d805610b48978a9b00d90566545801c810300ac0a0912e803b020400e8f7480971bc406a838f02a24ee41a9401d810237bc6b98c99003a10a42f9827502b23d9c0258f49278e066c72a4159810235cc1fe8def004a00742f083c507fe012c7a4820b04064f1c5858e550c8e0ac42258f7f1ef2155c3b884351a262c14429825f02460c7c41982210c0504f67a782231ebd02ee0ad81310579012e2f98275009500760408d73003a02047bb401d810200746f740b7a72e078c428401d803a020405b8f7907fa154421a8025017502de040801d016e3d9c64c8158816f020401283f9016e3de421a855101770c2488e40b787f20f140408f49016e3dfc32383ff1fe102de1fc834b015e4294750855d08b201f688d8c20803b020405b8e5500fa3d9c1fe84390066009409e8f79017602bc0c28ea10aa2109488e936f272e088442980e5005e2ba48b2801d1e5104f621285e105b63a8461087a50f4e4154429885d046e09247bf83fd27f901f672a8033087219246498c970bc20f141fc807d11224fac0b68221015e01dc07c8f0f184205440918ea1203e0db42768417027a4a9a05bc08102d202047b385f304ea02da0b4c44b0c92096492f871b004a0fe40b48f79086a154426b8375252e054468c80ae82d3198c9358f7f015e4a4c09987ab0f4e1cac83a885302d23d6203ec03307f20094880807d23410dd621a881308a50076231801c86db0eac61c4367a46e1a4206ec4d9025e03721aed11b230d0d468c6808a82b317cc13a8158869f00cc05d434b955e4c321a3c7dd0fb61f2c82a931486832b5c9fb43398ac6156480d431d844631ea189ce510446393a188c1371a250c267a482231eb10076374801c827b0c9c13b87390eb9037637893db256901be097888a80ab10b41188055027a01ba02ac42d00a9020606e82690426012c04042bd8ab6326a13fc12f1ba5037606e808083872b1c3ee40dd8386498c06e426d829609ae214823123a60044138413982b604e2133c57905d5070e18981c283f7077c3d2416382d60672074c137278102f62a98e28810302040008f80810302040008267007609b409080e9017a058c32481fb1aea3a8c7c180250309058e6c082a91d5e31d47ce40bd84d602f432485e1000231d40b187a51aea00947f38058817b1094188803b087e00046ba8ef5017a3e0a135c42522b2048421f800119763604154923918ea0094902831d26c103a6136826704d609fc00082bd007610fc0008df11dea3a8c1198153025203a20fdc42522b21784223932b0eba1cc40fd427f800209fc15ed16f1be109fe0398ad11be109b6133826d267200047b480011eb604dc2938d7484db09ac13680dd085a4a0a074c0e9050509b699c83ff04d6192413385e104da10b4119915715d21a7c15e426d80e6026452640b7845e02da135c00101023d2a133c0810002070c1368e56838700047a5408180023e040e18267005a09fc03982690101099e13f826901ba00ec03980011eb6088c09b918300ba1eb43d2913520aa3b0c11b809b04160aa44fe82671b6209246d591e7234a359409d8d548387000419c827f04d2070c039800107fe026c18441c38386000499c83650b1a3da41358d74838700047c0864704fe00ec039826900020ffc99c820b0552287404f8f5b1ed23e246ba86f1071a3a5c5878aff08c6070c0e480ef09a50ce61f68f6884ff17cc13f831380023d6c11191831ae90c2610582a9143909fe13f830900023e12184c11701b90bc68c08f44855b3d6c1b192c51e050aa61548d74821703a408542a984063d2a06ec0011be102dea2b80dd0d7202da13fc0011cad09de17090ed21bd09ae01390830a31085e2f2848e838f108c18441b1844206be2c6921c831f04cc0988fe482cb04dc0968f391ebd058e82a8f272492105c13b415f8e621f62082c1291a6613648a8848881831abc3598534804328ec0df8b72803b154488240198b1a5172000c02108660fc4000815f1bee2294429885910a2459488c884b20aa20f400c8d35006a4af43de92fb1bf216a4249801d1b7a2a249678c432452054411b8df5083a05946f9871b0e5a157c0608dfa803b00840008d3502be229400c83f110a220f421992fb09262f746f687bd0b524af46fc88591096214c8b28c0d181200746fa81051be6108c573848b1e1a17a490b921e820b112c6fb855f020a09641f58dfb275e37342768179038e1532082cd35031637a410580a10406287c51285710cad0076010800102be37dc69a92bd1bf2112c452801917ba)) (q (ReplayFast.packedGroup 6 0x2f4035826d1be901ae05e80bf003a3d7c035822300023db49aa87a710a6514480c406b9ebe06ec069806b03b23612035c3f92586214c11d87a702563c3a02ac0bd017e0154035813d1fee408c71180291ebe04dc0ec8fb10446017c3d6882101d20c640b1413d817e015403580bd1bea02fc05e8055027a3d7c0b28001201d0596014855d0de204dc188840310f504f60358e0f1ffe05940358e0f1b2a22ac7f64055817a3e0c05e80bf003a04f40e780551c55073e09e82a300aa3d7c41c81cf1bad0a8e5198e2e839f136414341bb83b23e9209ecf5f00ae20e40dd8223000201743d38853039e04f415b900e839f4ed4a238ffe83773d7c0dd80d3039e07647db423b83b23ac20e7c43700520c420ddc05710723d7c7ff86f1083104f608d903881a707647df40bd817a107409e80d30e7e00747ad82a31eb60e3438e8b8d14c206d40e740bd827a034c7ad838d04761074134871d017e1cfc00e82ab00d6388405e84d727e61bc446b916521021404091846302c603e4061923f03762e32155c71d0556015471042ab9eb6154c9f988d722ca4204519819a847704f4069823b063a3d6a151c73b22d2440c39a90f105aa19a415f837c8477107409e80d30e3a3fd419a8f5b27e609cc8b288d6827b034c09e8f4a82e70ffc99c8bab22d2440c8788b2281a7107438e80bf0e7e00742ab82a30476117c39d91690e6a4ffc171835902e619dc36584a30af2034a11dc4590546107405f873f003a117c39d9169257243c49ff817307e2155c38e80012612367c42c884b27e6362a069c73f06262dcc5ae8ae1176e0e341c882ab04761acc069879687e3110401383f917ce16341f88e1e88bf116420e871d08be119e0008d7288bf0fe41ff8baa88b300047b3443d80023e82151c2a3017e04f402a8de8869b14545a842a3803a02fc20e871d0882155c15181d91ad90a8e39f802508ae344c42988590f4e212c02d822105463d141a683430ead0a8e04a8a6122064ffc151441d88360cc21e4c3f9223d04f60ec80be80ab024402a40bf987a04f420e80bf087a395c11e8f5b071a37c411183c8863b0c747c0443d827a3da205fc0bf027a3d2a20ec331027b02fc05a813c872f0e5c41487c301d509be21682310bce0d9430d92ab0dba439209ec26f1bea02fc137801d1f263d3c72d823d1eda3d7c09e838d079320d49aa43139782440c5c1426f803a02fc137841d07920c4c215c0011bdd0c4e21a855708ae214c3d3842b1ca60c4c9aa442b886a155c22b885120aa214c3d38001047a0c2446743c9883a1c742ab84290e7e3d1c6f48e4f00520f2457e441d8aae3d4c6fc8f711cbe00a457e827d84463d8a137c01d04fa09bc7c984371bea3e2c01483111ebd09be13e843504de36f472c802906223942137c0bf0e7e106c38e85570316007413742e580023d22137c09b14aa298439d9169220643c49ff936706b2499451d8a4105ca28c45098a2504de0aac17c8397047e058464385a0883700740e0427d803a09f205fc0bf012e015205fc267017d0f261108515241d0e6695c873521e2311a199c6f107910cc600e8f86862f43c45e043118aba0c420e0c0011ef902fe05f8383062e0074215827d07ee1164429885910aa1e9c419884b0f4207046de8deb1a6a37e46fa8df3004e4ca4a2a871d0de2172c3aa41c1a6aa4bdc0e082210b1a185c3748757064e04dc7c5871d1f1d0c9e7af871d1ec502fe05f83179eb60c5c6ba8f831be23e0401381370de21c5a18bcff51c1a0cd47fb86f109ae106c1e440bf817e1cfc00e83170e761cd417090ab0cea0c9c2da8abe862f02fc00e827d07ee0ffc19d427d88564ed422b885322ca3d5c7b68f6b04e637b205fc01d0e7e103405f82db21ea3f5a05fc01d0e7e1034134821306161ad421585f304fa0cc48798697217a471438982d705de0c5c33a86dd0b6a0ccc10e801b002202fc010c18b037e00841b043338e7e1a5c38986dd21ea0c2c11086130c220c04218845710a61e9c9aa83330732130c37e4399883a37aa199c1bf004237aa198c31f09860fdc199427d803a1cfc206830b0d7a10ac9da845710a621643d39165109609f411783990dd21a5c3aa87130dba0cc47af871d1f9d0e6600e873f081a0c7c2619339066509f609181bf07320c7c5e086e90e3a09f480044339602338c598436197062d245e08361072e20ac3f4822a8857155c2ae8f8a866f00745c492b90e6a1b8422691ae86672ea45bf874517550cc61988a93166a0ccc59c433186620d2419b8b5e86632a7c1988a98883b2b0c5b9833316cd106e01280291b2510662ae841b10f6100c20c441b804a00a46c48c45050e366220cc55d1a250cee5bf8ba70e922eaa168ca2d05a22902137ca25148209bc518410f821e0cea206c73b0e6a0b5433490fa87e3103420c40db893e036a074c22301d1057e223815e87db0fe424c43dd8aee0f721f5c43d0c4d0efe09d847281a319dc068418f831e314a06dc449077d003e00780da87c310a43f142e785ba0b9a157c025118902a615780a887bf0fd429340d18ce2034217ac01d18c90ba617a8652848f014c12342e785ce0ba21e5c13714ed04be1e08137025e37421e4c13710f50f0e28b857e8783381475c812d1fa50efe0ba9014876b02bc78f433b97162aa419d8b6c86fb0e3412440db88be) (q (ReplayFast.packedGroup 6 0x6920d4cf5f1c5e00a4098805903761eaa0c7c38f0ac6383c801811910b615b40e1412b80d600e402a801d1bca3cfc78d8029086e39042c68be707f2359a069c03900aa00740698f5f025606a40c78131024e375a0c7c18f01af00a406b41a980024062095ce0f2006172406b80251b2903761fc8be681a7379479f8f1b1d1e3d7c0958d3125ed01ae01c80550e7e041c2bf806b0466034c39f802b1ebe48ec1c78b83050a09ba069c0550e7e041c01c801d1e7e3cb479a8f1b1ace10dc1fc80811ebe0374747406b80723e0c0b280d300aa1cfc2bf81070072007403584371ebe0e3c18981af1c56308c3788bbf21e604d4561871f071e2e0c39f800102322954143885b052a0a1426a856d16362d741df80d50352078416c82ef019a128c5938bb6835f04c468980291ed9063e0008e1882cb015401c811b815e3cb2069c0550e7e15fc08380391072053c561406ba00638bc81c802925261e9c429811a80730594931803900aa01ac0b2818f035e06c439f836307661c74214801d01a506c600e81b11c4d06ee18d81c2836300747da81b11dba0e542ad81bb04424d543d5831b1eb6070e8758cb683770e5439f8f5b0766088c5a041b199f6436c9bd418f82ca087c0b28055007201ac0d7818f003a3d6ca1581b0831f007401c806b02ca06bc02a8f5b03621c741c7855b0e7e0c4c0dd822f0852007428a90eb031d06ee00e8f5b03621c7439f845d0762060411784290a2a29ec28b945283630e3c2ad8e2702624bdc3d5831b196e05440aa94431db90596035855b00aa1cfc2bf816300d600e47ad838f00aa1cfc2bf855b003a06c421682330a2a0594813871d170e335c740815b06822b8a0b2c73f003a3d6c1c7855b02ca04d400e8daf02e6335c74341b1835e01ac01c8f5b071e015439f857f0ab600740b2855b003a409c71384d7026a1bc40f141af80723da20b9c15b286247a415e41658e3a0c4a074c73f06262f041c190f127fe2bcc59d829e80d7015477a803980aa1cfc00e803904d201ac2168165072a05cc38e83b301d105ce01c8165000201ac2ab801d02e60b0442d856d1fb23afc6858ed282e700e40b282690aae015439f857f02c5059602a80ae827b4ae439a86e105a503a65c682310a2901ee28b861a80d700e413480550e7e00740358429015e0e5422c807b0e3a0ecc069c399171901ee16088530f4e000400e8e1d04fa4d52035c0550e7e00742bf80af058204f4429871d0f4e3dc46fc930d1f1d00e6035807b0072498c0008dfe807300e466b805500d601ec0698039015e05949638e05003a1c7439f8172807301ec10f807b00d6015400e80e9015e08bc01c4145871e092209ec5570e7e04f201cc4290e7e1c742ab801d0a2a10d422b8859109600e46df838f16121d5a01cc71d0e7e056c01c818f071e303a074cde71b92465c0198d3c81a701ec035855700aa1cfc00e80e90e3a06bc6fe8f010362034c1d98363171a45a49b38add028a055475641b19e020074730815b07660d8c0b18add26ce063a0d7c01d00aa01ac03d80e9035e4b1c66b8e0a835f007402a806b00f603a410f871d0aae1cfc6e08ddd02b6380c1c78313031e440c9b38adc831f2b941a08b8c82cb10a400e8d3d1e260fb2074ce13043e3ea203dc06b0aae015439f801d0afe01ec07480af02c70ecc1b18b8281d3155c39f80af02ca155c0748df881a7155c39f80d31e023ea438e83630625034e2ab873f01a6058c0b2c71d027b2f04189873b22d2440c39a90f1071e0e1c1c08b730d962bcc09e8ae082c7384c074c09314a9034e39f8f1d1bba1c7421682330a2a2f0203dc5570e7e01ec06980e8827b05540c99113000229ac40b84b7098221ac5db888f176503a621a855701d23eec7318f0902b6115c42d856d01aa3d12074cefd0aae275409e407b8aae01ec39f80e90e3a2f0435b873b22d21cd49ff83810cd219d457083af01a33eb400d80d0827b04f421a855726f2214c428916520aa50c474587931cd904f621a85571b1e34f46db8d4b071e04d4216823309ae014c0ad81c3034903a621a8e7520023c740ad8d991cf21edc18d80d51f9d01ae21a855700aa007403580e9027a00a40b1818f015e059406b418f8052063a0b1c0290aae00740b192c7015e035c09881af1b15058e014843502c6344c0988d8f035f463c1f64163805235ac1fc83c903622f9a09ec0e9087a10d42ab8055003a04f496380af08ae214c3d38fc71b2204c4787413d9e3a3664012813d1a2503a6035842900ae10d42ab80550e7e0074074871d02c6115c42987a726aa088428a809914c100e621a855708ae2144407905500021c7439f919702b600dc01c8ae5267a14e429d8ad727ee090426d86b309362e3443883931021058e03584350aae0154778845710a2216c82a856d02c6399409882bd02a2510c1d74163a86202ec6c440e98aae00740748162831f3c24689816582623d12074c029086a155c00e816508ae344c428813120aa39b4a1880e882cb00a47258afd04420fdc0d78be682c710d478e8e7508ae056c417813d82623f3a074cd4b1b1e02ec098913880d7155c02a873f003a15fc03580d38e3a02fe5e0910321e202f62068af280d710d42ab8055003a01ac01484350aae063c689406b9e3a40040998d99004a344a02ac0bd1f06015405f887700aa) (ReplayFast.packedGroup 6 0x4f603d8f6881db15f407640ef888603ba076c13b039901ee076807b021f00047bd40ef804a0d3a076c0ed00f601ac07787e1021e02bc0008d730582216489a85590416080c58d92090aee3d92087c58d084e10d40a5854b0442082c000810f08ae410c42991190c021ba409e8da71b4a15ec575413d8002080c58d857b1efd043e21a854f2822052c2a5822107d20f4422a8ecd021d047e10192091eb103be03d800100d603b408e85512776214c8b2911901de3d6208ec0011eed046674c91d108c60fa4228410fa3a2375429040efa8ba0ad424e40ed80f6082c0008235266246fc57740bf82d24afa03dc07b1f0902f611a8a1480f70aa410580bd031603b403d80ef09ea052ca0887e108fe15e455383e90b1a2c5405f86e90ad2333c3008887113222dc42481ed0ba503be154820b01de40a47ad87150dea2cba077c57d017e121c7ad82a90416062c1e291d1162a42c459786f50ad2221c411939a81db37c46ba94211ee903a609b93bd03ed035e336867a817f082c1548b1a817b3bd405f83c500d6035ca08847f04160aa405e80e9254603b4533819f032a2c044018ada81db12d458c852b0a5a2cc456d83812191035e1e2806b01ae121c7c0855501d3082c1548b1b017b2c5425684c509862c6453380bd1659035e55180be81a7056c43a40bf814202fc0428d38817f089c0508235145902f622d846f280d0216101820b144901ee1128f5a801f006c007406b9f0601860008f7880ab0d746c640458bae08f42228ab30df61704314402180c20c32009c0130e7e0074010807b008a1c7402a90f104160aa45984055803a1cfc05e8039084a015439a86e11435011603d801d0e7e008400980391a3e34847da806b08fe36bc022820304163d6c8788b31071a1d1c58080ef165901ae00e8fb50e7e3d6c1c68b831b5e424c1018b1a8043004c198871d00d6156c77a8013004201ec00e873f21e20cc438e8a61012a0baa035c01d0179008601c826902420074010871d00f602f402a86b700d5015639f8bd30ea21d345c6805517a101ee010871d0026007405e85531f0101ae23f8045884a49ec46440218662004e01080390e7e021400980450c2242242a581bf07850116016819109723a62009c085003a1cfc01090f1002600e421280450766082c0508a41056228941b190d500f609fc30882d0808b0214000801d0e7e0084878801308361c745308579003a1cfc87881c9171a00e4212806b041601141c682f10865021600e8557017a1c740e04021803a155c20d871d017a004c01c84250e7e00040698021076615fc05f847f010a2e2428a813d00c61182010c039003a0214212873f00421cec8b492b92206145417082d50c2a02fc031925d0412043c1788b01165a1d3c59740d38e7e007406983b3014202fa069c5790072109439f801d0fae0114010873b22d2440c39a82e105aa02fc19b86e1040e459c92e81bf18b6043c1e081f8817f1cfc14e840d05b5021625d84c3243500865c481c90651004e0108557007210941e2873f003a106c38e80bd0afe13d423f808521e2142c28b8bb5023e2b540098bd10d0e02fca018b6b05ee11ac432879505760d2406940bf803a1cfc878803904d2109405f80d3845e0d3205fcb8d068600047428d8b07fa0cea042c0390e7e109400e80850e7645a495c910327fe145416a90ab0c2a08cc92e82a501324b1c05781451eb1021601c873f084a00745e980bf14c2035c5c44013884a43d407780d300f602643088013010a0a7a06bc28f28a50156594867d0b362322010c0210e3a155c02a40d3884a43d407782a70c2201ea05fc3c521aa131c25d84c3095e01145b58a6d176a2eac5dd83f30d1e03b205ec73f017d0156134873f003a015405e90f114c215e4035c1c9171a06fc56a873f00d60cfc1968b6b16f61a8c42240bd803a01540008039084a1cfc02280bd22060a7404a844d027902f653081c91711011620690d5098e12ec261807b095e2dac5368bb517564fd45dd8b31008a0ba202ac73f01d20c5c02a407b8976130c1e94021845e008202ac73f14aa0a3c05e831e804300e42ab85f304ea007402a8579084a1cfc28a807b0e1a09a42f98b49178229540bd85990042500c0de8b6715860d24193402194aa1cfc0ac86b521aa43ec67f94191d2a0b5417792570041015600e803922de109439f8515023205ec2128557031601ec39f80d30dd2166c0c290e501ae105c36e80548233000470e405580aa048c08e8c5681af1cfc0db81b9067a0ac2069c2690e7e17cc5a48a5502f6439436e8b7325560a141408b8316360cac17c836080f71094a29406b971a062c0e281b714da2b9417d835f019a0e5a02ac1991f1d00e601c8f8302ca01ac39f805501a6035c2b181631a1601ea06bc16500d6015439f857f035101ee21685e7046201ec13540d380723e0c01c801d023200040d780d303623d7c06b818e836300e4035811900aa1cfc00e8fbf072a0ecc50b40d79c3204c406b41af80aa01ac39f857f023206a62b1873f02c5046602a806b007200746f28f3f1e0a3c6c53c843704bd01ae035821f007204647c1412b888a48a208cc06b00720074069812b0ac63d7c1c7818f035204640988e410b1a10dc69d80dd804e037208cc0390256007403580d31ebe063c2b1838f0352046442d856d21d6))))) (q (q (q (ReplayFast.packedGroup 6 0x214442a9055030e1e8473c935323ba4ca4120823f019a0bfc0b640879aa600cc1fc945110a6215441987a1010e00ac8de408f801600f408e90411aa6023c05483f915a23bf44608eaa81530fe47a188c1250241dc775408f801600f408e90411aa614a4019843900a6009c1fc83bb28a2293c4288bf902b2023c3c78e7926a6119410281ff019a08dc120816502da23045688c3f0152378c52c416d98ce43020b2cefb11820d6c940412f9e6e46dc81b40eb878a3cf4748945a807b00f400583f9003a10ac66480eb04c60d2c05740eb80020074a1c9010817f06bc8af403d807a0594005842b023a02fc0e083f9086e4a5c0578001012a514442987a725ee060c09740bf81d604741fc8437252e3bec08e83f9078a025405f83ff01f205ac09d836d1a4903ae000901c816f009ca2a403d801600f40758f8f1cbe32b421c8a4f1cf205441fc88911dfa32c405b816d01f23e5c97b812306d903ae6fc803d80020594005802707f20eec21b842b00a2332401e945128aa16442cb81a310a621445fc87a720aa4bdc0f09297026e119427b87e50bba08ac3f387c3101a0b1c1678c3501d6023a0f0c3f9199239dc0918463011e21740728237258246620ddcdd9236e37d20b2c00b00c350e4215400b85ca119c030800b02ca30540dd4165a5760472030c0011ece01840b2842b000200740058263015e07848088421202e317c0f28ed083c3002c030842b02ca098c057811d084207948a681e30ab207820f1cd4707d2000422988530f4e3c3c0928ea083c3068c1148f5e82cb11642158061001607e40f080af036e078c019800102ca3de20f0c1f903c239620fcc1f9036e2944110824f0bda086400d80111b0d07e672c801d1f1a0bf452841e58846139c236406180c211620d9c70b0c9a016a030c00b00c204742158001052e3df40578d4709ba214c3d394371e1d01860058061023a00042158f7d09c215ac74481230365078e270856b1d12048c6d08f0e83c33bdc0e4c3fd060e4cda030c00b023a000472a806100660724057908d236d0726a0c80011d424db482a88511ac5071609c8a448373108c2468cd08017002c17241ad8ae21952082c15509ae154421b83fd09ba0dd4429885119ba1c8c8b287cb101e176c082418f85224db2005c00b08cd060e0b5816080b7179c8ce400b88b2016c00540a391823a9a043cefb11823aa203ec1dd0431016e03e8cd7042601f402d8087020202bc04a818323b2028c6fa41838202060c05740a387e615440f0405b99ae028c043818f07e64b1c93081d90c9a016c0f0418f87e64b1c0f0855124c238b2051ccd71bde021e0128001010e3e7c7ac4087886e021c52980ae810f0254000802500ae10dc27a9261049a028c043816b017e04bc0ec864d031e06e468940a3802e4664087407d886e01f405181ad015e02e49f3800110a6459488c81c51b86079473341c5886e02bc9f388532232459400080b9184a10ac213802d03ca0e7475c41ada08a10aa0c1d0451bdd028e21b80250146000472a80011926325c0e4407d80fa060c08781b7000237bc0578001213e2b441f488c11d41060e000818322de37ba0c1d0451c3501f60e280af000200bc07c84871e5201f475040bf80023b4403ec07d09b9002e00580bf035a078c0c18efc8127024c8b540bf88b2002c0fc81e3017e02bc0008def03da2af20fcc00b03c6060c05741e384c607020d6ccd71bf105861269213002e021a060c42706022cfc03bd0b123a1002e22c81ad03c606dc03b8cad1bf2062c1fe800b0392154426b80c080ef01dc05fc01d021d01de0fc81e3004a00cc21c818b07fa358c992800b10a24f2c05f855109ae41540ff8205018201dc0b08369048a1fbc645879a816f0ff401284390aba02dc9fe400b804a00cc21c83fd1ac64c94429885106e24f2c3d3905503fe308403b8369019a002a0fcc1ad085503a611480e883930094019843907fa358c8a981c906e1078e0f18439035a02bc529842a83c706b427a8dbd08f63c3c3d38853248a38ea0d6d045035a07e4057855f03c610e4460922907d21ecc90d91650735078e00081e283f306b40fc8c25015d07e6057800103da399a0d6c213035a07e40008ed30002007476841f9800202bc0f1803303f22b4480e41f9884e00747b08d01026a41fc231849108fa452c176901683c739f400e8e7a835b06b474781ed03c506b60169224822708b40fe81ad02260c320f6c55f248a214c8b2911903c9078e0008eb883c34fe493c878883bf45a411792aa83074a543d38182839f415442884dc8393077c42841c5886e294a0d9c1b31e1d04568d3823d113e0ea408a41bd826a15540de41c386de0dcc37241bf89da31620dec15b089e33e20ccc435033106ee0008fea8373157480d405b8aba0cba022c227008a016a0dbc0011ca906c632b801d0ca906be21c84351b8d011602287ac835310fc107419988723f020c7c551025e344a0c2cc6f00b90416082853682f70b947a5407b82f601ec172417b80f63d2a0a2c3f525f504f61fc8dde817f1bd409b80be80f704f403d814508b10116451804482d34e343d29326827b051409e4159804e296a0a2c145021e01ec0ac4145828a3e12021c2df05ba010c181416587fa46da0b1d20b031905661db8595267249a20a2c07b0552082c1db85951641) (ReplayFast.packedGroup 6 0xa9e0008cf0854b000479842a3800231da14fc00118f10a760008d22852f00046934295800234e2148c0011bc10a2e0008dd2850f00047144281800234a213fc0011a4109f6000856684eb00046d6427180023e12137c001201109b6000902a84d70004819426780023cba12fc0011f6509260008fa2848b00047da424180023eba11fc001197508ee0008e2084730004812422b800240a210fc0011c45085e0008daa841f00046c9420980023fe2103c0011fd108160008ff683ff00047fe41f980023c5a0f8c0011ff507b6000902c83cb00046d741e38002409a0f0c0012069073e0008f028393000479941c580023caa0e0c0011db506ee0008edc836f000475141b380023b5a0d7c0011dbd06b60008d5483470004765419d80023aba0ccc0012015063e0009006831b00046ce418780023dd20c1c0011c2905b6000900482cb00047d54159800233ca09ec001201904be0008da8823f00046d8411d8002359208cc0011b0104460008f68821f00047c4410d800235d2082c0011de903ae0008f80819b00046f840af80023e1a051c001193902860008c9e8107000470640618002380202ac001183d01360008e56808710a4030403d82a6415a00cc2391151002e8508ac503f90006233804d007a002c13480010032010c7059339044e080c0d193c7210e468421884351cde08dc01883511fd9010e01e800b009a010c1138d8d034601543d684051fde44ac0f885fa808710ac00cc0cd005a00640418cc10086028c0008c99021a07cc038408380020ed41fe803d0016000402685f3009e028422a4019807a002c000804d010610e41fe845510a63ddc88c842722b200647ac4083815e028c00080831ca902be00083b5000202bc7bb40b98bda098417a8589080d02be000804d03da3d62051c0a3007a002c00081c109ba214482a90211ca9028e02681c10be600f400582690ca200040428091076a1374050c859226a047a026c0011ae6043c05092630099028600e80011efa0ff401e800b000237bc21b800104d20c24508404d800200747be80a10002033405c8f77007a002c051802d040600047bc83fd277621543d0804d01ca000464b917723a6024409180af15720414231818d1d4102e605080cd00023ddc13a80a3086e000464c8449005a45dc8e983150122048c26a924b0172046206ec09125190286050803d001600046f7801d10c2000413483090345028600e80011efa00f400580a1039e4082050c0011caa00f4005811d04d2082c10180cd003a037405080b9010a06b450f40dd88924f74212827502ea15cca33924b22b1033601e8458814700f4088800a810b09a4042403d88ce009c01e8a81014600f413481d5036d02260b5819d231604ec19184170111028e0008d73019a498c06680eb000200747be811d017210dc06e858d085a00041188c551516048c0518ea0822309a405a40eb987a03360008def007a106c0008269004e0fe41848eb481974c7438140bf805602b40a0922308224a648bf90f8816f46641448270811f194403d408b805605049f780690822044201ec2e5011e335c01e40618c9a1c2ca0d85770c3631ac145851d0b0e085a01ec08f007a002c030801d061e022c000886101520ce49bc88530f4e10ac97b81311eb1022e05783c5012a093411785e70cca08641648161002e077404584170af24724214861d0a3a12042d14061801600040308f7a812f41540e2408f811e08b401e929f011f00f400583f9012e023c664801d033202dc05f80cb019a392ca0988530f4e4bdc0988e6c819b514442987a725ee38ec0988e50819700747238e8d28a2214c3d392f702623d7a05fca4f1cf2054405f9443038902fe0e48ef8816f0fe41338cc8811f36f404b800b011e00cc1fc81ba811f025c01e800b011e10a401981af004e0fe42bc845517f221442319055254a37d48d28dcc815310a40d9408f801602a4047800b012e02fa054d1551bed025e01e800b07f210ac6648001003a025c73e83f908521384a2888530ad6228204bc3f9199210a427083c5087200cc5278e79012e02642b582af015e0ffc0ca8a46812f0fe421c8cc9085213842b788a1267d023e6fb801d1bf1021e35b80ca807b00f466b8087007a002c0478097015200748208e490abe009c1fc83c526ca1e72054c097011e021c01e800b208202a42ca802707f20f34a2d90951c8e215492240a9a082002c1fc8027078a00749b283cd212a21549fe92450532393204bc08f010e00f40058097003a410401983f9015202dc8db8164816f009c1fc80ea81530fe42948164812f354c005408f810e00f40058e59006610e400e802707f2023c82091b9025d023e21c801d011e025c6a98f371dc6293c91440978872009c1fc929b02a24df473c80e50f663e6c0c6408f803a025c0a3808f1f1a0fe483e408f8872009c1fc909510662154863813c810f047401e800b010e023c72f40a387764de40518852811f023c119842d208200ac5688ac1024610dc01383f9077638ec2af927d10a620cc1e6858d1c66028e8b284d924b20d12047c3c526ca02da043c11d007a002c1fc80332082023c04380a91e7e063c95f80a31d1d02a601983f91182503c8db8ee90147214c5478854810f00cc00583f9010e02a48db8ad1014502a6019843900a6009c1fc83bb28a2)) (q (ReplayFast.packedGroup 6 0xc074809d044e017494587a520aa414c04285ed0e5a111c0c681a302a64f0c03a8319046e0a848be405d80ca017204ec06500160592032c049000600740748447011610fc03281c102a6049406f841502ad0196024800b0006013c1138065284206b2027c19d05f60462024c049076a012400e826f009203a4276800b000600740e1813302ca02146838151031a013c8834085800613d402b800b00e6027404282108093000c005801d0092099c060c1cf28420472024c0030016007402480c104be28ac13a40c18006012409984f501d213b402b800b00e6027400e80c1044e06140a88d07056e0ab41d987150fbd03060018049026613d421f80e909da015c0058073013a007408c910702a2341c7aa86ed055a30aa024c01d0092044c11c4049818203a4001808b0bda2b9c0978d8d0f5a1e94410905500924922089c19501d1030600580e9032a0902024c1510225000e082818700e6002c04f801d009213d407484470116000c825820b05520adc0608a2901a71bd41384003807610fc069800b0092018414a828b245647cc3da800310fd02160d8808481a70334074839f01150126074804905220bcc0e24049809201760b9816c809305c415b801d001605cc120812f03660e2c91587b9040644d411c8037844a09e2005c1050016015c074801d00e600dc15b82db00920174137805709ea053c16d8099056e007437a80d280bb002c0748037056e015c16d812100930074024808b045201743d28193088e10540b64193a0aa111c60081b3035a15ac270924c8243037c0db4049838209d417d826e806f0074024826f01d20adc00581c3026613d402b822925161eb43d588210636071c07480370d760ddc14040378016070c04580e9056e08a494587ad22561bd41348121005e00dc0fa85d51f720bfa01bc11f052e00da024c00b00ae01cc0748099056e070c09984f509da007421f804904ea4a5488387ad0f5605444109075037e341c18c871504d615841c786f106d6385c521835308c603940d5822104b9012601d800b00ae022c07482b7038604cc27a84ed04521bd494581850f5a1ea40a888210f4206fc683831923620d4c08f8197032600942ff8049005e121c98c41c7a3620bac06a41c381d206540754113856e007411c822909da015c0df8d07022506560e3808a822708ac18c82de8017022c0748447032a0a44089800a832b03a422381c30016070c0ca84f5003a03a403982ab05de0adc0a786f50132034e0698a0c838703a40e1808b0227109c22381128387065400e808b01d201cc04c802f090e0a6415582b70dea04d405684f5050e1c542b0838f14ae283452181c314164a3a0fac1f506ed0656074844702e205cc005823a82e703a42238415011505c6074808b090e41fc11d80f38ad606e2074c10500d603a4045815b01e605c409281b682e3007415b8271088605a488381ac81e7121c017807301e605c409980ea82e3056c221815701de04320abd107025d03a60458157090e033483f810504ca03ac03582b7003a15540b8826f04ea1ffc0b9825f01d209aa0b8d3ab10e64154a1883b90319055e0398157019903a63258170808f289c0fd9204806f4a543d590750f521e843d290550f5a20840998025006608a437a9051080a1024883931f006e03a42838197032a0d5c02386952185022e045811085bf04c48d8408b830e0074045805700e644fc16f40f391b203cc55042df87fe4ce416f41f5894207d20f5c1eb04f9084608e812f1852047a04bc21124de3322045c08b02220074138810d24a205ea045c08b094e0332045c111003a022c04b80cd04e20bcc17885710e5a05ec15b80eb0bda518c44a81a9030d0bc615b81b1055a1c541d981e986062e2a094c2b7044a05ea04bc08b019a025c08640d385321c5204bc0972536054405681410056061c01983ef13fe492204bc447001717b4127822d0015022e00e80d3025207a4045811b012e099a045c073011602fc04f41e983d2034a10bc18104160aa450741e980d60c1c13841299bb2034c6fa94310f6620cc085cebd0555025e75e80971061034e00e81e900e60334085811d04ea085c178811901a60ada085c11d04ea085c097815b061206b415b812909ae4eac4399053045a042a184c073017d05c61168171214107a6066908f029a07a453e4307a1a250c2129c3fb039d07d6396864b088e19040fa8253074e1b1c20043038dde1bd411541f78dea08a402f91410f56102483a81f6860308a415b42778eba09dc96542ff882617ac2f4847507b50bf65a5828f17090bee01291e2808b0a54014804485f304c40c242f78f6641aa178c09f211e04ba177c12902660a2a176d1eb1cf10bae0a88319037d0ba61a287b324fd0b9613482e485cf00ec3e642dd85ba0a52172c20f22de046205bc22f016d02263fa8088802714a400941db83b6473a06dc4e901b50b5e16b82e6809704d402542e39f3e0ada170c59b09221a42022c119008a09d209cc151288604e216fc2a921fd0b7613a8211041d017e114805e833708f4463922f19d50006000819a8553000415442ad80020ab216dc00108b90b660008b6285a3000464042cf80023142163c00118990b060008bf0857f000481842bb80022fd215bc0011eb50ad60008c188563000471342af80023072155c0011c49) (ReplayFast.packedGroup 6 0x8b400182b7022a084c09a86f5088a13b42f984f500564a6c8c980ad028245fc0228177064a01a411b824b050a07bc01d91ef01f61ecc23190ad22ca2aac532819f0a11011611684ed08ee00ac8c980ad028245fc1929223007a104c8e581db23dd00f667b807d0cfd00ee918929a800709c4024807500762a2c01980030092179c118844509ea099401e821b063206dc1418153020900f6024823100e6000c036842d005645dc05b81dd08ee00cc15b8a05088a08dc142828900f20d9402d87b50f6e1a7c420831b020a01149fc803c808b15c43c08ed4807b068c09e815301a900ee001804900ea111401d847709ea01cc015917704ca0adc1188a05085a0aec08e81ad00da13640a980b7068e03540ee811f0c9a4c8402d869f1da900ee54580488007012461e80450076410412f85d70006046422283bb00a6429401e819c808b000401d9041048900ee0008003008a063401d81e500a642940a381ad09b20bdc0708c5504e901161e29339004e1ec4057403d89b248042054003822200f40248573008a17cc27a8002808b000400f804505620afc8b7801f01920ac2022c0450093007c0664045808a30f4822825e808b40843da884127f2061a01ec111003e01cc14a803d04ea0b9405a403d831a00040f2801f052a41140cd8118805300cc11e862a803f00a403a8445003e011423b804f025e0aec16084e1085215ac24191c1243e0634668811d0e0a00ec0d68049007a083a027c05d004a00a403a801f00ae10a42b5848322424784668812300b21e9482a902102ca013c0e7405d84d2084c019801f08ee00a403a844500e6015c214856b09064484668921f02fe1c14024805d03460ed401e820680bb01cc014801f00ae15ac2149121090633440bf8269042611dc90f870500924784091807080af03ac022c045021901262438366808b01cc03a80290066015c032804500de4a543d29055088a345c11b81b7004a04cc82b81510092084c31080a100ba061c038c3df022101160328045003d01be151829f004a00a403a8445056e04dc02c87a700e20fa484f81f907de0ed2032c075088a009453f87a520a65134019812d20ae054c41e87a70052019403883e9213e4ce202bc17b0093009403a8445003e08f481088b90f661e9c53f929514f2011685281b6805300a4022807f00ea007c039825f04ea012410480f31a8e1c6413781c107d2471c133404995da09ba01ec125007900a600f807f09c201d42b58049005203cc6a390a9031a06b41f491c7023900a60228049023201fc02b820f05ba00a408e818d23c606b4a2182b702a208a417c404980ea012400f807f0bae0094088856b090613842118f0d1d12487c2c681230dd2016415b806f0f59012603a804900ea00cc022807f088a01cc0b28097076a0214883803d02a2510c0d14085876a04c415b404584e201d4222823d044e22e4559858d04d201fc02b8f0d008a083a03fc0eb021a09c401282e300e900f6014803c80e30094019879f0f66072a00fc05700e601fc038809b02920214035805700e601c404d815d003e085a038c06b021a02149b687b706361ecc3d3807f003e01cc15b8071264e041413880a90176043a042c01f036d01fe00f81b7021a01ac01286ff01d50176056919905c2077402e401f80d6043403a844500fe007c09c82b7220e04c4082401f80ea188402b80730af204fc27380ad090632d4a218a3f029245e48bf8d8723824a840da830b0136146c008801f0f0501fe075810d004a01d4222862100ae01cc26b80ef056e04dc883805902a21e943d5820120aa41d48d4902104e608dc042807f0132072404e82470116077c133409d877a0ed2045c44500a6091c42782670c461934530407f821a03bc09b802500b21eac83a827300fe0a7414b910d03fe045c996407f80e6015c08680ef00ea111409b910702a2009402c87a520aa40843d5907504e6021409d8445220e054403f40858136073c7aa80f901d901fe07c836c80ef135c9854075800202ba037d12b2745019635886b307ce0a9a02ec05d059611d433f93dd23ca113202ec6690cea0c94068404985ce33b2023c2bf005b4b1c137402185220aac08082b080330a9496383b4801f046c0f68d1d031d002e11193a88007121c213814725060aa4105801880030074138800b003a000c0c5808b00e6003c02b8021005a15cc15b80010452121c07c804701d61bd4086804901360aa405e4049856e08a48b187ad10421e94012803300ae000412781870bda014c1de81850352226c8be81d7270a1e1415c810306a9011e16782c7035a068c8b1843f07ea011a016c06b001e0adc0058169036d008604592410091003e00e8003011601740078573019a4c14243814704160aa4075801980ee0c82007c00300ba00740458019084e121c07c807f028e3f548a3854b0186008410582a9001e0adc858830b099e15f486e8303165d0086213802d0af211fc0a593771d064a842908021036209da00cc00300ba002c03982af056a0a2c10f806101360a549b687b30f7244643e59135029208ec10182b708860574112803700de51744239267070a0e2405380a50b1e164c2ec801880bb000c045904501990126005800300e601c2005c003221a022a001c049076a000c00e804904ce002c0604049803a019413780650092))) (q (q (ReplayFast.packedGroup 6 0x16c078401f800a007c034802c803f00b400c801f00df00b40f192c702d900a601680050c961934014800100d30064033c047020202ba014c02d0c9a192c00282b7221a0084023802d05a20434014802500be1eac83a80671f3e4eac1524067805a071408081e280cb0564963827e808f011c016405b805a09541d0928880af05e4046825900b5011609a803f804a07da011c6f10dda3d8200bc17908923f82002ccd70059000601680a3000201940ba8449004648fc2b980450122037401f8c1700ae00540068017010e001436f821d01fa019c0e64045819a0194057924f02f6043453a81868047000492781b1249e0aa41eb81750ae612142758583249e00040c5852904162b6c58d8b3100462cbc85f8af7008a09f40f5888715f622dc92b939905aa42f459640458e8e2cb434b871280471d0c06c934104f90006051800100d205d42ba84ab249e0434a3384490746024403280748003493c2ba873f02ea062c294807900460aa410583ff26722c3456c8b05160609f44438885116e1f549b582c3058a0002011d24f00ca008c213806e8047493c154807900d2036c24981750aea519c032844900e200ec3fd8191021a0f4c01183e9015e01f4022818280fb061c1468d0480e301f425a807080fb194410583d3279e079a03cd24f00d205d42ba946700ca112425b807187460244037c075021901a603781750aea151c39784490a8a13ac032912928ce01c43998b25002e010403486c709a216e41ff83d10b1611d2038c1750aea519c224806f0a8e1cbc2a284eb00ca02ac03886c7186d01d60c3807382f6033453a80ae80e3330c26784d107fe0f44059406f82ea15d42a3872f0892519c067406d8f4e20748b183550dea08ea034c0f1226d0196a2580651fe6005c9358069084a08d4203406988920c3420f80651fe60104935915921da098417a4065803a49ac0ea811080bb20fc1f2405b911a48fc2c140578e6e05f402b404989ea0122015c02b00b600b45198231253e0124120405b952a00b201dc10d005a024c0bd842d22b2163484f83e90075015e1bf808c80a7112c12682d720ca023400b80ca809f04c409a823a809b049c0aa84df0fee1fe43e5831b021247fc0d040018002059a025c143051500b6000804c803f13d40c58048800f13d40868cd70316012415592950f560c6c003801f031600b200fc2b701aa0afc00f804f04d9001e27a810d19ae062c02482ab252a1eac18d87ad1042054400380ad04de0adc96382bf003e1e2c136822109da012c027400782a209340c58049000e09bc96382bf08961e2c046829301e9001e0c5804919ae001c00f81550515001e0c58009009209a40038487056e054466b818b00921bd40a780530e7e0e3c38a8aab141a0a6c14780f507960082029ccd70316053c37a810102a200240248269000e00bc02d929504521eac02b9075032e31c4029405780ae2084a20405b8562087c14c828680af093466b835306ae0c6415c88b1018e00a400a8bda80a70b640dd8299035d013e14c810e803f4a543d590751cfe034c15b400783f208241248cd7003e020c2178101252a07c43d5846d20ea13543d781ff0532001c102404980120444086801d005e427c243819107d2163401d803302f5011691a82b08077080c0c3801d015e009e95b93f8801300240bd800903aa043400e8027030e331c0574009801200cc00e82708067061c96380ae8013043400f80090f5620dc97b85f319ae042a00fccd7003e0a4409a82b6803f04dc15b4009a0ea043400f83c519ae17cc2178269021a00cc236829909aa00ec3d7800880770fec14340338be60fec0104029823604040f6401f99ae007c1fd821e803f335c00383ad052100261298290800f41d49d582b68007089415b400180060124179800100d5000e00180ea8003002401982690002000c039800703c6423c241809f2852039a004c01f000f043401980070bae00a438e82690a52002200fc001003e0ac2019c049000603ac0868c150a52001c00082450066175c38e83eb02c900ce0038009800217cc047400784e2000c075801f24c60332002c4eb0dbe0b4a001c049009e410415b8003026a0412001c10500ea000c00281b7000e043403a802b009e111403980ad017e488c8ba81511cf21edc18d80d5001245742b882808013013c01d80748007002413a8009000609b42aa815b000e01d4222943105da1ecc072916502c6000c136815b0aaa50c43db831b034a00cc0278075088a01cc0e0818105060cac1168a70800f0504004807500a606b413a8005800a001c02240538282002403a84450066014c0e0800309b2054c095826d068e0a0c3d9855522ca3042029c14100ea00cc0db8045888a01140024009809e00ac56081230466020415b842d0be601d42228053020a06dc08684d902a60d1c0958033000603543d991f300d6043c00485550c9a2b1a027c05702f6013c15b405780ae2a2c138405782f60adc0278003056e016c0bd805704d9016e0bd807500ba1ecc88c805b00ca07048d382b680cb000402d852900ea05ec02e87b7110211140ae8077011d017611e9021239a06b202dc17b056e17cc02bcc3d00ad001626c85d7088a0ba412380050fa23b6202bc075020a06f4001806a809f01d48d3889520aa4084463818c808b00248f9403b8092) (ReplayFast.packedGroup 5 0x479401e86c523de038a009c0690059004601684490011003e26f9370800b0014066400d806600b2004c02d04b2001c5a186890b1228da003c005019a00b40038005056e007c0868025001200740068111008604c402c87ab0636003c0a8817907f609ac15e826c801f002400e800d000e044499c81a72886016a006c20d00590026016800d02d6008401680090286001c006816b022205e400282b707fe4ce400c8047071e04c49e88038801300b4003800d02d6044400480ea801b001ca21800d022200b4004806e801b00b404a80a10111001e886802d000e139c211846d000a0064033802d000e139c211846d004200d4126801f04d2084c1879213059208bc2f3800f00220c94898803d042a11e40c883d5095a14748458012800f00b403a802d056e0014027801f04d2084c0868715002e001c2a7810724ea160c224817909da06fc8ad8493247e0dec18c878b0ffa08849ba8293002a0034018804104e22d0c18185a921da121c8f783d9018a095c1f482b9009601b402e813c800f001415b801f021a001c01f8029045601141434029803e001400b80070e2a033415b810d003e001401f838f0606013c012822900be1eb43d5882106360b7c0d2831902a206fc2bf82fc800f001c0164017803e1c5415b8005009e043402a80170556099c135823900520e3c37884d5141a290c70b83bf060a0394056802f24a50156016801f0a9e041c2248056802f00b400f8055002e15fa02ac01f056e0c0c8dd403f809e0a4401f81c4809f0b440278290804300b400f802103c1012e5c58753179d00d6032802c8053009409b8a2f066609aa010d2c70279007e016801f0aee0014010809502d604fc81e4021803e15dc01081b902210086016801f006a1c24014810d00960154010912d0c96087c0858831107a060c01682690426043421d81450566124c2d480b1156d012e014804a808f00b4023810114960662025c10d07f609c201ac01f0aee00d2021c10d04d20a441298266806b120c7034029803e139c134821301fe00ac326804308e20f741f0822108c611fc2c6812302220f3c025401f805a00d401680290c9a192c00f8005021a044401083fb00b701c411c402980b600a4138802d00eb01240754071805a0024088405b805a00d604a816b075615f409d81d08053007c002805b005a043408883fb001208ea00fc02d000a00a402d801f225a01c401a810d07ea061a038c02d0052016c00f8069803a001e00282ab0472099c0998006806b0334180802d021a01448b187a5107a01ac0758187283e00d421d83e30baa09ea02dc02d04d2084c04a816b075615f4128878103a6)) (q (ReplayFast.packedGroup 4 0x351c1f48f0d0b1a001c086401d829a003424681f3007600bc0008105015e09c40db82b7081e0e2c035804d006600da006c1110042002c00080cd005a31540a680ea80170004082800d021a00743cf87a700150076006889d0219002e00582b68003009c088810d0042007461e8000804f009c066800d021a009c020942104e1010600e8000805b01240164001800201ca01fc001011d00f60008128807300b400080b8806b000403d403380020aa2018c001055900a667e802c804f03dc016402580023d52010c02d0002075200fc44b0059006e000825e803300040d840178002090200ac001047d004e000819c802300041d9400f8002082a006c00102f500260008060800f080c0134005a07600b2000c02d0012098c057800d001200040028051000e043413881b700d6003c0c3400d805a00240008861012a09a4109810d015e01ac0c380a127f2210c440822f03b2096c0b0864d02a205bc0878077074a2bd40754009820a002400381b6801300340028125021a009402c87a520a600441668319005a112c003805300120a4c0fe401180d600741388011021a00141fd924102210046008904700590046016801104d2084c12c8449000a001c086801307f6044402985ed0526076c10c81fd0f16057c906801b0b1207741bc864508ea) (q (ReplayFast.packedGroup 3 0xac00d8017056e1bd4858803d001e00cc1214005800e1cfc0058003001200ac0108111084e456400a8213091a05340c482f30aee161401f80351d062a9c3af8004800f00040828003056e002c004802b00360064012803100221bbc5c587151a1605341e380128007000c00c800d004e00ec00e8001056e1c54018801103d21c5400c823904d6008c5c54003803e0adc000810507160034013801d15460fa4086842722b2163401d8203000e078c15f86f50006333a00fc01f001a009c2139159007600741868029001e00cc85890af01ae121c83f84f3007215c4031832101d5009e00580cc803b002c066801d001a) (ReplayFast.packedGroup 0 0xc38001020a002c0018009005600840888427056e45640028017026a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31879 : (runProg 6 (evenMask 217) (s31879,get4 s31879 0) p31879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h52 h56 h68 h74 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z7757,(R u1 Z3 1)⟩,⟨Z1006,(R Z4757 u8 8),Z1006,Z1006⟩,⟨(R u37 Z1878 37),Z6030,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6974 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z334,Z3754,Z334,Z334⟩,⟨Z1233,Z5078,Z1233,Z1233⟩,⟨(R u108 Z2155 108),Z6345,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2946,(R Z7146 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,⟨(R u27 Z1403 27),(R Z5369 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2350 u38 38),(R Z6592 u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3186,Z7424,Z3186,Z3186⟩⟩,⟨⟨Z772,Z4488,Z772,Z772⟩,⟨(R u91 Z1598 91),Z5716,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2490 57),(R (R Z6821 u68 68) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3315,(R (R (R Z7540 u18 18) u82 82) u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3603,(R Z7796 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z1095,(R Z4793 u8 8),Z1095,Z1095⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6078,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2806,(R Z7010 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z3823,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1250,Z5135,Z1250,Z1250⟩,⟨(R u108 Z2203 108),(R (R Z6377 u18 18) u82 82),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z7311 u18 18) u82 82) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4188,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1470,(R Z5404 u56 56),Z1470,Z1470⟩,⟨Z2378,(R Z6624 u104 104),Z2378,Z2378⟩,⟨Z3221,(R Z7455 u99 99),Z3221,Z3221⟩⟩,⟨⟨(R Z798 u8 8),Z4556,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1641,(R Z5779 u56 56),Z1641,Z1641⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z6851 u68 68) u99 99),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3353,(R Z7643 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R Z4855 u8 8) u56 56),Z1168,Z1168⟩,⟨(R u37 Z1972 37),(R (R Z6240 u18 18) u82 82),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2856,(R Z7073 u99 99),Z2856,Z2856⟩⟩,⟨⟨(R u74 Z507 74),Z3868,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1362 27),Z5172,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2265 108),Z6482,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3075 u44 44),(R Z7353 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u74 Z702 74),Z4292,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1513,(R Z5460 u56 56),Z1513,Z1513⟩,⟨Z2427,(R (R (R Z6734 u18 18) u68 68) u82 82),Z2427,Z2427⟩,⟨Z3265,Z7482,Z3265,Z3265⟩⟩,⟨⟨Z819,Z4616,Z819,Z819⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5849 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2651 52),Z6891,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3433,Z7685,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z285,Z3710,Z285,Z285⟩,⟨(R u85 Z1190 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2112,Z6289,Z2112,Z2112⟩,⟨(R u57 Z2924 57),Z7108,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3984 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),(R Z5294 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),(R Z6538 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),Z7383,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z742,Z4400,Z742,Z742⟩,⟨(R u27 Z1560 27),(R Z5604 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2451,(R (R Z6782 u68 68) u94 94),Z2451,Z2451⟩,⟨Z3293,(R (R (R Z7519 u18 18) u82 82) u94 94),Z3293,Z3293⟩⟩,⟨⟨(R u27 Z941 27),(R Z4680 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,(R (R (R Z5974 u18 18) u68 68) u82 82),Z1787,Z1787⟩,⟨(R u101 Z2729 101),(R Z6938 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3473,(R (R Z7709 u94 94) u104 104),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R (R Z7773 u99 99) u104 104),(R u1 Z16 1)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4764 u8 8) u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1885 37),(R (R Z6046 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2792,(R Z6986 u94 94),Z2792,Z2792⟩⟩,⟨⟨(R Z348 u69 69),Z3762,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1237,Z5082,Z1237,Z1237⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z6356 u18 18) u82 82),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2950 57),(R Z7151 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z640,Z4124,Z640,Z640⟩,⟨(R u91 Z1423 91),Z5377,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2355 u38 38),(R Z6600 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3196,Z7432,Z3196,Z3196⟩⟩,⟨⟨Z776,Z4508,Z776,Z776⟩,⟨Z1617,(R Z5747 u56 56),Z1617,Z1617⟩,⟨(R u121 Z2529 121),(R (R Z6829 u68 68) u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3321,(R (R (R Z7545 u18 18) u82 82) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z7807 u104 104),(R u1 Z42 1)⟩,⟨Z1115,(R Z4797 u8 8),Z1115,Z1115⟩,⟨(R u101 Z1939 101),Z6094,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2829 u56 56),(R Z7015 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z429 u10 10),Z3835,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5144 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2252 108),(R (R Z6390 u18 18) u82 82),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),(R (R Z7317 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z675,Z4228,Z675,Z675⟩,⟨Z1501,Z5410,Z1501,Z1501⟩,⟨Z2382,(R Z6628 u104 104),Z2382,Z2382⟩,⟨Z3234,(R Z7460 u99 99),Z3234,Z3234⟩⟩,⟨⟨(R Z803 u8 8),Z4572,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1651,(R Z5784 u56 56),Z1651,Z1651⟩,⟨Z2594,(R (R Z6857 u68 68) u104 104),Z2594,Z2594⟩,⟨Z3375,Z7650,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3661,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1174 u21 21),(R Z4862 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1999 101),Z6254,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2889,Z7079,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z511 74),Z3876,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1367 27),Z5178,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2269 108),Z6488,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3100 u116 116),Z7360,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z710 74),Z4308,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1517,(R Z5490 u56 56),Z1517,Z1517⟩,⟨Z2432,(R Z6745 u68 68),Z2432,Z2432⟩,⟨Z3271,(R (R (R Z7503 u18 18) u82 82) u99 99),Z3271,Z3271⟩⟩,⟨⟨Z823,(R Z4636 u56 56),Z823,Z823⟩,⟨(R Z1733 u38 38),Z5856,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2661 52),Z6899,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3441,(R (R Z7689 u94 94) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3718,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1201,Z5020,Z1201,Z1201⟩,⟨(R Z2138 u44 44),(R (R Z6296 u18 18) u82 82),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2931 121),(R (R Z7120 u94 94) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z582,(R Z4012 u8 8),Z582,Z582⟩,⟨(R u91 Z1391 91),Z5317,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z6562,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,Z7390,Z3158,Z3158⟩⟩,⟨⟨Z750,Z4428,Z750,Z750⟩,⟨(R u27 Z1570 27),(R Z5648 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2461 u44 44),(R Z6790 u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3298,(R (R (R Z7523 u18 18) u82 82) u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u91 Z967 91),(R Z4696 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1818,(R (R Z5986 u68 68) u94 94),Z1818,Z1818⟩,⟨(R u101 Z2738 101),(R (R Z6947 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3531,(R (R Z7733 u99 99) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R Z7784 u99 99),(R u65 Z22 65)⟩,⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R Z4774 u8 8),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R u101 Z1891 101),(R Z6058 u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2797,Z6998,Z2797,Z2797⟩⟩,⟨⟨Z381,Z3799,Z381,Z381⟩,⟨Z1242,Z5086,Z1242,Z1242⟩,⟨(R u74 Z2163 74),(R (R Z6362 u18 18) u82 82),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2954 57),(R Z7296 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,⟨(R u91 Z1427 91),Z5381,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2368,(R Z6608 u104 104),Z2368,Z2368⟩,⟨(R Z3206 u94 94),(R Z7439 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z781,Z4524,Z781,Z781⟩,⟨Z1624,Z5760,Z1624,Z1624⟩,⟨(R u52 Z2544 52),(R (R Z6839 u68 68) u99 99),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3331,(R (R Z7558 u18 18) u82 82),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z7815 u104 104),Z88⟩,⟨(R u85 Z1131 85),(R (R Z4822 u8 8) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1958,(R (R Z6113 u18 18) u82 82),Z1958,Z1958⟩,⟨Z2839,Z7030,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5153 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2256 108),(R (R Z6395 u18 18) u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7338,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z685,Z4252,Z685,Z685⟩,⟨Z1505,(R Z5414 u56 56),Z1505,Z1505⟩,⟨Z2395,Z6670,Z2395,Z2395⟩,⟨Z3251,(R Z7466 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z808,Z4585,Z808,Z808⟩,⟨(R Z1655 u94 94),Z5788,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u52 Z2604 52),(R (R Z6862 u68 68) u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3382,(R Z7662 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3689,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,(R Z4869 u8 8),Z1180,Z1180⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6263 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R (R Z7084 u18 18) u82 82) u94 94),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3882,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1377 27),(R Z5183 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2274 108),(R (R Z6498 u94 94) u99 99),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3111 57),(R Z7367 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z724,Z4332,Z724,Z724⟩,⟨Z1522,(R Z5505 u56 56),Z1522,Z1522⟩,⟨Z2437,(R (R Z6768 u68 68) u94 94),Z2437,Z2437⟩,⟨Z3280,(R (R Z7509 u18 18) u82 82),Z3280,Z3280⟩⟩,⟨⟨Z827,Z4652,Z827,Z827⟩,⟨Z1752,(R Z5870 u56 56),Z1752,Z1752⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6923 u99 99),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3449,(R (R (R Z7697 u94 94) u99 99) u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3724,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1212,Z5058,Z1212,Z1212⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6313 u99 99),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2935 121),(R Z7129 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4040 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1395 27),Z5325,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),(R (R Z6571 u99 99) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3174,(R (R Z7401 u18 18) u82 82),Z3174,Z3174⟩⟩,⟨⟨Z757,Z4452,Z757,Z757⟩,⟨(R u91 Z1584 91),Z5671,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2467 108),(R (R (R Z6796 u18 18) u68 68) u82 82),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3303,(R (R Z7529 u18 18) u82 82),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z977 91),(R Z4712 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1824 52),(R (R Z5998 u68 68) u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3540,(R Z7739 u99 99),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R Z7789 u99 99),(R u65 Z27 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4787 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1896 101),(R Z6069 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2802,(R Z7004 u99 99),Z2802,Z2802⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3813,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1246,(R Z5123 u56 56),Z1246,Z1246⟩,⟨(R Z2193 u44 44),(R (R (R Z6368 u18 18) u82 82) u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2974 121),Z7301,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4168,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1447,(R Z5393 u56 56),Z1447,Z1447⟩,⟨Z2373,(R Z6617 u104 104),Z2373,Z2373⟩,⟨(R Z3210 u94 94),Z7447,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z789,(R Z4540 u56 56),Z789,Z789⟩,⟨Z1628,Z5774,Z1628,Z1628⟩,⟨Z2573,(R Z6846 u68 68),Z2573,Z2573⟩,⟨Z3341,(R Z7633 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,Z7835,(R u1 Z100 1)⟩,⟨Z1154,(R Z4839 u8 8),Z1154,Z1154⟩,⟨(R u37 Z1962 37),Z6233,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2852,(R Z7060 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z499 74),Z3861,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1307,Z5162,Z1307,Z1307⟩,⟨(R u108 Z2260 108),(R Z6461 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7344 u94 94) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4276,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1509,(R Z5450 u56 56),Z1509,Z1509⟩,⟨Z2406,(R (R Z6723 u68 68) u104 104),Z2406,Z2406⟩,⟨Z3260,Z7477,Z3260,Z3260⟩⟩,⟨⟨Z813,Z4596,Z813,Z813⟩,⟨Z1659,Z5829,Z1659,Z1659⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6875 u68 68),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3388,Z7675,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3694,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1184,(R Z4891 u8 8),Z1184,Z1184⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6282,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2914 57),(R (R Z7089 u18 18) u82 82),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z550 91),Z3891,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),Z5198,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),(R Z6509 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),(R Z7372 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z732,Z4360,Z732,Z732⟩,⟨Z1553,Z5548,Z1553,Z1553⟩,⟨Z2444,(R Z6776 u68 68),Z2444,Z2444⟩,⟨(R Z3289 u56 56),(R (R (R (R Z7513 u18 18) u82 82) u94 94) u99 99),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4664,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1762,(R Z5966 u68 68),Z1762,Z1762⟩,⟨(R u37 Z2708 37),(R (R Z6932 u18 18) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3465,(R (R Z7703 u94 94) u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3747,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5070,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2148,(R Z6319 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2941 121),(R Z7140 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4080,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1399 27),Z5352,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R Z6582 u99 99),Z2341,Z2341⟩,⟨Z3181,(R (R Z7406 u18 18) u82 82),Z3181,Z3181⟩⟩,⟨⟨Z765,Z4468,Z765,Z765⟩,⟨(R u91 Z1591 91),(R Z5703 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2474 108),(R (R (R Z6801 u18 18) u68 68) u82 82),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3308,(R (R (R Z7534 u18 18) u82 82) u99 99),Z3308,Z3308⟩⟩,⟨⟨Z985,Z4728,Z985,Z985⟩,⟨Z1831,(R Z6009 u68 68),Z1831,Z1831⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6957 u18 18) u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3548,(R Z7745 u104 104),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7761,(R u1 Z5 1)⟩,⟨(R u52 Z1008 52),(R Z4758 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1879 37),Z6038,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,(R Z6982 u94 94),Z2781,Z2781⟩⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,⟨Z1234,Z5079,Z1234,Z1234⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6353 u18 18) u82 82),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2947 57),(R Z7147 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z630,(R Z4108 u56 56),Z630,Z630⟩,⟨(R u27 Z1404 27),Z5373,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2351 u38 38),(R Z6594 u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3187,(R Z7426 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z773,Z4492,Z773,Z773⟩,⟨Z1606,(R Z5734 u56 56),Z1606,Z1606⟩,⟨(R u57 Z2493 57),(R Z6823 u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3316,(R (R (R Z7541 u18 18) u82 82) u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7803 u104 104),Z35⟩,⟨Z1109,(R Z4794 u8 8),Z1109,Z1109⟩,⟨(R u101 Z1936 101),Z6081,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2821,(R Z7011 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z406,Z3824,Z406,Z406⟩,⟨Z1251,Z5136,Z1251,Z1251⟩,⟨(R Z2222 u99 99),(R (R Z6379 u18 18) u82 82),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2979 121),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,Z4212,Z671,Z671⟩,⟨(R u85 Z1487 85),Z5405,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2379,(R Z6625 u104 104),Z2379,Z2379⟩,⟨Z3225,(R Z7456 u99 99),Z3225,Z3225⟩⟩,⟨⟨(R Z799 u8 8),Z4560,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1642,Z5780,Z1642,Z1642⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z6853 u68 68) u99 99),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3359,(R Z7644 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3647,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z1169 u21 21),(R Z4857 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1973 37),Z6245,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2857,(R Z7074 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u74 Z508 74),Z3873,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1363 27),(R Z5174 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2266 108),Z6484,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u108 Z3090 108),(R Z7354 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u74 Z704 74),Z4296,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1514,Z5467,Z1514,Z1514⟩,⟨Z2429,(R (R Z6737 u68 68) u94 94),Z2429,Z2429⟩,⟨Z3267,Z7486,Z3267,Z3267⟩⟩,⟨⟨Z820,Z4620,Z820,Z820⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5853 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2655 52),(R Z6892 u99 99),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3434,Z7686,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z287,Z3713,Z287,Z287⟩,⟨Z1193,Z4914,Z1193,Z1193⟩,⟨Z2117,(R (R Z6293 u18 18) u82 82),Z2117,Z2117⟩,⟨(R u57 Z2925 57),Z7116,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z560,(R Z3996 u8 8),Z560,Z560⟩,⟨(R u91 Z1388 91),Z5297,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z6546,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),Z7385,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z744,(R Z4408 u56 56),Z744,Z744⟩,⟨(R u27 Z1564 27),Z5611,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2455,(R (R Z6784 u68 68) u99 99),Z2455,Z2455⟩,⟨Z3294,(R (R (R Z7520 u18 18) u82 82) u94 94),Z3294,Z3294⟩⟩,⟨⟨(R u27 Z945 27),Z4684,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,(R (R (R Z5975 u18 18) u68 68) u82 82),Z1788,Z1788⟩,⟨(R u101 Z2732 101),Z6940,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3475,(R (R Z7710 u94 94) u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R Z7774 u99 99) u104 104),(R u1 Z18 1)⟩,⟨(R (R (R Z1038 u68 68) u82 82) u116 116),(R Z4765 u8 8),(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6047 u18 18) u82 82),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2794,(R Z6992 u99 99),Z2794,Z2794⟩⟩,⟨⟨(R Z349 u69 69),Z3763,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1238,Z5083,Z1238,Z1238⟩,⟨Z2160,(R (R (R Z6357 u18 18) u82 82) u94 94),Z2160,Z2160⟩,⟨(R u57 Z2951 57),Z7161,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z642,Z4132,Z642,Z642⟩,⟨(R u91 Z1424 91),(R Z5378 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,(R Z6605 u104 104),Z2358,Z2358⟩,⟨Z3198,(R Z7434 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z777,Z4512,Z777,Z777⟩,⟨Z1620,(R Z5748 u56 56),Z1620,Z1620⟩,⟨Z2537,(R (R (R Z6830 u68 68) u94 94) u99 99),Z2537,Z2537⟩,⟨Z3322,(R (R Z7552 u18 18) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3617,(R Z7809 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4802 u8 8),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1940 101),Z6098,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2830 u56 56),Z7022,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3837,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5146,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2253 108),(R (R Z6391 u18 18) u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2998,(R (R Z7318 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨Z679,Z4232,Z679,Z679⟩,⟨Z1502,Z5411,Z1502,Z1502⟩,⟨Z2388,Z6654,Z2388,Z2388⟩,⟨Z3237,(R Z7462 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z804,(R Z4576 u56 56),Z804,Z804⟩,⟨Z1652,(R Z5785 u56 56),Z1652,Z1652⟩,⟨(R u52 Z2595 52),(R (R Z6858 u68 68) u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3376,(R (R Z7652 u99 99) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3663,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1175 85),(R Z4863 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2000 101),(R Z6258 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2894,Z7080,Z2894,Z2894⟩⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,⟨(R u27 Z1368 27),(R Z5179 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2270 108),Z6489,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3105,(R (R Z7362 u99 99) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z712,Z4312,Z712,Z712⟩,⟨Z1519,Z5492,Z1519,Z1519⟩,⟨Z2433,(R Z6746 u68 68),Z2433,Z2433⟩,⟨Z3274,(R (R (R Z7504 u18 18) u82 82) u104 104),Z3274,Z3274⟩⟩,⟨⟨Z824,Z4640,Z824,Z824⟩,⟨(R Z1734 u38 38),(R Z5857 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2662 52),Z6917,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3443,(R Z7691 u94 94),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3719,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1202,(R Z5038 u56 56),Z1202,Z1202⟩,⟨(R (R Z2139 u10 10) u44 44),Z6301,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2932 121),(R Z7122 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4024 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1392 91),Z5321,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z6566,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3160,Z7395,Z3160,Z3160⟩⟩,⟨⟨Z752,Z4432,Z752,Z752⟩,⟨(R u27 Z1571 27),(R Z5649 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2462 108),(R Z6791 u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3299,(R (R Z7525 u18 18) u82 82),Z3299,Z3299⟩⟩,⟨⟨(R u91 Z970 91),Z4700,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1819,(R Z5990 u68 68),Z1819,Z1819⟩,⟨(R u101 Z2740 101),(R (R (R Z6948 u18 18) u82 82) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3536,(R Z7735 u99 99),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7785 u99 99),(R u65 Z23 65)⟩,⟨(R u85 Z1072 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1892 101),Z6062,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2799,Z6999,Z2799,Z2799⟩⟩,⟨⟨Z382,Z3803,Z382,Z382⟩,⟨Z1243,(R Z5098 u56 56),Z1243,Z1243⟩,⟨Z2170,(R (R (R Z6365 u18 18) u82 82) u99 99),Z2170,Z2170⟩,⟨(R u57 Z2955 57),Z7297,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,Z4152,Z654,Z654⟩,⟨(R u91 Z1428 91),Z5383,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2369,(R Z6609 u104 104),Z2369,Z2369⟩,⟨(R Z3207 u94 94),(R Z7442 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z783,Z4528,Z783,Z783⟩,⟨Z1625,Z5767,Z1625,Z1625⟩,⟨(R u52 Z2552 52),(R (R Z6840 u68 68) u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3337,(R (R Z7559 u18 18) u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R Z7816 u104 104),(R u1 Z89 1)⟩,⟨Z1137,(R Z4827 u8 8),Z1137,Z1137⟩,⟨(R u37 Z1959 37),(R (R Z6114 u18 18) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2840,(R (R Z7054 u18 18) u82 82),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z488 74),Z3858,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5154,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2257 108),(R (R Z6396 u18 18) u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7340,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z686,Z4256,Z686,Z686⟩,⟨Z1506,Z5438,Z1506,Z1506⟩,⟨Z2401,Z6681,Z2401,Z2401⟩,⟨Z3257,(R Z7467 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z809,Z4587,Z809,Z809⟩,⟨(R Z1656 u94 94),(R Z5798 u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6869 u68 68),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3384,(R Z7664 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3690,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,(R Z4883 u8 8),Z1181,Z1181⟩,⟨(R (R Z2033 u8 8) u38 38),Z6269,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2909 u104 104),(R (R Z7085 u18 18) u82 82),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),(R Z5187 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2275 108),(R (R Z6500 u94 94) u99 99),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3112 57),(R Z7368 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z726,Z4344,Z726,Z726⟩,⟨Z1524,Z5506,Z1524,Z1524⟩,⟨Z2438,(R (R Z6770 u68 68) u99 99),Z2438,Z2438⟩,⟨Z3283,(R (R Z7510 u18 18) u82 82),Z3283,Z3283⟩⟩,⟨⟨Z828,Z4656,Z828,Z828⟩,⟨Z1759,(R Z5871 u56 56),Z1759,Z1759⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6924 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3456,(R (R Z7699 u94 94) u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z300,Z3742,Z300,Z300⟩,⟨(R (R Z1224 u8 8) u56 56),Z5062,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2144 108),(R Z6314 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2938 121),Z7132,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4044 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1396 27),Z5330,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,(R (R Z6572 u99 99) u104 104),Z2325,Z2325⟩,⟨Z3175,(R (R (R Z7402 u18 18) u82 82) u99 99),Z3175,Z3175⟩⟩,⟨⟨Z758,(R Z4456 u56 56),Z758,Z758⟩,⟨(R u91 Z1585 91),(R Z5689 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2468 108),(R (R (R (R Z6797 u18 18) u68 68) u82 82) u99 99),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3304,(R (R Z7530 u18 18) u82 82),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z979 91),(R Z4716 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1825,(R (R Z5999 u68 68) u104 104),Z1825,Z1825⟩,⟨Z2753,(R (R Z6953 u18 18) u82 82),Z2753,Z2753⟩,⟨Z3542,(R Z7740 u99 99),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7790 u99 99),(R u65 Z31 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4788 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z6070 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2803,(R Z7006 u99 99),Z2803,Z2803⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z3814,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1247,Z5125,Z1247,Z1247⟩,⟨(R Z2194 u44 44),(R (R (R Z6369 u18 18) u82 82) u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z7308 u18 18) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4176 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1450,(R Z5399 u56 56),Z1450,Z1450⟩,⟨Z2374,(R Z6618 u104 104),Z2374,Z2374⟩,⟨Z3211,Z7448,Z3211,Z3211⟩⟩,⟨⟨Z790,Z4544,Z790,Z790⟩,⟨Z1629,(R Z5775 u56 56),Z1629,Z1629⟩,⟨Z2584,(R Z6847 u68 68),Z2584,Z2584⟩,⟨Z3343,(R Z7638 u94 94),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z7836,(R u1 Z101 1)⟩,⟨Z1155,(R (R Z4845 u8 8) u56 56),Z1155,Z1155⟩,⟨(R u37 Z1969 37),(R (R Z6237 u18 18) u82 82),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2853,(R (R Z7068 u18 18) u82 82),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z501 74),Z3863,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1330 u10 10),Z5165,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2261 108),(R Z6464 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7345 u94 94) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4280,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1510,Z5451,Z1510,Z1510⟩,⟨Z2407,(R Z6726 u68 68),Z2407,Z2407⟩,⟨Z3262,Z7478,Z3262,Z3262⟩⟩,⟨⟨Z816,Z4600,Z816,Z816⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5834 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2646 u99 99),(R Z6876 u68 68),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3390,Z7676,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3696,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1186 85),(R Z4895 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2067 57),Z6285,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2915 57),(R (R Z7090 u18 18) u82 82),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z554 91),Z3934,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),(R Z5204 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2287 37),(R Z6510 u94 94),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3137 121),(R Z7374 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z733,Z4380,Z733,Z733⟩,⟨(R u27 Z1554 27),Z5550,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2445,(R Z6777 u68 68),Z2445,Z2445⟩,⟨(R Z3290 u56 56),(R (R (R (R Z7514 u18 18) u82 82) u94 94) u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4668,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1763,(R Z5969 u68 68),Z1763,Z1763⟩,⟨(R u37 Z2712 37),(R Z6935 u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3469,(R (R Z7704 u94 94) u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3749,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1229,Z5072,Z1229,Z1229⟩,⟨(R u74 Z2150 74),Z6325,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2942 121),(R Z7142 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4084,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1400 27),(R Z5359 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,(R Z6589 u99 99),Z2342,Z2342⟩,⟨Z3182,(R (R Z7408 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z768,Z4472,Z768,Z768⟩,⟨(R u91 Z1592 91),(R Z5704 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2477,(R (R (R Z6803 u18 18) u68 68) u82 82),Z2477,Z2477⟩,⟨Z3310,(R (R (R Z7536 u18 18) u82 82) u99 99),Z3310,Z3310⟩⟩,⟨⟨Z989,Z4732,Z989,Z989⟩,⟨(R u52 Z1834 52),(R Z6010 u68 68),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6958 u18 18) u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3550,(R Z7746 u104 104),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R (R Z7770 u99 99) u104 104),(R u1 Z9 1)⟩,⟨(R u52 Z1009 52),(R Z4761 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1880 37),Z6042,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2784,(R (R Z6983 u94 94) u99 99),Z2784,Z2784⟩⟩,⟨⟨Z336,Z3758,Z336,Z336⟩,⟨Z1235,Z5080,Z1235,Z1235⟩,⟨(R u108 Z2157 108),(R (R Z6354 u18 18) u82 82),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2948 57),(R Z7149 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z634,Z4112,Z634,Z634⟩,⟨(R u91 Z1421 91),Z5375,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2353 u38 38),(R Z6596 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3192,Z7429,Z3192,Z3192⟩⟩,⟨⟨Z774,(R Z4500 u56 56),Z774,Z774⟩,⟨Z1608,Z5736,Z1608,Z1608⟩,⟨(R u121 Z2516 121),(R Z6824 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3317,(R (R (R Z7543 u18 18) u82 82) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7805 u104 104),(R u1 Z36 1)⟩,⟨Z1110,(R (R Z4795 u8 8) u56 56),Z1110,Z1110⟩,⟨(R u101 Z1937 101),Z6082,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2824,(R Z7013 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z417 1),Z3830,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1252,Z5138,Z1252,Z1252⟩,⟨(R u108 Z2250 108),(R (R Z6381 u18 18) u82 82),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),(R (R Z7314 u18 18) u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z673,Z4216,Z673,Z673⟩,⟨(R u85 Z1493 85),(R Z5408 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2380,(R Z6626 u104 104),Z2380,Z2380⟩,⟨Z3232,(R Z7458 u99 99),Z3232,Z3232⟩⟩,⟨⟨(R Z801 u8 8),Z4564,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1649,Z5782,Z1649,Z1649⟩,⟨(R Z2592 u82 82),(R (R Z6854 u68 68) u99 99),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3372,Z7647,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,Z3649,Z161,Z161⟩,⟨(R Z1170 u21 21),(R Z4858 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1974 37),(R Z6249 u94 94),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2858,Z7076,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z509 74),Z3874,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1365 27),Z5175,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2267 108),Z6485,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u108 Z3094 108),Z7356,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z706,(R Z4300 u56 56),Z706,Z706⟩,⟨Z1515,Z5468,Z1515,Z1515⟩,⟨Z2430,(R Z6738 u68 68),Z2430,Z2430⟩,⟨Z3268,(R (R (R Z7501 u18 18) u82 82) u94 94),Z3268,Z3268⟩⟩,⟨⟨Z821,Z4624,Z821,Z821⟩,⟨Z1712,Z5854,Z1712,Z1712⟩,⟨(R u52 Z2656 52),(R Z6893 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3437,Z7687,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z289,Z3715,Z289,Z289⟩,⟨Z1194,Z4919,Z1194,Z1194⟩,⟨Z2122,(R (R Z6294 u18 18) u82 82),Z2122,Z2122⟩,⟨(R u57 Z2929 57),(R Z7118 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z565,(R Z4004 u8 8),Z565,Z565⟩,⟨(R u91 Z1389 91),(R Z5309 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z6550,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),Z7386,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z747,Z4412,Z747,Z747⟩,⟨(R u27 Z1565 27),Z5616,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2458 u44 44),(R (R Z6785 u68 68) u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3295,(R (R (R Z7521 u18 18) u82 82) u94 94),Z3295,Z3295⟩⟩,⟨⟨(R u27 Z954 27),Z4688,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1789,(R (R (R Z5976 u18 18) u68 68) u82 82),Z1789,Z1789⟩,⟨(R u101 Z2734 101),Z6941,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3477,(R Z7721 u94 94),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7775 u99 99) u104 104),(R u65 Z19 65)⟩,⟨(R (R (R Z1039 u68 68) u82 82) u116 116),(R Z4766 u8 8),(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R u101 Z1889 101),(R (R Z6048 u18 18) u82 82),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2795,(R Z6993 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R Z350 u69 69),Z3794,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1240,(R Z5084 u56 56),Z1240,Z1240⟩,⟨(R u74 Z2161 74),(R (R (R Z6358 u18 18) u82 82) u94 94),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2952 57),Z7165,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z643,Z4140,Z643,Z643⟩,⟨(R u91 Z1425 91),Z5379,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2361,(R Z6606 u104 104),Z2361,Z2361⟩,⟨Z3201,(R (R Z7435 u94 94) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z778,Z4516,Z778,Z778⟩,⟨Z1621,(R Z5749 u56 56),Z1621,Z1621⟩,⟨Z2541,(R (R (R Z6831 u68 68) u94 94) u104 104),Z2541,Z2541⟩,⟨Z3326,(R (R Z7554 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z7810 u104 104),(R u65 Z68 65)⟩,⟨(R u85 Z1124 85),(R (R Z4809 u8 8) u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1941 101),Z6106,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2834,Z7028,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3839,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5150,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2254 108),(R (R Z6393 u18 18) u82 82),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7333,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z680,(R Z4240 u56 56),Z680,Z680⟩,⟨Z1503,(R Z5412 u56 56),Z1503,Z1503⟩,⟨Z2389,Z6662,Z2389,Z2389⟩,⟨Z3245,(R Z7463 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z805,Z4580,Z805,Z805⟩,⟨(R Z1653 u94 94),Z5786,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u52 Z2597 52),(R (R Z6860 u68 68) u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3378,(R Z7657 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3665,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1177 85),(R (R Z4864 u8 8) u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z6261 u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2900,Z7081,Z2900,Z2900⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1369 27),Z5180,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2271 108),(R Z6494 u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3106 57),(R Z7364 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4320,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1520,Z5494,Z1520,Z1520⟩,⟨Z2434,(R Z6747 u68 68),Z2434,Z2434⟩,⟨Z3276,(R (R Z7506 u18 18) u82 82),Z3276,Z3276⟩⟩,⟨⟨Z825,Z4644,Z825,Z825⟩,⟨(R Z1735 u38 38),(R Z5863 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2663 52),(R (R Z6918 u18 18) u82 82),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3445,(R Z7694 u94 94),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3721,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1203,(R Z5053 u56 56),Z1203,Z1203⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6305 u94 94),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2933 121),(R Z7126 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4032 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1393 91),Z5322,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R (R Z6569 u99 99) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3172,(R (R Z7399 u18 18) u82 82),Z3172,Z3172⟩⟩,⟨⟨Z754,Z4444,Z754,Z754⟩,⟨(R u27 Z1572 27),(R Z5659 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2464,(R (R (R Z6794 u18 18) u68 68) u82 82),Z2464,Z2464⟩,⟨Z3300,(R (R Z7526 u18 18) u82 82),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z971 91),Z4704,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1821 52),(R (R Z5994 u68 68) u99 99),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6949 u18 18) u82 82),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3538,(R Z7736 u99 99),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7786 u99 99),(R u65 Z25 65)⟩,⟨(R u85 Z1073 85),(R Z4784 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1894 101),(R Z6066 u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2800,(R (R Z7001 u99 99) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z387,Z3810,Z387,Z387⟩,⟨Z1244,Z5099,Z1244,Z1244⟩,⟨Z2181,(R (R (R Z6366 u18 18) u82 82) u99 99),Z2181,Z2181⟩,⟨(R u57 Z2956 57),(R Z7298 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,⟨(R u91 Z1429 91),(R Z5386 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2370,(R Z6610 u104 104),Z2370,Z2370⟩,⟨(R Z3208 u94 94),(R Z7444 u99 99),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z784,Z4532,Z784,Z784⟩,⟨Z1626,Z5771,Z1626,Z1626⟩,⟨(R u52 Z2553 52),(R Z6843 u68 68),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3339,(R (R Z7564 u18 18) u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R Z7817 u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1147 u82 82) u94 94),(R (R Z4834 u8 8) u56 56),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u37 Z1960 37),(R Z6135 u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,Z7058,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z497 74),Z3859,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5156,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2258 108),(R Z6449 u94 94),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7341,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z687,Z4264,Z687,Z687⟩,⟨Z1507,(R Z5439 u56 56),Z1507,Z1507⟩,⟨Z2403,(R (R (R Z6717 u18 18) u68 68) u82 82),Z2403,Z2403⟩,⟨Z3258,Z7474,Z3258,Z3258⟩⟩,⟨⟨Z811,Z4588,Z811,Z811⟩,⟨Z1657,(R Z5813 u56 56),Z1657,Z1657⟩,⟨(R Z2642 u116 116),(R Z6871 u68 68),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3385,(R Z7665 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3691,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,(R (R Z4885 u8 8) u56 56),Z1182,Z1182⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6270,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R (R Z7086 u18 18) u82 82) u99 99),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),(R Z5189 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,(R (R Z6502 u94 94) u104 104),Z2276,Z2276⟩,⟨(R u57 Z3118 57),(R Z7369 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z728,Z4352,Z728,Z728⟩,⟨Z1525,Z5529,Z1525,Z1525⟩,⟨Z2439,(R (R Z6771 u68 68) u104 104),Z2439,Z2439⟩,⟨(R Z3285 u56 56),(R (R Z7511 u18 18) u82 82),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z829,(R Z4659 u56 56),Z829,Z829⟩,⟨Z1760,(R Z5954 u68 68),Z1760,Z1760⟩,⟨Z2700,Z6926,Z2700,Z2700⟩,⟨Z3460,(R (R Z7700 u94 94) u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3743,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5065,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2145 108),(R Z6316 u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),Z7135,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4048 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1397 27),Z5341,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,(R Z6578 u99 99),Z2329,Z2329⟩,⟨Z3178,(R (R (R Z7403 u18 18) u82 82) u104 104),Z3178,Z3178⟩⟩,⟨⟨Z759,Z4460,Z759,Z759⟩,⟨(R u91 Z1586 91),Z5693,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2471,(R (R (R (R Z6798 u18 18) u68 68) u82 82) u104 104),Z2471,Z2471⟩,⟨Z3305,(R (R (R (R Z7531 u18 18) u82 82) u99 99) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z980 91),(R Z4720 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1828 52),(R (R Z6000 u68 68) u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2762,(R (R Z6954 u18 18) u82 82),Z2762,Z2762⟩,⟨Z3545,(R Z7742 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3599,(R Z7794 u99 99),(R u65 Z32 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4789 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1899 101),(R Z6071 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,(R Z7007 u99 99),Z2804,Z2804⟩⟩,⟨⟨(R Z403 u104 104),Z3816,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1248,Z5127,Z1248,Z1248⟩,⟨(R Z2195 u44 44),(R (R (R Z6370 u18 18) u82 82) u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2976 121),(R (R (R Z7309 u18 18) u82 82) u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4180,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1457,Z5401,Z1457,Z1457⟩,⟨Z2376,(R Z6619 u104 104),Z2376,Z2376⟩,⟨Z3219,Z7451,Z3219,Z3219⟩⟩,⟨⟨Z793,Z4548,Z793,Z793⟩,⟨Z1631,Z5776,Z1631,Z1631⟩,⟨(R Z2588 u116 116),(R (R (R Z6848 u68 68) u99 99) u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3351,(R Z7640 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z113,Z3642,Z113,Z113⟩,⟨Z1158,(R Z4852 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1970 37),(R (R Z6238 u18 18) u82 82),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2854,(R Z7071 u94 94),Z2854,Z2854⟩⟩,⟨⟨(R u74 Z504 74),Z3864,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5169,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 Z2262 108),Z6469,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3052,(R Z7347 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z699,Z4284,Z699,Z699⟩,⟨Z1511,Z5457,Z1511,Z1511⟩,⟨Z2414,(R Z6729 u68 68),Z2414,Z2414⟩,⟨Z3263,Z7480,Z3263,Z3263⟩⟩,⟨⟨Z817,Z4604,Z817,Z817⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5847 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2649 52),(R (R Z6887 u18 18) u82 82),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3403,Z7679,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3707,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1187 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2093 121),Z6286,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2917 57),(R (R Z7092 u18 18) u82 82),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3976 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R Z5264 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2290 37),(R Z6513 u94 94),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3138 121),(R Z7375 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z739,Z4384,Z739,Z739⟩,⟨(R u27 Z1558 27),(R Z5568 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2449,(R Z6778 u68 68),Z2449,Z2449⟩,⟨Z3291,(R (R (R Z7516 u18 18) u82 82) u94 94),Z3291,Z3291⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4672,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1773,(R Z5970 u68 68),Z1773,Z1773⟩,⟨(R u37 Z2714 37),Z6936,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3470,(R (R Z7706 u94 94) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z331,Z3750,Z331,Z331⟩,⟨Z1231,Z5076,Z1231,Z1231⟩,⟨(R u74 Z2152 74),Z6329,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2943 121),(R Z7143 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4088,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1401 27),Z5361,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,(R Z6590 u99 99),Z2345,Z2345⟩,⟨Z3183,(R (R Z7409 u18 18) u82 82),Z3183,Z3183⟩⟩,⟨⟨Z770,Z4476,Z770,Z770⟩,⟨(R u91 Z1596 91),Z5711,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2480 108),(R (R (R Z6804 u18 18) u68 68) u82 82),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3311,(R (R (R Z7537 u18 18) u82 82) u99 99),Z3311,Z3311⟩⟩,⟨⟨Z995,(R Z4752 u8 8),Z995,Z995⟩,⟨(R u52 Z1837 52),(R Z6018 u68 68),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6972,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3551,(R Z7747 u104 104),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3570,(R (R Z7771 u99 99) u104 104),(R u1 Z11 1)⟩,⟨(R (R Z1036 u68 68) u82 82),(R Z4762 u8 8),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u37 Z1881 37),(R (R Z6045 u18 18) u82 82),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2790,(R (R Z6984 u94 94) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R Z347 u69 69),Z3760,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1236,Z5081,Z1236,Z1236⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6355 u18 18) u82 82),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2949 57),(R Z7150 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z639,Z4116,Z639,Z639⟩,⟨(R u91 Z1422 91),Z5376,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2354 u38 38),(R Z6598 u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3195,Z7431,Z3195,Z3195⟩⟩,⟨⟨Z775,Z4504,Z775,Z775⟩,⟨Z1616,Z5737,Z1616,Z1616⟩,⟨(R u121 Z2519 121),(R Z6826 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3319,(R (R (R Z7544 u18 18) u82 82) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7806 u104 104),(R u1 Z39 1)⟩,⟨Z1111,(R Z4796 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1938 101),Z6090,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2827 u56 56),(R Z7014 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3833,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1253,Z5141,Z1253,Z1253⟩,⟨(R u108 Z2251 108),(R (R Z6389 u18 18) u82 82),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2981 121),(R (R Z7315 u18 18) u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z674,Z4220,Z674,Z674⟩,⟨(R Z1496 u94 94),Z5409,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2381,(R Z6627 u104 104),Z2381,Z2381⟩,⟨Z3233,(R Z7459 u99 99),Z3233,Z3233⟩⟩,⟨⟨(R Z802 u8 8),Z4568,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1650,(R Z5783 u56 56),Z1650,Z1650⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6855 u68 68) u99 99),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3373,Z7649,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3651,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1173,(R Z4861 u8 8),Z1173,Z1173⟩,⟨(R u101 Z1998 101),(R Z6250 u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2887,Z7077,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z510 74),Z3875,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1366 27),Z5177,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u108 Z2268 108),Z6486,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3097 108),Z7357,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u74 Z708 74),Z4304,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1516,Z5470,Z1516,Z1516⟩,⟨Z2431,(R (R Z6739 u68 68) u99 99),Z2431,Z2431⟩,⟨Z3270,(R (R Z7502 u18 18) u82 82),Z3270,Z3270⟩⟩,⟨⟨Z822,Z4628,Z822,Z822⟩,⟨Z1726,Z5855,Z1726,Z1726⟩,⟨(R u52 Z2657 52),Z6896,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3439,(R (R Z7688 u94 94) u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z293,Z3716,Z293,Z293⟩,⟨Z1199,(R Z4948 u56 56),Z1199,Z1199⟩,⟨Z2134,(R (R Z6295 u18 18) u82 82),Z2134,Z2134⟩,⟨(R u121 Z2930 121),(R (R Z7119 u94 94) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z570,(R Z4008 u8 8),Z570,Z570⟩,⟨(R u91 Z1390 91),Z5316,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),Z6558,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,Z7389,Z3155,Z3155⟩⟩,⟨⟨Z749,Z4416,Z749,Z749⟩,⟨(R u27 Z1566 27),(R Z5634 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2460 u44 44),(R Z6788 u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3297,(R (R (R Z7522 u18 18) u82 82) u99 99),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z964 91),Z4692,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1791,(R (R Z5985 u68 68) u94 94),Z1791,Z1791⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6944,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3530,(R Z7724 u94 94),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z7782 u99 99),(R u65 Z21 65)⟩,⟨(R (R Z1040 u68 68) u116 116),(R Z4768 u8 8),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u101 Z1890 101),(R Z6057 u94 94),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2796,Z6996,Z2796,Z2796⟩⟩,⟨⟨(R Z352 u69 69),Z3795,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1241,Z5085,Z1241,Z1241⟩,⟨(R u74 Z2162 74),(R (R (R Z6360 u18 18) u82 82) u94 94),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2953 57),(R (R Z7293 u18 18) u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z644,Z4144,Z644,Z644⟩,⟨(R u91 Z1426 91),Z5380,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2367,(R Z6607 u104 104),Z2367,Z2367⟩,⟨Z3205,(R Z7438 u94 94),Z3205,Z3205⟩⟩,⟨⟨Z780,Z4520,Z780,Z780⟩,⟨Z1622,Z5758,Z1622,Z1622⟩,⟨(R u52 Z2542 52),(R (R Z6837 u68 68) u94 94),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3327,(R (R Z7555 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3620,(R Z7811 u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1125 85),(R Z4815 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1957 u104 104),Z6110,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2837,Z7029,Z2837,Z2837⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3841,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5151,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2255 108),(R (R Z6394 u18 18) u82 82),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7335 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z681,Z4244,Z681,Z681⟩,⟨Z1504,(R Z5413 u56 56),Z1504,Z1504⟩,⟨Z2392,Z6666,Z2392,Z2392⟩,⟨Z3247,(R Z7465 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z807,Z4584,Z807,Z807⟩,⟨(R Z1654 u94 94),Z5787,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u52 Z2600 52),(R (R Z6861 u68 68) u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3380,(R Z7661 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3670,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1178 85),(R Z4866 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2016,(R Z6262 u104 104),Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7083 u18 18) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1376 27),Z5181,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2272 108),(R (R Z6497 u94 94) u99 99),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3110 57),(R Z7365 u99 99),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4328,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1521,Z5496,Z1521,Z1521⟩,⟨Z2435,(R (R (R Z6765 u18 18) u68 68) u82 82),Z2435,Z2435⟩,⟨Z3277,(R (R Z7507 u18 18) u82 82),Z3277,Z3277⟩⟩,⟨⟨Z826,Z4648,Z826,Z826⟩,⟨(R Z1737 u38 38),(R Z5869 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2667 52),(R Z6921 u94 94),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3446,(R Z7695 u94 94),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3722,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1206,Z5057,Z1206,Z1206⟩,⟨(R (R Z2141 u10 10) u44 44),Z6310,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2934 121),(R Z7128 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4036 u8 8) u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1394,(R Z5323 u56 56),Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R (R Z6570 u99 99) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3173,(R (R (R Z7400 u18 18) u82 82) u94 94),Z3173,Z3173⟩⟩,⟨⟨Z755,Z4448,Z755,Z755⟩,⟨(R u91 Z1580 91),(R Z5668 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,(R (R (R (R Z6795 u18 18) u68 68) u82 82) u94 94),Z2465,Z2465⟩,⟨Z3301,(R (R Z7528 u18 18) u82 82),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z973 91),Z4708,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1822,(R (R Z5996 u68 68) u99 99),Z1822,Z1822⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6950 u18 18) u82 82) u99 99),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3539,(R Z7738 u99 99),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7788 u99 99),(R u65 Z26 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4786 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R Z6068 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2801,(R Z7003 u99 99),Z2801,Z2801⟩⟩,⟨⟨Z393,Z3811,Z393,Z393⟩,⟨Z1245,Z5100,Z1245,Z1245⟩,⟨Z2188,(R (R (R Z6367 u18 18) u82 82) u99 99),Z2188,Z2188⟩,⟨(R u121 Z2973 121),(R Z7299 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z660,Z4164,Z660,Z660⟩,⟨(R u91 Z1430 91),Z5388,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2371,(R Z6611 u104 104),Z2371,Z2371⟩,⟨(R Z3209 u94 94),(R Z7445 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z787,Z4536,Z787,Z787⟩,⟨Z1627,Z5773,Z1627,Z1627⟩,⟨(R u52 Z2555 52),(R Z6845 u68 68),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3340,(R (R Z7566 u18 18) u82 82),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,Z7834,(R u1 Z99 1)⟩,⟨Z1148,(R Z4838 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1961 37),(R Z6140 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,(R Z7059 u99 99),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z498 74),Z3860,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5159,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2259 108),(R Z6457 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7343 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z691,Z4272,Z691,Z691⟩,⟨Z1508,Z5449,Z1508,Z1508⟩,⟨Z2404,(R (R Z6722 u68 68) u99 99),Z2404,Z2404⟩,⟨Z3259,Z7476,Z3259,Z3259⟩⟩,⟨⟨Z812,Z4592,Z812,Z812⟩,⟨(R Z1658 u94 94),(R Z5819 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6872 u68 68),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3386,Z7673,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z247,Z3692,Z247,Z247⟩,⟨Z1183,(R Z4887 u8 8),Z1183,Z1183⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6273,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R (R Z7087 u18 18) u82 82) u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3888,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),Z5190,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),(R (R Z6504 u94 94) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),(R Z7371 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z729,(R Z4356 u56 56),Z729,Z729⟩,⟨Z1526,Z5545,Z1526,Z1526⟩,⟨Z2443,(R Z6774 u68 68),Z2443,Z2443⟩,⟨(R Z3288 u56 56),(R (R (R Z7512 u18 18) u82 82) u94 94),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z830,(R Z4660 u56 56),Z830,Z830⟩,⟨Z1761,(R Z5965 u68 68),Z1761,Z1761⟩,⟨(R u37 Z2703 37),Z6927,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3463,(R (R Z7702 u94 94) u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3746,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5066,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6317 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2940 121),(R Z7139 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4052,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1398 27),(R Z5348 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2336,(R Z6580 u99 99),Z2336,Z2336⟩,⟨Z3179,(R (R Z7405 u18 18) u82 82),Z3179,Z3179⟩⟩,⟨⟨Z763,Z4464,Z763,Z763⟩,⟨(R u91 Z1590 91),Z5700,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2473 108),(R (R (R Z6800 u18 18) u68 68) u82 82),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3307,(R (R (R Z7533 u18 18) u82 82) u99 99),Z3307,Z3307⟩⟩,⟨⟨(R u91 Z982 91),Z4724,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1830 52),(R Z6006 u68 68),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2771,(R (R Z6956 u18 18) u82 82),Z2771,Z2771⟩,⟨Z3546,(R Z7743 u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R Z7795 u99 99),(R u65 Z33 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4792 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R Z6072 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2805,(R Z7008 u99 99),Z2805,Z2805⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z3817,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1249,(R Z5134 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2197 108),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2977 121),(R (R Z7310 u18 18) u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4184,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),Z5403,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2377,(R Z6622 u104 104),Z2377,Z2377⟩,⟨Z3220,(R (R Z7453 u99 99) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z796,Z4552,Z796,Z796⟩,⟨Z1640,Z5778,Z1640,Z1640⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z6850 u68 68) u99 99),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3352,(R Z7641 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R Z4854 u8 8),Z1167,Z1167⟩,⟨(R u37 Z1971 37),(R (R Z6239 u18 18) u82 82),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2855,Z7072,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z506 74),Z3866,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1355 u82 82) u94 94),Z5171,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨(R u108 Z2263 108),Z6473,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u52 Z3070 52),(R Z7351 u94 94),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z701,Z4288,Z701,Z701⟩,⟨Z1512,Z5459,Z1512,Z1512⟩,⟨Z2418,(R Z6732 u68 68),Z2418,Z2418⟩,⟨Z3264,Z7481,Z3264,Z3264⟩⟩,⟨⟨Z818,(R Z4608 u56 56),Z818,Z818⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5848 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2650 52),(R Z6890 u94 94),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3432,Z7680,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3708,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1188 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2106 121),Z6288,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2918 57),(R (R Z7093 u18 18) u82 82),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3980 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z5276,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),(R Z6534 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),(R Z7376 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z740,Z4396,Z740,Z740⟩,⟨(R u27 Z1559 27),(R Z5594 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2450,(R (R (R Z6779 u18 18) u68 68) u82 82),Z2450,Z2450⟩,⟨Z3292,(R (R (R Z7517 u18 18) u82 82) u94 94),Z3292,Z3292⟩⟩,⟨⟨Z936,Z4676,Z936,Z936⟩,⟨Z1786,(R (R (R Z5973 u18 18) u68 68) u82 82),Z1786,Z1786⟩,⟨(R Z2722 u21 21),(R Z6937 u99 99),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3472,(R (R Z7707 u94 94) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z332,Z3752,Z332,Z332⟩,⟨Z1232,Z5077,Z1232,Z1232⟩,⟨(R u108 Z2154 108),Z6338,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2945 121),(R Z7144 u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,⟨(R u27 Z1402 27),Z5363,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2348,(R Z6591 u99 99),Z2348,Z2348⟩,⟨Z3184,(R (R Z7410 u18 18) u82 82),Z3184,Z3184⟩⟩,⟨⟨Z771,Z4480,Z771,Z771⟩,⟨(R u91 Z1597 91),(R Z5713 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2485 u104 104),(R (R (R Z6805 u18 18) u68 68) u82 82),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3313,(R (R (R Z7538 u18 18) u82 82) u99 99),Z3313,Z3313⟩⟩,⟨⟨(R u52 Z999 52),(R Z4753 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R Z6022 u68 68),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R Z2778 u38 38),(R Z6973 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3563,Z7754,Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31879 ok31879)
