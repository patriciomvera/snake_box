import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s30386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 4094042157) (lf 123156845821996) (lf 4094042157) (lf 4094042157)) (node (lf 40136939708425) (lf 1112496872717058108) (lf 40136939708425) (lf 40136939708425)) (lf 62129856716849)) (node (node (lf 3020136453) (lf 13087473688) (lf 3020136453) (lf 3020136453)) (node (lf 434227) (lf 139654889193596) (lf 434227) (lf 434227)) (node (lf 1080987069898670280) (lf 9445399573259522048008) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2040055)) (node (node (lf 1261038683667202056) (lf 1035935128222482476) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16845873339) (lf 9150485875051465343020) (lf 16845873339) (lf 16845873339)) (node (lf 191323345420316) (lf 9445795893325266255886) (lf 191323345420316) (lf 191323345420316)) (lf 70927023841345)) (node (node (lf 1859747) (lf 1135030264486920288) (lf 1859747) (lf 1859747)) (node (lf 12819226783) (lf 2023475) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 9445669822222513602628) (lf 1941613) (lf 1941613)) (lf 3244303))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 4228243471) (lf 139650057355316) (lf 4228243471) (lf 4228243471)) (node (lf 936859236700815496) (lf 1112519962998456388) (lf 936859236700815496) (lf 936859236700815496)) (lf 141303419117745)) (node (node (lf 113261375897743) (lf 15436636262) (lf 113261375897743) (lf 113261375897743)) (node (lf 16443220149) (lf 7379481341585722294300) (lf 16443220149) (lf 16443220149)) (node (lf 117112149942421) (lf 7674737322161552801800) (lf 117112149942421) (lf 117112149942421)) (lf 8523833403)) (node (node (lf 14698143901) (lf 954870335466537012) (lf 14698143901) (lf 14698143901)) (node (lf 68723839311925) (lf 7084360467899201519662) (lf 68723839311925) (lf 68723839311925)) (node (lf 2105569) (lf 8781532965983954173972) (lf 2105569) (lf 2105569)) (lf 70926084087873)) (node (node (lf 15369412741) (lf 1144052856904466556) (lf 15369412741) (lf 15369412741)) (node (lf 106115557171377) (lf 12013600776) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104127639781) (lf 129756331606096) (lf 139104127639781) (lf 139104127639781)) (lf 3506473))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664227982) (lf 139650862661696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480325) (lf 1112518864292118608) (lf 15906480325) (lf 15906480325)) (lf 2056419)) (node (node (lf 83418980840616371454885892) (lf 1116999920173121560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564839) (lf 9372080982320913285148) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 7674512145478718750734) (lf 14430150809) (lf 14430150809)) (lf 8389566525)) (node (node (lf 499741) (lf 1035935129564659776) (lf 499741) (lf 499741)) (node (lf 139100906021037) (lf 9298167918430513791028) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676963) (lf 7674728336952530599984) (lf 15906676963) (lf 15906676963)) (lf 141304224686273)) (node (node (lf 15503515811) (lf 117658213859356) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 16577052686) (lf 1630403) (lf 1630403)) (lf 9298226494919463764140) (lf 3473719))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751783085) (lf 125359358771296) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893165199) (lf 1153052355081461870) (lf 13893165199) (lf 13893165199)) (lf 7852433461)) (node (node (lf 5838725143) (lf 878296496611885096) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 6862999537914772619308) (lf 12953526453) (lf 12953526453)) (node (lf 16711753881) (lf 107761669537806) (lf 16711753881) (lf 16711753881)) (lf 2089087)) (node (node (lf 15100797081) (lf 1026937276360065108) (lf 15100797081) (lf 15100797081)) (node (lf 9298023808193998979228) (lf 9372026963314640552008) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1108012517094375590) (lf 8781532987974186729532) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326211)) (node (node (lf 101716705222793) (lf 95668786282536) (lf 101716705222793) (lf 101716705222793)) (node (lf 56630687899719) (lf 1153002877057654804) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058031) (lf 3260741)))) (node (node (node (node (lf 286727) (lf 3293521) (lf 286727) (lf 286727)) (node (lf 12685025453) (lf 139649520484396) (lf 12685025453) (lf 12685025453)) (node (lf 1477220814650114056) (lf 12617932860) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 70926083956785)) (node (node (lf 147337511141380) (lf 13087637548) (lf 147337511141380) (lf 147337511141380)) (node (lf 1482931) (lf 9372026936926361485336) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 96766150443016) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 1253527) (lf 1135014320024813612) (lf 1253527) (lf 1253527)) (node (lf 35738222026805) (lf 8265105209906579554348) (lf 35738222026805) (lf 35738222026805)) (node (lf 8523620383) (lf 7674638249566820237332) (lf 8523620383) (lf 8523620383)) (lf 70927023743073)) (node (node (lf 12148121763) (lf 1117018065000661092) (lf 12148121763) (lf 12148121763)) (node (lf 1581121) (lf 1112485874110955528) (lf 1581121) (lf 1581121)) (node (lf 59930565189677) (lf 8781713136357328388164) (lf 59930565189677) (lf 59930565189677)) (lf 3227925))) (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318524477583) (lf 125356808634426) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679555) (lf 13288128563) (lf 1679555) (lf 1679555)) (lf 1153054011731607728)) (node (node (lf 1220755) (lf 16913031292) (lf 1220755) (lf 1220755)) (node (lf 466983) (lf 9298113862040845713436) (lf 466983) (lf 466983)) (node (lf 134704470204565) (lf 114358336749576) (lf 134704470204565) (lf 134704470204565)) (lf 16980598971)) (node (node (lf 12550660243) (lf 1116999922052169780) (lf 12550660243) (lf 12550660243)) (node (lf 33538661785629) (lf 9150422825756193669166) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 8781541973183208931348) (lf 15504023779) (lf 15504023779)) (lf 141304359002353)) (node (node (lf 1026919682362589316) (lf 125354526933016) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 141300197728433) (lf 1112518859460280328) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507057823917) (lf 130857722298476) (lf 132507057823917) (lf 132507057823917)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688749) (lf 131954818023496) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449747535) (lf 1153057308252569680) (lf 7449747535) (lf 7449747535)) (lf 1859763)) (node (node (lf 99516339658901) (lf 954870333855924252) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023591) (lf 7379472340983537303592) (lf 2023591) (lf 2023591)) (node (lf 16711868617) (lf 7231916388498450808846) (lf 16711868617) (lf 16711868617)) (lf 141304224768189)) (node (node (lf 12684861589) (lf 1144021520621748288) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472885) (lf 8855337980866691924032) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676933) (lf 7674737344151785357360) (lf 15906676933) (lf 15906676933)) (lf 141303419248833)) (node (node (lf 1384489) (lf 131951865233436) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 1112485874916261908) (lf 55531042054213) (lf 55531042054213)) (lf 69826572574823) (lf 3277117))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607919) (lf 138553498501216) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 78074452492296) (lf 62128917192777) (lf 62128917192777)) (lf 16712114357)) (node (node (lf 10671546515) (lf 900827139132686376) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 9297969755648862617644) (lf 12953526441) (lf 12953526441)) (node (lf 1117010369560772760) (lf 7674737325460087685134) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304358985919)) (node (node (lf 15101075613) (lf 1135023667417153620) (lf 15101075613) (lf 15101075613)) (node (lf 8523358271) (lf 9298240000213807661152) (lf 8523358271) (lf 8523358271)) (node (lf 7449976939) (lf 114361826410556) (lf 7449976939) (lf 7449976939)) (lf 3178761)) (node (node (lf 7181033507) (lf 117659019165736) (lf 7181033507) (lf 7181033507)) (node (lf 98531217821732469624815622) (lf 882803945067020336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9372026984762366017742) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3178845) (lf 548899) (lf 548899)) (node (lf 129754989985965) (lf 131953073193006) (lf 129754989985965) (lf 129754989985965)) (node (lf 110514274869385) (lf 1112497972765573188) (lf 110514274869385) (lf 110514274869385)) (lf 132507192107217)) (node (node (lf 1216014783430647814) (lf 13087752250) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482805) (lf 6346436651858344083484) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 7305757404690416893960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693423836756623416)) (node (node (lf 101715094446217) (lf 954870335063883822) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064504365) (lf 9371954890327439704108) (lf 33539064504365) (lf 33539064504365)) (node (lf 1576329145255313438) (lf 7231970434992514236436) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 70926889590881)) (node (node (lf 11611218053) (lf 1117019164512288870) (lf 11611218053) (lf 11611218053)) (node (lf 11806492703664705601592) (lf 882803942382665736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68726792429613) (lf 8707800060372300988486) (lf 68726792429613) (lf 68726792429613)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221903) (lf 138550948364346) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794255) (lf 1062958370958917683) (lf 1794255) (lf 1794255)) (lf 2023669)) (node (node (lf 1728659) (lf 878296495538143256) (lf 1728659) (lf 1728659)) (node (lf 1515699) (lf 9150593952646429409308) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 130851011411976) (lf 14430134471) (lf 14430134471)) (lf 16846250171)) (node (node (lf 119857371906194) (lf 954870335869190202) (lf 119857371906194) (lf 119857371906194)) (node (lf 95509714830349899919622172) (lf 8265042160611307880494) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1876069) (lf 8781587009179482718228) (lf 1876069) (lf 1876069)) (lf 141304358969537)) (node (node (lf 3154452519) (lf 86871887822876) (lf 3154452519) (lf 3154452519)) (node (lf 17248559289) (lf 846775145766289422) (lf 17248559289) (lf 17248559289)) (lf 139104127590605) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (node (lf 35737416605737) (lf 123159530176596) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302181903) (lf 16577822828) (lf 5302181903) (lf 5302181903)) (lf 8121131109)) (node (node (lf 7822122132367603810436) (lf 1116999920441557020) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 9297942731852075089960) (lf 3825639449) (lf 3825639449)) (node (lf 16711950549) (lf 8707655914397899292686) (lf 16711950549) (lf 16711950549)) (lf 141304224653501)) (node (node (lf 1564831) (lf 1026930679290298440) (lf 1564831) (lf 1564831)) (node (lf 103915996946589) (lf 9371954901322555981888) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400242012121219142) (lf 8707800048277673082928) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9482770506746634698944)) (node (node (lf 1333096278779019272) (lf 92369580261406) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 11953940565910645915652) (lf 1112497969544347668) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 69826438291503) (lf 3408193))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607913) (lf 131956831289446) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513271053890756686) (lf 6493920521460625080328) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547861)) (node (node (lf 14429642887) (lf 1035935127954047016) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 7379562415175108132908) (lf 16711622825) (lf 16711622825)) (node (lf 2056411) (lf 114358739402766) (lf 2056411) (lf 2056411)) (lf 9445881521099734106302)) (node (node (lf 1008911880251736216) (lf 1080981571400237142) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 8523341855) (lf 9298276037806919712880) (lf 8523341855) (lf 8523341855)) (node (lf 8255299691) (lf 7674737355146901635140) (lf 8255299691) (lf 8255299691)) (lf 3178765)) (node (node (lf 1342130966965354530) (lf 131952670539816) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127008023044231) (lf 12013928496) (lf 127008023044231) (lf 127008023044231)) (lf 9372026984762097385646) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 123157382692916) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 13154803780) (lf 14027399365) (lf 14027399365)) (lf 132507191877809)) (node (node (lf 113811198828687) (lf 14362894422) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685090997) (lf 7822194192156302082076) (lf 12685090997) (lf 12685090997)) (node (lf 7852433477) (lf 107761266884616) (lf 7852433477) (lf 7852433477)) (lf 1153058410315284664)) (node (node (lf 1515673) (lf 1116999921649516590) (lf 1515673) (lf 1515673)) (node (lf 68723570860077) (lf 9298276000423524368428) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838161) (lf 7305793440084505690132) (lf 8657838161) (lf 8657838161)) (lf 70926889394241)) (node (node (lf 15369314437) (lf 1135039060579942512) (lf 15369314437) (lf 15369314437)) (node (lf 12953575613) (lf 936823494652878856) (lf 12953575613) (lf 12953575613)) (node (lf 13429788191944845590572) (lf 130855172161606) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176731410598) (lf 125357211287616) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925339) (lf 13960110160) (lf 1925339) (lf 1925339)) (lf 2007219)) (node (node (lf 46731190542357) (lf 954870333587488792) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023609) (lf 9298239962830412316700) (lf 2023609) (lf 2023609)) (node (lf 1108003719927611542) (lf 9445804897225986129928) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658067565)) (node (node (lf 1286173) (lf 900827140743299136) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 7084387492795500675124) (lf 139101174472891) (lf 139101174472891)) (node (lf 1603345246266892386) (lf 140747421515796) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 141304224751857)) (node (node (lf 11745435815) (lf 98966515908636) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 936826795805245454) (lf 581699) (lf 581699)) (lf 9298240007368016167116) (lf 3473717))) (node (node (node (lf 11208351879) (lf 3539315) (lf 11208351879) (lf 11208351879)) (node (lf 11216124826914795126824) (lf 123159664394326) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14027448519) (lf 17180917811) (lf 14027448519) (lf 14027448519)) (lf 8389566549)) (node (node (lf 7822230220957885309060) (lf 1026927928028200990) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705081) (lf 7084333445201925619756) (lf 8120705081) (lf 8120705081)) (node (lf 16711852185) (lf 103363622961166) (lf 16711852185) (lf 16711852185)) (lf 1153060609606975676)) (node (node (lf 10671595673) (lf 1135017070347386952) (lf 10671595673) (lf 10671595673)) (node (lf 7084401006900703232156) (lf 9298276011418640646208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143526567) (lf 140749300564016) (lf 131407143526567) (lf 131407143526567)) (lf 3195139)) (node (node (lf 97318121824393) (lf 126454441230366) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 12013699092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 110621361578709332299202606) (lf 3547567))) (node (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564880044) (lf 138554572243056) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8855446076609906966728) (lf 7674512142180183867400) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 991351)) (node (node (lf 1261021641035644936) (lf 878297596391964716) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8254890043) (lf 9298023798844391161900) (lf 8254890043) (lf 8254890043)) (node (lf 8389304349) (lf 129751902421006) (lf 8389304349) (lf 8389304349)) (lf 2105473)) (node (node (lf 1335331) (lf 1026943873429831776) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 135798813253640) (lf 17114341567) (lf 17114341567)) (node (lf 15906726115) (lf 9445624786226239815748) (lf 15906726115) (lf 15906726115)) (lf 3293453)) (node (node (lf 7315267629) (lf 98967589650476) (lf 7315267629) (lf 7315267629)) (node (lf 8486466154191170060422) (lf 1062946277069520944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129856946257) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 59927477755949) (lf 131952938975276) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120453641) (lf 891816085010481203) (lf 44535120453641) (lf 44535120453641)) (lf 70926084186193)) (node (node (lf 17985404932) (lf 13087506460) (lf 17985404932) (lf 17985404932)) (node (lf 483379) (lf 8855211858086892765208) (lf 483379) (lf 483379)) (node (lf 1080987069898653896) (lf 7231916385199915925512) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2089207)) (node (node (lf 10268893333) (lf 1080958476085649452) (lf 10268893333) (lf 10268893333)) (node (lf 16845889723) (lf 9371846803936382615596) (lf 16845889723) (lf 16845889723)) (node (lf 1567320846488993820) (lf 9445804900524521013262) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70927023808625)) (node (node (lf 11611218083) (lf 1144037463741677664) (lf 11611218083) (lf 11611218083)) (node (lf 17114325167) (lf 135805658841139) (lf 17114325167) (lf 17114325167)) (node (lf 62129722712165) (lf 129755526299716) (lf 62129722712165) (lf 62129722712165)) (lf 3260687))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (node (lf 876623) (lf 1153057307447263300) (lf 876623) (lf 876623)) (lf 1153054011731837136)) (node (node (lf 927837191354310790) (lf 16107044931) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16443154581) (lf 8855337961075482624028) (lf 16443154581) (lf 16443154581)) (node (lf 16443416773) (lf 108860778528776) (lf 16443416773) (lf 16443416773)) (lf 17114833147)) (node (node (lf 12550643859) (lf 1008913530995081268) (lf 12550643859) (lf 12550643859)) (node (lf 35738221912093) (lf 9150395804158429397038) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821457) (lf 9445615752638705991700) (lf 17248821457) (lf 17248821457)) (lf 116061638510497148659695712)) (node (node (lf 810742502202294404) (lf 85772107743256) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 12953559225) (lf 16577003528) (lf 12953559225) (lf 12953559225)) (node (lf 130307900350637) (lf 130855843250256) (lf 130307900350637) (lf 130307900350637)) (lf 3162411))) (node (node (node (lf 1613957) (lf 3260783) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1071971067906097203) (lf 1695823) (lf 1695823)) (lf 2056403)) (node (node (lf 83418980840616371656237060) (lf 1135014318682636312) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564823) (lf 7895981169550786134046) (lf 1564823) (lf 1564823)) (node (lf 15101255881) (lf 81373390077966) (lf 15101255881) (lf 15101255881)) (lf 8389500989)) (node (node (lf 1286293) (lf 1080971125838446656) (lf 1286293) (lf 1286293)) (node (lf 139100906021021) (lf 9298239976024551850036) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789637) (lf 107763951239216) (lf 15369789637) (lf 15369789637)) (lf 141304224555201)) (node (node (lf 11745419399) (lf 123155772080156) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 1153019920428040206) (lf 1728707) (lf 1728707)) (lf 9298240007367613317292) (lf 3522871))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 132503030849709) (lf 126458870415456) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714383) (lf 5460875831733246869512) (lf 16040714383) (lf 16040714383)) (lf 16980582645)) (node (node (lf 10268893331) (lf 878297596123529256) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 7084360466799689891884) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227720) (lf 8707745986390446866446) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8658083951)) (node (node (lf 15101075615) (lf 1035944475614822484) (lf 15101075615) (lf 15101075615)) (node (lf 4362592315) (lf 9372026969911710318676) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720617126) (lf 9445615774628938547260) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)) (node (node (lf 828759099802173576) (lf 102265856147496) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217821735768226848834) (lf 1153019920830693396) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 140203907735759) (lf 3293509)))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 15906250925) (lf 98967723868206) (lf 15906250925) (lf 15906250925)) (node (lf 1477224663142154248) (lf 12617441340) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 13577380161132323242032)) (node (node (lf 1171471) (lf 11677491246) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 7895918118056491204636) (lf 1532083) (lf 1532083)) (node (lf 14698586323) (lf 8707655911099364409352) (lf 14698586323) (lf 14698586323)) (lf 1693423836756623476)) (node (node (lf 10268876937) (lf 1144021519279570988) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026797) (lf 9371909854331165917228) (lf 35738222026797) (lf 35738222026797)) (node (lf 8523538463) (lf 96766955749396) (lf 8523538463) (lf 8523538463)) (lf 70927023743041)) (node (node (lf 15369347235) (lf 1135032463510175844) (lf 15369347235) (lf 15369347235)) (node (lf 70922862567473) (lf 846751500763291656) (lf 70922862567473) (lf 70922862567473)) (node (lf 68727060930661) (lf 9445795923012080205892) (lf 68727060930661) (lf 68727060930661)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 131403519221927) (lf 126456320278586) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794253) (lf 13289021510) (lf 1794253) (lf 1794253)) (lf 1153054011597390000)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (node (lf 466967) (lf 8265105201110486532124) (lf 466967) (lf 466967)) (node (lf 1098995421161226388) (lf 8707800026287440527368) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114816747)) (node (node (lf 14698143891) (lf 1135014320561684532) (lf 14698143891) (lf 14698143891)) (node (lf 68723570810925) (lf 9297996778346138517550) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 9445624759837960749076) (lf 15772459235) (lf 15772459235)) (lf 141304359002337)) (node (node (lf 1026919682631024772) (lf 126454038577176) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 17248559293) (lf 1112519958971924488) (lf 17248559293) (lf 17248559293)) (node (lf 139104396091597) (lf 140753327095916) (lf 139104396091597) (lf 139104396091597)) (lf 3326251))) (node (node (node (lf 1543626759) (lf 3441009) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622121) (lf 136352864600136) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465167) (lf 15838576691) (lf 5436465167) (lf 5436465167)) (lf 9224480056518695862450)) (node (node (lf 117110136316053) (lf 963877533110681628) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 6641611585233067819048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 7305703364793423233038) (lf 14430052505) (lf 14430052505)) (lf 139105067180221)) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 8855446067257749012544) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547845) (lf 108863462883376) (lf 16443547845) (lf 16443547845)) (lf 9482770506747171700960)) (node (node (lf 26940786663433) (lf 136349911810076) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910847266882) (lf 846758097833058324) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 62129856897071) (lf 3309885))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 106114751766697) (lf 139653010145376) (lf 106114751766697) (lf 106114751766697)) (node (lf 12396716473473078771784) (lf 8707502788712033533960) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980549861)) (node (node (lf 14429642899) (lf 954870334661230632) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 7084387488397454164012) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253129368) (lf 108861181181966) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304358887615)) (node (node (lf 15101075609) (lf 1144030866671910996) (lf 15101075609) (lf 15101075609)) (node (lf 4228341791) (lf 9372026976508780085344) (lf 4228341791) (lf 4228341791)) (node (lf 8255283307) (lf 129754989428796) (lf 8255283307) (lf 8255283307)) (lf 3211529)) (node (node (lf 1342104577880981538) (lf 123156577386536) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 113812943986823) (lf 936845484885434416) (lf 113812943986823) (lf 113812943986823)) (lf 9372026984762366017710) (lf 3227975)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195229) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (node (lf 14027399367) (lf 936856486645727300) (lf 14027399367) (lf 14027399367)) (lf 132507192107185)) (node (node (lf 1216014783430770703) (lf 13087801408) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11363716799950966136882) (lf 7379454319987958022172) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1744981) (lf 103363220307976) (lf 1744981) (lf 1744981)) (lf 17249018101)) (node (node (lf 10268876937) (lf 1008913530592428078) (lf 10268876937) (lf 10268876937)) (node (lf 33539064504349) (lf 9150666019036560490540) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 7305757411287486660628) (lf 1843297) (lf 1843297)) (lf 70926889590849)) (node (node (lf 15369347241) (lf 1135033563021803622) (lf 15369347241) (lf 15369347241)) (node (lf 11806492703664705601584) (lf 882780301741817864) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 13429788193594314408036) (lf 8781587036667273412678) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473689))) (node (node (node (lf 172037) (lf 3424615) (lf 172037) (lf 172037)) (node (lf 131403384938639) (lf 139650460008506) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925327) (lf 1062958371697426502) (lf 1925327) (lf 1925327)) (lf 2056437)) (node (node (lf 1220629) (lf 878300893584719896) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 9298167905236374257692) (lf 1564857) (lf 1564857)) (node (lf 14430134423) (lf 140746616209416) (lf 14430134423) (lf 14430134423)) (lf 9372081034554964132026)) (node (node (lf 119859250970780) (lf 1026927929907249210) (lf 119859250970780) (lf 119859250970780)) (node (lf 95509714816837451367415836) (lf 9150620984139798331438) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930162520133) (lf 9445669795834234535956) (lf 59930162520133) (lf 59930162520133)) (lf 141304358904033)) (node (node (lf 6912548903) (lf 92369446043676) (lf 6912548903) (lf 6912548903)) (node (lf 17248559281) (lf 882783596854009870) (lf 17248559281) (lf 17248559281)) (lf 139104127590573) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3391859) (lf 11208302727) (lf 11208302727)) (node (lf 62125695672361) (lf 126458065109076) (lf 62125695672361) (lf 62125695672361)) (node (lf 909391) (lf 15972810803) (lf 909391) (lf 909391)) (lf 8121131093)) (node (node (lf 7822230220957885309074) (lf 1144021518205829148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639541) (lf 8265006128515753967656) (lf 8120639541) (lf 8120639541)) (node (lf 15101239449) (lf 8781442890692871716878) (lf 15101239449) (lf 15101239449)) (lf 139104664527037)) (node (node (lf 10671546511) (lf 1035937878545055816) (lf 10671546511) (lf 10671546511)) (node (lf 139100905971885) (lf 9150666030031676768320) (lf 139100905971885) (lf 139100905971885)) (node (lf 13208400242012121219110) (lf 8781587024572645507120) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482770504547611443392)) (node (node (lf 10920724719606218145800) (lf 105563719991326) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377247941) (lf 936830091722645524) (lf 125908377247941) (lf 125908377247941)) (lf 110621361578709332567834702) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 864788446912544936) (lf 136354877866086) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513271053890756680) (lf 6936642379230459625480) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16443547829)) (node (node (lf 7895918115861830975622) (lf 1080971124227833896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 8265006130714777223212) (lf 16711622809) (lf 16711622809)) (node (lf 8389402709) (lf 8707800029585975410702) (lf 8389402709) (lf 8389402709)) (lf 1153061709118619838)) (node (node (lf 123158188507292) (lf 1117010368419266646) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575611) (lf 9372063014101892137072) (lf 12953575611) (lf 12953575611)) (node (lf 909419) (lf 108864805060676) (lf 909419) (lf 909419)) (lf 3195149)) (node (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093634) (lf 11812134960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9372022478413690945710) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 61026184060943) (lf 126455917625396) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 13154312260) (lf 114912455598217) (lf 114912455598217)) (lf 141303419347153)) (node (node (lf 95668115988614) (lf 15033172035) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447573) (lf 8264916049926136627228) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 8707745983091911983112) (lf 5704818709) (lf 5704818709)) (lf 2056315)) (node (node (lf 12416393353) (lf 1135014320159031342) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 9372062976718496792620) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838161) (lf 7674728321559367811092) (lf 8657838161) (lf 8657838161)) (lf 70926621089889)) (node (node (lf 12148121733) (lf 1144046259834699888) (lf 12148121733) (lf 12148121733)) (node (lf 141300197744829) (lf 936847137911209992) (lf 141300197744829) (lf 141300197744829)) (node (lf 13429788193594314358828) (lf 140750776959046) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408169))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 1071953480082833550) (lf 131954281152576) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1053962173398220994) (lf 13959618640) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2056439)) (node (node (lf 46732801155093) (lf 1008913529116033048) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 9372026939125384740892) (lf 1564851) (lf 1564851)) (node (lf 15101255893) (lf 6493920524759159963662) (lf 15101255893) (lf 15101255893)) (lf 70926889492541)) (node (node (lf 4093878293) (lf 954870336271843392) (lf 4093878293) (lf 4093878293)) (node (lf 103916399665309) (lf 9297996781644673400884) (lf 103916399665309) (lf 103916399665309)) (node (lf 1603345245797105732) (lf 9445795896623801139220) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 141304224751841)) (node (node (lf 11342766215) (lf 102265050841116) (lf 11342766215) (lf 11342766215)) (node (lf 680003) (lf 1112503466699915278) (lf 680003) (lf 680003)) (lf 9298240007368016167084) (lf 3522869))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 11216124835161333678124) (lf 131955757547606) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040730831) (lf 17181335680) (lf 16040730831) (lf 16040730831)) (lf 8389566517)) (node (node (lf 1677910035) (lf 1080971123556745246) (lf 1677910035) (lf 1677910035)) (node (lf 3825541145) (lf 7379481350381815316524) (lf 3825541145) (lf 3825541145)) (node (lf 16711950537) (lf 8781496933888400261134) (lf 16711950537) (lf 16711950537)) (lf 1153060609606910140)) (node (node (lf 12953313437) (lf 1144024269602144328) (lf 12953313437) (lf 12953313437)) (node (lf 9298023808194401697964) (lf 9372062987713613070400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 7305793462074738245692) (lf 131407143297191) (lf 131407143297191)) (lf 3227907)) (node (node (lf 12416589993) (lf 131951999451166) (lf 12416589993) (lf 12416589993)) (node (lf 8412670170696942895236) (lf 9933086740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203907735787) (lf 3178821))) (node (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564880040) (lf 139654083887216) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1008921229322191048) (lf 81372987424776) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1040503)) (node (node (lf 1261038683667218452) (lf 878307491996762156) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11585104751533025091634) (lf 9371810775139363586092) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 191323345518676) (lf 130851414065166) (lf 191323345518676) (lf 191323345518676)) (lf 70927023841401)) (node (node (lf 319523) (lf 1035951072684589152) (lf 319523) (lf 319523)) (node (lf 12819325103) (lf 135802302988339) (lf 12819325103) (lf 12819325103)) (node (lf 16846266603) (lf 114362363281476) (lf 16846266603) (lf 16846266603)) (lf 3326221)) (node (node (lf 499757) (lf 102266124582956) (lf 499757) (lf 499757)) (node (lf 8486466157489704943750) (lf 1071953476324278320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856946225) (lf 3260747))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 7315267629) (lf 136350985551916) (lf 7315267629) (lf 7315267629)) (node (lf 44535120437257) (lf 936852081955274803) (lf 44535120437257) (lf 44535120437257)) (lf 70926084186161)) (node (node (lf 17985536004) (lf 13087522846) (lf 17985536004) (lf 17985536004)) (node (lf 417827) (lf 8855446045267516456984) (lf 417827) (lf 417827)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (lf 2023655)) (node (node (lf 84122774184073) (lf 1080971124496269356) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004373065261234) (lf 8265096202707324796972) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8523620439) (lf 7231916391796985692180) (lf 8523620439) (lf 8523620439)) (lf 70927023808609)) (node (node (lf 12148088995) (lf 1035953271707844708) (lf 12148088995) (lf 12148088995)) (node (lf 17114325151) (lf 140754065293363) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930667) (lf 130855037943876) (lf 68727060930667) (lf 68727060930667)) (lf 3293455))) (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 7449468943) (lf 109963645616186) (lf 7449468943) (lf 7449468943)) (node (lf 181426532761666) (lf 936857586157355078) (lf 181426532761666) (lf 181426532761666)) (lf 1153054011731837104)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 9150485866255372320796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 8707754990291166740488) (lf 14295802005) (lf 14295802005)) (lf 16980599019)) (node (node (lf 14698127507) (lf 1026927929504596020) (lf 14698127507) (lf 14698127507)) (node (lf 68723839311917) (lf 9297969756748374245422) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 108861583835156) (lf 6913040483) (lf 6913040483)) (lf 116061638510497148122693696)) (node (node (lf 1026919682631073954) (lf 92369177608216) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 141300197728441) (lf 1062924286098300936) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104396091621) (lf 140751448047696) (lf 139104396091621) (lf 139104396091621)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 26941189365801) (lf 125357748158536) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465223) (lf 1071971072536854608) (lf 5436465223) (lf 5436465223)) (lf 2056371)) (node (node (lf 99516339626131) (lf 1144021517937393688) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023615) (lf 8264916051025648255006) (lf 2023615) (lf 2023615)) (node (lf 16711950551) (lf 8707529813608332689422) (lf 16711950551) (lf 16711950551)) (lf 114852675792889672658419772)) (node (node (lf 1548445) (lf 1116999922857476160) (lf 1548445) (lf 1548445)) (node (lf 106115557138605) (lf 9298023806540972556346) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081079493) (lf 8707746005082144538672) (lf 134706081079493) (lf 134706081079493)) (lf 141303956250849)) (node (node (lf 15503581351) (lf 125354795368476) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 1153057303823384590) (lf 1859779) (lf 1859779)) (lf 1957999) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751783081) (lf 131956428636256) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071971074416623758) (lf 6936615357632695353352) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16712114405)) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 8264952087519248678956) (lf 12416622745) (lf 12416622745)) (node (lf 1008923978503880856) (lf 8781532962685419290638) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 115457138711704186634747966)) (node (node (lf 12953297049) (lf 1080980471888609364) (lf 12953297049) (lf 12953297049)) (node (lf 4362592303) (lf 9372026971011221946454) (lf 4362592303) (lf 4362592303)) (node (lf 9076870067985174806694) (lf 108864268189756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 3959808045) (lf 105564391079976) (lf 3959808045) (lf 3959808045)) (node (lf 98530627489893313900199942) (lf 1153057304226037780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203907735727) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3162451) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 105564793733166) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614661) (lf 16577429564) (lf 114912455614661) (lf 114912455614661)) (lf 13577380161132323012656)) (node (node (lf 1215997190170861574) (lf 13087653934) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466531) (lf 8264852999531353325596) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 8781442887394336833544) (lf 14698602707) (lf 14698602707)) (lf 13872528070710259515448)) (node (node (lf 12416393365) (lf 878307492130979886) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026781) (lf 9150593961442522431532) (lf 35738222026781) (lf 35738222026781)) (node (lf 1576329145255379022) (lf 8707655917696434176020) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 70927023611969)) (node (node (lf 15369412771) (lf 1144039662764933220) (lf 15369412771) (lf 15369412771)) (node (lf 11806208975238779568176) (lf 846775145363636232) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 62129722662957) (lf 9445804930211334963268) (lf 62129722662957) (lf 62129722662957)) (lf 3375385))) (node (node (node (lf 73733) (lf 3539301) (lf 73733) (lf 73733)) (node (lf 105015240155279) (lf 131953878499386) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925325) (lf 13288529990) (lf 1925325) (lf 1925325)) (lf 1007715)) (node (node (lf 1237139) (lf 878287699444989976) (lf 1237139) (lf 1237139)) (node (lf 974871) (lf 9371909845535072895004) (lf 974871) (lf 974871)) (node (lf 1761367) (lf 9445669789237164769288) (lf 1761367) (lf 1761367)) (lf 17114816731)) (node (node (lf 14698373279) (lf 1144021519816441908) (lf 14698373279) (lf 14698373279)) (node (lf 68723570810909) (lf 8265006131814288850990) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007331) (lf 114359142055956) (lf 15504007331) (lf 15504007331)) (lf 141304359002305)) (node (node (lf 1026919682631073924) (lf 131951596797976) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 12953526449) (lf 1153019920025387016) (lf 12953526449) (lf 12953526449)) (node (lf 139104396091565) (lf 140753461313646) (lf 139104396091565) (lf 139104396091565)) (lf 3178801))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688745) (lf 138551887888456) (lf 62125695688745) (lf 62125695688745)) (node (lf 647239) (lf 15839158380) (lf 647239) (lf 647239)) (lf 2007157)) (node (node (lf 117110136348821) (lf 1008913529384468508) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 7674638246268285353998) (lf 16711868569) (lf 16711868569)) (lf 141304224719085)) (node (node (lf 1302679) (lf 963880284506996808) (lf 1302679) (lf 1302679)) (node (lf 139101174472877) (lf 9150593972437638709312) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820260036) (lf 8781541988576371720240) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9482770506747171700928)) (node (node (lf 10920724719606218145800) (lf 138548935098396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 11953868501719538221060) (lf 846775146168942612) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 69826572574767) (lf 3350935))) (node (node (node (lf 9740205152083657170950) (lf 3219847) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132503030833321) (lf 136354743648356) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513262256791076936) (lf 8781289765007005958152) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549845)) (node (node (lf 10671546503) (lf 1008913530189774888) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 7379535393577343860780) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867118911640) (lf 8707754993589701623822) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 140204578824383)) (node (node (lf 105563720745112) (lf 1008923977362178134) (lf 105563720745112) (lf 105563720745112)) (node (lf 4228243487) (lf 9298276029010826690656) (lf 4228243487) (lf 4228243487)) (node (lf 893035) (lf 130854501072956) (lf 893035) (lf 893035)) (lf 3227913)) (node (node (lf 1342130966160048162) (lf 125355600674856) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 127008023060679) (lf 1112503468981616688) (lf 127008023060679) (lf 127008023060679)) (lf 8855513644349823500462) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (node (lf 3288719375) (lf 105565196386356) (lf 3288719375) (lf 3288719375)) (node (lf 114912455614601) (lf 1112503470323793988) (lf 114912455614601) (lf 114912455614601)) (lf 141303419363537)) (node (node (lf 96217938911367) (lf 13423370312) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 6641602571436743295004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933445) (lf 8781496930589865377800) (lf 5704933445) (lf 5704933445)) (lf 16712114361)) (node (node (lf 12416393353) (lf 1026927929101942830) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (node (lf 794705) (lf 103364025614356) (lf 794705) (lf 794705)) (lf 70926889525345)) (node (node (lf 12148088965) (lf 1144040762276560998) (lf 12148088965) (lf 12148088965)) (node (lf 11806492703664705568816) (lf 1112496869227397128) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13429734148749317144620) (lf 9445669823322025230406) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490073))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 131404458745999) (lf 109964048269376) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794243) (lf 1112519963132674118) (lf 1794243) (lf 1794243)) (lf 2007267)) (node (node (lf 46730922074131) (lf 878307490654584856) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515687) (lf 9371954881531346681884) (lf 1515687) (lf 1515687)) (node (lf 14430036119) (lf 8781713103371979554824) (lf 14430036119) (lf 14430036119)) (lf 2072701)) (node (node (lf 119859250954386) (lf 1080971125435793466) (lf 119859250954386) (lf 119859250954386)) (node (lf 106115557187765) (lf 9298194936729743179822) (lf 106115557187765) (lf 106115557187765)) (node (lf 64328745918533) (lf 129752305074196) (lf 64328745918533) (lf 64328745918533)) (lf 141304358904001)) (node (node (lf 6912598055) (lf 94568469331996) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 936826793187762190) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 130307497500845) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3424627) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446957) (lf 131955623329876) (lf 62126769446957) (lf 62126769446957)) (node (lf 647183) (lf 15973376110) (lf 647183) (lf 647183)) (lf 8121131061)) (node (node (lf 7822230218758660702340) (lf 900827138461597726) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543145) (lf 9298167911833444024360) (lf 4362543145) (lf 4362543145)) (node (lf 16711852233) (lf 7231970431693979353102) (lf 16711852233) (lf 16711852233)) (lf 1153060609606975724)) (node (node (lf 12819095695) (lf 1080973874818842696) (lf 12819095695) (lf 12819095695)) (node (lf 139100905971869) (lf 9298239982621621616704) (lf 139100905971869) (lf 139100905971869)) (node (lf 13208400238163494748198) (lf 129754184122416) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9482761497348356702400)) (node (node (lf 11879653543) (lf 123155906297886) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172896167502018) (lf 1112503467102568468) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 110620845065368920025317422) (lf 3506497))) (node (node (node (lf 756688309476966532) (lf 3473789) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8855301943827497320616) (lf 138553901154406) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 132505178579145) (lf 7231790284410349322248) (lf 132505178579145) (lf 132505178579145)) (lf 16443416757)) (node (node (lf 1253401) (lf 1116999921246863400) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 8855301941074556616748) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510256157) (lf 8781587005880947834894) (lf 6510256157) (lf 6510256157)) (lf 1153061708850118846)) (node (node (lf 123158188507288) (lf 1135024766928781398) (lf 123158188507288) (lf 123158188507288)) (node (lf 12953575599) (lf 9372081028500401651824) (lf 12953575599) (lf 12953575599)) (node (lf 1007723) (lf 8707755023276515573828) (lf 1007723) (lf 1007723)) (lf 3244301)) (node (node (lf 4094042157) (lf 138549740404776) (lf 4094042157) (lf 4094042157)) (node (lf 7896134315035445444742) (lf 16577331248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1974385) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 3154436111) (lf 131953475846196) (lf 3154436111) (lf 3154436111)) (node (lf 13490495625) (lf 16577495108) (lf 13490495625) (lf 13490495625)) (lf 141303419347121)) (node (node (lf 113260302033030) (lf 15033983072) (lf 113260302033030) (lf 113260302033030)) (node (lf 12416622741) (lf 8855211860285916020764) (lf 12416622741) (lf 12416622741)) (node (lf 7852433429) (lf 8781532959386884407304) (lf 7852433429) (lf 7852433429)) (lf 8523849851)) (node (node (lf 10671595667) (lf 878307492533633076) (lf 10671595667) (lf 10671595667)) (node (lf 35738221977645) (lf 9372080991117006307372) (lf 35738221977645) (lf 35738221977645)) (node (lf 17248821457) (lf 107762072190996) (lf 17248821457) (lf 17248821457)) (lf 70926621089857)) (node (node (lf 15369412781) (lf 1135043458626453624) (lf 15369412781) (lf 15369412781)) (node (lf 12953575601) (lf 1112503466297262088) (lf 12953575601) (lf 12953575601)) (node (lf 132507057873125) (lf 8781713137456840015942) (lf 132507057873125) (lf 132507057873125)) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176731410574) (lf 136352327729216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432133) (lf 16577593424) (lf 14027432133) (lf 14027432133)) (lf 2023635)) (node (node (lf 46732801187861) (lf 1026927927625547800) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466535) (lf 9298275991627431346204) (lf 1466535) (lf 1466535)) (node (lf 14430150857) (lf 7231790287708884205582) (lf 14430150857) (lf 14430150857)) (lf 8658067517)) (node (node (lf 237589) (lf 1008913531800387648) (lf 237589) (lf 237589)) (node (lf 139100906021045) (lf 8265006135112823734324) (lf 139100906021045) (lf 139100906021045)) (node (lf 1603345246266892356) (lf 103365904662576) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 141304224751809)) (node (node (lf 15503532199) (lf 105563585773596) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 9529876494) (lf 811075) (lf 811075)) (lf 8855504637150434525356) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333678120) (lf 136353804124246) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14027448463) (lf 17180917879) (lf 14027448463) (lf 14027448463)) (lf 7852564565)) (node (node (lf 2080579607) (lf 1116999920575774750) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 9150368781461153497132) (lf 8120639529) (lf 8120639529)) (node (lf 15101141145) (lf 7305793436785970806798) (lf 15101141145) (lf 15101141145)) (lf 1139548161054703804)) (node (node (lf 15100797085) (lf 963886881576763476) (lf 15100797085) (lf 15100797085)) (node (lf 9298023808194401632412) (lf 9372081002112122585152) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108016365720846534) (lf 107764756545596) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3252619)) (node (node (lf 11879653513) (lf 138549069316126) (lf 11879653513) (lf 11879653513)) (node (lf 8412670172895966150788) (lf 1071938082557026324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203907735783) (lf 3195205))) (node (node (node (lf 900812294652502150) (lf 3441023) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1080969475564863656) (lf 138555109113976) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080978823360118984) (lf 8707529810309797806088) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 974951)) (node (node (lf 10330428896601853558792) (lf 900827139401121836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819341499) (lf 8486403088396713525292) (lf 12819341499) (lf 12819341499)) (node (lf 191321466372124) (lf 140747018862606) (lf 191321466372124) (lf 191321466372124)) (lf 70927023841393)) (node (node (lf 811043) (lf 1080987068958376032) (lf 811043) (lf 811043)) (node (lf 12819325087) (lf 135802974158899) (lf 12819325087) (lf 12819325087)) (node (lf 16040943843) (lf 8707800059272789360708) (lf 16040943843) (lf 16040943843)) (lf 3162383)) (node (node (lf 7315365933) (lf 105564659515436) (lf 7315365933) (lf 7315365933)) (node (lf 1646665) (lf 882808885621522483) (lf 1646665) (lf 1646665)) (lf 70926084202577) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 7315365933) (lf 138550008840236) (lf 7315365933) (lf 7315365933)) (node (lf 12101424440460528091144) (lf 12616958003) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 62129722499121)) (node (node (lf 17985536028) (lf 13087604776) (lf 17985536028) (lf 17985536028)) (node (lf 417811) (lf 9298239960631389061144) (lf 417811) (lf 417811)) (node (lf 12470386349580669698066) (lf 7674638242969750470664) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 2023639)) (node (node (lf 10268893321) (lf 1116999921515298860) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 9298113870836938735660) (lf 1548349) (lf 1548349)) (node (lf 6510272543) (lf 7305703368091958116372) (lf 6510272543) (lf 6510272543)) (lf 70927023808577)) (node (node (lf 15369314467) (lf 1080989267981631588) (lf 15369314467) (lf 15369314467)) (node (lf 9371810785588751483038) (lf 806222407751811080) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 68726792478821) (lf 140750642741316) (lf 68726792478821) (lf 68726792478821)) (lf 3326223))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 61026049777679) (lf 123157785346106) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695949) (lf 1112503470458011718) (lf 1695949) (lf 1695949)) (lf 1085498367919390896)) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (node (lf 516153) (lf 9371846795140289593372) (lf 516153) (lf 516153)) (node (lf 16443416725) (lf 9445624753240890982408) (lf 16443416725) (lf 16443416725)) (lf 16980599003)) (node (node (lf 14698373277) (lf 1080971125033140276) (lf 14698373277) (lf 14698373277)) (node (lf 68723839311901) (lf 7084387489496965791790) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181475939) (lf 8707754996888236507156) (lf 7181475939) (lf 7181475939)) (lf 141304359002361)) (node (node (lf 1026915284316078212) (lf 105563317338136) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 12953559217) (lf 1062924286836965384) (lf 12953559217) (lf 12953559217)) (node (lf 132507057823949) (lf 9445804936808404729936) (lf 132507057823949) (lf 132507057823949)) (lf 3244331))) (node (node (node (lf 1006706695) (lf 3309935) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622125) (lf 126457259802696) (lf 35737416622125) (lf 35737416622125)) (node (lf 663631) (lf 1112519963803762768) (lf 663631) (lf 663631)) (lf 1859795)) (node (node (lf 117110136283283) (lf 774704902311346204) (lf 117110136283283) (lf 117110136283283)) (node (lf 1368215) (lf 9371720695450234617886) (lf 1368215) (lf 1368215)) (node (lf 15101255833) (lf 9445399576558056931342) (lf 15101255833) (lf 15101255833)) (lf 141304224768237)) (node (node (lf 12684861589) (lf 1135014321366990912) (lf 12684861589) (lf 12684861589)) (node (lf 106115557138589) (lf 8855337977568157040698) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443613413) (lf 8781532981377116962864) (lf 16443613413) (lf 16443613413)) (lf 141303956250817)) (node (node (lf 15503515783) (lf 126454307012636) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 792714901700608020) (lf 1613893) (lf 1613893)) (lf 62129856929839) (lf 3440955))) (node (node (node (lf 9740205143286557491204) (lf 3506553) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132503030849705) (lf 136354475212896) (lf 132503030849705) (lf 132503030849705)) (node (lf 1712209) (lf 7231763262812585050120) (lf 1712209) (lf 1712209)) (lf 16712114389)) (node (node (lf 14429659287) (lf 878307491728326696) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 8855247897879028072492) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227672) (lf 9445615749340171108366) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304358985967)) (node (node (lf 15100780697) (lf 1117009268907638868) (lf 15100780697) (lf 15100780697)) (node (lf 4362592287) (lf 9150666047623862812768) (lf 4362592287) (lf 4362592287)) (node (lf 1925227) (lf 8781541995173441486908) (lf 1925227) (lf 1925227)) (lf 3383707)) (node (node (lf 7181033517) (lf 109962437656616) (lf 7181033517) (lf 7181033517)) (node (lf 98531217785703672605851654) (lf 846773490995847216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773452463) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 15906349229) (lf 109962840309806) (lf 15906349229) (lf 15906349229)) (node (lf 13490512069) (lf 1071960072789655603) (lf 13490512069) (lf 13490512069)) (lf 141303419363565)) (node (node (lf 1216014782356905990) (lf 13087703092) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1466515) (lf 9371657643955939688476) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 7231970428395444469768) (lf 14430134419) (lf 14430134419)) (lf 1693419988264583224)) (node (node (lf 1253525) (lf 900827139535339566) (lf 1253525) (lf 1253525)) (node (lf 68723839311931) (lf 9298167914032467279916) (lf 68723839311931) (lf 68723839311931)) (node (lf 1576312651909808158) (lf 8781442893991406600212) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 70926889590897)) (node (node (lf 12148121769) (lf 1080990367493259366) (lf 12148121769) (lf 12148121769)) (node (lf 96718788228421268288241712) (lf 882780298319126536) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68727060930605) (lf 114362497499206) (lf 68727060930605) (lf 68727060930605)) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 131404458762415) (lf 136351925076026) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695939) (lf 16577511494) (lf 1695939) (lf 1695939)) (lf 111830139851395718072385586)) (node (node (lf 14161207443) (lf 878294296514854936) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123072213014) (lf 8855446047466539712540) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104419007622332438) (lf 129751499767816) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816699)) (node (node (lf 102265185861778) (lf 900827140340645946) (lf 102265185861778) (lf 102265185861778)) (node (lf 68723570745373) (lf 9298023799943902789678) (lf 68723570745373) (lf 68723570745373)) (node (lf 8634112179769926238370) (lf 8707800032884510294036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358969585)) (node (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 1153057303420731400) (lf 141300197695665) (lf 141300197695665)) (lf 132507057627309) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446959) (lf 139651399532616) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 15838666860) (lf 7449731143) (lf 7449731143)) (lf 8389599349)) (node (node (lf 6641530511650192507012) (lf 1080971123422527516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 9150368779262130241576) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 96766553096206) (lf 15101239497) (lf 15101239497)) (lf 141304224719037)) (node (node (lf 1302671) (lf 1008916280780783688) (lf 1302671) (lf 1302671)) (node (lf 139101174472861) (lf 9298167925027583557696) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 114361021104176) (lf 1892455) (lf 1892455)) (lf 9482770506747171569856)) (node (node (lf 1333096279248805926) (lf 139648446742556) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 11953940559313576148996) (lf 891794094777851924) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 61030076833839) (lf 3375425))) (node (node (node (lf 9740205152083657170948) (lf 3375485) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 132504104607917) (lf 138553766936676) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271052884099144) (lf 9445372551661757775880) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980549813)) (node (node (lf 14429708439) (lf 1026927928699289640) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 9297996777246626889772) (lf 12416524441) (lf 12416524441)) (node (lf 1794259) (lf 9445624756539425865742) (lf 1794259) (lf 1794259)) (lf 1153061709118619886)) (node (node (lf 123155906789528) (lf 1026938375871692886) (lf 123155906789528) (lf 123155906789528)) (node (lf 8523341871) (lf 9372063005305799114848) (lf 8523341871) (lf 8523341871)) (node (lf 7449960547) (lf 140750105870396) (lf 7449960547) (lf 7449960547)) (lf 3326217)) (node (node (lf 1342130966965370924) (lf 126455112319016) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127007083520135) (lf 11811577904) (lf 127007083520135) (lf 127007083520135)) (lf 9372026984762365821102) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 109963242962996) (lf 7449485359) (lf 7449485359)) (node (lf 13490512009) (lf 13153894451) (lf 13490512009) (lf 13490512009)) (lf 141303419363505)) (node (node (lf 113811198697607) (lf 14228676692) (lf 113811198697607) (lf 113811198697607)) (node (lf 11363716797751741530132) (lf 7084324429206577840156) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5704933397) (lf 7674728314962298044424) (lf 5704933397) (lf 5704933397)) (lf 17249018041)) (node (node (lf 1253513) (lf 1080971124630487086) (lf 1253513) (lf 1253513)) (node (lf 33539064438813) (lf 9372026947921477763116) (lf 33539064438813) (lf 33539064438813)) (node (lf 1056865) (lf 8707709960891962720276) (lf 1056865) (lf 1056865)) (lf 70926889525313)) (node (node (lf 15369412777) (lf 1117024662070427760) (lf 15369412777) (lf 15369412777)) (node (lf 11806492703664571351088) (lf 1112497968739041288) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 13429788193594314407980) (lf 129755660517446) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 855780697969049742) (lf 123158187999296) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925315) (lf 13959299123) (lf 1925315) (lf 1925315)) (lf 2007251)) (node (node (lf 29139004497941) (lf 900827138058944536) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 9150666010240467468316) (lf 1515671) (lf 1515671)) (node (lf 118211661586583) (lf 9445795890026731372552) (lf 118211661586583) (lf 118211661586583)) (lf 8389615725)) (node (node (lf 119859250970770) (lf 1144021520219095098) (lf 119859250970770) (lf 119859250970770)) (node (lf 106115557187757) (lf 9298276001523035996206) (lf 106115557187757) (lf 106115557187757)) (node (lf 13134604257418382426180) (lf 130851816718356) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141304358772929)) (node (node (lf 11342766243) (lf 95667980976156) (lf 11342766243) (lf 11342766243)) (node (lf 565315) (lf 936847138313863182) (lf 565315) (lf 565315)) (lf 139104127393965) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3473779) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446953) (lf 138552693194836) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731087) (lf 16577839214) (lf 7449731087) (lf 7449731087)) (lf 8389566565)) (node (node (lf 7822230220957683957892) (lf 1008913529518686238) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543129) (lf 9371954888128416448552) (lf 4362543129) (lf 4362543129)) (node (lf 14295834777) (lf 7305757407988951777294) (lf 14295834777) (lf 14295834777)) (lf 9445872513900345131196)) (node (node (lf 10671546511) (lf 1117002671837872200) (lf 10671546511) (lf 10671546511)) (node (lf 139100905906333) (lf 9372026958916594040896) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143526599) (lf 130853695766576) (lf 131407143526599) (lf 131407143526599)) (lf 3162371)) (node (node (lf 11342766217) (lf 125354929586206) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 9932529684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 110621361578709332567638062) (lf 3522881))) (node (node (node (lf 900803497552822404) (lf 3539325) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1080961229026328744) (lf 136355548954736) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132506252353737) (lf 7305577260705321746440) (lf 132506252353737) (lf 132506252353737)) (lf 9298276040562678857908)) (node (node (lf 13745439023113) (lf 1135014319756378152) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 9150449846254446313516) (lf 1531963) (lf 1531963)) (node (lf 8389402653) (lf 9445669792535699652622) (lf 8389402653) (lf 8389402653)) (lf 1148555360443678910)) (node (node (lf 123158188490904) (lf 1144031966183538774) (lf 123158188490904) (lf 123158188490904)) (node (lf 12953575583) (lf 9372081032898448162936) (lf 12953575583) (lf 12953575583)) (node (lf 16040960235) (lf 8781541999571487998020) (lf 16040960235) (lf 16040960235)) (lf 3260685)) (node (node (lf 401453) (lf 95669054717996) (lf 401453) (lf 401453)) (node (lf 8486430125394151096454) (lf 1062946276330856496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 70926084202605) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (node (lf 14027399305) (lf 1071964475467087940) (lf 14027399305) (lf 14027399305)) (lf 132507057660081)) (node (node (lf 113261375774854) (lf 15302418532) (lf 113261375774854) (lf 113261375774854)) (node (lf 12685058197) (lf 9297933718055750565916) (lf 12685058197) (lf 12685058197)) (node (lf 14295916741) (lf 9445615746041636225032) (lf 14295916741) (lf 14295916741)) (lf 8389615675)) (node (node (lf 12550660253) (lf 900827139937992756) (lf 12550660253) (lf 12550660253)) (node (lf 35738221977629) (lf 6862999539014284247086) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843409) (lf 8707745989688981749780) (lf 1843409) (lf 1843409)) (lf 70926620958785)) (node (node (lf 15369347205) (lf 1144050657881211000) (lf 15369347205) (lf 15369347205)) (node (lf 17248559295) (lf 9127223304) (lf 17248559295) (lf 17248559295)) (node (lf 132507057873069) (lf 9445804931310846591046) (lf 132507057873069) (lf 132507057873069)) (lf 3457321))) (node (node (node (lf 1220741) (lf 3342701) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715618958) (lf 138551351017536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906513101) (lf 1062963873282097232) (lf 15906513101) (lf 15906513101)) (lf 2023603)) (node (node (lf 83418980732527781374738436) (lf 1080971123154092056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466519) (lf 9372062967922403770396) (lf 1466519) (lf 1466519)) (node (lf 16711868629) (lf 7305577264003856629774) (lf 16711868629) (lf 16711868629)) (lf 8389566573)) (node (node (lf 4093878293) (lf 1026927930309902400) (lf 4093878293) (lf 4093878293)) (node (lf 103916399599773) (lf 9298023803242437673012) (lf 103916399599773) (lf 103916399599773)) (node (lf 130307497681093) (lf 7305793455477668479024) (lf 130307497681093) (lf 130307497681093)) (lf 141304224686305)) (node (node (lf 11745419427) (lf 116558702215196) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 12013649934) (lf 1614019) (lf 1614019)) (lf 9298240007368015970476) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333661736) (lf 138552827412566) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16040714439) (lf 17181892736) (lf 16040714439) (lf 16040714439)) (lf 7852564533)) (node (node (lf 5838675991) (lf 1144021518340046878) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 9371729710346070769708) (lf 8120639513) (lf 8120639513)) (node (lf 16711950489) (lf 7674728318260832927758) (lf 16711950489) (lf 16711950489)) (lf 1153060609204256956)) (node (node (lf 12953313433) (lf 1008922877850550356) (lf 12953313433) (lf 12953313433)) (node (lf 9298010295745849426076) (lf 9298239987019668127816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108016365720846502) (lf 8707746011679214305340) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163)) (node (node (lf 12416524425) (lf 94569274638376) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 1071955127537877012) (lf 1630279) (lf 1630279)) (lf 132507192058063) (lf 3227973))) (node (node (node (lf 900812294652502148) (lf 3309953) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670284) (lf 8781316786604770230280) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 974935)) (node (node (lf 1261038683667218440) (lf 963877534184423468) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 138001528627387) (lf 8855337969871575646252) (lf 138001528627387) (lf 138001528627387)) (node (lf 191323345518620) (lf 8781713106670514438158) (lf 191323345518620) (lf 191323345518620)) (lf 70927023841377)) (node (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 135803645329459) (lf 17114325179) (lf 17114325179)) (node (lf 16846282987) (lf 8781587035567761784900) (lf 16846282987) (lf 16846282987)) (lf 3211535)) (node (node (lf 892973) (lf 109962706092076) (lf 892973) (lf 892973)) (node (lf 44535120453701) (lf 882808889044140092) (lf 44535120453701) (lf 44535120453701)) (lf 70926084202545) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p30386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15408580391e53105c03b4f278596043414e80ce9e4b1f743b54f2388be10ea790c2290595211e41088469e3f1b8c2eb4f1d822e05da789c10b1e253c6e1d68f149e3301341dc876b0efe1fa40338069011e02441f280df06da06c46ee4f1580a23c5278bc39d045e09ea78ac05305953c4e78980d09bbb3ae403382db1bb93c4e00e80749c27384c0e74f119c0e1652786c3ff006a3c342374f0f805a3c3a3b7c7cd0edd3c3e7848f0d90063c2e3b980829e13100c237407f8a3211c203ec07d002a01fa0d6c0491d7106960d68019034908ce02c8233013d3c1e33586dc9dab113476a47c3855e1f643e14ecd8ea23b343a94f0580460352781c3bf087a0f5a780c76b0ee721b43b94d63877e010c1ec48178d72358a3f0c817108a1f82182c28b09e20c1277fc14f01391ab635686f29dfb1b0c2cb47af8f5e097a77dcd350936360a77cc7af04b53bde027803900e93bd637582350bdd3bce5208a370e0a28f2778c10f02dd3bbe08c81749067218c4194eed82e605bc17583b49dd70054773485390a618ba774c01f034d3b9e00f81a29dcb1aa409a48399026200a037c83910da200a036c06f000201b23f7c8630fdd3b8e060878990b61e22770c1b904713b7e14583049dbb0bcc1654edb88763b662bf857d0c953b5e1df803d083a0f6276ac44708a6364a769c02508753b4607a80d09d9f18d432086dc9d9b198c36e4ecb8d520c12764c3c50c953b1e28b84fe9d8b3a940ba4ec38a463a3a760c14f1d7d1f2642287c88ef71f343bd481390da204a75fc04f01393af601680848847108c7564ebb857a19242af4eb9805a01a275bc42701393ad60ff80869d671b24367864a9d63015420883f69d5f08dc2f94ead9d3e0212755c4a501a13aa610482729d4f1b0c10381410b2e371c0434ea5873e0ec41654ea388523a86147828d00513a7e6e385968f6320843d84e79806a39e274ec15302aa0b2a74dc1b31b613a6601980891b8e165241ec82110793a5e02183da8bb7178c2ed843a9c4f1a0c1bf8e268de71a0c3794e95807a10741ed4e9385e2078a2e6c69d0cf61bf42e686e49d230a2406482e505493a3e30a847e9d1b043c0bb47ff8ffe1092745c7dd10053a2601a8e87810a3a162368e838ef61f344054e8186f20ed2723c0850eea01a43b6c85b0ed921e672388789cff199c34c42fb85060bea43dc87b10f139f673b80849cf71dfc3eec86d0fb939e604183cd1cef1dec3e687e49ceb1fac42d87808faf1f5c3ec88769ce7044c03b47b790c61eda738c0bb05291f1643d87c48d2319e43484e6f870208da736cd4f1a960ffc6a14e6b837a1582732c3751cc939a605d8d1c9ccf1a0c37982c309711e3605b878d052939960dc8265046d398e08b80769c3f1a0470f4e358502195471a4e618cd6169436a4e358cf20b4c71a4e5f821e033a72ec3830bca06e41204e5b8c861b6272cc68105e2387a72bc3830bd9395616082b303c5394e174837904e20ed234cc68105e21a62728c6810d31392672481a69bbb073c1578ddd0f311eee0a08d148ecb1d943dd429585020a52727c6830d461bba726ce3d01f9392e144834905c219bc1524e298d0a38a2724c5a50db5391e43d885c9c770b7433c8e3a8f3f213c3cf4e458b5a1b6a721c7d310c3218c4304e418cd61b6271fc0ff1c7b1d8c4334e3b83a61a3c71cc79f109e219271bc28905c20a9271ac68f052638ce3da885e9c6319ac2d2854d0c821b52717c66f0db138b63b287d68f231e4407f4835909e20d2715c6810cca38a415a869890a31a0433482e70d311e363c780fa8ecf1d9c428862e8f171e2c3c6478f8f6a1e3a714c5290ac11ed643987b49c4f1abc37947bd8ece1ef4157479d8fa6218c3ce482f90f620ba712c06518f5388e07d82af1bba1e32710c1c50bc2158a3c8c79110c61f4a70fc6630d312136427884c9c3b19141654e1b8d46192a70cc7cf0719385e34183830de61bd4322822b05951e5607982ca8ec71d8c3ca4e1585161a0c357864a9c2720bc43d8798901f07fc2b685968f1721ec407423d8d461bc211dc23b058208f236fc8450f151b6e36f86330db5384633686dc9c1f1a140e0852d0abd2dc65a88b6b0e3a2dba5a9cb5316e21c045b94e0d815204c2705c6710a99382617781e29c0f20ec3efc85b0fbd381617481e31c070b041da43f787820fda700c2e905de05d26ffc28f01d2370a6fec1bd0ac537ee0e285290abd37e612c87af8ee621b43d74df7813a027c03c807701de0e041778dc28f4721ac3d1475d810a1dd43ae87df079d37d627f8df38eee1ea642288168ebf1d7c3d44df18aee10ea6f7c10b019d37b630f847e9bd718442bb85bc8f4b21b43d24de9843602426e4cdc90f49379e22e847c9bcb15cc10b81ec8fcf21ac3f34de38bf616526f0c56d0b29377e15787b31bbb21ec3de4ddb83ba01e26ecc7a310d61dc26ebc04d0121375621f86111ba7116c23e4dd1870a37163518dc49b9f108c0f64dcd8ee21df6435877c9b97041c1654dc990da1dfa6e3c83d10421de2241c45d013d1206240842709053716341872b0de5370e34281bd0595370623180a29b7f061c0cc80289b7b0d9c1ca4dbb8d06179c0e285649b7306f42af4db78a4a14e26dac2cf05020c741494db3859e0c241c74db18a4a154a6d7c183032200a2345c6790d15) (ReplayFast.packedGroup 6 0x15b43fa43d7894a0f5a76dc45f1db5024e10d8092a08715b40fc81eca08315b40f65003826a400c098485b88c201541fb885b07e937a622b8de8a07f0b4c346503d844a375a81dc2c7047140e6357837f0de140de1be81349f4300dc7d045458abe0fca29fc4f109de14fc2a2864aa06b1ea421243d7881e0f5a819c49320631f7c1e6502f829638326f1c5691bc540b622987be9e430274790809ea0571244325502985ca0a92813cfeb01114096089804f1e5d3c861c08f20a04700ec0278ddaa04310ec09a86b11dbd407e3b587731e5940760c68028a03705fc1655019896a0b2a80bc23501414056231809ca027015c02c82caa00311048004e138366384c4275011803e06a20e9c7bd0f32074a7fcc3c11ff1403e0a5808e9bbb044c6ee500d807601da805c1050595402602f82caa00f0df476f5005811e3734041500386fa1f62800c5491ef93ffe02380669ffb3fac0414f5d8a623d727fdc51709f53fe62bb8f229fef39dc79946df8dbe1dda7f4cfe91bad3fd605480cf030a00a27f9c0cf0cea03427f8c46304663a7475f4f0f88c63c3a7f7c1171e5d3fb60428feb9cee0f3a7f4c77f0ee602127f3c57b1fcb15e43254fe38d6a14027f0c1a3034e151c1524fdf87ce084c2a785ec9fbb007c03a4fdb83ee15cc75e8fd98ef61ffa7ebc77b1fab07dc75e4fd38ae61efa7e8c5730fe93f3e1df844108753f3625884909f97115474d4fc9839201a2755c0411d5539d62208e749f8f02ac2484fc58046069a73ac5491ac503661f38e751bad034e06c801701a53f0e2ba81ee9f83016c2308873013e08a474e83ad1f7f04640bb4fbd89de192a7ddc049005a1dc43ba87e70eda1f7c1f381ad079e0f34418c5250366154c32e8831103614e27dcc14f1e853ede01f81a7004603427dac37b0fb13df62bb820b1ef93ece09e849b1cf13ec63cb882c9f5f1dc47d6c77d1f153eae2318ebe9f53107403b4fa78d9a192a435c7790ee21d7c3be886a9f4b00240484fa39bb237927b2c03d022e3d927d0c49b07993c261058f089f3f3e2c3bf8f9d8ee6021a7cdc5210ea93e663b880889f2f010c2a483dc9f2b1d543a986a30ded3e4e1bf86af0ded3e461e785f51ef53e3e294855e9f1b14e441587f89f1708546eb4f899b9e3a6a7c3c457044a3a6a7c2c427086616f2157c835055d3e0e74e809d0142015c11682ca9f03027402b82ca9eff12941ee4f7d8c2616f27a3c4571e8d3dee29885bc9ef300ec02781dd1eef045c03a4f758af615e47b9c49f0946192a784c03b0c26077413b8f1704fa08ac7848dcb822a372a7b8c77b01053dbe1fe8e629edb12d40794f6b87fa0f3a7b4c41700f13c2e78587e89ecf19b436c4f658822015403b4f6385963d8607480ed00513d7e3be808e9ebb1ad42cc4f5b8d7218142cd45878b0e14027acc01d00ed3d5e02a80289eab1ae430285969ea708547a9877f01213d4e3d2856d042a1fd400881ec9ea33c941e74f4f822e01f27a6c7ab03d93d2e29081729e933c5403a47ab8f561ffa7a3c0471bd13d161d9816c904f209c4184f43828638327a0c22d1dbd3cfe0bf80289e7b12843254f3b8766185c13d4f39827a00cc0444f378286377279ac5430a96192a799c49b07a13cc608381d89e4f00fc7934f2f8076077403a4f1b873a3c6a796c02d01053c3e118809e9e133c6c03a4ef5840a3af2777c103021a0b2a765c45f07e93b0e118846301413a6e02380909bef118402d80a29bbb02a40684db38d5e0dfc76f4db18436375a43fc023019d07862b4821b0bad07660ec81e1059521ce230805b013921c61d68eee90db011c3b8877d012121ae048800903d9218e0168ddc90b7013c6fb475d806a1d7242cc4451e1d215e2228f0890ab116c761485388c63bd2427c67d1d3520a633e8db08aab19f42aa45518cfa15422a9c67d0aa50f361db83cc87a30edc1e843cb876e0f2a1e7c3b7079d1a3633c868c8d1f19e434744af8cfe12ba372c67b0dc90f8e1dc83e287d30ee41f443e787720f9a149c28105250a5e140829687cb0ee41f2482386c636ca3ecc28b1d951e5e3ec87968ff7218c3fd475990c61d623e6c86310511d863e687608f571f343d547878f9a1e1a3fac86d0fe9004e43680128fe3208c3f8482b909e20aa413c87310a520864398870903721cc413480d904221fa3e5c8210f951d6e42d875a8fd7216c3f5448790d6121a3dfc86b0f7d1d5e43587568ffb21ac40d462f90b218ba3fdc8550c5d1fe642b862e890f203424344258ff610923fbc7f908491fd63fb84248f831ff421247bf8fea1092157c7c1055d1d663df82ae80271d6400947618ec2004a3adc75b00251d5e3ab80129baf11446eb4ebb807a0f6274ac3bf1d2917361b785cc9cd71a14735423d8d0608f274bc3bf1d2d38863428e209ca71cd47294dfb8d0a37ea6fec6851bf90fee1e083fa87e70f041f946ef8d061bba37bc6830ded1bc634186f089230f0c24843d7877e0f5a37ac6830de90a9614482a48ac31a142b045658d0a15922aec6850ab936d632f8db49b731a146dc455f8d0a157a2b1c6850ac50fe61e083f887eb0f041fa452f878a14ba1eac3bf07a90f761df83dc87b70efc1ed43d9877e0f6225cc687097108ce23182328c7f18fc75d484588ba3afa39cc7391cb1210e2eb85111086207e422881e9e57)) (q (ReplayFast.packedGroup 6 0x39ca7d5c14f1f5546be01d829903be068a8d6c25905aa096a8d5c2010282021a8d4c51b22cd469e0a78145025e028417e8238a34b052c87c51a380b600a28d0c4b50ab60b2a8cfd16d0f5a09628cec21504b1466e21b85f2a30301242019180a333052c256850ea32f147c23d5181a302215a8c6d18d012120e641c84fea32b05b426e8172a2733a6c0d88047011e00b403380dd06da44e28c9c23121294646089807ca0df41bc0334d5f83f6357a8c7c4ab09d93ba600a8ee8a31b1e1442385d69c1f007c70783f6a317116420a918980aa0fda8c3c5290ab9461628f8176a29b11648a651838896011c2379181a0ba01a28bfc40310ae41740d6517d809e120a8bdcdf9010d45e60a8816ca2ef133c03e5175815a05340985173853e068a8b8c14907560d828b7c1d702fe068a8b6c215012145ae0ee827ca27f15cc89f51698a8e15043254843813a027c0a582131085459e85890aca2cb057443951638a2a111c2385075885641d28b0c03d07b5457e36185691d3d45762248fa11d1611aa8adc28306d61f0a2aac1b30a4a15528acc46300b6155c1fb5157889217e42384ed389e20c047694d63887a358a8aac1f70109454e2b485711f193f7e026877d0fce3f7c0485151806210141e64827806a0f322b5c5250ad6209c414514f845a08a48388e9d02e94536209847aa29701241f35149840a02123f0c3cd0fc213ea8a3c51d0901422631a84aa9ee3377c84843a189fe3dc440c42ab8742076c13e410185a2422207cc101055603e2839c02d20e5402602e9008a28b00fc0685143858e078a8a0c459097144fe37185d2a27b368489dc3ff1b2d441e202804708961dc43ba877d0eda02440478069220e03741b681b122730b6c7115073808e112c8398066a26f012420080669e0b00fc78281aaa26b073c71c868ea2670ff47fe5131900e11b2742ce8501053c8e1e08f22a25f016c23083f4a25b1014657512b9036217a769ced3026944a6202846ca02300548085127889218042375007826a401c0985125807e0354891c023035144861858a14a23f11441f2511d934626e405d89bea237112c23651198276020a88bc45d01394456329868ca22719b436a5111870a1bd2887ca1d14760c24516510d80860f72577c04720de01a2575c1ff03f635aa570cae115f22ba41848aee95c32b84575831515c52b86187832115c1442e61e83ff185d44261e78e8b08d9441e202803100cd441601a8084a207112c04851019742101460c50ff8ee6200c23750fd8c1e420a87dce7701113ff601a8ffc81d703ac01450f9808e023287bc44b08dd43d663d8d1d080a34b2879c4390856183c2dc50f18caa40fa43bc76510ed43be01a8e7d079943b6222846ea1d71a1434185e8a1d3011c03450e7807e033a3aec3b70eb901860308ea0a1cb1df46eb50e39e2a01ea870c7710109437e25c83ed09d943762b484490f7d436e2b485f91d4d436630384709ebf011c7af877086630ccc19882cf052d435e2c187bea1ab04f485690d39be613f2868c4470fe9432686488029e3b0ecc78e50cf897e0fd2866c0b10921432e02683e6a1931dcc863c1ff010943161c08238a18703b40728076a183117423d50bf8dc61442424c5730bee07fc2eb80890ef6212274fce9f011142f61d3827887cb01341f250bb8d86140285cc7e10a0142de29083ab02ed42d61e690b38fc213f2422c14f108942c67418470a15f00b40238e9b011e3ae4033836d01ba09140d888628537044414d80cea15b00cc09e8082a15701241f250a99d160f322c3c03501050f461db8035093604f404187710eea1ddc3df87df0f52161c1e845c390a2068a2ddc5bb085a170a853c5e1214b07142af41bf80523a840df82ca8f3b1e741ca50a38d4a1a9c21d436f86de1b92850c015003e06aa84fc235213b0554050509b87fe11b284cc3b7080a1d7284bc6550d1d425602d8461013d424e34e86e4a123196416b83211ce138f632980fb1c7a1a32847c369072142361b38390a11710f475d4e9186aa3a42844c0bb01f5421e38982d90d1a390c1c850858c0e215a832c44b08de419404850838aee16fa840c6a30de541fe21f84789c271dd43b987df1c260f3a83ec61308c617b283dc7eb10ad1e6e1c286f688d7146c2fe846a82fb0134047417b82fa05ec3cd4e1380921dac3f4806700d20f9c16d8e12a0f31db4768484f904e213a83bc79f0f7140de81b8e0c8f37073c3cd85389f633ec429c5075887216f23cdc81b0f353cf62548f3ca0e74174236507182320424165506f9ebe1da2212c4250f5213ea7f2c5c30b7a1a947f2506d9c960692835c75b0ee941a66e68f86a0cf0ecc13e50658f0e202a831c7bf100141763b7880aa0b31084021842120b2417425283dd0a9235aa82ed05908420ff46b484471ad6345482e8f390ee6200c830c51508d9417e2a4820b07ba3dd42de505d9ad2324c6b28c09181a07cc2a483dd1eea04f42de85f510b11fae3f58804a0b335a46b28c9303fe0ee422290589b8f00b42ca8dc70109416e7418084a0b33af4821c56d1fb11eb63be87ac801300248214edb87823b6a82bc01d00f541562bb85eea0a7072413b5051889e3f42827c7dd079d41362b681f90b2a1f0641e87c0a09715b43df5049809a11440475047896a0fd2768c031079a019c2498ed0a08b) (ReplayFast.packedGroup 6 0x3e142df819706860dcc3ec434385060a0450940ed850e09fc1428035076e028404f837701da011402c82cb0eb62dec5c14099812a09fc83e8213045208b41a18dfb16f209f41d983ad01321bd451540998fb20262515c2831456303a5bcc27f20fa084c1a18dfb045a02545bc409981323b7a5bcc2830502303c0cb8a13143a286c76f85c90d5e28821a1c095242e16ea04cc63b0d623a7416585bf00ae3ada04bce9d1f01025685e8f3104fe0264114822d05060a040cb81db111e284c04a8b791702109c2198097059616fc6df80e3068502561168229012a484a04cc27f20fa409483a85bb23a61b4c36891cd04f208a411681db1f0a2de45c28099087e47dc90a8dec813300d404c4b7984fe2f3c04e4099839209fc04a8099170a054c74e8dc316f12e0e13f8b831d39485e141822d0fb227ec0fd8c06a0fb08c4231857720fa3c3c2f7827704f20284076838505d2370a5e7c057179d484e140819703b6223c90980e91b7d48562678b811fca0b2c0748490a39b0a0c14091cc97bb3b8c5ee521384fe2f3e5c082ca96f30fec5bc4b858d0e03bc1654b7d86b6047c1b04b7b8f4e2f3c5bd4b7996f22dfc5c18b7d170a17f48c05211880a4182907c5fd22c53c7e2298f1e94670eb413e4a2b945a28cc2e48a2a9cf3301c62c81fb0dc628226ecc0351cf235a2614c6e314f5300e6ec8c03185137662fe8c58981f0a0c1428035181e07ec0428dd903d5300e01a83ff180643b2812c0131dc640945eb4bbda41e0f3a009c0131779483614f81a4a3a70a0c140827d239b0ce41a48a12a2bf081c8af4ff5807e3fd289fce4f23a5446632b91cc87231c4c1c84e3d88a644fa719c2df1c7911ae224846a83c317ec0f043e588a20f92169c2d31c6500de01b9118a4171944347507d846241f27d9c3b71f65121e1dd84869e6700dc79951e3887a478a8e1c2d3238545be01d916ea1971144865509785a6425a84fc463213d0f5e02083d69e233c441e740cd868e0332748c66f1d2148063328698a2f310cc2df50bf94fe29043898a80a0d7300c2374f31874e09f25e7c573179d3bc678d81769cf30a0c14281fb0ae602146eecdd903e1300e74583ce979f0a0c14281fb03e11e061ba823e882b052c6ee429b8a2e42fa0f3c03f240105f624992088027004c0f3817d05361054614429b9dc60edc14d906b008a1e0214dc13902820a6c02a87819ce62f5a14dc27f16fa2f3c6018e73007202a48fc829b1e2905f67718013006a0edc1438285009a11443ad906b0f0204e40be814b17ae377628f8ef083cf00d41db8287050a2e7c023845503cd30160a1815123ae0dcc0b847f79dde033a009cee317ae1fdc61b8013180a01147394c05889600d41db8287050a079e3ab875b0ee21e040f380848fef30dc01a83b7050e0a14906875721c2112c1db8287050a1d6c3c081e78122079c3fb4b99807239cc08581431e623c6c8bc40139cf22e6409e813907fa00d41db8287050a30149088827092613d488d88030026013490580391bb948461fe920f8fbe3b464029060980b39e45cc8141027a04e45e98c05021600e4054829f019d2e6609e813907fa00d41db8287050a48343ab87690fb6200441384f522362f4c5cc80a9007e3b42906c047173d39e61fe83b71cf241ac2c380470ee62e64903c80320c139e690383fd076e39e477184932412482e20b8bcea41300e40858f36a40f0edc026906b850e0a1401a906b0b0d395e72b85e8a38300ec8e0520582a20e740b945298a5236e2901c287050200cc09e80c09dc700d41438281215a126c7715173807e45ca7fbc0351fee42b2900c29f1e7e47fe77790e69dc704f47718774a3fb0edc73c4ebb88223aea845c41b211547ee2228403229547e60a282fd02a204ba798d1f900ee3cc403c51f980a601446e581d900f90d0e19c834302d9206640c877b215947de21f861f08f947d60858f2e9bb700ec6ed51f38c323ed28f8ce771e7147be0278e62a3db45d416551eb80723c4a8f4c0551e514506028914109d50026400877d10061e9410a800922d9479e218809c9bdb10fc6f65061888e41828f2c49321dd3b261e18ec88ff31fe4415853aa3c71164206847ca3c311242fc846ea0a7084c8294dd38c32374a8efc3b9089a1efa7a0c4f101423d048eb51dd8a620f527bfc0411efd44c627e84470f5244c27cbc4411f2d476e3ed87e50fbe1df43b78805012201a4126846e87cb10041f251d988aa023a6e7c2151b9e45b27dac51f090117c61a08fb48bd717c421985ea9c67470c71990f0a3af02a40974f3f8782017c79f51d587a612aa8e9c6f51c4e0de41ae42958cbe0a528e8c675019640a28e7c1b50b9620a28e6c3250b221b128e5c65123930b74346511585be44528e3c2dd0d211e4606e82d70f2242328e2c51f08fd40fe26c80ce8faf0e3c32a903e87230b64327830f0d3e0e443eb86c4a387195414947c58f8a0bea8e0c1dd034d46fe1c186f4a37b0dec2f7503f9c8640fa7afcf5f1e59463622b918ca10f193c843501f805a011c80f80689f131dc43be87790ebe3e223cec2d50f3a073a7efc2e705491f262288fde8667022419987c90eed46ee8348f2c819b19d40668e36a373187436885bea36f002c04851b583fe02227cfc1f71f3d46ce44e80289d030bb43988e80a363104c2404e738072))) (q (q (ReplayFast.packedGroup 6 0x497e01a925d810a496e3b99206a4b3111c5ee501d85c20b2a7d8c035170211ba6cec6310c7a1a045fac4ab09d109666ce825917e22fd408b804f022a3ec401d807503ae111c01a8e9d0136355c109823920760dd4762816d1ab204e437188489f632fc45fa8ff09b3b355412cc117009e00d46ce8607040a45243bc87730f62200c2378443013e084c12c81c9007601d26cec85b1f56367408b804f00c600d401d80750c4e47dc6fe89ad08de29c440187730fba020c41383cf017219742928fb101f1216e20b83c10076407442d50179bb2405a92bc05b08c20fdc84a81c521891f0e01d91ee81ef03dc3e1525589ae05da929c09d003a033c170816c9d8b148476252519e4e0a74891459b84061b0c2cd524f8fea2102926c51b08e5454e37985f284ff15bc8a9423d8e5a08f208ac03b022a09fa925c3750769492634084eaa48f0dd411c4e07879e381c2cc5245876e1efa921c02321cd49062b4844f0f7d48fe1bc86f4a47b019c03480f50392449291dc55b07f520c602484450062200c40088050fba1f9c3b69151079e452c418806886a70d4c0695239830214ba91bc3b70eb548d60e481a8a467124c89252318ad2165a1e5c531079521be01181aa816b02d43ab47c58f8a21ba831c56d20c548be32e88259b6e20a44178824a42f17ec6d141118222485a81dc2c3207548b610b8a10a4570c84169522982f24102913c7a5208148960568028a4470a2414681a8a44315b48ef521f8c0222926cec449088a367290ec289051a18e4324854d0351486e0ef81d705952b360a38134848f09441238acca43303941655217853a439a90ac5691e21484e2fc8d56a3ef18046d451f186f608e2859c5732165405e230804f082e0fdc2ad83f5096a0f0480e803b202e01ec0ef8dc31d3a08d28e9c023034508d611a8df69bb311846ec4de183f237828e6c0ad026d469e07a84e8a02f046c6e58e9d202d45e60549145828e439a862c873218a4252859c2170ba941f68ab90dd100140966c7840119514076027803b1d413f2611680a106ee09e27e2c1a120393ef600b8fc49f070a2414681aa9f0301147e48ee89ed737cc0444f21853e3c82792c1fb19293c860a48ee29def0f0421088949dc70e9c1b04eb7885610e42df4e8b807e3a2c0d290a1035607540ed8c0f051a025a745c289053a3e0c1638e7980b23c8273bc22d0141377602d887302a63c826ecc6850d0e016c1fd4dc1829e04ca621c49b21663e8261bc0891cee0f32607c22d02aa026a601c10b1ded2fae118909f0aee118c30985ef20fa09e432283b30de52f9e8f88fa097bb00d45ebd05b08dd2f4e34283fa979f109c8bc4bcb834a4284133809e8eb715cc816437f83b603b2074c28f051604d204ac0e901ca439a036c405007e06940d581c90046439c06b80f5092601b479291508027025400941eb87fe43b204ac09503e600d41db8285050e02143b88757008a1de43af8283029e07ac04d4095812a004a13fc1df00e9025613f845d1dfe02541438285006a0edc022875b0eea0dfa5e3c3fd1717147c8604095971614c413f845d012a0a1c1428035076e053c5e3809d0152011402c8757234e1f6c7b58dd4971709fc22e8095029e2f1c7a1809d015241d402c8611234d0cce054814706652dfe0548333807e0a7c06b427f86662e2c2a3854116fe09fc7718bd31f722e7e2788fbc97172e2c202814f178e3ee42188ebf173d2e2e1998531171600d4505ca0b079d2e2e04a8bee94171f943bd915486ff025401a8a0b01090cce5e5809506fe2fac6b483331dc61ad45e98b831f710dfe5e5837f0bea02545ee8ee30bea2f5c0a780351f72050c0548431085610e475f85c10d6a0ccc5c58515080a2f3c249810f22892f7601a8be702822dec04141eb842607aa5e7c3cd1d1611ca5e5c37f0bea02541438283050a00d41db8bcf17d6053c0fb915517961de43b885730ebe1d5c6018c42979f2f3c5e3c095178e053c1438283050a00d41db81f722aa2f2c3bc87710ae61d7c3ab8bdd180707ac02282131b812f1e7718bc697c306ac011810f21cd2f3e0a4814f1f72475c21584390b821ad419e851522c6200c409810f09f6124c0694bcb85060a1401a81f71bba45525c1c42b087217025c0ce8322a92dee3b98a219006458a1bfc09520ea16ec35a837f1dc628841998fb917950cce1418281006a0cca510cfb9178d0cce10081410665282e0fb81fb17cd0dfe83a837f1dc63ee45e9437f8b7641d404a8ee30da20a040a2814f1f7204cc5e38be1067a18241bf434386861dda1bfc1f715cd0d0e3d48ec6812b004c1a180950c3a187c3098a0b212a314c6ec8c030a62025481283c70c3e282c84a8421068618741bf8b8106fa028404d809921421aa4717437f868602543098c530c3a0dfa50dd0b10105282e1a180950c3a184c1168213181e0dfe37a8e7886870d0c84a80950c3e184c8128281074e09cc6fe8b7b170616940cb8c5306b6282c50d85d106fe28825c1c3c7212a10845c0837d0142026c04c833d21412e061418a25173e101461b4b7b86860e9c1398b8103b6075413f82cb00ae055c04d4343812a08a4116826906852de600d8027034528ae0a7887286872e0413f8145029e41c40b640ed8532069204cc4270866170204ac27f20fa025404c827704f20ba407684270866) (ReplayFast.packedGroup 6 0x1edc80f861903923fb22cbc7cb04120e9c0ff82f9001a18340ee916b04e617d430c821317ce00d469b8d390ada485435c85970a6220dc8e087a32451183601a81ff074e08243b4860d05f21e9a3e5c76903fe0be4006803517ce34b494e8d388ed307fc17c87688f6f02243b8877d04120e9c94a901f13fe03d40e48fed04e64ab48d247a797ce31ea306cebd0ee21dd43be876d21f10cc65d18ba105950be600681ff1c0e1e9c41d87e30eba317462c8d6f0b8a02cc12180350a6a14cc86b814101121de43ba87cb0fbe0f3424a86c30ada3a7c306884b0f6e0cc417c87fa8fc71ae40a18035253a20ec3d3803f2062461408581dd00fa47d4789801d00a6014424990e7079a0a243f1883d101e17d478b8f27083e30f28c2c035256240ce1a1808890771e9c1218035107636b462c8c5d252632cc08581dd00fa4a3c20f8da490771ae40a18035253a20ec62b8c55206632c48fa8f1b230940ce01f9031806a4a5487780f524fd20ee01f8035253640c441d81dd20663c4a818c0350ad24a6c2fb883f1d3e1dec75e92b09c0f0034703814319fa336435d85810db605044e64e8d8a3e3a32703c1ff0f4f00d41d3820902920a7c77183590d6a0bdc01f856d1c0e14c40d5802302f2035c0f8849320621e9a95bcf1b1e5d4ad66038c0b03e600d487b8803100220143ee877d0eda0f3c85785312382324a773c03f021607747738f2e8b2715a42fb8592a56735a409d8d2ca1f3011c7ff8eb901ea07240b690f904e541be023906ea563050464951859962368c0859184a55f186422d91c4a55b11dc31152ab8e3e29b294fc29f253d4aa640088050efa1db485752a78046006406b52a58ed61dfc85752a385120a2c1ac52a181523c9a94fd24322e54a763019040a53717dc91851ff86f647fa90ac5f724294a5675e8f011ffd4a4e1138ebca41b0824906527f89263cda7f6c3a724fd07be2988fec801b07bc006927d87fa49b60ee8f4e9cfb1a04341875283df07bc006841f253107be0f786170bea003473e81ff006a41040ee8da30ad23c44298926d1ad208240d2829f24e32f9c696526d806a457a820c44b17ad39f60ff81ef19e2185c2fa800d006a33ec938853117ce457c6618cd902160a7c10490a11e5d07be00683b303ba45ac13d81f303de39f41d9916b03e62f9c877817d1a5939f61098035208107be67883b3001a077413d821322d608240f980351cfa0f3c3f187e50ebe1dec0448cd90ada07bc18d8e069cfb0ecc006916b041200d42988cd91cfa33ec8d0c5f922bd39f61d9916b17822efc0f981dd04f600ec78b822b1b963cbc7a4801f03520a743b4cbe71985023693e81f304fa09e40e482130119003694a8e7d001a188465486210c2e07fc6d190691d79089e22b80470ee21dd43be876d011e02441138066801b4a5473e800c82e3117c3aa87510d2e1bac80483f523420fda052d29b02ed00360ff800c811b011c80f8eb902721da40b9877d0119003694983fd253232a475e87770f521dd43c487710efa1de43af8521008e0ecc01a856d253a49b40b880f5021e34b424d813d017e029400681f105ee04ba936c3fd2532050c6968139028a49b46b4529d82964762949c3b3253a148c93e8be718f6148c1d99292a53b2f9c01a8ca91a5a3af4023803f0eea43bc3b6849300ce03d479b527d806a3af402387710eea1df43b6806700d203d40e4927ca53703940b952959cfa4a6c0ff9294a5370ff467892998c42451a94ace7d25294a5e1048f20a52b0ecc678852317ce330c949c10f028605da8a8c697059539f68a88e7ca5230c844fc528f844a41028a8c1ff006a02143b8844b076e412a86bc035010a1dcc4018771076e435c3ae4e7d83fe00d473e8c69080a45445f38493198600fc0878f36a51b0504632528b807e3cda944c457250f0894435c86b01094a165cf8136a083112c7d2c0850ef21dc43af877d1f4a4102854d0a908dd4a0e087887ea5030ad412050fb828243ea93fc20904f9457e0a0915ea1af112c86b90f6a4fb05d413d90f98296084c87c527b829605c2113c0dd06da089c4314e13806a384a8d2c213234a05d293cc13902e502360a5808ca4ef10bc214847e8ba719ec33e85d2a4eb126c63f5179853e45e2939c401196149c62fc9214a46700d41e788270a6248ca7f8c5f908922f5a2c1c04f022a3fc212cc2590b06353a937c5210ea1160e5158582a4db126c85d526b86e60ce43ec5269a4821dc2933c401035949861a68170816b02d40334fbba2aa11347dd512d8ef2211c85950dd878a060401445838b0600d48a4877104b2405e9108d8e8bcf0ff47d945718ae21efa2c1cda104b3096420285831912216c930458384b210142f38607195e160c2f38607202e47da2c1c5e70c0e160a76cc8790dc9179e12c840507fa00d41e383b70f86498489691490ee21dcc40185e721ba32c22f3c46107fa016c1fa84b507ee37642ad9101088e11c4289851919663a9484a85e70bc23b643a9512d87fa1f0c896526585320bd2930c259080a0ff41ff87c3194537e66fc9148a1330ffc2028ca28b0744ec12cc25924c235549328c89088e07fc01a80850ee242642c19244a4cb49846aa81ff24b1498e2248bdca0b7416c8764ed9896212d4230805b09921a5c34983f71db2156c42982ca9c271114709526183ee)) (q (ReplayFast.packedGroup 6 0x1b6773806d006a3bbc6b48ef10272020c3b887730efa1f9c4018f2b223643ec6b24ef1981230340ee810b007201d4778810b007245dc7894eef828e077401c81f3053e45cc0118dee9dcf01b40f98cd91c0f0a7c7734be180ea3c6c13e4bc181061dcc952406d83e6003401a806d1ad235ac6498c0d181233646038c0b08964a943b987dd01060f3c09c853117c217d483a8bc1039240bc5774bc1879e14c401f9031034e05fc5e04be1806a112c6038c0b254a1dcc04181390fba00fc02390f7256a2014011907897833bbc1ce827c96ff1f6c3f2877d0ede414a036c29f03e6003401a81491e420e9c1ac92a3209e1b445bf86a918d233c45e0806d0b4a45a413e8279015607548ff4b7f97c232a4703876b0fba0f342498b7e97c3052414f803517c214c41e787e50fbe1dbc402911b226a381e01a8e07039243a25f0c03f17c1413e0f98035195e312c6278da119f201b42258531209e4a928a7cfff0896446c04780f50a2649ea89ac51b1965414e87490531d3543ee88f8507209143e61bc85eea0630f3c1e6853109263eda788c22b1e21408e0a38e0ca03b00d49444fc185120a340d14f95883e4642788c22f05953c3e6eb85cb21953b3609a80b10c95384e20984789c170a2480e4e07806a483414f91730a62008c1e790e70fca03d43b78ffe9b3b15a43b883b720592c5e01f829f241a45cc01181811c16035a3cec5311dd109a61d4827483b31b8477987070e1a299a006c3c7001a1e741fe8b17212a09a40278e7322fa303c04d81531bfa045c7a781d90d0e3672134c00d162e42543ce83fd04d2426481292991fdd32b67038d95080232b2703c3ff080a329a58bc79d07fa00348118b169bfb30e41ff8c2a962f0034116823104521e741fe8269162e4a645158fee962f0ff42c09031204a11846ec887300b60fdc0a9863f0abe0b2c83886350c820eb40ed86f71b4a148434b8fc10e9e0bd41aa86dc8f3b00347bc879c9093053c09b4845828a05b23cec00d0f3a08c42318233213e4254422861921f210b42f685ef21d615843248641012e1bcc0ed8f3a908b00343ce8f0f008a3b0c0a98231213e08cc4228f3b03fe07240ed80351c8e0cc2422c00d0f3a08c4761823304d207fc42285f5159209ec0ed8848908b49646d2479d801a211422e8b17001a21143ce86210a464a641d9822d1f2a138457ec14f02e91e763ce82691b5921160ff879d001a090c6d18035196202147098af48f3b1e74422800d15db117458b4ac987660eb4424cc5b18be3a72422c00d0f3a425401a81ff0ad209a412183c7226a10841d98845060e082417c827915e22b6c6fe85f506ca0e4c57e8f110fa6174429a886116061cbc58082d90d19211601a83b710891e760ff8269001a1604114822d0f3a11744248ac90766148c73e8aed1f2a1a5c7664aed84120aac04b92a302922f9c5ec4ac9806a316c62f809717ce076c69c8fed021a0a746b790fb24652126006845d006a15a42fa826304ce3c442988ee91dfd1e76006803503fe09a41e383b7226a1e747038421109221164228f991ad1212610482ab15fe17e461e8c3910911e7613481ff226a0ecc006822904860f1c13182671c0e158c2108afd15922bc40d9879d06c60da45768f93160544d64228da49d9b025c32286f71d993e663ad81411f313d2e0a781451e9521261d98521229d21162fc9262884b0da43ce4269909210941fe91f3001a2124422800d1092117458b800d084a09a49398af594563662134c5f70ad2003411681ff084a0ff4424845d0df200d428f848104c609a437a8af50a62165441f877b029e49e40444425801a212422e86f9084a08c4119909f0c32425487c842d0bda17bc2b086410de543e630c91c4884b07fc212800d1092117458b8c5718aa0034424845d045208b404b82b717ce34dc86bc143254110960ff8424962f053c0504af58bee3bfc37c8ee92142099c132885115ea2c5c3838b12884b114c212502988260fda703ca2b001921260068e0707fa408c70383fd20521be40068581006a4094230909500b60fdc1188dfb0c4621246d14e079c0e0034819c14f1d85381e8148da3205207fc37c85810c46003401a92150a6221246c7844f0849212661c8c3d08c242546ee821303b61b8c2298fed1c0e2122814c00d20520ff48119031880a0ffc5158ca2a05307fc30192589d531aec94d437f84120dfa425c1b30f830b7489a44258d720edc2b487c125350be61d38ea8801b0be41fe884b23e60be41fe926d084a07fc00683b7196636b467e8ebd0ad2115c7ec4fef9966203e2008d9a884b0be41fe926d1096147c2408619101e1094658480f83fe3af43bc883d0d72212c17c83fd0a3e12042fa880e9e2f11543df442588a61092425c84b05f20ff49368ca9109615b40ff8cf11d7a1dc422a92449d3f21440d44e0785660ad415b8c39187a04e4959803f24a1212e17c83fd001a1014425926d1965212e0ff80350c0620ee0428779107a1ae440747fb841209d23f1c01f003201da3e5c67320511da602a8fee8b2f1ea428043f980aa0fe2212c6b90ad20edc28b902d084a20dc1e4859285f3165c0ff82f9001a2f9c01a8d390f761ae4819460d8bee368a2cbc20903fe0be40068581006a1da43e58597027202243ba87df079e14c430687a70f6f07747748fee8c1b) (ReplayFast.packedGroup 6 0xcc494487790eee20f43d481ff0ada11a460483a704120d6c7ae81aa88d30ff43618ea70282166423485310a064a6e2498e96a51300b401b80851e5a081c09c928918114a565df9061100600dc8ffc773089647fa822c00520893f4e02d846107ed2dfe01c8b7e8f571eac0f84dfd85160a3c0a78143025d2dfe144828f16fd01c62a790b2806f01c401b8c189bcb0a241478e5e97bf449c300880317ae1e945e6c0031bc9282e01c8dee806f01c401b8dfd00da01c46268037252a37f47d98a0b051a0a2410581ab17d600fc5e68bdf03f600d422483b7010a3f4c3b851c19ef201b26fec467220237f48e0929a94170514505529580e2313401b8531252a04e47fe922922014a566268037141601c42988035245244041e787e50ef602140fd8c0894170a2c14483a7041a0d6201bc037057a0aec15882bf066200dc5f8840514160af415881e325464a52505c0350a62282a951c28d051200fc0d452a183ee087294ec1f717e1468e146828f0782468a01bc03700724a6e5ec9293893649ea01bc037177e414e0279052806f0a24147803716ff042c5bf4037989a4a4c01b52959f662f62949c28d0512083c0d585311fee2f6201bcf5717b24a4c60480370ee21df46eb8c2aa52708545f8528f9ef20962944c28b05120e9c1048358a42b289c50c831514d101c6626804300e241e615e82b1242a4a2410581e280e3010c73a928900e241e2944c28d051215240d44ed18eda3b4292cc2bd05620a3492c527f85160a3c0a78145025d414e145828f20a549ee28a90d4a4f3291c2e48a4e906b20d43dc5273841e0d6a934c467057a0aec15882bf1bfa30ac60c8403234e0cc2931c04722d9497e021820f2429496614481e3034538d653b8e35143949461458289142b28545118315147d49161ff806ca46707ec10e52298416407290ac28d051215240d5520d880a01b280ec1dd203947fe8228005218d47ce1dc9044a3d308c423185770c2617b28e2c2bd05760ac415f83309d0b00cc7424f57851a0a3c1e08f56a3830f04146828f00723d5a8d3c04f20f146965138a19061228da7ccc1fb1f312b36054830115993aa61038ea8a2af02c479a50c9a192455a7f8c02d1fe144262989108a32312b48d351858a9211047bf5177894a0cca0d6c02d053e00fc02481ad00ce072407a887f90fe45ca85ac5152169453e0ff8ff0a26b100c6bd511b87721d6a883c3b924d1164e35c8592a1630b740e7509b807a10748f75079877e00f47505053829e02742188136a09f20dc2ca503187fe3662817c49b2169407601d8fc082fb04f40be4845829e211272dc6371cb53f463a884db0e993e5609b8131028a3b7a790d1df0ee13b9e19c81349c3b18ec70e4e8d9e4235a26e9c321153d2f6e85880849783052414f835895df27244de870b139d1e9e1a880d487cb052474640db83b60754165408d82923b9a036c06d1f2a40c40468be724be34b421f83e50f4e107c10e8dd31a6d02368188fd11f2a01b47d980db1a5a02345778c7a811b036c6968bdb002611545e087bb074e147c04640db9f6640bc00980db03e60e9c8b540db97b6112c01a8c7b203a2f0489481390f7613d41d380daa06301b48184fd180da3e5430f86130c3a413c2fa904121ee200c7d9844b076e3f4469b504f998633c467d915d19f941067d98d2ca0633ecc661502f83f6345280ecc7b17b64aa27cac06d001a3ecc69a4f89888a426a7b5c1bf03860b2a789c51f1bd9345e13a884d856a21325e0c0351781036e06d83cc906311148948445006a200c40087dd10620f3c1e692450cba125413f417d8282345a06dc0470fb61f943ef877d0ede20148a7406d80da05f406d4aef8a3e107c24042ad8d3213b20bec17d21dd036e78980db00da02cc15683e5006a0edc087851f1bda313c22d8c931f3232c21f2c013006a4a5475e87710eea1df43f3876d07ca2bba709c4591c252bbe30f851f1bda46c422d8aee855b01b401a80850ee6200c156906119510ab603680db1e26090c00680b300260ab401a80850eea1db43b8877d252a30ec87484550f252bbe7c38d9887cb00d4874845107ca19fc3c9484d856609023c9c2db008e3a6c04781b115dd182e33186d88b8f02a40a18134855b00d404287750eda1dc43be844b1d1241041db929521d22f8474d82db055a03ec3c9884d0a36182c2e387be9e4314646b74f1381b63c4c0368035010a1dc41db875b19f6147c22d8dec9e2733c4036925e9ddf14647444e23806a05047b5817a989f0524625c3a702ed2b6e3cb80fa82f71af476340db80da003406d803902f6044c6258da1083e3e5428f84810c3209b41338da9044a2b6a625c00d10c647a46cb4c0d82164ada431c035010a1dcc40187710fce1df487d911a84431df43f390fa843b15cc80e417b801a33e206dc06d001a00d41db82431896313c67c8caf252a3af402387710eea43bc3b687df21d20f3c16d865d02f61d5c7c480db043a08844314be19d7a00d48834aef81ba0db4711406d83f601b40068eef15de00e40f9810b1ad63034604861f03ba2f82778c0a916ff050c0674aef9dde2dfc0e4806d006a324c66c901f0272115420a8aee96ff3bbc03681f3001a00d41db8c9319b235ac30f843f04ee084c22a8e9b16fe1dfc1e787f50a62159c2de4eef829201b4773c3a71d19)))) (q (q (q (ReplayFast.packedGroup 6 0x382c1bb8a8f260e2dd64e189b10a12273a547c16b0272382c1bb8a8f23ae2dd280ac1810c952dd67258b74801314540044b75a3a22a7e09c8b75153d382e17293031c152dbe11b90150471070e1ba81c31c152b063828ac0956b1bec55a4aa380be117c91d4aa1a382361a545c711157105f63878aa081932a3c0be80c9238d19ce7bc91c119c105f617282a50c6619cc0be816b073a057c0b283b30de6132c5454673951e0b94144813921ea2dbc152815f0c6219cc1ce80db15452dbe09c8b6ea21b05fc0d34c018282300287aca8f02fa0ff4130815f0272474409991d7086210ac050819d221a01b4549c14115252a9e0d887c082fb05f45534ab388ae15a496b417d82fa19cc5594b6f951e471a559c27104de2a3c0b2815f15473ef40974a93827a344218cc9b513760c644e6431b863628c418b8a0686370cbc18d89fa82fb05ac55386310cde19a433982a3051205948e88e970c66090c240839d0766036c5598fbd25a2082c13086f3152605f40068a9b827a3472549ca93154643d46b78a9b1b0d2ace547815f02ca04ba54dca9b1b552a9e1729300954b1a04341874a902f1af440b8d6a95472dbc55087150dfa2ad2550cabd0e362aca549caa315262a845528aa703621c0c89a51c782be475a89acaa51526471c71c90b09c1b409470691351ae54c2e1df93098b4a1532983c68306f2382a982c3750d0a071470553038c624c0608782a4a5ff13e427b895ea5f701b46704e0da04a32625bac4f909ee2942556d0b10c9e38e43454aab8b7e1532547c15f02ca4bec1b98e0d086210d45ba4a8d86e63b7a545ca8b151a2aac2858ab4951b14242838aac95172a345458505151d445e02c9116a5fb0164114809aa5f70b941b982a50c663b7a554ca9f138613cc4df4a9f939a295c27a8a6895371b0c09f849b15512a6654d8a9f09e62a6297cc4cb07ee12e20dbc1bb036d44e60188455203e3ecc04187750eda1dc43be9138a5ef045c20e807ca07740ec7624f2980aa045c794502f8a2a40ba97ac5e504713b1e35c8ec696eb10ac5ba502f827a00cc1ff902e9fd700c47f58ebc81b3013422880d8a5e711746f640098896002486c52f188961f6c3ef877d0fce2014977d049223e141c23652ed8efa1db43c98eb8a5d700346ae41b7836e00a2966c69113954ade328868c8d571aac37752ad8936435290bc51721a94506308907ea1170c043595021837208fa3b0c285050e1d826f8c4631be13c2e20f91469d0b21e48784b759dbe02a4278902096af11540238f5284431dcc11088031f112ce60168f0b2195079e8fc81e695c70ddc1da441b88362b8c8454b0b827a3a12584c43f24250f4622a83d0844308843b84ae980fa01e40298dca95c700f4781849f0a3e045c8cb807d1f5248048a04ac7958e2b8c1978329167d2b8e5638af9065a2b8a563c323064e0c7c57447c58d3e1f1436241cf836209140e7439783724b321c9c28905c60b2a153c397054e0e4a562c32b06322ce2561cac316122b142858b1095872c2c5618505158d2c2e283850916152cee1858325063a2cea5a9cb5516a62dd45ab4fbf8a423efa5aac6e116a941e60219078a427116c95b460d8c0618328fbc607242d426630391f6a0bb181c9095025a1324092155c209055537766ec8ddc87230d8c1c85051877241420f0c45703c140de2a0905c9e3302a481b46618cc24ab261fc037187d210e2288f188ad7114c42141e78292079a29ac5350ad5417e220905e9ea707e47a952e98d5610ea8f3c04f029e479c7dc40418082043c2528f3681b317bc2f482130a9e0362973c4630466427c04b4fbf87623efa972c3b92481373e00080031b9d49be1d9926e90c70ffc431505b806a0ffc82d505d8302155c94a4fff88de41747ff52e3881e39d2747c45b1d1d4b8672b8236a5bf17a472b86aca5bb0ee40188401079a0f3c24a849904fe1ffa96dc4330b714b2602092c8a32f10f48cb409388ae024a96cc5e11bf54b5e0ff92869f5300f47d44f59802e3d62869c49b027a434c79c52d59b06350c3028d86a5a717941c186f0a5a3005c00e80788033007c00c8078a59f4a2411c4b7796ea2d4c5accb7516ed2d565ac8b5316ea2d525acc7030e161bf45ac4b778e2e2dda5bac71d0e0e2dd25aac7030df62d525bac71316e94b361c08b84a5970994174924aa593106496451978832465a964c4a51e053e361d18176959b13c456645278a4e3e32963c4b909cd4b0e3b992c2816b00bc05a52c58a423a940b852c3805a431a7d2c205042a3e92960c7b104b54afe3bf87e910064afa7c7c01500be3e3c1ec42278ee21df47a38226a57f3c3c87b51f180b247c405052bd8efa45b295dc6d121f94ae6209847ca56f184423f52b58c02112423852b3805a0222296c1c10a5a15826facdf5010d48ae389922aa5630a4c83b81d0a55b0b4405d8296909f19f4292884e96df2aec55b8705155d2d465a892ad169a1c2c5b752ad8e121c845ad4b518e3a1c6c3818b50a55300fc14f81aaa54b1bec51f52a383b229aa94ac5790a5d433e26a90cea44f489c3bf5289813e0e0404e51fb8076069c171921b1e2a48926eec4611bb9476622e847ea0f7011c8ec4f5d93e2279412789e09d4f41ec8fd4469a52a11a401b8503801a3062234d27d008600dc15e82bb05620a3415f828b0512) (ReplayFast.packedGroup 6 0x10646f3436b808e1f1a146cb5516ee2d72136c1630139099e136929d04cd09b623486390c42191430f826703e60a2c144836b051a09c40fd826d1ad50a363248639051a0a240d181a500861532234c9d5187e0dae0ff82678f46099c5548267107509b636a835a84cf099c52887a304da098c84a836b0c42316c61583b9041230247549241106d0dae61c82670f4609b413190951ef2294415e82bb05620afc31f426d8b021e8c1338f7914a20dac136862308d22a9c880800d1fe22e42234c7a304ce3de4528836b057a0aec15882bf0d7611a431fd2691fe20cc2234c63f08d11aee1368c3888d3103c7e9426d84ce0dac31f8a510ad216042fa86490c7209b4298854d151630ac1dc9241209d09b63d1826708ba0a245e542678f46099c80e826d14a208945df426d8f4609b4137826308d2099c1b5863f0c42187c03182090c72191436b82b11ca230245188a5888d311a461c450390da3af2133c7a314a211a41338bb7173600b4281836b057a0aec120822513ed140e22b820b187e15a4943426794a21e8c1b586450c720aec158828b0512187c31086f11ca2140c0218aaf13d22e1c5d6826704c609bc1048b8d0dae1aec1128b2f164a0c24595426794a21e8c7e0826704e2089456c8adf0e0e2b724f4c7a30a0627a42988a51155e15a42fa8dc6955f1e8c554c61f1899140e3d1861f189a140c3d14aa78f46188461c446988d21e8a4f4c04313d209b47c14a5186d631523d1c36b0f46294415d82bd04722bb254cc4131fa52a2e2068fd294bb00b452e80848f472fc41b582bd05760ac415f87a318aa2efc1988f470efe1dcc75e4a598c8a18e4145828916422c9c18a86dd165d28c6145828914b20b545458b2516562cdc59a83090caa28c2545c2d505160a245458b3316522c8c0d9830f0cb64ac2545c28b05121c4c9158d6f061e2c7a52ccacb159e48ac5684a3183664ac23d1ca3114b200ec7e085a90a6217d45df87a3189928c6528836b0bea0af415881c90c7e078c8c58bf118aa2efc5188c2a94bf086c22b919e94bb3c049334a598076488a505c289051e282a528c36b187200dc2c0862694630134228821b233d27562c0883a8f5f22ac211c707114d0dae3d78bbf06d6108c61c8215006e112c2b68fa5000600040f68dc92205108e5f8836b0f5e106e2348c3886d718645f889d50c2a184430c87af0bea0dac0e4841a86d731341b5842317862f8c09e8a3088472efc5ec86b90066108c7d2436b8c8a18e415d82b105120a3c01c810b019e04e40a486d5076a0dac518c21522f5106e01d841b2439275630a861113aa28c462647a39bc220dc41f877d0f461dec6e791489463471477a8779107a15b47aa8c5a93d3010c91149d58c322fc23d7c7af20662fc23d7c7af0b02184441dc03718711ebe2318c4d0f5e3b041218259174230e460c8ebd0ee6200c8428c2b0086468a3d7c243057a0ac44ea883b0f5e078c90e47af9076275431c82b10c2a39442fa804f22fa3a842f288ab114e487462d8c1903921c1c3d7483b989a00ac30a85f51076316a4eac043234e31344f4856d13a927a615882bd0486078c91149d5a34e17d42988dc7174127060ee92f69363084c3e3c77d22051e662258fa48b1b00b45eb436d943e0c24518436b97862ec41c5925080df01bc86c40cb870a03bc37986430971023e2028031008e112c2c6846f20ca2c1c8c1880103620b6c3be81cf011e1e641b680dd0f7903265338a690df629aa061c0c902d6030c2608a988187030c0cb80c902be05ac0658345068e0cd41a4830706d51a7e09e8c7086d71a7c4e689cb137626cc4e089b1136a193c33c82dd050603841b5868f154e21744db87bd260a06cc4e3469f8d3e289c27b8a308d3f1a7c4ea84f713b91a7e3e385070d3e29a23e3ca5f0d3f1a7c3e347c18c9e1f023e3cb750f8e21844f48a6714d227ac16e864f0d1d27a628389e914ba297c16e87cd8e221a423e2c01d025d1d661e183bf095505f63ac8ab102fa2aba3acc759157a1c5455b47598e362a2a17dce0d13cd0a461bc86f281973ffc06440c394a2136452880cb09262aa40648345068e0cd41a4830701ea134c260815f07560a4406182fb14d227742838a5e85f713dc53089d5140229645138a670ca216441b5867f01c20a0c34f87c505f64c1c3e381af0f9a1d6429c82dd0a4a27ac0de8a62818727144da89cd1396270c2c88711018634ea886c03b2219030e01980c29fff0eac4284b0788963ffa582c2591a892a661a38349153d13e654c84f9160e2c3a27cc4f909ee2c12583c4f5160d44360eb910c8f8b1f144ea836b144d1f165348a67144e29ac32786fb0f8939e601d8ee900f12aa60648349068a2e0c1a3833515512f761648e789553057c0994a9f953e2aa236fc429086e1702061c13d215a1b7c06147af806a1eba547c40517b91ebe8aa81f70f5d29460648347069205ac55480c9069205ac54f41b7885206da064c0c9021e392a064ca51019213e45474b7586d60bea547c16b14d2032427a8a51a3a2295c0b591d114a213dc064c16523a226fc0b2816b019213cc4e140c981922a3c17282c102be0ed40b2816b139a1cb45ba50f5885e466a71cc04f01352ad655f8ab51561382e4e689cf0df6272a0e8ce3905ba06c40e84aa7848a2a9a55fc7110dfe2afa547c16502d6)) (q (ReplayFast.packedGroup 6 0x47f26c5cd6f20ee35bc28f8493055a10dc21483bf0786008421783c10272050c25586710cda3bfc85c8d79193e348c6738049215a1dc43be90e91b1637b42dc8d590c2237a46c650e98d8622a285ccd6f055a00d485c8c6f21d2430c65b50e9855a0f046538035086e10a42178ded0b7235647f886111fd2086c65c50e1877e361a861c2070d860224860cdf30a013fbe15683c11fdd42e61e0880f23f94216335854ca0ef05044414e4d8312066c0144dd381be0b7c726868c952b2a546e98a96a03b1b9c3595007982e401a80ac0252005089e21f861b044d21fe01f829f041e052443f501381523cfa806c49325153f5e90085c29f8300c480e4e8f80aa105c8064c1b8dda415260bc28f016245a240ac14d2399089e29191d880573f5c3688815007e1524298802b1a3a1eec899402b9fae205401f803b005615242d885a50d6a14c42f38c99202635ec60d8c1707fa42b428f8e8f08fe36147e0822719c13f5e7eb881507fa00fc01d802b0a921ad464c8c7b1966126c3f04fd7902a15242988fd72266361c01586b51ffd3f5e40a83fd007e066401585490b4a14c409e8d1d0f760f3c7f687e51fae342a3f0c5170fc13cce5af8e290bd1205680a8513007e00ec01585490b6216cc2d286b50a623ccc8098c9918f6111c40a4f33a02a00fc2a486b50a62147c7994815827a205280ac03f0a921694298901520ed3cce6968d7b027a126c79950778902413e6968ff71af5405601f803b0056152429886b5202a404e80e90131a3940762028bbca02b32647fb8c7aa02704f435d481990321402799d0b91e653ffe28b83a0827704ec68e4ffb9a8e085467244e38d02138a7f8cd6f040235627efd2fb199d3f0622e8461084127de264849093bf280c4ef824d13ed3e9616085611cad3d4e105854c9bf311547a94a5f8bf6081452f821b000237e27c8c8130a361ae427d4a5185de2942410c5910cae472c432885f1056208429c862d22313e361c485f504ae3d727bdc6a90db93d8e0ff8d2e9ea3246c38989188033077c01d807d00320b940d14f4180a2489277ec2df1c9a3bf2783c37706ea028277ec6530d1d0a4e06e83670f79073e32d829320ee073a754c73d1551040606f81009d431cfc7224e838b663c1a73fc52110a1390e174826b07690e5616c83951c864ada723d0ff010d38ce80483fa9bd7199c554478d85a21e32051d0130145378e16880fe9bc302f405c88b29b9f217c84b46f18de218cc554478d8caa1e326e4c0dd22b5371e1708345076914f6387858b222a38cc432882b093614f26d7c685038a0b2a5afc5e9038a17ba5a4c4410a9216f25a3cb4916be0c3c5a34c4d8a5a15841e2802883a70d940d882d503a5302620c843d21812bee10282151f4a15b4001800103da37248b644e5842a350a156c1170a3e107c615807d09ca3804240826715ee0ab478a8fa9083e045c03e84e5055a107c08b851f1eb2120460484e502ea05bc03e8e0104e230ac1338f151ce605147ca83b50c8618cc3a3918e89cb107c08b807d0a3e120457d826709c92bee01d90c295ef00ec79444e59856054490d42bb95ee2bea156c51f05820aec16282c31d8a139425c863709120ab2272c4e51cfe13aa615c68724913026218842b08f501be28d806f1eb52fc6368829f041e45c2528c1b914a12f8e01a914897b71b2c3698f970a92128480a8b8697b3112c5ed4b6996ce2da43898b4a979b299c3898a36979717743a74bc3888e14645d8d1491d0643625d0c8411e3d2c7604b90711f192c6e343868507e52c660068d6a95f30bbc17884ea8b4316842d8843a95ef2c6457c86fb15ed2c66383870116312bee58e8afb0e262c6a3d3c7a701a12e465ba85be83df00d40f74b8d96ea083c36f4b87841e4aa25bbc6c70d9a3b225bac6cb0da63b225aec6b91ff52ca62028b291f22460a59bc66f054907be0f981ee905306d42e8882881cf039c97c4b3586ca421a1eac43d07a9205624d83b709fa204440a87bf0fbe159c7bd8f329667098c04f4b2f8a2a44c2595c49323b920fe1028de3106e20fc3be877b1bd200048a44b29808e112c018840523b52c9e7dc814f028610c47a046f18e621bc2592c48f07f52c8e20c8e749643272412a89bc95b300d456c4b1f887e37aa583c0311ea243a2576c2b3047d2b7e02f855b07ed2b76896915495b31f248704ad18ada07f477e4acf83ee2f348aa4acb8d860e82564c4c107f52ade04f805704ee3f2406d4ab19366272412b89bc955f0a041b38ddf14612aa61768e50954f0de43564a5987023d8a528c381243128c632d832105251e3e330878f020127a61aa8e2e8f171cb41a483b481e319a47ef40eb81e203aa257c65d0cc214ec41587b881fb037c24280bb095e1e2c07e41bb837636ba436c6b507412126030841b18311f1e200806c8f4710048a5441b883620ec20d8bf10a3e3134133848107fa4bcc036446988b24ae220dc00d17e10cc63e48770857f01845f8922903ba00ec90e406197e22704198804308360efc13382bd057e478c030441b887a099c234433197e20af415d82b1057e106c61c8331005a00dc1df8267057a010c8d18ea1185649a4022844503fe453c7238bd718aa072430182311d862b2413d441b88362fc235dc515074119166e6907a8c7f135426787548c470a2c147884888d3) (ReplayFast.packedGroup 6 0xbcc1c587190a4a195c47288af11da14dc268882d11d61d9473844e584ba0ba4443425d91c603841df8d4318323074033825d16ea35741c584e50b5a07d447088fb1202212c9658e531b0a23e42e8890a83eb0efc60c8c1d16ea357407081f51a85139603380e1077e350c60c8c1d16ea35741c58e1f09ca250c2ff8ef71b0a1a8c49b86f289cb038421a802513290976033825d0c7239ea17fc435004a05a415dc163026109761df8c19183a038403385f5110e0aec3088d7b121a09742f282fe84bb0e241df83c11ae611146a1899119c20134272916d0f5a0972486c8870576184448685e5077e03846a183c11ae635ec22285f500ce2644670804d09ca467c3d081f324021b7a4c8c021123710bc04f490d877e221c15d86111af617d447180e11832307403390f505ff06e40f1858304260efc1e08d73088a350c60c8c1d086e10d41e18ce1009a440c8cf878503e61ec436f825d22d20e2c3598d5d05fe08da15dc0e1077e350c60c8c1d00ce3614486899112360e2c6ae820f171a234c0fb82ba9323038421a8025132226561da837706e604da4c8c3bf1832307421b843507862e3484591689237019c3718948921b03844c883bf1b0a18a46a1923f121a085c48d499187063b82486c3bf004210bc486821b13212436033890d0e32147c48948f58e1e23d2471c3c5078239ac2b081c511c60efc0708021085e13944c8c09f19c125fe15a8e0292e70f141e089851cd623ba49bc437078a10bc1e08fa4920b0bc431c48fd8d061a8c76448dd859e28c2425d2cb1ca643d23e0c1f71a7d1e867a8890c8b7b1e8447b42638842137403a40e18b7a212c07083bf1aba187c1df83c103f6098c7bc8aa10842383447e4263877e246444482631119172627080748b7b10dc21487c10b92082c2de47c1877e30622e4c4370852019c42588dd0b7e241407083c322d21f042e44905877e30722e4c067109623742e488d3804e006c7eb48cfa402068a2e4c4370852019c42588dd0b7e1aa41e083c50aba03841df8905119e3bdc4b985c9133e24dc38d89831aba0c5c0b488d292e7264438189948b930efc2e48d84919f019c42588dd086e10a42df80e1132e266c3838705128625f40b48e63119d23761e283bf1ea616cc3328eaf12e63d1c46e89199b0a089467048dd922e2464387891a909703840338437077e10bc1e0861321d6212c60c897f1e661f0446e8eaf0c660a424bfc4291ef925ce21b84290b7e098475748dd886e10a476486a3041616fa425c61310a218e4178820b16f118e621b84291c3e394433285b885630ac431c8e508f831a8c72040e1877e307407041cd839a264a070c20d086e10a45c8826716ea1704309861f004e006c7f785c307820f142ae824300421f0407083fd1bb51e86473871311e907364c88713128103fe4ba83e11ae503867bc83c10bea019c1df80e1133a0e9c6c28d7319c2251c2b9804d044a1c1c8c640e180c60f041e2855d0486019c4258957132223d40d983a7128a1c6416a870112fe07344cf9111098613743d088dd12e623043b180e101fd212e12180670c9e1c4c1d389411096239a797cdcb1e5d1f061df83c108423834474895712a625640d987c09fdf019c1df83c103ba480413884211c1a24e44ab871312b12e461df8c1917213dbe3518ef69d5f3abc4cc89970e26250a7a3c021085e098404f4e7b9cf62292483c6a31dee266c3838996920b242c4828703120d3bde77b870b0e3a267a787cf0f0e161c5c4d04f0f93361c044cc4ef792921c0c4a24eaf9d5e251c38789449d5f1c7438b899c9cf7229c38788a89cc710d40128139200516162c291de9c7f07dc01a82151fd1362e2288afa998f009c00d8021004a46ca656c60117ad327e3be87e71e1d15960de8564966722842e488aa954300842178b328d0b3724434444f8d0a0b1416486831d5d08861ff8451006a0f3487790a90fb60924872415387fe08842c34067a1c232b464f81531ab2019c1df8aa1089d2e4621b8429041a2e42656c0671b49327e03383bf0782331c6568d790806327a663c01b00423dba0a9c067003600840a98c5b1cc6006c0108f7700c601cc26d84c3099e22044538899112e445416f80df1c7d316e1df83c118b3383477b4153877e361c03383bf0782054c031880f1ded113e1df83c1195a3bda0a9c01b004a008401391b3006a019c1e08da51966366c22283ff02a617d478684f52151054e1e283c100ce006c0108f771cd6316c6cd8c5f1b4a00d40a98243086e10a421788a50bda181c1098dab0b0633f47f481f31fe22dd48414153848618a46d288a50c0236b2033c2ad196631646ac90e1006a147c214842f08f60ff4663802700360f0c01080250782225c8d9844f242639ec3b5877f0fd2366c024926700ce07246d580f5040a1d7429890fb035233f4428809d02a64b1a227cc5921c20f0422783c10a3e10bc00d80250042009c8d983c3090602740a991bf097222ac62ec505113131666c590e0889f366c6ac8dad089e317462c8cfd1e8e1dfc3c387dd25b939ee3b984f50b0d362e28f842f1bda00346d54cc7a1c2362c1568fef20ee04e409e8493086a00842178025078204c477f814b217234ac6638401209239ec41350b9821e45e283bc139086e10a42178baf175a04f464084a71da63b227f7c4931fde))) (q (q (ReplayFast.packedGroup 6 0xf141e085bf1226032c1b2896d0cfe0a4c90088510d3239ac4bc89230cce25ec14082cf12be06d41e4894f09c222ec06f8f708527019c36f8654839f0b340338719039e195448988d705261b7e36f89790b5316a446941d38506074a36fc531004e1b5e00d8e9e85270d94033871901c20f141e0920110a21a6473589791246199c4bd8281059e257c33e81b50792253c27087d11175073e166838901c20f141e0829309b61b5c0f9832511a61b7c26881cf10a239ac26f88d90b2235ac1ad88db121e23544a9891f116e19f40da82cf01ba2aba46cc961122a23644c28925117a0d9433e81b505020b3c3e8d09101ba377a0e7c2930dae07cc16688d30dbe0c9426d838901c2137c42884d10fa216446b5835b039e236e1e48e2712d5073e19288e9121e247c16a81ce8fa3258446c88bd11c22492149c2cd00ce1c5c1e283c31e1e245c46d84d1098a0d944b289710cfe1f444c392010cca23cc26f8e1505aa06c412588bf126a0a0c18782931c311f46033871701c20f243d0c4db12a91b5e16684db112a13440708889112e0f2444f85a98b5212ba19fc33f1b650e361c286f28683261c1e48964859b0b3403340ff9bc2248405b88b881c3019c1df80e11212242c6c180ff0d72268207fc0e10682019c48588fb095e0efc6c180ff0272241436b8435004a0f0438083691256262c167831f0f42230c05b8d19052a1ed43e8838d0262053c6c58cbc8f430d04033890912161e8426f890d8b7e25244a386ff1279242e1a0866301fe04e40708437085210bc36d8ed30da9241636b834101fe04e400d8025207e035a158c663056223f236bc8510681195632a89990e42260232ac7170e3225f229dc66f11f90d0601280ff027210d409a80ff02721e840708067003600947138ef70a7616f435486d72226035c1a08905132d14ee03387a11c4e3bdc07089451286252437d89470d521b5c48e86550db63984183853a8b7b16f438987071341241e34186a304ce3b221a0c067077e0f0c38388af01fe0d04483890981fe04e421a80251c4e04d21a0c0e1077e347c36d80ff027210d4012813505fa0d040ff90811215241e4b580bd12591b5e33786a9067a1b5a482c0e10db603fc013801b0daa39843378905068206aa482c139086a009409a44af878a0efc25748cf804e006c46781aa91f71e84449453b927e0f14013801b078224740d491c31cd61ee44a0882b0a4a14ea07fc8830f42038403383bf004e006c07f88fb128e1b6c1aa8357034606ac3358e3124021b547b7894281ff03fc47dc0e100ce0efc35c8d8281ff220c3d080e100ce0efc013801b01fe22a436d835506ae06ac3358e31120e1b5207fc8fb01c20f141df80ff095f19942a640ff804e006c42881a9078a0efc1e086991cd6199c4c984af09c2133407f8958895f262c2928969125612bc4614901804e006c4698851035523ee44180e1004e006c36d866306aa0d5c0d583c5077e153247cc6630d461b5247ac1ff03ee3512478c437085e23b61ba90f891cf0dd411b48e181ba1e3a3d0c0e1077e360c3d088e10696239a470c0e1077e360c3d088e111cf07fc44448e58036009406784d301ad238e1a588e1886a009419b8134916b10a4217927709b611f23d0c3bf0f4222d413780e1039a222245ac0e1077e360c6ae8d430406084444447a180ce03841df88a50f4222d46c185f71b0a10a495748b581c20efc96a88a48f43360c3018d7a839b07fc6af40e181c207340e484290f42147c90947a1877e006c01083c109cb3ddc62c40e181c21e841df8d8509ca338410d888c89cb008448d80e189ca1e840708375047225fc0fb820f111109b6010842f04d922be33684aa9097259c4b2870312d5139627288928f4303841df8d428c7306cc71d44e581c20efc2728d428b7f16fc4d0870d130116fe38c87011305139603381cd049618e41c484e50b7e1e8475787ad8706179437a45bf89ca0efc033838b1aba0734128824b0c7216fc3d68719109516fe21b8429041e16fa425c851115e212c44748af89be0bcc4898e510c664b4a425c851039a07241df801b0042212c26a84d100f6253c45d80651931212e1df801b004a035468e889701762202272c06707160efc6ae81cd04ae094431c801b004a13942de88510f5a1c64380892d1306134426f80d512d639a446247ad841e242231cc0e100ce0efc60e8c191a862dd41c58d5c89cb1c1c272890a8c170b7c90545bd933e1c044ce45378d52182a272c7130e0e26842d6899a84bb3fec1128217199107d601b8c12839b019c12e81cd09ca14dc1c482ed05d207d447a88f68a6f019c757890511e6239c38b88f689cb073412e88e301c20efc6a18c19183a019c21b801b085e00945ba8d5d071607d42ff8d850bd21a8c7178f670a6e239c48e893b05de139445a4537877e006c01282e905d6239447588af09cb035473441f591e60ba44a141cd81c20efc6a18c19183a019c27281cd16ea16b46ae81f5071623ea0e6c4e5039a1b7c4698067077e097445485bd05c60b344a2891d11f61bec19589491aba389c1ad42cd8e26229a0e6c4e504ba238c2c080670b520b3417882e3039a18e44ce898b1256195429285368c73019c35e83bf041e357229bc5371036373a166c25d059a238c07083bf1a86160403388f10b7a239c47b88ef10a2) (ReplayFast.packedGroup 6 0xe24039861b072e0f141e08e6b01ce223c0cb818f0195039e06886f9059e23743da885f01cd16462148073085e11ec013801b0042009445d91b286df21e41b74397878a0efc326864f0cae15344c440e78d1a229a039c0e7072e164437080d1004e006c010802500e61d3c2e8d1b309aa22e2039c591072e224c1b480e700e622041df83c10842018c06886f904c210dc21487450986133c4538899112e193c88a8dd310ba02ec43d888f2126063c0cb85c50b82189a073c591078a0f0473582670dc210dc1df801b004210bc1e088a1112a316c03b879f01ce29442f9888d0ba20d046c240e787860084217888501ce142c44c479f87821a1c44c83e1185d0e5e2c8869d01a21be41e283c11cd6099c013801b0042009417487470e92228445391b30c9e1a2c42e887b0a120dbc442888d072e31721b7c5d106dd164606885910f3d01ce1df83c100e610823cfc79f115603443978e5d114e224c4468b35064a0c84444818f111d1e7e130842f0042027c0dc884f1155164639a88aa81df0f0c1e080ef0971032e06586f911522284453889f1126222432782d90b221494346912b0a7111f6214842f07820ff423e90248ccb10dc21483c5077e19940c98aaa85a70cac169426184c222a406885c90f3e22dc62d479f83ba09822e4c62103ba316a130c8a901a2098445385c918b6188445a45c9803600842e4426191520984068888704861a2432786390eaa1d3428e88bd18b6018c71d4639910e090c1e283c10c2e18842ae8c5b1142018c31c426181a21e7c13088a68f3f006c0108747116a316c2e4c5c900f1098606886f9110e090c32791c910ba219443d879f117e09bc13088a5111a06c42e68e3b1156018c39b927718b522fe443802700360f0485881a7035e06cc71488a0917b0f141e081b1036622346dd88a09177135c45cc4f3112d22de28e92768dbf282c60645718dbe15c2427c38325e9210e01891368f170de43c54831841a46e23e8c32515890e36385838c8f7b00d41e747b386ae3a823d6c45920511e8622e8efe8de3116c8a046dfa45241e236bc6631d5119ee39b8aa68cb3117c56f423d86f208f232ac41b17d1034635a80d08c170ffc41845bf805a210a2dec28923f505c673e81708b53043492945358ad214d22b8c04320bd14ce2228f0c871b17d45ac436588a615c21a0d0311b450bfe5bf8b9885ab19c48ea42cda4523c2215dc3c5078239aa135c0d111510746305806503a1074e2d484db039f227c44a83c9112d034606582ff01a20f0c1e081cf05860de41bb898311be12e42838976839f074c0e782ed076a238c0e7826b068e233a135c1cf03a609ac428835e84d703f446741d380ce03440e982cd073a073c37881cf0782074c21b842f057609842f68e2b004e09ac36b42cd93361c544c142bb9202073a140c6bd0d7235aa0e9c1cf004e006c2d4826f04e2069a065c0cb1125073e065889300ce229c38880270036008401291b300ce1c4407f8139086a009415d41b5836a223207fccc702d2220a07ec37305c20cd41da40d181a222a403386fb114d0346370806703a603fc0e784d105020344166892b01c20f0426284db09be25d44ac88c307920b444c592011c5623dc07e899281a3134414480d0859b019c37e80ff039e134414080e10782249c26284db09be25c44aa88bf06820b449008e2b11e6263c07ec06507c203f2140c9690dfa25920e7c1cf0dfa1bfc4be41cf93321c244c040ff81fe073c26d84c9130214144ba41cf8b5203fc0e7895881ff16a413381d30dc2019c37f80ff12f2134406884df0b52249426d84d10036009406a84d112c222f405d8951078213144b7828112e60f846924281803600840e4807b1c4903fe03386ff03a603fc26d84d5099225b428592ff11ae056c46640ff80ce1bfc0e98281059a03fc6f5895e81ff099c0e986e109a2034426f84d1098a257400d802501aa16a41e283c105aa23ac735896307c2349407f816911910b56013801b24690b364a784d112950a0634e80670dfe19ec07083c90502253a068c681086e10d400d802509be19a476486b3066a05a406880f0850303841e484930cae16a4133868100ce0efc00d802509be214426288b7123e03544a6828101761214166862f0a661af477d8b8d1a290b363cb810083a71b8406580e100ce251c48686fd09a2250c49d85a909b624fc1e4893881970384033838901961b84380890d0b7a3c3c26d84d10b5225644b483c91315032e06588a8839f21444c580e1004e006c1e489690cce1a640d440cb80ce1c6416680cb039e16fc32a92d30c661a6436f41cf81960b3407084d1039e074c26d87ad0525074e0e780670e2e03841a087a0839f019c38b83c507860f0490086651c56137c2d48f0f12ca23cc45f898f098a385432c82d50cfa06cc4b8893501be0a0c1b1830f0f7a1ecc7388851124d032e166806701c2073c06584d106ca074c78784db0b520a4a0e9c0670e2e038421b842f078213147139111071a1a6c26f84db03a638ac2d485ec83a717140e9895511d2252c4a8894d125e177432c84850506213c4a941d3868217743e883c9122a23bc4c288bd12de074c49947d1922223ac4b188b912ba24c40e9c24b0cfa019406f81d286cb038490084db05260e3431986988527256c4c683c912d5032e033871901c2)) (q (ReplayFast.packedGroup 6 0x12bc0d54363855203340338073077e1954013801b0ea623f433581aa857703ec03380730e52098207dc0cd0576224c07d889c857701cc331826b84d62272154c88904aa2292138cd3d11120c2c448426f80e609b6337888e84c3098444e40ff819a224a077c0ef086a03a40138025003600848d980ff00e623f4130426b819a224c03987210e1a229411ec907115503fe066889300e61b3c331806701f71c7c45340ef80e610d480a40cd81f601cc013801b0042009407f80ef05c21e2c45580cd076a1d0c23d40cd80e603bc72580cd086a3c62077c07301de225c33680cd077e006c1e180251cbe12aa07fc0cd004a10d4773807281f7006c03980270042009411e824300e6038420d80fb0cda23f44558429113a03bc44b826b01fe090c070841b00e60efc1e180210cda12ac47e84cf1ce611f44ad426b819a01cc1df802700360f0c137827101f619b425588e50692392207fc6e100ce03340398435004a03fc3818ee700ce03bc03983bf07860084135826d109619b425584cf1ce509b636b807284d703340778073086a009413589670a6e04d2135c0e109a2133c23e895681ff03840778073077e0f0c01089650cda12ac2678e7308fa255207dc0ef112d0336135815b02ca01cc1a7813901de225c07f8881110a2294066866d0eb2037444780b305a203ec3cb886904da1be43848f670d4622aa136c07300ce43c439e88a684d7056c039834f027203bc3a0889701fe22147b386a30a1222aa131c3c507820aa42ae40ef80e603bc1bc826b210103be135806700e622ac07788a50e0609b2077c073078a0efc077866b261103be249826b0576227407080ef03920efc00d80210782073c23b826283a7074c07042bb80ce01cc382826d8dae229a135c073004e006c0108025047b1cb43a184e481df124c03983c5077e009c00d8021004a221c135823d06de22ac13688a516660aec37c87430e7a46cc45386530d16217441780ef113e19ac62a8c5716ee1532077c36f114201cc11e88ab004210bc414888d04ca0dd481080ef01390aee03980670e063964453426d80e608f445582710e821ce415d806701c2229c0e78705113a11dc314426b910e01cc1e283c106c6099c73587410e72019c453826d04d623f2136c8ab21ea1c14732826d11390d8e15488f100e60cfe3969080864f07ec69e42bb8b4a1892135c0730cde19ac013801b1ca60d340d540d1a0ba3552039c07300360084068807500f2135c44b88a909e601cc068801b004201d403c84dd1139034613582bb004e006c010802501a21d1439784e484c310a445540d1857622a4013801b00420094453850511260344441826109ee46ca130c3270e6622ac1b4908681a301cc44380d1057622a42b2888d0a0a224c37c88a70c9e0b74346885d10f60984010842f067e227439988ab0d3a0da437285c506c60c3c448811f013a08ea1b1c89d0e6622ac37c864f05ba1a344348e2d211d0cfe039888701a222a4282889304a22224289874f0b160cfc44988a711220d8c843458b860e0c3c6d988908a0b0aec013801b004200942824565804e006c01080250496224c282c7350e921396455847ba36610a628480ef11091096200842881a30aec03983c50782221c45480d118b618542ae88a1036611ec44980d10df22ab4453872f084a22aa23dc073110e22840d988a901a21be415d8747155a229a077c50501de2262214c3ff190d0b4e01a9026857722a40688073077e006c01083c1116e1392154c43700360084217802507822d7c62685e88197221c4528257112501ce03988a901960aec06588a900e60aa215dc19308f50aa6452858f1111032e45480d10df201cc06586650326065c453888905a6223a065c58b115201cc21b84290b7230fc2b280cb05760aa22c8c6810d061d32154c0d10df20f141e188811126227c45082d70cae36dc416881b10561d9442f887511ba4adc44788a70cd2063c340864b11121a6c88c40cb886e01cc21485b90b16032c0dc8261077e0aa43c082591a8a362490f8d7c855322a4039889f05760aa22b2c58b086e01cc21485b9187e032c130856506ea1642154c6570b8a034421b80270036008421780250bd2228439887371b6e229c8d9882510360aa442f87cc8b2306e421b8021085e2dbc77090eb14a1159621780210b1610dc03984290b7230fc06585650d02294404e81b904c208dc49b823a8acb162c21b8073085216e461f88a901a2032c0dc826100421d3434183830ac9162e45480d100e622da2b2ca5116dd11ee44f858b11490e5e12c8d7c85bf3b6487840cb80e610bc21b80cb0bde0dbc45488ab111a229445086fd0b9a21f44198861239e227c33288a721e2065c44740cb80e622a406880cb0e62223445288a7072e10dc1e2842f07820b7a1cbc64f01a21be47c9889106de2284345885d105e473c44f81e5032622221b7c3c50782159216fce6b0bd9032e454888d112601cc452824f01a210bc0108261086e009c00d8025116e032c8d982bb0bda22842e585151aa5032e29080d080e722a406880730a3a032a073c2b72285032e2148073085e11ec20f80cb0b2201cc068861b04c2034437c83c5078239ac450889311020ba43a3873503c60e5c45388ab03720b7c346869d06de2232065c42900e610bc23d80270036008401285d101a2) (q (ReplayFast.packedGroup 6 0x2b3a03fc60900fd19fe2228403005a109233ac603071d05ee0a0817a8b0b14542228033027a42b48b383a10b0a1dc21c7c51b17b109be304838f22c501be28d90d9100601bc7c8853104dd142e35c84ad16ba142c24987230d1213a2334c02d0806013422286690cd7418428a88011d0e1df412480908cd300b4201844522fe215c5eb8801048a4392212c205084919963c282152581196e28a883922c5195e8f78cc28cab1d6c687413f893604fa329cb0519a1194636886288c9f3ba47bb46398c0242a2316c177099e48222edd17521ad17468bc8cd48b9b091459645cb8d0602a49428db31c2a0ccc24590228b93007c02881c3034516f612c8cf88b43418c86c43e38cfa19fc1f141f1850607c22c5c01720ad149e1e783cd0cba12542934553883a00f42a9456583f6021a2aec6030a36286a2a9c4a502263a5403e8f59032e035229dc20f17b6170229cc51522cd006e00d8e4c8a6f006c7a04505803616820ddc01b037513fe00d8f6089ef006c52c44e580363daa075c01b01d5138e00d8df0895f006c2de447d80363f1223dc01b214506fe00d81be88ef006c7fa443b8036176a21bc01b1b7d10d600d843a8053006c014442f9002458a214c41d1ce9069e00d85c12146069a212c60717ad108e01d9173003e044c03a441b815e45a21e1c1f707850f9e83a9002879318241c58a3a878b0ffc8e043c38a2a3a221e0c52d0be50efe90d8f48872b126c27e438f9f5a200209fc13f165d0dbe28a84fe86d30c4c83043678ada3c8219fc379067d0d8e28a8b0a865341443bf431f8a9216ea18ad06b245e42a2189c803088a47ca16fc031088a100c0f5918120d642a47538801100a197424d85250fce1db429c90ab108620b406f82db15b50b660fb8cac85272e1c149917285771b1c7d341a7834e06940c086750c950ac60a191d6855315cc10b8295a49e3c7a143c285050e1d5a149c1bd1c510a2e33a8e3684e313c476d426f89264582136c7010e0e29f2135c4251a9210146424263a3ae3d0c2788a8c849f0cb41948a06847b0c5418989cc838f28b44e483131439070600d81c1038e00a20e9c01b0d5a4ba437941cf8d2e3c520dac49307a9040609e8c7a81ff2f2c3aa40fb88b210f420683f51f1e0fca077c413225d009e190802681c3035c26b80ce819b1a1c27140cb888a3e243f583e6817b48dc40040bb837217b205cc2c3258d01ce15c82c50769019e06f8efc804f196c46e88770d89009601a8fe8804335a41ff8d648037032c0128021004e006c44b80cb04ce01cc33688fd01fe00943d78066804f13440e9401b89260094070801b0042009c26f80b9039d009e00d8021004e131405d80b9092603fc01280e100ce227c14983c90e0e255a05dc02500e60f0c1e086a31ccd02e607f802500ce108c06580730cd608f2013c01b0926032c012802103a613a200dc0ff0042136c26184dd00360b5c16c88c0803701cc00d80270cd6227a013c0ff019600940338073078a0efc013870726122622013c0cb04ce01cc47e80cd1319006e32e80ff0196008403980ef003602f405d88ad11821ecc34788b110be1ed46da401b81de02cc29880cb004201cc013801b01f624a446080b911a21ecc1aa8b3705c6069a07dc0ff004a019c3838101004a019c07f870701f50406065826700e622cc29d88c481f7009403980b91156220c44786a313d103be065826700e603bc45380fb04da23f207dc02500ce03fc38388aa81df229c32e80ff01960084039868f10be219c3da87631b6a0a54183831f01de232c3d988fe81df032c01280730202391445840cd819601cc1e2930a8197009403380cd00e6224c45280cb0e3a0ac445340cb804a019c0668893114a1c2c4554025804201cc21b83c5078610bc37c873f0e5603fc077854f0bd2098c16c81b5051219bc06588a511562ccc1b480fb071e315c325869b0d521b94448887d0616218444492b7004903ee3e9886101fe03ec13140cb836a03fc03980210e7e033406541b5804201cc39588ab04c603bc2a780ff004201cc395873f0df20da40da82a9049e1a84452888f16660b7a0dac2630df209ac4478e8501fe0da413182d901de153c01080730e561cfc37c88a51666224437290f10fae18b442e831d105e22242a985f1036909ae07f836904c61be444782d906121f5a131c02100e61cec45342618cde192a065c0cb031e0aa207dc2d90df21a42077c02100e61cac39f82631141008601080ee804b067444f402180e60084331826b00ce1c9c1304021804e009400d802123660334449824300e60f141df88a70e3e019c07d888f051219bc47e87530c3a153444f85c90ca218e207dc0cd1126229c16c871f21e221a47168dbd10462214448811f11060c7c15340ef819a224c06680fb00ce0aec73e927701de01cc138835704de34f46b488a50c0e35ac01b8b7684df01cc0778271019a03ec03382bb1cfa09bc1458b77049e01cc1ab88910d52047c7bd8e83110a198c44f8367072a229a127c073112222942f8824f11190a2e145889084df033407d8067057639f4039830904de0d8c5bb8289111d0d8e03980ef04e20d5c36e86a304c109c606680fb00ce0aec73e8073078a0efc1e182a90caa3acc5bb83630cde3dec138436385760aa406680fb00ce39f403983bf0caa2ddc013801b06c6) (ReplayFast.packedGroup 6 0x1f9c14383e305f2023c1e142f98a2a032a16fc0a3027632640459245088a0ffc0a9867302823ecc09d82d9217238fc69e42bf87fe1f6c4008651104d028e16f80a3057e100c97d42bf81460afc16f82f9027a20cc189d0b91a390be61ef8f2d0ee6200c36242df86260afe051800d006a0ee415f80490a2a3e24065876110150afe1ff8fb30146003409d82bf02820be416f8c7d217235aa17cc14107fe3ecc09d8c632172319216fc013088a0ffc05182bf0ce607cc09d83df08ce053c5f5842125fa158c52390610cfa0ffc22283b9100620043ee88270f7a197424a87bf04fe050409d873b217249d2051c2df014620cc17c83c58806496c79642f986260b7e16f80a307fe11140a0867303ee34f216fc3ff088a0f1409d846705f20b7c12c8c6a85bf0ffc1dc84450b0e1dc43df80350fce0f8c3ba87df002615d429340a382760b7c212846d027a04e427a803f1bca028c33f8565821e0a1227acc750cfe3412236c2df084a1604233846d0cfe195a236c13b088a119c1ef8c831c1a1592212c2df0b02111423383ff006a09642128fb3217232ea16fc46d05be42e454d40a3807e319c5ca814f1f7202a48bc843123f2040c08684e501450b7e85c846d07fe119c7d982df04b2331216fc13b07fe3ecc222867305b20b7c00980cb09ea1a2c41340cb80920ffc065867d0c151a2e02483ff0fca1dbc75c82531a1519ce87784f51d1111b615f813b088a119c1ef83130806012479688590eea1dcc3b688031d7211b428d84211b0e360c6a183ab041e094c12b8af0862704ec64c42f98e5e161a16cc1f718e10afe1ff882e827704ec4e0831282770c4c12182bf05b200340ee858102761a2c09c82f9021647d48f5807d003a014c0288c011e4e133c90242f984122c5a09dc2d906260034339868b05f204ec975468b8ce60c4c12182bf05b200340ee803b088a3ddc17c92eb040e021c3b8877d1bae084c60e8f1b04f617d493e8e4685f30c4c02681dd04123cc417c85f5042649f483246738ce60c4a142c141050911de0f991e4862711dc2a9831288ef1d5c23b868b1a851d5e23b82d90b02119c32bcd4304b2333a2c5c29f228911de189810b0cae04e423b841d094a3aac3dd8e95032e162a23bc44505b204e40a08afb02160b64303820520b6174402784771805195e22282d9040a0ee4821808686271d9409e8d0b05b2111457d875705b2181c01d831321da0ff432b431386260b623b2c7650eae342a3b2cf9f05b211142b283fd0076195c3abc58505b11a2e16c81ff10c5159630382051c8d0f162c08467006a09642128fde85b307ac4e083c5104607ae16c83c503d6159409c81410f760a7c6b54565878a20b46aa41eb878a07ac22283b91aaa1fa43ab4533827a331216cc3c503d611141dc82d91a8a1d943ab42d9878a07ac29987af05b207aa299c4670a66054c3008652878b0f141fe926d0d150f16214868b04160f148e08e070aca20ce0a08d5c8acb1a2c0f586731aba4afc3b98564905b07ac22283b90ead1a2e214868a8eaf15cc0fb8fd9010d1a2e0f5846707720f7c3ab868b1cd91d5e41983c5105a05043ab483383d6111441788291a8520be92d8586905b07ac222882983ee2f7a16cc03507fe111416c481b9fce10d21e2c429103604f441483c51a3920a6214881b027a07ac2228d1d1a160ffc01a82d8903707ac2e2881b08523de4339882902a600cc04187710efa24646eb48299a3a054c339481b885207ac40d88290066020c3b988031a8618048b1482990360ee4682868b8c0215cc345481b87fe14cc3008fb31a1507ae40d89c103d5208e7bc8822903707ac7bc881b104749146c1481b88521d1c1e28d848ce73de433983ff19c11ebe09e81410eae34320f5c1eb0aa61ebc0f584290fd11fae6e691548fd304f469a47af83d610a46aa8f9f0f5e07ac2148da88faf05046b547bb894a044c06947af83d610a43d747b3959a3cf419947af806e31442c18cf88f3f04f43dd453b82821592254cf97095212847f384410a9214ea3c9d2cf013d0f2e1e58f848f1716e42e085f503e6391a3c2c149170e0a7c08592428ecb050409e8d6b0442347a18ac9eb04a228da137ce3f1aa907ae0f58d8303d60c546a1826f1b0e1d6468e8bf11aba05047cf4759827a3e7a0f5c31502a60ffc0f58fb30282342c3abcd3d0443042c8bc41eb90c6054c01a822103d609246eb877d1002194627a8f8887874bc43de4315862a361422283ff0786355a1e5c65101310c5601b84670eae0c5460e858319c10c561ff80351f560f2c7ef86091f6633f46618bf119b205048aa91fd0eea124c3ef831487973eac876905b0a66200c3ee8fb3028207dc69e8cbb02160f2a3abc5bd1b050a168bc8d3c83e30a140f847499cea133c7cb47478416184c2bb82cd03ba18c431d90eb20ce3fb436c8bce89f7145427d43cb853e052487380d30046124c1e58b868e8b051418081328e87005c89145798af248e20e0c1c118991d062208ed68e7f11143bf87e910064bba39dcc951ef2336a39cc5310f791cd62908f1c8e67045c7d4472f8ee6200c908472980821eea37ec20d21791b162338f791c1a418234dc6c31be91a463be8792862b0ffc7d09209198507ae1ff844503d620043be87e71bae432c10c83148d1b4344510468ba05a10ba344c7730f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eee5c290091d951ece05482a3053a2e7c78c9003201211f42dd47af880a35723d5c4c907f51e2e36985c089f713ec830476f9b6646f476f47598eb22b4a3b2c38521011d865cf8ff8861327e44fd830913f91d6656a870115ad1d5e95e87708e7f178484a46918896011c0168515080a3ecc894866b20e6200434891828e7729943878a66857712c425a82ba8e5f050468947298392300a362c41723111a7e01c83688d171304765467f8402388a339ce231b4914ee09e853a8cd32a8c16546658d7a1aea328c14114350aee22f8b1b0cb2183c2908ea5057605c22cbcd250936165a305ce290bd5165e93d8d248b0b05046b2457583ba00ec2e48f2e8ac705141b0453f84162faa29dc517188514ce08b90b689f7200c40984fa877f02a4088803b02de30140a683be8a5f051477145279e2a02bc01444f787fa3d3a076c20f01d90dbe6f9836e89eb16dc24cc47b1c5d1256222813688db126c6604293821e0a4a201cfaf22a90a4e107858b00464aa20e5c14f056101260e5804920020a4a0e5c4030396022c04083df08da3834237c06d1af511b63a38402888b36cc82a440380920a4e0408d4e8397012404081cb2002353a0e5c04901020f7c0e58d4f19e235ec7bc91e9195238342a782931ad205042c387710fce100a149c08119e2353c1ef91e90a5a083414943e98a5a0a4a0e5c04901020f7c6a78cf11af634b47bc8e0d1f6501260e58049010246143ac8d2c839701240408e3f1af506b6332916c809301241fe8e75009202041ef8e0d19e202040e540498092020467883e9035a0204654802d0aee110402491850a923e5c04785b909261e7c8aa86b5218106b60d6874087d3160404085c51af600d41f48fbb1951100e226914a87d3020467881cb987230f42c141ad888215dc23184e3234e43ac29f41a79e024aca024c08119e230f402483fd04ce0f7c73a85831c1901263078267048602046788da5009230f48c284291f2e069c6968493041e04f485681ad1ad10126040860f0b0217141ef8d7b006a3ecc69684031952108402481f722aa43bc52e8feb0ee21dd42498499039614c43f3876d247a2094421885123220fa2201c081187a099c2c141ad8eee1af42cb41a78882118c2a485770b8211ec7cb849f00863dcc0d681a687c7190c31984aa878b023c7b38f9687870d5c9304369815200a2193d2e10bd90bee09d86ac85b3108417d42bf83be061c27b41ad81ce39540c0852f0ab20e4c0d5413b858238a472b40a38a6e486a047c577041e2d22040c3b9088a020401681ad064e028c16c8141027a04e41ef808f0276119c69a8e751f2e110482c84cf09ae312a051c2d9027a342c16c8081027a028c2018445105234da051c3b9088a020401680a3035b15b47ec90c68147020420180a3057e06b483040a381460c9e047918505b2050417bd1771ad50b661e280808147028c040808f20020f14819853281470b642fa80a285b30204201844506c6023c04082d90806111469a8f97088215dc2498b4903e6083c75e87770f3e1ea419342d9880611142a483631a69028e01b8081005a100c0478043088a45fc42c8bd7039204f40f981f71792343465d85491f2e11042bb84e308c613bc0d34081811e028c04081ff0ada3c84059808722ee1ca2051c13b0102161463d4081811e02041fe8e75014502061dc84450102418c040836902760f8a040c08107864afc16c82f7011e04ec8c2846c87870b641b4813b08de32d216cc36905ee0204047813b078643b42fa82d9215a1dc464f8bab0ae232d21e1c80310021dcc3be90ad01020da409d903d18fd0da61b482f7011e400409d808108da1cfa17bc13b0786125417b90ec892b0f0c04091ff100511be8c2808e87874184400877d01020f0c237808f02763dfc2a48cae88df023c09d84411f16322a1e1c8030ee604ec23780330786020a237c08110021df409d8f8b18e10f8e8f08cb081030da40409207011e04ec3b983e308db1dcc8568c7d1752109429d8d6a884b02a412180610086082414f87b321ba150c85043e3811e11042a490ad07c6023a040c13b01021dcc40190ed05ee04ec657813b1912023c7cb84930882152422280810ee6200c3bb87a90276449c8c28c7b027a32c4193c5771fc61e2a17bc6071911020609d8445077202041938eb503fe021479c8003084a4a3409c80a9029e04bc17b856d0f55109609d83fe864f02040ff8f39064e45dc0474327827611141dc8c710c0e418c876408181020c9c3eb813b011e020419382f91e7246141ffc14118e50c9e04382f983ee0c9a040c037011e04ec0408c6b1752322c0fb8f3918fa3ee43d9842b0a863dfa040c2f9011e04ec2a4844101023ce41f1cf7f05b304ec63d408181020b6405983c3a2aa1a7a17cc08f0276021c041803305b20b7e0fb8c8a85b315242208f7f05b10afe0168049080611141dc87710eea1dcc3be87e7050e1db44018dd707c63ae4237824d0b7d06b675e802d0092100c22283b9100220143be87e7050e1db41f190ae82a743ac55b40a3827632ba047c2df08060f1409c8153014608240478ed10359028e05182df078a023c3348564811f028c16f83c5011e2a6a0a9c0a305be0f1409e8141011e100c222804d17fe2ff428a906120e620049768804811f100c222802d009a0ee40a98673057e) (ReplayFast.packedGroup 6 0x6be0c8860f01ae117c2bb852102ee05bc3968b5f0bde228473741919d1e183c2dd857721e6117c87580d70a4206bc0c7819101ce395415d82cf057a218a167ce9311750aee2bb858102ee20ec32f41af8a42117c053860f0aee43cc87590370b020b3c15d88bd02b60e7c1d889d5201206bc07884c90e862a8c3ca41af8b8a1d2c45d8db30dce06bc551855b097a12c4325864d11820b6c412853d14e10b6e51489a914de29b453089d705b619e434287cc8a7b20945298a7513b226ac29e8a72918327b441289ee917f324c6ae8c0b180e44e466c48bd88be15dc30790eb02ea1d541c0814d09921a5c55189d505950aee05382cf0a42117c30790f30aee43ac32c88bb01e24044765903713aa0aea45dc7550e96056c6d98137239a0a3c75242cf8a42117c053860f0aee16e422090eb0b0205dc0b7839f076220ec45c83fd0f3e0b3a45cc6590f750b3e4e189cd09e60b3a45bc7510eaa1bac76e486f802e21ba45ac9d508be15dc8759037116a19bc27a8fbd250922d64ea845f0aee43ac81b8743250a04dc31b866d0cc64b7c27384b521bd196e32d8d6891671ebc6b448b1965e35a2456c57721d61b343638b9f0ede3b32450c45f0aee40dc87588a10fb209860a78dc1025e13bc353828f04c21d0a092c5770b5e006c0928f229157099c81b8577034a19dc2d78b9f1e4522a60a887ba914f117c79f81371b661dbc452c5ef060608da222c45f026204d479f8e6f0889228622f83810469227e8ba81310cbe1d0a38acb690e2a2db438e8b4e913b361c6598da5080a225a44cc51b0ce51c5638b87150e1e2d32427cd6f109e225e69c8be71b0d213e339880b9b0e1014659453d81ba14f2053c10f0286029a1c8c80b0be50a8e4f1839113c909b65178a7d061e28f2067d0bf04da4a9451e40a79e56035c053860f019e0a74151816f15c605da151c0cf053a035c151884f00be078c774484f88be224c2ad81e3109e3eda151c0a7019e0a8c13380d7206e15dc2d788890ec122564dd89cb139a0e444de489387f6130c1fb4891961e2c343898af2870b0e140e940cf9e56033a442c035186d215e55f8ac11579033e0a180ce8fef1ebc2398f9d10051a2e1b68884819f035c01f80cf1caa215a26cca4b0df6293a088cab51399033e067857701ae00fc44480a70c1e099c26c81a91c0a044226cc03f0fed033e053860f007e035c4488e55070a0df41bb81a5035216b401192a706da033c6b4816109b21a2a448c0950aee035c44480a704ce223e01f80a91e7e435a446c68717a522164428d6e9113117c6ec844e910f14546d2488583b242fa441c5191ab10c4644183112241220e509831d1445220651d8a3d0e06290243ec38121d64a14181876e90f313842668eca90ef2d7c43acb6f0bdd219600d85ba90c70ad40bf80bb0351218633b836d0c9635a469e86e71ade18245168a7714f20e4451d485d8ce635a2425c233012d1ece5af82370bdd1a2e6b785192545029e0a180a68ce719cc6bd436d942a0db4187832114250fbe1f784ea859f2cbc8fe8d7a8223043c0b640a7822215dc22f8381014e0a8c875903701520a2441c40bb81ce02ec0f14111814e117c2bb90eb206e0a741449009007e0da40c487b2814f1a2c22f857721d60b3c01f811103ae077c05382cb051e37ba053c055014d044601f92230352008c0bf80cf0222402a167c45f0aee43ac167803f2446212a42cc39f24960de482a4857a50606a2345c2b30582035c795868a87030e141c085ee8d1700fc0f190110352008c95380cf01c21a2a427c4cf09763b2a415c4bb0f73133c1fa465fa1d6390c1d88ea50177370c05d41058cda386a053c0a7096a041404a80f2859f00fc06b80a9019e3cfc7044297939226e44e289bd0cbe0b3c14b87b90f6a20ac42f8db7138e156c74989cb0e3a4b32425c1a90fef008c0bf87f6908734cc7fb8d808fa3117c3e84839973e04c2419d00907fa196480c8eca902716c423d8e408fd314840b847af8f5e324a3ebcb5116e22d9c3838b4a8fa3082c3eb44c189822b843e88b3f06222d123efc0a9007e3cfc3d987f686d70dac3b844959ffa348c1f3c44706c5035e121884901ae0f9c22f87df09290e36659920d1b0d0a365aa828d16a60e343878b5a8fbf082c30982b30fbe2cdc0cb85ba892b117c2bb861321d61fa424a480b87de13b224ac20b0b7641d4725880b04f90f9e22f85770c2643ac1218849206e172c4098547173e125422f82431092204c2e585770c2643ac1f3882383b6402421b43e78aee090c424845f0c2643ac2e583e70416208a416c82d10662d0418e8b4e90670cac1928b3c905b2b94587832115e5208e121884904fa09dc1d6815b02ca08ac8048f6d0595204e2e585770c2643ac10585bb20ea06944058495845e054424a480b81b61f6440a45cb8aee184c875820b002e008c05680b1034606ac8b481db01b63c4460d43e788be15dc30990eb04862124105903707ce151c5cf900722ea04d46d9830316be387406d8a3281af117c2bb861321d6090c424820b206e02a40a180d707ce08bc0a885470b9641523f4c20b0a8e065c71b827c87cf0f9c2dd47df8c2608bc3ef44c187122cec57040d7815200fc121884904161ecc06b80cf01c213041fa801f00ba036c0d147dfa0aa0de413a47d78c2608bc82a837904f1)) (q (ReplayFast.packedGroup 6 0x4dc6d980cf05d502b607884cd09c24044765405d814e006c07285af1ff2049c2bb80d7111207cc01780e302ce04e42fa805d23a23e5c092826d109e02b438f8711147d02b65138a37061e29a202ec45f20221a2c45585dd1591006e01780d7014e038c00d8b83034a3ef40788303026205840a08190803703940f9802f08be029c071801b02e6137c26384dd0e920fcc2ee80cf109d006e07285af1ff215dc06b8889005e117c07189d502a204b409581d300ba0b94804801a80bb038c0178161202221e4084402f81ca029c017805d0b5a41b202ec02f01ae029c07180e50bea02b409c815b02d204840f985af00ba3fe40788aa90cce049c7cb812503a24852092ce8d079104865c181a51f7a03f409b405d81ae117c05380e301ca00bc05681690aee07cc2d788891ff2049c2788aa702420494145805d03860e42090c0e301ae04842bb8889014e03944ea9037115648547b981d19132213a056c02f08be035c05380e3047a05bc25e8b830cf613c40f98a8d025e1d2400e8743015a224c07893050f3e268c4d989c5139a272c4e789b703a21bec44b423d81ae038c072837702c60ed417082ed034a16bc7fc812d0d5a04260848141024335bc74680c88213270c4dd89b9047a3a32017c45f014e038c0728577021205f4090802f0b822e0c0d28fbd088204dc0788db3019e029c07180d705d500be22f80d7014e038c0728109024205d4289817d027217d44ea90370aee16040f985af11123fe40938b9f0e9219341e4836d01e209b4151884f019e179416e8679005e1a3c1c588691446274c4d38a0d03623722151c2a313e90f263fb8d688243117c07180e5014e05f409c80d70aee057408f81211f9e3c8c2d781a501e2064413682eb062a0804017431593fa1c4c50342eb9fe2213a0c8cd3d1ade3a3418a88908213117c07180e502fa029c071817702da0644078810917063ef418181351c4e0baa181c9bd136627144e689cb136a1c4c410410981c603942d7810902a23fe435682eb819e0aee0a08d6e8323117c072817702da275481b81a5202216bc44681511ff206445cf84cf09b619da084c1f30a2617d44de89cd021235a497187f682fb16b42d58499034904262bb830f064a26ec4da812d0b5e3c8a072c0e301ae117c0be80e502ca057c0b582eb10b23bb2072c17d01ae029c071845f01ca04e408486b51d2206940f985b71ff211ec09383c5109e00bc1e48d690c12196a084c5bb03e615dc2dc8441085605f405380e301ca056443981670272117c0848119033604dc3a180f1109e0aec44c871483371dbc357830316be3872072c17d01ae029c07180e502e6137c3cf8ab1137a27244e5871d1ab103960be89d50aee039408c83f082fb035c071845f033605f40ad81690a7a49ac45a453d92fe15dc2dc85bb085614f46e382e110b114f63a19011026e1dbc357837310e905f60cd80a701c6117c0be8e4b0dae06942db879f134626e44e5909708f6217c7b387b50cc226fa0bec19b01ae029c071845f0aee16e42dd842b088207cc0be84bd826204cc07e874282fb0e040b183b505da22743cf817c87e3117c875838104c30b2c45c84cb1545066e06b80e308be15dc875903703360b6c4ea82610cde38bc27a8b9f0d520fbe7de813684c3035c05380e308be09840cd82db02ea1d244398139034a07cc2db8ff9024e00bc42782bb0793443c304867285b715dc1c0814f21022d7c73785ee833716ec0f985770b72110405382610272035c07182db01e2066c439802f109e0aec1e48672805f34f46ac8c891a9e342c0178664833716ec0cd845f0aee057408e814f10ca3cfc193831187e20fba16dc5770b721104215826101ae117c3a19011059e21cc0ba813711261dbc357855b11490b3e09c811f029e0db415d426188be15dc0bb816d07020b3c6e88b5f0bde035c071845f0aee43ac1309075034a3ef47728e2e84c340dc2f88261046d0b3e2dd81f30aee16e422080a701c6160416780f1113a0a346d9879f11290b3e2c080a70aee16e4220842b107616ec0f9845f01ae038c0b6838102ee43ac81b87432022064426784c309b6124444e828d1b6621820c8c45f1126156c76587bb098a0bd2071c0e3022e06420d7c05500763da2071c1910c1e035c22f857701c638241778e55057a02ea071c0d70c1e064422f857721d606bc0af839f076221cc4ea900901c61cb43d940e38c1e0e7c0af816521e60b3c43280e301850b3e2dd857713aa227a15dc8b3117d06be053860f0322117c2bb90eb206e06bc0b3815913aa0aec3668e91173e06942db8f228577183c87987550ea203c437586e70e863e520d7c60f206e117c0d789d5115906be2c0860f0322117c2bb90eb107614843aa80a5116e133455141919d1e064436386cd08be15dc30790eb01ae40dc0d78e5505b60b3c09c84bd02ea047c090814f1e4616dc4ea864b01760ad417882e3064e428415d83fd07da139c24988b106130c4418444bd9caa117c2bb860f0e5645943d942db8e5a0ec45af81e2859f14840bb4297a23a0a5a0d7c1910d8e1b3430780a701ae117c2bb81af0a420b3c0ad8e4b0e5a0e7c8088876859f029c09c845f0aee43ac06b903702ea04840a78f231f9e16dc4ea81a51dd2192c0788b37056a0c9c15d83fd07da139c2498b2f208235ea15dc4b11d95) (ReplayFast.packedGroup 6 0x43ac2dd809505120a640c681a101c20cd41a388ed201200a40c881950522190c16a8a9f0337058c09940a7814e277a0c8c57721d62d7c359841b0595038600d820f0b7602540d0818d05320a24298845f0aee43ac0398441085603840c881958dce1bac8b49009005202bc2478668832315dc00d820f0856110403985bb0a62025414c80e102fb389c0b0c14506b9051e7ae89df048a094c50840e188be43ac5af85ef01c21d4473f874c81c30a2442880d702720d741bd91ec812b006c10785bb0a62117c2bb8073088203844ea8095024e395405d836106b60bc409c80d71f36389a06bc74d028d029e05389f1048a284204ac01b041e04a403989d50b76151c298845f0aee43ac220815f07320e8c1d58e5102c2389c1af813902d220cc08f80d70129058622f90eb16be17a4165900902c20fb4838814d01e5048e091809482c3117c056415f8036083c2b14147851a0562096ca3714ca1c2c53540e18036083c2dd845f0aee43ac121884901c21f442e588228247040c53d86ff14f1040e38d870914fd03867f6801a81af145482740ada012411c1654073885601cc00d40a784a609244f040958e7629a2039c29f007e117c054814720463c6479f80e101d2025458d8f2680372bdc053860f01ae006c03980ac81c70c6c18c401b8036029c2d2860f015a1a0434180cf18bd02b600d80a70b4e099c2a390370ec1029e00d854701ae40dc22f857721d602b405380e311da040c4ea8e37024e056c0948873023a4a1208fc4951085040e0a180ac818b031409440e3814e02b422f857721d6006c2a3854901ae40dc07189d5173e1414081811f01e204b40918c170d661b9c136815f1fe20584387871d147d058651d8a2d061e29e20afc315109d04b606b801b023e038c23e805b0a8e0a9415982b50f9603c422f90370aee43ac4ea80ad173e047409641599086202c24a412d80b6117c2bb8137064e0574188411f8206006c06b845f206e15dc87589d50a8e02b45cf8505014e130408f812310e621f408ecdb30f65040e81b801b0a8e117c2bb90eb01ae27545cf8505014e048429087510dce047460b8102823b18fc0b8410388be15dc87587510dce3f348b440e3814e02b406b803f24b2038c062829d08be15dc875801b0a8e40dc23e887d2011038e05380d7007e496422f857721d6006c2a3903702be029c07184c11d6e035c01f81030159038e0538eb701ae00fc92c80ad00361524459812101c63adc01f81038aee02a408f8873114d038e09c845f0aee43ac00d88b1092604b401f8f3f01aa059c08188b6815b117c2bb90eb0036151c81b89d502be029c071801b0a8e02b471b857708be035c4ea8127023a04ae095824f143e0cbc4fc412b937226d419589cc823b34f43cf811c8253005c8e9411d936a272412989b2815b275422f857721d6006c2a3903702be038c00d811d0f96068406b89d5014e3adc095816d015a04a4222412b81c6006c08e80f101ae029c22f857721d604ac75b81210e9a1b9c803411d81ae038c4ea80a708be15dc875801b0a8e40dc0af811d1a7a1e7c0ac415f8b621d820accb211369038e053801b01ae00fc92c80e2825b02ac80e9168825704ac0968323062e288a096c9fb061a27f2095c9bb136a0c2c4de41279caa0ba405d411d958e04744de831d137104866b48d3d1ade017430492011476280c12889f081c7117c2bb90eb0a8e40dc5cf8f190fbd02b622f857721d6151c81b8b9f029e37042829175026236cc0cd8017004602b407881971c6e0a343a68d5905763fc45488a9d04ae2a5a056c1a305e20ba4146874d05763fc454a8d6e814f117c2bb90eb0036151c81b85810b6a20ec3b0401b95ee038c05680d708be04842d5847b1c5e3fe42d685f50d6a006c70280a70272049c184865a814f029c07180d70036381405681210b5a117c2d5847b1c5e39547fc85f50d6a04ac0b68eed1c12131c551412b825a0c243cf865a8243006c2bb845f01ae275472a80bb056a02b407182db10e6048470040e59102039438e870b14fd048622f82371b8a4152084c1411ad1039653b870714f502b605680d701c6006c0908e050aee039408481271b66048c79180cf0b5e04ac1718195036e078a095cd6f024b3fc408ec9fd2522281a084c0e5015a17d406b80e30036048472a8e0501ce275422f8577111204245c1811d026e005c01181ab05c60e4c6e18e330cb2130c2658174823b04e40ae811d024a0db41718185032a402401441259ade3a345e6865a821316bc09240e5815a035c071801b024238140538109019e36cc07241099ade050408489bd139a063c19089b881cb048472a8e0508be0394099842b170604960e9818f019e0db46b741219d262a8c2648658821335bc0a089bd139a0c944da40e59caa039c22f8577111203945c18135002e008c0d582e307260a946ff81b90c66454a072ce551c0a117c2d7818f1ff20db409581d31ade06ec74980ce815b15dc2dc84410036117c06b80a713aa395405d82e305de0bc415a80e31c0a160402e836d1b663b7c2f786430c6608dc0a084ab00b6027408f829680bb35a469e8d6f0c1200be53c8a770e2628ea00dc0d701c6117c072802f02fa006c0b2815f02d63bb4161837301861d0c097401b814e038c01780ad01ae15dc00d815900ba17045c18fbd0882))) (q (q (ReplayFast.packedGroup 6 0xe94134cf15020e01d2130c03b03be061c293921a84a702643078577179e43ac2dd801b21fa079437391691d6e006431f8253098613243aa4253982e1242115c4e10d2e3d2200cc0f30132183c2bb8bcf21d616ec00d813b007601e400c8f1481e7006c04c860f0b7614c42bb8b49009209b2010c0990c1e15dc5e790eb0b76006c87e81e50dce45a409d8253007607740798021075e098478a85ed038214b40558fe08043006c04c860f0b7643f40f280f31b6615dc5e790eb04a61b9c8b4813b0a622d24024802109820b94055829d0455095607882e7015608ae78a847c81e702643078577179e43ac12981dd007616ec00d90fd03ca1b9c8b4813b1d6e09a41158c1704aa0774134822b0752372c9328f151e2211f42598b7d01e5095612a84d513ed09566e5869721c5094e024801b0aee02643078b49048f0a8429f8248836318246c741918322091c3ac4099813209540d887410092006c16e40998362006c0248099185e160a0c8cb1115e61c04587409984aa06c4129801b00920264713819106f21a0c5c18237102a486a0c8c31710a2366c0c8816105f108de01d864e8133012400d85770132443401d8237057e0c440c2844f10a2366c18a82f9073212ba11bc0490036443401d8d9b019e045c11b4317898249cc6b24247848e1732188c577035639941e042bf8aee3ef477481c111ce17ca11bc049003615dc2e084410132214407681ab0cce14b478285f3046e145c1bd84c124e6356c9568d1284ab006c024854905ba06c401d825508c6013c119809f2512027418886831b960afc03a42558362094c00d83110d060954553837901860c3421d9082818700ec16382b503ae45bc0618f4884ab012400d85310a92151c71382551b36352c0fb81908623012400d82530a8e06c46cd8d4b062207dc18aca05140e1bec504431180764804728811b8b86046c7ee430d9c520c32187c64b091a122c274430d8aee109c2d383268617239c2f543039af23fdc69542d983e6083c16c42eb891e093a172cd731fee3492144d10b182107962bb84270b4e3cca0d8c01b0aee0a240f2842108823e5c2dc81b10d0617742f181d324721bb47b941b1803607942108749036201246cd80c905c3146c6c741e58512006c0248e7505c2389c16e801b054216ec2f28a0f13fe079451242e18362006c1508049052e366a16ec1f3041e0b6e6cd82d99ae6388c6b242d585c60382166c4b917e906c600d81b108420a8e26a8f9683632144144801b04a601240d88e27059a083c740836d1ac906c673a828900360a8412985810b8a0b541768aa90c9a18d4151820f1c0a25fc9258561148a0b6450781b1104a291a151c57701320a8a16ac85100360a842c08027949a285c5278a350d3a1c0401342cd90a203b40d286331caa1bca151c85101da069434a80e085430ff473a8e0c852f1364526423d982208f461342898092006c298854904db363c6518fc11ae509965268a4b14921c3c6cd42538aee184c1058bcf21d60b341294261841608ac2ba425590a22aa4122835b004335a46ad803500422ef2129d0010036082c0248beb1c1a0922127c0eb097109260368d72848b214455484c0847b00d45de41d991da1eca0e8c9dd143e26bc4708a56838700ec1078f83028a070c1508185173e12bc17e81510265070e0a2803b041e3e0c0d5836106b2008c36982fd1072053490d401b95ee006a0ddc0551ed106de28b8886832b09546ac4107820e030c8b78dca805f00bc0ca87170e3a29f20caca3d0e1e28fa0beca39255629820afc38d1085025622f865900e72c6c056401b80e6025400d820f206e15dc7fc888909de13c44ea8b9f22d21e2a057cef303b24a8c38f8a7e812b01cc81b845f0aee090c3098f7d109243ac2a3876080e7006c107845f0aee01cc36585b10b561b4404a8349052206945af85ef05d209940f140958036083c03985b10da216ac215845f0aee02548408e2707021f4472a83ee812b117c2bb80730b5643ac00d85b10d961b4c215820f206e2d7c04a89d50c9602bc258815f01ce39541c990a107ea133c437849082bf10ac7de8ee90f721242076c8510d320692057c01b00e61b4c22f85770b5643ac3659037012a275432585b10856083c05780e1034a3ef4774835509620fd492a8490815f006c03986d308be15dc2d590eb0d9640dc04a89d50c962d7c36885b1088203b472c8e0902ee04e42588af909ce0ff424980e5165e47f46c040a59016369204ac57700e616ac22f85ef16be43ac00d85b10d961b4c215903704860dfc117884920120b2c32584b7015e0fd424884d7029a3db2039c0730882006c22f8577012a099c307861302be0a8414c80a5068e22240be85dd06f20a4480486430956224c54f417d8aee0254309801b02be029419a83470532169c133842b041e117c0708fbd0269029604a860f0036083c0be80a483230c5450240a5812a057c00d82990b4e184c133842b041e117c2bb80e11f7a3ba444680a51126156c2f0819123f247b20c8c33b02ce05747b683870595029600d820f012a184c0af857708be099c14c80e10b4e3ba4446814506ba05cc0bb80a506fa09820afc0950b4e184c30782670036083c22f8577034a057c17480e11c4e05141af40e19caa039c0f18dc3037217ca04ac0730856006c107845f0aee) (ReplayFast.packedGroup 6 0x12400d807d2002152401085810132006404785ad0e82030e2a48043230a392c0d281ab05d203840738e552035023e80083c5011e1904351897f0ac20c2a05dc2a1084227fa03ec07d1f56006c2c08049013201f405d84630aee184c105823102a501f6024801b00fa02bc2c080490036026400c802100fa02ec01d80c301e6075c09385ad0d960d3c1a48339052206ac1888023086204d2093c2e90306083c9658e4306f2049c2f541838aee09847c2834911da0ed2079c0c30092006c2c080990032008403e80bb1b3603cc2d68255034a0d2417c81a881e70b640c140c38092006c2c080990032008403e80bb0a621694079811d01860ba406386cb0769030e2c080490036026400c85a5004203cc840807d0a6204742d980bb0076041c06180751c5217242f5407d8e8e01f20bec20f09e9049e1238e6a81770a8405d40e185720b240f140bb9b1e328c6cd8d4b05c2182423980a3805a2e0203ec01b024d0086115804900360b740d885810092006c04c8019004201f46cd80a305f23eac72c82a1084239545808af121021c1c58140a380fa3eac2c080490036026400c86cb0da606c403e84630042396405185770842039c72a908101c20b5415c82ef214202ec2d584e3013e388491c830e8177006c21085810092026400c86d31cb215dc2f48e6b07d2191c166407d8362012400d807d015f0be416d407d8b02012400d8099003205f42bb8021030a0cf41aa829f036202ec2d5826d03ae077c01d80a31b3602bc08b81e50862177c91c828307fa01f40e142839eb204d20f2c11702da39bc6e884ff0be605446e140af8b02012400d80990032008472c80af0eca05ca0bec5810092006c04c80190d961b4c2bb8021036202ec2d5826d0076028c85081ab004605f43c28117050610c43f183fd0986133c03e81e4850715dc024801b0b02026400c8021036202ec2d5826d014600ec0d58181089e070a0bec01b0aee01242c08099003200840d880bb0b5609b401d80a3035614b472c85c5036e366c5008a3702fa28645318db50a4a20d42a8426d9cb2072415084211caa42045258a35149e1c1c6ca8d79194e33bc6ac8031165102ee0d8802101461604024801b013200642bb8f85017600ec0eb826104da19bc36c86410d4615842f4426d8042012400d8581013200640d880bb1cb21b2c4f48d9b022e03943b2816c84c33e142bb81ab0a5a0c9a05dce591caa420405d41b184162fac00d802103ba049e150804904910086024801b004239d41fe91851b1e0f9c6924021803616040248099003206c42d680a3024e08dc010425587fa39e2010c2a10842279c0108a3484a72d7c2f48561048f18d432086d8836308ac0d8423d8076214470f901105e601d2115c5810092006c04c801903831ad473a83fd1f2e124c27d8d8e8363049c2c08049003602642bb81b108c643ac2c18d8f1946366c6b98d4b0c12111c0fb8a8e8363049c051801b0092094c16e81828353363c6b984471ddd060e01d85771f0a3ef4774910d03820c9a093c613041609f208ecc11221608f2063c26122d1028e00d85810092026400c85a5014616c406385491b1e366c6b98d4b19d60b8401a81b103ee2f62063c57708c6138c17d8f32817703946cd40a38b02012400d80990032028c2d985a522d5028e024801b0a92091a04cc037184901f66088fb317a100864ff82511a9500660108fab0aee026430780bb0b72109c03e88ed21d6008401d80190036031c0c180a2818f15dc307820b0b72109c47687b30e6e1cc4875803b041e0ec408b8f15023a062443282eb09ce031c145411d8e8606a40e0817f064d01f60108fab0092006c00c820f0132183c2bb80bb0b723594213802100fa04743758fd0823b02643078577017616e4220801b00320084213804903e6082c1078d6500fa0ff4875803b023a0db40c7822b024d01f6307857704aa1bac3a8874d0bde137c1bd807d031e0db212ac20b0c1e15dc875803b041e04741b6818f15d1079686e902a824f1d542898d8f1ae6111c74440f385820de41ba860a8177026400c8021032602ec01d860f073e0ec42908117154a3d2205dc049003600641078d65033a0264307858101760db46d987510e9a136c01340bb8132183c2c880190326008401d83fd00f201f4574805300a222dc37584df0e99008600c820f04160264307801b009215dc07981931caa063c2dc8427024e02ec6b282f100421d32079c019041e082c0f980990c1e15dc07981e50b72109c22088ed04aa15dc30785b9084e23b487583b11095095600d8421054201242bb811d144a35cc1418d8f194630b4675844706c62f820f2c01b0542006410780490a6215240ce8d650842293450b8d73065a3ff2079c04900360264307801904160a8407985770b7211040f24253854207962108a3513ce292412b8d4a81e7006c1508019041e01242c08549033a10846b28027004336cc1b640198132183c00d85770b7643f45e790eb0276008407982530032079437391690a8e160c1d8826d1e2a38dc055847c8033094c04c860f0b7643f42bb8bcf21d6006c09d81e50dce45a407982610a623adc5a48049003218fc12a875509863f1c172425584c209542648129092109b68b7830c84a7026430785bb21fa15dc5e790eb003604ec0f286e722d203cc130803b04a6)) (q (ReplayFast.packedGroup 6 0xb6c01780e781023692062c1f30189038e30485fd1aad035601d90111eed031605280bb85b602ec0408672817735a40408d6480bb009c06b85bb0a92017406280bb005e00642c08d9b1fe207ac6d38cf7043a3602062c5bb0a9245ac706807b84920204237405d8b76151c00c92011ca20ad4159811900ba00642dd85471ca20acc37a82b52402214409485490a62160405d823f0076068c00f807b09aa136c06a81950a2e06444168d3c80bb090413a402795ee006406b802700ba03140f9820b247e0e240718d591b4a36b467e8cb3088e180402381ac81c7040c0918e0b02c606143cf40c58032035c013805d179e16ec2988549018a18ec446801d01c6072454680e7178a31246118153175d039e91f810302d2058c09740e385720b141da82c90032090413b40c58b7615045e7802701ae00640628e05073a03aa062c01901ae009c02e923f018a25fc3c080a71ab234f409180e301fa04aa062c027075a0e7480485bb0a8e035c06281a1031a0da471b40c5804e0eb41ce90090b7615042a48531179e006406b805d247e04a413b90a51c66224c1fb84b507fa06fc01f8103023d01764288aa90c6a151c2dd8121041601744bf8e050abe40440834027804e1a04341828d18bd009e57b802680bf0c1421a405d80ba04840d78699082e18d46dc918880bb00ec0c981ba804f031410581f301ae04740c9818f1caa039c090802700ba00bc1b683051dbe1ac44478fcf109d009e00c820b1caa1bd40c981210b023a4c05281bd00be224c013411d818a082c00c823b01ae0474092802f1ab236946d68cfd0c02086c5084125824200642c08851202204940528027025b1bd437782b30c663942013c12d004d02961518e74804f2144052802709c205d41678176825b145c0964125898a136c1fa4121884e4b6a08ec0c5041600640f980d70b0214c40c585b50a92168c0ce819f023a0174017836d014a40e4013812106fa465409c82d31b0d0486182843507d60da4427411d818a06742a385490a62035c00c85811ca20bcc15b82b30dea223c08e80a5023f0aec08f411d823a0b3c3cf8aee823b05d426884db03a2009c35e88b2818b03142dd854701ae048408e8699032e00bc092411d8b76035c06281210a8e15045e78019026200bc1229039023904c606280191ab208ec053411d9ca2070415a8aec818b16ec2a385410a922f3c06b801922d603140ed8699032e03ac161811d051a385c13c411d8b7614c475b8d6f014a1304563837d1e86047a062c5bb0a8e3adc06b801904ea46fc06282b306f639441468d6f0982171c15240c5803216ec13a91bf22d6151c2a4853101ae04c414680a5018a057c2a087de818b04e408f803f018a3cfc120410787f613241fb40d781ae041c10785bb0a9214c42c08159017604740f58c15177638fc5f6410782c20e6410780d702b202ec083921b007616ec0c38536824705a4091410782c20e8c10780d702b202ec1cc810700763d220b0c20f01ae056405d85bb0a8e1524298801902c21a640cb835b06c240e40a4828d0b0206520b0c20f01ae056405d85bb0a8e1524298858102c20acc7288423005e06520b0c20f01ae056405d85bb0a9214c400c85810dea0584146811710fe065618181eb108505861078159017600ec2dd85471ca246bc00f8f76817716ec00c91870a8e15247068421017629345248161146a2aa491f826524f202046d141618e2e06520acc20f0b7600642a385490a620e9c0b08159032e158a0acc6f5074e45ac94b8159051a057a0acc3a70ff604c69408e5081af035c10785bb0a922f3c58d888d00aa0ff434182c9058a151c2a0801902b2038411f8131038105663418681252e0e9c1468be51f66308a06bc20f0b76151c2a08bcf003205647f381990476035c1d18399201206c409840d78332035a0d8cdb9164a10da0ccc159041e16ec2a38fe70a822f3c00c83a702c203ac29787fb03420a64852824120120fec2478f3e82b300641078bcf0b7606640ac839904760e8c804923f0a8e150475b81311b7210dc1fd848f036104c600c923f041e16ec2a38aa91d6e029c6ac812302c605a4098813301fa04a20acc19901af083c2dd85470a8215245e7801901ae0b04159855f1ca208ec0ac86c51ca9056629881c11f2644fc1ad8bc1027206840dd802f02b1035e10785bb0a8e15042a48531179e006437a823b038236e434c819706c204e40a486c501ad07060538d59051a145c728812d056a131426d85448333083c1d3819902c30e9c2dd816104ea065c17e835a82c30e9c1bd81608333083c2dd85470a823adc5e7801901d607043fd40eb830e076c6dc80db033203ac71941c18dea090485282b51c6612c40d8d08b0c95040e0d8810314ee1c1453d41b194d6299c3818a64835310c496f41a5827a0ffa0c2c14304c5005e00b82ea820b1a0c0824183a4be12a20a9c405160d030e15e80c2826b414c2c141278a8215e2079c67d0a6903c637c881681870b1c5ee4099888e11546744049849a283200dd10f224a134400d402181e21d0c8878135026e057400dd1a50e421c2452040198b02012400d809900320704024801b0042160404c80190da21ad46b28d8f1ae6023e01a851500fb05041d0402180421604024801b0132006403e84412002023c231847b078a16b47d580c2811f) (q (ReplayFast.packedGroup 6 0x35600c80bb0041032e0338d7a80ff15cc10b86891741019e033808f08a602e403f40a7882e495a033c0d5014e006404786e308a614642fe80db019634f4047805d0df2006403386f5237e055471c8c8880cf17f428c86e316d6038c07087c3022e136c26784c315122dcc5b1806716c9038e2fe85190dc62dac0bd81410f522aec403916504d611aa065c08f0bfa1b8c37c80190416032a06fc6f5237e055471c40db8df200b42388a1b100620243b9880d010a07cc0658d3d065e0c8c39240d5814e006437c805d011e1b8c22985190bfa035406d80d71905036e2298f790416323c2b981fb02f6240c81a40d5805a11c450d88030ee602140f980cb028234f2065ca7b247e46fc13c40a7841e032c04785fd0b0200dc371805d0df2006406a80db01be052405340df876e037c07087c307fa11ac32a880081bf037c63840e18f860ff48ae40df8a324ab206dcf79174602ea06ac20f002600d42fe851908a61b8c37c8019080a493483590a91436202440285310cba04e4423880d0eda16ec7c28f81227e1ad45b58b610e46130c04f867916ca084c242827f0bad032e107808f0bfa14642c0803708a61b8c02e86f90032032c06a80d79ef2350a06acc83172a02ea065c02d143604e4053408f811e01ea055c0ab22d1023e047805d0032032c223851901ae1464223860901a9035e3048d6107160804238880310121dcc3d88ebd1e72097c64e87291a41032e00c805d011e146422386090196035601a8b8108e1032e23888030ee602046bb846100b6083c6108581006e459c690829f1faa327408a8ebf22de3a72047c08f00f502ee37e822d045208341d3827d0556036c04b80571f0a2f3c21b86cb0835023e02e80bb011d031e2028e88811f00646c280c71a7a1af404740c79ef2111c28c80c7192a3c9471140c7880a02047448a2b03f6359a05dc05d109200640528d570a3200640098f790b020aac6ee8cb101963662052c0191b09017605280bb00ba031c37c92a1176e006a063c6f90b0207d400d405d8df2017205dc0a50df20064622801a81731a2440140a7a27e29ea052c6f90b0200dc00d407d8c8a3af203dc0191b4501d635e807c80cb146c328405d9092006a015c1410d7a3ffa010c0e30042353a013c49b1a61006e013802b003600ec2148f2900b9009e00d8075004e01ec00c8e4f014a49ac03287850172048c7174065803200ac2a48065004e16cc03a801b00763ca405384650846204a05cc10b00763bc203ac01b004e01d406381df00f600ec01580190852045c7948065014a49ac72580b901aa0ed41bb80d703e6071c05d40d7a0ea04ca06ac01b004e01ec1838e34817305a41a78e5b076a22bc05c40c7807600647948465046e05f406a4075805600642a4806500ea029e0528197004e16c400d807b0076006472781171e521194409847b060e0d3c1cc80c70d0e29dc50e89ad14b6047c06f878c80eb006401385b3003601ec01d8e4f014a392c0d1801f00ea05ac08140a5804e006c03d80191c9e039203dc07b1cb208f203dc03b0b66480408d8e1e80cb038c6bd8da319e24a846a74049806a3e62010c5ff1b45006e01580270042019410785b3230a006411d8e4f00f6035c07286631cb2387c42886d900920464354801b1a790196010802b003208ec0138e4f00ca15242208f97014a1d2433684a102063f946ac80e1014d0196010802b003208ec0138e4f00f6019406bc6d724d6040c0b4816323ad01960728e591c3e21440a382b301ae34f43ec8308804300ac00c80271c9e01940f9820f0b66008473a80a50e92040c20780e6804308ec727807b00421b5c725926b024a2172010c0e50cc6396436c80490d521a9c0108d3c80cb00ac00c823b004e393c0328f97014a1d245a481031ab2029c0708f7480cb00ac00c80271c9e0194298907501da01ec072810324d6041a03dc23b1ab201ec6d240ed8cc603b2032c23b1c9e413c03286d71c9649ac08e81258206038c0b4816302d6071c53b8a1d1392276c4d680dd0f19019611d8065023b01ec6ac40658476393c07280e31cb2387c50889f1028e046412e8447135a00d48358065191103ae0a281328057082c00c80271c9e00ac7cb80a50e922d243528f67074e02bc6d28027005639d47cb849307fa1ad427d40af8a2e1f5a015c129015e082c013812500561edc08e402b841600ac720863b023a0e741d680ea824b082c0924129815e082c1d38125a2d604761c68da4815f082c00c80271c9e02bc93586d7024a41d408e4125804e02bc36b83a724d600647278e4102471a9c08e411f9396272438189ce823b040c083c169033502be00c80271c9e082c05780e481af043c43f40af9cb2345c70f407b80f602bc91640bb9ad202046ad8d67043a335a057c60100f7314c6818d8d18c21a4465c40499eba01ec7c6804880f728ec1258a1080bb35646cd808119ee38fc6c040278032017491f802701ae02ec03d87490206039a03dc0d7004e017403d80bb015e006491f808101ce35a409181411c1502ee55480a50a8e16ec0f980ba80f7006402e923f004e082c2dd8547155201ea075c1dd04d101ee03d80e6818b02046cd407b841616ec2a480c503ba3d3c1fe807a818b0a84210829680bb009c06b801900ba03140758549088216e4355828d01cf039c6cd40eb83e6) (ReplayFast.packedGroup 6 0x9c6a0809b003235a401a83b71f32354a013cd7b0a42006404d80191ad23cac08480a70032368c00983df00c6080401a80890eee1ea43b8877d076e30ec6968cf106ca40b47d98395093637a4049856f0816140400385070fda1b042438766802f009c0628016804f058400b81210da214841d580190ea23e4c0a280268243048409fc0811ae504860908d4b0b0207aa090c0191daa160401a81eb024204fc30085151436459c397413f868234a409f8d668243006476a920902fa124c14486391869005e0b08da50a42006400b809b8756051436887511f26009e107835c802f06146b48019002e35fc6b88d1b077200cc7cc40178a42045c00c8027029e013c76081750136062c6a781091ad210c4100888505a6124c29881211f0a1cf42f884e7002e04da0c5c3fd0f85009e0848d691a9e08046c785870ee21df40c5888508da36c4013418b868236c46784187829214ca0c2cc3d02fb2dfc0a18521022e0efa0b0c02302c235520b1c2591a8504b62b6812d218d0586011818502c605840be9177081e0f1c6ac83ab0a420c1c424851507be35645328a3714860a9c3e987ef081200b4685905d027a21b40b8417d8046356429081610756058c0b5851502fa350a0c2c163004605a20c0c51502fb4ab4685416b821e05240bb4161804605820b4c0811a9505860b08d4e82c7008c6a741619a7a057e0ff81598a2a03aa047c7b1108e1df404741479bb2304208ecafb19b9039e12c8c688047008c073811d1b0504c60008de8823b04c4073815904b202040af8c3f0a2a051c08e8d6a82bf33b46188c330d2232920acc13101ce042c0a9c515255a3cac69a413181ce3682097c24d004904a627684eb0912093a073c12901cd04ae5d890451005039e0118d7b04b2039a056c14302dd008e056812b0046042e0408d9681f30d3c09740ad815a008c0958c3f0822015407c909918a236ac22f8ecb1d62155c32c8521096212d4752817102161ad46b591ab02820dba07cc515088e11c48b3880310021dcc3fe91ab1ad6018c08b80f922ee34ea07cc52107562d2c542879101f20b5c28887630faa423a056c023025602b46b58131028f111c6578cf9235604ce0238756826304ac01180ad026230fc6ec8d6b088e04cc84c8dab195e08040a0802d07423a1c35a83fd225e196425a92c48267111c23888030ee646ac6b540ad8262008c0958c3f015a04766d584470756047484c8c51195e33e401680470cd60ff432c81450a4204967df88a902e504766d5852114c902b66ec8023025630fc09290991b5604740568d34823b0eac1f383fd0a420472092c023088e04c423888010ffa202442387b110061e942078fd30a9e42cc89784ad060e0494287850d042607dc1b8825b235a42343e7887b0dca1a847e141318a2a008a096c0050d1904ae01181298c0e228c22385150b41049689791991bed048e78c85da823b39f408e411b8a2a2992011c0231b4102b622f840f0a420f5c252810f0cb210b427688530d2e02b2076d09b19e63e7c0a0813d1ad6088469740e183ee4672011c02301c236946548ef50ee2405c65491f71dea1ddc3d48779107a08142b680ed1ad21b0c0a085010b32124c298840f1d2d03b6290840f187a30e41d5817101da046a08fc56d1bf2002c78b411b96ae33c2085ceb302e103860118ca90216363c77a87770f521de441e840f01c2046c6b4411d81da05c2070c14101c1046e8bb8d2d027a05144e4410b86ce3bd2076d12f22b212c47594023804647dc61e813501cd03ae0a0869a81cf03946784023822e107401e810b0926128c25280ed1856046c0dd80230c92075c0ef854303023aec213842b015a035410882a5035503560a882fd01d5008e0fc803d023606ec02a841d022e426c0858493094a03b424f84a301aa3aec2138ea31d62433c0de805507ea12d40ef802301cd03561ef841d1856127c01e8063078e0f4c0cb819315ce2bfc7ab840701aa1fc4294886707f243c425f8b128237426c08ccd8f1b1633c2076c5130a4203b2085c03d1e523a542988d8f0772113482640238a422c6c32580230159041e0728cc081db435469940e799ee039622a8afa80473a943748752802f008c00b40e3893a1d9a070c59b217614c494d40d59e6a19c413840cb874a0e6c04a408f840a17ec2b4821b08ae20fc52f8de903c236c404991ad0baa06cc2aa804b06e20aba03fc6dd1c22152c1ee407b811e0064065802100f61b8c03f40cb80f61b8c00c86f901aa393c28b8a6a80f7032c03d407f8a2e01fa06ac20b063e0122065c0490a3203540658019004101fe37c807e81b7030c04b40cb8092032c28c80d58e922992065c049003217f462b8570811f1d24024407f96d648fc727812d0e29019e1db85ff08a60aa2024c08f009217fc03f405d8d122102024c06701aa35041db808f006a01247cc8d688093019c06580d50a2e0124047805d1a82352422986e30ae648dc82887db103a210428685111c7a175c1f0814b042614ec41387bd0142026c68484930a62007400a810f0f4e3e1206ac0cb0092019c04786e300ba1be400c8f791af60edc06a8d69084238345b08f93247e393c5a340d588a61bf410985730529032e024808f0dc6017402d84610a2e15cc2b5404980ce012402e884900ce30f406a40499ad2032c1db8049011d))))) (q (q (q (ReplayFast.packedGroup 6 0x1450d40a580a203840528a2b01d9017e76f86b100bd0436850888c814b0434052410b973e3d0a052c10b01da02942078120814b03b42078e75014a35aa090ce7519f1042e086810a823b142c286410b81da103c73a810b1f0e33e2085c77f0ee642b48bb8d3481db042c0764119874e053c42292fd20e2303c00e91f88217042c086c515005a4322085c10b0102043440187731e5a42b40a08d13230a35aa086c081005a483c6cd8d650a2a3e64290889a82170e9c0a78145108a05cc2698f97021503b6040804101da02043b8877d1f0e33aa076d0ad1a490386070903301d7020457a40e180a203840768119005a112c28a80eb1ada45dc10481451a6e04f493d9167021a1aec2498dad0d6a163c29084f8823302046d48e75081e3662076c02d08ce00640408047109204746cb84670032103c28a81191ad62bac0a0807517b21aec6d585f50d6a03b208cc467003245dc08c8d35029604f4090411d805a011c22588490262047429085150ada431c44d8fd8823b020408e41318896103c0988617076614840b886b5081e117c021856d03fe431c4358779042620f42cc85311d2e0f6424f842d0bde17b42ab810482631454075844b03fe431c33a87711ade1df48078118823b04d46cd411b820e1b2436785431e6a2e7c7b984b12199046622f840f1636051408385430a962e7c41c874522ad041e207804306fe0f6404a842b01a9038602880e1020e33ea075c20701d50456104929e820f02040838cea821b146c35c83a0820f00b4424840f020e010466141078a2a111c09e91670d7615742fa86b519fa03b61d987e881c3119c67d801919f1037e3be842e8177361400c8d82814b05048dd40538a4205aa028c051109202ec64c80df014a35740a08052814b02046b980a50b8a02040a380e10416118402d8ddd1d1642541d681db021a0a746fd82f50f563f4a05dc0510176037c64c8a9300a7014c79640e1805a360c8d08d5c81bf119c6c28d5d00322bac0ac8d82814b02040524051a172014205dca2b027d014e3b8877d0175014654d884900a2014a052ca2b029e3b0c6bb4053828a082468e8447215a1dc46c1856d03fe231c3df4051814a11240288a9b00a642b43b8877d193202ee7c38ce0814b119c0524053997a46ec63a4051810208240a380bb0bea18740838ddd05320dfc2d2852e807b412c3b891b4802f01bc01e8f2900de005c0538267083a045c2908c2b007a1ccc3f1805300a23b140a881cf025101be0378d4f01022bdc6a540d78892334a037c0d710b601bc09f80d710b6035c03791e70102165a06bc06f01ae005c2fa80df01da339422480e10a7232f2076c0df01ae03b2083c0811a3246a46bc40ed804e361206fc06f01ae005c2fa80df01c232f45bd90ac81c302047958cdc81bf035c00c806f1b062bdc225811c810b0814047808481af005c2fa806f01be041c00c80ed01c200ec0dd81c903ee035a083c06f0102041c57b8cea820f005c037803b0bea3ca422580350f320612076ccfb1986112429c40e181024a846cc40df81be005c0c380a681bf01bc00b85f505f22dec882406f802e01bc37c80a78c560064314408f8ef2023c3b8406f802e099c08b806f0032029c6c08c1501c2013c06f40e18032046a06fc03b022a3ddc0eb8e9d207638e2053c06f0032005c3148521014e045c00b81f70bea44143bc87b123ce49c427b81c904be0e2457e40a780de006400b85f5014e00ec0dd81c903ee441406b8771246e33d206bd10501c21de2053ccf1003238fc9508d9280df01bc12c8d7a80df2bdc0538119026233ca00bc06f00f6005a05bc2011df2021a037c0b700de355205bc0b71eca005c06b806f016e182484d808119da112c28d91670aa6349a06bc06f1b2201bc07680b680df01bc05b803d002e426c06b8f290102180c665851b0896459c2a98d0681af353c037c0b701ae005c0fc841d00dd035e00b80b7213610742a981f901ae041a037c44700dd035e0be8f3909261de48b0883d0a623d6a05bc0df1aaa037c0c580b7002e180c37c818d01ae33220c6c1170896220c23888030ee607fc79c8087050a34120c5c0df016e195c01a8017026b180c28c81ff17b1037e06f80b7002e182401d8135010235d420b81bb0f860724223851919c611c440480e18f62038209ac0df016e005c2de860903ee04d20c2d13b1f6104d601a838e81bf045c05b80810316061418380170c12063406f84170f862f0c01985d11979037e37c8c1119ba04d406f8c291aed063600480b6823b020408e418b816e005c01a8bc2830b005c37c86db016e1ae43048a7882fb04f435c90c11e7102de6a7817d016e0e5c67940b782fa061410280170c0a088408b8017028a33c412c8d1b016e21120c2cd690406005c6b486f90ce505f60728da0816f1ae40be834d1c962a0c54e80b715cd05f65438b15157202dc1a28b42826338fc6c841218896401208dccdf004e35fa062c14502e5029e6be8d711b16337a04dc6011b09009e10d84570ae607dc344886b0efe04c200bc1610852009c00b841702c2356400c92570032361c6d692a119f9009e0b080170136350c0138f2b0301026e0b085210032026c0b08017004e148400b81610032029c6c286010235029e00c8f2b014e00d430084490f3e145450d40a7a52634da013c5210032) (ReplayFast.packedGroup 6 0x4320e3c4ef09e245a483a41c3815232145c481e71a790216042803318e903b622b80ec80ff010c03f4119a4fe04620d4c4390351066e0cd92ba81870ad406141c18336420a0dfcb1f003106f60cd84e283771bc400c41b3961200620d8cdd5003106be30880188247050c09141ad885611e206acb9f01a906ae1128502834b2ce43b8877d0f7e173c74d408599062e3c5c980851935068e07a814b005a41ba0d0c16d001a054a0cfc135001a05ba0cdc43f0031042622d8018800b00140844199800a3d8a0cbc005173506560028da28323001461d418f800a2e720c6c0051881062e0028d68830f00145dc4185800a34b20c1c005189106060028c4682df00146d0416d800a32aa0b4c0051b21058e0028d2e82bf00146a84159800a101a0a9c005192d051e0028d7c827f00146c04135800a35ea098c00519bd04ae0028c7881ff001469940fd800a2f5207bc0051a1103ae0028d4e81cf001465440df800a369205ec005187902e60028ca0815700146c740a3800a352204dc005190d02060028cc080df001467a4065800a33c202ac005176900de0028ce8804700146794009999a001601b8467013600640028023001233ea011c0b90136119c00c800500aa008c0278f790102352c20b84611c1e1a7c0c04023806e008c0028ccf24fa3f7a02ac00500aa3de405e405581be00de23380050146001401b8055082e376c0324037810200dc002803b0896119c04d8019004635dc6a69031006a077410580ab1eee367c774851b221100de073809b0046119c002806f0416077405580810076160401b926d1e520ff47bb80eb182243dc0228f1b100226c413940e7806a026c0118467000a01bc10581dd0156020401d844b24da3ca41fe8f7701d61e7483540ab8c3a419a04dc0ab000a119c947806500da026c0a9913c8157026c0118d828137026c011800508ce0034037409b8156026a06fc02319c1026e011800508ce026c7bc81628137008c670844b15f60014233801701361da400240bd8046350a04dc169001a026a055c00508ce028e12180168137008c09f40718d6a03fa032c467002e0012011c467000a005c4e0800480133de400b40058a2a111c0048005004604ac86c405d8ada3d52028c62f05a203da011c0810046328c04080231b2e119c00c8081004636640288e7507fa02aa028c023001200140408467003235dc224860104860a843e0858c80470174028802325c6002400284670032319c0138c9c80bb008c6574051804632bc23380190012001405e8467003200240028c9d00ba01c2011c051004600240028cf9089604c406f926280a34b8c028402380a2103c0518fd301360024002824308ce019439f802280cb04c428d80e7005a111c03282f681cf34d422391668147026c004800508ce090c3138161088e04c428d80a308e103463b98fd4817b090c068409b80120014121805108ce00640684051801200141218051013623d4671821506d63af204dc467001200141218051003208ec12e888b013611247ed409b848609746728047220600b43f54051801201446c1407188921804038882880a3002423380191b0a01440048005015611241fe809b1fa502ae00480ab0009026e2a7802d15b9014623380190012026c002400981ce014400480fd017a32ba073c0fd017a119c07380508263090c23385f50c12008a073c24301cd04b604e80150b5101c61fe80711fa503f62338019017a32c402880b98a2a02e495a40bd817a07dc018840524b902ae224882880a302ac05e8050815704c409680bd000a119c4248147026a08345158145074e0f1c01a80d7014a14540558cb1071a040407e4147803204d2055c10f17464a5c149858b0d9602aa098c005017a04b40988135801a32ba098c005017a04b409a83c70f5e119c00280bd003232c401a8130826b01b401a8b27034a28ac2338019026a04c4639902f192104d693a90b482630edc7cc412d817a3222063c62702c102f605e812d1ab2145c0028131088e00c420283c7076e119c06391291006200440287dd0efa1db41e787f50b12194c5fc8bf7215d04c600280bd08ce04b46ac83c7003218a4024412d825a00142028fb3017a342c029c3ab00a504b605e8d3d000a10140a0882e81d717f46cd40bd800a101405e903300d902f6096800501d6112428a80bd225104b690680048123489c04840fd889217f450d40e183fe3ab206bcf93227e1b441ae40a58da204c2002c005191200140b480a5000a350a069c143021e3d0c158816f02da10c429080fd1de2034c00a882a814b28ac05240d1881e495a052c005014a119c00c8d55025a119c2fa860302c1029605280d70a2a119c068862708e2228c40187f50ada355206bc44b01ad029623384470a2a39d42a48f9707fa124c8308b2f100620043b98b0b02823af469e81f30796038468780ed19750016052800500a104c630e926e80a30204651400580a20294515800482431b541808358800b0014098812118d232bc5d181450ada07fc104842518f6040485688c71e2e1dc2096d16310061dcc0964131992604840af8cae8243119c00c8cb0821b213427240e183060a7c2a4810c800b14540709177081e39d40808005195d03b63be8225236e1d6a070c041089203842fc90db0a7231ca070d2e3195d00162fc844920fa)) (q (ReplayFast.packedGroup 6 0x153c2ec8509166213f496c81b48017012c05982ad0016021420c808e80170ab402580d108323262003c2ad07fa012c01980d1027a038c0478c8b174a2e9c04187710eea1df43c48db11bd2056400587ed0fe61e5c78b8365000e15bc06c408f8166012c04281ff016a15a422b813d0066022474c87790eea14c4423878907aa174c2499203011e3222071c3fd01a2025400180d581aa323206cc49701c50356019811f2291034694c80b9195e04f402585690a3e32cc64c8ec7087a20448a691df194502e60018cb0812b000c65a404b811602e4025800d01a201b40b683fd2532126c04a40d18116012c036804b07fa0344069c61f1f69034605c80e6809702e464492a1009502e6091927d2381012e02583c700260ab40ca404b878e004c6584007800e012c05f8de3018102d62fd8c88815310646b140a382822b2a04dc1f7005a114c7ed915500223e8a001c0130006026622d9196812b485c65b405f80be02aa043c9c1002d01f64e4835714f1000e00180170026010400c80950032000c00980410132026c37c816104ce17d40438779107a01f420780a315a2062a051c45f1636196429081450756049203ec02d00f9026e01680a702c2076402640998006039404d409582c6057c0b684550265021e77a90ad01ed01f604c8afb0ada431c79080a28007004c020801900060ff420e840f013201f40b1816d02d200cc09e80470772020c7af87710eea1df43f391df0eda3f2c88f81e90a0e02d486a407d8026000c207841d07fa010405c8243005a07fc2b690c70ef21dcc3af81f1015606442df4061827a1ae47ff4003803205bc00980430486018400c80d108be196458d807d0a420ecc30b80a902e2000c215842d010e0f6c2a58f7b0dba205437385ef0ea61a5c78840879d9e185c1d985210486018424f84a3020a3dec2f78753102a08bc8a8407d81a2004c00c807d000a07fc04387770f523b1c06f407d88be2c6c1218061028a01f408380950a96150c06a40b9817204ac019813d00bd03462b681ff24da02ac0738f211d7902a61d98521081e185c08d817080fb08241d3837f0532152c0908ee280d3124c0218f0280bf11541dc803c804b1e1c0ea401381a20094009845f0826147c0a1805f04ce06b4074405f8a3e043c602841308be2c6c04a82b7111d009600980d1003201a4012818d187e017a012c02500d2034400980d3029607fc03e40698032067a012c019002603440128017032e063c02fc0d302a2053444740259e560682009c0251ae6009400981af1b06017c6c586191a85017e09a8025802606bc2fa802500be18546cb8035009a366a02fc0ab004b004c01285f5035e186430a8e3f1aaa356401a804d8d720382012c013035e067c00b8e0d01d605bc0268451006a0edc102914921de1d74012877104321f9c143911f2196121407987be8027004c60c80131ae601a400c845b0aee147c0dd83fd01b20344087843f0152017c5f880d08153062400c843f0aee073c0df85b90eca0f0a009c0690032147c0dd83fd01a2043c09780a902ee06742c28013194630b489c419d803210fc2bb86d1033607bc2dc417783760ff406881770313006422d843f0aee301409d81d304a616e20bbc1cf029211dc0df4149803210fc2bb81cf037e16e40e88352825f01a409783fd036104be00c845b0aee0522054c069055a0062034c0691ae602a40348189025e326c0168402825f362c054c0a91a8601a605480d1031201a4097826f1b2d04be0978d4b16ae328a08fc11f0ee104be28f845b025e2f8c3b8877d209205dc0a583fd08f210ac7a1412f97e62fbc6448401258616fa034c4211c1a2924055816f01ce03ac0348205025d06260548123855a005a054c08b015235cc091819f0a3e116c23f842d09020ff4068810f189e022c05481cd19320cc475e4123855a067a054c00d00da0ff47da913c8133022c228809880bf06bc2bb90eb007e050c0548c0502463bc47f9805f038e06745cf82b103124a542ac814d21ad048e87581230b8e36cc5af41e58286043c36f862d05fd07561db87fe81a3034400c851f0365052656c87c903e61f6c39c81be81a307946c181e503ce052428f845b08aa07940ea86192362120423f83fd085a034454981cd203e072422a8ebd0a061dc43bb82130f921ea479d8ec71af103461d3814501a205ca0f3c13503cb079469a81e703ca075404581f508aa3554099c133215907d628f806d0c3246c40f5c4011b2d079e0b781e587a20754023800d1bf2342a0bec20502f907560ea8c9903aa32bc07281d5001a32220eac1d5055a04d20eac2ad03a9078630a914683ab075405581e11c7e03aa0f0c08b00da003489e41df8d2e13b20ecc1a301d507560ea81d9195e039464441d9855a07620edc51f229907660ea801701cd07560ea861908263ed20eac76901cd043605481430c3e082c01f81c7024645d40ea810c82773ccc09d81d283af0cfc0ec41a38bea18140b0417788a20ee43df85670f91026e00b809a81c315b4070414981ca350a068c1a302ed01a6018804700d203443b54115829204520e8c019087e06bc2bb81bf06ae16e20e7c01908b606bc2bb81cf041e07020e7cf3302764202048c9db13a2095c4e9407f866e2a32001c47b00fd000622b8225156607fc00180010121043613b827d06ea) (ReplayFast.packedGroup 6 0x17042dd857b0c3e02fc033408d81ce002c04681af087e023c64c861f00ce11742ce80e304ce151c2a0814f173e445c05082c50471019e644806d00ce0362046c0f301cd002e0478c990c361b44113820f17e216ec005808c81e710fc28f91d9010d03b604381bd021215dc0d7843f08d208cc42a813b037e16e410780f681c7117421a4093893631ea01ec205010a024c3f2877b1dea00f2049c0ed010e100404940d5822a035206bc035005a3262068d14d25b212ec1ea40c18866030c84f8619046215fc2be86f30ac217aa05fc43908661e840a7801d014204dc1bd8f94811f021c041c45d232d01be28f91d880a30e8c1f24007a5ca001a01bc19b039e06fa011c0610a3e099c8ec842b0c4500460118855002200248cb80848047003c072801b040a2f9c058810f201a43ba008c2ad001e006c00885fb0115004604382051dea1de4877883d09e648c4045400f8486003c0009298801f00242898ded0a2e020c8cb800d01290026289800908ba0044011861f001e1202011c45d08b6022c156845d010e026c00d40118a2e002422e845b002200dc011403d9e72023201bc00908b2116c22e808b0126006c08682ad010d008e04780d1055a026c071401180564a64007c24300030ff420c80008013005c073802d0222109c22180fd01e6015406b8023006e15b40ff845f00de026c004800d0172103c1eb8081027a3ce401e87790eea1ddc00883bd001e0eec41e875f0f121ea40f68223043e046c27986b70d7e030402880be82371404595859881e7005c07380fd08c202aa00bc0f3002d03f61ef81110a2e110c289811b08ca031c01683b902de07fc01e904b02821dc40c583a702d603f208dc463008d03f679c80fd0231044608880eb0222005c0738109022f026c0ca411588023eca088c51701be03cc073804708c2042421984271062062c01681fb028202243b88195223602aa086d1071de9041e0068024820b0e0c0e940ff8f361bdc1c180a081ef21541238561035103ce7bc804681db02c47d0808481d3191c84440b3827a043c05940e5887a021205dc6050bfe02ea070c60501c100060008fde81c7000463540d9800231b206bc001030d03560008cec81a3000466840b9800204c205ac001197d02ce0008cbc81630004661408180020202037c00100dd02960008cd8812b00046734093800233aa047c00119fd02360008c628117000467d4087800231a2042c00119c1020e0008d0080db0004637406580022eca02ac00100a900de000803680470004011406180022efa004c00100110086010801902de1814075404b93e60944502404780020192015c00119f9009e000856925ca1efc1db8cdc804b000467c401b8002333a009c43f23b1001e40888370b262cac5ae400180020ab4003818502460ab40ee926d022e04540c5814103ca050c904863b0d021a0c39a84cf1ece04440c14003851e02c45cf881a8003000c000801b00964b240238027004a000c01580131a8900ae025804700360094016808b00c201b41fe808d253235ac0158daa80c3006c02592c9008e360a025c047000e021469a404780362c8c02380250026000a023c0250006115c0d58025005a000c02380070626009c4248007009630040fd801b004e000c2e2808b021a34f2025c1fb1a21009e0138002808f41a4041401b804a00b4001801b0316050404180ed0ee1006e00d8003004a42e4003809b01ed006e01280470006001c04582431092021c0a5806100961b8c85c82250ae600048c681630bea006a030c0250006115c2e28007028a3d1408781ab028a0ea40f98060810f000c012845720f61e0c40f829b00960ea43bf87731d7a07cc7af81390b8a001c85c80618332035c052404b800e03fc0208013027d009600380250256000c020815324660182012c087004a00d41db804b0006147c087808f004e32146278f991921023e043810f0a3e02140128035076e000c04792a11916313c7cc8b18811f1164209851f004a000c069907f04ce4a840438025006a0edc02580031f32070a043c085004a012c001800718fa31dc20980d3254231c2012c02525923262042c0010005012e02583290005012e81e8002804b001c63d401388ae15cc0128f868007000c009800300960652030d0b90315012e05c80030096018404390b9010a3af42c381f702822c6469e408582860212043c02d1b12043c01f90b91e6e35842498141218502163b8877d082a41ea030c061087e076a030c0031b3202e422a804b00060184200808b1c7e1f1c6298bfb0aca44e2030c08b1842307c08690b91a8e09746b082010a05012e001801325920652009c0071a6d002e2988ff6800f001c001804b0329001e00390ad0ee21df47e582150016004c06992990096000c0198dad00c236a2009c0130097001c83490ac8027000c6ab400b8832004c2f383fd000e104c6c284571ae60ee409e81a52159001e00582ad000e012c64c4007800e2c8c005405f827a2062005c0e7010e012c09a4007800e002c02580e7026a04f47b2803300bd002e003804b02da021c0a340078096001c00182ad193a1064068800b0006001c15680d48017001c1568094800f002c22b800700960ab428f8c9b087a10640688c8b027a086c85687790ee21ddc423877d0f5236c46f48093194a011470987ad0bea))) (q (q (ReplayFast.packedGroup 6 0x124055803f0032404c04740498092010409a4017802e001c01680b51d5901261e380970092043c01f8f37012e2fc40c583df00323b5400b8007080200c424984a7079a1f6c3f387a3012604e40fd88848127025c2a78127002e0f1c290810f007e37942108c2b01250126039804901bd034e04b81348127009c085400181260002068c0ff0001002600487930001032e54c8000818f038c00040c5978e000205fc0bf000101be037800080db01b4000401380260002061c009018d03060048122817300240ec40b58012068a059c009248d02c600481608043002401040af846a0002054c0ef0001029e0048dc6814b2c7400040a39e0e0002050c7a10001027e9738000813b3f4c000409ba512000204cc00924ae000204bc0010012096204acdd90001023e00490c50001023604b8000811737040004089a12a0002043d09f0001021611980008107027c00040818012189202cc059000101fe231800080eb00246aa40738012029a035c0091a1501a600483b480cf00246a14065801203aa030c0090421016e0048d4a80af00240f1404f809e000202ac0a10001014e04e8000808f0554000404588c20002021c45d000100f602d8000806b020c000401b800201640dc8482801b00041c2810501410026004800d01be00040068009003606dc7bc8007005a01d40c5402b90e6000200dc001001a02f408c40118c1a05ba004c001001a004430e814f076614840b980930272062c004816e8023000400d8011048600344248f79029e28ac1d9852102e64bf47068e7d02ea050c838822d04f207cc105814717ce058a00dc0010022090c00688491ef2001c0a78a2b076614840b992fd1c1a39f40ba8093027203d4838818b045a303c0fe827b008a072401a4011802200041218849029e0ecc29092fd1cfa05d4838822d04f209ec05080430326109c1ee84d707b10046000801107523d2a008c00d0316001400880098002185c2fa814f076614840ba8001029e003400092fd048621247bc8007005a457c5658181001239dc83840118c3a05bc006c51f0002302400d8011001a3072008c00108ba00ac0618023002200f200dc00100461174015801b0022030c628803d859600040a7851f10e100de5158000806b00b40d3806a8057000402b81570139009e0a780008037187c00d4025867203e200dc0d900010046000845d045a4272007c9ad134e095c4d24001808e0044012800f0116116c7898011004a003c04581af008e10fc000802b004e4b24042801b0cfe029428f810f08d206ec01b814907fa11da007c0470b8a003a008c00100561ae401380472592021401a801101c2006a008c027008e4b24006808480030044023851d004a06cc30d8f0b000100462c08011020e011c01392c90109004602382ad008e000430a9147007a011c0008615004e4b2406b83fd0022014c1d5863f0665014e05180a4807b00f40298026807b00f40138047259216047679085021e000428e821100aa384436e866f1e090156023861508b615fc37381d70ea500f62c080270d261b747bd86a70b8d009e02a8085008e009c1568006804f01540138061008e147c0d980b1020e018c00d803d01a901860238413004e015403080850162126c28f81bb21aa009428b805f00561ad4361861502e2032c0524055804e02640234027808e003e15680008017103c2ad807320e2077a000c08b000215a4003802d08a6002c77a82050bf63ab43bc87710ef61afc35b883d108e40b40ea85950ba60ef41dd85310ff2015405480648017001c04580010016003c0138085215a4b24058402781723cb409e8141010245dc0c5400f8016006c023800f0ee2114c013841300ce025428e862101ca384a033c7770f521dc43fe8779101a114c76385f70a2e1b8c14d80b30239003e3b892e52592003c05a8459232d003e20c87770f5201a409e800f09f9002e006801a8003009402380070116026c00d800101a5001e043800701ce0224005845d011a37f40a78143025a4b9a005c08900ce039c003800b0d0e18ec3418ba91bb22e242b68b9723be20dc7aa8baf0a46053c0e5814302e601fc561408981ce023c03380e700160edc0448c7d1e722f9c869877107fa144c28b875b090232dc30a8cb48113039c01a80670ada0404044877123be328c02d87a08127053c062408f811e3262046c45d03961e840a791f080db1854011845b00de10b41199147213e43ac1fe8097110a04e47df4067800e002c0ff82de800f002c65780e7000e019c8f1806c80cf021c0738007232601b484a843d01f610340688a8a800f001c04380e700ce32c2003c06d1946039c20c80e7087a021c6f380070c4232ca036c00d1931019e22e82310142464c30c800d193210f442a8385018217ba005c0e7010e117407682271e26023c64c800b1912019c33f8c9280cf00d41db8d6f1f3232e2005c0e701da023436986b501ce002c0478c99087e393c03680af0486019c06c85a517160a4c1fe803501261f8206cc43f00dd02be0058c890c3e3fb41d386990a3e02ba036c20f01ce002c0368bad175e117406c8c890c3e0aac7e480da81b3039c005806d1972023421f80d90b4a01ba06cc0e70016083c0478c9908a60edc10b81f70ae648dc7a6877102f23ce49548c80811b083c073800b011e326421f808d037e) (ReplayFast.packedGroup 5 0xa440818475018e40442cf806a8027391400986da803b00745208a3f0dfe28da00ec01d15021c64535401d8e021c34534400781b200e4003401780a600740124011800a008c01a80430df200c4033801114121a0c713808f001a021c04f843f2102281c07883a306b627f417182e70e26012a008c6e1008e147c002c6f900e601ec00880b9027a001428b80170502018c0a289b4802f04f401983a08023019435c82050ada005a007c027005d001637c802d004201040028061005a025c01080650bea004430280bb00fe021461f818d010e027c05283a3001d00be3e2802e805b00140608065005a04f405c860500990016028820f0009014610781f301824acc3bb87a902f6062a020c073139100860f980c102724acc3bb87a9004205ec107818a8043008409c80c103e60d0c75e40218df20a04039834b01a604e40078020805f022c013843100a5003e00786b506ae01f44de8aef0e3a035c4e5400f805e019437c84db09a2014455883510082003a028d2011d2d00860108a3b00fa1c64532400f80ca05740b384db09a23a5c9008a55001e024406e878f1439011e5008a090e0a1c3437f8a0513fa1b5c503400b8016011c0574031818202d428f805d004600d4021806d007a02540448413019602a48d884b5013600c410981c51b5e17d403c90710106429c04080770c821a5c02880d11d9e1d3a041c389074602dc6b54077a14e020407481de80db030428f803100ee024c0364077818201740f58fb280db017406080311a6901760418077015a030405a8ef50ef220f4102851f00da017424d8be702fa0ff440780790901017602e8d3880db030405a8ef50ee208140f0806d0826126c9108d248107030405a8d9d1de901de28f8077012634da03bc0c1022a02646cc4055804e0152018c0b500ee020c21f85810062147c0ed81b31f763662041c43f018901de1db84531fb501d605183b10119015e00d805680c707dc0ff80748077010c027807701b600ec031805280f302242f080ca80ef010c027808280c701e4528800680af018c02b400780ee001a03cc079000d036e20f800681b3044c00340c18182001a01cc039000d00ee01d8006809f013c003400b80fe002a00bc01700c902de0a080b681af1c9c47c40bb8176019a022c045219d0356021847e80ef013c03b4079809e01e201fc03f030902e601f8162816b016c0328089016a032c20985e11f6902d602d80650133104c04c406b8a56153202dc0b500b601aa05ac065015b147c049c10f004e02b2047d111237e015202dc067022a016a033c067006a0192024c1af0381010605c816e807f00fc02080d2807f)) (q (ReplayFast.packedGroup 4 0x14740004005800200c46c18003806a000606080010032000a000c0010186021405880d300fe01cc13380bd00ea000403180c3018202c403982671d7a00fc0b7877124420014055400d887e186c06a400b804600d428e80db007618c431e84ab019900260008d86800b148401e8095081e02740058493008a01c402f4003822e0192000c001001e07cc002800300c610fc2e0857b017d000e007800500c6151c0048003002a0282004c6f9000a003c031843f001a00040f980490086006c34c8009009e015c17480ce800700140218001001e07cc0318049087e1be400180091dd6214400880b300a9004637c8005001a00040674003800a010c0078063087e15042a38059059205fc001802880031be4002800f0086147c0088027002e0002008c1f300861b6c21f806f08f6169471790a10141003e002851f0126003a006c0430019001e06d8006801f004400286f90a3e003c00f80130042007200fc00f000a147c000400f8022007c0128337001d009600f80110df2001402180a30a3e01a400982ed0042032401880351526215a010c043001a10fc030401f8a2e001428f804302b6014c00f81650df2028c008834b00d20bb4015801502520adc0098e43006a008427383e305220322010c6f9000a010c05180a7006a12e424686370c86) (q (ReplayFast.packedGroup 1 0x1dc400892210005001e0088008800b00440028009001e0032000c0070001003600680008017002c000401180620002001c0031ae500260018008801f) (ReplayFast.packedGroup 0 0xe000c0058001000700dc02d80051dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30386 : (runProg 6 (evenMask 217) (s30386,get4 s30386 0) p30386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h46 h47 h52 h72 h77 h80 h82 h85 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u13 := (R u77 Z618 77)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s30386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u6 Z1109 6),(R (R Z4806 u8 8) u72 72),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z1822,Z6496,Z1822,Z1822⟩,Z2869⟩,⟨⟨(R u6 Z264 6),(R (R Z3976 u8 8) u72 72),(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4903 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2062 u72 72),Z6763,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4352,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u77 Z1483 77),Z5470,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z7171,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3268⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4668,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1596 91),(R (R Z5938 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,Z7747,Z2753,Z2753⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1162 21),(R (R Z4837 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1867 u116 116),Z6564,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2905⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4032 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u82 Z1351 82),Z5105,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2152,Z6848,Z2152,Z2152⟩,(R u57 Z3118 57)⟩,⟨⟨(R u77 Z648 77),Z4436,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1513,Z5510,Z1513,Z1513⟩,⟨(R u108 (R u80 Z2480 80) 108),Z7255,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3284⟩,⟨⟨(R u82 Z929 82),Z4732,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1643,(R (R Z6014 u52 52) u116 116),Z1643,Z1643⟩,⟨Z2784,(R (R Z7812 u52 52) u116 116),Z2784,Z2784⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1200 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1937 101),Z6620,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z484,Z4112,Z484,Z484⟩,⟨(R u91 Z1387 91),Z5192,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),Z7045,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u46 (R u6 Z691 6) 46),Z4536,(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨Z1535,Z5636,Z1535,Z1535⟩,⟨(R u82 Z2574 82),Z7644,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3305⟩,⟨⟨(R u91 Z977 91),(R (R Z4760 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6156 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2804,Z3577⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨Z1229,(R (R Z4883 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u101 Z1997 101),Z6711,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z531 27),Z4256,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),Z5431,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2269 108),(R (R Z7133 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3211⟩,⟨⟨(R u80 Z810 80),Z4600,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1552,Z5785,Z1552,Z1552⟩,⟨(R Z2644 u116 116),Z7695,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3327⟩,⟨⟨Z1032,(R (R Z4785 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1773,Z6229,Z1773,Z1773⟩,Z2839,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1132 82),(R (R Z4812 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6518 u52 52) u116 116),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z2879⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R Z3992 u8 8) u72 72),(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5053,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2093 121),(R (R Z6825 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3052⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4364,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1501,Z5481,Z1501,Z1501⟩,⟨(R u47 Z2392 47),Z7230,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3272⟩,⟨⟨(R u82 Z914 82),Z4684,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1606,Z5984,Z1606,Z1606⟩,⟨Z2760,Z7766,Z2760,Z2760⟩,Z3415⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1180,(R (R Z4843 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1890 101),(R (R Z6585 u52 52) u116 116),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2910 u116 116)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R (R Z4044 u8 8) u72 72),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u27 Z1364 27),Z5163,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2163,(R (R Z6859 u52 52) u116 116),Z2163,Z2163⟩,(R u121 Z3138 121)⟩,⟨⟨(R u77 Z656 77),Z4460,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1517,Z5529,Z1517,Z1517⟩,⟨(R u121 Z2516 121),Z7263,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3292⟩,⟨⟨(R u82 Z933 82),(R (R Z4745 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1647,Z6020,Z1647,Z1647⟩,⟨Z2792,(R (R Z7849 u52 52) u116 116),Z2792,Z2792⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1205,(R (R Z4864 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u37 Z1961 37),Z6628,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,⟨(R u91 Z1391 91),Z5317,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2257 108),Z7108,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3188⟩,⟨⟨(R u80 Z709 80),Z4552,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1539,Z5713,Z1539,Z1539⟩,⟨(R u82 Z2586 82),Z7652,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3310⟩,⟨⟨Z989,(R (R Z4764 u8 8) u72 72),Z989,Z989⟩,⟨Z1726,Z6188,Z1726,Z1726⟩,Z2811,Z3602⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3864,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1236,(R (R Z4887 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2028,(R (R Z6744 u52 52) u116 116),Z2028,Z2028⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z550 91),Z4276,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),Z5441,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2273 108),Z7137,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3241⟩,⟨⟨(R u80 Z819 80),Z4616,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u27 Z1560 27),Z5848,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2703 37),(R (R Z7708 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3351⟩,⟨⟨(R u21 Z1055 21),(R (R Z4791 u8 8) u72 72),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1789,Z6454,Z1789,Z1789⟩,Z2853,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3742,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4822 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1848,Z6536,Z1848,Z1848⟩,Z2888⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4004 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1307,Z5073,Z1307,Z1307⟩,⟨Z2112,Z6830,Z2112,Z2112⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z605,Z4388,Z605,Z605⟩,⟨Z1505,Z5493,Z1505,Z1505⟩,⟨(R u47 (R Z2406 u45 45) 47),Z7238,(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,Z3276⟩,⟨⟨(R u82 Z921 82),Z4700,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1629 u16 16),Z5990,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2771,Z7773,Z2771,Z2771⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1184,(R (R Z4847 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1895 101),Z6589,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4064,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u91 Z1378 91),Z5175,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2198 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4480,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1524,Z5544,Z1524,Z1524⟩,⟨Z2541,Z7270,Z2541,Z2541⟩,Z3297⟩,⟨⟨(R u27 Z941 27),(R (R Z4751 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u80 Z1651 80),Z6126,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2796,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1212,(R (R Z4869 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u37 Z1971 37),(R (R Z6692 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z507,Z4180,Z507,Z507⟩,⟨(R u27 Z1397 27),Z5338,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2261 108),Z7115,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3199⟩,⟨⟨(R u80 (R u77 Z753 77) 80),Z4568,(R u80 (R u77 Z753 77) 80),(R u80 (R u77 Z753 77) 80)⟩,⟨Z1543,Z5737,Z1543,Z1543⟩,⟨(R Z2615 u52 52),Z7664,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3314⟩,⟨⟨(R (R Z1013 u18 18) u52 52),(R (R Z4768 u8 8) u72 72),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R Z1737 u38 38),Z6200,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2824,Z3615⟩⟩,⟨⟨⟨Z177,Z3874,Z177,Z177⟩,⟨Z1245,(R (R Z4894 u8 8) u72 72),Z1245,Z1245⟩,⟨(R (R Z2035 u8 8) u38 38),Z6752,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z558 91),Z4296,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),Z5454,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R Z7148 u52 52) u116 116),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,Z3259⟩,⟨⟨(R u80 Z826 80),Z4636,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u27 Z1572 27),Z5869,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2714 37),Z7733,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3372⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4795 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1811,(R (R Z6478 u52 52) u116 116),Z1811,Z1811⟩,Z2857,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R (R Z4831 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u108 Z1855 108),(R (R Z6554 u52 52) u116 116),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2895⟩,⟨⟨Z346,(R (R Z4020 u8 8) u72 72),Z346,Z346⟩,⟨(R u82 Z1344 82),Z5093,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u46 Z2134 46),(R (R Z6844 u52 52) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4412,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1509,Z5506,Z1509,Z1509⟩,⟨(R u47 Z2443 47),Z7248,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3280⟩,⟨⟨(R u82 Z925 82),Z4716,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u80 Z1635 80),Z5997,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2778 u38 38),(R (R Z7792 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1196 u85 85),(R (R Z4853 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z6614 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,⟨(R u91 Z1382 91),Z5188,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2222 u111 111),Z6883,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u46 Z3172 46)⟩,⟨⟨Z671,Z4516,Z671,Z671⟩,⟨Z1530,Z5587,Z1530,Z1530⟩,⟨(R (R Z2563 u18 18) u52 52),(R (R Z7289 u52 52) u116 116),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3301⟩,⟨⟨(R u91 Z967 91),(R (R Z4755 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6139,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2800,Z3568⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3841,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1224 u8 8),(R (R Z4876 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1985 101),(R (R Z6697 u52 52) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z511,Z4232,Z511,Z511⟩,⟨(R u27 Z1401 27),Z5420,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2265 108),(R (R Z7124 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u80 Z804 80),Z4584,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1547,Z5750,Z1547,Z1547⟩,⟨Z2633,(R (R Z7684 u52 52) u116 116),Z2633,Z2633⟩,Z3319⟩,⟨⟨Z1021,(R (R Z4779 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1761,(R (R Z6218 u52 52) u116 116),Z1761,Z1761⟩,Z2831,Z3620⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z4899 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2058,Z6756,Z2058,Z2058⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4316,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u21 Z1456 21),Z5462,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u46 Z2348 46),(R (R Z7167 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3264⟩,⟨⟨Z830,Z4652,Z830,Z830⟩,⟨(R u91 Z1586 91),Z5874,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2732 101),Z7740,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3378⟩,⟨⟨(R u21 Z1099 21),(R (R Z4800 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1815,Z6483,Z1815,Z1815⟩,Z2862,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1110,(R (R Z4809 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1825,Z6497,Z1825,Z1825⟩,Z2873⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R Z3980 u8 8) u72 72),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4962,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2063 u72 72),Z6819,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u80 Z592 80),Z4355,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u77 Z1489 77),Z5472,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7172,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3269⟩,⟨⟨(R u82 Z910 82),Z4672,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1597 91),Z5946,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2754,(R (R Z7763 u52 52) u116 116),Z2754,Z2754⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1163 21),(R (R Z4838 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1880 37),Z6568,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2906 u116 116)⟩,⟨⟨(R Z352 u69 69),(R (R Z4035 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u82 Z1353 82),Z5153,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2157 108),(R (R Z6852 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u77 Z650 77),Z4444,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1514,Z5518,Z1514,Z1514⟩,⟨(R u80 Z2481 80),Z7256,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3285⟩,⟨⟨(R u82 Z930 82),(R (R Z4733 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u80 Z1644 80),(R (R Z6016 u52 52) u116 116),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2786,(R (R Z7813 u52 52) u116 116),Z2786,Z2786⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3822,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1201,(R (R Z4861 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1958,Z6621,Z1958,Z1958⟩,(R u121 Z2940 121)⟩,⟨⟨Z485,Z4116,Z485,Z485⟩,⟨(R u91 Z1388 91),Z5214,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2254 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u80 (R u77 Z698 77) 80),Z4540,(R u80 (R u77 Z698 77) 80),(R u80 (R u77 Z698 77) 80)⟩,⟨Z1536,Z5648,Z1536,Z1536⟩,⟨(R u82 Z2577 82),(R (R Z7648 u52 52) u116 116),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3306⟩,⟨⟨(R u91 Z979 91),(R (R Z4761 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6166,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2805,Z3579⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1231,(R (R Z4884 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u101 Z2000 101),Z6731,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z541 91),Z4260,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),Z5432,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2270 108),Z7134,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u47 Z3219 47)⟩,⟨⟨(R u80 Z813 80),Z4604,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u27 Z1554 27),Z5813,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2645 u116 116),Z7696,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3337⟩,⟨⟨(R Z1040 u116 116),(R (R Z4787 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1786,Z6230,Z1786,Z1786⟩,Z2840,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1134 82),(R (R Z4813 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6519 u52 52) u116 116),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R Z2881 u52 52)⟩,⟨⟨Z300,(R (R Z3995 u8 8) u72 72),Z300,Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5065,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2096 121),Z6826,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u80 Z602 80),Z4368,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1502,Z5487,Z1502,Z1502⟩,⟨(R u47 Z2401 47),(R (R Z7234 u52 52) u116 116),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3273⟩,⟨⟨(R u82 Z916 82),Z4688,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1621,Z5985,Z1621,Z1621⟩,⟨Z2764,Z7767,Z2764,Z2764⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨Z1181,(R (R Z4844 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1891 101),(R (R Z6586 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2911 u116 116)⟩,⟨⟨(R u65 Z441 65),(R (R Z4048 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1365 27),Z5165,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2168 u110 110),Z6860,(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u77 Z657 77),Z4464,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1518,Z5530,Z1518,Z1518⟩,⟨(R u121 Z2519 121),Z7264,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3293⟩,⟨⟨(R u82 Z934 82),(R (R Z4746 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u80 Z1648 80),Z6024,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2793,(R (R Z7850 u52 52) u116 116),Z2793,Z2793⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3828,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1206,(R (R Z4865 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z1962 37),(R (R Z6689 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2945 121)⟩,⟨⟨Z501,Z4160,Z501,Z501⟩,⟨(R u91 Z1393 91),Z5327,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),Z7109,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3193⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨Z1540,Z5734,Z1540,Z1540⟩,⟨(R u82 Z2587 82),(R (R Z7656 u52 52) u116 116),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3311⟩,⟨⟨Z995,(R (R Z4765 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1733 u38 38),Z6189,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2813,Z3603⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z1238,(R (R Z4888 u8 8) u72 72),Z1238,Z1238⟩,⟨(R Z2032 u38 38),Z6745,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z554 91),Z4280,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),Z5443,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2274 108),(R (R Z7141 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3246⟩,⟨⟨(R u80 Z822 80),Z4620,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u27 Z1565 27),Z5849,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2708 37),(R (R Z7727 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3352⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4792 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1798,Z6461,Z1798,Z1798⟩,Z2854,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3743,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1148,(R (R Z4826 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z1849 108),Z6538,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2889⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4008 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1329 u18 18),Z5078,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2117,(R (R Z6835 u52 52) u116 116),Z2117,Z2117⟩,(R u108 Z3090 108)⟩,⟨⟨(R u108 Z606 108),Z4396,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1506,Z5503,Z1506,Z1506⟩,⟨Z2435,Z7239,Z2435,Z2435⟩,Z3277⟩,⟨⟨(R u82 Z922 82),Z4704,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1630 u16 16),Z5991,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2774 u38 38),Z7774,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3436⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1193,(R (R Z4848 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1896 101),Z6591,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,⟨(R u91 Z1379 91),Z5176,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2200 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3155⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4492,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1525,Z5578,Z1525,Z1525⟩,⟨Z2547,Z7271,Z2547,Z2547⟩,Z3298⟩,⟨⟨(R u27 Z945 27),(R (R Z4752 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u80 Z1652 80),Z6129,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2797,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1214,(R (R Z4871 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z6693 u52 52) u116 116),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u57 Z2949 57)⟩,⟨⟨Z508,Z4188,Z508,Z508⟩,⟨(R u27 Z1398 27),Z5366,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2262 108),Z7116,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3202⟩,⟨⟨(R u80 Z755 80),Z4572,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1544,Z5747,Z1544,Z1544⟩,⟨(R Z2616 u52 52),Z7665,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3315⟩,⟨⟨(R Z1014 u52 52),(R (R Z4773 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1755,Z6201,Z1755,Z1755⟩,Z2827,Z3616⟩⟩,⟨⟨⟨Z187,Z3875,Z187,Z187⟩,⟨(R Z1248 u72 72),(R (R Z4895 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6753,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z560,Z4300,Z560,Z560⟩,⟨(R u91 Z1430 91),Z5457,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2341 46),Z7149,(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4640,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u91 Z1580 91),Z5870,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7737 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3373⟩,⟨⟨Z1095,(R (R Z4796 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1812,(R (R Z6479 u52 52) u116 116),Z1812,Z1812⟩,Z2858,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1158,(R (R Z4833 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1857,(R (R Z6555 u52 52) u116 116),Z1857,Z1857⟩,Z2899⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4023 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1345,Z5095,Z1345,Z1345⟩,⟨(R u46 Z2135 46),Z6845,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3105⟩,⟨⟨(R u108 Z611 108),Z4416,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1510,Z5507,Z1510,Z1510⟩,⟨(R u46 Z2449 46),Z7249,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3281⟩,⟨⟨(R u82 Z926 82),Z4720,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1636,Z5998,Z1636,Z1636⟩,⟨(R Z2779 u38 38),(R (R Z7793 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3509⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3813,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1197 u85 85),(R (R Z4855 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6615 u52 52) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z475,Z4096,Z475,Z475⟩,⟨(R u91 Z1383 91),Z5189,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2250 108),Z7041,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3173⟩,⟨⟨(R u6 Z688 6),Z4520,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1532,Z5596,Z1532,Z1532⟩,⟨(R (R Z2565 u18 18) u52 52),Z7291,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3302⟩,⟨⟨(R u91 Z970 91),(R (R Z4756 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6140,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2801,Z3570⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1225 u8 8),(R (R Z4879 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1987 101),(R (R Z6698 u52 52) u116 116),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u27 Z515 27),Z4240,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1402 27),Z5421,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2266 108),Z7126,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u80 Z806 80),Z4588,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1548,Z5751,Z1548,Z1548⟩,⟨Z2639,Z7688,Z2639,Z2639⟩,Z3321⟩,⟨⟨(R u82 Z1026 82),(R (R Z4780 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1762,(R (R Z6219 u52 52) u116 116),Z1762,Z1762⟩,Z2834,Z3632⟩⟩,⟨⟨⟨Z191,Z3881,Z191,Z191⟩,⟨(R Z1252 u72 72),(R (R Z4900 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2059 u72 72),(R (R Z6760 u52 52) u116 116),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4328,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1470 u13 13),Z5463,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R (R Z7168 u52 52) u116 116),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3265⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4656,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1590 91),Z5910,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2734 101),(R (R Z7744 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3380⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),(R (R Z4801 u8 8) u72 72),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1817,Z6487,Z1817,Z1817⟩,Z2863,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u6 Z1111 6),(R (R Z4810 u8 8) u72 72),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1831,Z6501,Z1831,Z1831⟩,Z2874⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R Z3984 u8 8) u72 72),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5038,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2067 57),Z6820,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z593,Z4356,Z593,Z593⟩,⟨(R Z1495 u85 85),Z5474,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u47 Z2388 47),Z7228,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3270⟩,⟨⟨(R u82 Z911 82),Z4676,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1598 91),Z5950,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2755,(R (R Z7764 u52 52) u116 116),Z2755,Z2755⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1164 21),(R (R Z4839 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z6570,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,(R Z2907 u116 116)⟩,⟨⟨Z406,(R (R Z4036 u8 8) u72 72),Z406,Z406⟩,⟨Z1356,Z5154,Z1356,Z1356⟩,⟨(R u108 Z2158 108),Z6853,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u77 Z651 77),Z4448,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1515,Z5519,Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R (R Z7261 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3288⟩,⟨⟨(R u82 Z931 82),(R (R Z4735 u8 8) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1645,Z6017,Z1645,Z1645⟩,⟨Z2790,(R (R Z7814 u52 52) u116 116),Z2790,Z2790⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1202,(R (R Z4862 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u37 Z1959 37),Z6622,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z491,Z4120,Z491,Z491⟩,⟨(R u91 Z1389 91),Z5215,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2255 108),Z7050,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3180⟩,⟨⟨(R u80 (R u77 Z700 77) 80),Z4544,(R u80 (R u77 Z700 77) 80),(R u80 (R u77 Z700 77) 80)⟩,⟨Z1537,Z5661,Z1537,Z1537⟩,⟨Z2584,Z7649,Z2584,Z2584⟩,Z3307⟩,⟨⟨(R u91 Z980 91),(R (R Z4762 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6168,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2806,Z3589⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,⟨Z1232,(R (R Z4885 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2009 u111 111),Z6737,(R Z2009 u111 111),(R Z2009 u111 111)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),Z5436,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2271 108),Z7135,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3233⟩,⟨⟨(R u80 Z815 80),Z4608,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u27 Z1558 27),Z5834,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2646,(R (R Z7701 u52 52) u116 116),Z2646,Z2646⟩,Z3339⟩,⟨⟨(R u21 Z1044 21),(R (R Z4788 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1787,Z6232,Z1787,Z1787⟩,Z2841,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1136,(R (R Z4815 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1845,(R (R Z6520 u52 52) u116 116),Z1845,Z1845⟩,(R Z2884 u52 52)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z3996 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5066,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2102 121),Z6827,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u80 Z603 80),Z4380,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1503,Z5491,Z1503,Z1503⟩,⟨(R u47 (R Z2403 u45 45) 47),Z7235,(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,Z3274⟩,⟨⟨(R u82 Z918 82),Z4692,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1627 u16 16),Z5986,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2766,Z7768,Z2766,Z2766⟩,Z3432⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3783,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1182,(R (R Z4845 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1892 101),(R (R Z6587 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4052,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u27 Z1376 27),Z5171,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2170,Z6862,Z2170,Z2170⟩,(R u121 Z3143 121)⟩,⟨⟨(R u77 Z660 77),Z4468,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1519,Z5535,Z1519,Z1519⟩,⟨(R u121 Z2529 121),(R (R Z7268 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3294⟩,⟨⟨(R u82 Z935 82),(R (R Z4747 u8 8) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u80 Z1649 80),Z6026,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2794,(R (R Z7851 u52 52) u116 116),Z2794,Z2794⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1208,(R (R Z4866 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z6690 u52 52) u116 116),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,Z2946⟩,⟨⟨Z504,Z4164,Z504,Z504⟩,⟨Z1394,Z5333,Z1394,Z1394⟩,⟨(R u108 Z2259 108),Z7110,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3195⟩,⟨⟨(R u80 (R u77 Z751 77) 80),Z4560,(R u80 (R u77 Z751 77) 80),(R u80 (R u77 Z751 77) 80)⟩,⟨Z1541,Z5735,Z1541,Z1541⟩,⟨(R Z2588 u116 116),Z7658,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3312⟩,⟨⟨(R Z1010 u18 18),(R (R Z4766 u8 8) u72 72),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1734 u38 38),Z6190,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2815,Z3613⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3868,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1240,(R (R Z4891 u8 8) u72 72),Z1240,Z1240⟩,⟨(R (R Z2033 u8 8) u38 38),Z6746,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z555 91),Z4288,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),Z5444,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2275 108),Z7142,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3252⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4624,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u27 Z1570 27),Z5850,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7728 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3353⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4793 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1799,Z6464,Z1799,Z1799⟩,Z2855,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1151 21),(R (R Z4827 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1851,Z6540,Z1851,Z1851⟩,Z2893⟩,⟨⟨Z343,(R (R Z4012 u8 8) u72 72),Z343,Z343⟩,⟨Z1330,Z5089,Z1330,Z1330⟩,⟨(R u46 Z2122 46),Z6837,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u80 Z608 80),Z4400,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1507,Z5504,Z1507,Z1507⟩,⟨(R u47 (R u46 Z2437 46) 47),(R (R Z7244 u52 52) u116 116),(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,Z3278⟩,⟨⟨(R u82 Z923 82),Z4708,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R Z1631 u16 16),Z5992,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2776 u38 38),Z7775,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3437⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3789,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1194,(R (R Z4849 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1898 101),Z6596,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z463,Z4080,Z463,Z463⟩,⟨(R u91 Z1380 91),Z5177,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2205 108),Z6881,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3158⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4500,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1527,Z5579,Z1527,Z1527⟩,⟨Z2558,(R (R Z7287 u52 52) u116 116),Z2558,Z2558⟩,Z3299⟩,⟨⟨(R u27 Z954 27),(R (R Z4753 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1654,Z6137,Z1654,Z1654⟩,Z2798,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3837,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1216,(R (R Z4872 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z6694 u52 52) u116 116),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u57 Z2950 57)⟩,⟨⟨Z509,Z4216,Z509,Z509⟩,⟨(R u27 Z1399 27),Z5401,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2263 108),Z7118,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u80 Z758 80),Z4576,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1545,Z5748,Z1545,Z1545⟩,⟨(R Z2618 u52 52),(R (R Z7682 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3316⟩,⟨⟨(R u82 Z1016 82),(R (R Z4777 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1759,Z6204,Z1759,Z1759⟩,Z2829,Z3618⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3877,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1249,(R (R Z4896 u8 8) u72 72),Z1249,Z1249⟩,⟨Z2049,Z6754,Z2049,Z2049⟩,(R u121 Z2982 121)⟩,⟨⟨Z565,Z4304,Z565,Z565⟩,⟨Z1446,Z5460,Z1446,Z1446⟩,⟨(R u46 Z2342 46),Z7150,(R u46 Z2342 46),(R u46 Z2342 46)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4644,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u91 Z1584 91),Z5871,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7738,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3375⟩,⟨⟨(R u21 Z1097 21),(R (R Z4797 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1813,(R (R Z6480 u52 52) u116 116),Z1813,Z1813⟩,Z2859,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1160 21),(R (R Z4834 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z1859 108),(R (R Z6556 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2900⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4024 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u82 Z1347 82),Z5098,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u46 Z2136 46),Z6846,(R u46 Z2136 46),(R u46 Z2136 46)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 Z645 77),Z4428,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1511,Z5508,Z1511,Z1511⟩,⟨(R u108 Z2478 108),(R (R Z7253 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3282⟩,⟨⟨(R u82 Z927 82),Z4724,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u80 Z1640 80),Z6000,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2780,Z7794,Z2780,Z2780⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1198 u85 85),(R (R Z4856 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1932 101),(R (R Z6616 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2937 121)⟩,⟨⟨Z478,Z4100,Z478,Z478⟩,⟨(R u91 Z1384 91),Z5190,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2251 108),Z7043,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u46 (R u6 Z689 6) 46),Z4528,(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,⟨Z1533,Z5601,Z1533,Z1533⟩,⟨(R (R Z2567 u18 18) u52 52),(R (R Z7639 u52 52) u116 116),(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3303⟩,⟨⟨(R u91 Z971 91),(R (R Z4757 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6153 u52 52) u116 116),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2802,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1226 u8 8),(R (R Z4880 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1988 101),(R (R Z6699 u52 52) u116 116),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u27 Z518 27),Z4244,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z5428,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2267 108),Z7128,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u80 Z807 80),Z4592,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1550,Z5752,Z1550,Z1550⟩,⟨(R Z2641 u116 116),(R (R Z7693 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3322⟩,⟨⟨(R u82 Z1027 82),(R (R Z4782 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1763,Z6225,Z1763,Z1763⟩,Z2837,Z3633⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3883,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1253 u72 72),(R (R Z4901 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2060 u72 72),Z6761,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z589 u44 44),Z4332,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u77 Z1476 77),Z5468,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R (R Z7169 u52 52) u116 116),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3266⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4660,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1591 91),Z5918,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2738 101),Z7745,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3382⟩,⟨⟨(R u21 Z1104 21),(R (R Z4802 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1818,Z6493,Z1818,Z1818⟩,Z2867,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u6 Z1115 6),(R (R Z4811 u8 8) u72 72),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R Z1840 u44 44),(R (R Z6517 u52 52) u116 116),(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2875⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R Z3988 u8 8) u72 72),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5052,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2086 u45 45),Z6821,(R Z2086 u45 45),(R Z2086 u45 45)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u80 Z596 80),Z4360,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1500,Z5479,Z1500,Z1500⟩,⟨(R u47 Z2389 47),Z7229,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3271⟩,⟨⟨(R u82 Z913 82),Z4680,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1603,Z5958,Z1603,Z1603⟩,⟨Z2758,(R (R Z7765 u52 52) u116 116),Z2758,Z2758⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1167,(R (R Z4842 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1889 101),Z6572,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2908 u116 116)⟩,⟨⟨(R u65 Z434 65),(R (R Z4040 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1363 27),Z5156,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2159 108),Z6855,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u77 Z654 77),Z4456,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1516,Z5521,Z1516,Z1516⟩,⟨(R u57 Z2493 57),Z7262,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3291⟩,⟨⟨(R u82 Z932 82),(R (R Z4740 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u80 Z1646 80),Z6019,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2791,Z7817,Z2791,Z2791⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1203,(R (R Z4863 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6624,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 Z2942 121)⟩,⟨⟨Z495,Z4131,Z495,Z495⟩,⟨(R u91 Z1390 91),Z5221,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2256 108),Z7052,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3186⟩,⟨⟨(R u77 Z703 77),Z4548,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1538,Z5668,Z1538,Z1538⟩,⟨(R u82 Z2585 82),Z7650,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3308⟩,⟨⟨(R u91 Z982 91),(R (R Z4763 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,Z6185,Z1712,Z1712⟩,Z2810,Z3593⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3863,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1234,(R (R Z4886 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2011,Z6738,Z2011,Z2011⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z548 91),Z4272,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z5439,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2272 108),Z7136,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3239⟩,⟨⟨(R u80 Z816 80),Z4612,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u27 Z1559 27),Z5847,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2700,Z7703,Z2700,Z2700⟩,Z3341⟩,⟨⟨(R u21 Z1046 21),(R (R Z4789 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1788,Z6449,Z1788,Z1788⟩,Z2850,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1139 82),(R (R Z4816 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u108 Z1846 108),Z6525,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2887⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4000 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5072,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2106 121),Z6829,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4384,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1504,Z5492,Z1504,Z1504⟩,⟨(R u47 (R Z2404 u45 45) 47),Z7236,(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,Z3275⟩,⟨⟨(R u82 Z920 82),Z4696,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1628,Z5989,Z1628,Z1628⟩,⟨Z2768,(R (R Z7772 u52 52) u116 116),Z2768,Z2768⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1183,(R (R Z4846 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1894 101),(R (R Z6588 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z447 65),Z4060,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1377 27),Z5174,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2194 u44 44),(R (R Z6878 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4476,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1520,Z5540,Z1520,Z1520⟩,⟨Z2537,Z7269,Z2537,Z2537⟩,Z3295⟩,⟨⟨Z936,(R (R Z4749 u8 8) u72 72),Z936,Z936⟩,⟨Z1650,Z6028,Z1650,Z1650⟩,Z2795,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1210,(R (R Z4867 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u37 Z1970 37),(R (R Z6691 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z506,Z4176,Z506,Z506⟩,⟨(R u27 Z1395 27),Z5337,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),(R (R Z7114 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3197⟩,⟨⟨(R u80 (R u77 Z752 77) 80),Z4564,(R u80 (R u77 Z752 77) 80),(R u80 (R u77 Z752 77) 80)⟩,⟨Z1542,Z5736,Z1542,Z1542⟩,⟨Z2594,(R (R Z7663 u52 52) u116 116),Z2594,Z2594⟩,Z3313⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R (R Z4767 u8 8) u72 72),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R Z1735 u38 38),Z6197,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2819,Z3614⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3873,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1242,(R (R Z4892 u8 8) u72 72),Z1242,Z1242⟩,⟨(R (R Z2034 u8 8) u38 38),Z6747,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z557 91),Z4292,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),Z5452,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z7144,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4628,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u27 Z1571 27),Z5851,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2712 37),(R (R Z7729 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3359⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4794 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1801,(R (R Z6477 u52 52) u116 116),Z1801,Z1801⟩,Z2856,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1152 21),(R (R Z4828 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z1853 108),(R (R Z6553 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2894⟩,⟨⟨Z345,(R (R Z4016 u8 8) u72 72),Z345,Z345⟩,⟨(R Z1331 u18 18),Z5091,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u46 Z2124 46),Z6840,(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4408,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1508,Z5505,Z1508,Z1508⟩,⟨(R u47 (R u46 Z2438 46) 47),Z7245,(R u47 (R u46 Z2438 46) 47),(R u47 (R u46 Z2438 46) 47)⟩,Z3279⟩,⟨⟨(R u82 Z924 82),Z4712,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1632 u16 16),Z5996,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2777 u38 38),(R (R Z7791 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1195 u85 85),(R (R Z4852 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1899 101),(R (R Z6613 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,⟨(R u91 Z1381 91),Z5187,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2211,Z6882,Z2211,Z2211⟩,(R u46 Z3166 46)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4512,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1528,Z5584,Z1528,Z1528⟩,⟨(R Z2562 u52 52),(R (R Z7288 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3300⟩,⟨⟨(R u91 Z964 91),(R (R Z4754 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6138,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2799,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3839,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1219,(R (R Z4874 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u37 Z1974 37),(R (R Z6696 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z510,Z4228,Z510,Z510⟩,⟨(R u27 Z1400 27),Z5402,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2264 108),Z7119,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3206⟩,⟨⟨(R u77 Z761 77),Z4580,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1546,Z5749,Z1546,Z1546⟩,⟨Z2632,(R (R Z7683 u52 52) u116 116),Z2632,Z2632⟩,Z3317⟩,⟨⟨(R u82 Z1018 82),(R (R Z4778 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1760,(R (R Z6217 u52 52) u116 116),Z1760,Z1760⟩,Z2830,Z3619⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3879,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1250 u72 72),(R (R Z4898 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2054,Z6755,Z2054,Z2054⟩,Z2998⟩,⟨⟨Z567,Z4308,Z567,Z567⟩,⟨Z1447,Z5461,Z1447,Z1447⟩,⟨(R u46 Z2345 46),Z7151,(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4648,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u91 Z1585 91),Z5872,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2729 101),Z7739,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3376⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),(R (R Z4799 u8 8) u72 72),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1814,Z6481,Z1814,Z1814⟩,Z2861,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1161 21),(R (R Z4836 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u108 Z1862 108),Z6562,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2901⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4028 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u82 Z1350 82),Z5100,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2145 108),Z6847,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u77 Z647 77),Z4432,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1512,Z5509,Z1512,Z1512⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7254,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3283⟩,⟨⟨(R u82 Z928 82),Z4728,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u80 Z1642 80),(R (R Z6013 u52 52) u116 116),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2783,Z7796,Z2783,Z2783⟩,Z3512⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3817,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1199,(R (R Z4857 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1934 101),Z6618,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z481,Z4108,Z481,Z481⟩,⟨(R u91 Z1385 91),Z5191,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2252 108),Z7044,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u46 Z690 46),Z4532,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1534,Z5606,Z1534,Z1534⟩,⟨Z2573,Z7643,Z2573,Z2573⟩,Z3304⟩,⟨⟨(R u91 Z973 91),(R (R Z4759 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6154 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2803,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1227 u8 8),(R (R Z4881 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1996 101),(R (R Z6700 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z522 27),Z4252,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z5430,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2268 108),Z7129,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u80 Z809 80),Z4596,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1551,Z5784,Z1551,Z1551⟩,⟨(R Z2642 u116 116),Z7694,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3326⟩,⟨⟨(R u82 Z1029 82),(R (R Z4784 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,Z2838,Z3635⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3891,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1254,(R (R Z4902 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2061 u72 72),Z6762,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4340,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1477,Z5469,Z1477,Z1477⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z7170,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3267⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4664,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1592 91),Z5922,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2740 101),Z7746,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3384⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),(R (R Z4803 u8 8) u72 72),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z1819,Z6495,Z1819,Z1819⟩,Z2868,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30386 ok30386)
